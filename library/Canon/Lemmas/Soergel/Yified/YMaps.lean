import Canon.Lemmas.Soergel.Yified.HochschildHom
import Canon.Lemmas.Soergel.PolynomialExtension
import Mathlib.Algebra.Order.Antidiag.Finsupp

/-!
# Maps that are linear over the variables `y`

Maps `k[y] ⊗ M → k[y] ⊗ N` of the form `∑ y ^ α f α` with bimodule maps `f α`, filtered by the
degree in `y`, together with the maps `∑ y ^ α HH(f α)` that they induce on Hochschild cohomology.

## Main definitions

* `Soergel.yTerm α f`: the map `p ⊗ v ↦ y ^ α p ⊗ f v`.
* `Soergel.yCoeff α F`: the coefficient of `y ^ α` in `F (1 ⊗ v)`.
* `Soergel.BimoduleComplex.yMaps`: the pairs of a map and the induced one, by bidegree and least
  degree in `y`.
-/

open TensorProduct

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {ι : Type}
  {V W U : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U]

/-- The group structure of `k[y] ⊗ V`, made a local instance so that instance search finds
subtraction of maps between such modules. -/
abbrev polyTensorAddCommGroup : AddCommGroup (MvPolynomial ι k ⊗[k] V) :=
  TensorProduct.addCommGroup

attribute [local instance] polyTensorAddCommGroup

/-- The map `p ⊗ v ↦ y ^ α p ⊗ f v`. -/
def yTerm (α : ι →₀ ℕ) :
    (V →ₗ[k] W) →ₗ[k] (MvPolynomial ι k ⊗[k] V →ₗ[k] MvPolynomial ι k ⊗[k] W) where
  toFun f := TensorProduct.map (LinearMap.mulLeft k (MvPolynomial.monomial α (1 : k))) f
  map_add' _ _ := TensorProduct.map_add_right _ _ _
  map_smul' _ _ := TensorProduct.map_smul_right _ _ _

theorem yTerm_tmul (α : ι →₀ ℕ) (f : V →ₗ[k] W) (p : MvPolynomial ι k) (v : V) :
    yTerm α f (p ⊗ₜ[k] v) = (MvPolynomial.monomial α (1 : k) * p) ⊗ₜ[k] f v :=
  rfl

theorem yTerm_comp (α β : ι →₀ ℕ) (g : W →ₗ[k] U) (f : V →ₗ[k] W) :
    yTerm α g ∘ₗ yTerm β f = yTerm (α + β) (g ∘ₗ f) :=
  TensorProduct.ext' fun p v => by
    simp [yTerm_tmul, ← mul_assoc, MvPolynomial.monomial_mul]

theorem yTerm_zero_left (f : V →ₗ[k] W) :
    yTerm (0 : ι →₀ ℕ) f = LinearMap.lTensor (MvPolynomial ι k) f :=
  TensorProduct.ext' fun p v => by simp [yTerm_tmul]

theorem yTerm_zero_eq_scalarEnd (f : Module.End k V) :
    yTerm (0 : ι →₀ ℕ) f = scalarEnd ι f :=
  TensorProduct.ext' fun p v => by simp [yTerm_tmul, scalarEnd_tmul]

theorem yTerm_single_eq (c : ι) (f : Module.End k V) :
    yTerm (Finsupp.single c 1) f = coeffMulX V c * scalarEnd ι f :=
  TensorProduct.ext' fun p v => by
    simp [yTerm_tmul, scalarEnd_tmul, coeffMulX, coeffEnd_tmul, MvPolynomial.X]

/-- The coefficient of `y ^ α`. -/
def coeffPart (α : ι →₀ ℕ) : MvPolynomial ι k ⊗[k] V →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap ∘ₗ LinearMap.rTensor V (MvPolynomial.lcoeff k α)

theorem coeffPart_tmul (α : ι →₀ ℕ) (p : MvPolynomial ι k) (v : V) :
    coeffPart α (p ⊗ₜ[k] v) = MvPolynomial.coeff α p • v :=
  rfl

theorem coeffPart_lTensor (α : ι →₀ ℕ) (g : V →ₗ[k] W) (t : MvPolynomial ι k ⊗[k] V) :
    coeffPart α (LinearMap.lTensor (MvPolynomial ι k) g t) = g (coeffPart α t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p v => simp [coeffPart_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The coefficient of `y ^ α` in `F (1 ⊗ v)`. -/
def yCoeff (α : ι →₀ ℕ) :
    (MvPolynomial ι k ⊗[k] V →ₗ[k] MvPolynomial ι k ⊗[k] W) →ₗ[k] (V →ₗ[k] W) where
  toFun F := coeffPart α ∘ₗ F ∘ₗ TensorProduct.mk k (MvPolynomial ι k) V 1
  map_add' _ _ := LinearMap.ext fun v => by simp
  map_smul' _ _ := LinearMap.ext fun v => by simp

theorem yCoeff_apply (α : ι →₀ ℕ) (F : MvPolynomial ι k ⊗[k] V →ₗ[k] MvPolynomial ι k ⊗[k] W)
    (v : V) : yCoeff α F v = coeffPart α (F (1 ⊗ₜ[k] v)) :=
  rfl

theorem yCoeff_yTerm [DecidableEq ι] (α β : ι →₀ ℕ) (f : V →ₗ[k] W) :
    yCoeff α (yTerm β f) = if β = α then f else 0 := by
  refine LinearMap.ext fun v => ?_
  rw [yCoeff_apply, yTerm_tmul, mul_one, coeffPart_tmul, MvPolynomial.coeff_monomial]
  split <;> simp

theorem yCoeff_lTensor_comp (α : ι →₀ ℕ) (g : W →ₗ[k] U)
    (F : MvPolynomial ι k ⊗[k] V →ₗ[k] MvPolynomial ι k ⊗[k] W) :
    yCoeff α (LinearMap.lTensor (MvPolynomial ι k) g ∘ₗ F) = g ∘ₗ yCoeff α F :=
  LinearMap.ext fun v => by simp [yCoeff_apply, coeffPart_lTensor]

theorem yCoeff_comp_lTensor (α : ι →₀ ℕ) (g : U →ₗ[k] V)
    (F : MvPolynomial ι k ⊗[k] V →ₗ[k] MvPolynomial ι k ⊗[k] W) :
    yCoeff α (F ∘ₗ LinearMap.lTensor (MvPolynomial ι k) g) = yCoeff α F ∘ₗ g :=
  LinearMap.ext fun v => by simp [yCoeff_apply]

namespace BimoduleComplex

variable {n : ℕ} (S : Finset (Fin n)) {M N P : BimoduleComplex k n}

/-- A map on `k[y] ⊗ M` together with the one that it induces on Hochschild cohomology. -/
abbrev YPair (ι : Type) (M N : BimoduleComplex k n) : Type :=
  (MvPolynomial ι k ⊗[k] M.carrier →ₗ[k] MvPolynomial ι k ⊗[k] N.carrier) ×
    (MvPolynomial ι k ⊗[k] M.HochschildTotal S →ₗ[k] MvPolynomial ι k ⊗[k] N.HochschildTotal S)

/-- The pair of `y ^ α f`. -/
def yPair (α : ι →₀ ℕ) : biHom M N →ₗ[k] YPair S ι M N :=
  (yTerm α ∘ₗ (biHom M N).subtype).prod (yTerm α ∘ₗ hochschildHom S M N)

theorem yPair_apply (α : ι →₀ ℕ) (f : biHom M N) :
    yPair S α f = (yTerm α (f : M.carrier →ₗ[k] N.carrier), yTerm α (hochschildHom S M N f)) :=
  rfl

/-- The pairs of maps `∑ y ^ α f α` of bidegree `(p, q)` with all `|α| ≥ r`, the bimodule map
`f α` having bidegree `(p + 2 |α|, q - 2 |α|)`. -/
def yMaps (ι : Type) (M N : BimoduleComplex k n) (p q : ℤ) (r : ℕ) :
    Submodule k (YPair S ι M N) :=
  Submodule.span k {x | ∃ (α : ι →₀ ℕ) (f : M.carrier →ₗ[k] N.carrier)
    (hf : IsBimodHom M N (p + 2 * α.degree) (q - 2 * α.degree) f),
      r ≤ α.degree ∧ yPair S α ⟨f, hf.mem_biHom⟩ = x}

variable {S} {p q p' q' : ℤ} {r r' : ℕ}

theorem yPair_mem_yMaps {α : ι →₀ ℕ} {f : biHom M N}
    (hf : IsBimodHom M N (p + 2 * α.degree) (q - 2 * α.degree) f.1) (hr : r ≤ α.degree) :
    yPair S α f ∈ yMaps S ι M N p q r :=
  Submodule.subset_span ⟨α, f.1, hf, hr, rfl⟩

theorem yMaps_anti (h : r' ≤ r) : yMaps S ι M N p q r ≤ yMaps S ι M N p q r' := by
  refine Submodule.span_mono ?_
  rintro x ⟨α, f, hf, hr, hx⟩
  exact ⟨α, f, hf, h.trans hr, hx⟩

theorem yMaps_comp {y : YPair S ι N P} {x : YPair S ι M N} (hy : y ∈ yMaps S ι N P p' q' r')
    (hx : x ∈ yMaps S ι M N p q r) :
    ((y.1 ∘ₗ x.1, y.2 ∘ₗ x.2) : YPair S ι M P) ∈
      yMaps S ι M P (p + p') (q + q') (r + r') := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨α, g, hg, hα, rfl⟩ := hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨β, f, hf, hβ, rfl⟩ := hx
      have hgf : IsBimodHom M P (p + p' + 2 * ((α + β).degree : ℤ))
          (q + q' - 2 * ((α + β).degree : ℤ)) (g ∘ₗ f) :=
        (hg.comp hf).congr_deg (by rw [map_add]; push_cast; ring)
          (by rw [map_add]; push_cast; ring)
      have hd : r + r' ≤ (α + β).degree := by rw [map_add]; omega
      have h := yPair_mem_yMaps (S := S) (f := ⟨g ∘ₗ f, hgf.mem_biHom⟩) hgf hd
      convert h using 1
      exact Prod.ext (yTerm_comp _ _ _ _)
        ((yTerm_comp _ _ _ _).trans (congrArg _ (hochschildHom_comp S _ _).symm))
    | zero =>
      simp only [Prod.fst_zero, Prod.snd_zero, LinearMap.comp_zero]
      exact zero_mem _
    | add x x' _ _ h h' =>
      simp only [Prod.fst_add, Prod.snd_add, LinearMap.comp_add]
      exact add_mem h h'
    | smul c x _ h =>
      simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.comp_smul]
      exact Submodule.smul_mem _ c h
  | zero =>
    simp only [Prod.fst_zero, Prod.snd_zero, LinearMap.zero_comp]
    exact zero_mem _
  | add y y' _ _ h h' =>
    simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_comp]
    exact add_mem h h'
  | smul c y _ h =>
    simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_comp]
    exact Submodule.smul_mem _ c h

/-- Pairs intertwine natural operators on Hochschild cohomology. -/
theorem yMaps_snd_natural {x : YPair S ι M N} (hx : x ∈ yMaps S ι M N p q r)
    (φ : Module.End k (M.HochschildTotal S)) (ψ : Module.End k (N.HochschildTotal S))
    (h : ∀ f : biHom M N, hochschildHom S M N f ∘ₗ φ = ψ ∘ₗ hochschildHom S M N f) :
    x.2 ∘ₗ scalarEnd ι φ = scalarEnd ι ψ ∘ₗ x.2 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, f, hf, -, rfl⟩ := hx
    refine TensorProduct.ext' fun P v => ?_
    simp only [yPair_apply, LinearMap.comp_apply, scalarEnd_tmul, yTerm_tmul]
    exact congrArg _ (LinearMap.congr_fun (h _) v)
  | zero => simp
  | add x y _ _ hx hy => simp only [Prod.snd_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy]
  | smul c x _ hx => simp only [Prod.smul_snd, LinearMap.smul_comp, LinearMap.comp_smul, hx]

theorem yMaps_fst_natural {x : YPair S ι M N} (hx : x ∈ yMaps S ι M N p q r)
    (φ : Module.End k M.carrier) (ψ : Module.End k N.carrier)
    (h : ∀ f : biHom M N, f.1 ∘ₗ φ = ψ ∘ₗ f.1) :
    x.1 ∘ₗ scalarEnd ι φ = scalarEnd ι ψ ∘ₗ x.1 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, f, hf, -, rfl⟩ := hx
    refine TensorProduct.ext' fun P v => ?_
    simp only [yPair_apply, LinearMap.comp_apply, scalarEnd_tmul, yTerm_tmul]
    exact congrArg _ (LinearMap.congr_fun (h ⟨f, hf.mem_biHom⟩) v)
  | zero => simp
  | add x y _ _ hx hy => simp only [Prod.fst_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy]
  | smul c x _ hx => simp only [Prod.smul_fst, LinearMap.smul_comp, LinearMap.comp_smul, hx]

theorem yMaps_commute_coeffMulX {x : YPair S ι M N} (hx : x ∈ yMaps S ι M N p q r) (c : ι) :
    x.1 ∘ₗ coeffMulX M.carrier c = coeffMulX N.carrier c ∘ₗ x.1 ∧
      x.2 ∘ₗ coeffMulX (M.HochschildTotal S) c = coeffMulX (N.HochschildTotal S) c ∘ₗ x.2 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, f, hf, -, rfl⟩ := hx
    constructor <;>
    · refine TensorProduct.ext' fun P v => ?_
      simp [yPair_apply, coeffMulX, coeffEnd_tmul, yTerm_tmul, mul_left_comm]
  | zero => simp
  | add x y _ _ hx hy =>
    simp [LinearMap.add_comp, LinearMap.comp_add, hx.1, hx.2, hy.1, hy.2]
  | smul a x _ hx => simp [LinearMap.smul_comp, LinearMap.comp_smul, hx.1, hx.2]

theorem yMaps_snd_mem_extensionPiece {x : YPair S ι M N} (hx : x ∈ yMaps S ι M N p q r)
    {a j b : ℤ} {t : MvPolynomial ι k ⊗[k] M.HochschildTotal S}
    (ht : t ∈ extensionPiece (fun a b => M.hochschildPiece S a j b) a b) :
    x.2 t ∈ extensionPiece (fun a b => N.hochschildPiece S a j b) (a + p) (b + q) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, f, hf, -, rfl⟩ := hx
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨m, v, hv, rfl⟩ := ht
      simp only [yPair_apply, yTerm_tmul, MvPolynomial.monomial_mul, one_mul]
      refine monomial_tmul_mem_extensionPiece _ ?_
      have := hochschildHom_mem_hochschildPiece S hf hv
      rw [map_add]
      push_cast
      convert this using 2 <;> ring
    | zero => simp
    | add u w _ _ hu hw => rw [map_add]; exact add_mem hu hw
    | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu
  | zero => simp
  | add x y _ _ hx hy => rw [Prod.snd_add, LinearMap.add_apply]; exact add_mem hx hy
  | smul c x _ hx => rw [Prod.smul_snd, LinearMap.smul_apply]; exact Submodule.smul_mem _ c hx

/-! ### Coefficients -/

theorem yCoeff_eq_zero [DecidableEq ι] {x : YPair S ι M N} (hx : x ∈ yMaps S ι M N p q r)
    {α : ι →₀ ℕ} (hα : α.degree < r) : yCoeff α x.1 = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨β, f, hf, hr, rfl⟩ := hx
    simp only [yPair_apply]
    rw [yCoeff_yTerm, if_neg fun h => by subst h; omega]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

theorem isBimodHom_yCoeff [DecidableEq ι] {x : YPair S ι M N} (hx : x ∈ yMaps S ι M N p q r)
    (α : ι →₀ ℕ) :
    IsBimodHom M N (p + 2 * α.degree) (q - 2 * α.degree) (yCoeff α x.1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨β, f, hf, -, rfl⟩ := hx
    simp only [yPair_apply]
    rw [yCoeff_yTerm]
    split_ifs with h
    · exact h ▸ hf
    · exact IsBimodHom.zero _ _ _ _
  | zero => simpa using IsBimodHom.zero M N _ _
  | add x y _ _ hx hy => simpa using hx.add hy
  | smul c x _ hx => simpa using hx.smul c

variable [Fintype ι] [DecidableEq ι]

theorem mem_finsuppAntidiag_univ_iff {α : ι →₀ ℕ} {r : ℕ} :
    α ∈ (Finset.univ : Finset ι).finsuppAntidiag r ↔ α.degree = r := by
  rw [Finset.mem_finsuppAntidiag]
  simp [Finsupp.degree_eq_sum]

/-- A pair of degree at least `r` is the sum of the terms of its coefficients of degree `r` and
of a pair of degree more than `r`. -/
theorem exists_leading {x : YPair S ι M N} (hx : x ∈ yMaps S ι M N p q r) :
    ∃ L : (ι →₀ ℕ) → biHom M N, (∀ α, α.degree = r → (L α).1 = yCoeff α x.1) ∧
      x - ∑ α ∈ (Finset.univ : Finset ι).finsuppAntidiag r, yPair S α (L α) ∈
        yMaps S ι M N p q (r + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨β, f, hf, hr, rfl⟩ := hx
    refine ⟨fun α => if β = α then ⟨f, hf.mem_biHom⟩ else 0, fun α _ => ?_, ?_⟩
    · simp only [yPair_apply]
      rw [yCoeff_yTerm]
      split_ifs <;> rfl
    · by_cases hβ : β.degree = r
      · rw [Finset.sum_eq_single β (fun α _ h => by dsimp only; rw [if_neg (Ne.symm h), map_zero])
          (fun h => absurd (mem_finsuppAntidiag_univ_iff.mpr hβ) h)]
        dsimp only
        rw [if_pos rfl]
        convert Submodule.zero_mem (yMaps S ι M N p q (r + 1)) using 1
        exact sub_self _
      · rw [Finset.sum_eq_zero fun α hα => by
            dsimp only
            rw [if_neg fun h : β = α => hβ (by rw [h]; exact mem_finsuppAntidiag_univ_iff.mp hα),
              map_zero]]
        convert yPair_mem_yMaps (S := S) (f := ⟨f, hf.mem_biHom⟩) hf
          (by omega : r + 1 ≤ β.degree) using 1
        exact sub_zero _
  | zero =>
    refine ⟨0, fun α _ => by simp, ?_⟩
    convert Submodule.zero_mem (yMaps S ι M N p q (r + 1)) using 1
    simp only [Pi.zero_apply, map_zero, Finset.sum_const_zero]
    exact sub_self _
  | add x y _ _ hx hy =>
    obtain ⟨L, hL, hx⟩ := hx
    obtain ⟨L', hL', hy⟩ := hy
    refine ⟨L + L', fun α hα => by simp [hL α hα, hL' α hα], ?_⟩
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
    convert add_mem hx hy using 1
    abel
  | smul c x _ hx =>
    obtain ⟨L, hL, hx⟩ := hx
    refine ⟨c • L, fun α hα => by simp [hL α hα], ?_⟩
    simp only [Pi.smul_apply, map_smul, ← Finset.smul_sum]
    convert Submodule.smul_mem _ c hx using 1
    exact (smul_sub c _ _).symm

theorem mem_yMaps_succ {x : YPair S ι M N} (hx : x ∈ yMaps S ι M N p q r)
    (h0 : ∀ α : ι →₀ ℕ, α.degree = r → yCoeff α x.1 = 0) :
    x ∈ yMaps S ι M N p q (r + 1) := by
  obtain ⟨L, hL, h⟩ := exists_leading hx
  rw [Finset.sum_eq_zero fun α hα => by
    rw [show L α = 0 from Subtype.ext ((hL α (mem_finsuppAntidiag_univ_iff.mp hα)).trans
      (h0 α (mem_finsuppAntidiag_univ_iff.mp hα))), map_zero]] at h
  convert h using 1
  exact (sub_zero _).symm

/-- The homological degrees of a complex are bounded. -/
def IsHomBounded (M : BimoduleComplex k n) : Prop :=
  ∃ A : ℕ, ∀ a b : ℤ, (A : ℤ) < |b| → M.piece a b = ⊥

omit [Fintype ι] [DecidableEq ι] in
/-- For bounded complexes the maps of a given bidegree have bounded degree in `y`. -/
theorem exists_yMaps_eq_bot (hM : IsHomBounded M) (hN : IsHomBounded N) (q : ℤ) :
    ∃ R : ℕ, ∀ (p : ℤ) (r : ℕ), R ≤ r → yMaps S ι M N p q r = ⊥ := by
  obtain ⟨A, hA⟩ := hM
  obtain ⟨B, hB⟩ := hN
  refine ⟨A + B + q.natAbs + 1, fun p r hr => ?_⟩
  rw [yMaps, Submodule.span_eq_bot]
  rintro x ⟨α, f, hf, hα, rfl⟩
  have h0 : f = 0 := by
    refine Internal.ext_of_isInternal (fun s : ℤ × ℤ => M.piece s.1 s.2) M.isInternal ?_
    rintro ⟨a, b⟩ m hm
    rw [LinearMap.zero_apply]
    by_cases hb : (A : ℤ) < |b|
    · have hm' : m ∈ (⊥ : Submodule k M.carrier) := hA a b hb ▸ hm
      rw [(Submodule.mem_bot k).mp hm', map_zero]
    · have hm' := hf.mem a b m hm
      rw [hB _ _ (by
        have h1 := abs_le.mp (not_lt.mp hb)
        refine lt_abs.mpr (Or.inr ?_)
        omega)] at hm'
      exact (Submodule.mem_bot k).mp hm'
  subst h0
  exact Prod.ext (map_zero _) ((congrArg (yTerm α) (map_zero (hochschildHom S M N))).trans
    (map_zero _))

/-- A pair is determined by its map on `k[y] ⊗ M`. -/
theorem eq_zero_of_fst (hM : IsHomBounded M) (hN : IsHomBounded N) {x : YPair S ι M N}
    (hx : x ∈ yMaps S ι M N p q r) (h : x.1 = 0) : x = 0 := by
  obtain ⟨R, hR⟩ := exists_yMaps_eq_bot (S := S) (ι := ι) hM hN q
  have key : ∀ j, x ∈ yMaps S ι M N p q (r + j) := by
    intro j
    induction j with
    | zero => exact hx
    | succ j ih => exact mem_yMaps_succ ih fun α _ => by rw [h, map_zero]
  have := key R
  rw [hR p (r + R) (by omega)] at this
  exact (Submodule.mem_bot k).mp this

end BimoduleComplex

end Soergel
