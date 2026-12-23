import Canon.Lemmas.Supergeometry.Line.FermionAlongIso
import Canon.Lemmas.Supergeometry.Line.FockAction
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod

/-!
# The Fock module as a quotient of the Clifford algebra of the boundary

The boundary values of the harmonic spinors on a bordism generate a left ideal of the Clifford
algebra of the spinors on its boundary.  The quotient by this ideal, with the line of the closed
components as a factor, is the Fock module of the bordism.

## Main results

* `Supermanifold.LineBordism.exists_isFockModule_boundaryQuotient`: the quotient is a Fock module.
* `Supermanifold.LineBordism.isFockModule_iff_boundaryQuotient`: the Fock modules are the bimodules
  that are isomorphic to it.
-/

open Module TensorProduct
open CliffordAlgebra (ι involute reverse)

noncomputable section

universe u

namespace Supermanifold.LineBordism

section

variable {M₀ M₁ V D F : Type u} [AddCommGroup M₀] [Module ℝ M₀] [AddCommGroup M₁] [Module ℝ M₁]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup D] [Module ℝ D] [AddCommGroup F] [Module ℝ F]
  {Q₀ : QuadraticForm ℝ M₀} {Q₁ : QuadraticForm ℝ M₁} {σ : ℝ}

/-- Linear maps of the Clifford algebra of a sum are equal if they agree on the unit and this is
preserved by the multiplication by vectors of the first summand and, after the grading, by those of
the second. -/
theorem ext_involute {Q : QuadraticForm ℝ (M₁ × M₀)} {f g : CliffordAlgebra Q →ₗ[ℝ] V}
    (h : f 1 = g 1) (h₁ : ∀ a x, f x = g x → f (ι Q (a, 0) * x) = g (ι Q (a, 0) * x))
    (h₀ : ∀ a x, f x = g x → f (ι Q (0, a) * involute x) = g (ι Q (0, a) * involute x)) :
    f = g := by
  have key a x (hx : f x = g x) (hx' : f (involute x) = g (involute x)) :
      f (ι Q a * x) = g (ι Q a * x) := by
    have h := h₀ a.2 _ hx'
    rw [CliffordAlgebra.involute_involute] at h
    rw [← Prod.fst_add_snd a, map_add, add_mul, map_add, map_add, h₁ a.1 x hx, h]
  suffices ∀ x, f x = g x ∧ f (involute x) = g (involute x) from LinearMap.ext fun x => (this x).1
  intro x
  induction x using CliffordAlgebra.left_induction with
  | algebraMap t => simp [Algebra.algebraMap_eq_smul_one, h]
  | add x y hx hy => simp [hx, hy]
  | ι_mul x a hx => simp [key, hx]

/-- If two quadratic spaces act on a vector space from the two sides, the Clifford algebra of their
difference acts on it up to the grading. -/
theorem exists_doubled_apply {l : M₁ →ₗ[ℝ] V →ₗ[ℝ] V} {r : V →ₗ[ℝ] M₀ →ₗ[ℝ] V}
    (hl : ∀ a x, l a (l a x) = Q₁ a • x) (hr : ∀ x a, r (r x a) a = Q₀ a • x)
    (hlr : ∀ a x b, l a (r x b) = r (l a x) b) (hσ : σ * σ = 1) :
    ∃ c : CliffordAlgebra (Q₁.prod (-Q₀)) →ₗ[ℝ] V →ₗ[ℝ] V, (∀ x, c 1 x = x) ∧
      (∀ a y x, c (ι _ (a, 0) * y) x = l a (c y x)) ∧
      (∀ a y x, c (ι _ (0, a) * involute y) x = σ • r (c y x) a) ∧
      ∀ a x, l a.1 x + σ • r x a.2 = 0 → ∀ y, c (y * ι _ a) x = 0 := by
  have h a : doubled σ l r a * doubled σ l r a = algebraMap ℝ _ (Q₁.prod (-Q₀) a) :=
    LinearMap.ext fun x => (doubled_doubled hσ hlr (hl a.1) (hr · a.2) x).trans
      (congrArg (· • x) (sub_eq_add_neg _ _))
  obtain ⟨ρ, hρ⟩ : ∃ ρ : CliffordAlgebra (Q₁.prod (-Q₀)) →ₐ[ℝ] Module.End ℝ (V × V),
      ∀ a, ρ (ι _ a) = doubled σ l r a :=
    ⟨CliffordAlgebra.lift _ ⟨doubled σ l r, h⟩, CliffordAlgebra.lift_ι_apply _ _⟩
  have hα y x : ρ (involute y) (x, 0) = ((ρ y (x, 0)).1, -(ρ y (x, 0)).2) := by
    induction y using CliffordAlgebra.left_induction with
    | algebraMap t => simp
    | add y z hy hz => simp [hy, hz, add_comm]
    | ι_mul y a hy =>
      obtain ⟨a, b⟩ := a
      simp [hρ, hy, doubled_apply, sub_eq_add_neg, add_comm]
  refine ⟨LinearMap.llcomp ℝ V (V × V) V (.fst ℝ V V + .snd ℝ V V) ∘ₗ
    LinearMap.lcomp ℝ (V × V) (.inl ℝ V V) ∘ₗ ρ.toLinearMap, fun x => ?_, fun a y x => ?_,
      fun a y x => ?_, fun ⟨a, b⟩ x h y => ?_⟩
  · simp
  · simp [hρ, doubled_apply, add_comm]
  · simp [hρ, hα, doubled_apply, add_comm]
  · simp [hρ, doubled_apply, h, Prod.mk_zero_zero]

/-- Commuting actions of two quadratic spaces make a vector space a bimodule over their Clifford
algebras. -/
theorem exists_isBimodule {f : M₁ →ₗ[ℝ] Module.End ℝ V} {g : M₀ →ₗ[ℝ] Module.End ℝ V}
    (hf : ∀ a, f a * f a = algebraMap ℝ _ (Q₁ a)) (hg : ∀ a, g a * g a = algebraMap ℝ _ (Q₀ a))
    (hfg : ∀ a b, Commute (f a) (g b)) :
    ∃ (l : CliffordAlgebra Q₁ →ₗ[ℝ] V →ₗ[ℝ] V) (r : V →ₗ[ℝ] CliffordAlgebra Q₀ →ₗ[ℝ] V),
      IsBimodule (.mul ℝ (CliffordAlgebra Q₀)) 1 (.mul ℝ (CliffordAlgebra Q₁)) 1 l r ∧
        (∀ a x, l (ι Q₁ a) x = f a x) ∧ ∀ x a, r x (ι Q₀ a) = g a x := by
  let F := CliffordAlgebra.lift Q₁ ⟨f, hf⟩
  let G := CliffordAlgebra.lift Q₀ ⟨g, hg⟩
  have hFG x y : Commute (F x) (G y) := by
    have hx : F x ∈ Algebra.adjoin ℝ (Set.range f) := CliffordAlgebra.range_lift f hf ▸ ⟨x, rfl⟩
    have hy : G y ∈ Algebra.adjoin ℝ (Set.range g) := CliffordAlgebra.range_lift g hg ▸ ⟨y, rfl⟩
    refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy ?_
    rintro _ ⟨b, rfl⟩
    refine .symm (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx ?_)
    rintro _ ⟨a, rfl⟩
    exact (hfg a b).symm
  exact ⟨F.toLinearMap, (G.toLinearMap ∘ₗ reverse).flip, ⟨by simp, by simp, by simp,
    fun a x b => LinearMap.congr_fun (hFG _ _) x⟩, by simp [F], by simp [G]⟩

/-- Linear maps of a tensor product are equal if they agree on the products with the values of a
surjective map. -/
theorem tensorProduct_ext {C : Type*} {q : C → F} (hq : Function.Surjective q)
    {φ ψ : F ⊗[ℝ] D →ₗ[ℝ] V} (h : ∀ x d, φ (q x ⊗ₜ d) = ψ (q x ⊗ₜ d)) : φ = ψ :=
  TensorProduct.ext' fun x d => by
    obtain ⟨x, rfl⟩ := hq x
    exact h x d

/-! ### The quotient by the left ideal that a set of vectors generates -/

variable {s : Set (M₁ × M₀)} {q : CliffordAlgebra (Q₁.prod (-Q₀)) →ₗ[ℝ] F}
  (hq : Function.Surjective q) (hs : ∀ x, q x = 0 ↔ x ∈ Ideal.span (ι _ '' s))

include hs

theorem map_mul_ι {a} (h : a ∈ s) (x) : q (x * ι _ a) = 0 :=
  (hs _).2 (Ideal.mul_mem_left _ x (Ideal.subset_span ⟨_, h, rfl⟩))

include hq

theorem exists_comp_eq {f : CliffordAlgebra (Q₁.prod (-Q₀)) →ₗ[ℝ] V}
    (hf : ∀ a ∈ s, ∀ x, f (x * ι _ a) = 0) : ∃ g : F →ₗ[ℝ] V, ∀ x, g (q x) = f x := by
  have h x (hx : q x = 0) : f x = 0 := by
    suffices ∀ y, f (y * x) = 0 from (congrArg f (one_mul x)).symm.trans (this 1)
    refine Submodule.span_induction (p := fun x _ => ∀ y, f (y * x) = 0) ?_ (by simp)
      (fun x z _ _ hx hz y => by rw [mul_add, map_add, hx, hz, add_zero])
      (fun a x _ hx y => by rw [smul_eq_mul, ← mul_assoc, hx]) ((hs x).1 hx)
    rintro _ ⟨a, ha, rfl⟩
    exact hf a ha
  obtain ⟨t, ht⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hq)
  refine ⟨f ∘ₗ t, fun x => sub_eq_zero.1 ((map_sub f _ _).symm.trans (h _ ?_))⟩
  rw [map_sub, sub_eq_zero]
  exact LinearMap.congr_fun ht (q x)

theorem exists_end {M : Type u} [AddCommGroup M] [Module ℝ M]
    {t : M →ₗ[ℝ] Module.End ℝ (CliffordAlgebra (Q₁.prod (-Q₀)))}
    (ht : ∀ a ∈ s, ∀ x c, q (t c (x * ι _ a)) = 0) :
    ∃ f : M →ₗ[ℝ] Module.End ℝ (F ⊗[ℝ] D), ∀ a x d, f a (q x ⊗ₜ d) = q (t a x) ⊗ₜ d := by
  obtain ⟨g, hg⟩ := exists_comp_eq hq hs (f := t.flip.compr₂ q) fun a h x =>
    LinearMap.ext fun c => ht a h x c
  exact ⟨LinearMap.rTensorHom D ∘ₗ g.flip, fun a x d =>
    congrArg (· ⊗ₜ d) (LinearMap.congr_fun (hg x) a)⟩

/-- The quotient is a bimodule over the two Clifford algebras. -/
theorem exists_isBimodule_quotient (hσ : σ * σ = 1) :
    ∃ (l : CliffordAlgebra Q₁ →ₗ[ℝ] F ⊗[ℝ] D →ₗ[ℝ] F ⊗[ℝ] D)
      (r : F ⊗[ℝ] D →ₗ[ℝ] CliffordAlgebra Q₀ →ₗ[ℝ] F ⊗[ℝ] D),
      IsBimodule (.mul ℝ (CliffordAlgebra Q₀)) 1 (.mul ℝ (CliffordAlgebra Q₁)) 1 l r ∧
      (∀ a x d, l (ι Q₁ a) (q x ⊗ₜ d) = q (ι _ (a, 0) * x) ⊗ₜ d) ∧
      (∀ a x d, r (q x ⊗ₜ d) (ι Q₀ a) = σ • q (ι _ (0, a) * involute x) ⊗ₜ d) ∧
      ∀ a ∈ s, ∀ d, l (ι Q₁ a.1) (q 1 ⊗ₜ d) + σ • r (q 1 ⊗ₜ d) (ι Q₀ a.2) = 0 := by
  have h a (x : CliffordAlgebra (Q₁.prod (-Q₀))) :
      ι _ a * (ι _ a * x) = Q₁.prod (-Q₀) a • x := by
    rw [← mul_assoc, CliffordAlgebra.ι_sq_scalar, ← Algebra.smul_def]
  have h' a b (x : CliffordAlgebra (Q₁.prod (-Q₀))) :
      ι _ (a, 0) * (ι _ (0, b) * x) = -(ι _ (0, b) * (ι _ (a, 0) * x)) := by
    rw [← mul_assoc, ← mul_assoc, ← neg_mul,
      CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (QuadraticMap.IsOrtho.inl_inr a b)]
  obtain ⟨f, hf⟩ := exists_end hq hs (D := D) (t := LinearMap.mul ℝ _ ∘ₗ ι _ ∘ₗ .inl ℝ _ _)
    fun a h x c => (congrArg q (mul_assoc _ _ _).symm).trans (map_mul_ι hs h _)
  obtain ⟨g, hg⟩ := exists_end hq hs (D := D)
    (t := (LinearMap.mul ℝ _).compl₂ involute.toLinearMap ∘ₗ ι _ ∘ₗ .inr ℝ _ _) fun a h x c => by
      simp [← mul_assoc, map_mul_ι hs h]
  obtain ⟨l, r, hb, hl, hr⟩ := exists_isBimodule (f := f) (g := σ • g) (Q₀ := Q₀) (Q₁ := Q₁)
    (fun a => tensorProduct_ext hq fun x d => by simp [hf, h, TensorProduct.smul_tmul'])
    (fun a => tensorProduct_ext hq fun x d => by
      simp [hg, h, TensorProduct.smul_tmul', smul_smul, hσ])
    fun a b => tensorProduct_ext hq fun x d => by simp [hf, hg, h']
  refine ⟨l, r, hb, by simp [hl, hf], by simp [hr, hg], fun a ha d => ?_⟩
  have h := map_mul_ι hs ha 1
  rw [← Prod.fst_add_snd a, map_add, mul_add, map_add, one_mul, one_mul] at h
  simp [hl, hr, hf, hg, smul_smul, hσ, ← TensorProduct.add_tmul, h]

/-- It is universal among the bimodules with vectors that the generators of the ideal
annihilate. -/
theorem existsUnique_linearMap_quotient (hσ : σ * σ = 1)
    {l : CliffordAlgebra Q₁ →ₗ[ℝ] F ⊗[ℝ] D →ₗ[ℝ] F ⊗[ℝ] D}
    {r : F ⊗[ℝ] D →ₗ[ℝ] CliffordAlgebra Q₀ →ₗ[ℝ] F ⊗[ℝ] D}
    (hl : ∀ a x d, l (ι Q₁ a) (q x ⊗ₜ d) = q (ι _ (a, 0) * x) ⊗ₜ d)
    (hr : ∀ a x d, r (q x ⊗ₜ d) (ι Q₀ a) = σ • q (ι _ (0, a) * involute x) ⊗ₜ d)
    {l' : CliffordAlgebra Q₁ →ₗ[ℝ] V →ₗ[ℝ] V} {r' : V →ₗ[ℝ] CliffordAlgebra Q₀ →ₗ[ℝ] V}
    (hb : IsBimodule (.mul ℝ (CliffordAlgebra Q₀)) 1 (.mul ℝ (CliffordAlgebra Q₁)) 1 l' r')
    {v : D →ₗ[ℝ] V} (hv : ∀ a ∈ s, ∀ d, l' (ι Q₁ a.1) (v d) + σ • r' (v d) (ι Q₀ a.2) = 0) :
    ∃! L : F ⊗[ℝ] D →ₗ[ℝ] V, (∀ a x, L (l (ι Q₁ a) x) = l' (ι Q₁ a) (L x)) ∧
      (∀ x a, L (r x (ι Q₀ a)) = r' (L x) (ι Q₀ a)) ∧ ∀ d, L (q 1 ⊗ₜ d) = v d := by
  have hι {M : Type u} [AddCommGroup M] [Module ℝ M] {Q : QuadraticForm ℝ M} (a) :
      LinearMap.mul ℝ (CliffordAlgebra Q) (ι Q a) (ι Q a) = Q a • 1 :=
    (CliffordAlgebra.ι_sq_scalar Q a).trans (Algebra.algebraMap_eq_smul_one _)
  obtain ⟨c, h1, hcl, hcr, hc⟩ := exists_doubled_apply (l := l' ∘ₗ ι Q₁) (r := r'.compl₂ (ι Q₀))
    (fun a => hb.left_left (hι a)) (fun x a => hb.right_right (hι a) x)
    (fun _ _ _ => hb.2.2.2 _ _ _) hσ
  obtain ⟨g, hg⟩ := exists_comp_eq hq hs (f := LinearMap.lcomp ℝ V v ∘ₗ c)
    fun a ha x => LinearMap.ext fun d => hc a (v d) (hv a ha d) x
  have hg x d : g (q x) d = c x (v d) := LinearMap.congr_fun (hg x) d
  let L := TensorProduct.lift g
  refine ⟨L, ⟨fun a => LinearMap.congr_fun (f := L ∘ₗ l (ι Q₁ a)) (g := l' (ι Q₁ a) ∘ₗ L)
    (tensorProduct_ext hq fun x d => ?_), fun x a => LinearMap.congr_fun
      (f := L ∘ₗ r.flip (ι Q₀ a)) (g := r'.flip (ι Q₀ a) ∘ₗ L)
      (tensorProduct_ext hq fun x d => ?_) x, fun d => ?_⟩,
    fun L' hL => tensorProduct_ext hq fun x d => ?_⟩
  · simp [L, hl, hg, hcl]
  · simp [L, hr, hg, hcr, smul_smul, hσ]
  · simp [L, hg, h1]
  · refine (LinearMap.congr_fun (f := L' ∘ₗ (TensorProduct.mk ℝ F D).flip d ∘ₗ q)
      (g := c.flip (v d)) (ext_involute ?_ (fun a x h => ?_) fun a x h => ?_) x).trans
        (hg x d).symm
    · simp [hL.2.2, h1]
    · have h : L' (q x ⊗ₜ d) = c x (v d) := h
      simp [hcl, ← hl, hL.1, h]
    · have h : L' (q x ⊗ₜ d) = c x (v d) := h
      have e : q (ι _ (0, a) * involute x) ⊗ₜ d = σ • r (q x ⊗ₜ d) (ι Q₀ a) := by
        rw [hr, smul_smul, hσ, one_smul]
      refine (congrArg L' e).trans ?_
      simp [hcr, hL.2.1, h]

end

variable {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁}
  {Q₀ : QuadraticForm ℝ Y₀.Spinor} {Q₁ : QuadraticForm ℝ Y₁.Spinor} {k : ℕ}

/-- The Clifford algebra of the spinors on the boundary of a bordism, modulo the left ideal that the
boundary values of harmonic spinors generate, is the Fock module, with the line of the closed
components as a factor.  The incoming end is reversed in the boundary, so that the form is
`Q₁ - Q₀`.  The spinors at the outgoing end act by multiplication, and those at the incoming end act
from the right by multiplication, up to the sign of the grading.  The vacua are the classes of `1`.
The dimension `k` is finite by `Supermanifold.LineBordism.finiteDimensional_closedSpinors`. -/
theorem exists_isFockModule_boundaryQuotient (h₀ : Y₀.IsGreenForm Q₀) (h₁ : Y₁.IsGreenForm Q₁)
    (hk : Module.rank ℝ B.closedSpinors = k) :
    ∃ l r, B.IsFockModule (.mul ℝ _) 1 (ι Q₀) (.mul ℝ _) 1 (ι Q₁) l r
        (TensorProduct.mk ℝ (CliffordAlgebra (Q₁.prod (-Q₀)) ⧸
          Ideal.span (ι (Q₁.prod (-Q₀)) '' {a | B.IsBoundaryValue a.1 a.2}))
            (B.closedSpinors [⋀^Fin k]→ₗ[ℝ] ℝ) (Submodule.Quotient.mk 1)) ∧
      (∀ a x d, l (ι Q₁ a) (Submodule.Quotient.mk x ⊗ₜ d) =
        Submodule.Quotient.mk (ι _ (a, 0) * x) ⊗ₜ d) ∧
      ∀ a x d, r (Submodule.Quotient.mk x ⊗ₜ d) (ι Q₀ a) =
        (-1 : ℝ) ^ (k + 1) • Submodule.Quotient.mk (ι _ (0, a) * involute x) ⊗ₜ d := by
  have hσ : (-1 : ℝ) ^ (k + 1) * (-1) ^ (k + 1) = 1 := by
    rw [← pow_add, Even.neg_one_pow ⟨k + 1, rfl⟩]
  have hv {W : Type u} [AddCommGroup W] [Module ℝ W] {x y : W} :
      x + (-1 : ℝ) ^ (k + 1) • y = 0 ↔ x = (-1 : ℤ) ^ k • y := by
    rw [Fock.Pieces.neg_one_pow_zsmul, pow_succ, mul_neg_one, neg_smul, add_neg_eq_zero]
  let I := Ideal.span (ι (Q₁.prod (-Q₀)) '' {a | B.IsBoundaryValue a.1 a.2})
  let q : CliffordAlgebra (Q₁.prod (-Q₀)) →ₗ[ℝ] CliffordAlgebra (Q₁.prod (-Q₀)) ⧸ I :=
    I.mkQ.restrictScalars ℝ
  have hq : Function.Surjective q := Submodule.Quotient.mk_surjective I
  have hs x : q x = 0 ↔ x ∈ I := Submodule.Quotient.mk_eq_zero I
  have key := exists_isBimodule_quotient (D := B.closedSpinors [⋀^Fin k]→ₗ[ℝ] ℝ) hq hs hσ
  obtain ⟨l, r, hb, hl, hr, h⟩ := key
  refine ⟨l, r, ⟨h₀.isCliffordAlgebra, h₁.isCliffordAlgebra, hk, hb,
    fun d a₁ a₀ ha => hv.1 (h (a₁, a₀) ha d), fun {W} _ _ l' r' hW v hv' => ?_⟩, hl, hr⟩
  have key := existsUnique_linearMap_quotient hq hs hσ hl hr hW fun a ha d => hv.2 (hv' d _ _ ha)
  obtain ⟨L, hL, hu⟩ := key
  exact ⟨L, ⟨hb.map_left hW h₁.isCliffordAlgebra hL.1, hb.map_right hW h₀.isCliffordAlgebra hL.2.1,
    hL.2.2⟩, fun L' hL' => hu L' ⟨fun _ => hL'.1 _, fun _ _ => hL'.2.1 _ _, hL'.2.2⟩⟩

/-- A bimodule is the Fock module of a bordism if and only if it is isomorphic to the Clifford
algebra of the spinors on the boundary, which has the form `Q₁ - Q₀`, modulo the left ideal that the
boundary values of harmonic spinors generate, with the line of the closed components as a factor. -/
theorem isFockModule_iff_boundaryQuotient (h₀ : Y₀.IsGreenForm Q₀) (h₁ : Y₁.IsGreenForm Q₁)
    (hk : Module.rank ℝ B.closedSpinors = k) {V : Type u} [AddCommGroup V] [Module ℝ V]
    {l : CliffordAlgebra Q₁ →ₗ[ℝ] V →ₗ[ℝ] V} {r : V →ₗ[ℝ] CliffordAlgebra Q₀ →ₗ[ℝ] V}
    (hb : IsBimodule (.mul ℝ _) 1 (.mul ℝ _) 1 l r)
    {v : (B.closedSpinors [⋀^Fin k]→ₗ[ℝ] ℝ) →ₗ[ℝ] V} :
    B.IsFockModule (.mul ℝ _) 1 (ι Q₀) (.mul ℝ _) 1 (ι Q₁) l r v ↔
      ∃ e : (CliffordAlgebra (Q₁.prod (-Q₀)) ⧸ Ideal.span (ι (Q₁.prod (-Q₀)) ''
          {a | B.IsBoundaryValue a.1 a.2})) ⊗[ℝ] (B.closedSpinors [⋀^Fin k]→ₗ[ℝ] ℝ) ≃ₗ[ℝ] V,
        (∀ d, e (Submodule.Quotient.mk 1 ⊗ₜ d) = v d) ∧
        (∀ a x d, e (Submodule.Quotient.mk (ι _ (a, 0) * x) ⊗ₜ d) =
          l (ι Q₁ a) (e (Submodule.Quotient.mk x ⊗ₜ d))) ∧
        ∀ a x d, (-1 : ℝ) ^ (k + 1) • e (Submodule.Quotient.mk (ι _ (0, a) * involute x) ⊗ₜ d) =
          r (e (Submodule.Quotient.mk x ⊗ₜ d)) (ι Q₀ a) := by
  have key := exists_isFockModule_boundaryQuotient h₀ h₁ hk
  obtain ⟨l', r', h, hl, hr⟩ := key
  constructor
  · intro h'
    have key := h.existsUnique_linearEquiv h'
    obtain ⟨e, he, -⟩ := key
    refine ⟨e, he.2.2, fun a x d => ?_, fun a x d => ?_⟩
    · exact (congrArg e (hl a x d)).symm.trans (he.1 _ _)
    · exact (map_smul e _ _).symm.trans ((congrArg e (hr a x d)).symm.trans (he.2.1 _ _))
  · rintro ⟨e, he, he₁, he₀⟩
    have hq := Submodule.Quotient.mk_surjective
      (Ideal.span (ι (Q₁.prod (-Q₀)) '' {a | B.IsBoundaryValue a.1 a.2}))
    have hl' := h.2.2.2.1.map_left (L := e.toLinearMap) hb h₁.isCliffordAlgebra fun a =>
      LinearMap.congr_fun (f := e.toLinearMap ∘ₗ l' (ι Q₁ a)) (g := l (ι Q₁ a) ∘ₗ e.toLinearMap)
        (tensorProduct_ext hq fun x d => (congrArg e (hl a x d)).trans (he₁ a x d))
    have hr' := h.2.2.2.1.map_right (L := e.toLinearMap) hb h₀.isCliffordAlgebra fun x a =>
      LinearMap.congr_fun (f := e.toLinearMap ∘ₗ r'.flip (ι Q₀ a))
        (g := r.flip (ι Q₀ a) ∘ₗ e.toLinearMap) (tensorProduct_ext hq fun x d =>
          (congrArg e (hr a x d)).trans ((map_smul e _ _).trans (he₀ a x d))) x
    have key := h.congr (m₀' := .mul ℝ _) (m₁' := .mul ℝ _) (.refl ℝ _) (.refl ℝ _) e
      (fun _ _ => rfl) (fun _ _ => rfl) hl' hr'
    have hv : e.toLinearMap ∘ₗ TensorProduct.mk ℝ _ _ (Submodule.Quotient.mk 1) = v :=
      LinearMap.ext he
    exact hv ▸ key

end Supermanifold.LineBordism

end
