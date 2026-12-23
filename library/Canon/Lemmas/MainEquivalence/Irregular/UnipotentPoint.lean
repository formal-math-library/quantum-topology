import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentBracket
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Radical
import Canon.Lemmas.MainEquivalence.Nilpotency.TorusPart
import Canon.Lemmas.MainEquivalence.Torsors.OppositeCoweights

/-!
# The universal point of the unipotent radical

The positive root points give coordinates on the unipotent radical `N` of a Borel subgroup.  Right
translation by the vector of a positive root is a derivation of the functions on `N`.  The torus
gives weights to the coordinates, and the derivation lowers them.  So it is locally nilpotent, and
if the root is simple, it is constant on the coordinates of the simple roots.

## Main definitions

* `SatakeTheory.MainEquivalence.unipotentPoint`: the universal point of `N`.
* `SatakeTheory.MainEquivalence.unipotentCharacter`: the sum of the coordinates of the simple roots.

## Main results

* `SatakeTheory.MainEquivalence.exists_derivation_of_root`: the derivation of a positive root.
* `SatakeTheory.MainEquivalence.exists_derivation_unipotentPoint`: those of the simple roots.
-/

noncomputable section

universe u

open HopfAlgebra MvPolynomial
open TrivSqZeroExt (inl inr fst_inl fst_inr snd_inl snd_inr)
open Multiplicative (ofAdd)

/-- A derivation that lowers positive weights of the variables by `m` is locally nilpotent, and
constant on the variables of weight `m`. -/
theorem Derivation.exists_iterate_eq_zero_of_rescale {k σ : Type*} [Field k] [CharZero k]
    {w : σ → ℕ} (hw : ∀ i, w i ≠ 0) {r : MvPolynomial σ k → MvPolynomial σ k}
    (hr : ∀ p d, coeff d (r p) = 2 ^ Finsupp.weight w d * coeff d p)
    {δ : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)} {m : ℕ} (hm : m ≠ 0)
    (hδ : ∀ p, (2 : k) ^ m • r (δ p) = δ (r p)) :
    (∀ p, ∃ n, δ^[n] p = 0) ∧ ∀ i, w i = m → δ (X i) = C (constantCoeff (δ (X i))) := by
  classical
  have h2 {a b : ℕ} (h : (2 : k) ^ a = 2 ^ b) : a = b :=
    Nat.pow_right_injective le_rfl (by exact_mod_cast h)
  -- the weights of the monomials
  have h0 {p : MvPolynomial σ k} {t : ℕ} (h : (2 : k) ^ m • r p = (2 : k) ^ t • p) (d)
      (hd : coeff d p ≠ 0) : m + Finsupp.weight w d = t := by
    have h1 := congrArg (coeff d) h
    rw [coeff_smul, coeff_smul, hr, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_add] at h1
    exact h2 (mul_right_cancel₀ hd h1)
  have key (t : ℕ) : ∀ p, r p = (2 : k) ^ t • p → ∃ n, δ^[n] p = 0 := by
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro p hp
      have h1 := hδ p
      rw [hp, map_smul] at h1
      by_cases ht : t < m
      · refine ⟨1, MvPolynomial.ext _ _ fun d ↦ ?_⟩
        by_contra hd
        have := h0 h1 d hd
        omega
      · obtain ⟨n, hn⟩ := ih (t - m) (by omega) (δ p) (by
          rw [← Nat.add_sub_of_le (not_lt.1 ht), pow_add, mul_smul] at h1
          exact smul_right_injective _ (pow_ne_zero m two_ne_zero) h1)
        exact ⟨n + 1, hn⟩
  refine ⟨fun p ↦ ?_, fun i hi ↦ ?_⟩
  · induction p using MvPolynomial.induction_on' with
    | monomial d a =>
      refine key (Finsupp.weight w d) _ (MvPolynomial.ext _ _ fun d' ↦ ?_)
      rw [hr, coeff_smul, smul_eq_mul, coeff_monomial]
      split_ifs with h
      · rw [h]
      · rw [mul_zero, mul_zero]
    | add p q hp hq =>
      obtain ⟨n, hn⟩ := hp
      obtain ⟨n', hn'⟩ := hq
      refine ⟨n + n', ?_⟩
      rw [iterate_map_add δ, add_comm n, Function.iterate_add_apply, hn, iterate_map_zero,
        add_comm n', Function.iterate_add_apply, hn', iterate_map_zero, add_zero]
  · have h1 := hδ (X i)
    rw [show r (X i) = (2 : k) ^ m • X i from MvPolynomial.ext _ _ fun d ↦ by
      rw [hr, coeff_smul, smul_eq_mul, coeff_X]
      split_ifs with h
      · rw [← h, Finsupp.weight_single, one_smul, hi]
      · rw [mul_zero, mul_zero], map_smul] at h1
    refine MvPolynomial.ext _ _ fun d ↦ ?_
    rw [coeff_C]
    split_ifs with h
    · rw [← h, constantCoeff_eq]
    · by_contra hd
      have h3 := h0 h1 d hd
      exact h (Finsupp.ext fun l ↦ by
        have := Finsupp.le_weight w (hw l) d
        rw [Finsupp.zero_apply]
        omega)

namespace HopfAlgebra.CellDatum

/-- The coefficients of a rescaled polynomial. -/
theorem coeff_rescalePoly {k X σ : Type*} [Field k] [AddCommGroup X] (γ : σ → X)
    (s : Multiplicative X →* k) (p : MvPolynomial σ k) (d : σ →₀ ℕ) :
    coeff d (rescalePoly γ s p) = (d.prod fun l n ↦ s (ofAdd (γ l)) ^ n) * coeff d p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq, mul_add]
  | monomial e a =>
    have h : rescalePoly γ s (monomial e a) =
        monomial e ((e.prod fun l n ↦ s (ofAdd (γ l)) ^ n) * a) := by
      rw [rescalePoly, aeval_monomial, monomial_eq (a := _ * a)]
      simp only [mul_pow, Finset.prod_mul_distrib, map_mul, Finsupp.prod, map_prod, map_pow,
        algebraMap_eq]
      ring
    rw [h, coeff_monomial, coeff_monomial]
    split_ifs with hd
    · rw [hd]
    · rw [mul_zero]

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) {R : Type*} [CommRing R] [Algebra k R]

/-- A product of root points of the right half of a big cell. -/
theorem prod_x_eq_cellPt {a : ι → R} (ha : ∀ i ∉ D.lpos, a i = 0) :
    (D.lpos.map fun i ↦ D.x i (a i)).prod = D.cellPt 1 a := by
  refine Eq.symm ?_
  rw [cellPt, cellPoint, torusPoint_one, mul_one, List.prod_eq_one, one_mul]
  · rfl
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
  rw [ha i ((D.mem_lneg_iff i).1 hi)]
  exact (D.isRootHom i).rootPoint_zero

end HopfAlgebra.CellDatum

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι Λ Y : Type u} [AddCommGroup Λ]
  [AddCommGroup Y] (D : CellDatum k H ι Λ Y) (b : D.P.Base)

open Classical in
/-- The universal point of the unipotent radical of a Borel subgroup. -/
def unipotentPoint : Points k H (MvPolynomial {i // b.IsPos i} k) :=
  (D.lpos.map fun i => if hi : b.IsPos i then D.x i (MvPolynomial.X ⟨i, hi⟩) else 1).prod

/-- The sum of its coordinates at the simple roots. -/
def unipotentCharacter : MvPolynomial {i // b.IsPos i} k :=
  ∑ i : b.support, MvPolynomial.X ⟨i, b.isPos_of_mem_support i.2⟩

variable {D b} (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) [CharZero k] [IsAlgClosed k]
  [Algebra.FiniteType k H] [Finite ι] [Module.Free ℤ Λ]
  {φ : H →ₐc[k] AddMonoidAlgebra k Λ} (F₀ : RootDecomposition φ D.P) (hφ : D.torus = φ)

include hlpos F₀ hφ in
/-- **The derivation of a positive root**: right translation by its vector.  It has the weight of
the root under the torus. -/
theorem exists_derivation_of_root {j : ι} (hj : b.IsPos j) {v : PointDerivation k H} {e : k}
    (hv : ∀ h, PointDerivation.toForm k H v h = e * (D.root j h).coeff 1) :
    ∃ δ : Derivation k (MvPolynomial {i // b.IsPos i} k) (MvPolynomial {i // b.IsPos i} k),
      (∀ h, δ ((unipotentPoint D b).val.ofConv h) =
        (unipotentPoint D b).val.ofConv (PointDerivation.leftInvariant v h)) ∧
      (∀ i : {i // b.IsPos i}, constantCoeff (δ (X i)) =
        open Classical in if i.1 = j then e else 0) ∧
      ∀ (s : Multiplicative Λ →* k) p, s (ofAdd (D.P.root j)) •
        CellDatum.rescalePoly (fun i : {i // b.IsPos i} ↦ D.P.root i) s (δ p) =
          δ (CellDatum.rescalePoly (fun i : {i // b.IsPos i} ↦ D.P.root i) s p) := by
  classical
  let c : ι → MvPolynomial {i // b.IsPos i} k := fun i ↦ if hi : b.IsPos i then X ⟨i, hi⟩ else 0
  have hc (i : ι) (hi : b.IsPos i) : c i = X ⟨i, hi⟩ := dif_pos hi
  have hc0 (i : ι) (hi : i ∉ D.lpos) : c i = 0 := dif_neg (mt (hlpos i).2 hi)
  have hz : unipotentPoint D b = D.cellPt 1 c := by
    rw [← D.prod_x_eq_cellPt hc0]
    refine congrArg List.prod (List.map_congr_left fun i hi ↦ ?_)
    rw [dif_pos ((hlpos i).1 hi), hc]
  let g : Points k H (DualNumber (MvPolynomial {i // b.IsPos i} k)) :=
    pointsMap k H (inlAlgHom k _) (D.cellPt 1 c) * D.x j (inr (C e))
  -- the coordinates of the translate
  obtain ⟨a, ha, hg⟩ : ∃ a : ι → DualNumber (MvPolynomial {i // b.IsPos i} k),
      (∀ i ∉ D.lpos, a i = 0) ∧ D.cellPt 1 a = g := by
    have := isHopfIdeal_generatedIdeal (F₀.rootSpan {i | b.IsPos i})
    have hJ (i : ι) (hi : b.IsPos i) (r : DualNumber (MvPolynomial {i // b.IsPos i} k)) :
        ∀ x ∈ F₀.radicalIdeal b, (D.x i r).toAlgHom x = 0 :=
      fun x hx ↦ D.x_apply_eq_zero F₀ hφ b hi r hx
    have h1 : ∀ x ∈ F₀.radicalIdeal b,
        (pointsMap k H (inlAlgHom k _) (D.cellPt 1 c)).toAlgHom x = 0 := by
      rw [← D.prod_x_eq_cellPt hc0, map_list_prod, List.map_map]
      refine List.prod_induction (fun p ↦ ∀ x ∈ F₀.radicalIdeal b, Points.toAlgHom p x = 0)
        (fun p q hp hq x hx ↦ HopfPoint.mul_apply_eq_zero _ hp hq hx) (fun x hx ↦ ?_)
        fun p hp ↦ ?_
      · rw [Points.toAlgHom_one_apply, show Coalgebra.counit (R := k) x = 0 from
          generatedIdeal_le_ker_counit _ hx, map_zero]
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
        rw [Function.comp_apply, D.map_x]
        exact hJ i ((hlpos i).1 hi) _
    obtain ⟨a, ha⟩ := D.exists_pos_eq F₀ hφ b hlpos (g := g) fun x hx ↦
      HopfPoint.mul_apply_eq_zero _ h1 (hJ j hj _) hx
    refine ⟨fun i ↦ if i ∈ D.lpos then a i else 0, fun i hi ↦ if_neg hi, ?_⟩
    rw [← D.prod_x_eq_cellPt fun i hi ↦ if_neg hi, ha]
    exact congrArg List.prod (List.map_congr_left fun i hi ↦ by rw [if_pos hi])
  have hmap {S : Type u} [CommRing S] [Algebra k S]
      (f : DualNumber (MvPolynomial {i // b.IsPos i} k) →ₐ[k] S) :
      D.cellPt 1 (fun i ↦ f (a i)) =
        D.cellPt 1 (fun i ↦ f (inl (c i))) * D.x j (f (inr (C e))) := by
    have h := congrArg (pointsMap k H f) hg
    rwa [map_mul, D.map_x, D.map_cellPt, D.map_cellPt, D.map_cellPt, MonoidHom.comp_one,
      MonoidHom.comp_one, MonoidHom.comp_one] at h
  have hfst (i : ι) : (a i).fst = c i := by
    have h := hmap (fstAlgHom k _)
    simp only [fstAlgHom_apply, fst_inl, fst_inr, D.x_zero, mul_one] at h
    exact congrFun (D.cellPoint_inj h).2 i
  -- a change of variables
  let f (r : MvPolynomial {i // b.IsPos i} k →ₐ[k] MvPolynomial {i // b.IsPos i} k) (q : k) :
      DualNumber (MvPolynomial {i // b.IsPos i} k) →ₐ[k]
        DualNumber (MvPolynomial {i // b.IsPos i} k) :=
    DualNumber.lift ⟨((inlAlgHom k _).comp r, inr (C q)), by simp, fun _ ↦ Commute.all _ _⟩
  have hf (r q) (x : DualNumber (MvPolynomial {i // b.IsPos i} k)) :
      f r q x = inl (r x.fst) + inr (q • r x.snd) := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [f, DualNumber.lift_apply_apply]
    · simp [f, DualNumber.lift_apply_apply, smul_eq_C_mul, mul_comm]
  have h0 (i : ι) : constantCoeff (a i).snd = if i = j then e else 0 := by
    have h := hmap (f ((Algebra.ofId k _).comp (aeval 0)) 1)
    have hc1 (i : ι) : constantCoeff (c i) = 0 := by
      by_cases hi : b.IsPos i
      · rw [hc i hi, constantCoeff_X]
      · rw [hc0 i (mt (hlpos i).1 hi), map_zero]
    have h1 : D.cellPt 1 (fun i ↦ f ((Algebra.ofId k _).comp (aeval 0)) 1 (inl (c i))) = 1 := by
      rw [← D.cellPt_one_zero]
      congr 1
      funext i
      simp [hf, hc1]
    rw [h1, one_mul, ← D.cellPt_single] at h
    have h2 := congrArg (fun x ↦ constantCoeff (TrivSqZeroExt.snd x))
      (congrFun (D.cellPoint_inj h).2 i)
    by_cases hi : i = j
    · subst hi
      simpa [hf] using h2
    · simpa [hf, hi] using h2
  have hr (s : Multiplicative Λ →* k) (i : ι) : s (ofAdd (D.P.root j)) •
      CellDatum.rescalePoly (fun i : {i // b.IsPos i} ↦ D.P.root i) s (a i).snd =
        s (ofAdd (D.P.root i)) • (a i).snd := by
    set r := CellDatum.rescalePoly (fun i : {i // b.IsPos i} ↦ D.P.root i) s
    have h := hmap (f r (s (ofAdd (D.P.root j))))
    set s' : Multiplicative Λ →* DualNumber (MvPolynomial {i // b.IsPos i} k) :=
      (algebraMap k _).toMonoidHom.comp s with hs'
    have h1 : D.cellPt 1 (fun i ↦ f r (s (ofAdd (D.P.root j))) (a i)) =
        D.cellPt 1 fun i ↦ s' (ofAdd (D.P.root i)) * a i := by
      have h2 : D.tor s' * g * (D.tor s')⁻¹ =
          (D.tor s' * pointsMap k H (inlAlgHom k _) (D.cellPt 1 c) * (D.tor s')⁻¹) *
            (D.tor s' * D.x j (inr (C e)) * (D.tor s')⁻¹) := by
        simp only [g]
        group
      rw [h, ← D.tor_cellPt, hg, h2, D.map_cellPt, MonoidHom.comp_one, D.tor_cellPt, D.tor_x]
      refine congrArg₂ (· * ·) (congrArg _ (funext fun i ↦ ?_)) (congrArg _ ?_)
      · by_cases hi : b.IsPos i
        · rw [hc i hi]
          refine TrivSqZeroExt.ext ?_ ?_ <;>
            simp [hf, hs', r, CellDatum.rescalePoly, TrivSqZeroExt.algebraMap_eq_inl',
              algebraMap_eq]
        · rw [hc0 i (mt (hlpos i).1 hi), map_zero, mul_zero]
          exact map_zero _
      · refine TrivSqZeroExt.ext ?_ ?_ <;>
          simp [hf, hs', TrivSqZeroExt.algebraMap_eq_inl', algebraMap_eq, smul_eq_C_mul, mul_comm]
    have h3 := congrArg TrivSqZeroExt.snd (congrFun (D.cellPoint_inj h1).2 i)
    simpa [hf, hs', TrivSqZeroExt.algebraMap_eq_inl', algebraMap_eq, smul_eq_C_mul] using h3
  let θ : MvPolynomial {i // b.IsPos i} k →ₐ[k] DualNumber (MvPolynomial {i // b.IsPos i} k) :=
    aeval fun i ↦ a i
  have hθ (p) : (θ p).fst = p := by
    refine DFunLike.congr_fun (?_ : (fstAlgHom k _).comp θ = AlgHom.id k _) p
    exact MvPolynomial.algHom_ext fun i ↦ by simp [θ, hfst, hc _ i.2]
  let δ : Derivation k (MvPolynomial {i // b.IsPos i} k) (MvPolynomial {i // b.IsPos i} k) :=
    .mk' ((TrivSqZeroExt.sndHom _ _).restrictScalars k ∘ₗ θ.toLinearMap) fun p q ↦ by
      simp [hθ, mul_comm]
  have hθz : pointsMap k H θ (unipotentPoint D b) = g := by
    rw [hz, D.map_cellPt, MonoidHom.comp_one, ← hg]
    congr 1
    funext i
    by_cases hi : i ∈ D.lpos
    · rw [hc i ((hlpos i).1 hi)]
      exact aeval_X _ _
    · rw [hc0 i hi, ha i hi, map_zero]
  refine ⟨δ, fun h ↦ ?_, fun i ↦ ?_, fun s p ↦ ?_⟩
  · have h1 := congrArg (fun g ↦ (Points.toAlgHom g h).snd) hθz
    refine h1.trans ?_
    change (((g.toConvForm).ofConv h).snd : MvPolynomial {i // b.IsPos i} k) = _
    rw [Points.toConvForm_mul, LinearMap.convMul_apply, PointDerivation.leftInvariant_apply, hz]
    induction Coalgebra.comul (R := k) h with
    | zero => simp
    | add x y hx hy => simp only [map_add, TrivSqZeroExt.snd_add, hx, hy]
    | tmul x y =>
      have h2 : TrivSqZeroExt.snd ((D.x j (inr (C e) : DualNumber
          (MvPolynomial {i // b.IsPos i} k))).toAlgHom y) = C (PointDerivation.toForm k H v y) := by
        rw [CellDatum.x, rootPoint, Points.toAlgHom_ofAlgHom, AlgHom.comp_apply, hv,
          ← zero_add (inr (C e) : DualNumber (MvPolynomial {i // b.IsPos i} k)),
          Polynomial.aeval_add_of_sq_eq_zero _ _ _ (by simp [sq])]
        simp [← Polynomial.coeff_zero_eq_aeval_zero', Polynomial.coeff_derivative,
          TrivSqZeroExt.algebraMap_eq_inl', algebraMap_eq]
      rw [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul, map_smul, smul_eq_C_mul, ← h2, mul_comm (TrivSqZeroExt.snd _)]
      change TrivSqZeroExt.snd (inl ((D.cellPt 1 c).toAlgHom x) *
        (D.x j (inr (C e) : DualNumber (MvPolynomial {i // b.IsPos i} k))).toAlgHom y) = _
      rw [TrivSqZeroExt.snd_mul, snd_inl, fst_inl, smul_zero, add_zero]
      rfl
  · refine Eq.trans ?_ (h0 i)
    exact congrArg (fun x ↦ constantCoeff (TrivSqZeroExt.snd x)) (aeval_X _ _)
  · set r := CellDatum.rescalePoly (fun i : {i // b.IsPos i} ↦ D.P.root i) s with hr'
    have h : (f r (s (ofAdd (D.P.root j)))).comp θ = θ.comp r := by
      refine MvPolynomial.algHom_ext fun i ↦ TrivSqZeroExt.ext (by simp [hf, hθ]) ?_
      have h1 : r (X i) = s (ofAdd (D.P.root i)) • X i := by
        simp [hr', CellDatum.rescalePoly, smul_eq_C_mul]
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hf, h1, map_smul, TrivSqZeroExt.snd_add, snd_inl,
        snd_inr, zero_add, TrivSqZeroExt.snd_smul, show θ (X i) = a i from aeval_X _ _, hr]
    refine Eq.trans ?_ (congrArg TrivSqZeroExt.snd (DFunLike.congr_fun h p))
    rw [AlgHom.comp_apply, hf, TrivSqZeroExt.snd_add, snd_inl, snd_inr, zero_add]
    rfl

variable {b' : D.P.Base} (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i)

include hlpos hb' F₀ hφ in
/-- **The derivations of the simple roots** are locally nilpotent and have a constant non-zero value
at the character. -/
theorem exists_derivation_unipotentPoint (F : TriangularFrame D.torus b') :
    ∃ δ : b'.support → Derivation k (MvPolynomial {i // b.IsPos i} k) (MvPolynomial _ k),
      (∀ i x, ∃ n, (δ i)^[n] x = 0) ∧ (∀ i h, δ i ((unipotentPoint D b).val.ofConv h) =
        (unipotentPoint D b).val.ofConv (PointDerivation.leftInvariant (F.f i) h)) ∧
          ∀ i, ∃ a : kˣ, δ i (unipotentCharacter D b) = algebraMap k _ a := by
  classical
  subst hφ
  have hf (i : b'.support) : ∃ e : k, e ≠ 0 ∧ ∀ h, PointDerivation.toForm k H (F.f i) h =
      e * (D.root (D.opp i) h).coeff 1 := by
    let ξ : PointDerivation k H := PointDerivation.mk ((D.isRootHom (D.opp i)).rootTangent k).1
      ((D.isRootHom (D.opp i)).rootTangent k).2
    have hξ (h : H) : PointDerivation.toForm k H ξ h = (D.root (D.opp i) h).coeff 1 :=
      (D.isRootHom (D.opp i)).coe_rootTangent h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (F₀.mem_span_rootVec ((D.isRootHom (D.opp i)).lie_torusLie hξ))
    obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.1 (F₀.mem_span_rootVec (i := D.opp i)
      (ξ := F.f i) fun l ↦ by simp [F.lie_torus_f])
    have hc0 : c ≠ 0 := by
      rintro rfl
      obtain ⟨a, ha⟩ := (D.isRootHom (D.opp i)).1 Polynomial.X
      have := hξ a
      rw [← hc, ha] at this
      simp at this
    have hc0' : c' ≠ 0 := by
      rintro rfl
      have h1 := F.lie_e_f i i
      rw [← hc', zero_smul, lie_zero, if_pos rfl] at h1
      have h2 := DFunLike.congr_fun (torusLieHom_injective D.torus F.surjective
        (h1.symm.trans (map_zero (torusLieHom D.torus)).symm)) (D.P.root i)
      simp [corootMap_apply] at h2
    refine ⟨c' / c, div_ne_zero hc0' hc0, fun h ↦ ?_⟩
    rw [← hξ, ← hc, ← hc', map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ hc0]
  have hpos (i : b'.support) : D.opp i ∈ b.support :=
    RootPairing.Base.reflectionPerm_mem_support (b := b') (b' := b)
      (fun i ↦ by rw [hb', not_not]) i.2
  choose e he hfe using hf
  choose δ hδ h0 hs using fun i ↦
    exists_derivation_of_root hlpos F₀ rfl (b.isPos_of_mem_support (hpos i)) (hfe i)
  let s : Multiplicative Λ →* k := cocharacterPoint
    (D.P.toLinearMap.flip (∑ᶠ (j) (_ : b.IsPos j), D.P.coroot j)) (Units.mk0 2 two_ne_zero)
  let w (i : {i // b.IsPos i}) : ℕ := (2 * b.height i).toNat
  have hw (i : {i // b.IsPos i}) : (w i : ℤ) = 2 * b.height i :=
    Int.toNat_of_nonneg (mul_nonneg zero_le_two i.2.le)
  have hsw (i : {i // b.IsPos i}) : s (ofAdd (D.P.root i)) = 2 ^ w i := by
    change ((Units.mk0 (2 : k) two_ne_zero ^ D.P.toLinearMap (D.P.root i)
      (∑ᶠ (j) (_ : b.IsPos j), D.P.coroot j) : kˣ) : k) = _
    rw [b.toLinearMap_root_sum_posCoroot, ← hw, zpow_natCast, Units.val_pow_eq_pow_val,
      Units.val_mk0]
  have hw2 {i : ι} (hi : i ∈ b.support) : w ⟨i, b.isPos_of_mem_support hi⟩ = 2 := by
    have := hw ⟨i, b.isPos_of_mem_support hi⟩
    rw [b.height_one_of_mem_support hi] at this
    omega
  have key (i : b'.support) := Derivation.exists_iterate_eq_zero_of_rescale (w := w)
    (r := CellDatum.rescalePoly (fun i : {i // b.IsPos i} ↦ D.P.root i) s) (δ := δ i) (m := 2)
    (fun l h ↦ by
      have := hw l
      have := l.2
      rw [RootPairing.Base.isPos_iff] at this
      omega)
    (fun p d ↦ by
      rw [CellDatum.coeff_rescalePoly, Finsupp.weight_apply]
      simp only [hsw, ← pow_mul, Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.sum, smul_eq_mul,
        mul_comm])
    two_ne_zero fun p ↦ by
      have h := hs i s p
      rwa [hsw ⟨_, b.isPos_of_mem_support (hpos i)⟩, hw2 (hpos i)] at h
  refine ⟨δ, fun i ↦ (key i).1, hδ, fun i ↦ ⟨Units.mk0 (e i) (he i), ?_⟩⟩
  rw [unipotentCharacter, map_sum, Finset.sum_eq_single ⟨_, hpos i⟩]
  · rw [(key i).2 _ (hw2 (hpos i)), h0, if_pos rfl]
    rfl
  · intro l _ hl
    rw [(key i).2 _ (hw2 l.2), h0, if_neg fun h ↦ hl (Subtype.ext h), map_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

end SatakeTheory.MainEquivalence
