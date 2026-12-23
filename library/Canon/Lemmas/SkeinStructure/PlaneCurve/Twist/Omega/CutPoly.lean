/-
The polynomial of the type strata of a nilpotent operator with a covector.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.HookShift
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.Stabiliser
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.TypeCuts
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Types
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.SubspaceBundle
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.SubspaceTorus

/-!
# The polynomial of the type strata

With new variables `U`, the complete function `h_k` of a block below is sent to the sum of
`U_l (-1) ^ (k - l) e_(k - l)`, so that a block of size `k` killed by the covector contributes
`U_k` over all its invariant subspaces.  The resulting sum over the type strata is multiplicative
on a sum with a part killed by the covector, and its constant term is `omega`.  So a nilpotent
pair with such a part has `omega` zero.

## Main definitions

* `SkeinStructure.PlaneCurve.cutPoly`: the sum over the type strata.

## Main results

* `SkeinStructure.PlaneCurve.constantCoeff_cutPoly`: its constant term.
* `SkeinStructure.PlaneCurve.cutPoly_eq_mul`: multiplicativity.
* `SkeinStructure.PlaneCurve.cutPoly_zero`: the value at the zero covector.
* `SkeinStructure.PlaneCurve.omega_eq_zero_of_prod`,
  `SkeinStructure.PlaneCurve.omega_eq_zero_of_isCompl`,
  `SkeinStructure.PlaneCurve.omega_eq_zero_of_decomposable`: a part killed by the covector
  kills `omega`.
-/

open Set Module MvPolynomial
open SkeinStructure.Constructible
open SymmetricFunction (complete)

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- The image of `h_k` of a block below: `∑ U_l (-1) ^ (k - l) e_(k - l)`. -/
def cutVar (k : ℕ) : MvPolynomial ℕ (MvPolynomial ℕ ℤ) :=
  ∑ l ∈ Finset.range (k + 1), MvPolynomial.map C (complete ℤ (l : ℤ)) *
    C ((-1) ^ (k - l) * elementary (k - l))

/-- The substitution of `cutVar` for the complete functions. -/
def cutHom : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ (MvPolynomial ℕ ℤ) :=
  eval₂Hom (Int.castRingHom _) fun i => cutVar (i + 1)

/-- The image of a complete function. -/
theorem cutHom_complete (k : ℕ) : cutHom (complete ℤ (k : ℤ)) = cutVar k := by
  cases k with
  | zero => simp [cutVar]
  | succ k => rw [complete_natCast_succ, cutHom, eval₂Hom_X']

/-- A block of size `k` sums to the variable of size `k`. -/
theorem sum_cutVar_mul_complete (k : ℕ) :
    ∑ l ∈ Finset.range (k + 1), cutVar l * C (complete ℤ ((k - l : ℕ) : ℤ)) =
      MvPolynomial.map C (complete ℤ (k : ℤ)) := by
  set u := PowerSeries.mk fun l =>
    MvPolynomial.map (C : ℤ →+* MvPolynomial ℕ ℤ) (complete ℤ (l : ℤ))
    with hu
  set s := PowerSeries.mk fun l =>
    (C ((-1) ^ l * elementary l) : MvPolynomial ℕ (MvPolynomial ℕ ℤ)) with hs
  set h := PowerSeries.mk fun l =>
    (C (complete ℤ (l : ℤ)) : MvPolynomial ℕ (MvPolynomial ℕ ℤ)) with hh
  have hj : PowerSeries.mk cutVar = u * s := PowerSeries.ext fun m => by
    simp [u, s, cutVar, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsh : h * s = 1 := PowerSeries.ext fun m => by
    simp only [h, s, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_mk, PowerSeries.coeff_one, ← map_mul, ← map_sum]
    rw [show (if m = 0 then (1 : MvPolynomial ℕ (MvPolynomial ℕ ℤ)) else 0) =
      C ((-1) ^ m * if m = 0 then 1 else 0) by split_ifs with hm <;> simp [hm],
      ← sum_complete_mul_elementary m, Finset.mul_sum]
    refine congrArg C (Finset.sum_congr rfl fun i hi => ?_)
    have hpow : (-1 : MvPolynomial ℕ ℤ) ^ m * (-1) ^ i = (-1) ^ (m - i) := by
      have := Finset.mem_range.1 hi
      rw [← pow_add, show m + i = (m - i) + (i + i) by lia, pow_add, ← two_mul, pow_mul]
      simp
    rw [← hpow]
    ring
  have key : PowerSeries.mk cutVar * h = u := by rw [hj, mul_assoc, mul_comm s, hsh, mul_one]
  have := congrArg (PowerSeries.coeff k) key
  simpa [u, h, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using this

/-- The constant term of the image of a complete function. -/
theorem constantCoeff_cutVar (k : ℕ) :
    constantCoeff (cutVar k) = (-1) ^ k * elementary k := by
  rw [cutVar, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro l _ hl
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by lia⟩
    rw [complete_natCast_succ, map_mul, constantCoeff_map, constantCoeff_X, map_zero, zero_mul]
  · simp

/-- On a nilpotent operator the constant term is the signed elementary product. -/
theorem constantCoeff_cutHom_blockProd {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {a : End ℂ V} (ha : IsNilpotent a) :
    constantCoeff (cutHom (blockProd (fun k => complete ℤ k) a)) =
      (-1) ^ finrank ℂ V * blockProd elementary a := by
  obtain ⟨m, L, b, hL, hb⟩ := exists_stringBasis a ha
  rw [blockProd_stringBasis _ hL b hb, blockProd_stringBasis _ hL b hb,
    show finrank ℂ V = ∑ i, L i by simp [finrank_eq_card_basis b], ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib, map_prod, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [cutHom_complete, constantCoeff_cutVar]

/-- The type of a nilpotent operator in positive dimension has no constant term. -/
theorem constantCoeff_blockProd {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {a : End ℂ V} (ha : IsNilpotent a) (hV : 0 < finrank ℂ V) :
    constantCoeff (blockProd (fun k => complete ℤ k) a) = 0 := by
  obtain ⟨m, L, b, hL, hb⟩ := exists_stringBasis a ha
  have hm : 0 < m := by
    by_contra h
    obtain rfl : m = 0 := by lia
    simp [finrank_eq_card_basis b] at hV
  rw [blockProd_stringBasis _ hL b hb, map_prod,
    Finset.prod_eq_zero (Finset.mem_univ (⟨0, hm⟩ : Fin m))]
  obtain ⟨l, hl⟩ : ∃ l, L ⟨0, hm⟩ = l + 1 := ⟨L ⟨0, hm⟩ - 1, by have := hL ⟨0, hm⟩; lia⟩
  rw [hl, complete_natCast_succ, constantCoeff_X]

/-- An equivalence keeps the types below and above an invariant subspace. -/
theorem types_map {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {a : End ℂ V} {a' : End ℂ W} (e : V ≃ₗ[ℂ] W) (he : ∀ v, e (a v) = a' (e v))
    {U : Submodule ℂ V} (h : U ≤ U.comap a)
    (h' : U.map e.toLinearMap ≤ (U.map e.toLinearMap).comap a') {A : Type*} [CommMonoid A]
    (g : ℕ → A) :
    blockProd g (a'.restrict h') = blockProd g (a.restrict h) ∧
      blockProd g ((U.map e.toLinearMap).mapQ _ a' h') = blockProd g (U.mapQ U a h) :=
  ⟨blockProd_of_linearEquiv g (e.submoduleMap U) fun v => Subtype.ext (he v),
    blockProd_of_linearEquiv g (Submodule.Quotient.equiv U _ e rfl) fun v => by
      induction v using Submodule.Quotient.induction_on
      simp [he]⟩

variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
  [DecidableEq μ]

/-- The sum of `j(x) y` over the type strata, weighted by their Euler characteristics. -/
def cutPoly (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ)) :
    MvPolynomial ℕ (MvPolynomial ℕ ℤ) :=
  ∑ p ∈ typeSet (Fintype.card ι) ×ˢ typeSet (Fintype.card ι),
    subspaceChi (typeCutSet a η p.1 p.2) • (cutHom p.1 * C p.2)

/-- Outside the types the strata are empty. -/
theorem subspaceChi_typeCutSet_eq_zero {a : End ℂ (ι → ℂ)} {η : Dual ℂ (ι → ℂ)}
    {p : MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ}
    (hp : p ∉ typeSet (Fintype.card ι) ×ˢ typeSet (Fintype.card ι)) :
    subspaceChi (typeCutSet a η p.1 p.2) = 0 := by
  have h : typeCutSet a η p.1 p.2 = ∅ := eq_empty_of_forall_notMem fun U ⟨_, hs, hx, hy⟩ =>
    hp (Finset.mem_product.2 ⟨hx ▸ (types_mem_typeSet hs).1, hy ▸ (types_mem_typeSet hs).2⟩)
  rw [subspaceChi, h, image_empty, chi_empty]

/-- The sum may be taken over any larger set of types. -/
theorem cutPoly_eq_sum (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ))
    {T : Finset (MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ)}
    (hT : typeSet (Fintype.card ι) ×ˢ typeSet (Fintype.card ι) ⊆ T) :
    cutPoly a η = ∑ p ∈ T, subspaceChi (typeCutSet a η p.1 p.2) • (cutHom p.1 * C p.2) :=
  Finset.sum_subset hT fun _ _ hp => by rw [subspaceChi_typeCutSet_eq_zero hp, zero_smul]

/-- A change of coordinates keeps the sum. -/
theorem cutPoly_conj (e : (ι → ℂ) ≃ₗ[ℂ] κ → ℂ) {a : End ℂ (ι → ℂ)} {η : Dual ℂ (ι → ℂ)}
    {a' : End ℂ (κ → ℂ)} {η' : Dual ℂ (κ → ℂ)} (ha : ∀ v, e (a v) = a' (e v))
    (hη : ∀ v, η' (e v) = η v) : cutPoly a' η' = cutPoly a η := by
  have hcard : Fintype.card κ = Fintype.card ι := by simpa using e.finrank_eq.symm
  obtain rfl : a' = e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap :=
    LinearMap.ext fun w => by simp [ha]
  obtain rfl : η' = η ∘ₗ e.symm.toLinearMap := LinearMap.ext fun w => by simp [← hη]
  simp only [cutPoly, hcard, subspaceChi_typeCutSet_conj]

/-- **The constant term is `omega`.** -/
theorem constantCoeff_cutPoly {a : End ℂ (ι → ℂ)} (ha : IsNilpotent a) (η : Dual ℂ (ι → ℂ)) :
    constantCoeff (cutPoly a η) = omega a η := by
  classical
  rw [omega_eq_sum_typeCuts, cutPoly, map_sum, Finset.sum_product_right
    (s := Finset.range (Fintype.card ι + 1))]
  refine Finset.sum_congr rfl fun p _ => ?_
  set S : ℕ → Set (Submodule ℂ (ι → ℂ)) := fun d =>
    typeCutSet a η p.1 p.2 ∩ {U | finrank ℂ U = d}
  have hterm : ∀ d, subspaceChi (S d) • ((-1) ^ d * elementaryHom p.1 * p.2) =
      subspaceChi (S d) • constantCoeff (cutHom p.1 * C p.2) := by
    intro d
    by_cases hne : (S d).Nonempty
    · obtain ⟨U, ⟨_, hs, hx, _⟩, hd⟩ := hne
      rw [map_mul, constantCoeff_C, ← hx, ← blockProd_elementary,
        constantCoeff_cutHom_blockProd (Module.End.isNilpotent.restrict hs ha), hd]
    · rw [subspaceChi, not_nonempty_iff_eq_empty.1 hne, image_empty, chi_empty, zero_smul,
        zero_smul]
  simp only [S] at hterm
  simp only [hterm]
  rw [← Finset.sum_smul, map_zsmul]
  congr 1
  have hcut : subspaceCoord '' typeCutSet a η p.1 p.2 =
      ⋃ d ∈ Finset.range (Fintype.card ι + 1), subspaceCoord '' S d := by
    ext z
    simp only [mem_image, mem_iUnion, Finset.mem_range, S, mem_inter_iff, mem_ofPred_eq,
      exists_prop]
    exact ⟨fun ⟨U, hU, h⟩ => ⟨finrank ℂ U,
      Nat.lt_succ_of_le ((Submodule.finrank_le U).trans_eq (by simp)), U, ⟨hU, rfl⟩, h⟩,
      fun ⟨_, _, U, ⟨hU, _⟩, h⟩ => ⟨U, hU, h⟩⟩
  rw [subspaceChi, hcut, chi_iUnion_finset _ (fun d _ => ?_) fun d _ d' _ hne => ?_]
  · rfl
  · convert isConstructible_setOf_types a η fun d' x y => x = p.1 ∧ y = p.2 ∧ d' = d using 2
    ext U
    exact ⟨fun ⟨⟨h1, h2, h3, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
      fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨h1, h2, h3, h4⟩, h5⟩⟩
  · exact (disjoint_image_iff subspaceCoord_injective).2
      (disjoint_left.2 fun U hU hU' => hne (hU.2.symm.trans hU'.2))

section Product

variable (a : End ℂ (κ → ℂ)) (a' : End ℂ (μ → ℂ))

/-- Two operators side by side on the disjoint union of the coordinates. -/
def sumOp : End ℂ (κ ⊕ μ → ℂ) :=
  (LinearEquiv.sumArrowLequivProdArrow κ μ ℂ ℂ).symm.toLinearMap ∘ₗ LinearMap.prodMap a a' ∘ₗ
    (LinearEquiv.sumArrowLequivProdArrow κ μ ℂ ℂ).toLinearMap

/-- A covector of the first coordinates, extended by zero. -/
def sumDual (η : Dual ℂ (κ → ℂ)) : Dual ℂ (κ ⊕ μ → ℂ) :=
  η ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inl

omit [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] in
/-- A pair of subspaces is the product in the split coordinates. -/
theorem map_pairSubspace (W : Submodule ℂ (κ → ℂ)) (U : Submodule ℂ (μ → ℂ)) :
    (pairSubspace W U).map (LinearEquiv.sumArrowLequivProdArrow κ μ ℂ ℂ).toLinearMap =
      W.prod U := by
  ext ⟨v, w⟩
  rw [Submodule.mem_map_equiv]
  exact Iff.rfl

omit [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] in
/-- A pair of subspaces lies in a stratum exactly when the parts lie in strata with that
product. -/
theorem pairSubspace_mem_typeCutSet_iff [Finite κ] [Finite μ] (η : Dual ℂ (κ → ℂ))
    (W : Submodule ℂ (κ → ℂ)) (U : Submodule ℂ (μ → ℂ)) (x y : MvPolynomial ℕ ℤ) :
    pairSubspace W U ∈ typeCutSet (sumOp a a') (sumDual (μ := μ) η) x y ↔
      ∃ p q : MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ, p * q = (x, y) ∧
        W ∈ typeCutSet a η p.1 p.2 ∧ U ∈ typeCutSet a' 0 q.1 q.2 := by
  set Φ := LinearEquiv.sumArrowLequivProdArrow κ μ ℂ ℂ
  have hΦ : ∀ v, Φ (sumOp a a' v) = LinearMap.prodMap a a' (Φ v) := fun v => by simp [sumOp, Φ]
  have hker : pairSubspace W U ≤ LinearMap.ker (sumDual (μ := μ) η) ↔ W ≤ LinearMap.ker η := by
    refine ⟨fun h v hv => ?_, fun h v hv => h hv.1⟩
    exact h (show Sum.elim v (0 : μ → ℂ) ∈ pairSubspace W U from ⟨hv, U.zero_mem⟩)
  have hst : pairSubspace W U ≤ (pairSubspace W U).comap (sumOp a a') ↔
      W ≤ W.comap a ∧ U ≤ U.comap a' := by
    refine ⟨fun h => ⟨fun v hv => ?_, fun v hv => ?_⟩,
      fun h v hv => ⟨h.1 hv.1, h.2 hv.2⟩⟩
    · exact (h (show Sum.elim v (0 : μ → ℂ) ∈ pairSubspace W U from ⟨hv, U.zero_mem⟩)).1
    · exact (h (show Sum.elim (0 : κ → ℂ) v ∈ pairSubspace W U from ⟨W.zero_mem, hv⟩)).2
  have htypes : ∀ (hs : pairSubspace W U ≤ (pairSubspace W U).comap (sumOp a a'))
      (hW : W ≤ W.comap a) (hU : U ≤ U.comap a'),
      blockProd (fun k => complete ℤ k) ((sumOp a a').restrict hs) =
          blockProd (fun k => complete ℤ k) (a.restrict hW) *
            blockProd (fun k => complete ℤ k) (a'.restrict hU) ∧
        blockProd (fun k => complete ℤ k) ((pairSubspace W U).mapQ _ (sumOp a a') hs) =
          blockProd (fun k => complete ℤ k) (W.mapQ W a hW) *
            blockProd (fun k => complete ℤ k) (U.mapQ U a' hU) := by
    intro hs hW hU
    have hp : W.prod U ≤ (W.prod U).comap (LinearMap.prodMap a a') :=
      fun v hv => ⟨hW hv.1, hU hv.2⟩
    rw [← blockProd_restrict_prod _ hW hU hp, ← blockProd_mapQ_prod _ hW hU hp]
    have := types_map (A := MvPolynomial ℕ ℤ) Φ hΦ hs
    rw [map_pairSubspace] at this
    obtain ⟨h1, h2⟩ := this hp fun k => complete ℤ k
    exact ⟨h1.symm, h2.symm⟩
  constructor
  · rintro ⟨hk, hs, hx, hy⟩
    obtain ⟨hW, hU⟩ := hst.1 hs
    obtain ⟨h1, h2⟩ := htypes hs hW hU
    exact ⟨(blockProd (fun k => complete ℤ k) (a.restrict hW),
        blockProd (fun k => complete ℤ k) (W.mapQ W a hW)),
      (blockProd (fun k => complete ℤ k) (a'.restrict hU),
        blockProd (fun k => complete ℤ k) (U.mapQ U a' hU)),
      Prod.ext (h1.symm.trans hx) (h2.symm.trans hy), ⟨hker.1 hk, hW, rfl, rfl⟩,
      ⟨by simp, hU, rfl, rfl⟩⟩
  · rintro ⟨p, q, hpq, ⟨hk, hW, hp1, hp2⟩, ⟨-, hU, hq1, hq2⟩⟩
    obtain ⟨h1, h2⟩ := htypes (hst.2 ⟨hW, hU⟩) hW hU
    rw [Prod.ext_iff] at hpq
    exact ⟨hker.2 hk, hst.2 ⟨hW, hU⟩, by rw [h1, hp1, hq1]; exact hpq.1,
      by rw [h2, hp2, hq2]; exact hpq.2⟩

/-- **The strata of a sum.** The torus scaling the second part leaves the products of the
strata. -/
theorem subspaceChi_typeCutSet_sum (η : Dual ℂ (κ → ℂ))
    (p : MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ) :
    subspaceChi (typeCutSet (sumOp a a') (sumDual (μ := μ) η) p.1 p.2) =
      ∑ q ∈ ((typeSet (Fintype.card κ) ×ˢ typeSet (Fintype.card κ)) ×ˢ
          (typeSet (Fintype.card μ) ×ˢ typeSet (Fintype.card μ))).filter fun q => q.1 * q.2 = p,
        subspaceChi (typeCutSet a η q.1.1 q.1.2) * subspaceChi (typeCutSet a' 0 q.2.1 q.2.2) := by
  classical
  set w : κ ⊕ μ → ℤ := Sum.elim 0 1 with hw
  set S := typeCutSet (sumOp a a') (sumDual (μ := μ) η) p.1 p.2
  have hinv : ∀ t : ℂ, t ≠ 0 → ∀ W ∈ S,
      W.map (LinearMap.pi fun i => t ^ w i • LinearMap.proj i) ∈ S := by
    intro t ht W hW
    let e : (κ ⊕ μ → ℂ) ≃ₗ[ℂ] κ ⊕ μ → ℂ := LinearEquiv.piCongrRight fun i =>
      LinearEquiv.smulOfUnit (Units.mk0 (t ^ w i) (zpow_ne_zero _ ht))
    have he : ∀ v i, e v i = t ^ w i * v i := fun v i => rfl
    have hD : (LinearMap.pi fun i => t ^ w i • LinearMap.proj i) = e.toLinearMap :=
      LinearMap.ext fun v => funext fun i => (he v i).symm
    have hl : ∀ v, (fun i => e v (Sum.inl i)) = fun i => v (Sum.inl i) := fun v =>
      funext fun i => by simp [he, hw]
    have hr : ∀ v, (fun i => e v (Sum.inr i)) = t • fun i => v (Sum.inr i) := fun v =>
      funext fun i => by simp [he, hw]
    have hop : e.toLinearMap ∘ₗ sumOp a a' ∘ₗ e.symm.toLinearMap = sumOp a a' :=
      LinearMap.ext fun v => by
        obtain ⟨v, rfl⟩ := e.surjective v
        refine funext fun i => ?_
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, he]
        cases i with
        | inl i =>
          show t ^ w (.inl i) * a (fun j => v (.inl j)) i = a (fun j => e v (.inl j)) i
          simp [hl, hw]
        | inr i =>
          show t ^ w (.inr i) * a' (fun j => v (.inr j)) i = a' (fun j => e v (.inr j)) i
          simp [hr, hw]
    have hdual : sumDual (μ := μ) η ∘ₗ e.symm.toLinearMap = sumDual (μ := μ) η :=
      LinearMap.ext fun v => by
        obtain ⟨v, rfl⟩ := e.surjective v
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
        show η (fun j => v (.inl j)) = η fun j => e v (.inl j)
        rw [hl]
    have h := mem_image_of_mem (fun U => U.map e.toLinearMap) hW
    rw [image_typeCutSet_conj, hop, hdual] at h
    rwa [hD]
  rw [subspaceChi_eq_fixed w (isConstructible_typeCutSet _ _ _ _) hinv]
  let P : ((MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ) × (MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ)) →
      Set (Submodule ℂ (κ ⊕ μ → ℂ)) := fun q =>
    {V | ∃ W ∈ typeCutSet a η q.1.1 q.1.2, ∃ U ∈ typeCutSet a' 0 q.2.1 q.2.2,
      V = pairSubspace W (U.map (LinearEquiv.refl ℂ (μ → ℂ)).toLinearMap)}
  set Q := ((typeSet (Fintype.card κ) ×ˢ typeSet (Fintype.card κ)) ×ˢ
    (typeSet (Fintype.card μ) ×ˢ typeSet (Fintype.card μ))).filter fun q => q.1 * q.2 = p
  have hfix : {W ∈ S | ∀ t : ℂ, t ≠ 0 →
      W.map (LinearMap.pi fun i => t ^ w i • LinearMap.proj i) = W} = ⋃ q ∈ Q, P q := by
    ext V
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, P, LinearEquiv.refl_toLinearMap,
      Submodule.map_id]
    constructor
    · rintro ⟨hV, hf⟩
      have hsplit : ∀ v ∈ V, Sum.elim (fun i => v (.inl i)) (0 : μ → ℂ) ∈ V ∧
          Sum.elim (0 : κ → ℂ) (fun i => v (.inr i)) ∈ V := by
        intro v hv
        have h2 := hf 2 two_ne_zero ▸ Submodule.mem_map_of_mem hv
        have hr : Sum.elim (0 : κ → ℂ) (fun i => v (.inr i)) ∈ V := by
          convert V.sub_mem h2 hv using 1
          funext i
          rcases i with i | i <;> simp [hw]
          ring
        refine ⟨?_, hr⟩
        convert V.sub_mem hv hr using 1
        funext i
        rcases i with i | i <;> simp
      obtain ⟨W, U, rfl⟩ : ∃ W U, V = pairSubspace W U := by
        refine ⟨V.map (LinearMap.funLeft ℂ ℂ Sum.inl), V.map (LinearMap.funLeft ℂ ℂ Sum.inr),
          le_antisymm (fun v hv => ⟨⟨v, hv, rfl⟩, ⟨v, hv, rfl⟩⟩) ?_⟩
        rintro v ⟨⟨x, hx, hxv⟩, ⟨y, hy, hyv⟩⟩
        convert V.add_mem (hsplit x hx).1 (hsplit y hy).2 using 1
        funext i
        rcases i with i | i
        · simpa using (congrFun hxv i).symm
        · simpa using (congrFun hyv i).symm
      obtain ⟨q, r, hqr, hW, hU⟩ := (pairSubspace_mem_typeCutSet_iff a a' η W U _ _).1 hV
      refine ⟨(q, r), ?_, W, hW, U, hU, rfl⟩
      obtain ⟨-, hs, hx, hy⟩ := id hW
      obtain ⟨-, hs', hx', hy'⟩ := id hU
      simp only [Q, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hx ▸ (types_mem_typeSet hs).1, hy ▸ (types_mem_typeSet hs).2⟩,
        ⟨hx' ▸ (types_mem_typeSet hs').1, hy' ▸ (types_mem_typeSet hs').2⟩⟩, hqr⟩
    · rintro ⟨q, hq, W, hW, U, hU, rfl⟩
      refine ⟨(pairSubspace_mem_typeCutSet_iff a a' η W U _ _).2
        ⟨q.1, q.2, (Finset.mem_filter.1 hq).2, hW, hU⟩, fun t ht => ?_⟩
      refine le_antisymm ?_ fun v hv => ⟨fun i => (t ^ w i)⁻¹ * v i, ⟨?_, ?_⟩, ?_⟩
      · rintro _ ⟨v, hv, rfl⟩
        refine ⟨?_, ?_⟩
        · show (fun j => t ^ w (.inl j) * v (.inl j)) ∈ W
          simp only [hw, Sum.elim_inl, Pi.zero_apply, zpow_zero, one_mul]
          exact hv.1
        · show (fun j => t ^ w (.inr j) * v (.inr j)) ∈ U
          simp only [hw, Sum.elim_inr, Pi.one_apply, zpow_one]
          exact U.smul_mem t hv.2
      · show (fun j => (t ^ w (.inl j))⁻¹ * v (.inl j)) ∈ W
        simp only [hw, Sum.elim_inl, Pi.zero_apply, zpow_zero, inv_one, one_mul]
        exact hv.1
      · show (fun j => (t ^ w (.inr j))⁻¹ * v (.inr j)) ∈ U
        simp only [hw, Sum.elim_inr, Pi.one_apply, zpow_one]
        exact U.smul_mem t⁻¹ hv.2
      · funext i
        simp [zpow_ne_zero _ ht]
  rw [hfix, subspaceChi, image_iUnion₂]
  have hg : ∀ (W : Set (Submodule ℂ (κ → ℂ))) i k, ∃ φ, IsRationalOn φ (subspaceCoord '' W) ∧
      ∀ V ∈ W, φ (subspaceCoord V) =
        LinearMap.toMatrix' (LinearEquiv.refl ℂ (μ → ℂ)).toLinearMap i k := fun W i k =>
    ⟨fun _ => LinearMap.toMatrix' (LinearEquiv.refl ℂ (μ → ℂ)).toLinearMap i k,
      IsRationalOn.const _ _, fun _ _ => rfl⟩
  rw [chi_iUnion_finset Q (fun q _ => (isConstructible_and_chi_bundle
      (isConstructible_typeCutSet a η _ _) (isConstructible_typeCutSet a' 0 _ _)
      (fun _ => LinearEquiv.refl ℂ (μ → ℂ)) (hg _)).1) fun q _ q' _ hne => ?_]
  · exact Finset.sum_congr rfl fun q _ => subspaceChi_bundle (isConstructible_typeCutSet a η _ _)
      (isConstructible_typeCutSet a' 0 _ _) (fun _ => LinearEquiv.refl ℂ (μ → ℂ)) (hg _)
  · refine (disjoint_image_iff subspaceCoord_injective).2 (disjoint_left.2 ?_)
    rintro V ⟨W, ⟨_, _, h1, h2⟩, U, ⟨_, _, h3, h4⟩, rfl⟩
      ⟨W', ⟨_, _, h1', h2'⟩, U', ⟨_, _, h3', h4'⟩, h⟩
    simp only [LinearEquiv.refl_toLinearMap, Submodule.map_id] at h
    have hinj := congrArg (Submodule.map
      (LinearEquiv.sumArrowLequivProdArrow κ μ ℂ ℂ).toLinearMap) h
    rw [map_pairSubspace, map_pairSubspace] at hinj
    obtain rfl : W = W' := Submodule.ext fun v => by
      simpa using SetLike.ext_iff.1 hinj (v, 0)
    obtain rfl : U = U' := Submodule.ext fun v => by
      simpa using SetLike.ext_iff.1 hinj (0, v)
    exact hne (Prod.ext (Prod.ext (h1.symm.trans h1') (h2.symm.trans h2'))
      (Prod.ext (h3.symm.trans h3') (h4.symm.trans h4')))

end Product

/-- **Multiplicativity on a sum with a part killed by the covector.** -/
theorem cutPoly_eq_mul (e : (ι → ℂ) ≃ₗ[ℂ] (κ → ℂ) × (μ → ℂ)) {a : End ℂ (ι → ℂ)}
    {η : Dual ℂ (ι → ℂ)} {a₁ : End ℂ (κ → ℂ)} {η₁ : Dual ℂ (κ → ℂ)} {a₂ : End ℂ (μ → ℂ)}
    (ha : ∀ v, e (a v) = (a₁ (e v).1, a₂ (e v).2)) (hη : ∀ v, η v = η₁ (e v).1) :
    cutPoly a η = cutPoly a₁ η₁ * cutPoly a₂ 0 := by
  classical
  rw [← cutPoly_conj (e.trans (LinearEquiv.sumArrowLequivProdArrow κ μ ℂ ℂ).symm)
    (a' := sumOp a₁ a₂) (η' := sumDual η₁) (fun v => by simp [sumOp, ha])
    (fun v => by rw [hη]; rfl)]
  set Q := (typeSet (Fintype.card κ) ×ˢ typeSet (Fintype.card κ)) ×ˢ
    (typeSet (Fintype.card μ) ×ˢ typeSet (Fintype.card μ))
  set T := typeSet (Fintype.card (κ ⊕ μ)) ×ˢ typeSet (Fintype.card (κ ⊕ μ)) ∪
    Q.image fun q => q.1 * q.2 with hT
  rw [cutPoly_eq_sum (T := T) _ _ Finset.subset_union_left]
  simp only [subspaceChi_typeCutSet_sum, Finset.sum_smul]
  calc ∑ p ∈ T, ∑ q ∈ Q with q.1 * q.2 = p,
        (subspaceChi (typeCutSet a₁ η₁ q.1.1 q.1.2) * subspaceChi (typeCutSet a₂ 0 q.2.1 q.2.2)) •
          (cutHom p.1 * C p.2)
      = ∑ p ∈ T, ∑ q ∈ Q with q.1 * q.2 = p,
        (subspaceChi (typeCutSet a₁ η₁ q.1.1 q.1.2) • (cutHom q.1.1 * C q.1.2)) *
          (subspaceChi (typeCutSet a₂ 0 q.2.1 q.2.2) • (cutHom q.2.1 * C q.2.2)) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q hq => ?_
        rw [← (Finset.mem_filter.1 hq).2, smul_mul_smul_comm, mul_mul_mul_comm, Prod.fst_mul,
          Prod.snd_mul, map_mul, map_mul]
    _ = cutPoly a₁ η₁ * cutPoly a₂ 0 := by
        rw [Finset.sum_fiberwise_of_maps_to fun q hq =>
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq),
          cutPoly, cutPoly, Finset.sum_mul_sum, ← Finset.sum_product']

section Strings

omit [DecidableEq ι] in
/-- A nilpotent operator with kernel of dimension at most one is a single block. -/
theorem blockProd_of_finrank_ker_le_one {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {a : End ℂ V} (ha : IsNilpotent a)
    (h1 : finrank ℂ (LinearMap.ker a) ≤ 1) :
    blockProd (fun k => complete ℤ k) a = complete ℤ (finrank ℂ V : ℤ) ∧
      ∀ d ≤ finrank ℂ V, finrank ℂ (LinearMap.ker (a ^ d)) = d := by
  obtain ⟨m, L, b, hL, hb⟩ := exists_stringBasis a ha
  have hdim : finrank ℂ V = ∑ i, L i := by simp [finrank_eq_card_basis b]
  have hker : ∀ d, finrank ℂ (LinearMap.ker (a ^ d)) + ∑ i, (L i - d) = ∑ i, L i := fun d => by
    rw [← finrank_range_pow_stringBasis b hb d, ← hdim, add_comm]
    exact (a ^ d).finrank_range_add_finrank_ker
  have hm : m ≤ 1 := by
    have h := hker 1
    rw [pow_one] at h
    have hs : ∑ i, (L i - 1) + m = ∑ i, L i := by
      rw [Finset.sum_congr rfl fun i _ => (Nat.sub_add_cancel (hL i)).symm]
      simp [Finset.sum_add_distrib]
    lia
  rw [blockProd_stringBasis _ hL b hb, hdim]
  interval_cases m
  · simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, Nat.cast_zero,
      complete_zero, Nat.le_zero, true_and]
    rintro d rfl
    rw [pow_zero, show LinearMap.ker (1 : End ℂ V) = ⊥ from LinearMap.ker_id, finrank_bot]
  · simp only [Fin.prod_univ_one, Fin.sum_univ_one, true_and]
    intro d hd
    have := hker d
    simp only [Fin.sum_univ_one] at this
    lia

/-- **A single block killed by the covector gives its variable.** -/
theorem cutPoly_of_finrank_ker_le_one {a : End ℂ (ι → ℂ)} (ha : IsNilpotent a)
    (h1 : finrank ℂ (LinearMap.ker a) ≤ 1) :
    cutPoly a 0 = MvPolynomial.map C (complete ℤ (Fintype.card ι : ℤ)) := by
  classical
  set k := Fintype.card ι with hk
  have hkV : finrank ℂ (ι → ℂ) = k := Module.finrank_fintype_fun_eq_card ℂ
  have hT : ∀ d ≤ k, finrank ℂ (LinearMap.ker (a ^ d)) = d := fun d hd =>
    (blockProd_of_finrank_ker_le_one ha h1).2 d (hkV.ge.trans' hd)
  have hst : ∀ d, LinearMap.ker (a ^ d) ≤ (LinearMap.ker (a ^ d)).comap a := fun d v hv => by
    rw [Submodule.mem_comap, LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ, pow_succ',
      Module.End.mul_apply, LinearMap.mem_ker.1 hv, map_zero]
  have hker : ∀ (U : Submodule ℂ (ι → ℂ)) (hU : U ≤ U.comap a),
      finrank ℂ (LinearMap.ker (a.restrict hU)) ≤ 1 := by
    intro U hU
    refine le_trans ?_ h1
    rw [(Submodule.equivMapOfInjective _ U.injective_subtype
      (LinearMap.ker (a.restrict hU))).finrank_eq]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨v, hv, rfl⟩
    exact congrArg Subtype.val hv
  have htypes : ∀ (U : Submodule ℂ (ι → ℂ)) (hU : U ≤ U.comap a),
      blockProd (fun k => complete ℤ k) (a.restrict hU) = complete ℤ (finrank ℂ U : ℤ) ∧
      blockProd (fun k => complete ℤ k) (U.mapQ U a hU) =
        complete ℤ ((k - finrank ℂ U : ℕ) : ℤ) := by
    intro U hU
    refine ⟨(blockProd_of_finrank_ker_le_one (Module.End.isNilpotent.restrict hU ha) (hker U hU)).1,
      ?_⟩
    · have hq := U.finrank_quotient_add_finrank
      rw [hkV] at hq
      rw [(blockProd_of_finrank_ker_le_one (Module.End.IsNilpotent.mapQ hU ha) ?_).1,
        show finrank ℂ ((ι → ℂ) ⧸ U) = k - finrank ℂ U by lia]
      have e1 := LinearMap.finrank_range_add_finrank_ker (U.mapQ U a hU)
      have e2 := LinearMap.finrank_range_add_finrank_ker a
      have e3 := LinearMap.finrank_range_add_finrank_ker (U.mkQ.domRestrict (LinearMap.range a))
      have hle : finrank ℂ (LinearMap.range (U.mkQ.domRestrict (LinearMap.range a))) ≤
          finrank ℂ (LinearMap.range (U.mapQ U a hU)) := Submodule.finrank_mono (by
        rintro _ ⟨⟨_, ⟨v, rfl⟩⟩, rfl⟩
        exact ⟨U.mkQ v, rfl⟩)
      have hle' : finrank ℂ (LinearMap.ker (U.mkQ.domRestrict (LinearMap.range a))) ≤
          finrank ℂ U := by
        rw [(Submodule.equivMapOfInjective _ (LinearMap.range a).injective_subtype _).finrank_eq]
        refine Submodule.finrank_mono ?_
        rintro _ ⟨v, hv, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero U).1 hv
      lia
  have huniq : ∀ U : Submodule ℂ (ι → ℂ), U ≤ U.comap a →
      U = LinearMap.ker (a ^ finrank ℂ U) := by
    intro U hU
    refine Submodule.eq_of_le_of_finrank_le (fun v hv => ?_)
      (hT _ ((Submodule.finrank_le U).trans_eq hkV)).le
    have h := (blockProd_of_finrank_ker_le_one (Module.End.isNilpotent.restrict hU ha)
      (hker U hU)).2 _ le_rfl
    have h' : (⟨v, hv⟩ : U) ∈ LinearMap.ker ((a.restrict hU) ^ finrank ℂ U) :=
      Submodule.eq_top_of_finrank_eq h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, Module.End.pow_restrict] at h'
    exact congrArg Subtype.val h'
  set g : ℕ → MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ := fun d =>
    (complete ℤ (d : ℤ), complete ℤ ((k - d : ℕ) : ℤ))
  have hchi : ∀ p, subspaceChi (typeCutSet a 0 p.1 p.2) =
      (((Finset.range (k + 1)).filter fun d => g d = p).card : ℤ) := by
    intro p
    have heq : subspaceCoord '' typeCutSet a 0 p.1 p.2 =
        ⋃ d ∈ (Finset.range (k + 1)).filter fun d => g d = p,
          {subspaceCoord (LinearMap.ker (a ^ d))} := by
      ext z
      simp only [mem_image, mem_iUnion, Finset.mem_filter, Finset.mem_range, mem_singleton_iff,
        exists_prop]
      constructor
      · rintro ⟨U, ⟨-, hs, hx, hy⟩, rfl⟩
        exact ⟨finrank ℂ U, ⟨Nat.lt_succ_of_le ((Submodule.finrank_le U).trans_eq hkV),
          Prod.ext ((htypes U hs).1.symm.trans hx) ((htypes U hs).2.symm.trans hy)⟩,
          by rw [← huniq U hs]⟩
      · rintro ⟨d, ⟨hd, rfl⟩, rfl⟩
        obtain ⟨h2, h3⟩ := htypes _ (hst d)
        rw [hT d (by lia)] at h2 h3
        exact ⟨_, ⟨by simp, hst d, h2, h3⟩, rfl⟩
    rw [subspaceChi, heq, chi_iUnion_finset _ (fun _ _ => (isAlgebraic_singleton _).isConstructible)
      fun d hd d' hd' hne => ?_]
    · simp [chi_singleton]
    · refine disjoint_singleton.2 fun h => hne ?_
      have := congrArg (fun U : Submodule ℂ (ι → ℂ) => finrank ℂ U) (subspaceCoord_injective h)
      simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq] at hd hd'
      rwa [hT d (by lia), hT d' (by lia)] at this
  set T := typeSet k ×ˢ typeSet k ∪ (Finset.range (k + 1)).image g
  rw [cutPoly_eq_sum (T := T) _ _ Finset.subset_union_left, ← sum_cutVar_mul_complete]
  simp only [hchi, natCast_zsmul]
  calc ∑ p ∈ T, ((Finset.range (k + 1)).filter fun d => g d = p).card • (cutHom p.1 * C p.2)
      = ∑ p ∈ T, ∑ d ∈ Finset.range (k + 1) with g d = p, cutHom (g d).1 * C (g d).2 :=
        Finset.sum_congr rfl fun p _ => by
          rw [Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.1 hd).2],
            Finset.sum_const]
    _ = _ := by
        rw [Finset.sum_fiberwise_of_maps_to fun d hd =>
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd)]
        exact Finset.sum_congr rfl fun d _ => by rw [cutHom_complete]

/-- The shift along strings of lengths `L`. -/
def stringOp {m : ℕ} (L : Fin m → ℕ) : End ℂ ((Σ i, Fin (L i)) → ℂ) :=
  LinearMap.pi fun q => if (q.2 : ℕ) = 0 then 0 else
    LinearMap.proj ⟨q.1, ⟨q.2 - 1, lt_of_le_of_lt (Nat.sub_le _ _) q.2.2⟩⟩

/-- The shift moves each vector of the basis to the next one. -/
theorem stringOp_basisFun {m : ℕ} (L : Fin m → ℕ) (q : Σ i, Fin (L i)) :
    stringOp L (Pi.basisFun ℂ _ q) =
      if h : (q.2 : ℕ) + 1 < L q.1 then Pi.basisFun ℂ _ ⟨q.1, ⟨q.2 + 1, h⟩⟩ else 0 := by
  obtain ⟨i, r⟩ := q
  funext ⟨j, s⟩
  have hval : ∀ v, stringOp L v ⟨j, s⟩ = if (s : ℕ) = 0 then 0 else
      v ⟨j, ⟨s - 1, lt_of_le_of_lt (Nat.sub_le _ _) s.2⟩⟩ := fun v => by
    simp only [stringOp, LinearMap.pi_apply]
    split_ifs <;> rfl
  rw [hval]
  simp only [Pi.basisFun_apply]
  by_cases hij : j = i
  · subst hij
    have hs := s.2
    split_ifs with h1 h2 h2 <;> simp [Pi.single_apply, Fin.ext_iff]
    · lia
    · exact if_congr (by lia) rfl rfl
    · lia
  · split_ifs <;> simp [hij]

/-- The shift along strings is nilpotent. -/
theorem isNilpotent_stringOp {m : ℕ} (L : Fin m → ℕ) : IsNilpotent (stringOp L) := by
  refine ⟨∑ i, L i, (Pi.basisFun ℂ _).ext fun q => ?_⟩
  rw [pow_apply_stringBasis _ (stringOp_basisFun L), dif_neg, LinearMap.zero_apply]
  have := Finset.single_le_sum (fun i _ => Nat.zero_le (L i)) (Finset.mem_univ q.1)
  lia

/-- The strings split into the first and the others. -/
theorem cutPoly_stringOp {m : ℕ} (L : Fin m → ℕ) :
    cutPoly (stringOp L) 0 = MvPolynomial.map C (∏ i, complete ℤ (L i : ℤ)) := by
  classical
  induction m with
  | zero =>
    rw [cutPoly_of_finrank_ker_le_one (isNilpotent_stringOp L)
      ((Submodule.finrank_le _).trans (by simp))]
    simp
  | succ m ih =>
    let f : Fin (L 0) ⊕ (Σ i : Fin m, Fin (L i.succ)) → Σ i, Fin (L i) :=
      Sum.elim (fun r => ⟨0, r⟩) fun q => ⟨q.1.succ, q.2⟩
    have hf : Function.Bijective f := by
      constructor
      · rintro (r | ⟨i, r⟩) (r' | ⟨i', r'⟩) h <;> simp [f, Sigma.ext_iff, Fin.succ_ne_zero,
          (Fin.succ_ne_zero _).symm] at h ⊢ <;> tauto
      · rintro ⟨i, r⟩
        induction i using Fin.cases with
        | zero => exact ⟨.inl r, rfl⟩
        | succ i => exact ⟨.inr ⟨i, r⟩, rfl⟩
    let a₀ : End ℂ (Fin (L 0) → ℂ) := LinearMap.pi fun r => if (r : ℕ) = 0 then 0 else
      LinearMap.proj ⟨r - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.2⟩
    set e := (LinearEquiv.funCongrLeft ℂ ℂ (Equiv.ofBijective f hf)).trans
      (LinearEquiv.sumArrowLequivProdArrow _ _ ℂ ℂ) with he
    have hsplit : ∀ v, e (stringOp L v) =
        (a₀ (e v).1, stringOp (fun i => L i.succ) (e v).2) := fun v => by
      refine Prod.ext (funext fun r => ?_) (funext fun q => ?_) <;>
        simp only [e, a₀, stringOp, LinearMap.pi_apply] <;>
        (show (if _ then _ else _ : ((Σ i, Fin (L i)) → ℂ) →ₗ[ℂ] ℂ) v = _) <;>
        split_ifs <;> first | rfl | contradiction
    have hn₀ : IsNilpotent a₀ := by
      obtain ⟨N, hN⟩ := isNilpotent_stringOp L
      refine ⟨N, LinearMap.ext fun v => ?_⟩
      have hpow : ∀ j w, (e ((stringOp L ^ j) w)).1 = (a₀ ^ j) (e w).1 := fun j => by
        induction j with
        | zero => intro w; rfl
        | succ j ih =>
          intro w
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hsplit, ← ih w]
      obtain ⟨w, hw⟩ := e.surjective (v, 0)
      have := hpow N w
      rw [hw, hN, LinearMap.zero_apply, map_zero] at this
      exact this.symm
    have hker₀ : finrank ℂ (LinearMap.ker a₀) ≤ 1 := by
      rcases Nat.eq_zero_or_pos (L 0) with h0 | h0
      · exact (Submodule.finrank_le _).trans (by simp [h0])
      · refine (Submodule.finrank_mono (t := Submodule.span ℂ
          {(Pi.single ⟨L 0 - 1, by lia⟩ 1 : Fin (L 0) → ℂ)}) fun v hv => ?_).trans
          ((finrank_span_le_card _).trans (by simp))
        refine Submodule.mem_span_singleton.2 ⟨v ⟨L 0 - 1, by lia⟩, funext fun r => ?_⟩
        by_cases hr : (r : ℕ) = L 0 - 1
        · rw [show r = ⟨L 0 - 1, by lia⟩ from Fin.ext hr]
          simp
        · have := congrFun (LinearMap.mem_ker.1 hv) ⟨r + 1, by have := r.2; lia⟩
          simp [a₀] at this
          simp [Fin.ext_iff, hr, this]
    rw [cutPoly_eq_mul e (η₁ := 0) hsplit (fun v => rfl), ih,
      cutPoly_of_finrank_ker_le_one hn₀ hker₀, Fintype.card_fin, Fin.prod_univ_succ, map_mul]

/-- **The value at the zero covector.** -/
theorem cutPoly_zero {a : End ℂ (ι → ℂ)} (ha : IsNilpotent a) :
    cutPoly a 0 = MvPolynomial.map C (blockProd (fun k => complete ℤ k) a) := by
  classical
  obtain ⟨m, L, b, hL, hb⟩ := exists_stringBasis a ha
  rw [blockProd_stringBasis _ hL b hb, ← cutPoly_stringOp L]
  refine (cutPoly_conj b.equivFun (fun v => ?_) fun v => rfl).symm
  refine LinearMap.congr_fun (f := b.equivFun.toLinearMap ∘ₗ a)
    (g := stringOp L ∘ₗ b.equivFun.toLinearMap) (b.ext fun q => ?_) v
  have hbf : ∀ q', b.equivFun (b q') = Pi.basisFun ℂ _ q' := fun q' => by
    ext x
    simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hbf, stringOp_basisFun, hb]
  split_ifs <;> simp [hbf]

end Strings

/-- **A part killed by the covector kills `omega`.** -/
theorem omega_eq_zero_of_prod [Nonempty μ] (e : (ι → ℂ) ≃ₗ[ℂ] (κ → ℂ) × (μ → ℂ))
    {a : End ℂ (ι → ℂ)} {η : Dual ℂ (ι → ℂ)} {a₁ : End ℂ (κ → ℂ)} {η₁ : Dual ℂ (κ → ℂ)}
    {a₂ : End ℂ (μ → ℂ)} (hnil : IsNilpotent a) (h₂ : IsNilpotent a₂)
    (ha : ∀ v, e (a v) = (a₁ (e v).1, a₂ (e v).2)) (hη : ∀ v, η v = η₁ (e v).1) :
    omega a η = 0 := by
  rw [← constantCoeff_cutPoly hnil, cutPoly_eq_mul e ha hη, map_mul, cutPoly_zero h₂,
    constantCoeff_map, constantCoeff_blockProd h₂ (by simp [Fintype.card_pos]), map_zero, mul_zero]

section Decomposable

/-- An operator with a good basis is nilpotent. -/
theorem IsGoodBasis.isNilpotent {V : Type} [AddCommGroup V] [Module ℂ V] {ν : YoungDiagram}
    {a : End ℂ V} {η : Dual ℂ V} {b : Basis ν.cells ℂ V} (hb : IsGoodBasis ν a η b) :
    IsNilpotent a := by
  set k := ν.cells.sup Prod.fst + ν.cells.sup Prod.snd + 1 with hk
  refine ⟨k, b.ext fun p => ?_⟩
  rw [hb.pow_apply, dif_neg, LinearMap.zero_apply]
  intro h
  have h1 := Finset.le_sup (f := Prod.fst) h
  have h2 := Finset.le_sup (f := Prod.snd) p.2
  have h3 := content_iterate_nextCell p.1 k
  simp only [content] at h3
  lia

/-- The operator of the pattern in the coordinates of a diagram, the model of a good pair. -/
def cellOp (ν : YoungDiagram) : End ℂ (ν.cells → ℂ) :=
  patternOp (Pi.basisFun ℂ ν.cells)

/-- The covector of the pattern in the coordinates of a diagram. -/
def cellDual (ν : YoungDiagram) : Dual ℂ (ν.cells → ℂ) :=
  patternCovector (Pi.basisFun ℂ ν.cells)

/-- The coordinates follow the pattern. -/
theorem isGoodBasis_cellOp (ν : YoungDiagram) :
    IsGoodBasis ν (cellOp ν) (cellDual ν) (Pi.basisFun ℂ ν.cells) :=
  isGoodBasis_pattern _

/-- A sum of nilpotent operators is nilpotent. -/
theorem isNilpotent_of_prod {V V₁ V₂ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V₁]
    [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] (e : V ≃ₗ[ℂ] V₁ × V₂) {a : End ℂ V}
    {a₁ : End ℂ V₁} {a₂ : End ℂ V₂} (h₁ : IsNilpotent a₁) (h₂ : IsNilpotent a₂)
    (ha : ∀ v, e (a v) = (a₁ (e v).1, a₂ (e v).2)) : IsNilpotent a := by
  obtain ⟨N, hN⟩ := h₁
  obtain ⟨M, hM⟩ := h₂
  have hpow : ∀ k v, e ((a ^ k) v) = ((a₁ ^ k) (e v).1, (a₂ ^ k) (e v).2) := fun k => by
    induction k with
    | zero => intro v; simp
    | succ k ih => intro v; simp [pow_succ', ha, ih]
  refine ⟨N + M, LinearMap.ext fun v => e.injective ?_⟩
  rw [hpow, pow_add, hN, zero_mul, add_comm, pow_add, hM, zero_mul]
  simp

omit [Fintype ι] [DecidableEq ι] in
/-- A basis following a pattern and strings killed by the covector splits the pair. -/
theorem exists_prod_of_normalForm {ν : YoungDiagram} {p : ℕ} {k : Fin p → ℕ}
    {a : End ℂ (ι → ℂ)} {η : Dual ℂ (ι → ℂ)}
    (b : Basis (ν.cells ⊕ Σ i : Fin p, Fin (k i)) ℂ (ι → ℂ))
    (hl : ∀ c : ν.cells, a (b (.inl c)) = goodNext ν (fun c' => b (.inl c')) c ∧
      η (b (.inl c)) = diagValue c.1)
    (hr : ∀ q : Σ i : Fin p, Fin (k i), a (b (.inr q)) =
      (if h : (q.2 : ℕ) + 1 < k q.1 then b (.inr ⟨q.1, ⟨q.2 + 1, h⟩⟩) else 0) ∧
      η (b (.inr q)) = 0) :
    ∃ e : (ι → ℂ) ≃ₗ[ℂ] (ν.cells → ℂ) × ((Σ i : Fin p, Fin (k i)) → ℂ),
      (∀ v, e (a v) = (cellOp ν (e v).1, stringOp k (e v).2)) ∧
        ∀ v, η v = cellDual ν (e v).1 := by
  classical
  set e := b.equivFun.trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℂ ℂ) with he
  have hinl : ∀ c, e (b (.inl c)) = (Pi.basisFun ℂ _ c, 0) := fun c => by
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;>
      simp [he, Pi.single_apply, eq_comm, Finsupp.single_apply]
  have hinr : ∀ q, e (b (.inr q)) = (0, Pi.basisFun ℂ _ q) := fun q => by
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;>
      simp [he, Pi.single_apply, eq_comm, Finsupp.single_apply]
  refine ⟨e, fun v => LinearMap.congr_fun (f := e.toLinearMap ∘ₗ a)
    (g := LinearMap.prodMap (cellOp ν) (stringOp k) ∘ₗ e.toLinearMap) (b.ext fun x => ?_) v,
    fun v => LinearMap.congr_fun (f := η)
      (g := cellDual ν ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ e.toLinearMap) (b.ext fun x => ?_) v⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rcases x with c | q
    · rw [hinl, LinearMap.prodMap_apply, map_zero, (hl c).1,
        (isGoodBasis_cellOp ν).1, goodNext, goodNext]
      split_ifs
      · exact hinl _
      · exact map_zero e
    · rw [hinr, LinearMap.prodMap_apply, map_zero, (hr q).1, stringOp_basisFun]
      split_ifs
      · exact hinr _
      · exact map_zero e
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rcases x with c | q
    · rw [hinl, LinearMap.fst_apply, (hl c).2, (isGoodBasis_cellOp ν).2]
    · rw [hinr, LinearMap.fst_apply, map_zero, (hr q).2]

omit [DecidableEq ι] in
/-- **A pair with a string killed by the covector has `omega` zero.** -/
theorem omega_eq_zero_of_decomposable {ν : YoungDiagram} {p : ℕ} {k : Fin p → ℕ}
    (hp : ∃ i, 0 < k i) {a : End ℂ (ι → ℂ)} {η : Dual ℂ (ι → ℂ)}
    (b : Basis (ν.cells ⊕ Σ i : Fin p, Fin (k i)) ℂ (ι → ℂ))
    (hl : ∀ c : ν.cells, a (b (.inl c)) = goodNext ν (fun c' => b (.inl c')) c ∧
      η (b (.inl c)) = diagValue c.1)
    (hr : ∀ q : Σ i : Fin p, Fin (k i), a (b (.inr q)) =
      (if h : (q.2 : ℕ) + 1 < k q.1 then b (.inr ⟨q.1, ⟨q.2 + 1, h⟩⟩) else 0) ∧
      η (b (.inr q)) = 0) :
    omega a η = 0 := by
  classical
  obtain ⟨i, hi⟩ := hp
  have : Nonempty (Σ i : Fin p, Fin (k i)) := ⟨⟨i, ⟨0, hi⟩⟩⟩
  obtain ⟨e, ha, hη⟩ := exists_prod_of_normalForm b hl hr
  exact omega_eq_zero_of_prod e
    (isNilpotent_of_prod e (isGoodBasis_cellOp ν).isNilpotent (isNilpotent_stringOp k) ha)
    (isNilpotent_stringOp k) ha hη

omit [DecidableEq ι] in
/-- A stable summand killed by the covector kills `omega`. -/
theorem omega_eq_zero_of_isCompl {A B : Submodule ℂ (ι → ℂ)} (h : IsCompl A B)
    {a : End ℂ (ι → ℂ)} (hnil : IsNilpotent a) {η : Dual ℂ (ι → ℂ)} (hA : A ≤ A.comap a)
    (hB : B ≤ B.comap a) (hη : B ≤ LinearMap.ker η) (hB0 : B ≠ ⊥) : omega a η = 0 := by
  classical
  set uA := (Module.finBasis ℂ A).equivFun
  set uB := (Module.finBasis ℂ B).equivFun
  set p := Submodule.prodEquivOfIsCompl A B h
  have : Nonempty (Fin (finrank ℂ B)) :=
    ⟨⟨0, Nat.pos_of_ne_zero fun h0 => hB0 (Submodule.finrank_eq_zero.1 h0)⟩⟩
  set a₂ := uB.toLinearMap ∘ₗ a.restrict hB ∘ₗ uB.symm.toLinearMap with ha₂
  have hn₂ : IsNilpotent a₂ := (Module.End.isNilpotent.restrict hB hnil).map uB.conjRingEquiv
  refine omega_eq_zero_of_prod (p.symm.trans (uA.prodCongr uB))
    (a₁ := uA.toLinearMap ∘ₗ a.restrict hA ∘ₗ uA.symm.toLinearMap)
    (η₁ := η ∘ₗ A.subtype ∘ₗ uA.symm.toLinearMap) hnil hn₂ (fun v => ?_) fun v => ?_
  · obtain ⟨⟨x, y⟩, rfl⟩ := p.surjective v
    have hp : a (p (x, y)) = p (a.restrict hA x, a.restrict hB y) := by
      simp [p, Submodule.coe_prodEquivOfIsCompl']
    simp [hp, ha₂]
  · obtain ⟨⟨x, y⟩, rfl⟩ := p.surjective v
    simp [p, Submodule.coe_prodEquivOfIsCompl', LinearMap.mem_ker.1 (hη y.2)]

end Decomposable

end SkeinStructure.PlaneCurve

end
