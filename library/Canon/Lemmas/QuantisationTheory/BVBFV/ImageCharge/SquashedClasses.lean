/-
The classes of the cycles of the squashed leaves.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CombinedPrimitives
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedSpace
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.LeafChange

/-!
# The classes of cycles of squashed leaves

A combination along a cycle of leaves regular along a seam has differential zero, so its squashed
forms of two widths differ by the differential of a form vanishing near the boundary: they have one
class.  A cycle of two families with a propagator has the class of the same combination of the
sheared family.  So the cycles of squashed leaves have in the sheared space of one width the
classes of its representatives.

## Main results

* `QuantisationTheory.BVBFV.combination_squashed_sub_mem`: the change of width is exact.
* `QuantisationTheory.BVBFV.IsPropagatedComplex.classA_combination_shearedFamily`: the shear.
* `QuantisationTheory.BVBFV.hasClassesOf_squashed`: the classes in the sheared space of another width.
-/

open Set Filter Function
open QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology Classical
open Manifold Manifold.LocalCohomology FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV AcyclicPair

variable {n : ℕ} {P : PolarisedManifold n}

section Width

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [CompactSpace S] {seam : S → P.M} {V : Set P.M} {B : S × ℝ → P.M} {p : P.M → S} {t : P.M → ℝ}
  {δ ε ε' : ℝ} (hC : IsSeamCollar (k := n) seam V B p t δ) {ι : Type} [Fintype ι] {deg : ι → ℕ}
  {χ : (i : ι) → (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin (deg i)]→L[ℝ] ℝ} {c : ι → ι → ℝ}
  (hχ : ∀ i, IsLeafRegular seam V p t δ (χ i) fun y =>
    ∑ j, if h : deg j = deg i + 1 then c i j • castForm h (χ j) y else 0)

include hC in
/-- The primitive of a change of width is a form with any conditions on the boundary. -/
theorem leafWidthPrimitive_mem_relativeForms (hε : ε ∈ Ioo 0 (δ / 8)) (hε' : ε' ∈ Ioo 0 (δ / 8))
    (s : Set P.N) {q : ℕ} {R : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hσ : IsSmoothForm ((𝓡∂ (n + 1)).prod 𝓘(ℝ))
      (pullback _ _ (leafFamily V B p t ε ε') R)) :
    leafWidthPrimitive V B p t ε ε' R ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q := by
  refine ⟨hC.isSmoothForm_leafPrimitive hε hε' hσ, fun z _ => ?_⟩
  refine BoundaryKernel.pullback_eq_zero_apply (hC.leafWidthPrimitive_eq_zero_of_notMem hε hε' ?_ R)
  intro hm
  exact ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
    (hC.isInteriorPoint _ (hC.middle_properties.2.1 hm)) (isBoundaryPoint_incl P z)

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] [CompactSpace S] hC in
include hχ in
/-- A leaf read in a renamed degree. -/
theorem isLeafRegular_castForm (i : ι) {q : ℕ} (hd : deg i = q) :
    IsLeafRegular seam V p t δ (castForm hd (χ i)) fun y =>
      ∑ j, if h : deg j = q + 1 then c i j • castForm h (χ j) y else 0 := by
  subst hd
  exact hχ i

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] [CompactSpace S] hC hχ
  [Fintype ι] in
/-- A squashed leaf in values. -/
theorem wedgeValue_squashed (e : ℝ) (i : ι) {q : ℕ} (hd : deg i = q) (x : P.M)
    (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    wedgeValue [⟨deg i, pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (seamSquash V B p t e) (χ i) x⟩] w =
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (seamSquash V B p t e) (castForm hd (χ i)) x w := by
  subst hd
  exact wedgeValue_singleton_apply (V := EuclideanSpace ℝ (Fin (n + 1))) _ w

include hC hχ in
/-- Along a cycle the primitives of the differentials cancel. -/
theorem sum_leafWidthPrimitive_eq_zero (hε : ε ∈ Ioo 0 (δ / 8)) (hε' : ε' ∈ Ioo 0 (δ / 8)) {q : ℕ}
    {v : ι → ℝ} (hv : ∀ i, deg i ≠ q → v i = 0) (hcyc : ∀ j, ∑ i, v i * c i j = 0) (x : P.M)
    (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ i with deg i = q, v i * leafWidthPrimitive V B p t ε ε'
      (fun y => ∑ j, if h : deg j = q + 1 then c i j • castForm h (χ j) y else 0) x w = 0 := by
  set R' : ι → (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin (q + 1)]→L[ℝ] ℝ := fun i y =>
    ∑ j, if h : deg j = q + 1 then c i j • castForm h (χ j) y else 0
  have hsum : (∑ i with deg i = q, v i • R' i) = 0 := by
    funext y
    refine ContinuousAlternatingMap.ext fun u => ?_
    show _ = (0 : ℝ)
    simp only [R', Finset.sum_apply, Pi.smul_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_filter_of_ne fun i _ hne => by
      by_contra hi
      exact hne (by simp [hv i hi]), Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : deg j = q + 1
    · simp only [dif_pos hj, ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← mul_assoc]
      rw [← Finset.sum_mul, hcyc j, zero_mul]
    · simp [dif_neg hj]
  have h := leafWidthPrimitive_sum (V := V) (B := B) (p := p) (t := t) (ε := ε) (ε' := ε')
    (R := R') (Finset.univ.filter fun i => deg i = q) v fun i hi => by
      obtain ⟨h3, h4⟩ := hC.isSmoothForm_pullback_leafFamily
        (isLeafRegular_castForm hχ i (Finset.mem_filter.1 hi).2) hε hε'
      exact h4 ▸ h3.extDeriv
  have h0 := leafWidthPrimitive_sum (V := V) (B := B) (p := p) (t := t) (ε := ε) (ε' := ε')
    (∅ : Finset ι) v (R := R') fun i hi => absurd hi (Finset.notMem_empty i)
  simp only [Finset.sum_empty] at h0
  rw [hsum, h0] at h
  have h' := congrArg (formEval x w) h.symm
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h'
  exact h'

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] [CompactSpace S] hC hχ in
/-- The difference of two combinations with coefficients in one degree. -/
theorem combination_sub_apply {s : Set P.N}
    (Φ Φ' : ∀ i, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s (deg i)) {q : ℕ} {v : ι → ℝ}
    (hv : ∀ i, deg i ≠ q → v i = 0) (x : P.M) (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    ((combination Φ' q v).1 - (combination Φ q v).1) x w = ∑ i with deg i = q, v i *
      (wedgeValue [⟨deg i, (Φ' i).1 x⟩] w - wedgeValue [⟨deg i, (Φ i).1 x⟩] w) := by
  show (combination Φ' q v).1 x w - (combination Φ q v).1 x w = _
  rw [combination_apply, combination_apply, ← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun i _ => (mul_sub _ _ _).symm).trans
    (Finset.sum_filter_of_ne fun i _ hne => ?_).symm
  by_contra hi
  exact hne (by simp [hv i hi])

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] [CompactSpace S] hC hχ
  [Fintype ι] in
/-- The change of a squashed leaf in values. -/
theorem wedgeValue_squashed_sub {s : Set P.N}
    (Φ Φ' : ∀ i, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s (deg i)) {i : ι} {q : ℕ}
    (hΦ : (Φ i).1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (seamSquash V B p t ε) (χ i))
    (hΦ' : (Φ' i).1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (seamSquash V B p t ε') (χ i))
    (hi : deg i = q) {x : P.M} {w : Fin q → EuclideanSpace ℝ (Fin (n + 1))} :
    wedgeValue [⟨deg i, (Φ' i).1 x⟩] w - wedgeValue [⟨deg i, (Φ i).1 x⟩] w =
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (seamSquash V B p t ε') (castForm hi (χ i)) x w -
        pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (seamSquash V B p t ε) (castForm hi (χ i)) x w := by
  have e : ∀ (e₀ : ℝ) (Ψ : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s (deg i)),
      Ψ.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (seamSquash V B p t e₀) (χ i) →
      wedgeValue [⟨deg i, Ψ.1 x⟩] w =
        pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (seamSquash V B p t e₀) (castForm hi (χ i)) x w := by
    intro e₀ Ψ h
    refine Eq.trans ?_ (wedgeValue_squashed e₀ i hi x w)
    exact congrArg (fun a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (deg i)]→L[ℝ] ℝ =>
      wedgeValue [⟨deg i, a⟩] w) (congrFun h x)
  rw [e ε' _ hΦ', e ε _ hΦ]

include hC hχ in
/-- **Squashed cycles of two widths differ by an exact form.** -/
theorem combination_squashed_sub_mem (hε : ε ∈ Ioo 0 (δ / 8)) (hε' : ε' ∈ Ioo 0 (δ / 8))
    (s : Set P.N) (Φ Φ' : ∀ i, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s (deg i))
    (hΦ : ∀ i, (Φ i).1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (seamSquash V B p t ε) (χ i))
    (hΦ' : ∀ i, (Φ' i).1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (seamSquash V B p t ε') (χ i))
    {q : ℕ} {v : ι → ℝ} (hv : ∀ i, deg i ≠ q → v i = 0) (hcyc : ∀ j, ∑ i, v i * c i j = 0) :
    (combination Φ' q v).1 - (combination Φ q v).1 ∈
      relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q := by
  have hdiff := combination_sub_apply Φ Φ' hv
  have hterm := fun i hi x w => wedgeValue_squashed_sub (x := x) (w := w) Φ Φ' (hΦ i) (hΦ' i)
    (hi : deg i = q)
  have hprim := sum_leafWidthPrimitive_eq_zero hC hχ hε hε' hv hcyc
  cases q with
  | zero =>
    refine (Submodule.mem_bot ℝ).2 (funext fun x => ContinuousAlternatingMap.ext fun w => ?_)
    refine (hdiff x w).trans (Eq.trans (Finset.sum_congr rfl fun i hi => ?_) (hprim x w))
    have hi0 := (Finset.mem_filter.1 hi).2
    rw [hterm i hi0 x w]
    exact congrArg (v i * ·) (DFunLike.congr_fun (congrFun
      (hC.seamSquash_sub_zero hε hε' (isLeafRegular_castForm hχ i hi0)) x) w)
  | succ m =>
    let T : ι → relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s m := fun i =>
      if hi : deg i = m + 1 then ⟨leafWidthPrimitive V B p t ε ε' (castForm hi (χ i)),
        leafWidthPrimitive_mem_relativeForms hC hε hε' s
          (hC.isSmoothForm_pullback_leafFamily (isLeafRegular_castForm hχ i hi) hε hε').1⟩ else 0
    refine ⟨∑ i with deg i = m + 1, v i • T i, ?_⟩
    funext x
    refine ContinuousAlternatingMap.ext fun w => ?_
    show formEval x w (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s m _) = _
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Eq.trans ?_ (hdiff x w).symm
    refine (add_eq_left.2 (hprim x w)).symm.trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := (Finset.mem_filter.1 hi).2
    rw [hterm i hi' x w, ← mul_add]
    simp only [T, dif_pos hi']
    exact congrArg (v i * ·) (DFunLike.congr_fun (congrFun
      (hC.seamSquash_sub hε hε' (isLeafRegular_castForm hχ i hi')) x) w).symm

end Width

variable {R : Type} [Fintype R] {deg : R → ℕ}
  {χ : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (deg r)}
  {ψ : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - deg r)}
  {D : R → R → ℝ} {η : P.PairForm n}

/-- **A cycle has the class of the same combination of the sheared family.** -/
theorem IsPropagatedComplex.classA_combination_shearedFamily (h : IsPropagatedComplex χ ψ D η)
    {q : ℕ} {v : R → ℝ} (hv : ∀ r, deg r ≠ q → v r = 0)
    (β β' : P.closedA q) (hβ : β.1 = combination (shearedFamily χ ψ) q v)
    (hβ' : β'.1 = combination χ q v) : P.classA q β = P.classA q β' := by
  obtain ⟨φ, γ, c, -, hγ, hval, hc⟩ := h.exists_combination q (P.classA q β')
  set v₀ : R → ℝ := fun r => P.wedgeIntegral (ψ r).1 φ.1.1
  have hv₀ : ∀ r, deg r ≠ q → v₀ r = 0 := fun r hr =>
    P.wedgeIntegral_eq_zero_of_ne (by have := h.deg_le r; omega) _ _
  obtain ⟨c', hc'⟩ := h.exists_boundary_of_classA_eq β' γ hγ.symm
  have hN : ∀ u, v u + (∑ r, pairingShear χ ψ u r * v r) -
      (v₀ u + ∑ r, pairingShear χ ψ u r * v₀ r) = ∑ t, c' t * D t u := fun u => by
    rw [← hc' u, hβ', hval, ← h.wedgeIntegral_combination_fst hv u,
      ← h.wedgeIntegral_combination_fst hv₀ u]
    ring
  have hNv : (fun u => ∑ r, pairingShear χ ψ u r * v r) = fun u => ∑ t, c t * D t u := by
    funext u
    rw [← hc u]
    have h2 : ∑ r, pairingShear χ ψ u r * ((v r + ∑ r', pairingShear χ ψ r r' * v r') -
        (v₀ r + ∑ r', pairingShear χ ψ r r' * v₀ r')) = 0 := by
      simp only [hN, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [← mul_zero (c' t), ← h.differential_shear u t, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    have h3 : ∀ w : R → ℝ, ∑ r, pairingShear χ ψ u r * ∑ r', pairingShear χ ψ r r' * w r' = 0 :=
      fun w => by
        simp only [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun r' _ => by rw [← Finset.sum_mul, h.shear_shear, zero_mul]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, h3] at h2
    linarith
  rw [← sub_eq_zero, ← map_sub]
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  show β.1.1 - β'.1.1 ∈ relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q
  rw [hβ, hβ', combination_shearedFamily hv, hNv]
  show (combination χ q v).1 - (combination χ q fun u => ∑ t, c t * D t u).1 -
    (combination χ q v).1 ∈ relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q
  rw [sub_sub_cancel_left]
  exact neg_mem (h.combination_boundary_mem q c)

section Squashed

variable {P₁ P₂ : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {V : Set P.M} {B : G.S × ℝ → P.M} {p : P.M → G.S} {t : P.M → ℝ} {δ ε ε' : ℝ}

/-- **The cycles of the squashed leaves of one width have the classes of the sheared space of
another.** -/
theorem hasClassesOf_squashed (hC : IsSeamCollar (k := n) G.seam V B p t δ)
    (hA : ∀ R, IsLeafRegular G.seam V p t δ (chi R) fun y =>
      ∑ K, if h : joinedDegree c₁ c₂ K = joinedDegree c₁ c₂ R + 1 then
        chiDifferential G c₁ c₂ R K • castForm h (chi K) y else 0)
    (hB : ∀ R, IsLeafRegular G.seam V p t δ (chiDual R) fun y =>
      ∑ K, if h : n + 1 - joinedDegree c₁ c₂ K = n + 1 - joinedDegree c₁ c₂ R + 1 then
        chiDualDifferential G c₁ c₂ R K • castForm h (chiDual K) y else 0)
    (hε : ε ∈ Ioo 0 (δ / 8)) (hε' : ε' ∈ Ioo 0 (δ / 8))
    {χ χ' : ∀ R, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (joinedDegree c₁ c₂ R)}
    {ψ ψ' : ∀ R, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart
      (n + 1 - joinedDegree c₁ c₂ R)}
    (hχ : ∀ R, (χ R).1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (seamSquash V B p t ε) (chi R))
    (hψ : ∀ R, (ψ R).1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (seamSquash V B p t ε) (chiDual R))
    (hχ' : ∀ R, (χ' R).1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (seamSquash V B p t ε') (chi R))
    (hψ' : ∀ R, (ψ' R).1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (seamSquash V B p t ε') (chiDual R))
    {η : P.PairForm n} (h : IsPropagatedComplex χ ψ (chiDifferential G c₁ c₂) η) :
    HasClassesOf h.shearedSpace (fun r => (χ' r).1) fun r => (ψ' r).1 where
  classA_eq q v β β' hv hcyc hval := by
    have hcyc' : ∀ s, ∑ r, v r * chiDifferential G c₁ c₂ r s = 0 := fun s =>
      (differentialA_apply _ v s).symm.trans (congrFun hcyc s)
    have hβ : β.1 = combination (shearedFamily χ ψ) q v := relativeForms_ext_apply fun x w =>
      (hval x w).1.trans (combination_apply _ q v x w).symm
    have hβ' : β'.1 = combination χ' q v := relativeForms_ext_apply fun x w =>
      (hval x w).2.trans (combination_apply _ q v x w).symm
    have hmem : combination χ q v ∈ LinearMap.ker
        (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q) := by
      refine LinearMap.mem_ker.2 ((extDeriv_combination χ h.extDeriv_fst hv).trans ?_)
      rw [show (fun s => ∑ r, v r * chiDifferential G c₁ c₂ r s) = 0 from funext hcyc', map_zero]
      rfl
    rw [h.classA_combination_shearedFamily hv β ⟨_, hmem⟩ hβ rfl, ← sub_eq_zero, ← map_sub]
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    show (combination χ q v).1 - β'.1.1 ∈
      relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q
    rw [hβ']
    exact combination_squashed_sub_mem hC hA hε' hε P.aPart χ' χ hχ' hχ hv hcyc'
  classB_eq q v β β' hv hcyc hval := by
    have hcyc' : ∀ s, ∑ r, v r * chiDualDifferential G c₁ c₂ r s = 0 := fun s => by
      simp only [chiDualDifferential_eq]
      rw [← mul_zero ((-1 : ℝ) ^ (n + 1 + joinedDegree c₁ c₂ s)),
        show (0 : ℝ) = ∑ r, chiDifferential G c₁ c₂ s r * v r from
          ((differentialB_apply _ v s).symm.trans (congrFun hcyc s)).symm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [← sub_eq_zero, ← map_sub]
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    show β.1.1 - β'.1.1 ∈ relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q
    rw [show β.1 = combination ψ q v from relativeForms_ext_apply fun x w =>
        (hval x w).1.trans (combination_apply _ q v x w).symm,
      show β'.1 = combination ψ' q v from relativeForms_ext_apply fun x w =>
        (hval x w).2.trans (combination_apply _ q v x w).symm]
    exact combination_squashed_sub_mem (deg := fun R => n + 1 - joinedDegree c₁ c₂ R) hC hB hε' hε
      P.bPart ψ' ψ hψ' hψ hv hcyc'

end Squashed

end QuantisationTheory.BVBFV

end
