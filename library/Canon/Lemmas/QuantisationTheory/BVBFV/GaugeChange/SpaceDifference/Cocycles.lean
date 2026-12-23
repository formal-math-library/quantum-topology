/-
Closed primitives against cocycles of the dual complex.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.DualComplex
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.Homotopy
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.Linearity

/-!
# Products with cocycles of the dual complex

Classes relative to the `B`-part have linear sections by combinations of the dual representatives,
and a sum of products of closed forms with such combinations is a sum of products of primitives
with the dual representatives, for primitives that change no representative.

## Main results

* `QuantisationTheory.BVBFV.exists_cocycleSections`: the sections.
* `QuantisationTheory.BVBFV.closedPrimitives`: the primitives.
-/

open scoped Manifold ContDiff Classical
open Module Manifold Manifold.LocalCohomology FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)

/-- A vector killed by the transposed differential gives closed forms in all degrees. -/
theorem formB_mem_ker_of_differentialB (q : ℕ) (b : W.Res → ℝ) (hb : differentialB W b = 0) :
    formB W q b ∈ LinearMap.ker
      (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q) := by
  have e₁ := congrArg Subtype.val (congrFun (familyDeriv_formB W b) (q + 1))
  have h0 : differentialBSigned W b = 0 := funext fun r => by
    rw [differentialBSigned_apply, hb]
    simp
  rw [h0, map_zero] at e₁
  exact e₁

/-- **Linear sections by combinations of the dual representatives.** -/
theorem exists_cocycleSections :
    ∃ repB : ∀ q, P.cohomologyB q →ₗ[ℝ] P.closedB q, (∀ q x, P.classB q (repB q x) = x) ∧
      ∀ q x, ∃ b, differentialB W b = 0 ∧ (repB q x).1 = formB W q b := by
  let Φ : ∀ q, LinearMap.ker (differentialB W) →ₗ[ℝ] P.closedB q := fun q =>
    LinearMap.codRestrict _ (formB W q ∘ₗ (LinearMap.ker (differentialB W)).subtype)
      fun b => formB_mem_ker_of_differentialB W q b.1 (LinearMap.mem_ker.1 b.2)
  have hsurj : ∀ q, Function.Surjective (P.classB q ∘ₗ Φ q) := fun q x => by
    by_cases hq : q ≤ n + 1
    · obtain ⟨p, hp, rfl⟩ : ∃ p, p ≤ n + 1 ∧ q = n + 1 - p := ⟨n + 1 - q, by omega, by omega⟩
      obtain ⟨b, hb, h, rfl⟩ := exists_cocycle W hp x
      exact ⟨⟨b, LinearMap.mem_ker.2 h⟩, rfl⟩
    · exact ⟨0, (P.cohomologyB_eq_zero (not_le.1 hq) _).trans
        (P.cohomologyB_eq_zero (not_le.1 hq) x).symm⟩
  choose s hs using fun q =>
    (P.classB q ∘ₗ Φ q).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (hsurj q))
  exact ⟨fun q => Φ q ∘ₗ s q, fun q x => LinearMap.congr_fun (hs q) x,
    fun q x => ⟨(s q x).1, LinearMap.mem_ker.1 (s q x).2, rfl⟩⟩

variable {r : Fin (n + 2) → ℕ} (γ : ∀ p : Fin (n + 1), Fin (r p.succ) → P.closedA p)
  (z : ∀ p : Fin (n + 2), Fin (r p) → W.Res → ℝ)

/-- The primitives of the products with cocycles. -/
def closedPrimitives : PrimitivesA W := fun s =>
  ∑ p : Fin (n + 1), ∑ i : Fin (r p.succ),
    z p.succ i s • (⟨degreeCast (W.deg s - 1) (γ p i).1.1,
      degreeCast_mem_relativeForms _ (γ p i).1⟩ :
        relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (W.deg s - 1))

theorem coe_closedPrimitives (s : W.Res) : (closedPrimitives W γ z s).1 =
    ∑ p : Fin (n + 1), ∑ i : Fin (r p.succ),
      z p.succ i s • degreeCast (W.deg s - 1) (γ p i).1.1 := by
  simp only [closedPrimitives, Submodule.coe_sum, Submodule.coe_smul]

variable (hz : ∀ p i, differentialB W (z p i) = 0)

include hz in
/-- They change no representative. -/
theorem changeFormA_closedPrimitives (q : W.Res) :
    changeFormA (closedPrimitives W γ z) q = 0 := by
  refine Subtype.ext ?_
  show degreeCast _ (Manifold.extDeriv _ (closedPrimitives W γ z q).1) +
    ∑ s, W.differential q s • degreeCast _ (closedPrimitives W γ z s).1 = 0
  have hd : Manifold.extDeriv (𝓡∂ (n + 1)) (closedPrimitives W γ z q).1 = 0 := by
    show relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart _
      (closedPrimitives W γ z q) = 0
    simp only [closedPrimitives, map_sum, map_smul]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun i _ => ?_
    refine smul_eq_zero_of_right _ ?_
    show Manifold.extDeriv (𝓡∂ (n + 1)) (degreeCast _ (γ p i).1.1) = 0
    rw [extDeriv_degreeCast, show Manifold.extDeriv (𝓡∂ (n + 1)) (γ p i).1.1 = 0 from
      LinearMap.mem_ker.1 (γ p i).2]
    simpa using degreeCast_smul (0 : ℝ)
      (0 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin ((p : ℕ) + 1)]→L[ℝ] ℝ)
  rw [hd, show degreeCast (W.deg q)
      (0 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg q - 1 + 1)]→L[ℝ] ℝ) = 0 by
    simpa using degreeCast_smul (q := W.deg q) (0 : ℝ)
      (0 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg q - 1 + 1)]→L[ℝ] ℝ), zero_add]
  have hterm : ∀ s, W.differential q s • degreeCast (W.deg q) (closedPrimitives W γ z s).1 =
      ∑ p : Fin (n + 1), ∑ i : Fin (r p.succ),
        (W.differential q s * z p.succ i s) • degreeCast (W.deg q) (γ p i).1.1 := fun s => by
    by_cases hD : W.differential q s = 0
    · simp [hD]
    · have hs : W.deg s - 1 = W.deg q := by
        have := not_imp_comm.1 (W.differential_eq_zero q s) hD; omega
      rw [coe_closedPrimitives, hs]
      simp only [degreeCast_self, Finset.smul_sum, smul_smul]
  simp only [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_smul]
  refine smul_eq_zero_of_left ?_ _
  exact (differentialB_apply W (z p.succ i) q).symm.trans (congrFun (hz p.succ i) q)

variable (B : ∀ p : Fin (n + 2), Fin (r p) → P.closedB (n + 1 - p))
  (hB : ∀ p i, (B p i).1 = formB W (n + 1 - (p : ℕ)) (z p i))

include hB in
/-- **The sum of products with cocycles is one with the dual representatives.** -/
theorem firstPrimitive_eq_firstSum :
    FieldTheoryResults.BV.firstPrimitive (fun p i => (γ p i).1) B =
      firstSum W (closedPrimitives W γ z) W.chiDual := by
  funext x
  refine ContinuousAlternatingMap.ext fun w => ?_
  refine Eq.trans ?_ (productSum_apply _ _ _ _ x w).symm
  set X : ∀ p : Fin (n + 1), Fin (r p.succ) → W.Res → ℝ := fun p i s =>
    crossValue ((γ p i).1.1 x.1) ((W.chiDual s).1 x.2) w with hX
  have hleft : ∀ (p : Fin (n + 1)) (i : Fin (r p.succ)),
      crossValue ((γ p i).1.1 x.1) ((B p.succ i).1.1 x.2) w = ∑ s, z p.succ i s * X p i s := by
    intro p i
    have e : (B p.succ i).1.1 =
        ∑ s, z p.succ i s • degreeCast (n + 1 - (p.succ : ℕ)) (W.chiDual s).1 := by
      rw [hB]
      refine funext fun y => ContinuousAlternatingMap.ext fun v => ?_
      refine (formB_apply W _ _ y v).trans (Eq.trans ?_ (map_sum (formEval y v) _ _).symm)
      exact Finset.sum_congr rfl fun s _ =>
        (congrArg (_ * ·) (degreeCast_apply (W.chiDual s).1 y v)).symm
    rw [e]
    exact crossValue_sum_degreeCast_right _ (fun s => (W.chiDual s).1)
      (fun s _ => Or.inl (by simp; omega)) _ x.2 w
  have hright : ∀ s, crossValue ((closedPrimitives W γ z s).1 x.1) ((W.chiDual s).1 x.2) w =
      ∑ p : Fin (n + 1), ∑ i : Fin (r p.succ), z p.succ i s * X p i s := by
    intro s
    have hs := W.deg_le s
    by_cases h0 : W.deg s = 0
    · refine (crossValue_eq_zero_of_ne (by omega) _ _ _).trans (Eq.symm ?_)
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun i _ => ?_
      exact mul_eq_zero_of_right _ (crossValue_eq_zero_of_ne (by omega) _ _ _)
    · have e : (closedPrimitives W γ z s).1 = ∑ k : (p : Fin (n + 1)) × Fin (r p.succ),
          z k.1.succ k.2 s • degreeCast (W.deg s - 1) (γ k.1 k.2).1.1 :=
        (coe_closedPrimitives W γ z s).trans (Fintype.sum_sigma' fun (p : Fin (n + 1))
          (i : Fin (r p.succ)) => z p.succ i s • degreeCast (W.deg s - 1) (γ p i).1.1).symm
      rw [e]
      refine (crossValue_sum_degreeCast_left (fun k : (p : Fin (n + 1)) × Fin (r p.succ) =>
        z k.1.succ k.2 s) (fun k => (γ k.1 k.2).1.1) (fun k _ => Or.inl (by omega)) _
          x.1 w).trans ?_
      exact Fintype.sum_sigma _
  have hLHS : FieldTheoryResults.BV.firstPrimitive (fun p i => (γ p i).1) B x w =
      ∑ p : Fin (n + 1), (-1 : ℝ) ^ (n + (n + 1) * (p.succ : ℕ)) *
        ∑ i : Fin (r p.succ), crossValue ((γ p i).1.1 x.1) ((B p.succ i).1.1 x.2) w := by
    refine (map_sum (pairEval x w) _ _).trans (Finset.sum_congr rfl fun p _ => ?_)
    rw [map_smul, map_sum, smul_eq_mul]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun i _ =>
      (crossValue_eq_externalWedge _ _ _ x w).symm)
  refine hLHS.trans ?_
  simp only [hleft, hright, Finset.mul_sum]
  refine Eq.trans ?_ (Finset.sum_comm (f := fun (s : W.Res) (p : Fin (n + 1)) =>
    ∑ i : Fin (r p.succ), kernelSign W s * (z p.succ i s * X p i s))).symm
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) Finset.sum_comm
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hp : (p : ℕ) + 1 = W.deg s
  · rw [kernelSign, ← hp, Fin.val_succ]
  · have hs := W.deg_le s
    rw [show X p i s = 0 from crossValue_eq_zero_of_ne (by omega) _ _ _]
    ring

end QuantisationTheory.BVBFV

end
