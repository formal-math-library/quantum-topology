/-
The derivative in the height of the equation of a turned rectangle.
-/
import Canon.Lemmas.Links5.Proofs.TurnedRectangle.Operator
import Canon.Lemmas.Published5.RegularRectangle.HeightCutoff

/-!
# The derivative of a turned equation in the height

The rectangles of height `k + τ`, moved up by `τ`, have the same turned points.  So with the points
moving with the strip the turned structures are the original ones at a fixed point and at the dual
height, and their derivative is that of the dual height times the derivative of the structures.
The latter anticommutes with the structure, and the velocity of the turned map is the derivative of
the turn, in the structure, times the velocity.

## Main results

* `Links5.turnPoint_add`: the turned points at a moved height.
* `Links5.heightDerivative_turnedRep`: **the derivative of the turned equation**.
-/

open Set Filter HeegaardFloer Published5
open FloerAnalysis hiding rectangleStrip triangleStrip RectangleClass rectangleModuli
  rectangleStrip_eq
open FloerTheory.RectangleSigns (turnStrip turnDeriv turnRate trianglePoint_turnStrip
  hasDerivAt_dualHeight)
open FarFloer.ContactIndependence (frameStructure scaleBy triangleWeight)
open FarFloer.Signs (IsFramedOn triangleWeight_pos)
open Complex (equivRealProdCLM I)
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Links5

variable {k : ℝ} {p : ℝ × ℝ}

/-- At a height moved by `τ` the points moved by `τ` have the same turned points. -/
theorem turnPoint_add (k τ : ℝ) (p : ℝ × ℝ) : turnPoint (k + τ) (p.1, p.2 + τ) = turnPoint k p := by
  simp only [turnPoint, holoMap, turnStrip, Complex.equivRealProdCLM_symm_apply]
  congr 2
  push_cast
  ring

/-- The turn on the disk. -/
theorem stripPoint_turnPoint (hk : 0 < k) (hp : p ∈ rectangleStrip k) :
    stripPoint (turnPoint k p) = rectangleTurn k (stripPoint p) := by
  rw [Orientation.stripPoint_eq_stripMap, Orientation.stripPoint_eq_stripMap]
  exact trianglePoint_turnStrip hk (rectangleStrip_eq k ▸ hp)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {r : StripRep d X}
  {J : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- **The derivative of the turned equation in the height**, the points moving with the strip, is a
multiple of the turned derivative at fixed points. -/
theorem heightDerivative_turnedRep (hk : 0 < k) (hJ : IsSmoothOverRectangles (Ioi 0) J)
    (hr : IsFramedOn r (rectangleStrip (dualHeight k))) (hsq : ∀ h, 0 < h → IsComplexOn h (J h))
    (hhol : IsHolomorphicOn (dualHeight k) (J (dualHeight k)) r) :
    heightDerivative (turnedRep r (J (dualHeight k)) k)
        (fun h z => J (dualHeight h) (rectangleTurn h z)) k (fun _ => 1) =
      (-turnRate k) • turnTarget (frameStructure r (J (dualHeight k))) k
        (heightDerivative r J (dualHeight k) fun _ => 0) := by
  funext p
  by_cases hp : p ∈ rectangleStrip k
  swap
  · rw [Pi.smul_apply, turnTarget, indicator_of_notMem hp, smul_zero]
    exact if_neg hp
  set q := turnPoint k p
  have hq : q ∈ rectangleStrip (dualHeight k) := mapsTo_turnPoint hk hp
  have h0 : 0 < dualHeight k := dualHeight_pos hk
  set c := turnDeriv k (equivRealProdCLM.symm p)
  obtain ⟨A, hA⟩ : ∃ A : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      A = fun h => J h (stripPoint q) (r.map q) := ⟨_, rfl⟩
  obtain ⟨E, hE0⟩ : ∃ E : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), E = fderivWithin
      (F := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ℝ (fun a : ℝ × ℝ × ℝ => J a.1 (stripPoint a.2) (r.map q))
        (rectangleStrips (Ioi 0)) (dualHeight k, q) (1, 0, 0) := ⟨_, rfl⟩
  have hE : HasDerivAt A E (dualHeight k) := by
    have h1 := hJ.hasDerivAt (Ioi_mem_nhds h0) (r.map q) hq 0
    rw [← hE0] at h1
    have h2 : HasDerivAt (fun τ => A (dualHeight k + τ)) E (dualHeight k - dualHeight k) := by
      rw [sub_self, hA]
      simpa using h1
    simpa using h2.comp_sub_const (dualHeight k) (dualHeight k)
  have hEq : heightDerivative r J (dualHeight k) (fun _ => 0) q =
      rectangleScale (dualHeight k) q • r.coframe q (E (mapVelocity r q)) := by
    have h := heightDerivative_eq hJ (Ioi_mem_nhds h0) r hq fun _ => 0
    rw [deriv_const, neg_zero, ← hE0, ← rectangleScale_eq] at h
    have h1 : (0 : ℝ) • A (dualHeight k) + E = E := by
      rw [zero_smul ℝ (A (dualHeight k)), zero_add]
    rw [hA] at h1
    exact h.trans (congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) =>
      rectangleScale (dualHeight k) q • r.coframe q (L (mapVelocity r q))) h1)
  have hsqA : ∀ h, 0 < h → q ∈ rectangleStrip h → ∀ v, A h (A h v) = -v := by
    rw [hA]
    exact fun h h1 h2 v => hsq h h1 q h2 _ v
  have hanti : ∀ w, E (A (dualHeight k) w) = -A (dualHeight k) (E w) := fun w => by
    have hne : ∀ᶠ h in 𝓝 (dualHeight k), q ≠ (0, h) :=
      (continuousAt_const.prodMk continuousAt_id).eventually_ne
        (fun e => hq.2 (Or.inr e.symm)) |>.mono fun _ h => h.symm
    have hev : (fun h => (A h).comp (A h)) =ᶠ[𝓝 (dualHeight k)]
        fun _ => -ContinuousLinearMap.id ℝ (Fin d → ℂ) := by
      filter_upwards [hne, Ioi_mem_nhds h0] with h h1 h2
      exact ContinuousLinearMap.ext fun v => hsqA h h2
        ⟨hq.1, fun e => e.elim (fun e => hq.2 (Or.inl e)) h1⟩ v
    have h1 := (hE.clm_comp hE).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq hev)
    exact eq_neg_of_add_eq_zero_left (DFunLike.congr_fun h1 w)
  have hT : HasDerivAt (F := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (fun τ : ℝ => (1 + τ * deriv (fun _ : ℝ => (1 : ℝ)) p.2)⁻¹ •
        (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from J (dualHeight (k + τ))
          (rectangleTurn (k + τ) (stripPoint (p.1, p.2 + τ * 1))) (r.map q)))
      (-turnRate k • E) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ => dualHeight (k + τ)) (-turnRate k) 0 := by
      have h := hasDerivAt_dualHeight hk
      rw [← add_zero k] at h
      simpa using h.comp_const_add k 0
    have hE' : HasDerivAt A E (dualHeight (k + 0)) := by rwa [add_zero]
    have h2 : HasDerivAt (fun τ : ℝ => A (dualHeight (k + τ))) (-turnRate k • E) 0 :=
      HasDerivAt.scomp (h := fun τ => dualHeight (k + τ)) (0 : ℝ) hE' h1
    refine h2.congr_of_eventuallyEq ?_
    have h3 : ∀ᶠ τ in 𝓝 (0 : ℝ), (p.1, p.2 + τ) ≠ ((0 : ℝ), (0 : ℝ)) :=
      (continuousAt_const.prodMk (continuousAt_const.add continuousAt_id)).eventually_ne (by
        simpa using fun e => hp.2 (Or.inl e))
    have h4 : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < k + τ :=
      (continuousAt_const.add continuousAt_id).eventually_const_lt (by simpa using hk)
    filter_upwards [h3, h4] with τ h3 h4
    have h5 : (p.1, p.2 + τ) ∈ rectangleStrip (k + τ) := ⟨⟨hp.1.1, mem_univ _⟩, fun e => e.elim h3
      fun e => hp.2 (Or.inr (Prod.ext (congrArg Prod.fst e : p.1 = 0)
        (add_right_cancel (congrArg Prod.snd e : p.2 + τ = k + τ))))⟩
    have h6 := stripPoint_turnPoint h4 h5
    rw [turnPoint_add] at h6
    rw [deriv_const, mul_zero, add_zero, inv_one, mul_one, ← h6, hA]
    exact one_smul ℝ _
  set U : ℝ × ℝ → Fin d → ℂ := fun x => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map q) (r.map x)
  have hV : fderivWithin ℝ (U ∘ turnPoint k) strip p (0, 1) =
      c.re • mapVelocity r q + c.im • A (dualHeight k) (mapVelocity r q) := by
    have hU : HasFDerivWithinAt U (fderivWithin ℝ U strip q) strip q :=
      (((contDiffWithinAt_chart_map hr hq (mem_extChartAt_source _)).differentiableWithinAt
        (by simp)).mono_of_mem_nhdsWithin (rectangleStrip_mem_nhdsWithin hq)).hasFDerivWithinAt
    have hd := (hasFDerivWithinAt_inter' (rectangleStrip_mem_nhdsWithin hp)).1
      (hU.comp p ((hasFDerivWithinAt_turnPoint hp).mono inter_subset_left)
        fun x hx => (mapsTo_turnPoint hk hx.2).1)
    refine (DFunLike.congr_fun (hd.fderivWithin (TR.uniqueDiffOn_strip p hp.1)) (0, 1)).trans ?_
    have h1 : fderivWithin ℝ U strip q (1, 0) = -A (dualHeight k) (mapVelocity r q) := by
      rw [hA]
      exact hhol q hq
    have e : ∀ (D : ℝ × ℝ →L[ℝ] (Fin d → ℂ)) (a b : ℝ), D (a, b) = a • D (1, 0) + b • D (0, 1) :=
      fun D a b => by
        rw [← map_smul, ← map_smul, ← map_add]
        simp
    rw [ContinuousLinearMap.comp_apply, planeMul_apply, zero_mul, one_mul, zero_sub, zero_mul,
      one_mul, zero_add, e, h1, mapVelocity, smul_neg, neg_smul, neg_neg, add_comm]
  have hL : heightDerivative (turnedRep r (J (dualHeight k)) k)
        (fun h z => J (dualHeight h) (rectangleTurn h z)) k (fun _ => 1) p =
      rectangleScale k p • r.coframe q ((-turnRate k • E)
        (c.re • mapVelocity r q + c.im • A (dualHeight k) (mapVelocity r q))) := by
    refine (if_pos hp).trans ?_
    rw [rectangleScale_eq, ← hV, ← hT.deriv]
    rfl
  have hw : rectangleScale (dualHeight k) q ≠ 0 := by
    rw [rectangleScale_eq]
    exact mul_ne_zero (triangleWeight_pos fun e => hq.2 (Or.inr (sub_eq_zero.1 e))).ne'
      (triangleWeight_pos fun e => hq.2 (Or.inl e)).ne'
  have hF : ∀ v, frameStructure r (J (dualHeight k)) q (r.coframe q v) =
      r.coframe q (A (dualHeight k) v) := fun v => by
    rw [hA]
    exact congrArg (fun u => r.coframe q ((J (dualHeight k) (stripPoint q) (r.map q) :
      (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) u)) (hr.frame_coframe hq v)
  rw [hL, Pi.smul_apply, turnTarget, indicator_of_mem hp]
  show _ = (-turnRate k) • scaleBy (((rectangleScale k p / rectangleScale (dualHeight k) q : ℝ) :
    ℂ) * conj c) (frameStructure r (J (dualHeight k)) q)
      (heightDerivative r J (dualHeight k) (fun _ => 0) q)
  rw [hEq, scaleBy_ofReal_mul]
  simp only [scaleBy, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul, hF,
    hanti, map_neg, Complex.conj_re, Complex.conj_im, smul_add, smul_neg, neg_smul, smul_smul]
  match_scalars <;> field_simp

end Links5

end
