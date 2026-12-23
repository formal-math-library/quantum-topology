/-
The operator of a rectangle read at the turned points.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.RotatedLinearization
import Canon.Lemmas.Links5.Proofs.TurnedRectangle.Limits

/-!
# The operator of a turned rectangle

The turn is conformal up to the edges.  So the operator of the turned representative at a turned
unknown is the value of the operator at the turned points, times the conjugate of the derivative of
the turn in the complex structure and the ratio of the scales.  The turned representative of a
holomorphic rectangle has the linearised equation as its operator, as the derivative of an almost
complex structure anticommutes with it.

## Main results

* `Links5.hasFDerivWithinAt_turnPoint`: the derivative of the turn up to the edges.
* `Links5.rectangleOperator_turnSection`: **the operator of a turned unknown**.
* `Links5.isTriangleLinearization_turnedRep`: **the turned linearisation**.
-/

open Set Filter HeegaardFloer Published5
open FloerAnalysis hiding rectangleStrip triangleStrip RectangleClass rectangleModuli
  rectangleStrip_eq
open FloerTheory.RectangleSigns (turnStrip turnBack turnDeriv turnDeriv_eq_inv mapsTo_turnStrip
  mapsTo_turnBack turnBack_turnStrip hasDerivAt_turnBack fderiv_familyInChart_anticomm
  cornerExp_ne_one_of_mem cexp_neg_eq_inv_cornerExp)
open FarFloer.ContactIndependence (frameStructure scaleBy triangleStrip triangleWeight
  triangleOperator IsTriangleLinearization mem_triangleStrip_of_mem_interior)
open FarFloer.Signs (IsFramedOn triangleWeight_pos contDiffWithinAt_frameInChart)
open Complex (equivRealProdCLM I slitPlane mem_slitPlane_iff)
open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace Links5

variable {k h : ℝ} {p : ℝ × ℝ}

/-- The rectangle is the strip without its two punctures. -/
theorem rectangleStrip_eq (h : ℝ) :
    rectangleStrip h = Punctured.puncturedStrip ({0, h} : Finset ℝ) :=
  FloerAnalysis.rectangleStrip_eq h

/-- **The derivative of the turn up to the edges.** -/
theorem hasFDerivWithinAt_turnPoint (hp : p ∈ rectangleStrip k) :
    HasFDerivWithinAt (turnPoint k) (planeMul (turnDeriv k (equivRealProdCLM.symm p))) strip p := by
  set q : ℂ → ℂ := fun z => -I * (1 - (cornerExp k z)⁻¹)
  set g : ℂ → ℂ := fun z => (Complex.log (q z) + π / 2 * I) / (π * I)
  have hsign : ∀ x ∈ rectangleStrip k, 0 ≤ (1 - (cornerExp k (equivRealProdCLM.symm x))⁻¹).im ∧
      1 - (cornerExp k (equivRealProdCLM.symm x))⁻¹ ≠ 0 := fun x hx => by
    rw [rectangleStrip_eq] at hx
    refine ⟨?_, fun e => cornerExp_ne_one_of_mem hx (c := k) (by simp) ?_⟩
    · rw [Complex.sub_im, Complex.one_im, Complex.inv_im, zero_sub, neg_div, neg_neg]
      exact div_nonneg (im_cornerExp_nonneg (by
        simpa [Complex.equivRealProdCLM_symm_apply] using hx.1.1)) (Complex.normSq_nonneg _)
    · exact inv_eq_one.1 (sub_eq_zero.1 e).symm
  set z := equivRealProdCLM.symm p
  have hE : cornerExp k z ≠ 1 :=
    cornerExp_ne_one_of_mem (rectangleStrip_eq k ▸ hp) (by simp)
  have h0 : cornerExp k z ≠ 0 := Complex.exp_ne_zero _
  have hslit : q z ∈ slitPlane := by
    obtain ⟨him, hne⟩ := hsign p hp
    rw [mem_slitPlane_iff]
    rcases him.lt_or_eq with h | h
    · exact Or.inl (by simpa [q] using h)
    · refine Or.inr fun h0 => hne (Complex.ext ?_ h.symm)
      simp [q, z] at h0
      simp only [Complex.sub_re, Complex.one_re, Complex.zero_re, Complex.inv_re]
      linarith
  have hd : HasDerivAt g (turnDeriv k z) z := by
    have h : HasDerivAt (cornerExp k) (cornerExp k z * (π * I)) z := by
      have e : cornerExp k = fun z => Complex.exp (π * I * (z - k * I)) := rfl
      rw [e]
      simpa using! (((hasDerivAt_id z).sub_const (k * I : ℂ)).const_mul (π * I : ℂ)).cexp
    refine ((((h.inv h0).const_sub 1).const_mul (-I)).clog hslit |>.add_const _ |>.div_const
      _).congr_deriv ?_
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have h1 : cornerExp k z - 1 ≠ 0 := sub_ne_zero.2 hE
    have h2 : 1 - (cornerExp k z)⁻¹ = (cornerExp k z - 1) / cornerExp k z := by field_simp
    rw [turnDeriv_eq_inv hE, Pi.inv_apply, h2]
    field_simp
  have he : ∀ x ∈ rectangleStrip k, turnPoint k x = holoMap g x := fun x hx => by
    obtain ⟨him, hne⟩ := hsign x hx
    simp only [turnPoint, holoMap, g, q, turnStrip, cornerInv, Complex.ofReal_zero, zero_mul,
      zero_add, cexp_neg_eq_inv_cornerExp]
    rw [← log_eq_log_neg_I_mul him hne]
  refine ((hasFDerivAt_holoMap hd).hasFDerivWithinAt).congr_of_eventuallyEq ?_ (he p hp)
  filter_upwards [rectangleStrip_mem_nhdsWithin hp] with x hx
  exact he x hx

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {r : StripRep d X} {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- The complex structure in the turned frame is that at the turned points. -/
theorem frameStructure_turnedRep (hK : IsTurnedStructure k K K') (hp : p ∈ rectangleStrip k) :
    frameStructure (turnedRep r K k) K' p = frameStructure r K (turnPoint k p) := by
  show (r.coframe (turnPoint k p)).comp ((K' (stripPoint p) (r.map (turnPoint k p)) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (r.frame (turnPoint k p))) = _
  rw [hK p hp]
  rfl

/-- **The equation at a turned point.** -/
theorem triangleOperator_turnedRep (hk : 0 < k) (hK : IsTurnedStructure k K K')
    (hp : p ∈ rectangleStrip k) (hsq : ∀ w, frameStructure r K (turnPoint k p)
      (frameStructure r K (turnPoint k p) w) = -w) {ξ η : ℝ × ℝ → Fin d → ℂ}
    (hη : DifferentiableWithinAt ℝ η strip (turnPoint k p))
    (he : ξ =ᶠ[𝓝[strip] p] η ∘ turnPoint k) :
    triangleWeight (turnPoint k p) • triangleOperator (turnedRep r K k) K' ξ p =
      triangleWeight p • scaleBy (conj (turnDeriv k (equivRealProdCLM.symm p)))
        (frameStructure r K (turnPoint k p)) (triangleOperator r K η (turnPoint k p)) := by
  have hq := mapsTo_turnPoint hk hp
  have hd : HasFDerivWithinAt (η ∘ turnPoint k) ((fderivWithin ℝ η strip (turnPoint k p)).comp
      (planeMul (turnDeriv k (equivRealProdCLM.symm p)))) strip p :=
    (hasFDerivWithinAt_inter' (rectangleStrip_mem_nhdsWithin hp)).1
      (hη.hasFDerivWithinAt.comp p ((hasFDerivWithinAt_turnPoint hp).mono inter_subset_left)
        fun x hx => (mapsTo_turnPoint hk hx.2).1)
  have hpt : ∀ {h : ℝ} {x : ℝ × ℝ}, x ∈ rectangleStrip h → x ∈ triangleStrip := fun hx =>
    ⟨hx.1, fun e => hx.2 (Or.inl e)⟩
  rw [triangleOperator, if_pos (hpt hp), triangleOperator, if_pos (hpt hq),
    he.fderivWithin_eq (he.self_of_nhdsWithin hp.1), hd.fderivWithin (TR.uniqueDiffOn_strip p hp.1),
    he.self_of_nhdsWithin hp.1, frameStructure_turnedRep hK hp]
  show _ • _ • (_ + _ + (scaleBy (conj (turnDeriv k (equivRealProdCLM.symm p)))
      (frameStructure r K (turnPoint k p))) (r.potential (turnPoint k p) (η (turnPoint k p)))) = _
  set c := turnDeriv k (equivRealProdCLM.symm p)
  set D := fderivWithin ℝ η strip (turnPoint k p)
  set J := frameStructure r K (turnPoint k p)
  have e : ∀ x y : ℝ, D (x, y) = x • D (1, 0) + y • D (0, 1) := fun x y => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  simp only [ContinuousLinearMap.comp_apply, planeMul_apply, one_mul, zero_mul, sub_zero,
    zero_sub, zero_add, add_zero, scaleBy, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    e (-c.im) c.re, e c.re c.im, map_add, map_smul, hsq, Complex.conj_re, Complex.conj_im,
    smul_add, smul_neg, smul_smul]
  module

/-- A real multiple of a complex multiple. -/
theorem scaleBy_ofReal_mul (a : ℝ) (c : ℂ) (J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (w : Fin d → ℂ) :
    scaleBy ((a : ℂ) * c) J w = a • scaleBy c J w := by
  simp [scaleBy, smul_smul]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- In a frame a complex structure squares to minus one. -/
theorem frameStructure_frameStructure (hr : IsFramedOn r (rectangleStrip h))
    (hsq : IsComplexOn h K) (hp : p ∈ rectangleStrip h) (w : Fin d → ℂ) :
    frameStructure r K p (frameStructure r K p w) = -w := by
  set J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := K (stripPoint p) (r.map p)
  have hJ : ∀ v, J (J v) = -v := hsq p hp _
  show r.coframe p (J (r.frame p (r.coframe p (J (r.frame p w))))) = -w
  rw [hr.frame_coframe hp, hJ, map_neg, hr.coframe_frame hp]

/-- **The operator of a turned unknown** is the turned value of the operator. -/
theorem rectangleOperator_turnSection (hk : 0 < k) (hK : IsTurnedStructure k K K')
    (hr : IsFramedOn r (rectangleStrip (dualHeight k))) (hsq : IsComplexOn (dualHeight k) K)
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ContDiffOn ℝ ∞ ξ (rectangleStrip (dualHeight k))) :
    rectangleOperator (turnedRep r K k) K' k (turnSection k ξ) =
      turnTarget (frameStructure r K) k (rectangleOperator r K (dualHeight k) ξ) := by
  funext p
  by_cases hp : p ∈ rectangleStrip k
  · have hq := mapsTo_turnPoint hk hp
    have h := triangleOperator_turnedRep (ξ := turnSection k ξ) hk hK hp
      (frameStructure_frameStructure hr hsq hq)
      (((hξ.differentiableOn (by simp)) _ hq).mono_of_mem_nhdsWithin
        (rectangleStrip_mem_nhdsWithin hq)) (by
          filter_upwards [rectangleStrip_mem_nhdsWithin hp] with x hx
          exact indicator_of_mem hx _)
    have hw : triangleWeight (turnPoint k p) ≠ 0 :=
      (triangleWeight_pos fun e => hq.2 (Or.inl e)).ne'
    have hw' : triangleWeight (turnPoint k p - (0, dualHeight k)) ≠ 0 :=
      (triangleWeight_pos fun e => hq.2 (Or.inr (sub_eq_zero.1 e))).ne'
    rw [turnTarget, indicator_of_mem hp, rectangleOperator, rectangleOperator, turnFactor,
      scaleBy_ofReal_mul, map_smul, ← smul_right_injective _ hw |>.eq_iff, smul_comm, h]
    simp only [rectangleScale_eq, smul_smul]
    congr 1
    field_simp
  · rw [rectangleOperator_of_notMem hp, turnTarget, indicator_of_notMem hp]

/-- Inner points go to inner points. -/
theorem turnPoint_mem_interior (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    turnPoint k p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
  have h : equivRealProdCLM.symm p ∈ complexStrip := by
    simpa [complexStrip, Complex.equivRealProdCLM_symm_apply] using hp.1
  refine ⟨?_, mem_univ _⟩
  simpa [turnPoint, holoMap, Complex.equivRealProdCLM_apply, complexStrip] using
    mapsTo_turnStrip (k := k) h

/-- The inverse of the turn is smooth inside and keeps the inner points. -/
theorem contDiffAt_holoMap_turnBack (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    ContDiffAt ℝ ∞ (holoMap (turnBack k)) p ∧
      holoMap (turnBack k) p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
  have hs : equivRealProdCLM.symm p ∈ complexStrip := by
    simpa [complexStrip, Complex.equivRealProdCLM_symm_apply] using hp.1
  have h : ContDiffAt ℂ ∞ (turnBack k) (equivRealProdCLM.symm p) :=
    (DifferentiableOn.contDiffOn (fun w hw =>
      (hasDerivAt_turnBack hw).differentiableAt.differentiableWithinAt)
      isOpen_complexStrip).contDiffAt (isOpen_complexStrip.mem_nhds hs)
  refine ⟨equivRealProdCLM.contDiff.contDiffAt.comp p
    ((h.restrict_scalars ℝ).comp p equivRealProdCLM.symm.contDiff.contDiffAt), ?_, mem_univ _⟩
  simpa [holoMap, Complex.equivRealProdCLM_apply, complexStrip] using mapsTo_turnBack (k := k) hs

/-- **The turned linearisation.**  The turned representative of a holomorphic rectangle has the
linearised equation as its operator. -/
theorem isTriangleLinearization_turnedRep (hk : 0 < k) (hK : IsTurnedStructure k K K')
    (hr : IsFramedOn r (rectangleStrip (dualHeight k))) (hsq : IsComplexOn (dualHeight k) K)
    (hhol : IsHolomorphicOn (dualHeight k) K r) (hl : IsTriangleLinearization r K) :
    IsTriangleLinearization (turnedRep r K k) K' := by
  intro ξ hξ p hp
  have hpr : p ∈ rectangleStrip k := mem_rectangleStrip_of_mem_interior hp
  set q := turnPoint k p
  have hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := turnPoint_mem_interior hp
  have hqr := mapsTo_turnPoint hk hpr
  have hIoo : ∀ {x : ℝ × ℝ}, x ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 x := (isOpen_Ioo.prod isOpen_univ).mem_nhds
  have hSq : rectangleStrip (dualHeight k) ∈ 𝓝 q :=
    Filter.mem_of_superset (hIoo hq) fun _ h => mem_rectangleStrip_of_mem_interior h
  have hcs : ∀ {x : ℝ × ℝ}, x ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      equivRealProdCLM.symm x ∈ complexStrip := fun hx => by
    simpa [complexStrip, Complex.equivRealProdCLM_symm_apply] using hx.1
  -- the unknown at the points turned back
  set η := ξ ∘ holoMap (turnBack k)
  have hη : ContDiffOn ℝ ∞ η (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := fun x hx => by
    obtain ⟨h1, h2⟩ := contDiffAt_holoMap_turnBack (k := k) hx
    exact ((hξ.1.2.1.contDiffAt (Filter.mem_of_superset (hIoo h2) fun _ h =>
      mem_triangleStrip_of_mem_interior h)).comp x h1).contDiffWithinAt
  have he : ∀ x ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ξ x = η (turnPoint k x) := fun x hx => by
    simp only [η, Function.comp_apply, turnPoint, holoMap, ContinuousLinearEquiv.symm_apply_apply,
      turnBack_turnStrip (hcs hx), ContinuousLinearEquiv.apply_symm_apply]
  have hstrip : strip ∈ 𝓝 p :=
    Filter.mem_of_superset (hIoo hp) fun _ h => (mem_rectangleStrip_of_mem_interior (h := k) h).1
  -- the functions differentiated in the two equations
  set G := fun x => r.frameInChart (r.map q) x (η x)
  set U := fun x => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map q) (r.map x)
  have hcc : HasFDerivAt (turnPoint k) (planeMul (turnDeriv k (equivRealProdCLM.symm p))) p :=
    (hasFDerivWithinAt_turnPoint hpr).hasFDerivAt hstrip
  have hzs := mem_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) (r.map q)
  have hGd : DifferentiableAt ℝ G q :=
    (((contDiffWithinAt_frameInChart hr hqr hzs).1.contDiffAt hSq).differentiableAt
      (by simp)).clm_apply ((hη.contDiffAt (hIoo hq)).differentiableAt (by simp))
  have hUd : DifferentiableAt ℝ U q :=
    ((contDiffWithinAt_chart_map hr hqr hzs).contDiffAt hSq).differentiableAt (by simp)
  have hG' : fderiv ℝ (fun x => (turnedRep r K k).frameInChart (r.map q) x (ξ x)) p =
      (fderiv ℝ G q).comp (planeMul (turnDeriv k (equivRealProdCLM.symm p))) := by
    have hev : (fun x => (turnedRep r K k).frameInChart (r.map q) x (ξ x)) =ᶠ[𝓝 p]
        fun x => G (turnPoint k x) := by
      filter_upwards [hIoo hp] with x hx
      rw [he x hx]
      rfl
    rw [hev.fderiv_eq]
    exact (hGd.hasFDerivAt.comp p hcc).fderiv
  have hU' : fderiv ℝ (fun x => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map q)
      ((turnedRep r K k).map x)) p =
      (fderiv ℝ U q).comp (planeMul (turnDeriv k (equivRealProdCLM.symm p))) := by
    show fderiv ℝ (U ∘ turnPoint k) p = _
    exact (hUd.hasFDerivAt.comp p hcc).fderiv
  have hDJ : (fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) K' (r.map q) (stripPoint p, e)) =
      fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) K (r.map q) (stripPoint q, e) := funext fun e => by
    simp only [familyInChart, hK p hpr]
    rfl
  set c := turnDeriv k (equivRealProdCLM.symm p)
  set J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := K (stripPoint q) (r.map q)
  have hJsq : ∀ w, J (J w) = -w := hsq q hqr _
  have hframe : ∀ w : Fin d → ℂ, r.frame q (scaleBy (conj c) (frameStructure r K q) w) =
      scaleBy (conj c) J (r.frame q w) := fun w => by
    show r.frame q ((conj c).re • w + (conj c).im • r.coframe q (J (r.frame q w))) =
      (conj c).re • r.frame q w + (conj c).im • J (r.frame q w)
    rw [map_add, map_smul, map_smul, hr.frame_coframe hqr]
  have hT := triangleOperator_turnedRep (ξ := ξ) (η := η) hk hK hpr
    (frameStructure_frameStructure hr hsq hqr)
    ((hη.contDiffAt (hIoo hq)).differentiableAt (by simp)).differentiableWithinAt
    (Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds (hIoo hp)) fun x hx => he x hx)
  have hL := frame_triangleOperator_of_contDiffOn hl hq (hIoo hq) hη
  have hanti := fderiv_familyInChart_anticomm (hsq q hqr) (r.map q) (r.frame q (η q))
  have hUs : fderiv ℝ U q (1, 0) = -J (fderiv ℝ U q (0, 1)) := by
    have h := hhol q hqr
    rw [mapVelocity, fderivWithin_of_mem_nhds (Filter.mem_of_superset hSq fun _ h => h.1)] at h
    exact h
  have hw : triangleWeight q ≠ 0 := (triangleWeight_pos fun e => hqr.2 (Or.inl e)).ne'
  have e : ∀ (D : ℝ × ℝ →L[ℝ] (Fin d → ℂ)) (a b : ℝ), D (a, b) = a • D (1, 0) + b • D (0, 1) :=
    fun D a b => by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
  show r.frame q (triangleOperator (turnedRep r K k) K' ξ p) = triangleWeight p •
    (fderiv ℝ (fun x => (turnedRep r K k).frameInChart (r.map q) x (ξ x)) p (1, 0) +
      (show Fin d → ℂ from K' (stripPoint p) (r.map q)
        (fderiv ℝ (fun x => (turnedRep r K k).frameInChart (r.map q) x (ξ x)) p (0, 1))) +
      fderiv ℝ (fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) K' (r.map q) (stripPoint p, e))
          (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map q) (r.map q)) (r.frame q (ξ p))
        (fderiv ℝ (fun x => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map q) ((turnedRep r K k).map x)) p
          (0, 1)))
  refine smul_right_injective _ hw ?_
  show triangleWeight q • _ = triangleWeight q • _
  rw [← map_smul, hT, map_smul, hframe, hL, hG', hU', hK p hpr, hDJ, he p hp]
  set Gs := fderiv ℝ G q (1, 0)
  set Gt := fderiv ℝ G q (0, 1)
  set Us := fderiv ℝ U q (1, 0)
  set Ut := fderiv ℝ U q (0, 1)
  set D := fderiv ℝ (fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) K (r.map q) (stripPoint q, e))
    (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map q) (r.map q)) (r.frame q (η q))
  have hDJt : D (J Ut) = -J (D Ut) := hanti Ut
  show triangleWeight p • scaleBy (conj c) J (triangleWeight q • (Gs + J Gt + D Ut)) =
    triangleWeight q • triangleWeight p •
    ((fderiv ℝ G q).comp (planeMul c) (1, 0) + J ((fderiv ℝ G q).comp (planeMul c) (0, 1)) +
      D ((fderiv ℝ U q).comp (planeMul c) (0, 1)))
  simp only [ContinuousLinearMap.comp_apply, planeMul_apply, one_mul, zero_mul, sub_zero,
    zero_sub, zero_add, add_zero, e (fderiv ℝ G q) c.re c.im, e (fderiv ℝ G q) (-c.im) c.re,
    e (fderiv ℝ U q) (-c.im) c.re]
  show _ = triangleWeight q • triangleWeight p • ((c.re • Gs + c.im • Gt) +
    J ((-c.im) • Gs + c.re • Gt) + D ((-c.im) • Us + c.re • Ut))
  rw [hUs]
  simp only [scaleBy, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
    map_neg, hJsq, hDJt, Complex.conj_re, Complex.conj_im, smul_add, smul_neg, neg_smul, smul_smul,
    neg_neg]
  module

end Links5

end
