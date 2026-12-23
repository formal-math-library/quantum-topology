import Canon.Other.Proofs.Lemmas.Braid.Braiding.Pieces
import Canon.Other.Proofs.Lemmas.Knot.Isotopies
import Canon.Other.Proofs.Lemmas.Knot.Move
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# A good origin for a link

The origin is well placed when the shadow misses it, turns about it only with simple changes of
sense and somewhere anticlockwise on every component. The points to be avoided are the critical
values of the maps `(t, μ) ↦ q t + μ • q' t`, a null set by Sard's theorem in equal dimensions,
and far out to the west every component turns anticlockwise somewhere.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Canon

namespace Link

variable (L : Link)

lemma contDiff_deriv_shadow (i : Fin L.numComponents) : ContDiff ℝ ∞ (deriv (L.shadow i)) :=
  (contDiff_infty_iff_deriv.1 (L.contDiff_shadow_infty i)).2

lemma hasDerivAt_shadow (i : Fin L.numComponents) (t : ℝ) :
    HasDerivAt (L.shadow i) (deriv (L.shadow i) t) t :=
  ((L.contDiff_shadow_infty i).differentiable (by simp) t).hasDerivAt

lemma hasDerivAt_deriv_shadow (i : Fin L.numComponents) (t : ℝ) :
    HasDerivAt (deriv (L.shadow i)) (deriv (deriv (L.shadow i)) t) t :=
  ((L.contDiff_deriv_shadow i).differentiable (by simp) t).hasDerivAt

lemma deriv_shadow_periodic (i : Fin L.numComponents) :
    Function.Periodic (deriv (L.shadow i)) 1 := fun t => by
  simpa using L.deriv_shadow_add_int i t 1

private lemma hasDerivAt_fst {u : ℝ → ℝ × ℝ} {u' : ℝ × ℝ} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun x => (u x).1) u'.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hu

lemma hasDerivAt_shadow_snd (i : Fin L.numComponents) (t : ℝ) :
    HasDerivAt (fun x => (L.shadow i x).2) (deriv (L.shadow i) t).2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (L.hasDerivAt_shadow i t)

lemma hasDerivAt_shadow_fst (i : Fin L.numComponents) (t : ℝ) :
    HasDerivAt (fun x => (L.shadow i x).1) (deriv (L.shadow i) t).1 t :=
  hasDerivAt_fst (L.hasDerivAt_shadow i t)

/-- The derivative of the cross product of two curves in the plane. -/
lemma hasDerivAt_planeCross {u v : ℝ → ℝ × ℝ} {u' v' : ℝ × ℝ} {t : ℝ} (hu : HasDerivAt u u' t)
    (hv : HasDerivAt v v' t) : HasDerivAt (fun x => planeCross (u x) (v x))
      (planeCross u' (v t) + planeCross (u t) v') t := by
  have h₂ : ∀ {u : ℝ → ℝ × ℝ} {u' : ℝ × ℝ}, HasDerivAt u u' t →
      HasDerivAt (fun x => (u x).2) u'.2 t := fun h =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  refine (((hasDerivAt_fst hu).mul (h₂ hv)).sub ((h₂ hu).mul (hasDerivAt_fst hv))).congr_deriv ?_
  simp [planeCross]
  ring

lemma hasDerivAt_turn (i : Fin L.numComponents) (t : ℝ) :
    HasDerivAt (L.turn i) (planeCross (L.shadow i t) (deriv (deriv (L.shadow i)) t)) t :=
  (hasDerivAt_planeCross (L.hasDerivAt_shadow i t) (L.hasDerivAt_deriv_shadow i t)).congr_deriv
    (by rw [Braiding.planeCross_self, zero_add])

lemma continuous_turn (i : Fin L.numComponents) : Continuous (L.turn i) :=
  continuous_iff_continuousAt.2 fun t => (L.hasDerivAt_turn i t).continuousAt

lemma turn_periodic (i : Fin L.numComponents) : Function.Periodic (L.turn i) 1 := fun t => by
  simp [turn, L.shadow_periodic i t, L.deriv_shadow_periodic i t]

lemma turn_add_int (i : Fin L.numComponents) (t : ℝ) (k : ℤ) :
    L.turn i (t + k) = L.turn i t := by
  simp [turn, shadow_add_int, deriv_shadow_add_int]

/-- The origin is well placed: the shadow misses it, changes its sense about it only simply and
turns anticlockwise about it somewhere on every component. -/
structure IsCentred : Prop where
  ne_zero : ∀ i t, L.shadow i t ≠ 0
  simple_zero : ∀ i t, L.turn i t = 0 →
    planeCross (L.shadow i t) (deriv (deriv (L.shadow i)) t) ≠ 0
  exists_pos : ∀ i, ∃ t, 0 < L.turn i t

end Link

namespace Braiding

open Link (planeCross)

variable (L : Link)

/-- The point at parameter `μ` of the tangent line at `t`. -/
def tangentLine (i : Fin L.numComponents) (x : ℝ × ℝ) : ℝ × ℝ :=
  L.shadow i x.1 + x.2 • deriv (L.shadow i) x.1

/-- Where the map `tangentLine` is critical. -/
def tangentCritical (i : Fin L.numComponents) : Set (ℝ × ℝ) :=
  {x | x.2 * planeCross (deriv (deriv (L.shadow i)) x.1) (deriv (L.shadow i) x.1) = 0}

local instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

lemma volume_tangentCritical (i : Fin L.numComponents) :
    volume (tangentLine L i '' tangentCritical L i) = 0 := by
  let f' (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
        (deriv (L.shadow i) x.1 + x.2 • deriv (deriv (L.shadow i)) x.1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (L.shadow i) x.1)
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := f')
    (fun x _ => HasFDerivAt.hasFDerivWithinAt ?_) fun x hx => ?_
  · have hfst : HasFDerivAt (fun y : ℝ × ℝ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
      hasFDerivAt_fst
    have h₁ := (L.hasDerivAt_shadow i x.1).hasFDerivAt.comp x hfst
    have h₂ := (L.hasDerivAt_deriv_shadow i x.1).hasFDerivAt.comp x hfst
    refine (h₁.add ((hasFDerivAt_snd (p := x)).smul h₂)).congr_fderiv ?_
    ext <;> simp [f']
  · set u := deriv (L.shadow i) x.1 + x.2 • deriv (deriv (L.shadow i)) x.1 with hu
    set v := deriv (L.shadow i) x.1 with hv
    have hc : u.1 * v.2 - u.2 * v.1 = 0 := by
      simp only [hu, hv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have h : x.2 * planeCross _ _ = 0 := hx
      simp only [planeCross] at h
      linear_combination h
    show LinearMap.det (f' x : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = 0
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hker
    have hall := LinearMap.ker_eq_bot'.1 hker
    by_cases h₁ : v.1 = 0
    · by_cases h₂ : v.2 = 0
      · simpa using hall (0, 1) (by simp [f', ← hv, Prod.ext_iff, h₁, h₂])
      · simpa [h₂] using hall (v.2, -u.2) (by
          simp [f', ← hu, ← hv, Prod.ext_iff]
          exact ⟨by linarith, by ring⟩)
    · simpa [h₁] using hall (v.1, -u.1) (by
        simp [f', ← hu, ← hv, Prod.ext_iff]
        exact ⟨by ring, by linarith⟩)

variable {L}

/-- A vector with no component across a non-zero one is a multiple of it. -/
lemma exists_eq_smul_of_planeCross_eq_zero {u v : ℝ × ℝ} (hv : v ≠ 0)
    (h : planeCross u v = 0) : ∃ c : ℝ, u = c • v := by
  refine ⟨planeDot u v / planeDot v v, ?_⟩
  have := (planeDot_self_pos hv).ne'
  simp only [planeCross] at h
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, eq_div_iff this] <;> simp only [planeDot]
  · linear_combination v.2 * h
  · linear_combination -v.1 * h

lemma exists_pos_snd (hL : L.IsGeneric) (i : Fin L.numComponents) :
    ∃ t, 0 < (deriv (L.shadow i) t).2 := by
  by_contra! h
  have hd : Differentiable ℝ fun t => (L.shadow i t).2 := fun t =>
    (L.hasDerivAt_shadow_snd i t).differentiableAt
  have hanti : Antitone fun t => (L.shadow i t).2 :=
    antitone_of_deriv_nonpos hd fun t => by rw [(L.hasDerivAt_shadow_snd i t).deriv]; exact h t
  have hconst : ∀ t, (L.shadow i t).2 = (L.shadow i 0).2 := fun t => by
    have h₁ := hanti (Int.floor_le t)
    have h₂ := hanti (Int.lt_floor_add_one t).le
    have e₁ := L.shadow_add_int i 0 ⌊t⌋
    have e₂ := L.shadow_add_int i 0 (⌊t⌋ + 1)
    simp only [zero_add, Int.cast_add, Int.cast_one] at e₁ e₂
    simp only [e₁] at h₁
    simp only [e₂] at h₂
    exact le_antisymm h₁ h₂
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_zero (f := fun t => (L.shadow i t).1) zero_lt_one
    ((L.contDiff_shadow_infty i).continuous.fst.continuousOn)
    (by simpa using congrArg Prod.fst (L.shadow_periodic i 0).symm)
    fun t _ => L.hasDerivAt_shadow_fst i t
  refine hL.immersed i c (Prod.ext hc ?_)
  have hd : deriv (fun t => (L.shadow i t).2) c = 0 := by rw [funext hconst, deriv_const]
  rwa [(L.hasDerivAt_shadow_snd i c).deriv] at hd

/-- A non-empty open set contains a point off the critical values of all tangent line maps. -/
theorem exists_origin_mem {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ o ∈ U, ∀ i, o ∉ tangentLine L i '' tangentCritical L i := by
  obtain ⟨o, hoU, ho⟩ := not_subset.1 fun h : U ⊆ ⋃ i, tangentLine L i '' tangentCritical L i =>
    (hU.measure_pos volume hne).ne'
      (measure_mono_null h (measure_iUnion_null (volume_tangentCritical L)))
  simp only [mem_iUnion, not_exists] at ho
  exact ⟨o, hoU, ho⟩

/-- Some origin is well placed. -/
theorem exists_origin (hL : L.IsGeneric) : ∃ o : ℝ × ℝ, ∀ i,
    o ∉ tangentLine L i '' tangentCritical L i ∧
    ∃ t, 0 < planeCross (L.shadow i t - o) (deriv (L.shadow i) t) := by
  let U : Set (ℝ × ℝ) :=
    ⋂ i, {o | ∃ t, 0 < planeCross (L.shadow i t - o) (deriv (L.shadow i) t)}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => by
    rw [show {o : ℝ × ℝ | ∃ t, 0 < planeCross (L.shadow i t - o) (deriv (L.shadow i) t)} =
      ⋃ t, {o | 0 < planeCross (L.shadow i t - o) (deriv (L.shadow i) t)} from
        (iUnion_ofPred _).symm]
    refine isOpen_iUnion fun t => isOpen_lt continuous_const ?_
    simp only [planeCross]
    fun_prop
  choose t ht using exists_pos_snd hL
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ i, -planeCross (L.shadow i (t i)) (deriv (L.shadow i) (t i)) <
      R * (deriv (L.shadow i) (t i)).2 :=
    (eventually_all.2 fun i =>
      (tendsto_id.atTop_mul_const (ht i)).eventually_gt_atTop _).exists
  have hne : U.Nonempty := ⟨(-R, 0), mem_iInter.2 fun i => ⟨t i, by
    have := hR i
    simp only [planeCross, Prod.fst_sub, Prod.snd_sub] at this ⊢
    linarith⟩⟩
  obtain ⟨o, hoU, ho⟩ := exists_origin_mem (L := L) hU hne
  exact ⟨o, fun i => ⟨ho i, mem_iInter.1 hoU i⟩⟩

/-- Translating a well placed origin to zero centres a link in general position. -/
theorem isCentred_move_translation (hL : L.IsGeneric) {o : ℝ × ℝ}
    (ho : ∀ i, o ∉ tangentLine L i '' tangentCritical L i ∧
      ∃ t, 0 < planeCross (L.shadow i t - o) (deriv (L.shadow i) t)) :
    (L.move (.translation !₂[-o.1, -o.2, 0])).IsGeneric ∧
      (L.move (.translation !₂[-o.1, -o.2, 0])).IsCentred := by
  have hs : ∀ i t, (L.move (.translation !₂[-o.1, -o.2, 0])).shadow i t = L.shadow i t - o :=
    fun i t => by ext <;> simp [Link.shadow, Link.move, AmbientIsotopy.translation, sub_eq_add_neg]
  have hd : ∀ i, deriv ((L.move (.translation !₂[-o.1, -o.2, 0])).shadow i) =
      deriv (L.shadow i) := fun i => by
    ext1 t
    rw [funext (hs i)]
    exact deriv_sub_const o
  refine ⟨⟨fun i t => hd i ▸ hL.immersed i t, fun p q r hp hq hr h₁ h₂ => ?_,
      fun p q hp hq hpq h => ?_⟩, ⟨fun i t h => ?_, fun i t hf h => ?_, fun i => ?_⟩⟩
  · exact hL.double p q r hp hq hr (by simpa [hs] using h₁) (by simpa [hs] using h₂)
  · simpa [hd] using hL.transverse p q hp hq hpq (by simpa [hs] using h)
  · exact (ho i).1 ⟨(t, 0), by simp [tangentCritical],
      by simpa [tangentLine, hs, sub_eq_zero] using h⟩
  · simp only [Link.turn, hs, hd] at hf h
    obtain ⟨c, hc⟩ : ∃ c : ℝ, L.shadow i t - o = c • deriv (L.shadow i) t :=
      exists_eq_smul_of_planeCross_eq_zero (hL.immersed i t) hf
    refine (ho i).1 ⟨(t, -c), ?_, ?_⟩
    · rw [hc, planeCross_smul_left] at h
      simp only [tangentCritical, mem_ofPred_eq, planeCross] at h ⊢
      linarith
    · simp [tangentLine, ← hc]
  · obtain ⟨t, ht⟩ := (ho i).2
    exact ⟨t, by simpa [Link.turn, hs, hd] using ht⟩

/-- A link in general position has a translate with a well placed origin. -/
theorem exists_isCentred (hL : L.IsGeneric) :
    ∃ L' : Link, L.IsIsotopic L' ∧ L'.IsGeneric ∧ L'.IsCentred :=
  let ⟨o, ho⟩ := exists_origin hL
  ⟨L.move (.translation !₂[-o.1, -o.2, 0]), L.isIsotopic_move _, isCentred_move_translation hL ho⟩

end Braiding

end Canon
