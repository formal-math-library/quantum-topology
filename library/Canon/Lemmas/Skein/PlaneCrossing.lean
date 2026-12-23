/-
The model of a crossing in the plane and of its two resolutions, as arcs between four marked
points.
-/
import Canon.Lemmas.Skein.CrossArcs
import Canon.Lemmas.SurfaceDiagram.Pictures
import Canon.Skein.MulticurveLink

/-!
# A crossing in the plane and its resolutions

The four points `±3`, `±3i` of the plane are marked.  The two segments between opposite points
cross at `0`; each of the two resolutions of that crossing consists of two disjoint arcs, which
leave the axes only inside the disc of radius `√2`.
-/

open Set
open scoped Manifold ContDiff

namespace Skein.CrossingModel

open HomotopicMulticurves SurfaceDiagram CrossArcs

noncomputable section

attribute [local instance] Complex.finrank_real_complex_fact

/-- The marked points `±3` and `±3i`. -/
def marked : Set ℂ := {3, -3, 3 * Complex.I, -(3 * Complex.I)}

/-- A marked point has norm `3`. -/
theorem norm_of_mem_marked {z : ℂ} (hz : z ∈ marked) : ‖z‖ = 3 := by
  simp only [marked, mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> simp

/-- The first (`true`) or the second axis, as a path. -/
def axisPath (b : Bool) (u : ℝ) : ℂ := if b then ⟨u, 0⟩ else ⟨0, u⟩

/-- An arc of a resolution: with `A`, and with `B` (`isA = false`), the side `τ = ±1`. -/
def resPath (isA : Bool) (τ u : ℝ) : ℂ :=
  if isA then ⟨(u - τ * roundedAbs u) / 2, (u + τ * roundedAbs u) / 2⟩
  else ⟨(τ * roundedAbs u - u) / 2, (τ * roundedAbs u + u) / 2⟩

/-- A path given by its two coordinates, as a sum. -/
theorem mk_eq (x y : ℝ) : (⟨x, y⟩ : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I :=
  Complex.mk_eq_add_mul_I x y

/-- A path with smooth coordinates is smooth. -/
theorem contDiff_mk {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun u => (⟨f u, g u⟩ : ℂ) := by
  simp only [mk_eq]
  exact (Complex.ofRealCLM.contDiff.comp hf).add
    ((Complex.ofRealCLM.contDiff.comp hg).mul contDiff_const)

/-- The axes are smooth paths. -/
theorem contDiff_axisPath (b : Bool) : ContDiff ℝ ∞ (axisPath b) := by
  cases b
  · exact contDiff_mk contDiff_const contDiff_id
  · exact contDiff_mk contDiff_id contDiff_const

/-- The arcs of the resolutions are smooth paths. -/
theorem contDiff_resPath (isA : Bool) (τ : ℝ) : ContDiff ℝ ∞ (resPath isA τ) := by
  have h := contDiff_roundedAbs
  cases isA
  · exact contDiff_mk (((contDiff_const.mul h).sub contDiff_id).div_const 2)
      (((contDiff_const.mul h).add contDiff_id).div_const 2)
  · exact contDiff_mk ((contDiff_id.sub (contDiff_const.mul h)).div_const 2)
      ((contDiff_id.add (contDiff_const.mul h)).div_const 2)

/-- The coordinate along an arc of a resolution. -/
def along (isA : Bool) : ℂ →L[ℝ] ℝ :=
  if isA then Complex.imCLM + Complex.reCLM else Complex.imCLM - Complex.reCLM

/-- The coordinate across an arc of a resolution, which separates the two arcs. -/
def across (isA : Bool) : ℂ →L[ℝ] ℝ :=
  if isA then Complex.imCLM - Complex.reCLM else Complex.imCLM + Complex.reCLM

/-- The parameter is the coordinate along the arc. -/
theorem along_resPath (isA : Bool) (τ u : ℝ) : along isA (resPath isA τ u) = u := by
  cases isA <;> simp [along, resPath] <;> ring

/-- The coordinate across has the sign `τ`. -/
theorem across_resPath (isA : Bool) (τ u : ℝ) :
    across isA (resPath isA τ u) = τ * roundedAbs u := by
  cases isA <;> simp [across, resPath] <;> ring

/-- The square of the distance from the centre to a point of an arc of a resolution. -/
theorem normSq_resPath (isA : Bool) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (u : ℝ) :
    ‖resPath isA τ u‖ ^ 2 = (u * u + roundedAbs u ^ 2) / 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  cases isA <;> rcases hτ with rfl | rfl <;> simp [resPath] <;> ring

/-- A point of an arc is within distance `3` of the centre exactly when the parameter is. -/
theorem norm_resPath_lt_iff (isA : Bool) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (u : ℝ) :
    ‖resPath isA τ u‖ < 3 ↔ |u| < 3 := by
  have h := normSq_resPath isA hτ u
  have h0 := norm_nonneg (resPath isA τ u)
  rcases le_or_gt 2 (u * u) with h2 | h2
  · rw [roundedAbs_eq_abs h2, sq_abs] at h
    have e : ‖resPath isA τ u‖ = |u| :=
      (sq_eq_sq₀ h0 (abs_nonneg u)).1 (by rw [h, sq_abs]; ring)
    rw [e]
  · have h3 := roundedAbs_sq_le u
    exact iff_of_true (by nlinarith) (abs_lt.2 ⟨by nlinarith, by nlinarith⟩)

/-- The norm of a point of an axis. -/
theorem norm_axisPath (b : Bool) (u : ℝ) : ‖axisPath b u‖ = |u| := by
  cases b
  · rw [show axisPath false u = (u : ℂ) * Complex.I by simp [axisPath, Complex.ext_iff]]
    simp
  · rw [show axisPath true u = (u : ℂ) by simp [axisPath, Complex.ext_iff]]
    simp

/-- At `±3` the arcs of the resolutions reach the marked points of the axes. -/
theorem resPath_ends (isA : Bool) {τ u : ℝ} (hτ : τ = 1 ∨ τ = -1) (hu : u = 3 ∨ u = -3) :
    resPath isA τ u ∈ marked := by
  have hr : roundedAbs u = 3 := by
    rcases hu with rfl | rfl <;> rw [roundedAbs_eq_abs (by norm_num)] <;> norm_num
  cases isA <;> rcases hτ with rfl | rfl <;> rcases hu with rfl | rfl <;>
    norm_num [resPath, marked, hr, Complex.ext_iff]

/-- The change of parameter from `[0, 1]` to `[-3, 3]`. -/
def param (t : ℝ) : ℝ := 6 * t - 3

/-- The change of parameter is smooth. -/
theorem contDiff_param : ContDiff ℝ ∞ param :=
  (contDiff_const.mul contDiff_id).sub contDiff_const

/-- The velocity after the change of parameter. -/
theorem deriv_comp_param {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    deriv (fun t => f (param t)) t = (6 : ℝ) • deriv f (param t) := by
  have h1 : HasDerivAt param 6 t := by
    have := ((hasDerivAt_id t).const_mul 6).sub_const (3 : ℝ)
    simp only [id, mul_one] at this
    exact this
  exact ((hf.differentiable (by simp) (param t)).hasDerivAt.scomp t h1).deriv

/-- An axis has velocity `1` or `i`. -/
theorem deriv_axisPath (b : Bool) (u : ℝ) :
    deriv (axisPath b) u = if b then 1 else Complex.I := by
  have h := (hasDerivAt_id u).ofReal_comp
  cases b
  · rw [show axisPath false = fun u : ℝ => (u : ℂ) * Complex.I by
      funext v; simp [axisPath, Complex.ext_iff]]
    simpa using (h.mul_const Complex.I).deriv
  · rw [show axisPath true = fun u : ℝ => (u : ℂ) by funext v; simp [axisPath, Complex.ext_iff]]
    simpa using h.deriv

/-- The arcs of the resolutions are immersed. -/
theorem deriv_resPath_ne_zero (isA : Bool) (τ u : ℝ) : deriv (resPath isA τ) u ≠ 0 := by
  intro h0
  have hd := ((along isA).hasFDerivAt.comp_hasDerivAt u
    ((contDiff_resPath isA τ).differentiable (by simp) u).hasDerivAt).deriv
  rw [show (along isA ∘ resPath isA τ) = id from funext (along_resPath isA τ), h0, map_zero,
    deriv_id] at hd
  exact one_ne_zero hd

/-- The segment of an axis between two of the marked points. -/
def lineArc (b : Bool) : MarkedCurve 𝓘(ℝ, ℂ) ℂ marked :=
  PlaneMarkedCurve.arc marked (fun t => axisPath b (param t))
    ((contDiff_axisPath b).comp contDiff_param)
    (fun t _ => by
      rw [deriv_comp_param (contDiff_axisPath b), deriv_axisPath]
      cases b <;> simp)
    (by cases b <;> norm_num [axisPath, param, marked, Complex.ext_iff])
    (by cases b <;> norm_num [axisPath, param, marked, Complex.ext_iff])
    (fun t ht h => by
      have h3 := norm_of_mem_marked h
      rw [norm_axisPath] at h3
      rcases (abs_eq (by norm_num)).1 h3 with h4 | h4 <;> simp only [param] at h4 <;>
        linarith [ht.1, ht.2])

/-- An arc of a resolution between two of the marked points. -/
def resArc (isA : Bool) (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) : MarkedCurve 𝓘(ℝ, ℂ) ℂ marked :=
  PlaneMarkedCurve.arc marked (fun t => resPath isA τ (param t))
    ((contDiff_resPath isA τ).comp contDiff_param)
    (fun t _ => by
      rw [deriv_comp_param (contDiff_resPath isA τ)]
      exact smul_ne_zero (by norm_num) (deriv_resPath_ne_zero isA τ _))
    (resPath_ends isA hτ (Or.inr (by norm_num [param])))
    (resPath_ends isA hτ (Or.inl (by norm_num [param])))
    (fun t ht h => by
      have h3 := norm_of_mem_marked h
      have := (norm_resPath_lt_iff isA hτ (param t)).2
        (abs_lt.2 ⟨by unfold param; linarith [ht.1], by unfold param; linarith [ht.2]⟩)
      linarith)

variable {isA : Bool} {τ : ℝ} {hτ : τ = 1 ∨ τ = -1} {b : Bool}

/-- The points of a segment. -/
theorem lineArc_apply {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (lineArc b).toFun t = axisPath b (param t) :=
  PlaneMarkedCurve.arc_toFun_of_mem ht

/-- The points of an arc of a resolution. -/
theorem resArc_apply {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (resArc isA τ hτ).toFun t = resPath isA τ (param t) :=
  PlaneMarkedCurve.arc_toFun_of_mem ht

/-- A segment does not meet itself. -/
theorem injOn_lineArc : InjOn (lineArc b).toFun (Icc 0 1) := by
  intro t ht u hu h
  rw [lineArc_apply ht, lineArc_apply hu] at h
  cases b <;> simp [axisPath, param, Complex.ext_iff] at h <;> linarith

/-- An arc of a resolution does not meet itself. -/
theorem injOn_resArc : InjOn (resArc isA τ hτ).toFun (Icc 0 1) := by
  intro t ht u hu h
  rw [resArc_apply ht, resArc_apply hu] at h
  have := congrArg (along isA) h
  rw [along_resPath, along_resPath] at this
  simp only [param] at this
  linarith

/-- The vector along which an arc along a path leaves, the parameter being `6 t - 3`. -/
theorem outward_of_path {M : Set ℂ} {c : MarkedCurve 𝓘(ℝ, ℂ) ℂ M} {f : ℝ → ℂ} (hl : c.loop = false)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, c.toFun t = f (param t)) (hf : ContDiff ℝ ∞ f) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    c.outward t = (if t = 1 then (-6 : ℝ) else 6) • deriv f (param t) := by
  have key := PlaneMarkedCurve.mfderivWithin_of_arc_eq (γ := fun t => f (param t)) hl h
    (hf.comp contDiff_param) ht
  rw [deriv_comp_param hf] at key
  by_cases h1 : t = 1
  · rw [if_pos h1]
    exact (if_pos h1).trans ((congrArg (fun v : ℂ => -v) key).trans (neg_smul _ _).symm)
  · rw [if_neg h1]
    exact (if_neg h1).trans key

/-- The two segments are different. -/
theorem lineArc_ne : lineArc true ≠ lineArc false := fun e => by
  have h := congrArg (fun c : MarkedCurve 𝓘(ℝ, ℂ) ℂ marked => c.toFun 0) e
  simp only [lineArc_apply (left_mem_Icc.2 zero_le_one)] at h
  norm_num [axisPath, param, Complex.ext_iff] at h

/-- The two segments form a transverse multicurve. -/
theorem transverse_lines : IsTransverseMulticurve
    ({lineArc true, lineArc false} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ marked)) := by
  refine isTransverseMulticurve_pair rfl rfl lineArc_ne injOn_lineArc injOn_lineArc
    fun t ht u hu he => ?_
  rw [lineArc_apply ht, lineArc_apply hu] at he
  simp [axisPath, param, Complex.ext_iff] at he
  have ht' : t = 1 / 2 := by linarith [he.1]
  have hu' : u = 1 / 2 := by linarith [he.2]
  subst ht' hu'
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := norm_of_mem_marked h
    rw [lineArc_apply ht, norm_axisPath] at this
    norm_num [param] at this
  · rw [outward_of_path rfl (fun _ => lineArc_apply) (contDiff_axisPath _) ht,
      outward_of_path rfl (fun _ => lineArc_apply) (contDiff_axisPath _) hu] at h
    norm_num [deriv_axisPath] at h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
      (h ▸ Submodule.mem_span_singleton_self _)
    simp [Complex.ext_iff] at ha

/-- The two arcs of a resolution are different and disjoint. -/
theorem resArc_disjoint {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    (resArc isA 1 (Or.inl rfl)).toFun t ≠ (resArc isA (-1) (Or.inr rfl)).toFun u := by
  intro h
  rw [resArc_apply ht, resArc_apply hu] at h
  have := congrArg (across isA) h
  rw [across_resPath, across_resPath] at this
  linarith [roundedAbs_pos (param t), roundedAbs_pos (param u)]

/-- The two arcs of a resolution are different. -/
theorem resArc_ne : resArc isA 1 (Or.inl rfl) ≠ resArc isA (-1) (Or.inr rfl) := fun e =>
  resArc_disjoint (isA := isA) (left_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
    (by rw [e])

/-- The two arcs of a resolution form a transverse multicurve. -/
theorem transverse_resolution : IsTransverseMulticurve
    ({resArc isA 1 (Or.inl rfl), resArc isA (-1) (Or.inr rfl)} :
      Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ marked)) :=
  isTransverseMulticurve_pair rfl rfl resArc_ne injOn_resArc injOn_resArc
    fun _ ht _ hu he => absurd he (resArc_disjoint ht hu)

open Classical in
/-- The link on the two segments, the horizontal one on top. -/
def crossLink : MulticurveLink 𝓘(ℝ, ℂ) marked where
  curves := {lineArc true, lineArc false}
  transverse := transverse_lines
  Over a b := (∃ p, a ∈ multicurveStrands _ p ∧ b ∈ multicurveStrands _ p) ∧
    (b.1.1 = lineArc true → a.1.1 = lineArc true)
  mem_of_over _ _ h := h.1
  over_total p a ha b hb := by
    by_cases h : a.1.1 = lineArc true
    · exact Or.inl ⟨⟨p, ha, hb⟩, fun _ => h⟩
    · exact Or.inr ⟨⟨p, hb, ha⟩, fun e => absurd e h⟩
  over_trans a b c := by
    rintro ⟨⟨p, ha, hb⟩, h₁⟩ ⟨⟨q, hb', hc⟩, h₂⟩
    exact ⟨⟨p, ha, (hb.2.symm.trans hb'.2 : p = q) ▸ hc⟩, h₁ ∘ h₂⟩
  over_antisymm p _ a ha b hb h h' := by
    refine injOn_strands_pair rfl rfl lineArc_ne injOn_lineArc injOn_lineArc p ha hb ?_
    rcases eq_or_eq_of_pair a.1 with e | e <;> rcases eq_or_eq_of_pair b.1 with e' | e'
    · exact e.trans e'.symm
    · exact e.trans (h'.2 e).symm
    · exact (h.2 e').trans e'.symm
    · exact e.trans e'.symm

open Classical in
/-- The link on the two arcs of a resolution, which has no crossing. -/
def resLink (isA : Bool) : MulticurveLink 𝓘(ℝ, ℂ) marked where
  curves := {resArc isA 1 (Or.inl rfl), resArc isA (-1) (Or.inr rfl)}
  transverse := transverse_resolution
  Over a b := ∃ p, a ∈ multicurveStrands _ p ∧ b ∈ multicurveStrands _ p
  mem_of_over _ _ h := h
  over_total p _ ha _ hb := Or.inl ⟨p, ha, hb⟩
  over_trans a b c := by
    rintro ⟨p, ha, hb⟩ ⟨q, hb', hc⟩
    exact ⟨p, ha, (hb.2.symm.trans hb'.2 : p = q) ▸ hc⟩
  over_antisymm p _ a ha b hb _ _ := by
    refine injOn_strands_pair rfl rfl resArc_ne injOn_resArc injOn_resArc p ha hb ?_
    have he : a.1.1.toFun a.2 = b.1.1.toFun b.2 := ha.2.trans hb.2.symm
    have ha' := ha.1
    have hb' := hb.1
    rcases eq_or_eq_of_pair a.1 with e | e <;> rcases eq_or_eq_of_pair b.1 with e' | e' <;>
      rw [e] at he ha' <;> rw [e'] at he hb'
    · exact e.trans e'.symm
    · exact absurd he (resArc_disjoint ha' hb')
    · exact absurd he.symm (resArc_disjoint hb' ha')
    · exact e.trans e'.symm

/-- The points of the two segments are on the axes. -/
theorem axes_of_mem_crossLink {c : MarkedCurve 𝓘(ℝ, ℂ) ℂ marked} (hc : c ∈ crossLink.curves)
    {z : ℂ} (hz : z ∈ range c.toFun) : z.re = 0 ∨ z.im = 0 := by
  classical
  obtain ⟨t, rfl⟩ := hz
  rcases Multiset.mem_cons.1 (show c ∈ lineArc true ::ₘ {lineArc false} from hc) with rfl | h
  · exact Or.inr rfl
  · rw [Multiset.mem_singleton.1 h]
    exact Or.inl rfl

/-- The points of a resolution are off the axis across it. -/
theorem across_ne_zero_of_mem_resLink {c : MarkedCurve 𝓘(ℝ, ℂ) ℂ marked}
    (hc : c ∈ (resLink isA).curves) {z : ℂ} (hz : z ∈ range c.toFun) : across isA z ≠ 0 := by
  classical
  obtain ⟨t, rfl⟩ := hz
  rcases Multiset.mem_cons.1 (show c ∈ resArc isA 1 (Or.inl rfl) ::ₘ
    {resArc isA (-1) (Or.inr rfl)} from hc) with rfl | h
  · rw [resArc, PlaneMarkedCurve.arc_toFun, across_resPath]
    exact mul_ne_zero one_ne_zero (roundedAbs_pos _).ne'
  · rw [Multiset.mem_singleton.1 h, resArc, PlaneMarkedCurve.arc_toFun, across_resPath]
    exact mul_ne_zero (by norm_num) (roundedAbs_pos _).ne'

open Classical in
/-- **The crossing.** Where one strand of the link on the segments is strictly above another,
the point is the centre, the upper direction horizontal and the lower one vertical. -/
theorem crossing_eq {p : ℂ} {a b : crossLink.curves × ℝ}
    (ha : a ∈ multicurveStrands crossLink.curves p) (hb : b ∈ multicurveStrands crossLink.curves p)
    (hab : ¬crossLink.Over b a) :
    p = 0 ∧ (∃ r : ℝ, r ≠ 0 ∧ a.1.1.outward a.2 = (r : ℂ)) ∧
      ∃ r : ℝ, r ≠ 0 ∧ b.1.1.outward b.2 = (r : ℂ) * Complex.I := by
  have h : a.1.1 = lineArc true ∧ b.1.1 ≠ lineArc true := by
    by_contra h
    rw [not_and_or, not_not] at h
    rcases h with h | h
    · exact hab ⟨⟨p, hb, ha⟩, fun e => absurd e h⟩
    · exact hab ⟨⟨p, hb, ha⟩, fun _ => h⟩
  have hb2 : b.1.1 = lineArc false := (eq_or_eq_of_pair b.1).resolve_left h.2
  have ha1 := ha.1
  have hb1 := hb.1
  have ha2 := ha.2
  have hb3 := hb.2
  rw [h.1] at ha1 ha2
  rw [hb2] at hb1 hb3
  rw [lineArc_apply ha1] at ha2
  rw [lineArc_apply hb1] at hb3
  refine ⟨Complex.ext ?_ ?_, ?_, ?_⟩
  · rw [← hb3]; simp [axisPath]
  · rw [← ha2]; simp [axisPath]
  · refine ⟨if a.2 = 1 then -6 else 6, by split_ifs <;> norm_num, ?_⟩
    rw [h.1, outward_of_path rfl (fun _ => lineArc_apply) (contDiff_axisPath _) ha1, deriv_axisPath]
    simp only [↓reduceIte]
    split_ifs <;> simp
  · refine ⟨if b.2 = 1 then -6 else 6, by split_ifs <;> norm_num, ?_⟩
    rw [hb2, outward_of_path rfl (fun _ => lineArc_apply) (contDiff_axisPath _) hb1, deriv_axisPath]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp

/-- A function which starts at `0` and has no other zero up to `2` keeps the sign of its
derivative at `0`. -/
theorem pos_mul_of_hasDerivAt {φ : ℝ → ℝ} {c : ℝ} (h0 : φ 0 = 0) (hd : HasDerivAt φ c 0)
    (hc : c ≠ 0) (hcont : ContinuousOn φ (Icc 0 2)) (hne : ∀ t ∈ Ioc (0 : ℝ) 2, φ t ≠ 0) :
    0 < c * φ 2 := by
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 < c * (t⁻¹ * φ t) ∧ t < 2 := by
    refine Filter.Eventually.and ?_
      ((isOpen_Iio.eventually_mem (two_pos : (0 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds)
    have h := (hd.tendsto_slope.mono_left
      (nhdsWithin_mono 0 fun t (ht : t ∈ Ioi 0) => (ne_of_gt ht : t ≠ 0))).const_mul c
    filter_upwards [h.eventually (lt_mem_nhds (mul_self_pos.2 hc))] with t ht
    simpa [slope_def_field, h0, div_eq_inv_mul] using ht
  obtain ⟨t, ⟨ht, ht2⟩, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  replace ht0 : (0 : ℝ) < t := ht0
  have hct : 0 < c * φ t := by
    have := mul_pos ht ht0
    rwa [show c * (t⁻¹ * φ t) * t = c * φ t by field_simp] at this
  by_contra hle
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' ht2.le
    (continuousOn_const.mul (hcont.mono (Icc_subset_Icc_left ht0.le)))
    (show (0 : ℝ) ∈ Icc (c * φ 2) (c * φ t) from ⟨not_lt.1 hle, hct.le⟩)
  exact hne u ⟨ht0.trans_le hu.1, hu.2⟩ ((mul_eq_zero.1 hu0).resolve_left hc)

/-- **The orientation of a resolution.** Let `g` be coordinates about the crossing of
`crossLink` which carry the axes into themselves and the arc `resPath true 1` to points of the
resolution `isA`.  Then `g` keeps the orientation when `isA` is true and reverses it otherwise. -/
theorem sign_of_chart {isA : Bool} {g : ℂ → ℂ} {U : Set ℂ}
    (hball : Metric.closedBall 0 2 ⊆ U) (hg : ContinuousOn g U) (hinj : InjOn g U) (g0 : g 0 = 0)
    {D : ℂ →L[ℝ] ℂ} (hD : HasFDerivAt g D 0) (hD1 : (D 1).im = 0) (hD1' : D 1 ≠ 0)
    (hDI : (D Complex.I).re = 0) (hDI' : D Complex.I ≠ 0)
    (haxes : ∀ z ∈ Metric.closedBall (0 : ℂ) 2, z.re = 0 ∨ z.im = 0 →
      (g z).re = 0 ∨ (g z).im = 0)
    (harc : ∀ s ∈ Icc (-2 : ℝ) 2, across isA (g (resPath true 1 s)) ≠ 0) :
    0 < (if isA then (1 : ℝ) else -1) * ((D 1).re * (D Complex.I).im) := by
  have hα : (D 1).re ≠ 0 := fun h => hD1' (Complex.ext h hD1)
  have hβ : (D Complex.I).im ≠ 0 := fun h => hDI' (Complex.ext hDI h)
  have harm : ∀ u : ℂ, u = Complex.I ∨ u = -1 →
      0 < across isA (D u) * across isA (g ((2 : ℝ) • u)) := by
    intro u hu
    have hn : ‖u‖ = 1 := by rcases hu with rfl | rfl <;> simp
    have hm : ∀ t ∈ Icc (0 : ℝ) 2, t • u ∈ Metric.closedBall (0 : ℂ) 2 := fun t ht => by
      simpa [norm_smul, hn, abs_of_nonneg ht.1] using ht.2
    refine pos_mul_of_hasDerivAt (φ := fun t => across isA (g (t • u))) ?_ ?_ ?_ ?_ ?_
    · simp [g0]
    · have h1 : HasDerivAt (fun t : ℝ => t • u) u 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
      have h2 : HasDerivAt (fun t : ℝ => g (t • u)) (D u) 0 :=
        (zero_smul ℝ u).symm ▸ hD |>.comp_hasDerivAt 0 h1
      exact (across isA).hasFDerivAt.comp_hasDerivAt 0 h2
    · rcases hu with rfl | rfl <;> cases isA <;> simp [across, hD1, hDI, hα, hβ]
    · exact (across isA).continuous.comp_continuousOn (hg.comp
        (continuous_id.smul continuous_const).continuousOn fun t ht => hball (hm t ht))
    · intro t ht h
      have hne : g (t • u) ≠ 0 := fun e => by
        have := hinj (hball (hm t ⟨ht.1.le, ht.2⟩)) (hball (by simp)) (e.trans g0.symm)
        rcases hu with rfl | rfl <;> simp [ht.1.ne', Complex.ext_iff] at this
      refine hne ?_
      rcases haxes _ (hm t ⟨ht.1.le, ht.2⟩)
          (by rcases hu with rfl | rfl <;> simp) with h1 | h1 <;>
        cases isA <;> simp [across, h1, -Complex.real_smul] at h <;>
        first | exact Complex.ext h1 h | exact Complex.ext h h1
  have hcont : ContinuousOn (fun s => across isA (g (resPath true 1 s))) (Icc (-2) 2) :=
    (across isA).continuous.comp_continuousOn (hg.comp
      (contDiff_resPath true 1).continuous.continuousOn fun s hs => hball (by
        have h := normSq_resPath true (Or.inl rfl) s
        have h2 : s * s ≤ 4 := by nlinarith [hs.1, hs.2]
        have h3 : roundedAbs s ^ 2 ≤ 4 := by
          rcases le_or_gt 2 (s * s) with h4 | h4
          · rw [roundedAbs_eq_abs h4, sq_abs]; nlinarith
          · linarith [roundedAbs_sq_le s]
        rw [mem_closedBall_zero_iff]
        nlinarith [norm_nonneg (resPath true 1 s)]))
  have e1 : resPath true 1 2 = (2 : ℝ) • Complex.I := by
    norm_num [resPath, roundedAbs_eq_abs, Complex.ext_iff]
  have e2 : resPath true 1 (-2) = (2 : ℝ) • (-1 : ℂ) := by
    norm_num [resPath, roundedAbs_eq_abs, Complex.ext_iff]
  have hsame : 0 < across isA (g ((2 : ℝ) • Complex.I)) * across isA (g ((2 : ℝ) • (-1 : ℂ))) := by
    rw [← e1, ← e2]
    by_contra hle
    rcases mul_nonpos_iff.1 (not_lt.1 hle) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨s, hs, h⟩ := intermediate_value_Icc (by norm_num) hcont ⟨h2, h1⟩
      exact harc s hs h
    · obtain ⟨s, hs, h⟩ := intermediate_value_Icc' (by norm_num) hcont ⟨h1, h2⟩
      exact harc s hs h
  have key : 0 < across isA (D Complex.I) * across isA (D (-1 : ℂ)) := by
    have h := mul_pos (harm _ (Or.inl rfl)) (harm _ (Or.inr rfl))
    by_contra hle
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) hsame.le]
  cases isA <;> simp [across, hD1, hDI] at key ⊢ <;> linarith [key]

end

end Skein.CrossingModel
