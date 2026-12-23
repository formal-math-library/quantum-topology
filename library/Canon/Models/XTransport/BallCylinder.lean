import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic

open Set Metric Filter Topology unitInterval

namespace XTransport

variable {E : Type*} [NormedAddCommGroup E]

/-- The distance from `c`, measured in units of `r` and capped at `1`. -/
noncomputable def relDist (c : E) (r : ℝ) (v : E) : ℝ := min 1 (‖v - c‖ / r)

/-- The factor by which the retraction shrinks `v - c`: `max 0 (2d - t) / ((2 - t) d)`,
`d` the capped relative distance. -/
noncomputable def radialFactor (c : E) (r : ℝ) (v : E) (t : ℝ) : ℝ :=
  max 0 (2 * relDist c r v - t) / ((2 - t) * relDist c r v)

/-- The capped relative distance is continuous. -/
theorem continuous_relDist (c : E) (r : ℝ) : Continuous (relDist c r) := by
  unfold relDist
  fun_prop

/-- The capped relative distance is nonnegative. -/
theorem relDist_nonneg (c : E) {r : ℝ} (hr : 0 < r) (v : E) : 0 ≤ relDist c r v :=
  le_min zero_le_one (div_nonneg (norm_nonneg _) hr.le)

/-- The capped relative distance is at most `1`. -/
theorem relDist_le_one (c : E) (r : ℝ) (v : E) : relDist c r v ≤ 1 := min_le_left _ _

/-- The capped relative distance vanishes exactly at the centre. -/
theorem relDist_eq_zero_iff (c : E) {r : ℝ} (hr : 0 < r) (v : E) :
    relDist c r v = 0 ↔ v = c := by
  unfold relDist
  constructor
  · intro h
    rcases min_eq_iff.1 h with h | h
    · exact absurd h.1 one_ne_zero
    · rw [div_eq_zero_iff] at h
      rcases h.1 with h | h
      · exact sub_eq_zero.1 (norm_eq_zero.1 h)
      · exact absurd h hr.ne'
  · rintro rfl
    simp

/-- The capped relative distance is `1` outside the open ball. -/
theorem relDist_eq_one (c : E) {r : ℝ} (hr : 0 < r) {v : E} (hv : r ≤ ‖v - c‖) :
    relDist c r v = 1 :=
  min_eq_left ((one_le_div hr).2 hv)

/-- The radial factor lies in `[0, 1]` for heights in `[0, 1]`. -/
theorem radialFactor_mem_Icc (c : E) {r : ℝ} (hr : 0 < r) (v : E) (t : I) :
    radialFactor c r v t ∈ Icc (0 : ℝ) 1 := by
  have hd0 := relDist_nonneg c hr v
  have hd1 := relDist_le_one c r v
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  unfold radialFactor
  refine ⟨div_nonneg (le_max_left _ _) (mul_nonneg (by linarith) hd0), ?_⟩
  rcases hd0.eq_or_lt with h | h
  · rw [← h]
    simp
  · refine div_le_one_of_le₀ (max_le (mul_nonneg (by linarith) hd0) ?_)
      (mul_nonneg (by linarith) hd0)
    nlinarith

variable [NormedSpace ℝ E]

/-- The moving vector `φ • (v - c)` of the retraction. -/
noncomputable def radialMove (c : E) (r : ℝ) (p : E × I) : E :=
  radialFactor c r p.1 p.2 • (p.1 - c)

/-- The moving vector is no longer than `v - c`. -/
theorem norm_radialMove_le (c : E) {r : ℝ} (hr : 0 < r) (p : E × I) :
    ‖radialMove c r p‖ ≤ ‖p.1 - c‖ := by
  have h := radialFactor_mem_Icc c hr p.1 p.2
  unfold radialMove
  rw [norm_smul, Real.norm_of_nonneg h.1]
  exact mul_le_of_le_one_left (norm_nonneg _) h.2

/-- The moving vector is continuous, the centre included: there it is squeezed to `0`. -/
theorem continuous_radialMove (c : E) {r : ℝ} (hr : 0 < r) :
    Continuous (radialMove c r) := by
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  by_cases hp : p.1 = c
  · have h0 : radialMove c r p = 0 := by
      unfold radialMove
      rw [hp, sub_self, smul_zero]
    unfold ContinuousAt
    rw [h0]
    refine squeeze_zero_norm (norm_radialMove_le c hr) ?_
    have : Tendsto (fun q : E × I ↦ ‖q.1 - c‖) (𝓝 p) (𝓝 ‖p.1 - c‖) :=
      ((continuous_fst.sub continuous_const).norm).continuousAt
    rwa [hp, sub_self, norm_zero] at this
  · have hd : relDist c r p.1 ≠ 0 := fun h ↦ hp ((relDist_eq_zero_iff c hr p.1).1 h)
    have ht : (2 : ℝ) - p.2 ≠ 0 := by
      have : (p.2 : ℝ) ≤ 1 := p.2.2.2
      linarith
    have hcd : Continuous fun q : E × I ↦ relDist c r q.1 :=
      (continuous_relDist c r).comp continuous_fst
    unfold radialMove radialFactor
    refine ContinuousAt.smul (ContinuousAt.div ?_ ?_ (mul_ne_zero ht hd)) ?_
    · exact (continuous_const.max
        ((continuous_const.mul hcd).sub (continuous_subtype_val.comp continuous_snd))).continuousAt
    · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
        hcd).continuousAt
    · exact (continuous_fst.sub continuous_const).continuousAt

/-- The height after the retraction: `t - 2d` clamped to `[0, 1]`. -/
noncomputable def cylHeight (c : E) (r : ℝ) (p : E × I) : I :=
  projIcc 0 1 zero_le_one ((p.2 : ℝ) - 2 * relDist c r p.1)

/-- The retraction of the cylinder onto its bottom and its central line:
`(v, t) ↦ (c + φ • (v - c), max 0 (t - 2d))`, `d` the capped relative
distance. The centre `c` and the radius `r` are free. -/
noncomputable def cylRetract (c : E) {r : ℝ} (hr : 0 < r) : C(E × I, E × I) where
  toFun p := (c + radialMove c r p, cylHeight c r p)
  continuous_toFun := by
    refine (continuous_const.add (continuous_radialMove c hr)).prodMk ?_
    unfold cylHeight
    exact continuous_projIcc.comp ((continuous_subtype_val.comp continuous_snd).sub
      (continuous_const.mul ((continuous_relDist c r).comp continuous_fst)))

/-- The first coordinate of the retraction. -/
theorem cylRetract_fst (c : E) {r : ℝ} (hr : 0 < r) (p : E × I) :
    (cylRetract c hr p).1 = c + radialFactor c r p.1 p.2 • (p.1 - c) := rfl

/-- The second coordinate of the retraction. -/
theorem cylRetract_snd (c : E) {r : ℝ} (hr : 0 < r) (p : E × I) :
    (cylRetract c hr p).2 = projIcc 0 1 zero_le_one ((p.2 : ℝ) - 2 * relDist c r p.1) := rfl

/-- The image of the retraction lies in the bottom or on the central line. -/
theorem cylRetract_mem (c : E) {r : ℝ} (hr : 0 < r) (p : E × I) :
    (cylRetract c hr p).2 = 0 ∨ (cylRetract c hr p).1 = c := by
  rcases le_or_gt ((p.2 : ℝ) - 2 * relDist c r p.1) 0 with h | h
  · left
    rw [cylRetract_snd]
    exact projIcc_of_le_left _ h
  · right
    rw [cylRetract_fst, radialFactor, max_eq_left (by linarith), zero_div, zero_smul,
      add_zero]

/-- The retraction is the identity on the bottom and on the central line. -/
theorem cylRetract_of_mem (c : E) {r : ℝ} (hr : 0 < r) {p : E × I}
    (hp : p.2 = 0 ∨ p.1 = c) : cylRetract c hr p = p := by
  obtain ⟨v, t⟩ := p
  rcases hp with ht | hv
  · dsimp only at ht
    subst ht
    have hd0 := relDist_nonneg c hr v
    refine Prod.ext ?_ ?_
    · rw [cylRetract_fst]
      rcases hd0.eq_or_lt with h | h
      · rw [(relDist_eq_zero_iff c hr v).1 h.symm, sub_self, smul_zero, add_zero]
      · rw [radialFactor, Icc.coe_zero, sub_zero, sub_zero, max_eq_right (by linarith),
          div_self (by positivity), one_smul, add_sub_cancel]
    · rw [cylRetract_snd]
      exact projIcc_of_le_left _ (by simp only [Icc.coe_zero]; linarith)
  · dsimp only at hv
    subst hv
    have h0 : relDist v r v = 0 := (relDist_eq_zero_iff v hr v).2 rfl
    refine Prod.ext ?_ ?_
    · rw [cylRetract_fst, sub_self, smul_zero, add_zero]
    · rw [cylRetract_snd, h0, mul_zero, sub_zero]
      exact projIcc_val zero_le_one t

/-- Outside the open ball the retraction is `(v, t) ↦ (v, 0)`. -/
theorem cylRetract_of_le (c : E) {r : ℝ} (hr : 0 < r) {p : E × I} (hp : r ≤ ‖p.1 - c‖) :
    cylRetract c hr p = (p.1, 0) := by
  have h1 := relDist_eq_one c hr hp
  have ht1 : (p.2 : ℝ) ≤ 1 := p.2.2.2
  refine Prod.ext ?_ ?_
  · rw [cylRetract_fst, radialFactor, h1, mul_one, mul_one, max_eq_right (by linarith),
      div_self (by linarith), one_smul, add_sub_cancel]
  · rw [cylRetract_snd, h1]
    exact projIcc_of_le_left _ (by linarith)

/-- The retraction keeps every convex set holding the centre: `c + φ • (v - c)` with
`φ ∈ [0, 1]`. -/
theorem cylRetract_fst_mem {S : Set E} (hS : Convex ℝ S) {c : E} (hc : c ∈ S) {r : ℝ}
    (hr : 0 < r) {p : E × I} (hp : p.1 ∈ S) : (cylRetract c hr p).1 ∈ S := by
  rw [cylRetract_fst]
  exact hS.add_smul_sub_mem hc hp (radialFactor_mem_Icc c hr p.1 p.2)

/-- The retraction keeps the cylinder `(S ∩ closedBall c r) × I`. -/
theorem cylRetract_mapsTo {S : Set E} (hS : Convex ℝ S) {c : E} (hc : c ∈ S) {r : ℝ}
    (hr : 0 < r) :
    MapsTo (cylRetract c hr) ((S ∩ closedBall c r) ×ˢ univ) ((S ∩ closedBall c r) ×ˢ univ) :=
  fun _ hp ↦ ⟨cylRetract_fst_mem (hS.inter (convex_closedBall c r)) ⟨hc, mem_closedBall_self
    hr.le⟩ hr hp.1, mem_univ _⟩

/-- The bottom and the central line of the cylinder, `E × 0 ∪ {c} × I`. -/
def bottomAndAxis (c : E) : Set (E × I) := {p | p.2 = 0 ∨ p.1 = c}

/-- The straight-line homotopy `(s, p) ↦ p + s • (ρ p - p)`, the height clamped to `[0, 1]`
(where it already lies). -/
noncomputable def cylDeformFun (c : E) {r : ℝ} (hr : 0 < r) (q : I × (E × I)) : E × I :=
  (q.2.1 + (q.1 : ℝ) • ((cylRetract c hr q.2).1 - q.2.1),
    projIcc 0 1 zero_le_one
      ((q.2.2 : ℝ) + (q.1 : ℝ) * ((cylRetract c hr q.2).2 - q.2.2)))

/-- The straight-line homotopy is continuous. -/
theorem continuous_cylDeformFun (c : E) {r : ℝ} (hr : 0 < r) :
    Continuous (cylDeformFun c hr) := by
  have hρ : Continuous fun q : I × (E × I) ↦ cylRetract c hr q.2 :=
    (cylRetract c hr).continuous.comp continuous_snd
  have hs : Continuous fun q : I × (E × I) ↦ (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have hv : Continuous fun q : I × (E × I) ↦ q.2.1 := continuous_fst.comp continuous_snd
  have ht : Continuous fun q : I × (E × I) ↦ (q.2.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hρ1 : Continuous fun q : I × (E × I) ↦ (cylRetract c hr q.2).1 := continuous_fst.comp hρ
  have hρ2 : Continuous fun q : I × (E × I) ↦ ((cylRetract c hr q.2).2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp hρ)
  exact (hv.add (hs.smul (hρ1.sub hv))).prodMk
    (continuous_projIcc.comp (ht.add (hs.mul (hρ2.sub ht))))

/-- The straight-line deformation of the cylinder onto its bottom and its central line: a
homotopy from the identity to the retraction, fixed on the bottom and the central line. -/
noncomputable def cylDeform (c : E) {r : ℝ} (hr : 0 < r) :
    (ContinuousMap.id (E × I)).HomotopyRel (cylRetract c hr) (bottomAndAxis c) where
  toFun := cylDeformFun c hr
  continuous_toFun := continuous_cylDeformFun c hr
  map_zero_left p := by
    refine Prod.ext ?_ ?_
    · simp [cylDeformFun]
    · simp only [cylDeformFun, Icc.coe_zero, zero_mul, add_zero, ContinuousMap.id_apply]
      exact projIcc_val zero_le_one p.2
  map_one_left p := by
    refine Prod.ext ?_ ?_
    · simp [cylDeformFun]
    · simp only [cylDeformFun, Icc.coe_one, one_mul, add_sub_cancel]
      exact projIcc_val zero_le_one _
  prop' s p hp := by
    have h := cylRetract_of_mem c hr hp
    refine Prod.ext ?_ ?_
    · simp [cylDeformFun, h]
    · simp only [cylDeformFun, h, sub_self, mul_zero, add_zero, ContinuousMap.coe_mk,
        ContinuousMap.id_apply]
      exact projIcc_val zero_le_one p.2

/-- The deformation at time `s`, first coordinate. -/
theorem cylDeform_fst (c : E) {r : ℝ} (hr : 0 < r) (s : I) (p : E × I) :
    (cylDeform c hr (s, p)).1 = p.1 + (s : ℝ) • ((cylRetract c hr p).1 - p.1) := rfl

/-- The deformation at time `s`, second coordinate. -/
theorem cylDeform_snd (c : E) {r : ℝ} (hr : 0 < r) (s : I) (p : E × I) :
    ((cylDeform c hr (s, p)).2 : ℝ) = p.2 + s * ((cylRetract c hr p).2 - p.2) := by
  have h0 : (0 : ℝ) ≤ p.2 + s * ((cylRetract c hr p).2 - p.2) := by
    nlinarith [s.2.1, s.2.2, p.2.2.1, p.2.2.2, (cylRetract c hr p).2.2.1]
  have h1 : (p.2 : ℝ) + s * ((cylRetract c hr p).2 - p.2) ≤ 1 := by
    nlinarith [s.2.1, s.2.2, p.2.2.1, p.2.2.2, (cylRetract c hr p).2.2.2]
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨h0, h1⟩)

/-- Outside the open ball the deformation is `(v, t) ↦ (v, (1 - s) t)`. -/
theorem cylDeform_of_le (c : E) {r : ℝ} (hr : 0 < r) (s : I) {p : E × I}
    (hp : r ≤ ‖p.1 - c‖) :
    (cylDeform c hr (s, p)).1 = p.1 ∧ ((cylDeform c hr (s, p)).2 : ℝ) = (1 - s) * p.2 := by
  have h := cylRetract_of_le c hr hp
  refine ⟨?_, ?_⟩
  · rw [cylDeform_fst, h, sub_self, smul_zero, add_zero]
  · rw [cylDeform_snd, h, Icc.coe_zero]
    ring

/-- The deformation keeps every convex set holding the centre, in the first coordinate. -/
theorem cylDeform_fst_mem {S : Set E} (hS : Convex ℝ S) {c : E} (hc : c ∈ S) {r : ℝ}
    (hr : 0 < r) (s : I) {p : E × I} (hp : p.1 ∈ S) : (cylDeform c hr (s, p)).1 ∈ S := by
  rw [cylDeform_fst]
  exact hS.add_smul_sub_mem hp (cylRetract_fst_mem hS hc hr hp) ⟨s.2.1, s.2.2⟩

/-- The deformation keeps the cylinder `(S ∩ closedBall c r) × I` at every time. -/
theorem cylDeform_mapsTo {S : Set E} (hS : Convex ℝ S) {c : E} (hc : c ∈ S) {r : ℝ}
    (hr : 0 < r) (s : I) :
    MapsTo (fun p ↦ cylDeform c hr (s, p)) ((S ∩ closedBall c r) ×ˢ univ)
      ((S ∩ closedBall c r) ×ˢ univ) :=
  fun _ hp ↦ ⟨cylDeform_fst_mem (hS.inter (convex_closedBall c r)) ⟨hc, mem_closedBall_self
    hr.le⟩ hr s hp.1, mem_univ _⟩

/-- The cylinder retraction for a convex `K = S ∩ closedBall c r`, `c ∈ S`, `r > 0`: a map of
`E × I` that keeps `K × I`, lands in `E × 0 ∪ {c} × I`, is the identity there, and is
`(v, t) ↦ (v, 0)` on the sphere `‖v - c‖ = r` and beyond. -/
theorem ballCylinderRetraction_of_convex {S : Set E} (hS : Convex ℝ S) {c : E} (hc : c ∈ S)
    {r : ℝ} (hr : 0 < r) :
    ∃ ρ : C(E × I, E × I),
      MapsTo ρ ((S ∩ closedBall c r) ×ˢ univ) ((S ∩ closedBall c r) ×ˢ univ) ∧
      (∀ p, ρ p ∈ bottomAndAxis c) ∧ (∀ p ∈ bottomAndAxis c, ρ p = p) ∧
      (∀ p : E × I, ‖p.1 - c‖ = r → ρ p = (p.1, 0)) ∧
      (∀ p : E × I, r ≤ ‖p.1 - c‖ → ρ p = (p.1, 0)) :=
  ⟨cylRetract c hr, cylRetract_mapsTo hS hc hr, cylRetract_mem c hr,
    fun _ hp ↦ cylRetract_of_mem c hr hp, fun _ hp ↦ cylRetract_of_le c hr hp.ge,
    fun _ hp ↦ cylRetract_of_le c hr hp⟩

/-- The cylinder deformation for a convex `K = S ∩ closedBall c r`, `c ∈ S`, `r > 0`: the
retraction above together with a homotopy from the identity to it, fixed on
`E × 0 ∪ {c} × I`, keeping `K × I` at every time, equal to `(v, t) ↦ (v, (1 - s) t)` on the
sphere `‖v - c‖ = r` and beyond, and straight in the first coordinate. -/
theorem ballCylinderDeformation_of_convex {S : Set E} (hS : Convex ℝ S) {c : E} (hc : c ∈ S)
    {r : ℝ} (hr : 0 < r) :
    ∃ ρ : C(E × I, E × I),
      MapsTo ρ ((S ∩ closedBall c r) ×ˢ univ) ((S ∩ closedBall c r) ×ˢ univ) ∧
      (∀ p, ρ p ∈ bottomAndAxis c) ∧ (∀ p ∈ bottomAndAxis c, ρ p = p) ∧
      (∀ p : E × I, r ≤ ‖p.1 - c‖ → ρ p = (p.1, 0)) ∧
      ∃ H : (ContinuousMap.id (E × I)).HomotopyRel ρ (bottomAndAxis c),
        (∀ s : I, MapsTo (fun p ↦ H (s, p)) ((S ∩ closedBall c r) ×ˢ univ)
          ((S ∩ closedBall c r) ×ˢ univ)) ∧
        (∀ (s : I) (p : E × I), r ≤ ‖p.1 - c‖ →
          (H (s, p)).1 = p.1 ∧ ((H (s, p)).2 : ℝ) = (1 - s) * p.2) ∧
        (∀ (s : I) (p : E × I), (H (s, p)).1 = p.1 + (s : ℝ) • ((ρ p).1 - p.1)) :=
  ⟨cylRetract c hr, cylRetract_mapsTo hS hc hr, cylRetract_mem c hr,
    fun _ hp ↦ cylRetract_of_mem c hr hp, fun _ hp ↦ cylRetract_of_le c hr hp,
    cylDeform c hr, cylDeform_mapsTo hS hc hr, fun s _ hp ↦ cylDeform_of_le c hr s hp,
    cylDeform_fst c hr⟩

section Model

variable {H : Type*} [TopologicalSpace H]

/-- The sizing's form: the cylinder retraction for `K = range J ∩ closedBall c r`, `J` a model
with corners over `ℝ` (whose range is convex), `c ∈ range J`, `r > 0`. -/
theorem ballCylinderRetraction (J : ModelWithCorners ℝ E H) {c : E} (hc : c ∈ range J)
    {r : ℝ} (hr : 0 < r) :
    ∃ ρ : C(E × I, E × I),
      MapsTo ρ ((range J ∩ closedBall c r) ×ˢ univ) ((range J ∩ closedBall c r) ×ˢ univ) ∧
      (∀ p, ρ p ∈ bottomAndAxis c) ∧ (∀ p ∈ bottomAndAxis c, ρ p = p) ∧
      (∀ p : E × I, ‖p.1 - c‖ = r → ρ p = (p.1, 0)) ∧
      (∀ p : E × I, r ≤ ‖p.1 - c‖ → ρ p = (p.1, 0)) :=
  ballCylinderRetraction_of_convex J.convex_range hc hr

/-- The sizing's form: the cylinder deformation for `K = range J ∩ closedBall c r`, `J` a
model with corners over `ℝ`, `c ∈ range J`, `r > 0`. -/
theorem ballCylinderDeformation (J : ModelWithCorners ℝ E H) {c : E} (hc : c ∈ range J)
    {r : ℝ} (hr : 0 < r) :
    ∃ ρ : C(E × I, E × I),
      MapsTo ρ ((range J ∩ closedBall c r) ×ˢ univ) ((range J ∩ closedBall c r) ×ˢ univ) ∧
      (∀ p, ρ p ∈ bottomAndAxis c) ∧ (∀ p ∈ bottomAndAxis c, ρ p = p) ∧
      (∀ p : E × I, r ≤ ‖p.1 - c‖ → ρ p = (p.1, 0)) ∧
      ∃ F : (ContinuousMap.id (E × I)).HomotopyRel ρ (bottomAndAxis c),
        (∀ s : I, MapsTo (fun p ↦ F (s, p)) ((range J ∩ closedBall c r) ×ˢ univ)
          ((range J ∩ closedBall c r) ×ˢ univ)) ∧
        (∀ (s : I) (p : E × I), r ≤ ‖p.1 - c‖ →
          (F (s, p)).1 = p.1 ∧ ((F (s, p)).2 : ℝ) = (1 - s) * p.2) ∧
        (∀ (s : I) (p : E × I), (F (s, p)).1 = p.1 + (s : ℝ) • ((ρ p).1 - p.1)) :=
  ballCylinderDeformation_of_convex J.convex_range hc hr

end Model

end XTransport
