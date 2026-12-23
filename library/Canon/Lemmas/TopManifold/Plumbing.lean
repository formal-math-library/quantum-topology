/-
The plumbing of two disc bundles over the torus and the sphere.
-/
import Canon.TopManifold.Orientation
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Lemmas.TopManifold.MonotoneSublevel
import Canon.Lemmas.TopManifold.SphereChart
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Sphere
import Canon.Surface.Torus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The plumbing of `T² × D²` and `D² × S²`

In `T² × S²` let `h = max (min a b) g`, where `a` and `b` are the real parts of the coordinates of
the torus and `g` is the height on the sphere.  The set `0 ≤ h` is the union of `T²` times the
upper hemisphere and of a square times the sphere: the plumbing of the two trivial disc bundles.
It is a compact orientable 4-manifold, with boundary `h = 0`.

## Main definitions

* `TopManifold.Plumbing.height`: the function `h`.
* `TopManifold.plumbing`: the manifold, as a subset of `T² × S²`.

## Main results

* `TopManifold.Plumbing.isTopologicalManifold`, `TopManifold.Plumbing.boundary_eq`,
  `TopManifold.Plumbing.nonempty_orientation`.
-/

open Set Metric Topology AlgebraicTopology
open scoped Manifold RealInnerProductSpace

noncomputable section

namespace TopManifold

namespace Plumbing

/-- The torus. -/
abbrev Torus : Type := Circle × Circle

/-- The sphere. -/
abbrev Sphere : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The height of a point of the sphere. -/
def sphereHeight (y : Sphere) : ℝ := (y : EuclideanSpace ℝ (Fin 3)) 0

/-- The smaller of the two real parts of a point of the torus. -/
def torusHeight (t : Torus) : ℝ := min (t.1 : ℂ).re (t.2 : ℂ).re

/-- The function whose non-negative values cut out the plumbing. -/
def height (x : Torus × Sphere) : ℝ := max (torusHeight x.1) (sphereHeight x.2)

/-- The height of the sphere is continuous. -/
theorem continuous_sphereHeight : Continuous sphereHeight :=
  (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val

/-- The height of the torus is continuous. -/
theorem continuous_torusHeight : Continuous torusHeight := by
  unfold torusHeight
  fun_prop

/-- The function is continuous. -/
theorem continuous_height : Continuous height :=
  (continuous_torusHeight.comp continuous_fst).max (continuous_sphereHeight.comp continuous_snd)

end Plumbing

open Plumbing in
/-- The plumbing of `T² × D²` and `D² × S²`: the points of `T² × S²` with non-negative height. -/
def plumbing : Set (Plumbing.Torus × Plumbing.Sphere) := {x | 0 ≤ height x}

namespace Plumbing

instance : CompactSpace plumbing :=
  isCompact_iff_compactSpace.1 (isClosed_le continuous_const continuous_height).isCompact

/-- The coordinates of the local charts. -/
abbrev Model : Type := ℝ × ℝ × EuclideanSpace ℝ (Fin 2)

/-- The coordinates are four. -/
theorem finrank_model : Module.finrank ℝ Model = 4 := by simp

/-- A coordinate function is *tame* along `v` on `U` with margin `c`: it increases along `v`
except where it is constant and of absolute value above `c`. -/
def Tame {E : Type*} [AddCommGroup E] [Module ℝ E] (φ : E → ℝ) (v : E) (U : Set E) (c : ℝ) :
    Prop :=
  ∀ q ∈ U, ∀ t : ℝ, 0 < t → q + t • v ∈ U →
    φ q < φ (q + t • v) ∨ (φ q = φ (q + t • v) ∧ c < |φ q|)

/-- A smaller margin is allowed. -/
theorem Tame.mono {E : Type*} [AddCommGroup E] [Module ℝ E] {φ : E → ℝ} {v : E} {U : Set E}
    {c c' : ℝ} (h : Tame φ v U c) (hc : c' ≤ c) : Tame φ v U c' := fun q hq t ht hqt =>
  (h q hq t ht hqt).imp id fun h' => ⟨h'.1, hc.trans_lt h'.2⟩

/-- A coordinate that does not vanish at a point is tame along the zero vector near it. -/
theorem exists_tame_zero {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {φ : E → ℝ} (hφ : Continuous φ) {p : E} (h : φ p ≠ 0) :
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧ ∃ c > 0, Tame φ 0 U c := by
  refine ⟨{q | |φ p| / 2 < |φ q|}, isOpen_lt continuous_const hφ.abs, ?_, |φ p| / 2,
    half_pos (abs_pos.2 h), fun q hq t _ _ => Or.inr ⟨by simp, hq⟩⟩
  show |φ p| / 2 < |φ p|
  linarith [abs_pos.2 h]

/-- The cosine is tame near every angle, along a vector which is not zero at its zeros. -/
theorem exists_tame_cos (θ₀ : ℝ) :
    ∃ v : ℝ, ∃ U : Set ℝ, IsOpen U ∧ θ₀ ∈ U ∧ ∃ c > 0, Tame Real.cos v U c ∧
      (Real.cos θ₀ = 0 → v ≠ 0) := by
  by_cases h : Real.cos θ₀ = 0
  swap
  · obtain ⟨U, hU, hp, c, hc, hT⟩ := exists_tame_zero Real.continuous_cos h
    exact ⟨0, U, hU, hp, c, hc, hT, fun h0 => absurd h0 h⟩
  obtain ⟨s, hs⟩ : ∃ s, Real.sin θ₀ = s := ⟨_, rfl⟩
  have hs1 : s = 1 ∨ s = -1 := by
    have := Real.sin_sq_add_cos_sq θ₀
    rw [h, hs] at this
    exact sq_eq_one_iff.1 (by linarith)
  refine ⟨-s, Ioo (θ₀ - Real.pi / 2) (θ₀ + Real.pi / 2), isOpen_Ioo,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, 1, one_pos,
    fun q hq t ht hqt => Or.inl ?_, fun _ => by rcases hs1 with rfl | rfl <;> norm_num⟩
  have hcos : ∀ x, Real.cos x = -s * Real.sin (x - θ₀) := fun x => by
    conv_lhs => rw [show x = θ₀ + (x - θ₀) by ring, Real.cos_add, h, hs]
    ring
  rw [smul_eq_mul] at hqt ⊢
  rw [hcos q, hcos (q + t * -s)]
  rcases hs1 with rfl | rfl
  · have := Real.strictMonoOn_sin (a := q + t * -1 - θ₀) (b := q - θ₀)
      ⟨by linarith [hqt.1], by linarith [hqt.2]⟩ ⟨by linarith [hq.1], by linarith [hq.2]⟩
      (by linarith)
    linarith
  · have := Real.strictMonoOn_sin (a := q - θ₀) (b := q + t * -(-1) - θ₀)
      ⟨by linarith [hq.1], by linarith [hq.2]⟩ ⟨by linarith [hqt.1], by linarith [hqt.2]⟩
      (by linarith)
    linarith

/-- The height in the stereographic chart. -/
theorem sphereHeight_sphereChart_symm (z : EuclideanSpace ℝ (Fin 2)) :
    sphereHeight ((sphereChart 2).symm z) = (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) := by
  have hg : ((sphereChart 2).symm z : EuclideanSpace ℝ (Fin 3)) =
      inversion (basisZero 3) (consZero 2 z) := by
    simp [sphereChart, subtypeChartTo]
  have hn : ‖consZero 2 z + basisZero 3‖ ^ 2 = 1 + ‖z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    simp [consZero, basisZero]
  rw [sphereHeight, hg, inversion, hn]
  have : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  simp [consZero, basisZero]
  field_simp
  ring

/-- Near every point of the sphere a chart makes the height tame, along a vector which is not
zero at its zeros. -/
theorem exists_tame_sphereHeight (y : Sphere) :
    ∃ C : OpenPartialHomeomorph Sphere (EuclideanSpace ℝ (Fin 2)), y ∈ C.source ∧
      ∃ v : EuclideanSpace ℝ (Fin 2), ∃ U : Set (EuclideanSpace ℝ (Fin 2)),
        IsOpen U ∧ C y ∈ U ∧ U ⊆ C.target ∧ ∃ c > 0, Tame (fun z => sphereHeight (C.symm z)) v U c ∧
          (sphereHeight y = 0 → v ≠ 0) := by
  by_cases h : sphereHeight y = 0
  swap
  · let C := chartAt (EuclideanSpace ℝ (Fin 2)) y
    have hy : y ∈ C.source := mem_chart_source _ y
    refine ⟨C, hy, 0, C.target ∩ {z | |sphereHeight y| / 2 < |sphereHeight (C.symm z)|}, ?_, ?_,
      inter_subset_left, |sphereHeight y| / 2, half_pos (abs_pos.2 h),
      fun q hq t _ _ => Or.inr ⟨by simp, hq.2⟩, fun h0 => absurd h0 h⟩
    · exact (continuous_sphereHeight.comp_continuousOn
          C.symm.continuousOn).abs.isOpen_inter_preimage
        C.open_target isOpen_Ioi
    · refine ⟨C.map_source hy, ?_⟩
      show _ < |sphereHeight (C.symm (C y))|
      rw [C.left_inv hy]
      linarith [abs_pos.2 h]
  have hy : y ∈ (sphereChart 2).source := fun hs => by
    have h0 : sphereHeight y = (-basisZero 3) 0 := by rw [sphereHeight, hs]
    rw [h] at h0
    simp [basisZero] at h0
  set x := sphereChart 2 y with hx
  have hx1 : ‖x‖ ^ 2 = 1 := by
    have hh := sphereHeight_sphereChart_symm x
    rw [hx, (sphereChart 2).left_inv hy, h] at hh
    have : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
    rw [← hx] at hh
    rcases div_eq_zero_iff.1 hh.symm with h0 | h0 <;> linarith
  have hx0 : x ≠ 0 := fun h0 => by simp [h0] at hx1
  refine ⟨sphereChart 2, hy, -x, {z | 0 < ⟪z, x⟫}, isOpen_lt continuous_const (by fun_prop),
    show 0 < ⟪x, x⟫ by rw [real_inner_self_eq_norm_sq, hx1]; norm_num,
    fun _ _ => mem_univ _, 1, one_pos, fun q hq t ht hqt => Or.inl ?_, fun _ => neg_ne_zero.2 hx0⟩
  have hq' : 0 < ⟪q, x⟫ := hq
  have hqt' : 0 < ⟪q, x⟫ + t * -1 := by
    have h1 : 0 < ⟪q + t • -x, x⟫ := hqt
    rwa [inner_add_left, inner_smul_left, inner_neg_left, real_inner_self_eq_norm_sq, hx1] at h1
  have hn : ‖q + t • -x‖ ^ 2 < ‖q‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, inner_neg_right, norm_smul, norm_neg, mul_pow,
      Real.norm_eq_abs, sq_abs, hx1]
    nlinarith
  simp only [sphereHeight_sphereChart_symm]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Three tame values, the largest of the third and the smaller of the first two, increase. -/
theorem max_min_lt {a b g a' b' g' c : ℝ} (ha : a < a' ∨ (a = a' ∧ c < |a|))
    (hb : b < b' ∨ (b = b' ∧ c < |b|)) (hg : g < g' ∨ (g = g' ∧ c < |g|))
    (h : |max (min a b) g| < c) : max (min a b) g < max (min a' b') g' := by
  have hne : ∀ w : ℝ, c < |w| → max (min a b) g ≠ w := fun w hw he => by
    rw [he] at h
    exact lt_asymm h hw
  have ha' : a ≤ a' := ha.elim le_of_lt fun h => h.1.le
  have hb' : b ≤ b' := hb.elim le_of_lt fun h => h.1.le
  have hg' : g ≤ g' := hg.elim le_of_lt fun h => h.1.le
  refine lt_of_le_of_ne (max_le_max (min_le_min ha' hb') hg') fun he => ?_
  rcases max_choice (min a b) g with hm | hm
  · rcases min_choice a' b' with hm' | hm'
    · rcases ha with ha | ⟨-, ha⟩
      · have h1 := le_max_left (min a' b') g'
        rw [← he, hm, hm'] at h1
        linarith [min_le_left a b]
      · have h1 := le_max_left (min a' b') g'
        rw [← he, hm, hm'] at h1
        exact hne a ha (hm.trans (le_antisymm (min_le_left a b) (ha'.trans h1)))
    · rcases hb with hb | ⟨-, hb⟩
      · have h1 := le_max_left (min a' b') g'
        rw [← he, hm, hm'] at h1
        linarith [min_le_right a b]
      · have h1 := le_max_left (min a' b') g'
        rw [← he, hm, hm'] at h1
        exact hne b hb (hm.trans (le_antisymm (min_le_right a b) (hb'.trans h1)))
  · rcases hg with hg | ⟨-, hg⟩
    · have h1 := le_max_right (min a' b') g'
      rw [← he, hm] at h1
      linarith
    · exact hne g hg hm

/-- Every point of `T² × S²` has a chart in whose coordinates the height increases along a vector
near the point, if it vanishes there. -/
theorem exists_increasing_chart (x : Torus × Sphere) :
    ∃ G : OpenPartialHomeomorph (Torus × Sphere) Model, x ∈ G.source ∧
      (height x = 0 → ∃ v : Model, v ≠ 0 ∧ ∃ U : Set Model, IsOpen U ∧ G x ∈ U ∧ U ⊆ G.target ∧
        ∀ q ∈ U, ∀ t : ℝ, 0 < t → q + t • v ∈ U →
          height (G.symm q) < height (G.symm (q + t • v))) := by
  obtain ⟨⟨u, w⟩, y⟩ := x
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨ψ, rfl⟩ := Circle.exp_surjective w
  obtain ⟨e₁, hθ, he₁⟩ := isLocalHomeomorph_circleExp θ
  obtain ⟨e₂, hψ, he₂⟩ := isLocalHomeomorph_circleExp ψ
  obtain ⟨va, Ua, hUa, hθU, ca, hca, hTa, hva⟩ := exists_tame_cos θ
  obtain ⟨vb, Ub, hUb, hψU, cb, hcb, hTb, hvb⟩ := exists_tame_cos ψ
  obtain ⟨C, hy, vg, Ug, hUg, hyU, hUgt, cg, hcg, hTg, hvg⟩ := exists_tame_sphereHeight y
  let G₀ : OpenPartialHomeomorph Model (Torus × Sphere) :=
    (e₁.prod (e₂.prod C.symm)).trans
      (Homeomorph.prodAssoc Circle Circle Sphere).symm.toOpenPartialHomeomorph
  have happ : ∀ q : Model, G₀ q = ((e₁ q.1, e₂ q.2.1), C.symm q.2.2) := fun q => rfl
  have hp : (θ, ψ, C y) ∈ G₀.source :=
    ⟨⟨hθ, hψ, C.map_source hy⟩, mem_univ _⟩
  have himg : G₀ (θ, ψ, C y) = ((Circle.exp θ, Circle.exp ψ), y) := by
    rw [happ, ← he₁, ← he₂, C.left_inv hy]
  refine ⟨G₀.symm, himg ▸ G₀.map_source hp, fun h0 => ?_⟩
  have hG : G₀.symm ((Circle.exp θ, Circle.exp ψ), y) = (θ, ψ, C y) := by
    rw [← himg, G₀.left_inv hp]
  have hh : ∀ q : Model, height (G₀ q) =
      max (min (Real.cos q.1) (Real.cos q.2.1)) (sphereHeight (C.symm q.2.2)) := fun q => by
    rw [happ, height, torusHeight, ← he₁, ← he₂]
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  set c := min ca (min cb cg) with hc
  have hc0 : 0 < c := lt_min hca (lt_min hcb hcg)
  have hpc : (θ, ψ, C y) ∈
      {q : Model | q ∈ G₀.source ∧ q.1 ∈ Ua ∧ q.2.1 ∈ Ub ∧ q.2.2 ∈ Ug ∧ |height (G₀ q)| < c} :=
    ⟨hp, hθU, hψU, hyU, by rw [himg, h0, abs_zero]; exact hc0⟩
  refine ⟨(va, vb, vg), ?_,
    {q | q ∈ G₀.source ∧ q.1 ∈ Ua ∧ q.2.1 ∈ Ub ∧ q.2.2 ∈ Ug ∧ |height (G₀ q)| < c}, ?_,
    hG.symm ▸ hpc, fun q hq => hq.1, ?_⟩
  · intro hv
    obtain ⟨h1, h2, h3⟩ := Prod.mk_eq_zero.1 hv |>.imp id Prod.mk_eq_zero.1
    rw [height, torusHeight] at h0
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h0
    rcases max_choice (min (Real.cos θ) (Real.cos ψ)) (sphereHeight y) with hm | hm
    · rcases min_choice (Real.cos θ) (Real.cos ψ) with hm' | hm'
      · exact hva (hm'.symm.trans (hm.symm.trans h0)) h1
      · exact hvb (hm'.symm.trans (hm.symm.trans h0)) h2
    · exact hvg (hm.symm.trans h0) h3
  · have hc₁ : ContinuousOn (fun q => |height (G₀ q)|) G₀.source :=
      (continuous_height.comp_continuousOn G₀.continuousOn).abs
    have := (hc₁.isOpen_inter_preimage G₀.open_source (isOpen_Iio (a := c))).inter
      ((hUa.preimage continuous_fst).inter
          ((hUb.preimage (continuous_fst.comp continuous_snd)).inter
        (hUg.preimage (continuous_snd.comp continuous_snd))))
    convert this using 1
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iio, Function.comp_apply]
    tauto
  · intro q hq t ht hqt
    rw [OpenPartialHomeomorph.symm_symm]
    rw [hh q, hh (q + t • (va, vb, vg))]
    refine max_min_lt (hTa.mono (min_le_left _ _) q.1 hq.2.1 t ht hqt.2.1)
      (hTb.mono ((min_le_right _ _).trans (min_le_left _ _)) q.2.1 hq.2.2.1 t ht hqt.2.2.1)
      (hTg.mono ((min_le_right _ _).trans (min_le_right _ _)) q.2.2 hq.2.2.2.1 t ht hqt.2.2.2.1)
      ?_
    rw [← hh q]
    exact hq.2.2.2.2

/-- A chart of `T² × S²` carries its part of the plumbing onto a subset of the model. -/
theorem exists_transfer (G : OpenPartialHomeomorph (Torus × Sphere) Model) {x : plumbing}
    (hx : x.1 ∈ G.source) :
    ∃ (p : {z : Model | z ∈ G.target ∧ 0 ≤ height (G.symm z)})
      (Φ : OpenPartialHomeomorph plumbing {z : Model | z ∈ G.target ∧ 0 ≤ height (G.symm z)}),
      x ∈ Φ.source ∧ Φ x = p ∧ p.1 = G x.1 := by
  let p : {z : Model | z ∈ G.target ∧ 0 ≤ height (G.symm z)} :=
    ⟨G x.1, G.map_source hx, by rw [G.left_inv hx]; exact x.2⟩
  refine ⟨p, subtypeChart (p := fun z => z ∈ plumbing)
    (q := fun z => z ∈ {z : Model | z ∈ G.target ∧ 0 ≤ height (G.symm z)}) G G.symm G.source
    G.target x p G.open_source G.open_target
    (fun z hz hzs => ⟨⟨G.map_source hzs, by rw [G.left_inv hzs]; exact hz⟩, G.map_source hzs⟩)
    (fun z hz hzt => ⟨hz.2, G.map_target hzt⟩) (fun z _ hzs => G.left_inv hzs)
    (fun z _ hzt => G.right_inv hzt) (G.continuousOn.mono inter_subset_right)
    (G.symm.continuousOn.mono inter_subset_right), hx, ?_, rfl⟩
  exact Subtype.ext (subtypeChart_apply hx)

/-- Where the height is positive the plumbing has Euclidean charts. -/
theorem exists_chart {x : plumbing} (hx : 0 < height x.1) :
    ∃ Φ : OpenPartialHomeomorph plumbing (EuclideanSpace ℝ (Fin 4)), x ∈ Φ.source := by
  obtain ⟨G, hG, -⟩ := exists_increasing_chart x.1
  obtain ⟨p, Φ, hΦ, hΦx, hp⟩ := exists_transfer G hG
  have hpn : {z : Model | z ∈ G.target ∧ 0 ≤ height (G.symm z)} ∈ 𝓝 (p : Model) := by
    refine Filter.mem_of_superset ((((continuous_height.comp_continuousOn
      G.symm.continuousOn).isOpen_inter_preimage G.open_target isOpen_Ioi).mem_nhds
      (show (p : Model) ∈ G.target ∩ _ ⁻¹' Ioi (0 : ℝ) from ⟨p.2.1, ?_⟩))) fun z hz =>
        ⟨hz.1, le_of_lt (show (0 : ℝ) < _ from hz.2)⟩
    show 0 < height (G.symm p.1)
    rw [hp, G.left_inv hG]
    exact hx
  obtain ⟨Ψ, hΨ⟩ := exists_chart_of_mem_nhds finrank_model hpn
  exact ⟨Φ.trans Ψ, hΦ, show Φ x ∈ Ψ.source by rw [hΦx]; exact hΨ⟩

/-- Where the height vanishes the plumbing has half-space charts. -/
theorem exists_boundaryChart {x : plumbing} (hx : height x.1 = 0) :
    ∃ Φ : OpenPartialHomeomorph plumbing (EuclideanHalfSpace 4),
      x ∈ Φ.source ∧ (Φ x).1 0 = 0 := by
  obtain ⟨G, hG, hmono⟩ := exists_increasing_chart x.1
  obtain ⟨v, hv, U, hU, hxU, hUt, hinc⟩ := hmono hx
  obtain ⟨p, Φ, hΦ, hΦx, hp⟩ := exists_transfer G hG
  classical
  -- the height in the coordinates, extended continuously from the target
  have hc : ContinuousOn (fun z => height (G.symm z)) G.target :=
    continuous_height.comp_continuousOn G.symm.continuousOn
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU _ hxU
  have hproj : ∀ z : Model, G x.1 + (min 1 (r / 2 / ‖z - G x.1‖)) • (z - G x.1) ∈ U := fun z => by
    refine hball (mem_ball_iff_norm.2 ?_)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_min zero_le_one (by positivity))]
    rcases eq_or_ne ‖z - G x.1‖ 0 with h | h
    · rw [h, mul_zero]
      exact hr
    · calc _ ≤ r / 2 / ‖z - G x.1‖ * ‖z - G x.1‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ < r := by rw [div_mul_cancel₀ _ h]; linarith
  let π : Model → Model := fun z => G x.1 + (min 1 (r / 2 / ‖z - G x.1‖)) • (z - G x.1)
  have hπc : Continuous π := by
    refine continuous_const.add ?_
    have he : (fun z : Model => (min 1 (r / 2 / ‖z - G x.1‖)) • (z - G x.1)) = fun z =>
        (r / 2 / max (r / 2) ‖z - G x.1‖) • (z - G x.1) := by
      funext z
      rcases le_or_gt ‖z - G x.1‖ (r / 2) with h | h
      · rw [max_eq_left h, div_self (by linarith)]
        rcases eq_or_ne (z - G x.1) 0 with h0 | h0
        · rw [h0, smul_zero, smul_zero]
        · rw [min_eq_left]
          rw [le_div_iff₀ (norm_pos_iff.2 h0)]
          linarith
      · rw [max_eq_right h.le, min_eq_right]
        rw [div_le_one (by linarith)]
        exact h.le
    rw [he]
    exact (continuous_const.div (by fun_prop) fun z =>
      ne_of_gt (lt_of_lt_of_le (half_pos hr) (le_max_left _ _))).smul (by fun_prop)
  have hπ : ∀ z ∈ ball (G x.1) (r / 2), π z = z := fun z hz => by
    rcases eq_or_ne (z - G x.1) 0 with h0 | h0
    · show G x.1 + _ • (z - G x.1) = z
      rw [h0, smul_zero, add_zero, (sub_eq_zero.1 h0).symm]
    · show G x.1 + _ • (z - G x.1) = z
      rw [min_eq_left, one_smul, add_sub_cancel]
      rw [le_div_iff₀ (norm_pos_iff.2 h0)]
      linarith [mem_ball_iff_norm.1 hz]
  obtain ⟨Ψ, hΨ, h0⟩ := exists_halfSpaceChart_of_increasing (S := {z : Model | z ∈ G.target ∧
      0 ≤ height (G.symm z)}) (p := p) finrank_model hv (h := fun z => height (G.symm (π z)))
    (hc.comp_continuous hπc fun z => hUt (hproj z)) (U := ball (G x.1) (r / 2)) isOpen_ball
    (hp ▸ mem_ball_self (half_pos hr))
    (fun q hq t ht hqt => by
      rw [hπ q hq, hπ _ hqt]
      exact hinc q (hball (ball_subset_ball (by linarith) hq)) t ht
        (hball (ball_subset_ball (by linarith) hqt)))
    (fun q hq => by
      rw [hπ q hq]
      exact ⟨fun h => h.2, fun h => ⟨hUt (hball (ball_subset_ball (by linarith) hq)), h⟩⟩)
    (by rw [hp, hπ _ (mem_ball_self (half_pos hr)), G.left_inv hG, hx])
  refine ⟨Φ.trans Ψ, ⟨hΦ, show Φ x ∈ Ψ.source by rw [hΦx]; exact hΨ⟩, ?_⟩
  show (Ψ (Φ x)).1 0 = 0
  rw [hΦx]
  exact h0

/-- A point of the plumbing of positive height, or on the zero set. -/
theorem height_pos_or_eq_zero (x : plumbing) : 0 < height x.1 ∨ height x.1 = 0 :=
  (lt_or_eq_of_le x.2).imp id Eq.symm

instance : SecondCountableTopology plumbing :=
  IsEmbedding.subtypeVal.secondCountableTopology

/-- It is a 4-manifold. -/
theorem isTopologicalManifold : IsTopologicalManifold 4 plumbing := by
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  rcases height_pos_or_eq_zero x with h | h
  · exact Or.inl (exists_chart h)
  · obtain ⟨Φ, hΦ, h0⟩ := exists_boundaryChart h
    exact Or.inr ⟨inferInstance, Φ, hΦ, h0⟩

/-- Its boundary is the zero set of the height. -/
theorem boundary_eq : boundary 4 plumbing = {x | height x.1 = 0} := by
  ext x
  refine ⟨fun hb => ?_, fun hx => exists_boundaryChart hx⟩
  rcases height_pos_or_eq_zero x with h | h
  · obtain ⟨Φ, hΦ⟩ := exists_chart h
    exact absurd hb (notMem_boundary_of_mem_source Φ hΦ)
  · exact h

/-- It is orientable. -/
theorem nonempty_orientation : Nonempty (Orientation 4 plumbing) := by
  obtain ⟨ν⟩ : Nonempty (ROrientation ℤ 4 (Torus × Sphere)) := by
    have h := (Manifold.isOrientableB_iff_nonempty_rOrientation
      (I := ((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (M := Torus × Sphere)).1
      ⟨(Surface.circleOrientation.prod Surface.circleOrientation).prod
        (Manifold.sphereOrientation 2)⟩
    rwa [show Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
      EuclideanSpace ℝ (Fin 2)) = 4 by simp] at h
  let g : ↥(manifoldInterior 4 plumbing) → Torus × Sphere := fun x => x.1.1
  have hg : IsOpenEmbedding g := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    have : range g = {p | 0 < height p} := by
      ext p
      refine ⟨?_, fun hp => ?_⟩
      · rintro ⟨x, rfl⟩
        exact lt_of_le_of_ne x.1.2 fun h =>
            x.2 (boundary_eq.symm ▸ h.symm : x.1 ∈ boundary 4 plumbing)
      · refine ⟨⟨⟨p, (show 0 < height p from hp).le⟩, ?_⟩, rfl⟩
        intro _ h
        rw [boundary_eq] at h
        exact (show 0 < height p from hp).ne' h
    rw [this]
    exact isOpen_lt continuous_const continuous_height
  obtain ⟨ρ, -⟩ := ROrientation.exists_map_eq g hg ν
  have hchart : ∀ x : ↥(manifoldInterior 4 plumbing),
      ∃ e : OpenPartialHomeomorph ↥(manifoldInterior 4 plumbing)
        (EuclideanSpace ℝ (Fin 4)), x ∈ e.source := fun x => by
    obtain ⟨G, hG, -⟩ := exists_increasing_chart (g x)
    have : Nonempty ↥(manifoldInterior 4 plumbing) := ⟨x⟩
    obtain ⟨e₄⟩ : Nonempty (Model ≃L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
      ⟨ContinuousLinearEquiv.ofFinrankEq (by simp)⟩
    refine ⟨((hg.toOpenPartialHomeomorph g).trans G).transHomeomorph e₄.toHomeomorph, ?_⟩
    simpa using hG
  refine ⟨⟨ρ.toFun, fun x => ?_⟩⟩
  obtain ⟨e₀, hx₀⟩ := hchart x
  obtain ⟨e, hx, het⟩ := exists_chart_target_eq_univ e₀ hx₀
  obtain ⟨r, hr, μB, hB, hμB⟩ := homologyAlong.exists_ball_of_isLocallyConsistent ℤ
    ρ.isLocallyConsistent (fun x => (ρ.toFun x).span_eq_top) e hx
  exact ⟨e, hx, het, r, hr, μB, hB, hμB⟩

end Plumbing

end TopManifold
