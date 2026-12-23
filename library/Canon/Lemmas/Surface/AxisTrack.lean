import Canon.Lemmas.Surface.DoubleModel
import Canon.Lemmas.SingularHomology.ConvexUnionFinite
import Canon.Lemmas.SingularHomology.EulerCover
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Piecewise

/-!
# The horizontal axis as a track in a punctured plane

Let `S` be the plane without a finite set `A` of points of the horizontal axis.  The axis is then
a union of straight branches.  Its complement has two components, the open half-planes, and the
double of a half-plane along a subset `L` of the axis is the open subset of the plane made of the
two half-planes and `L`.

## Main results

* `AxisTrack.doubleHomeomorph`: the double of a half-plane along a set `L` of axis points.
* `AxisTrack.eulerCharacteristic_plane`, `eulerCharacteristic_punctured`,
  `eulerCharacteristic_twicePunctured`: the Euler characteristics `1`, `0`, `-1`.
* `AxisTrack.exists_arcs`, `AxisTrack.exists_cusp`: the local shape of the axis and its ends.
-/

open Filter Set Topology TopologicalSpace
open scoped NNReal

noncomputable section

namespace AxisTrack

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The point `(a, 0)`. -/
def pt (a : ℝ) : Plane := !₂[a, 0]

/-- The plane without the points `(a, 0)`, `a ∈ A`. -/
def punctured (A : Finset ℝ) : Opens Plane :=
  ⟨(pt '' ↑A)ᶜ, (A.finite_toSet.image pt).isClosed.isOpen_compl⟩

theorem mem_punctured_of_ne {A : Finset ℝ} {q : Plane} (h : q 1 ≠ 0) : q ∈ punctured A := by
  rintro ⟨a, -, rfl⟩; simp [pt] at h

/-- The axis inside a punctured plane. -/
def axis (A : Finset ℝ) : Set (punctured A) := {x | (x : Plane) 1 = 0}

theorem isClosed_axis (A : Finset ℝ) : IsClosed (axis A) :=
  isClosed_eq ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val)
    continuous_const

/-- The open half-plane on the side `σ`. -/
def half (A : Finset ℝ) (σ : ℝ) : Set (punctured A) := {x | 0 < σ * (x : Plane) 1}

/-- The vertical vector `(0, σ)`. -/
def normalVec (σ : ℝ) : Plane := !₂[0, σ]

theorem chartAt_apply {A : Finset ℝ} (x y : punctured A) : chartAt Plane x y = (y : Plane) := rfl

theorem chartAt_source {A : Finset ℝ} (x : punctured A) :
    (chartAt Plane x).source = univ := by
  simp [TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq]

theorem coe_ray {A : Finset ℝ} (x : punctured A) (v : Plane) (t : ℝ)
    (h : (x : Plane) + t • v ∈ punctured A) :
    Surface.TrackDouble.ray (x, v) t = ⟨(x : Plane) + t • v, h⟩ :=
  (chartAt Plane x).left_inv (x := ⟨(x : Plane) + t • v, h⟩) (by rw [chartAt_source]; trivial)

theorem eventually_mem {A : Finset ℝ} (x : punctured A) (v : Plane) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (x : Plane) + t • v ∈ punctured A := by
  refine nhdsWithin_le_nhds ?_
  have h : Tendsto (fun t : ℝ => (x : Plane) + t • v) (𝓝 0) (𝓝 (x : Plane)) := by
    simpa using ((continuous_id.smul continuous_const).const_add (x : Plane)).tendsto (0 : ℝ)
  exact h.eventually ((punctured A).isOpen.mem_nhds x.2)

/-- Short segments in directions close to a vector avoid `τ` in the surface
if they avoid it in the plane. -/
theorem isTransverse_of_forall {A : Finset ℝ} {τ : Set (punctured A)} {x : punctured A}
    {v : Plane} {ε : ℝ} (hε : 0 < ε) (h : ∀ t : ℝ, t ≠ 0 → |t| < ε → ∀ w, dist w v < ε →
      ∀ y ∈ τ, (y : Plane) ≠ x + t • w) :
    Surface.TrackDouble.IsTransverse τ x v := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (punctured A).isOpen _ x.2
  refine ⟨min ε (min 1 (r / (‖v‖ + 1))), by positivity, fun t ht htε w hw => ?_⟩
  simp only [lt_min_iff] at htε hw
  have hnw : ‖w‖ < ‖v‖ + 1 := by
    have := norm_le_norm_add_norm_sub' w v
    rw [dist_eq_norm] at hw
    linarith [hw.2.1]
  have hmem : (x : Plane) + t • w ∈ punctured A := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have := (lt_div_iff₀ (by positivity)).1 htε.2.2
    nlinarith [norm_nonneg w, abs_nonneg t]
  rw [coe_ray x w t hmem]
  exact fun hy => h t ht htε.1 w hw.1 _ hy rfl

/-- In a region that straightens to a convex set, small neighbourhoods meet it in connected sets. -/
theorem exists_isPreconnected_inter {A : Finset ℝ} {R : Set (punctured A)} {O C : Set Plane}
    {Φ Ψ : Plane → Plane} (hO : IsOpen O) (hΦ : ContinuousOn Φ O) (hΨ : Continuous Ψ)
    (hC : Convex ℝ C) (hl : ∀ q ∈ O, Ψ (Φ q) = q) (hr : ∀ p, Ψ p ∈ O → Φ (Ψ p) = p)
    (hR : ∀ y : punctured A, (y : Plane) ∈ O → (y ∈ R ↔ Φ y ∈ C)) {x : punctured A}
    (hx : (x : Plane) ∈ O) {W : Set (punctured A)} (hW : W ∈ 𝓝 x) :
    ∃ V ⊆ W, IsOpen V ∧ x ∈ V ∧ IsPreconnected (V ∩ R) := by
  obtain ⟨W', hW'W, hW', hxW'⟩ := mem_nhds_iff.1 hW
  have hN : IsOpen (O ∩ Subtype.val '' W') :=
    hO.inter ((punctured A).isOpen.isOpenMap_subtype_val _ hW')
  obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.1 (hN.preimage hΨ) (Φ x) (by
    show Ψ (Φ x) ∈ O ∩ Subtype.val '' W'
    rw [hl _ hx]
    exact ⟨hx, x, hxW', rfl⟩)
  have hV : IsOpen (O ∩ Φ ⁻¹' Metric.ball (Φ x) r) :=
    hΦ.isOpen_inter_preimage hO Metric.isOpen_ball
  have hxV : (x : Plane) ∈ O ∩ Φ ⁻¹' Metric.ball (Φ x) r :=
    ⟨hx, Metric.mem_ball_self (x := Φ (x : Plane)) hr0⟩
  refine ⟨Subtype.val ⁻¹' (O ∩ Φ ⁻¹' Metric.ball (Φ x) r), fun y hy => ?_,
    hV.preimage continuous_subtype_val, hxV, ?_⟩
  · obtain ⟨-, z, hz, hzy⟩ := hball (show Φ y ∈ Metric.ball (Φ x) r from hy.2)
    rw [hl _ hy.1] at hzy
    obtain rfl : z = y := Subtype.ext hzy
    exact hW'W hz
  · refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    have heq : Subtype.val '' (Subtype.val ⁻¹' (O ∩ Φ ⁻¹' Metric.ball (Φ x) r) ∩ R) =
        Ψ '' (Metric.ball (Φ x) r ∩ C) := by
      ext q
      constructor
      · rintro ⟨y, ⟨hy, hyR⟩, rfl⟩
        exact ⟨Φ y, ⟨hy.2, (hR y hy.1).1 hyR⟩, hl _ hy.1⟩
      · rintro ⟨p, ⟨hp, hpC⟩, rfl⟩
        obtain ⟨hpO, z, -, hz⟩ := hball hp
        have hzp : Φ (z : Plane) = p := by rw [hz, hr _ hpO]
        have hzO : (z : Plane) ∈ O := by rw [hz]; exact hpO
        refine ⟨z, ⟨⟨hzO, ?_⟩, (hR z hzO).2 ?_⟩, hz⟩
        · show Φ (z : Plane) ∈ Metric.ball (Φ x) r
          rw [hzp]; exact hp
        · rw [hzp]; exact hpC
    exact (congrArg IsPreconnected heq).mpr
      (((convex_ball _ _).inter hC).isPreconnected.image _ hΨ.continuousOn)

section Double

variable {A : Finset ℝ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {L : Set (punctured A)} (hL : L ⊆ axis A)

include hσ in
theorem sq_side : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num

theorem convex_half : Convex ℝ {q : Plane | 0 < σ * q 1} :=
  convex_halfSpace_gt (f := fun q : Plane => σ * q 1)
    ⟨fun a b => by simp [mul_add], fun c a => by simp [mul_left_comm]⟩ 0

theorem isPreconnected_half : IsPreconnected (half A σ) := by
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have : (Subtype.val : punctured A → Plane) '' half A σ = {q : Plane | 0 < σ * q 1} := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · exact fun h => ⟨⟨q, mem_punctured_of_ne (right_ne_zero_of_mul (ne_of_gt h))⟩, h, rfl⟩
  exact this.symm ▸ convex_half.isPreconnected

include hσ in
theorem startsIn_normalVec {x : punctured A} (hx : 0 ≤ σ * (x : Plane) 1) :
    Surface.TrackDouble.StartsIn (x, normalVec σ) (half A σ) := by
  filter_upwards [eventually_mem x (normalVec σ), self_mem_nhdsWithin] with t ht ht0
  rw [coe_ray x _ t ht]
  show 0 < σ * ((x : Plane) + t • normalVec σ) 1
  have : σ * ((x : Plane) + t • normalVec σ) 1 = σ * (x : Plane) 1 + t * (σ * σ) := by
    simp [normalVec]; ring
  rw [this, sq_side hσ]
  have ht0' : (0 : ℝ) < t := ht0
  linarith

include hσ hL in
theorem isTransverse_normalVec {x : punctured A} (hx : (x : Plane) 1 = 0) :
    Surface.TrackDouble.IsTransverse L x (normalVec σ) := by
  refine isTransverse_of_forall one_pos fun t ht _ w hw y hy e => ?_
  have hz : ((x : Plane) + t • w) 1 = 0 := e ▸ hL hy
  have hw0 : w 1 = 0 := by simpa [hx, ht] using hz
  have h1 : ‖(w - normalVec σ) 1‖ = 1 := by
    rcases hσ with rfl | rfl <;> simp [normalVec, hw0]
  have := PiLp.norm_apply_le (w - normalVec σ) 1
  rw [h1] at this
  rw [dist_eq_norm] at hw
  linarith

/-- The subset of the plane that the double of a half-plane along `L` fills. -/
def target (L : Set (punctured A)) : Set Plane := {q | q 1 ≠ 0} ∪ Subtype.val '' L

/-- The second coordinate multiplied by `σ`. -/
def turn (σ : ℝ) (q : Plane) : Plane := !₂[q 0, σ * q 1]

theorem continuous_turn : Continuous (turn σ) :=
  Surface.TrackDouble.continuous_vec₂ (EuclideanSpace.proj (0 : Fin 2)).continuous
    (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)

include hσ in
theorem turn_turn (q : Plane) : turn σ (turn σ q) = q := by
  ext i; fin_cases i <;> simp [turn, ← mul_assoc, sq_side hσ]

theorem turn_eq_self {q : Plane} (h : q 1 = 0) : turn σ q = q := by
  ext i; fin_cases i <;> simp [turn, h]

/-- The closed half-plane along `L`, turned to the upper side. -/
def sideHomeomorph {A : Finset ℝ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {L : Set (punctured A)}
    (hL : L ⊆ axis A) : {x : punctured A // x ∈ half A σ ∨ x ∈ L} ≃ₜ
    ↥(target L ∩ {q | 0 ≤ q 1}) where
  toFun x := ⟨turn σ x.1, by
    rcases x.2 with h | h
    · have h' : 0 < σ * (x.1 : Plane) 1 := h
      exact ⟨Or.inl (ne_of_gt (by simpa [turn] using h')), le_of_lt (by simpa [turn] using h')⟩
    · have hz : (x.1 : Plane) 1 = 0 := hL h
      rw [turn_eq_self hz]
      exact ⟨Or.inr ⟨x.1, h, rfl⟩, hz.ge⟩⟩
  invFun q := ⟨⟨turn σ q.1, by
      rcases q.2.1 with h | ⟨x, hx, hxq⟩
      · refine mem_punctured_of_ne (fun h' => h ?_)
        have h'' : σ * q.1 1 = 0 := by simpa [turn] using h'
        exact (mul_eq_zero.1 h'').resolve_left fun e => by simpa [e] using sq_side hσ
      · rw [← hxq, turn_eq_self (hL hx)]; exact x.2⟩, by
      by_cases h : q.1 1 = 0
      · obtain ⟨x, hx, hxq⟩ := q.2.1.resolve_left fun h' => h' h
        refine Or.inr ?_
        have e : (turn σ q.1 : Plane) = x := (turn_eq_self h).trans hxq.symm
        exact (congrArg (· ∈ L) (Subtype.ext e)).mpr hx
      · refine Or.inl ?_
        show 0 < σ * (turn σ q.1) 1
        have : σ * (turn σ q.1) 1 = σ * σ * q.1 1 := by simp [turn]; ring
        rw [this, sq_side hσ, one_mul]
        exact lt_of_le_of_ne q.2.2 (Ne.symm h)⟩
  left_inv x := Subtype.ext (Subtype.ext (turn_turn hσ _))
  right_inv q := Subtype.ext (turn_turn hσ _)
  continuous_toFun := (continuous_turn.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    ((continuous_turn.comp continuous_subtype_val).subtype_mk _).subtype_mk _

include hσ hL in
/-- The double of a half-plane along `L` is the plane with the axis points outside `L` left out. -/
def doubleHomeomorph :
    Surface.TrackDouble.Double L (half A σ) ≃ₜ ↥(target L) :=
  Surface.TrackDouble.doubleHomeomorphOfModel (Y := {x | x ∈ half A σ ∨ x ∈ L})
    (fun _ _ _ => exists_isPreconnected_inter (Φ := id) (Ψ := id) isOpen_univ continuousOn_id
      continuous_id convex_half (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Iff.rfl) trivial)
    (fun p => p.2.2.imp id And.left)
    (fun x => ⟨normalVec σ, by
      rcases x.2 with h | h
      · exact ⟨startsIn_normalVec hσ (le_of_lt h), Or.inl h⟩
      · have hz : (x.1 : Plane) 1 = 0 := hL h
        exact ⟨startsIn_normalVec hσ (by simp [hz]),
          Or.inr ⟨h, isTransverse_normalVec hσ hL hz⟩⟩⟩)
    (fun _ h => Or.inl h) (sideHomeomorph hσ hL) fun x => by
      refine ⟨fun h => ?_, fun h => x.2.resolve_left fun h' => ?_⟩
      · show (turn σ (x.1 : Plane)) 1 = 0
        simp [turn, show (x.1 : Plane) 1 = 0 from hL h]
      · have h'' : 0 < σ * (x.1 : Plane) 1 := h'
        exact h''.ne' (by simpa [sideHomeomorph, turn] using h)

end Double

section Euler

open AlgebraicTopology

/-- A convex set, seen inside a set that contains it, is contractible. -/
theorem contractible_preimage {T W : Set Plane} (hW : Convex ℝ W) (hne : W.Nonempty) (hWT : W ⊆ T) :
    ContractibleSpace ↥((Subtype.val : T → Plane) ⁻¹' W) :=
  have := hW.contractibleSpace hne
  (SingularHomology.subspaceHomeomorph ((Subtype.val : T → Plane) ⁻¹' W) hWT
    fun _ => Iff.rfl).contractibleSpace

/-- The plane without finitely many points of the axis, given by the open intervals `J k` between
them, has Euler characteristic `2 - n` for `n` intervals. -/
theorem eulerCharacteristic_strips {K : Type} [Finite K] (J : K → Set ℝ) (hJ : ∀ k, IsOpen (J k))
    (hJc : ∀ k, Convex ℝ (J k)) (hne : ∀ k, (J k).Nonempty)
    (hd : ∀ k k' a, a ∈ J k → a ∈ J k' → k = k') (T : Set Plane)
    (hT : ∀ q : Plane, q ∈ T ↔ q 1 ≠ 0 ∨ ∃ k, q 0 ∈ J k) :
    eulerCharacteristic T = 2 - (Nat.card K : ℤ) := by
  let sg : Bool → ℝ := fun b => if b then 1 else -1
  have hstrip (k : K) : Convex ℝ {q : Plane | q 0 ∈ J k} :=
    (hJc k).linear_preimage (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
  have hopen (b : Bool) : IsOpen {q : Plane | 0 < sg b * q 1} :=
    isOpen_lt continuous_const (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hopen' (k : K) : IsOpen {q : Plane | q 0 ∈ J k} :=
    (hJ k).preimage (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hsub (b : Bool) : {q : Plane | 0 < sg b * q 1} ⊆ T := fun q hq =>
    (hT q).2 (Or.inl (right_ne_zero_of_mul (ne_of_gt hq)))
  have : ∀ b, ContractibleSpace ↥((Subtype.val : T → Plane) ⁻¹' {q | 0 < sg b * q 1}) := fun b =>
    contractible_preimage convex_half ⟨!₂[0, sg b], by cases b <;> simp [sg]⟩ (hsub b)
  have : ∀ k, ContractibleSpace ↥((Subtype.val : T → Plane) ⁻¹' {q | q 0 ∈ J k}) := fun k =>
    contractible_preimage (hstrip k) ((hne k).elim fun a ha => ⟨!₂[a, 0], by simpa using ha⟩)
      fun q hq => (hT q).2 (Or.inr ⟨k, hq⟩)
  have : ∀ l : Bool × K, ContractibleSpace ↥((Subtype.val : T → Plane) ⁻¹'
      ({q | 0 < sg l.1 * q 1} ∩ {q | q 0 ∈ J l.2})) := fun l =>
    contractible_preimage (convex_half.inter (hstrip l.2))
      ((hne l.2).elim fun a ha => ⟨!₂[a, sg l.1], by cases l.1 <;> simp [sg], by simpa using ha⟩)
      (inter_subset_left.trans (hsub l.1))
  rw [eulerCharacteristic_eq_of_contractible_cover
    (fun b => (Subtype.val : T → Plane) ⁻¹' {q | 0 < sg b * q 1})
    (fun k => (Subtype.val : T → Plane) ⁻¹' {q | q 0 ∈ J k})
    (fun l : Bool × K => (Subtype.val : T → Plane) ⁻¹'
      ({q | 0 < sg l.1 * q 1} ∩ {q | q 0 ∈ J l.2}))
    (fun b => (hopen b).preimage continuous_subtype_val)
    (fun k => (hopen' k).preimage continuous_subtype_val)
    (fun l => ((hopen l.1).inter (hopen' l.2)).preimage continuous_subtype_val)
    (fun b b' x h h' => by cases b <;> cases b' <;> simp [sg] at h h' ⊢ <;> linarith)
    (fun k k' x h h' => hd k k' _ h h')
    (fun l l' x h h' => Prod.ext (by
      obtain ⟨b, k⟩ := l; obtain ⟨b', k'⟩ := l'
      cases b <;> cases b' <;> simp [sg] at h h' ⊢ <;> linarith [h.1, h'.1])
      (hd _ _ _ h.2 h'.2))]
  · simp [Nat.card_prod]; ring
  · ext x
    simp only [mem_union, mem_iUnion, mem_preimage, mem_ofPred_eq, mem_univ, iff_true]
    rcases (hT x.1).1 x.2 with h | h
    · rcases lt_or_gt_of_ne h with h | h
      · exact Or.inl ⟨false, by simpa [sg] using h⟩
      · exact Or.inl ⟨true, by simpa [sg] using h⟩
    · exact Or.inr h
  · ext x
    simp

/-- The plane has Euler characteristic `1`. -/
theorem eulerCharacteristic_plane {T : Set Plane} (hT : ∀ q, q ∈ T) :
    eulerCharacteristic T = 1 := by
  rw [eulerCharacteristic_strips (fun _ : Unit => (univ : Set ℝ)) (fun _ => isOpen_univ)
    (fun _ => convex_univ) (fun _ => univ_nonempty) (fun _ _ _ _ _ => rfl) T
    (fun q => ⟨fun _ => Or.inr ⟨(), trivial⟩, fun _ => hT q⟩)]
  simp

/-- The plane without one point of the axis has Euler characteristic `0`. -/
theorem eulerCharacteristic_punctured {T : Set Plane} (hT : ∀ q, q ∈ T ↔ q 1 ≠ 0 ∨ q 0 ≠ 0) :
    eulerCharacteristic T = 0 := by
  rw [eulerCharacteristic_strips (fun b : Bool => if b then Ioi (0 : ℝ) else Iio 0)
    (fun b => by cases b; exacts [isOpen_Iio, isOpen_Ioi])
    (fun b => by cases b; exacts [convex_Iio 0, convex_Ioi 0])
    (fun b => by cases b; exacts [⟨-1, by simp⟩, ⟨1, by simp⟩])
    (fun b b' a => by cases b <;> cases b' <;> simp <;> intros <;> linarith) T
    (fun q => (hT q).trans (or_congr_right ⟨fun h => (lt_or_gt_of_ne h).elim (fun h => ⟨false, h⟩)
      fun h => ⟨true, h⟩, fun ⟨b, hb⟩ h => by cases b <;> simp [h] at hb⟩))]
  simp

/-- The plane without two points of the axis has Euler characteristic `-1`. -/
theorem eulerCharacteristic_twicePunctured {a b : ℝ} (hab : a < b) {T : Set Plane}
    (hT : ∀ q, q ∈ T ↔ q 1 ≠ 0 ∨ (q 0 ≠ a ∧ q 0 ≠ b)) : eulerCharacteristic T = -1 := by
  rw [eulerCharacteristic_strips (fun i : Fin 3 => ![Iio a, Ioo a b, Ioi b] i)
    (fun i => by fin_cases i; exacts [isOpen_Iio, isOpen_Ioo, isOpen_Ioi])
    (fun i => by fin_cases i; exacts [convex_Iio a, convex_Ioo a b, convex_Ioi b])
    (fun i => by
      fin_cases i
      exacts [⟨a - 1, by simp⟩, ⟨(a + b) / 2, ⟨by linarith, by linarith⟩⟩, ⟨b + 1, by simp⟩])
    (fun i j t => by fin_cases i <;> fin_cases j <;> simp <;> intros <;> linarith) T
    (fun q => (hT q).trans (or_congr_right (by
      constructor
      · rintro ⟨h0, h1⟩
        rcases lt_or_gt_of_ne h0 with h | h
        · exact ⟨0, h⟩
        rcases lt_or_gt_of_ne h1 with h' | h'
        · exact ⟨1, h, h'⟩
        · exact ⟨2, h'⟩
      · rintro ⟨i, hi⟩
        fin_cases i <;> simp at hi <;> constructor <;> intro e <;> linarith)))]
  simp

/-- The plane without three points of the axis has Euler characteristic `-2`. -/
theorem eulerCharacteristic_thricePunctured {a b c : ℝ} (hab : a < b) (hbc : b < c)
    {T : Set Plane} (hT : ∀ q, q ∈ T ↔ q 1 ≠ 0 ∨ (q 0 ≠ a ∧ q 0 ≠ b ∧ q 0 ≠ c)) :
    eulerCharacteristic T = -2 := by
  rw [eulerCharacteristic_strips (fun i : Fin 4 => ![Iio a, Ioo a b, Ioo b c, Ioi c] i)
    (fun i => by fin_cases i; exacts [isOpen_Iio, isOpen_Ioo, isOpen_Ioo, isOpen_Ioi])
    (fun i => by
      fin_cases i; exacts [convex_Iio a, convex_Ioo a b, convex_Ioo b c, convex_Ioi c])
    (fun i => by
      fin_cases i
      exacts [⟨a - 1, by simp⟩, ⟨(a + b) / 2, ⟨by linarith, by linarith⟩⟩,
        ⟨(b + c) / 2, ⟨by linarith, by linarith⟩⟩, ⟨c + 1, by simp⟩])
    (fun i j t => by fin_cases i <;> fin_cases j <;> simp <;> intros <;> linarith) T
    (fun q => (hT q).trans (or_congr_right (by
      constructor
      · rintro ⟨ha, hb, hc⟩
        rcases lt_or_gt_of_ne ha with h | h
        · exact ⟨0, h⟩
        rcases lt_or_gt_of_ne hb with h' | h'
        · exact ⟨1, h, h'⟩
        rcases lt_or_gt_of_ne hc with h'' | h''
        · exact ⟨2, h', h''⟩
        · exact ⟨3, h''⟩
      · rintro ⟨i, hi⟩
        fin_cases i <;> simp at hi <;> refine ⟨?_, ?_, ?_⟩ <;> intro e <;> linarith)))]
  simp

end Euler

section Shape

variable {A : Finset ℝ}

/-- The component of the complement of the axis at a point of a half-plane is that half-plane. -/
theorem connectedComponentIn_compl_axis {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : punctured A}
    (hx : x ∈ half A σ) : connectedComponentIn (axis A)ᶜ x = half A σ := by
  have hsub (τ : ℝ) : half A τ ⊆ (axis A)ᶜ := fun y hy hz => by
    have hz' : (y : Plane) 1 = 0 := hz
    have hy' : 0 < τ * (y : Plane) 1 := hy
    simp [hz'] at hy'
  refine Subset.antisymm ?_ ?_
  · have hopen (τ : ℝ) : IsOpen (half A τ) :=
      isOpen_lt continuous_const (continuous_const.mul
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val))
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (hopen σ) (hopen (-σ))
      ?_ ?_ ⟨x, mem_connectedComponentIn (hsub σ hx), hx⟩
    · refine Set.disjoint_left.2 fun y hy hy' => ?_
      have h1 : 0 < σ * (y : Plane) 1 := hy
      have h2 : 0 < -σ * (y : Plane) 1 := hy'
      linarith
    · intro y hy
      have hy' : (y : Plane) 1 ≠ 0 := connectedComponentIn_subset _ _ hy
      rcases lt_or_gt_of_ne hy' with h | h <;> rcases hσ with rfl | rfl
      · exact Or.inr (show (0 : ℝ) < -1 * (y : Plane) 1 by linarith)
      · exact Or.inl (show (0 : ℝ) < -1 * (y : Plane) 1 by linarith)
      · exact Or.inl (show (0 : ℝ) < 1 * (y : Plane) 1 by linarith)
      · exact Or.inr (show (0 : ℝ) < - -1 * (y : Plane) 1 by linarith)
  · exact isPreconnected_half.subset_connectedComponentIn hx (hsub σ)

/-- A point off the axis lies in one of the two half-planes. -/
theorem exists_side {x : punctured A} (hx : x ∉ axis A) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ x ∈ half A σ := by
  rcases lt_or_gt_of_ne (show (x : Plane) 1 ≠ 0 from hx) with h | h
  · exact ⟨-1, Or.inr rfl, show (0 : ℝ) < -1 * (x : Plane) 1 by linarith⟩
  · exact ⟨1, Or.inl rfl, show (0 : ℝ) < 1 * (x : Plane) 1 by linarith⟩

/-- Where the track is a regular `C¹` curve with a continuous parameter it consists of two opposite
`C¹` arcs at each of its points. -/
theorem exists_arcs_of_curve {K : Set (punctured A)} {γ : ℝ → Plane} (hγ : ContDiff ℝ 1 γ)
    (hγ' : ∀ s, deriv γ s ≠ 0) {O : Set Plane} (hO : IsOpen O)
    (hOA : O ⊆ (punctured A : Set Plane)) {p : Plane → ℝ} (hp : ContinuousOn p O)
    (hpγ : ∀ s, γ s ∈ O → p (γ s) = s)
    (hK : ∀ y : punctured A, (y : Plane) ∈ O → (y ∈ K ↔ γ (p y) = y))
    {x : punctured A} (hxO : (x : Plane) ∈ O) (hxK : x ∈ K) :
    ∃ (U : Set (punctured A)) (c : Fin 2 → ℝ → Plane),
      IsOpen U ∧ x ∈ U ∧ U ⊆ (chartAt Plane x).source ∧ U ⊆ Subtype.val ⁻¹' O ∧
      chartAt Plane x '' (K ∩ U) = insert (chartAt Plane x x) (⋃ i, c i '' Ioo 0 1) ∧
      (∀ i, c i 0 = chartAt Plane x x ∧ ContDiff ℝ 1 (c i) ∧ (∀ t, deriv (c i) t ≠ 0) ∧
        InjOn (c i) (Icc 0 1) ∧ ∃ a : ℝ, deriv (c i) 0 = a • deriv γ (p x)) ∧
      Pairwise (fun i j => Disjoint (c i '' Ioo 0 1) (c j '' Ioo 0 1)) ∧
      ∃ i j, SameRay ℝ (deriv (c i) 0) (-deriv (c j) 0) := by
  let a := p x
  have hxγ : γ a = x := (hK x hxO).1 hxK
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hO.preimage hγ.continuous).mem_nhds (show γ a ∈ O by rwa [hxγ]))
  let s : Fin 2 → ℝ := ![r, -r]
  have hs (i : Fin 2) : s i ≠ 0 := by fin_cases i <;> simp [s, hr.ne']
  have hsr (i : Fin 2) : |s i| = r := by fin_cases i <;> simp [s, abs_of_pos hr]
  let c : Fin 2 → ℝ → Plane := fun i t => γ (a + t * s i)
  have hmem (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : c i t ∈ O := hball (by
    rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_mul, hsr,
      abs_of_nonneg ht.1]
    nlinarith [ht.2])
  have hpc (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : p (c i t) = a + t * s i :=
    hpγ _ (hmem i ht)
  have hd (i : Fin 2) (t : ℝ) : deriv (c i) t = s i • deriv γ (a + t * s i) :=
    (((hγ.differentiable one_ne_zero _).hasDerivAt).scomp t
      (((hasDerivAt_id' t).mul_const (s i)).const_add a |>.congr_deriv (one_mul _))).deriv
  refine ⟨Subtype.val ⁻¹' (O ∩ p ⁻¹' Metric.ball a r), c,
    (hp.isOpen_inter_preimage hO Metric.isOpen_ball).preimage continuous_subtype_val,
    ⟨hxO, Metric.mem_ball_self hr⟩, by rw [chartAt_source]; exact subset_univ _,
    fun y hy => hy.1, ?_, fun i => ⟨?_, ?_, ?_, ?_, s i, ?_⟩, ?_, 0, 1, ?_⟩
  · ext q
    constructor
    · rintro ⟨y, ⟨hy1, hyO, hy⟩, rfl⟩
      rw [chartAt_apply, chartAt_apply, ← hxγ, ← (hK y hyO).1 hy1]
      have hy' : |p y - a| < r := hy
      rcases lt_trichotomy (p y) a with h | h | h
      · refine mem_insert_of_mem _ (mem_iUnion.2 ⟨1, (a - p y) / r, ?_, ?_⟩)
        · rw [abs_of_neg (sub_neg.2 h)] at hy'
          exact ⟨div_pos (by linarith) hr, by rw [div_lt_one hr]; linarith⟩
        · exact congrArg γ (by simp [s]; field_simp; ring)
      · rw [h]; exact mem_insert _ _
      · refine mem_insert_of_mem _ (mem_iUnion.2 ⟨0, (p y - a) / r, ?_, ?_⟩)
        · rw [abs_of_pos (sub_pos.2 h)] at hy'
          exact ⟨div_pos (by linarith) hr, by rw [div_lt_one hr]; linarith⟩
        · exact congrArg γ (by simp [s]; field_simp; ring)
    · intro hq
      rw [chartAt_apply] at hq
      rcases mem_insert_iff.1 hq with rfl | hq
      · exact ⟨x, ⟨hxK, hxO, Metric.mem_ball_self hr⟩, rfl⟩
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq
        have h1 := hmem i (Ioo_subset_Icc_self ht)
        have h2 := hpc i (Ioo_subset_Icc_self ht)
        refine ⟨⟨c i t, hOA h1⟩, ⟨(hK ⟨c i t, hOA h1⟩ h1).2 (by rw [h2]), h1, ?_⟩, rfl⟩
        show |p (c i t) - a| < r
        rw [h2, add_sub_cancel_left, abs_mul, hsr, abs_of_pos ht.1]
        nlinarith [ht.2]
  · simp [c, chartAt_apply, hxγ]
  · exact hγ.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
  · intro t h
    rw [hd] at h
    exact (smul_ne_zero (hs i) (hγ' _)) h
  · intro t ht t' ht' h
    have h' := congrArg p h
    rw [hpc i ht, hpc i ht'] at h'
    simpa [hs i] using h'
  · rw [hd, zero_mul, add_zero]
  · intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', h⟩
    have h' := congrArg p h
    rw [hpc i (Ioo_subset_Icc_self ht), hpc j (Ioo_subset_Icc_self ht')] at h'
    simp at h'
    fin_cases i <;> fin_cases j <;> simp [s] at h' hij <;> nlinarith [ht.1, ht'.1]
  · rw [hd, hd]
    simpa [s] using SameRay.refl (r • deriv γ a)

/-- Where the track is the graph of a `C¹` function it consists of two opposite `C¹` arcs at each
of its points. -/
theorem exists_arcs_of_graph {K : Set (punctured A)} {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    {O : Set Plane} (hO : IsOpen O) (hOA : O ⊆ (punctured A : Set Plane))
    (hK : ∀ y : punctured A, (y : Plane) ∈ O → (y ∈ K ↔ (y : Plane) 1 = g ((y : Plane) 0)))
    {x : punctured A} (hxO : (x : Plane) ∈ O) (hxK : x ∈ K) :
    ∃ (U : Set (punctured A)) (c : Fin 2 → ℝ → Plane),
      IsOpen U ∧ x ∈ U ∧ U ⊆ (chartAt Plane x).source ∧ U ⊆ Subtype.val ⁻¹' O ∧
      chartAt Plane x '' (K ∩ U) = insert (chartAt Plane x x) (⋃ i, c i '' Ioo 0 1) ∧
      (∀ i, c i 0 = chartAt Plane x x ∧ ContDiff ℝ 1 (c i) ∧ (∀ t, deriv (c i) t ≠ 0) ∧
        InjOn (c i) (Icc 0 1) ∧
          ∃ a : ℝ, deriv (c i) 0 = a • (!₂[1, deriv g ((x : Plane) 0)] : Plane)) ∧
      Pairwise (fun i j => Disjoint (c i '' Ioo 0 1) (c j '' Ioo 0 1)) ∧
      ∃ i j, SameRay ℝ (deriv (c i) 0) (-deriv (c j) 0) := by
  have hd (u : ℝ) : deriv (fun t => (!₂[t, g t] : Plane)) u = !₂[1, deriv g u] := by
    have h1 : HasDerivAt (fun v => ![v, g v]) ![1, deriv g u] u :=
      hasDerivAt_pi.2 fun i => by
        fin_cases i
        · simpa using hasDerivAt_id' u
        · simpa using (hg.differentiable one_ne_zero u).hasDerivAt
    simpa [Function.comp_def] using ((PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt u h1).deriv
  rw [← hd]
  exact exists_arcs_of_curve (γ := fun t => !₂[t, g t])
    (contDiff_euclidean.2 fun j => by
      fin_cases j
      · exact contDiff_id
      · simpa using hg)
    (fun u h => by simpa using congrArg (fun q : Plane => q 0) ((hd u).symm.trans h)) hO hOA
    (p := fun q => q 0) (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousOn
    (fun _ _ => by simp) (fun y hy => (hK y hy).trans ⟨fun h => by
      ext i; fin_cases i <;> simp [h], fun h => by
      simpa using (congrArg (fun q : Plane => q 1) h).symm⟩) hxO hxK

/-- Near a point the axis consists of two opposite segments, and finitely many switches stay
away. -/
theorem exists_arcs {B : Set (punctured A)} (hB : B.Finite) {x : punctured A} (hx : x ∈ axis A) :
    ∃ (U : Set (punctured A)) (c : Fin 2 → ℝ → Plane) (v : Plane),
      IsOpen U ∧ x ∈ U ∧ U ⊆ (chartAt Plane x).source ∧ U ∩ B ⊆ {x} ∧
      chartAt Plane x '' (axis A ∩ U) = insert (chartAt Plane x x) (⋃ i, c i '' Ioo 0 1) ∧
      (∀ i, c i 0 = chartAt Plane x x ∧ ContDiff ℝ 1 (c i) ∧ (∀ t, deriv (c i) t ≠ 0) ∧
        InjOn (c i) (Icc 0 1) ∧ ∃ a : ℝ, deriv (c i) 0 = a • v) ∧
      Pairwise (fun i j => Disjoint (c i '' Ioo 0 1) (c j '' Ioo 0 1)) ∧
      ∃ i j, SameRay ℝ (deriv (c i) 0) (-deriv (c j) 0) := by
  have hclosed : IsClosed (Subtype.val '' (B \ {x}) : Set Plane) :=
    ((hB.sdiff).image _).isClosed
  obtain ⟨U, c, h1, h2, h3, h4, h⟩ := exists_arcs_of_graph (K := axis A) (g := fun _ => 0)
    contDiff_const ((punctured A).isOpen.sdiff hclosed) sdiff_subset (fun _ _ => Iff.rfl)
    (x := x) ⟨x.2, fun ⟨y, hy, hyx⟩ => hy.2 (Subtype.ext hyx)⟩ hx
  refine ⟨U, c, _, h1, h2, h3, fun y hy => ?_, h⟩
  by_contra hne
  exact (h4 hy.1).2 ⟨y, ⟨hy.2, hne⟩, rfl⟩

/-- The cusp around the removed point `(a, 0)`, or around infinity when `a` is `none`. -/
def cuspMap (a : Option ℝ) (p : Circle × ℝ≥0) : Plane :=
  match a with
  | some a => pt a + (1 / (4 * (1 + (p.2 : ℝ)))) • !₂[(p.1 : ℂ).re, (p.1 : ℂ).im]
  | none => ((3 : ℝ) + p.2) • !₂[(p.1 : ℂ).re, (p.1 : ℂ).im]

theorem norm_circle (z : Circle) : ‖(!₂[(z : ℂ).re, (z : ℂ).im] : Plane)‖ = 1 := by
  have h : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have := z.normSq_coe
    rw [Complex.normSq_apply] at this
    linarith [this]
  simp [EuclideanSpace.norm_eq, h]

/-- The inverse of a unit vector, as a point of the circle. -/
def dirOf (v : Plane) (h : ‖v‖ = 1) : Circle :=
  ⟨⟨v 0, v 1⟩, by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at h
    simpa [Submonoid.unitSphere, Complex.norm_def, Complex.normSq_apply, ← pow_two] using h⟩

theorem continuous_cuspMap (a : Option ℝ) : Continuous (cuspMap a) := by
  have hc : Continuous fun p : Circle × ℝ≥0 => (!₂[(p.1 : ℂ).re, (p.1 : ℂ).im] : Plane) :=
    Surface.TrackDouble.continuous_vec₂
      (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst))
      (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst))
  cases a with
  | none => exact (continuous_const.add (NNReal.continuous_coe.comp continuous_snd)).smul hc
  | some a =>
    have hden : Continuous fun p : Circle × ℝ≥0 => 4 * (1 + (p.2 : ℝ)) :=
      continuous_const.mul (continuous_const.add (NNReal.continuous_coe.comp continuous_snd))
    have hne (p : Circle × ℝ≥0) : 4 * (1 + (p.2 : ℝ)) ≠ 0 := by have := p.2.2; positivity
    exact continuous_const.add (((continuous_const (y := (1 : ℝ))).div hden hne).smul hc)

/-- The closed end neighbourhood that `cuspMap` fills, and its interior. -/
def cuspRegion (a : Option ℝ) (strict : Bool) : Set Plane :=
  match a, strict with
  | some a, false => {q | 0 < ‖q - pt a‖ ∧ ‖q - pt a‖ ≤ 1 / 4}
  | some a, true => {q | 0 < ‖q - pt a‖ ∧ ‖q - pt a‖ < 1 / 4}
  | none, false => {q | 3 ≤ ‖q‖}
  | none, true => {q | 3 < ‖q‖}

/-- The radial coordinate along a cusp. -/
def cuspHeight (a : Option ℝ) (q : Plane) : ℝ :=
  match a with
  | some a => 1 / (4 * ‖q - pt a‖) - 1
  | none => ‖q‖ - 3

/-- The unit direction along a cusp. -/
def cuspDir (a : Option ℝ) (q : Plane) : Plane :=
  match a with
  | some a => ‖q - pt a‖⁻¹ • (q - pt a)
  | none => ‖q‖⁻¹ • q

theorem cusp_coords (a : Option ℝ) (p : Circle × ℝ≥0) :
    cuspHeight a (cuspMap a p) = p.2 ∧
      cuspDir a (cuspMap a p) = !₂[(p.1 : ℂ).re, (p.1 : ℂ).im] := by
  have hp := p.2.2
  cases a with
  | none =>
    have h : ‖cuspMap none p‖ = 3 + p.2 := by
      rw [cuspMap, norm_smul, norm_circle, mul_one, Real.norm_of_nonneg (by positivity)]
    refine ⟨by simp [cuspHeight, h], ?_⟩
    simp only [cuspDir, h]
    simp only [cuspMap, smul_smul]
    rw [inv_mul_cancel₀ (by positivity), one_smul]
  | some a =>
    have h : ‖cuspMap (some a) p - pt a‖ = 1 / (4 * (1 + p.2)) := by
      rw [cuspMap, add_sub_cancel_left, norm_smul, norm_circle, mul_one,
        Real.norm_of_nonneg (by positivity)]
    refine ⟨by simp only [cuspHeight, h]; field_simp; ring, ?_⟩
    simp only [cuspDir, h]
    simp only [cuspMap, add_sub_cancel_left, smul_smul]
    rw [inv_mul_cancel₀ (by positivity), one_smul]

theorem cuspMap_surj (a : Option ℝ) (strict : Bool) {q : Plane} (hq : q ∈ cuspRegion a strict) :
    ∃ p : Circle × ℝ≥0, cuspMap a p = q ∧ (strict = true → 0 < p.2) := by
  cases a with
  | none =>
    have h3 : 3 ≤ ‖q‖ := by cases strict; exacts [hq, le_of_lt hq]
    have hn : ‖q‖ ≠ 0 := by linarith
    refine ⟨(dirOf (‖q‖⁻¹ • q) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]),
      (‖q‖ - 3).toNNReal), ?_, fun hs => ?_⟩
    · ext i; fin_cases i <;>
        simp [cuspMap, dirOf, Real.coe_toNNReal _ (sub_nonneg.2 h3)] <;> field_simp
    · subst hs; exact Real.toNNReal_pos.2 (show (0 : ℝ) < ‖q‖ - 3 by
        have : 3 < ‖q‖ := hq
        linarith)
  | some a =>
    have h0 : 0 < ‖q - pt a‖ := by cases strict; exacts [hq.1, hq.1]
    have h4 : ‖q - pt a‖ ≤ 1 / 4 := by cases strict; exacts [hq.2, le_of_lt hq.2]
    have hh : 0 ≤ 1 / (4 * ‖q - pt a‖) - 1 := by
      rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
    refine ⟨(dirOf (‖q - pt a‖⁻¹ • (q - pt a))
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']),
      (1 / (4 * ‖q - pt a‖) - 1).toNNReal), ?_, fun hs => ?_⟩
    · have hc : (1 : ℝ) / (4 * (1 + ((1 / (4 * ‖q - pt a‖) - 1).toNNReal : ℝ))) = ‖q - pt a‖ := by
        rw [Real.coe_toNNReal _ hh]; field_simp; ring
      have hv (v : Plane) (hv : ‖v‖ = 1) :
          (!₂[(dirOf v hv : ℂ).re, (dirOf v hv : ℂ).im] : Plane) = v := by
        ext i; fin_cases i <;> simp [dirOf]
      rw [cuspMap, hc, hv, smul_smul, mul_inv_cancel₀ h0.ne', one_smul, add_sub_cancel]
    · subst hs; exact Real.toNNReal_pos.2 (show (0 : ℝ) < 1 / (4 * ‖q - pt a‖) - 1 by
        have : ‖q - pt a‖ < 1 / 4 := hq.2
        rw [sub_pos, lt_div_iff₀ (by positivity)]; linarith)

/-- No segment at the tip of a cusp between the axis and the parabola starts inside the cusp. -/
theorem not_startsIn_cusp {R : Set (punctured A)}
    (hR : ∀ y ∈ R, 0 < (y : Plane) 1 ∧ (y : Plane) 1 < ((y : Plane) 0) ^ 2) {x : punctured A}
    (hx : (x : Plane) = pt 0) (v : Plane) : ¬Surface.TrackDouble.StartsIn (x, v) R := by
  intro hstart
  have hev := (hstart.and (eventually_mem x v)).and self_mem_nhdsWithin
  have hv : 0 < v 1 := by
    obtain ⟨t, ⟨ht, hm⟩, ht0⟩ := hev.exists
    rw [coe_ray x v t hm] at ht
    have h1 : 0 < t * v 1 := by simpa [hx, pt] using (hR _ ht).1
    exact (pos_iff_pos_of_mul_pos h1).1 ht0
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * (v 0) ^ 2 < v 1 := by
    refine nhdsWithin_le_nhds ?_
    exact ((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually
      (eventually_lt_nhds hv)
  obtain ⟨t, ⟨⟨ht, hm⟩, ht0⟩, hts⟩ := (hev.and hsmall).exists
  rw [coe_ray x v t hm] at ht
  have h2 : t * v 1 < (t * v 0) ^ 2 := by simpa [hx, pt] using (hR _ ht).2
  have ht0' : (0 : ℝ) < t := ht0
  nlinarith [mul_pos ht0' (sub_pos.2 hts)]

theorem norm_pt_sub (a b : ℝ) : ‖pt a - pt b‖ = |a - b| := by
  simp [pt, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem norm_pt (a : ℝ) : ‖pt a‖ = |a| := by
  simp [pt, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

/-- When the removed points are apart and near the origin, every ray that leaves the punctured
plane ends in a cusp neighbourhood. -/
theorem exists_cusp (hA : ∀ a ∈ A, |a| ≤ 2) (hA' : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 1 ≤ |a - b|)
    (γ : ℝ≥0 → punctured A) (hγ : IsClosedEmbedding γ) :
    ∃ e : Circle × ℝ≥0 → punctured A, IsClosedEmbedding e ∧
      ∀ᶠ t in atTop, γ t ∈ e '' {p | 0 < p.2} := by
  -- the index set of the ends
  let ends : Set (Option ℝ) := {o | ∀ a, o = some a → a ∈ A}
  have hsub (o : Option ℝ) (ho : o ∈ ends) : cuspRegion o false ⊆ (punctured A : Set Plane) := by
    rintro q hq ⟨b, hb, rfl⟩
    rcases o with _ | a
    · have h3 : 3 ≤ ‖pt b‖ := hq
      rw [norm_pt] at h3
      linarith [hA b hb]
    · obtain ⟨h0, h4⟩ := hq
      rw [norm_pt_sub] at h0 h4
      linarith [hA' b hb a (ho a rfl) (sub_ne_zero.1 (abs_pos.1 h0))]
  -- the compact middle
  let K : Set Plane := Metric.closedBall 0 3 ∩ ⋂ a ∈ A, {q | 1 / 4 ≤ ‖q - pt a‖}
  have hK : IsCompact K := (isCompact_closedBall 0 3).inter_right <|
    isClosed_biInter fun a _ => isClosed_le continuous_const
      ((continuous_id.sub continuous_const).norm)
  have hKS : K ⊆ (punctured A : Set Plane) := by
    rintro q hq ⟨a, ha, rfl⟩
    have := mem_iInter₂.1 hq.2 a ha
    norm_num at this
  have hKc : IsCompact ((Subtype.val : punctured A → Plane) ⁻¹' K) :=
    IsEmbedding.subtypeVal.isCompact_iff.2 (by
      rwa [image_preimage_eq_of_subset (by simpa using hKS)])
  obtain ⟨T, hT⟩ := (hγ.isCompact_preimage hKc).bddAbove
  have hout (t : ℝ≥0) (ht : T < t) : ∃ o ∈ ends, (γ t : Plane) ∈ cuspRegion o true := by
    have hK' : (γ t : Plane) ∉ K := fun h => (hT h).not_gt ht
    by_cases h3 : 3 < ‖(γ t : Plane)‖
    · exact ⟨none, fun a h => (Option.some_ne_none a h.symm).elim, h3⟩
    · by_contra hcon
      refine hK' ⟨by simpa using not_lt.1 h3, mem_iInter₂.2 fun a ha => ?_⟩
      by_contra h4
      refine hcon ⟨some a, fun b hb => by cases hb; exact ha, ?_, not_le.1 h4⟩
      exact norm_pos_iff.2 (sub_ne_zero.2 fun h => (γ t).2 ⟨a, ha, h.symm⟩)
  have hunique (o o' : Option ℝ) (ho : o ∈ ends) (ho' : o' ∈ ends) (q : Plane)
      (h : q ∈ cuspRegion o true) (h' : q ∈ cuspRegion o' true) : o = o' := by
    rcases o with _ | a <;> rcases o' with _ | b
    · rfl
    · exfalso
      have h3 : 3 < ‖q‖ := h
      have h4 : ‖q - pt b‖ < 1 / 4 := h'.2
      have := norm_le_norm_sub_add q (pt b)
      rw [norm_pt] at this
      linarith [hA b (ho' b rfl)]
    · exfalso
      have h3 : 3 < ‖q‖ := h'
      have h4 : ‖q - pt a‖ < 1 / 4 := h.2
      have := norm_le_norm_sub_add q (pt a)
      rw [norm_pt] at this
      linarith [hA a (ho a rfl)]
    · have h1 : ‖q - pt a‖ < 1 / 4 := h.2
      have h2 : ‖q - pt b‖ < 1 / 4 := h'.2
      have := norm_sub_le_norm_sub_add_norm_sub (pt a) q (pt b)
      rw [norm_pt_sub, norm_sub_rev (pt a) q] at this
      by_contra hne
      linarith [hA' a (ho a rfl) b (ho' b rfl) fun e => hne (congrArg some e)]
  have hopen (o : Option ℝ) : IsOpen (cuspRegion o true) := by
    cases o with
    | none => exact isOpen_lt continuous_const continuous_norm
    | some a =>
      exact (isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm)).inter
        (isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const)
  obtain ⟨o, ho, hot⟩ := hout (T + 1) (lt_add_one T)
  have htail : ∀ t, T < t → (γ t : Plane) ∈ cuspRegion o true := by
    intro t ht
    have hc : Continuous fun t => (γ t : Plane) := continuous_subtype_val.comp hγ.continuous
    have := (isPreconnected_Ioi (a := T)).image _ hc.continuousOn
    refine this.subset_left_of_subset_union (hopen o)
      (isOpen_biUnion (s := ends \ {o}) fun o' _ => hopen o') ?_ ?_
      ⟨_, mem_image_of_mem _ (show T + 1 ∈ Ioi T from lt_add_one T), hot⟩ ⟨t, ht, rfl⟩
    · refine Set.disjoint_left.2 fun q hq hq' => ?_
      obtain ⟨o', ho', hq'⟩ := mem_iUnion₂.1 hq'
      exact ho'.2 (hunique o' o ho'.1 ho q hq' hq)
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨o', ho', hs'⟩ := hout s hs
      show (γ s : Plane) ∈ _
      by_cases h : o' = o
      · exact Or.inl (h ▸ hs')
      · exact Or.inr (mem_iUnion₂.2 ⟨o', ⟨ho', h⟩, hs'⟩)
  -- the cusp neighbourhood
  have hrange (p : Circle × ℝ≥0) : cuspMap o p ∈ cuspRegion o false := by
    have hp := p.2.2
    cases o with
    | none =>
      show 3 ≤ ‖cuspMap none p‖
      rw [cuspMap, norm_smul, norm_circle, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith [p.2.coe_nonneg]
    | some a =>
      show 0 < ‖cuspMap (some a) p - pt a‖ ∧ ‖cuspMap (some a) p - pt a‖ ≤ 1 / 4
      rw [cuspMap, add_sub_cancel_left, norm_smul, norm_circle, mul_one,
        Real.norm_of_nonneg (by positivity)]
      refine ⟨by positivity, ?_⟩
      gcongr
      linarith [p.2.coe_nonneg]
  let e : Circle × ℝ≥0 → punctured A := fun p => ⟨cuspMap o p, hsub o ho (hrange p)⟩
  have hinj : Function.Injective e := fun p p' h => by
    have h' : cuspMap o p = cuspMap o p' := congrArg Subtype.val h
    obtain ⟨a1, a2⟩ := cusp_coords o p
    obtain ⟨b1, b2⟩ := cusp_coords o p'
    rw [h', b1] at a1
    rw [h', b2] at a2
    refine Prod.ext (Circle.ext (Complex.ext ?_ ?_)) (NNReal.coe_injective a1.symm)
    · simpa using (congrArg (fun v : Plane => v 0) a2).symm
    · simpa using (congrArg (fun v : Plane => v 1) a2).symm
  have hcont : Continuous e := (continuous_cuspMap o).subtype_mk _
  have hproper : ∀ L : Set (punctured A), IsCompact L → IsCompact (e ⁻¹' L) := by
    intro L hL
    have hcl : IsClosed (e ⁻¹' L) := hL.isClosed.preimage hcont
    have hh : ContinuousOn (cuspHeight o) (Subtype.val '' L ∩ cuspRegion o false) := by
      cases o with
      | none => exact (continuous_norm.sub continuous_const).continuousOn
      | some a =>
        refine ((continuousOn_const.div ?_ ?_).sub continuousOn_const)
        · exact (continuous_const.mul ((continuous_id.sub continuous_const).norm)).continuousOn
        · intro q hq; exact mul_ne_zero (by norm_num) (ne_of_gt hq.2.1)
    have hclosed : IsCompact (Subtype.val '' L ∩ cuspRegion o false) := by
      have hL' : IsCompact (Subtype.val '' L : Set Plane) := hL.image continuous_subtype_val
      cases o with
      | none => exact hL'.inter_right (isClosed_le continuous_const continuous_norm)
      | some a =>
        have heq : Subtype.val '' L ∩ cuspRegion (some a) false =
            Subtype.val '' L ∩ {q | ‖q - pt a‖ ≤ 1 / 4} := by
          ext q
          refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ?_, h.2⟩⟩
          obtain ⟨y, -, rfl⟩ := h.1
          exact norm_pos_iff.2 (sub_ne_zero.2 fun hy => y.2 ⟨a, ho a rfl, hy.symm⟩)
        rw [heq]
        exact hL'.inter_right (isClosed_le ((continuous_id.sub continuous_const).norm)
          continuous_const)
    obtain ⟨M, hM⟩ := (hclosed.image_of_continuousOn hh).bddAbove
    refine ((isCompact_univ (X := Circle)).prod (isCompact_Icc (a := (0 : ℝ≥0))
      (b := M.toNNReal))).of_isClosed_subset hcl fun p hp => ⟨trivial, bot_le, ?_⟩
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal']
    refine le_max_of_le_left (hM ⟨cuspMap o p, ⟨⟨e p, hp, rfl⟩, hrange p⟩, ?_⟩)
    exact (cusp_coords o p).1
  refine ⟨e, IsClosedEmbedding.of_continuous_injective_isClosedMap hcont hinj
    (IsProperMap.isClosedMap (isProperMap_iff_isCompact_preimage.2
      ⟨hcont, fun _ h => hproper _ h⟩)),
    eventually_atTop.2 ⟨T + 1, fun t ht => ?_⟩⟩
  obtain ⟨p, hp, hpos⟩ := cuspMap_surj o true (htail t ((lt_add_one T).trans_le ht))
  exact ⟨p, hpos rfl, Subtype.ext hp⟩

end Shape

end AxisTrack
