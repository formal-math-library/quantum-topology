import Canon.Lemmas.Surface.BranchTrack
import Canon.Lemmas.Surface.TrainTrackThickening

/-!
# The spikes of a branching switch

The branching track has one spike, the cusp of its wedge at the switch; the lower half-plane has
none.

## Main results

* `BranchTrack.spikeCount_wedge`, `BranchTrack.spikeCount_lower`.
-/

open Filter Set Topology TopologicalSpace

noncomputable section

namespace BranchTrack

open AxisTrack Surface Surface.TrackDouble Surface.TrainTrack

/-- The square of half-width `δ` about the origin. -/
def box (δ : ℝ) : Set space := {y | |(y : Plane) 0| < δ ∧ |(y : Plane) 1| < δ}

/-- The boxes about the switch are open. -/
theorem isOpen_box (δ : ℝ) : IsOpen (box δ) :=
  (isOpen_lt (continuous_coord 0).abs continuous_const).inter
    (isOpen_lt (continuous_coord 1).abs continuous_const)

/-- A box of positive size contains the switch. -/
theorem origin_mem_box {δ : ℝ} (h : 0 < δ) : origin ∈ box δ := by simp [box, origin, pt, h]

/-- Every neighbourhood of the switch contains a box of size at most one. -/
theorem exists_box_subset {W : Set space} (hW : W ∈ 𝓝 origin) :
    ∃ δ > 0, δ ≤ 1 ∧ box δ ⊆ W := by
  obtain ⟨T, hT, hTW⟩ := (mem_nhds_subtype _ origin W).1 hW
  obtain ⟨r, hr, hrT⟩ := Metric.mem_nhds_iff.1 hT
  refine ⟨min 1 (r / 2), lt_min one_pos (half_pos hr), min_le_left _ _, fun y hy => hTW ?_⟩
  refine hrT (Metric.mem_ball.2 ?_)
  have h0 : |(y : Plane) 0| < r / 2 := hy.1.trans_le (min_le_right _ _)
  have h1 : |(y : Plane) 1| < r / 2 := hy.2.trans_le (min_le_right _ _)
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_lt' hr]
  simp only [origin, pt, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.dist_eq, sub_zero]
  nlinarith [abs_nonneg ((y : Plane) 0), abs_nonneg ((y : Plane) 1)]

/-- A box of size at most one meets the wedge in a preconnected set. -/
theorem isPreconnected_box_inter_wedge {δ : ℝ} (hδ : δ ≤ 1) : IsPreconnected (box δ ∩ wedge) := by
  refine isPreconnected_of_eq continuous_unstrip
    (C := {q : Plane | q 0 ∈ Ioo 0 δ ∧ q 1 ∈ Ioo (0 : ℝ) 1})
    (((convex_Ioo 0 δ).linear_preimage (EuclideanSpace.proj (0 : Fin 2)).toLinearMap).inter
      ((convex_Ioo (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj (1 : Fin 2)).toLinearMap)) ?_
  ext q
  constructor
  · rintro ⟨x, ⟨⟨hb, -⟩, h0, h1, h2⟩, rfl⟩
    rw [abs_of_pos h0] at hb
    refine ⟨!₂[(x : Plane) 0, (x : Plane) 1 / (x : Plane) 0 ^ 2], ⟨⟨by simpa using h0,
      by simpa using hb⟩, ?_⟩, ?_⟩
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨by positivity, (div_lt_one (by positivity)).2 h2⟩
    · ext i; fin_cases i <;> simp [unstrip]; field_simp
  · rintro ⟨p, ⟨⟨h0, hb⟩, h1, h2⟩, rfl⟩
    have e0 : (unstrip p) 0 = p 0 := by simp [unstrip]
    have e1 : (unstrip p) 1 = p 1 * p 0 ^ 2 := by simp [unstrip]
    have hsq : p 1 * p 0 ^ 2 < p 0 ^ 2 := by nlinarith [pow_pos h0 2]
    have hpos : 0 < p 1 * p 0 ^ 2 := by positivity
    refine ⟨⟨_, mem_space_of_height (Or.inl (e1 ▸ hpos.ne'))⟩,
      ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, rfl⟩
    · show |(unstrip p) 0| < δ
      rw [e0, abs_of_pos h0]; exact hb
    · show |(unstrip p) 1| < δ
      rw [e1, abs_of_pos hpos]; nlinarith
    · show 0 < (unstrip p) 0
      rwa [e0]
    · show 0 < (unstrip p) 1
      rwa [e1]
    · show (unstrip p) 1 < (unstrip p) 0 ^ 2
      rwa [e0, e1]

/-- The wedge avoids the track. -/
theorem wedge_subset_compl : wedge ⊆ carrierᶜ := fun _ h => subset_compl (Or.inr (Or.inr h))

/-- The closure of the wedge lies in the quadrant below the parabola. -/
theorem mem_closure_wedge {x : space} (h : x ∈ closure wedge) :
    0 ≤ (x : Plane) 0 ∧ 0 ≤ (x : Plane) 1 ∧ (x : Plane) 1 ≤ (x : Plane) 0 ^ 2 := by
  have hc : IsClosed {y : space |
      0 ≤ (y : Plane) 0 ∧ 0 ≤ (y : Plane) 1 ∧ (y : Plane) 1 ≤ (y : Plane) 0 ^ 2} :=
    (isClosed_le continuous_const (continuous_coord 0)).inter
      ((isClosed_le continuous_const (continuous_coord 1)).inter
        (isClosed_le (continuous_coord 1) ((continuous_coord 0).pow 2)))
  exact closure_minimal
    (fun y (hy : y ∈ wedge) => show y ∈ {y : space |
        0 ≤ (y : Plane) 0 ∧ 0 ≤ (y : Plane) 1 ∧ (y : Plane) 1 ≤ (y : Plane) 0 ^ 2}
      from ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩) hc h

/-- A point of the track on the closure of the wedge has small open neighbourhoods meeting the
wedge in a preconnected set. -/
theorem exists_isPreconnected_inter_wedge {x : space} (hx : x ∈ carrier)
    (hxw : x ∈ closure wedge) {W : Set space} (hW : W ∈ 𝓝 x) :
    ∃ V ⊆ W, IsOpen V ∧ x ∈ V ∧ IsPreconnected (V ∩ wedge) := by
  obtain ⟨h0, h1, h2⟩ := mem_closure_wedge hxw
  rcases h0.eq_or_lt with h0 | h0
  · obtain rfl : x = origin := by
      refine Subtype.ext ?_
      ext i
      have h1' : (x : Plane) 1 = 0 := le_antisymm (by rw [← h0] at h2; simpa using h2) h1
      fin_cases i <;> simp [origin, pt, ← h0, h1']
    obtain ⟨δ, hδ, hδ1, hsub⟩ := exists_box_subset hW
    exact ⟨box δ, hsub, isOpen_box δ, origin_mem_box hδ, isPreconnected_box_inter_wedge hδ1⟩
  rcases hx with hx | hx
  · refine exists_isPreconnected_inter (R := wedge) (O := {q | 0 < q 0 ∧ q 1 < q 0 ^ 2})
      (Φ := id) (Ψ := id)
      ?_ continuousOn_id continuous_id convex_above (fun _ _ => rfl) (fun _ _ => rfl)
      (fun y hy => ⟨fun h => h.2.1, fun h => ⟨hy.1, h, hy.2⟩⟩) ⟨h0, ?_⟩ hW
    · exact (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous
          ((EuclideanSpace.proj (0 : Fin 2)).continuous.pow 2))
    · show (x : Plane) 1 < (x : Plane) 0 ^ 2
      rw [hx]; positivity
  · rw [height_of_nonneg h0.le] at hx
    refine exists_isPreconnected_inter (R := wedge) (O := {q | 0 < q 0 ∧ 0 < q 1})
      (Φ := level) (Ψ := unlevel)
      (C := {q | q 1 < 0}) ?_ continuous_level.continuousOn continuous_unlevel ?_
      (fun q _ => by ext i; fin_cases i <;> simp [level, unlevel])
      (fun q _ => by ext i; fin_cases i <;> simp [level, unlevel])
      (fun y hy => ?_) ⟨h0, ?_⟩ hW
    · exact (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)
    · exact (convex_Iio (0 : ℝ)).linear_preimage (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
    · have e : (level (y : Plane)) 1 = (y : Plane) 1 - (y : Plane) 0 ^ 2 := by
        simp [level, height_of_nonneg hy.1.le]
      show _ ↔ (level (y : Plane)) 1 < 0
      rw [e, sub_neg]
      exact ⟨fun h => h.2.2, fun h => ⟨hy.1, hy.2, h⟩⟩
    · show 0 < (x : Plane) 1
      rw [hx]; positivity

/-- No tangent vector at the switch starts into the wedge. -/
theorem not_startsIn_wedge_origin (v : Plane) : ¬ StartsIn (origin, v) wedge := by
  intro h
  have hnhds : Tendsto (fun t : ℝ => t * v 0 ^ 2) (𝓝[>] 0) (𝓝 0) := by
    exact ((continuous_id.mul continuous_const).tendsto' (0 : ℝ) 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  have key : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ 0 < v 1 ∧ v 1 < t * v 0 ^ 2 := by
    filter_upwards [h, eventually_mem origin v, self_mem_nhdsWithin] with t ht hm ht0
    rw [coe_ray origin v t hm] at ht
    have ht0 : (0 : ℝ) < t := ht0
    obtain ⟨-, h1, h2⟩ := ht
    simp [origin, pt] at h1 h2
    exact ⟨ht0, by nlinarith, by nlinarith⟩
  obtain ⟨t, -, hv, -⟩ := key.exists
  obtain ⟨t, ⟨-, -, h2⟩, h3⟩ := (key.and (hnhds.eventually (gt_mem_nhds hv))).exists
  linarith

variable {τ : TrainTrack space}

/-- The wedge holds exactly one spike. -/
theorem spikeCount_wedge (h : τ.carrier = carrier) : τ.spikeCount wedge = 1 := by
  have ho : origin ∈ τ.carrier := by rw [h]; exact Or.inl (by simp [origin, pt])
  have hsubW : wedge ⊆ τ.carrierᶜ := h ▸ wedge_subset_compl
  have hbox : ∀ W : OpenNhdsOf origin, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ box δ ⊆ (W : Set space) :=
    fun W => exists_box_subset (W.isOpen.mem_nhds W.mem)
  choose δ hδ0 hδ1 hδ using hbox
  have hne : ∀ {d : ℝ}, 0 < d → (box d ∩ wedge).Nonempty := fun {d} hd => by
    let a := min d 1 / 2
    have ha : 0 < a ∧ a < d ∧ a < 1 := by
      refine ⟨half_pos (lt_min hd one_pos), ?_, ?_⟩ <;>
        linarith [min_le_left d 1, min_le_right d 1, lt_min hd one_pos,
          show a = min d 1 / 2 from rfl]
    have hm : (!₂[a, a ^ 2 / 2] : Plane) ∈ space :=
      mem_space_of_height (Or.inl (by simp [ha.1.ne']))
    refine ⟨⟨_, hm⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · show |a| < d
      rw [abs_of_pos ha.1]; exact ha.2.1
    · show |a ^ 2 / 2| < d
      rw [abs_of_pos (by have := ha.1; positivity)]; nlinarith [ha.1, ha.2.1, ha.2.2]
    · exact ha.1
    · show 0 < a ^ 2 / 2
      have := ha.1; positivity
    · show a ^ 2 / 2 < a ^ 2
      nlinarith [pow_pos ha.1 2]
  let y : OpenNhdsOf origin → space := fun W => (hne (hδ0 W)).some
  have hy : ∀ W, y W ∈ box (δ W) ∩ wedge := fun W => (hne (hδ0 W)).some_mem
  let g : OpenNhdsOf origin → Set space :=
    fun W => connectedComponentIn ((W : Set space) ∩ τ.carrierᶜ) (y W)
  have hbig : ∀ W, box (δ W) ∩ wedge ⊆ g W := fun W =>
    (isPreconnected_box_inter_wedge (hδ1 W)).subset_connectedComponentIn (hy W)
      fun z hz => ⟨hδ W hz.1, hsubW hz.2⟩
  have hg : IsEnd τ.carrierᶜ g := by
    refine ⟨fun W => ⟨y W, ⟨hδ W (hy W).1, hsubW (hy W).2⟩, rfl⟩, fun W W' hle => ?_⟩
    obtain ⟨z, hz⟩ := hne (lt_min (hδ0 W) (hδ0 W'))
    have hzW : z ∈ g W :=
      hbig W ⟨⟨hz.1.1.trans_le (min_le_left _ _), hz.1.2.trans_le (min_le_left _ _)⟩, hz.2⟩
    have hzW' : z ∈ g W' :=
      hbig W' ⟨⟨hz.1.1.trans_le (min_le_right _ _), hz.1.2.trans_le (min_le_right _ _)⟩, hz.2⟩
    show g W ⊆ g W'
    simp only [g] at hzW hzW' ⊢
    rw [connectedComponentIn_eq hzW, connectedComponentIn_eq hzW']
    exact connectedComponentIn_mono z (inter_subset_inter_left _ hle)
  have htop : g ⊤ ⊆ wedge := by
    have hc := component_eq isOpen_wedge (isOpen_lower.union isOpen_top)
      (Set.disjoint_left.2 fun z hz hz' => hz'.elim
        (fun hl => absurd (lower_lt hl) (not_lt.2 hz.2.1.le)) (not_mem_top_wedge hz))
      isPreconnected_wedge wedge_subset_compl (fun z hz => by
        rcases compl_subset z hz with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h) (hy ⊤).2
    rw [← hc, ← h]
    exact connectedComponentIn_mono _ inter_subset_right
  let s : {s : τ.Spike // ∃ W, s.1.2 W ⊆ wedge} :=
    ⟨⟨⟨origin, g⟩, ho, hg, fun v _ =>
      ⟨⊤, fun hv => not_startsIn_wedge_origin v (hv.mono fun t ht => htop ht)⟩⟩, ⊤, htop⟩
  rw [spikeCount, Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨s⟩⟩
  have key : ∀ a : {s : τ.Spike // ∃ W, s.1.2 W ⊆ wedge}, a = s := by
    rintro ⟨⟨⟨x, f⟩, hx, hf, hspike⟩, W₀, hW₀⟩
    have hxc : x ∈ carrier := h ▸ hx
    have hxw : x ∈ closure wedge := hf.mem_closure hW₀
    have hconn := fun W hW => exists_isPreconnected_inter_wedge hxc hxw (W := W) hW
    obtain ⟨h0, h1, h2⟩ := mem_closure_wedge hxw
    obtain rfl : x = origin := by
      by_contra hne'
      have hpos : 0 < (x : Plane) 0 := by
        refine lt_of_le_of_ne h0 fun h0' => hne' (Subtype.ext ?_)
        have h1' : (x : Plane) 1 = 0 := le_antisymm (by rw [← h0'] at h2; simpa using h2) h1
        ext i; fin_cases i <;> simp [origin, pt, ← h0', h1']
      obtain ⟨σ, hσ, hst⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ StartsIn (x, normalVec σ) wedge := by
        rcases hxc with hxc | hxc
        · refine ⟨1, Or.inl rfl, startsIn_of_forall ?_⟩
          filter_upwards [Ioo_mem_nhdsGT (pow_pos hpos 2)] with t ht z hz
          refine ⟨?_, ?_, ?_⟩ <;> simp [hz, normalVec, hxc, hpos, ht.1, ht.2]
        · rw [height_of_nonneg hpos.le] at hxc
          refine ⟨-1, Or.inr rfl, startsIn_of_forall ?_⟩
          filter_upwards [Ioo_mem_nhdsGT (pow_pos hpos 2)] with t ht z hz
          refine ⟨?_, ?_, ?_⟩ <;> simp [hz, normalVec, hxc, hpos, ht.1, ht.2]
      obtain ⟨W, hW⟩ := hspike _ (h ▸ isTransverse_vertical hxc hσ)
      exact hW (hf.startsIn hsubW hW₀ hconn hst W)
    obtain rfl : f = g := hf.eq_of_subset hg hsubW hW₀ htop hconn
    rfl
  exact fun a b => (key a).trans (key b).symm

/-- The region below the axis holds no spike. -/
theorem spikeCount_lower (h : τ.carrier = carrier) : τ.spikeCount lower = 0 := by
  rw [spikeCount]
  have : IsEmpty {s : τ.Spike // ∃ W, s.1.2 W ⊆ lower} := by
    refine ⟨?_⟩
    rintro ⟨⟨⟨x, g⟩, hx, hg, hspike⟩, W₀, hW₀⟩
    have hxc : x ∈ carrier := h ▸ hx
    have hle : (x : Plane) 1 ≤ 0 :=
      closure_minimal (fun y hy => (lower_lt hy).le)
        (isClosed_le (continuous_coord 1) continuous_const) (hg.mem_closure hW₀)
    obtain ⟨W, hW⟩ := hspike _ (h ▸ isTransverse_vertical hxc (σ := -1) (Or.inr rfl))
    refine hW (hg.startsIn (R := lower) (h ▸ fun y hy => subset_compl (Or.inl hy)) hW₀
      (fun W hW => exists_isPreconnected_inter (Φ := id) (Ψ := id) isOpen_univ continuousOn_id
        continuous_id (convex_half (σ := -1)) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => Iff.rfl) trivial hW)
      (startsIn_normalVec (Or.inr rfl) (by linarith)) W)
  exact Nat.card_of_isEmpty

end BranchTrack
