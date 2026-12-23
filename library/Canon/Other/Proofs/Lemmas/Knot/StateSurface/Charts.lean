import Canon.Other.Proofs.Lemmas.Knot.StateSurface.SurfaceCells

/-!
# The surface of the all-`A` state is flat off the link

At each of its points off the link some chart of space takes the surface to a coordinate plane:
the band and the walls are graphs, and where two of them meet at a right angle, along the ends of
the bands and along the rims of the discs, the coordinates are bent.

## Main results

* `Canon.StateSurface.Crossings.exists_flatChart`
-/

noncomputable section

open Set Filter Topology

namespace Canon.StateSurface

/-- A set of the product of the plane and a line is flat at a point: a chart takes it to the
plane where the first coordinate vanishes. -/
def IsFlatAt (S : Set ((ℝ × ℝ) × ℝ)) (q : (ℝ × ℝ) × ℝ) : Prop :=
  ∃ e : OpenPartialHomeomorph ((ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ),
    q ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ (e x).1.1 = 0

/-- Flatness from coordinates near the point. -/
lemma isFlatAt_of_eventually {S : Set ((ℝ × ℝ) × ℝ)} {q : (ℝ × ℝ) × ℝ}
    (e : OpenPartialHomeomorph ((ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ)) (hq : q ∈ e.source)
    (h : ∀ᶠ x in 𝓝 q, x ∈ S ↔ (e x).1.1 = 0) : IsFlatAt S q := by
  obtain ⟨U, hU, hUo, hqU⟩ := eventually_nhds_iff.1 h
  exact ⟨e.restrOpen U hUo, by simp [hq, hqU], fun x hx => hU x (by simp_all)⟩

/-- Coordinates that straighten the union of the positive halves of the two axes. -/
def bend : (ℝ × ℝ) ≃ₜ ℝ × ℝ where
  toFun a := (a.1 + a.2 - |a.1 - a.2|, a.1 - a.2)
  invFun a := ((a.1 + |a.2| + a.2) / 2, (a.1 + |a.2| - a.2) / 2)
  left_inv a := by ext <;> simp only <;> ring
  right_inv a := by
    ext <;> simp only <;> ring_nf
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The first of the bent coordinates vanishes on the positive halves of the axes only. -/
lemma bend_fst_eq_zero_iff (a : ℝ × ℝ) :
    (bend a).1 = 0 ↔ a.1 = 0 ∧ 0 ≤ a.2 ∨ a.2 = 0 ∧ 0 ≤ a.1 := by
  show a.1 + a.2 - |a.1 - a.2| = 0 ↔ _
  rcases abs_cases (a.1 - a.2) with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e]
  · refine ⟨fun h0 => Or.inr ⟨by linarith, by linarith⟩, ?_⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith
  · refine ⟨fun h0 => Or.inl ⟨by linarith, by linarith⟩, ?_⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith

/-- The first plane coordinate exchanged with the height. -/
def heightFirst : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ where
  toFun q := ((q.2, q.1.2), q.1.1)
  invFun q := ((q.2, q.1.2), q.1.1)
  left_inv q := rfl
  right_inv q := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A graph coordinate `u - v - (u + v) z` for the band, with the other two. -/
def bandCoord : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ where
  toFun q := ((q.1.1 - q.1.2 - (q.1.1 + q.1.2) * q.2, q.1.1 + q.1.2), q.2)
  invFun q := (((q.1.2 + (q.1.1 + q.1.2 * q.2)) / 2, (q.1.2 - (q.1.1 + q.1.2 * q.2)) / 2), q.2)
  left_inv q := by ext <;> simp only <;> ring
  right_inv q := by ext <;> simp only <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The coordinates at an end of the band: over the wall and along the band. -/
def seamCoord (σ : Bool) : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ where
  toFun q := ((1 - side σ * q.1.2, side σ * q.1.1), q.2)
  invFun q := ((side σ * q.1.2, side σ * (1 - q.1.1)), q.2)
  left_inv q := by cases σ <;> ext <;> simp [side]
  right_inv q := by cases σ <;> ext <;> simp [side]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The band is closed. -/
lemma isClosed_band : IsClosed band := by
  unfold band
  simp only [ofPred_and]
  exact (isClosed_le (by fun_prop) continuous_const).inter
    ((isClosed_le (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) (by fun_prop)))

/-- Near a point inside the band, off the strands, the band is a graph. -/
lemma isFlatAt_cornerSurface_band {h : Bool → ℝ} {q : (ℝ × ℝ) × ℝ}
    (hs : |q.1.1 + q.1.2| < 1) (hz : |q.2| < 1) : IsFlatAt (cornerSurface h) q := by
  refine isFlatAt_of_eventually bandCoord.toOpenPartialHomeomorph (mem_univ _) ?_
  filter_upwards [(show Continuous fun x :
      (ℝ × ℝ) × ℝ => |x.1.1 + x.1.2| by fun_prop).continuousAt.eventually
    (eventually_lt_nhds hs),
        (show Continuous fun x : (ℝ × ℝ) × ℝ => |x.2| by fun_prop).continuousAt.eventually
    (eventually_lt_nhds hz)] with x hxs hxz
  show x ∈ cornerSurface h ↔ x.1.1 - x.1.2 - (x.1.1 + x.1.2) * x.2 = 0
  rw [sub_eq_zero]
  refine ⟨?_, fun e => Or.inl (Or.inl ⟨hxs.le, hxz.le, e⟩)⟩
  have hw : ∀ σ d, x ∉ cornerWall σ d := fun σ d hw => by
    have := (bounds_of_mem_cornerArc hw.1).2.2.1
    obtain ⟨h1, h2⟩ := abs_lt.1 hxs
    cases σ <;> simp [side] at this <;> linarith
  rintro ((hb | hb) | hb)
  exacts [hb.2.2, absurd hb (hw _ _), absurd hb (hw _ _)]

/-- Near a point of the end of a band, off the strands, band and wall form a bent plane. -/
lemma isFlatAt_cornerSurface_seam {h : Bool → ℝ} (hh : ∀ σ, h σ ≤ -2) {σ : Bool}
    {q : (ℝ × ℝ) × ℝ} (hq : q ∈ band) (hs : side σ * (q.1.1 + q.1.2) = 1) (hz : |q.2| < 1) :
    IsFlatAt (cornerSurface h) q := by
  have hp : |q.1.1 - q.1.2| < 1 := by
    rw [hq.2.2, abs_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right hq.1 (abs_nonneg _) hz
  set e := ((bandCoord.trans (seamCoord σ)).trans (bend.prodCongr (Homeomorph.refl ℝ)))
  refine isFlatAt_of_eventually e.toOpenPartialHomeomorph (mem_univ _) ?_
  filter_upwards [(show Continuous fun x : (ℝ × ℝ) × ℝ => |x.2| by fun_prop).continuousAt.eventually
    (eventually_lt_nhds hz), (show Continuous fun x : (ℝ × ℝ) × ℝ => |x.1.1 - x.1.2| by
      fun_prop).continuousAt.eventually (eventually_lt_nhds hp),
    (show Continuous fun x : (ℝ × ℝ) × ℝ => side σ *
        (x.1.1 + x.1.2) by fun_prop).continuousAt.eventually
    (eventually_gt_nhds (show (0 : ℝ) < side σ * (q.1.1 + q.1.2) by rw [hs]; norm_num))]
    with x hxz hxp hxs
  set p := x.1.1 - x.1.2
  set s := x.1.1 + x.1.2
  show x ∈ cornerSurface h ↔ (bend (1 - side σ * s, side σ * (p - s * x.2))).1 = 0
  rw [bend_fst_eq_zero_iff]
  obtain ⟨z1, z2⟩ := abs_lt.1 hxz
  obtain ⟨p1, p2⟩ := abs_lt.1 hxp
  have hwall : ∀ τ, x ∈ cornerWall τ (h τ) ↔ τ = σ ∧ side σ * s = 1 ∧ x.2 ≤ side σ * p := by
    intro τ
    simp only [cornerWall, cornerArc, cornerTop, mem_ofPred_eq]
    rw [max_eq_right hxp.le]
    have hcl : x.2 ≤ max (-1) (min 1 (side τ * p)) ↔ x.2 ≤ side τ * p := by
      rw [min_eq_right (by cases τ <;> simp [side] <;> linarith),
        max_eq_right (by cases τ <;> simp [side] <;> linarith)]
    rw [hcl]
    constructor
    · rintro ⟨h1, -, h3⟩
      have : τ = σ := by
        cases τ <;> cases σ <;> simp [side] at h1 hxs ⊢ <;> linarith
      subst this
      exact ⟨rfl, h1, h3⟩
    · rintro ⟨rfl, h1, h3⟩
      exact ⟨h1, by linarith [hh τ], h3⟩
  have hsq : side σ * side σ = 1 := side_mul_side σ
  constructor
  · rintro ((hb | hb) | hb)
    · refine Or.inr ⟨?_, ?_⟩
      · simp only [p, s, hb.2.2]; ring
      · have := (abs_le.1 hb.1)
        cases σ <;> simp [side, s] <;> linarith
    all_goals
      obtain ⟨-, h1, h3⟩ := (hwall _).1 hb
      refine Or.inl ⟨by simp only; linarith, ?_⟩
      show 0 ≤ side σ * (p - s * x.2)
      have : side σ * (p - s * x.2) = side σ * p - side σ * s * x.2 := by ring
      rw [this, h1]
      linarith
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · simp only at h1 h2
      have hs1 : side σ * s = 1 := by linarith
      have : x.2 ≤ side σ * p := by
        have e : side σ * (p - s * x.2) = side σ * p - side σ * s * x.2 := by ring
        rw [e, hs1] at h2
        linarith
      cases σ
      · exact Or.inr ((hwall false).2 ⟨rfl, hs1, this⟩)
      · exact Or.inl (Or.inr ((hwall true).2 ⟨rfl, hs1, this⟩))
    · simp only at h1 h2
      refine Or.inl (Or.inl ⟨?_, hxz.le, ?_⟩)
      · rw [abs_le]
        cases σ <;> simp [side] at hxs h2 ⊢ <;> constructor <;> linarith
      · have : side σ * (side σ * (p - s * x.2)) = 0 := by rw [h1, mul_zero]
        rw [← mul_assoc, hsq, one_mul] at this
        exact sub_eq_zero.1 this

/-- A point of a wall below its top is off the band, and near it the surface is the wall. -/
lemma isFlatAt_cornerSurface_wall {h : Bool → ℝ} {σ : Bool} {q : (ℝ × ℝ) × ℝ}
    (hq : q.1 ∈ cornerArc σ) (hlow : h σ < q.2) (hz : q.2 < cornerTop σ q.1) (hb : q ∉ band) :
    IsFlatAt (cornerSurface h) q := by
  refine isFlatAt_of_eventually
    ((cornerCoord σ).prodCongr (Homeomorph.refl ℝ)).toOpenPartialHomeomorph (mem_univ _) ?_
  have hnot : q.1 ∉ cornerArc (!σ) := fun h' => by simpa using cornerArc_unique hq h'
  filter_upwards [isClosed_band.isOpen_compl.mem_nhds hb,
    continuous_fst.continuousAt.preimage_mem_nhds
      ((isClosed_cornerArc (!σ)).isOpen_compl.mem_nhds hnot),
    continuous_snd.continuousAt.eventually (eventually_gt_nhds hlow),
    (show Continuous fun x : (ℝ × ℝ) × ℝ => cornerTop σ x.1 - x.2 by
      unfold cornerTop; fun_prop).continuousAt.eventually (eventually_gt_nhds (sub_pos.2 hz))]
    with x hxb hxo hxl hxt
  show x ∈ cornerSurface h ↔ (cornerCoord σ x.1).1 = 0
  rw [← mem_cornerArc_iff]
  constructor
  · rintro ((hx | hx) | hx)
    · exact absurd hx hxb
    all_goals
      cases σ
      all_goals first | exact hx.1 | exact absurd hx.1 hxo
  · intro hx
    have : x ∈ cornerWall σ (h σ) := ⟨hx, hxl.le, by linarith⟩
    cases σ
    exacts [Or.inr this, Or.inl (Or.inr this)]

/-- Over a square the surface is flat off the two strands. -/
theorem isFlatAt_cornerSurface {h : Bool → ℝ} (hh : ∀ σ, h σ ≤ -2) {q : (ℝ × ℝ) × ℝ}
    (hq : q ∈ cornerSurface h) (hz : -2 < q.2) (hup : ¬ (q.1.2 = 0 ∧ q.2 = 1))
    (hlo : ¬ (q.1.1 = 0 ∧ q.2 = -1)) : IsFlatAt (cornerSurface h) q := by
  by_cases hb : q ∈ band
  · have hz1 : |q.2| < 1 := by
      refine hb.2.1.lt_of_ne fun e => ?_
      have hp := hb.2.2
      rcases abs_eq_abs.1 (show |q.2| = |(1 : ℝ)| by rw [e, abs_one]) with f | f <;> rw [f] at hp
      · exact hup ⟨by linarith, f⟩
      · exact hlo ⟨by linarith, f⟩
    rcases hb.1.lt_or_eq with hs | hs
    · exact isFlatAt_cornerSurface_band hs hz1
    · rcases abs_eq_abs.1 (show |q.1.1 + q.1.2| = |(1 : ℝ)| by rw [hs, abs_one]) with e | e
      · exact isFlatAt_cornerSurface_seam (σ := true) hh hb (by simp [side, e]) hz1
      · exact isFlatAt_cornerSurface_seam (σ := false) hh hb (by simp [side, e]) hz1
  · obtain ⟨σ, hσ⟩ : ∃ σ, q ∈ cornerWall σ (h σ) := by
      rcases hq with (hq | hq) | hq
      exacts [absurd hq hb, ⟨_, hq⟩, ⟨_, hq⟩]
    refine isFlatAt_cornerSurface_wall hσ.1 ((hh σ).trans_lt hz) ?_ hb
    refine hσ.2.2.lt_of_ne fun e => ?_
    obtain ⟨h1, h2, h3, h4⟩ := bounds_of_mem_cornerArc hσ.1
    have ha : side σ * (q.1.1 + q.1.2) = max |q.1.1 - q.1.2| 1 := hσ.1
    rcases le_or_gt |q.1.1 - q.1.2| 1 with hp | hp
    · obtain ⟨p1, p2⟩ := abs_le.1 hp
      rw [max_eq_right hp] at ha
      rw [cornerTop, min_eq_right (by cases σ <;> simp [side] <;> linarith),
        max_eq_right (by cases σ <;> simp [side] <;> linarith)] at e
      refine hb ⟨?_, ?_, ?_⟩
      · cases σ <;> simp [side] at ha <;> rw [abs_le] <;> constructor <;> linarith
      · rw [e, abs_mul, show |side σ| = 1 by cases σ <;> simp [side], one_mul]
        exact hp
      · rw [e]
        linear_combination -(q.1.1 - q.1.2) * ha
    · have hout : 1 < |q.1.1| + |q.1.2| := by
        rw [h4, ha, max_eq_left hp.le]; exact hp
      rcases eq_zero_of_mem_cornerArc hσ.1 hout with h0 | h0
      · exact hlo ⟨h0, e.trans (cornerTop_of_fst_eq_zero hσ.1 h0)⟩
      · exact hup ⟨h0, e.trans (cornerTop_of_snd_eq_zero hσ.1 h0)⟩

namespace Crossings

variable {D : LinkDiagram} {L : Link} (X : Crossings D L) (hfree : ∀ i, ∃ x, X.comp x = i)
include hfree

omit hfree in
/-- The wall of a circle continued upwards, with its floor. -/
def lowPart (x : Fin D.numCrossings × Fin 4) : Set ((ℝ × ℝ) × ℝ) :=
  X.stateCircle x ×ˢ Ici (X.depth x) ∪ X.stateFloor x

/-- The walls with their floors are closed. -/
lemma isClosed_lowPart (x : Fin D.numCrossings × Fin 4) : IsClosed (X.lowPart x) :=
  (((X.isCompact_stateCircle hfree x).isClosed).prod isClosed_Ici).union
    (isClosed_closure.prod isClosed_singleton)

omit hfree in
/-- Below the height `-1` the surface consists of walls and floors. -/
lemma mem_stateSurface_low_iff {q : (ℝ × ℝ) × ℝ} (hz : q.2 < -1) :
    q ∈ X.stateSurface ↔ ∃ x, q ∈ X.lowPart x := by
  constructor
  · rintro (hb | hw)
    · obtain ⟨c, w, hw, rfl⟩ := mem_iUnion.1 hb
      exact absurd (abs_le.1 hw.2.1).1 (not_le.2 hz)
    · obtain ⟨x, hx | hx⟩ := mem_iUnion.1 hw
      exacts [⟨x, Or.inl ⟨hx.1, hx.2.1⟩⟩, ⟨x, Or.inr hx⟩]
  · rintro ⟨x, ⟨hx, hd⟩ | hx⟩
    · exact Or.inr (mem_iUnion.2 ⟨x, Or.inl ⟨hx, hd,
        X.isBelowEdge_of_le (connectedComponentIn_subset _ _ hx) hz.le⟩⟩)
    · exact Or.inr (mem_iUnion.2 ⟨x, Or.inr hx⟩)

/-- A point is on the wall and floor of at most one circle. -/
lemma stateCircle_eq_of_mem_lowPart {x y : Fin D.numCrossings × Fin 4} {q : (ℝ × ℝ) × ℝ}
    (hx : q ∈ X.lowPart x) (hy : q ∈ X.lowPart y) : X.stateCircle x = X.stateCircle y := by
  have hcl : ∀ {x}, q ∈ X.lowPart x → q.1 ∈ closure (X.stateDisc x) ∧ X.depth x ≤ q.2 ∧
      (q.1 ∈ X.stateDisc x → q.2 = X.depth x) := by
    rintro x (⟨hx, hd⟩ | ⟨hx, hd⟩)
    · exact ⟨by rw [X.closure_stateDisc hfree]; exact Or.inr hx, hd, fun h =>
        absurd hx (disjoint_left.1 (X.disjoint_stateDisc_stateCircle hfree x) h)⟩
    · exact ⟨hx, le_of_eq (Eq.symm hd), fun _ => hd⟩
  by_contra hne
  obtain ⟨a1, a2, a3⟩ := hcl hx
  obtain ⟨b1, b2, b3⟩ := hcl hy
  rcases X.stateDisc_trichotomy hfree hne with h | h | h
  · exact disjoint_left.1 h a1 b1
  · linarith [X.depth_lt_depth hfree h, a3 (h b1)]
  · linarith [X.depth_lt_depth hfree h, b3 (h a1)]

/-- Near a point of a wall or floor below `-1` the surface is that wall and floor. -/
lemma eventually_mem_iff_lowPart {x : Fin D.numCrossings × Fin 4} {q : (ℝ × ℝ) × ℝ}
    (hx : q ∈ X.lowPart x) (hz : q.2 < -1) :
    ∀ᶠ r in 𝓝 q, r ∈ X.stateSurface ↔ r ∈ X.lowPart x := by
  have hoth : ∀ᶠ r in 𝓝 q, ∀ y, X.stateCircle y ≠ X.stateCircle x → r ∉ X.lowPart y := by
    refine eventually_all.2 fun y => ?_
    by_cases hy : X.stateCircle y = X.stateCircle x
    · exact Eventually.of_forall fun _ h => absurd hy h
    · filter_upwards [(X.isClosed_lowPart hfree y).isOpen_compl.mem_nhds
        fun h => hy (X.stateCircle_eq_of_mem_lowPart hfree h hx)] with r hr _ using hr
  filter_upwards [hoth, continuous_snd.continuousAt.eventually (eventually_lt_nhds hz)]
    with r hr hr1
  rw [X.mem_stateSurface_low_iff hr1]
  refine ⟨fun ⟨y, hy⟩ => ?_, fun h => ⟨x, h⟩⟩
  have e : X.stateCircle y = X.stateCircle x := by
    by_contra hne
    exact hr y hne hy
  simpa only [lowPart, stateFloor, X.depth_congr e, stateDisc, e] using hy

/-- The surface is flat at its points below `-1`. -/
lemma isFlatAt_low {q : (ℝ × ℝ) × ℝ} (hq : q ∈ X.stateSurface) (hz : q.2 < -1) :
    IsFlatAt X.stateSurface q := by
  obtain ⟨x, hx⟩ := (X.mem_stateSurface_low_iff hz).1 hq
  have hev := X.eventually_mem_iff_lowPart hfree hx hz
  set d := X.depth x
  by_cases hc : q.1 ∈ X.stateCircle x
  · obtain ⟨e, δ, -, hqe, -, -, -, hec, hed⟩ := X.exists_sideChart hfree hc
    have hcl : ∀ p ∈ e.source, p ∈ closure (X.stateDisc x) ↔ 0 ≤ (e p).1 := fun p hp => by
      rw [X.closure_stateDisc hfree, mem_union, hed p hp, hec p hp, le_iff_lt_or_eq]
      exact or_congr Iff.rfl eq_comm
    have hd : d ≤ q.2 := by
      rcases hx with ⟨-, hd⟩ | ⟨-, hd⟩
      exacts [hd, le_of_eq (Eq.symm hd)]
    let e₃ := e.prod (OpenPartialHomeomorph.refl ℝ)
    have hsrc : ∀ᶠ r in 𝓝 q, r.1 ∈ e.source :=
      continuous_fst.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hqe)
    rcases hd.lt_or_eq with hd | hd
    · refine isFlatAt_of_eventually e₃ (by simp [e₃, hqe]) ?_
      filter_upwards [hev, hsrc, continuous_snd.continuousAt.eventually (eventually_gt_nhds hd)]
        with r hr hre hrd
      rw [hr]
      show r ∈ X.lowPart x ↔ (e r.1).1 = 0
      rw [← hec _ hre]
      exact ⟨fun h => h.elim (fun h => h.1) fun h => absurd h.2 hrd.ne',
        fun h => Or.inl ⟨h, hrd.le⟩⟩
    · let T : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
        { toFun := fun r => ((r.1.1, r.2 - d), r.1.2)
          invFun := fun r => ((r.1.1, r.2), r.1.2 + d)
          left_inv := fun r => by simp
          right_inv := fun r => by simp
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      refine isFlatAt_of_eventually
        (e₃.transHomeomorph (T.trans (bend.prodCongr (Homeomorph.refl ℝ)))) (by simp [e₃, hqe]) ?_
      filter_upwards [hev, hsrc] with r hr hre
      rw [hr]
      show r ∈ X.lowPart x ↔ (bend ((e r.1).1, r.2 - d)).1 = 0
      rw [bend_fst_eq_zero_iff, sub_nonneg, sub_eq_zero, ← hec _ hre, ← hcl _ hre]
      simp only [lowPart, stateFloor, mem_union, mem_prod, mem_Ici, mem_singleton_iff]
      exact or_congr Iff.rfl and_comm
  · obtain ⟨hp, hd⟩ := hx.resolve_left fun h => hc h.1
    have hp' : q.1 ∈ X.stateDisc x := by
      rw [X.closure_stateDisc hfree] at hp
      exact hp.resolve_right hc
    let T : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
      heightFirst.trans (((Homeomorph.addRight (-d)).prodCongr (Homeomorph.refl ℝ)).prodCongr
        (Homeomorph.refl ℝ))
    refine isFlatAt_of_eventually T.toOpenPartialHomeomorph (mem_univ _) ?_
    filter_upwards [hev, continuous_fst.continuousAt.preimage_mem_nhds
      ((X.isOpen_stateDisc hfree x).mem_nhds hp')] with r hr (hrd : r.1 ∈ X.stateDisc x)
    rw [hr]
    show r ∈ X.lowPart x ↔ r.2 + -d = 0
    rw [add_neg_eq_zero]
    exact ⟨fun h => h.elim
      (fun h => absurd h.1 (disjoint_left.1 (X.disjoint_stateDisc_stateCircle hfree x) hrd))
      fun h => h.2, fun h => Or.inr ⟨subset_closure hrd, h⟩⟩

/-- The surface is flat at its points off the link. -/
theorem exists_flatChart {q : (ℝ × ℝ) × ℝ} (hq : q ∈ X.openStateSurface) :
    IsFlatAt X.stateSurface q := by
  obtain ⟨hq, hK⟩ := hq
  obtain ⟨p, z⟩ := q
  have hlink : ∀ i t, L.shadow i t = p → L.curve i t 2 ≠ z := fun i t h e =>
    hK (mem_iUnion.2 ⟨i, t, by
      ext l
      fin_cases l
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
      · exact e⟩)
  rcases le_or_gt z (-3 / 2) with hz | hz
  · exact X.isFlatAt_low hfree hq (by simp only; linarith)
  by_cases hsq : ∃ c, p ∈ X.square c '' (Ioo (-3) 3 ×ˢ Ioo (-3) 3)
  · obtain ⟨c, u, hu, rfl⟩ := hsq
    obtain ⟨f, hfs, hf⟩ := exists_planeHomeomorph (isOpen_Ioo.prod isOpen_Ioo)
      (X.continuous_square c).continuousOn
      ((X.injOn_chart c).mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
    have hu' : u ∈ outerSquare := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hu
    have hh : ∀ σ, X.depth (cornerSlot c σ) ≤ -2 := fun σ => X.depth_le _
    have hcs := (X.mem_stateSurface_square_iff hu (z := z) (by linarith)).1 hq
    have hup : ¬ (u.2 = 0 ∧ z = 1) := fun ⟨h, hz1⟩ => by
      obtain ⟨i, t, ht, e⟩ : ∃ i t, L.shadow i t = X.square c u ∧ L.curve i t 2 = 1 := by
        refine ⟨X.comp (c, true),
          X.time (c, true) + (D.sign c : ℝ) * (X.radius * u.1), ?_, ?_⟩
        · simp [LinkDiagram.Visits.scaledChart, Link.crossingChart, h]
        · have := X.height_visit c true ((D.sign c : ℝ) * (X.radius * u.1)) (by
            have hr := X.radius_pos
            rw [abs_mul, show |(D.sign c : ℝ)| = 1 by
              cases hc : D.isPositive c <;> simp [LinkDiagram.sign, hc], one_mul, abs_le]
            constructor <;> nlinarith [hu'.1.1, hu'.1.2])
          simpa using this
      exact hlink _ _ ht (e.trans hz1.symm)
    have hlo : ¬ (u.1 = 0 ∧ z = -1) := fun ⟨h, hz1⟩ => by
      obtain ⟨i, t, ht, e⟩ : ∃ i t, L.shadow i t = X.square c u ∧ L.curve i t 2 = -1 := by
        refine ⟨X.comp (c, false), X.time (c, false) + -(X.radius * u.2), ?_, ?_⟩
        · simp [LinkDiagram.Visits.scaledChart, Link.crossingChart, h, X.meets c]
        · have := X.height_visit c false (-(X.radius * u.2)) (by
            have hr := X.radius_pos
            rw [abs_neg, abs_le]; constructor <;> nlinarith [hu'.2.1, hu'.2.2])
          simpa using this
      exact hlink _ _ ht (e.trans hz1.symm)
    obtain ⟨g, hg, hgS⟩ := isFlatAt_cornerSurface hh hcs (by simp only; linarith) hup hlo
    let f₃ := f.symm.prod (OpenPartialHomeomorph.refl ℝ)
    have hfu : f.symm (X.square c u) = u := by
      rw [← hf]; exact f.left_inv (hfs.symm ▸ hu)
    have htgt : X.square c u ∈ f.target := hf ▸ f.map_source (hfs.symm ▸ hu)
    refine isFlatAt_of_eventually (f₃.trans g) ⟨by simp [f₃, htgt], by simp [f₃, hfu, hg]⟩ ?_
    have hcont : ContinuousAt (fun r : (ℝ × ℝ) × ℝ => (f.symm r.1, r.2)) (X.square c u, z) :=
      ((f.continuousAt_symm htgt).comp_of_eq (f := fun r : (ℝ × ℝ) × ℝ => r.1)
        continuous_fst.continuousAt rfl).prodMk continuous_snd.continuousAt
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (f.open_target.mem_nhds htgt),
      hcont.preimage_mem_nhds (by rw [hfu]; exact g.open_source.mem_nhds hg),
      continuous_snd.continuousAt.eventually (eventually_gt_nhds (show -2 < z by linarith))]
      with r (hr : r.1 ∈ f.target) hrg hr2
    show r ∈ X.stateSurface ↔ (g (f.symm r.1, r.2)).1.1 = 0
    rw [← hgS _ hrg, ← X.mem_stateSurface_square_iff (c := c) (hfs ▸ f.map_target hr) hr2,
      show X.square c (f.symm r.1) = r.1 by rw [← hf]; exact f.right_inv hr]
  · simp only [not_exists] at hsq
    have hp : ∀ c, p ∉ X.square c '' {u | |u.1| + |u.2| ≤ 1} := fun c ⟨u, hu, e⟩ =>
      hsq c ⟨u, ⟨⟨by linarith [abs_nonneg u.2, neg_abs_le u.1, hu.out],
        by linarith [abs_nonneg u.2, le_abs_self u.1, hu.out]⟩,
        by linarith [abs_nonneg u.1, neg_abs_le u.2, hu.out],
        by linarith [abs_nonneg u.1, le_abs_self u.2, hu.out]⟩, e⟩
    obtain ⟨i, t, rfl, hzt⟩ := (X.mem_stateSurface_far_iff hfree hp (z := z) (by linarith)).1 hq
    have hd : L.shadow i t ∉ X.diamonds := fun h => by
      obtain ⟨c, u, hu, e⟩ := mem_iUnion.1 h
      exact hp c ⟨u, show |u.1| + |u.2| ≤ 1 from le_of_lt hu, e⟩
    obtain ⟨e, δ, -, hqe, -, -, hec⟩ :=
      X.exists_lineChart hfree (Or.inl ⟨mem_iUnion.2 ⟨i, t, rfl⟩, hd⟩)
    refine isFlatAt_of_eventually (e.prod (OpenPartialHomeomorph.refl ℝ)) (by simp [hqe]) ?_
    -- above all strands over it
    let T : Set ((ℝ × ℝ) × ℝ) := ⋃ j, (fun w : ℝ × ℝ => (L.shadow j w.1, w.2)) ''
      (Icc 0 1 ×ˢ Icc (-3) 3 ∩ {w | L.curve j w.1 2 ≤ w.2})
    have hT : IsClosed T := (isCompact_iUnion fun j =>
      ((isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le
        (((contDiff_euclidean.1 (L.smooth j) 2).continuous).comp continuous_fst)
        continuous_snd)).image
        (((L.contDiff_shadow j).continuous.comp continuous_fst).prodMk continuous_snd)).isClosed
    have hqT : (L.shadow i t, z) ∉ T := fun h => by
      obtain ⟨j, ⟨s, z'⟩, ⟨-, hs⟩, e'⟩ := mem_iUnion.1 h
      simp only [Prod.mk.injEq] at e'
      obtain ⟨e', rfl⟩ := e'
      rw [mem_ofPred_eq, X.height_eq_of_notMem_diamonds hd e'] at hs
      exact hlink i t rfl (le_antisymm hs hzt)
    have hcl : IsClosed (⋃ c, X.square c '' {u : ℝ × ℝ | |u.1| + |u.2| ≤ 1}) :=
      (isCompact_iUnion fun c => ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
        (isClosed_le (by fun_prop) continuous_const)
        fun u (hu : |u.1| + |u.2| ≤ 1) => mem_outerSquare_of_norm_le hu).image
            (X.continuous_square c)).isClosed
    have hz1 : z < 2 := by linarith [(abs_le.1 (X.abs_height_le i t)).2]
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hqe),
      continuous_fst.continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds
        (by simpa using hp)), hT.isOpen_compl.mem_nhds hqT,
      continuous_snd.continuousAt.eventually (eventually_gt_nhds (show -2 < z by linarith)),
      continuous_snd.continuousAt.eventually (eventually_lt_nhds hz1)]
      with r (hre : r.1 ∈ e.source) hrd hrT hr2 hr3
    have hrd' : ∀ c, r.1 ∉ X.square c '' {u | |u.1| + |u.2| ≤ 1} := fun c hc =>
      hrd (mem_iUnion.2 ⟨c, hc⟩)
    show r ∈ X.stateSurface ↔ (e r.1).1 = 0
    rw [← hec _ hre, ← Prod.mk.eta (p := r), X.mem_stateSurface_far_iff hfree hrd' hr2]
    constructor
    · rintro ⟨j, s, hs, -⟩
      exact Or.inl ⟨mem_iUnion.2 ⟨j, s, hs⟩, fun h => by
        obtain ⟨c, u, hu, e'⟩ := mem_iUnion.1 h
        exact hrd' c ⟨u, show |u.1| + |u.2| ≤ 1 from le_of_lt hu, e'⟩⟩
    · rintro (⟨hs, -⟩ | hs)
      · obtain ⟨j, s, hs⟩ := mem_iUnion.1 hs
        refine ⟨j, s, hs, ?_⟩
        by_contra hlt
        refine hrT (mem_iUnion.2 ⟨j, (Int.fract s, r.2), ⟨⟨⟨Int.fract_nonneg s,
          (Int.fract_lt_one s).le⟩, by linarith, by linarith⟩, ?_⟩, ?_⟩)
        · show L.curve j (Int.fract s) 2 ≤ r.2
          rw [← L.curve_add_int j (Int.fract s) ⌊s⌋, Int.fract_add_floor]
          exact (not_le.1 hlt).le
        · simp only
          rw [← L.shadow_add_int j (Int.fract s) ⌊s⌋, Int.fract_add_floor, hs]
      · simp only [cuts, mem_iUnion] at hs
        obtain ⟨c, σ, u, ⟨-, hu⟩, e'⟩ := hs
        exact absurd ⟨u, hu, e'⟩ (hrd' c)

end Crossings

end Canon.StateSurface
