/-
Webs with windows at two walls.
-/
import Canon.Lemmas.Skein.SLnCut.PlugWeb

/-!
# Webs with windows at two walls

A web with windows at two half-boxes, apart and at different walls, stays a web with windows at
the second one when a tangle is plugged in at the first.  The web with both plugged in does not
depend on the order.

## Main definitions

* `Skein.WallTangle.IsDoubleBase`: the webs with windows at two walls.
* `Skein.WallTangle.IsDoubleBase.plugTwo`: the web with two tangles plugged in.

## Main results

* `Skein.WallTangle.IsDoubleBase.frames_plugTwo`, `vertices_plugTwo`, `states_plugTwo`.
* `Skein.WallTangle.IsDoubleBase.plugTwo_comm`: the order does not matter.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {n k k' m m' nC nE : ℕ}

/-- A web with windows at two half-boxes whose images are disjoint and at different walls, the
windows being at different ends. -/
structure IsDoubleBase (o : Manifold.Orientation I S) (ψ ψ' : EuclideanHalfSpace 2 → S)
    (f f' : ℝ → ℝ) (n : ℕ) (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (loc : Fin k → Fin nE × Bool) (loc' : Fin k' → Fin nE × Bool) (δ : Fin k → ℝ)
    (δ' : Fin k' → ℝ) (line : Fin k → ℝ) (line' : Fin k' → ℝ) : Prop where
  /-- The windows at the first half-box. -/
  fst : IsBase o ψ f n c e loc δ line
  /-- The windows at the second half-box. -/
  snd : IsBase o ψ' f' n c e loc' δ' line'
  /-- The windows are at different ends. -/
  loc_ne : ∀ i i', loc i ≠ loc' i'
  /-- The half-boxes are apart. -/
  box_ne : ∀ x ∈ box, ∀ y ∈ box,
    Prod.map ψ f (modelPoint x) ≠ Prod.map ψ' f' (modelPoint y)
  /-- The walls are different. -/
  wall_ne : connectedComponentIn (I.boundary S) (ψ 0) ≠ connectedComponentIn (I.boundary S) (ψ' 0)

namespace IsDoubleBase

variable {o : Manifold.Orientation I S} {ψ ψ' : EuclideanHalfSpace 2 → S} {f f' : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Fin nE → Bool → Fin n}
  {loc : Fin k → Fin nE × Bool} {loc' : Fin k' → Fin nE × Bool} {δ : Fin k → ℝ}
  {δ' : Fin k' → ℝ} {line : Fin k → ℝ} {line' : Fin k' → ℝ}
  {T : Data n k m} {T' : Data n k' m'}

omit [FiniteDimensional ℝ E] in
/-- The two half-boxes may be exchanged. -/
theorem symm (hD : IsDoubleBase o ψ ψ' f f' n c e loc loc' δ δ' line line') :
    IsDoubleBase o ψ' ψ f' f n c e loc' loc δ' δ line' line :=
  ⟨hD.snd, hD.fst, fun i i' h => hD.loc_ne i' i h.symm,
    fun x hx y hy h => hD.box_ne y hy x hx h.symm, hD.wall_ne.symm⟩

/-- The windows at the second half-box, in the drawing with a tangle plugged in at the first. -/
def plugLoc (m : ℕ) (loc' : Fin k' → Fin nE × Bool) (i : Fin k') : Fin (nE + m) × Bool :=
  (Fin.castAdd m (loc' i).1, (loc' i).2)

omit [FiniteDimensional ℝ E] in
/-- The pieces plugged in at the first half-box stay outside the windows at the second. -/
theorem isOuterTime_edgeTime (hD : IsDoubleBase o ψ ψ' f f' n c e loc loc' δ δ' line line')
    (a : Fin k ⊕ Fin m) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsOuterTime (plugLoc m loc') δ' (pieceEdge loc a) (pieceTime loc δ a τ) := by
  intro i b hl
  rcases a with l | a
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hl
    have h1' : (loc' i).1 = (loc l).1 := Fin.castAdd_injective _ _ h1
    have hb : b ≠ (loc l).2 := fun hb => hD.loc_ne l i (Prod.ext h1'.symm (h2.trans hb).symm)
    obtain ⟨-, hd⟩ := (mem_windowSet (b := (loc l).2) (by linarith [hD.fst.lt_half l])).1
      (edgeTime_mem (hD.fst.pos l) hτ)
    show 3 * δ' i / 4 ≤ depth b (edgeTime (loc l).2 (δ l) τ)
    revert hd hb
    generalize edgeTime (loc l).2 (δ l) τ = t
    cases b <;> cases (loc l).2 <;> simp [depth] <;> intro _ <;>
      linarith [hD.fst.lt_half l, hD.snd.lt_half i, hD.snd.pos i]
  · exact absurd (congrArg Prod.fst hl) (Fin.ne_of_lt
      (by simp [plugLoc, pieceEdge, Fin.lt_def]; omega))

/-- An old time is outside the windows at the second half-box before plugging iff after. -/
theorem isOuterTime_of_castAdd {j : Fin nE} {t : ℝ} :
    IsOuterTime (plugLoc m loc') δ' (Fin.castAdd m j) t ↔ IsOuterTime loc' δ' j t := by
  constructor
  · intro h i b hl
    exact h i b (by simp [plugLoc, hl])
  · intro h i b hl
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hl
    exact h i b (Prod.ext (Fin.castAdd_injective _ _ h1) h2)

/-- A tangle plugged in at the first half-box leaves the windows at the second. -/
theorem isBase_plug (hD : IsDoubleBase o ψ ψ' f f' n c e loc loc' δ δ' line line')
    (hT : IsTangle (fun i => (loc i).2) line T) :
    IsBase o ψ' f' n c (plugEdge ψ f e loc δ T) (plugLoc m loc') δ' line' where
  param := hD.fst.isWebParam_plug hT
  halfDisc := hD.snd.halfDisc
  height := hD.snd.height
  loc_injective i i' h := hD.snd.loc_injective (Prod.ext
    (Fin.castAdd_injective _ _ (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2)
  pos := hD.snd.pos
  lt_half := hD.snd.lt_half
  germ i t ht h3 h1 := by
    show plugEdge ψ f e loc δ T (Fin.castAdd m (loc' i).1) t = _
    have ho : IsOuterTime loc δ (loc' i).1 t := by
      intro l b hl
      have hb : b ≠ (loc' i).2 := fun hb => hD.loc_ne l i (hl.trans (hb ▸ rfl))
      revert hb h1
      show depth (loc' i).2 t ≤ δ' i → b ≠ (loc' i).2 → _
      cases b <;> cases (loc' i).2 <;> simp [depth] <;> intros <;>
        linarith [hD.fst.lt_half l, hD.fst.pos l, hD.snd.lt_half i]
    rw [IsBase.plugEdge_castAdd, hD.fst.windowEdge_of_outer hT ht ho]
    exact hD.snd.germ i t ht h3 h1
  edge_mem_box J t ht x hx he := by
    rcases hD.fst.plug_time_cases J ht with ⟨j, rfl, ho⟩ | ⟨a, τ, h, rfl, rfl⟩
    · rw [IsBase.plugEdge_castAdd, hD.fst.windowEdge_of_outer hT ht ho] at he
      obtain ⟨i, b, hl, hd⟩ := hD.snd.edge_mem_box j t ht x hx he
      exact ⟨i, b, by simp [plugLoc, hl], hd⟩
    · rw [hD.fst.plugEdge_pieceEdge a (IsBase.isCore_mem h)] at he
      exact absurd he (hD.box_ne _ (IsBase.pos_mem_box hT h) x hx)
  window_mem_box i := by
    obtain ⟨x, hx, h⟩ := hD.snd.window_mem_box i
    exact ⟨x, hx, (congrArg Bundle.TotalSpace.proj
      (hD.fst.endFrame_plug_outer hT fun l => hD.loc_ne l i)).trans h⟩
  circle_notMem_box := hD.snd.circle_notMem_box
  height_notMem x hx hbd hc := by
    rcases IsBase.plug_end_cases loc x with ⟨y, hy, rfl⟩ | ⟨z, hz, rfl⟩
    · rw [hD.fst.endFrame_plug_outer hT hy] at hbd hc ⊢
      exact hD.snd.height_notMem y (fun i hi => hx i (by simp [plugLoc, hi])) hbd hc
    · rw [hD.fst.endFrame_plug_inner hz] at hbd hc
      have h0 := (wallChart_mem_boundary_iff hD.fst.halfDisc
        (hT.zero_le _ (endTime_mem z.2))).1 hbd
      exact absurd ((connectedComponentIn_wallChart hD.fst.halfDisc h0).symm.trans hc) hD.wall_ne

/-- Outside the second windows the frames are those outside both and those of the tangle. -/
theorem outerFrames_plug (hD : IsDoubleBase o ψ ψ' f f' n c e loc loc' δ δ' line line')
    (hT : IsTangle (fun i => (loc i).2) line T) :
    outerFrames c (plugEdge ψ f e loc δ T) (plugLoc m loc') δ' =
      outerFrames c e (Fin.append loc loc') (Fin.append δ δ') ∪
        tangentPairMap (Prod.map ψ f) '' frames T := by
  have happ : ∀ j t, IsOuterTime (Fin.append loc loc') (Fin.append δ δ') j t ↔
      IsOuterTime loc δ j t ∧ IsOuterTime loc' δ' j t := fun j t =>
    ⟨fun h => ⟨fun i b hl => by simpa using h (Fin.castAdd k' i) b (by simpa using hl),
      fun i b hl => by simpa using h (Fin.natAdd k i) b (by simpa using hl)⟩,
      fun h i b hl => by
        induction i using Fin.addCases with
        | left i => simpa using h.1 i b (by simpa using hl)
        | right i => simpa using h.2 i b (by simpa using hl)⟩
  rw [hD.fst.image_frames hT, outerFrames, outerFrames, union_assoc]
  congr 1
  simp only [framedPoints_eq_iUnion]
  refine subset_antisymm (iUnion_subset fun J => iUnion₂_subset fun t ht => ?_)
    (union_subset (iUnion_subset fun j => iUnion₂_subset fun t ht => ?_)
      (iUnion_subset fun a => iUnion₂_subset fun τ hτ => ?_))
  · rcases hD.fst.plug_time_cases J ht.1 with ⟨j, rfl, ho⟩ | ⟨a, τ, h, rfl, rfl⟩
    · rw [hD.fst.framedPointsAt_plug_outer hT ht.1 ho]
      exact fun x hx => .inl (mem_iUnion.2 ⟨j, mem_iUnion₂.2
        ⟨t, ⟨ht.1, (happ j t).2 ⟨ho, isOuterTime_of_castAdd.1 ht.2⟩⟩, hx⟩⟩)
    · rw [hD.fst.framedPointsAt_plug_piece hT a (IsBase.isCore_mem h)]
      exact fun x hx => .inr (mem_iUnion.2 ⟨a, mem_iUnion₂.2 ⟨τ, IsBase.isCore_mem h, hx⟩⟩)
  · obtain ⟨ho, ho'⟩ := (happ j t).1 ht.2
    rw [← hD.fst.framedPointsAt_plug_outer hT ht.1 ho]
    exact fun x hx =>
      mem_iUnion.2 ⟨_, mem_iUnion₂.2 ⟨t, ⟨ht.1, isOuterTime_of_castAdd.2 ho'⟩, hx⟩⟩
  · rw [← hD.fst.framedPointsAt_plug_piece hT a hτ]
    exact fun x hx => mem_iUnion.2 ⟨_, mem_iUnion₂.2
      ⟨_, ⟨hD.fst.pieceTime_mem a hτ, hD.isOuterTime_edgeTime a hτ⟩, hx⟩⟩

/-- An end is none of the joint windows iff it is none of either family. -/
theorem append_ne_iff {y : Fin nE × Bool} :
    (∀ i, Fin.append loc loc' i ≠ y) ↔ (∀ i, loc i ≠ y) ∧ ∀ i, loc' i ≠ y :=
  ⟨fun h => ⟨fun i => by simpa using h (Fin.castAdd k' i),
    fun i => by simpa using h (Fin.natAdd k i)⟩, fun h i => by
    induction i using Fin.addCases with
    | left i => simpa using h.1 i
    | right i => simpa using h.2 i⟩

/-- An old end outside the windows stays outside them. -/
theorem plugLoc_ne_outer {y : Fin nE × Bool} (h : ∀ i, loc' i ≠ y) (i : Fin k') :
    plugLoc m loc' i ≠ (Fin.castAdd m y.1, y.2) := fun he =>
  h i (Prod.ext (Fin.castAdd_injective _ _ (Prod.ext_iff.1 he).1) (Prod.ext_iff.1 he).2)

omit [FiniteDimensional ℝ E] in
/-- An inner end of the tangle is no window at the second half-box. -/
theorem plugLoc_ne_inner (hD : IsDoubleBase o ψ ψ' f f' n c e loc loc' δ δ' line line')
    {z : (Fin k ⊕ Fin m) × Bool} (hz : InnerEnd (fun i => (loc i).2) z) (i : Fin k') :
    plugLoc m loc' i ≠ (pieceEdge loc z.1, z.2) := by
  obtain ⟨l | a, b⟩ := z
  · obtain rfl : b = (loc l).2 := hz
    exact fun he => hD.loc_ne l i (Prod.ext
      (Fin.castAdd_injective _ _ (Prod.ext_iff.1 he).1).symm (Prod.ext_iff.1 he).2.symm)
  · exact fun he => absurd (Prod.ext_iff.1 he).1
      (Fin.ne_of_lt (by simp [plugLoc, pieceEdge, Fin.lt_def]; omega))

/-- Outside the second windows the vertices are those outside both and those of the tangle. -/
theorem outerVertices_plug (hD : IsDoubleBase o ψ ψ' f f' n c e loc loc' δ δ' line line')
    (hT : IsTangle (fun i => (loc i).2) line T) :
    outerVertices (plugEdge ψ f e loc δ T) (plugLoc m loc') =
      outerVertices e (Fin.append loc loc') ∪
        Prod.map ψ f '' vertices (fun i => (loc i).2) T := by
  ext p
  constructor
  · rintro ⟨hp, x, hx, rfl⟩
    rcases IsBase.plug_end_cases loc x with ⟨y, hy, rfl⟩ | ⟨z, hz, rfl⟩
    · rw [hD.fst.endFrame_plug_outer hT hy] at hp ⊢
      exact .inl ⟨hp, y, append_ne_iff.2 ⟨hy, fun i hi => hx i (by simp [plugLoc, hi])⟩, rfl⟩
    · rw [hD.fst.endFrame_plug_inner hz] at hp ⊢
      exact .inr ⟨_, ⟨z, hz,
        (hD.fst.wallChart_interior_iff (hT.zero_le _ (endTime_mem z.2))).1 hp, rfl⟩, rfl⟩
  · rintro (⟨hp, y, hy, rfl⟩ | ⟨_, ⟨z, hz, hpos, rfl⟩, rfl⟩)
    · exact ⟨hp, _, plugLoc_ne_outer (append_ne_iff.1 hy).2,
        congrArg Bundle.TotalSpace.proj (hD.fst.endFrame_plug_outer hT (append_ne_iff.1 hy).1)⟩
    · exact ⟨(hD.fst.wallChart_interior_iff hpos.le).2 hpos, _, hD.plugLoc_ne_inner hz,
        congrArg Bundle.TotalSpace.proj (hD.fst.endFrame_plug_inner hz)⟩

/-- Outside the second windows the states are those outside both and those of the tangle. -/
theorem outerStates_plug (hD : IsDoubleBase o ψ ψ' f f' n c e loc loc' δ δ' line line')
    (hT : IsTangle (fun i => (loc i).2) line T) (l : Fin n) :
    outerStates (plugEdge ψ f e loc δ T) (plugState s loc T) (plugLoc m loc') l =
      outerStates e s (Fin.append loc loc') l ∪
        Prod.map ψ f '' states (fun i => (loc i).2) T l := by
  ext p
  constructor
  · rintro ⟨hp, x, hx, rfl, hs⟩
    rcases IsBase.plug_end_cases loc x with ⟨y, hy, rfl⟩ | ⟨z, hz, rfl⟩
    · rw [IsBase.plugState_outer hy] at hs
      rw [hD.fst.endFrame_plug_outer hT hy] at hp ⊢
      exact .inl ⟨hp, y, append_ne_iff.2 ⟨hy, fun i hi => hx i (by simp [plugLoc, hi])⟩, rfl, hs⟩
    · rw [hD.fst.plugState_inner hz] at hs
      rw [hD.fst.endFrame_plug_inner hz] at hp ⊢
      exact .inr ⟨_, ⟨z, hz,
        (wallChart_mem_boundary_iff hD.fst.halfDisc (hT.zero_le _ (endTime_mem z.2))).1 hp, rfl,
        hs⟩, rfl⟩
  · rintro (⟨hp, y, hy, rfl, hs⟩ | ⟨_, ⟨z, hz, h0, rfl, hs⟩, rfl⟩)
    · exact ⟨hp, _, plugLoc_ne_outer (append_ne_iff.1 hy).2,
        congrArg Bundle.TotalSpace.proj (hD.fst.endFrame_plug_outer hT (append_ne_iff.1 hy).1),
        (IsBase.plugState_outer (append_ne_iff.1 hy).1).trans hs⟩
    · exact ⟨(wallChart_mem_boundary_iff hD.fst.halfDisc h0.ge).2 h0, _,
        hD.plugLoc_ne_inner hz,
        congrArg Bundle.TotalSpace.proj (hD.fst.endFrame_plug_inner hz),
        (hD.fst.plugState_inner hz).trans hs⟩

/-- The web with the tangles `T`, `T'` plugged in at the two half-boxes. -/
def plugTwo (hD : IsDoubleBase o ψ ψ' f f' n c e loc loc' δ δ' line line')
    (s : Fin nE → Bool → Fin n) (hT : IsTangle (fun i => (loc i).2) line T)
    (hT' : IsTangle (fun i => (loc' i).2) line' T') : FramedWeb I S n :=
  (hD.isBase_plug hT).plug (plugState s loc T) hT'

/-- The oriented framed points of the web with two tangles plugged in. -/
theorem frames_plugTwo (hD : IsDoubleBase o ψ ψ' f f' n c e loc loc' δ δ' line line')
    (hT : IsTangle (fun i => (loc i).2) line T) (hT' : IsTangle (fun i => (loc' i).2) line' T') :
    (hD.plugTwo s hT hT').frames = outerFrames c e (Fin.append loc loc') (Fin.append δ δ') ∪
      tangentPairMap (Prod.map ψ f) '' frames T ∪
        tangentPairMap (Prod.map ψ' f') '' frames T' := by
  show webFrames c _ = _
  rw [(hD.isBase_plug hT).webFrames_plug hT', hD.outerFrames_plug hT]

/-- The vertices of the web with two tangles plugged in. -/
theorem vertices_plugTwo (hD : IsDoubleBase o ψ ψ' f f' n c e loc loc' δ δ' line line')
    (hT : IsTangle (fun i => (loc i).2) line T) (hT' : IsTangle (fun i => (loc' i).2) line' T') :
    (hD.plugTwo s hT hT').vertices = outerVertices e (Fin.append loc loc') ∪
      Prod.map ψ f '' vertices (fun i => (loc i).2) T ∪
        Prod.map ψ' f' '' vertices (fun i => (loc' i).2) T' := by
  show webVertices _ = _
  rw [(hD.isBase_plug hT).webVertices_plug hT', hD.outerVertices_plug hT]
  rfl

/-- The end points with each state of the web with two tangles plugged in. -/
theorem states_plugTwo (hD : IsDoubleBase o ψ ψ' f f' n c e loc loc' δ δ' line line')
    (hT : IsTangle (fun i => (loc i).2) line T) (hT' : IsTangle (fun i => (loc' i).2) line' T')
    (l : Fin n) :
    (hD.plugTwo s hT hT').states l = outerStates e s (Fin.append loc loc') l ∪
      Prod.map ψ f '' states (fun i => (loc i).2) T l ∪
        Prod.map ψ' f' '' states (fun i => (loc' i).2) T' l := by
  show webStates _ _ l = _
  rw [(hD.isBase_plug hT).webStates_plug hT', hD.outerStates_plug hT]
  rfl

/-- The order in which the two tangles are plugged in does not matter. -/
theorem plugTwo_comm (hD : IsDoubleBase o ψ ψ' f f' n c e loc loc' δ δ' line line')
    (hT : IsTangle (fun i => (loc i).2) line T) (hT' : IsTangle (fun i => (loc' i).2) line' T') :
    hD.plugTwo s hT hT' = hD.symm.plugTwo s hT' hT := by
  have hout : ∀ y : Fin nE × Bool, (∀ i, Fin.append loc' loc i ≠ y) ↔
      ∀ i, Fin.append loc loc' i ≠ y :=
    fun y => append_ne_iff.trans (and_comm.trans append_ne_iff.symm)
  have htime : ∀ j t, IsOuterTime (Fin.append loc' loc) (Fin.append δ' δ) j t ↔
      IsOuterTime (Fin.append loc loc') (Fin.append δ δ') j t := by
    intro j t
    constructor <;> intro h i b hl <;> induction i using Fin.addCases with
    | left i => simpa using h (Fin.natAdd _ i) b (by simpa using hl)
    | right i => simpa using h (Fin.castAdd _ i) b (by simpa using hl)
  have h1 : outerFrames c e (Fin.append loc' loc) (Fin.append δ' δ) =
      outerFrames c e (Fin.append loc loc') (Fin.append δ δ') := by
    simp only [outerFrames, htime]
  have h2 : outerVertices e (Fin.append loc' loc) = outerVertices e (Fin.append loc loc') := by
    simp only [outerVertices, hout]
  have h3 : ∀ l, outerStates e s (Fin.append loc' loc) l =
      outerStates e s (Fin.append loc loc') l := fun l => by
    simp only [outerStates, hout]
  refine FramedWeb.ext ?_ ?_ (funext fun l => ?_)
  · rw [frames_plugTwo, frames_plugTwo, h1, union_right_comm]
  · rw [vertices_plugTwo, vertices_plugTwo, h2, union_right_comm]
  · rw [states_plugTwo, states_plugTwo, h3 l, union_right_comm]

end IsDoubleBase

end WallTangle

end Skein
