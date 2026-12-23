import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.NearbyMotion
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.StableColumn
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.ColumnCut
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CutSupport

/-!
# The cuts of a resting column cut the nearby ones

A pair of cuts of a column that rests outside its disc is, with another motion, one of the column
of every surface got by a small shift that has the same slices at the two times.

## Main definitions

* `LinkCobordism.ColumnCut.withMotion`: a pair of cuts with another motion that agrees on it.

## Main results

* `LinkCobordism.ColumnCut.exists_rigid`, `LinkCobordism.ColumnCut.motion_rigid`;
* `LinkCobordism.ColumnCut.exists_nearby_motion`.
-/

noncomputable section

open Set Filter Function
open scoped Topology

namespace Canon

namespace LinkCobordism.ColumnCut

variable {L₀ L₁ K₀ K₁ L L' : Link} {T : LinkCobordism L₀ L₁} {centre : ℝ × ℝ} {radius a b : ℝ}
  {D D' : LinkDiagram} {V : D.Drawing L} {V' : D'.Drawing L'}

/-- A pair of cuts with the motion replaced by one that moves its crossings, ends and circles
alike, of the same surface or another. -/
def withMotion {S : LinkCobordism K₀ K₁} (K : T.ColumnCut centre radius a b V V')
    (M : S.ColumnMotion centre radius (0, 0) K.largeRadius a b)
    (hplane : ∀ x, M.planeMap (K.outside x) = K.motion.planeMap (K.outside x))
    (hspace : ∀ i j, M.spaceMap (K.hole i j).1 = K.motion.spaceMap (K.hole i j).1)
    (hcircle : ∀ j, M.spaceMap '' K.circle j = K.motion.spaceMap '' K.circle j) :
    S.ColumnCut centre radius a b V V' :=
  have hR : (PictureRegion.ofDisc (0, 0) K.largeRadius centre radius K.outside).map M.planeMap =
      (PictureRegion.ofDisc (0, 0) K.largeRadius centre radius K.outside).map
        K.motion.planeMap := by
    simp only [PictureRegion.map, Prod.mk.injEq, true_and]
    funext i
    induction i using Fin.addCases with
    | left x => simp [PictureRegion.ofDisc, PictureHole.map]
    | right x => simp [PictureRegion.ofDisc, PictureHole.map, hplane]
  have he : (fun i j => Prod.map M.spaceMap id (K.hole i j)) =
      fun i j => Prod.map K.motion.spaceMap id (K.hole i j) :=
    funext₂ fun i j => Prod.ext (hspace i j) rfl
  have hC : (fun j => M.spaceMap '' K.circle j) = fun j => K.motion.spaceMap '' K.circle j :=
    funext hcircle
  { largeRadius := K.largeRadius
    motion := M
    numOutside := K.numOutside
    outside := K.outside
    numEnds := K.numEnds
    code := K.code
    hole := K.hole
    circle := K.circle
    isPiece := K.isPiece
    isPiece' := by rw [hR, he, hC]; exact K.isPiece'
    tangle := K.tangle
    point := K.point
    ends := K.ends
    innerCircle := K.innerCircle
    tangle' := K.tangle'
    point' := K.point'
    ends' := K.ends'
    innerCircle' := K.innerCircle'
    isPlanar := K.isPlanar
    isPlanar' := K.isPlanar'
    tangle_outside := K.tangle_outside
    isFilling := K.isFilling
    isFilling' := fun i => by
      have h := K.isFilling' i
      rw [show ((PictureRegion.ofDisc (0, 0) K.largeRadius centre radius K.outside).hole i).map
          M.planeMap = ((PictureRegion.ofDisc (0, 0) K.largeRadius centre radius
            K.outside).hole i).map K.motion.planeMap from
        congrFun (congrArg PictureRegion.hole hR) i, congrFun he i]
      exact h
    cut := K.cut
    cut' := K.cut'
    crossingPoint_cut := K.crossingPoint_cut
    crossingPoint_cut' := K.crossingPoint_cut'
    circleSet_cut := K.circleSet_cut
    circleSet_cut' := fun z => by rw [he, hC]; exact K.circleSet_cut' z }

/-- Over a resting column every motion of a nearby surface with the same slices at the two times
fixes the crossings and ends outside and keeps each circle there. -/
theorem exists_rigid (K : T.ColumnCut centre radius a b V V')
    (hcol : T.IsColumn centre radius a b)
    (hrest : ∀ t ∈ Icc a b, ∀ x, (x 0, x 1) ∉ openRoundDisc centre radius →
      ((x, t) ∈ T.carrier ↔ x ∈ L.image)) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier →
      (∀ t ∈ ({a, b} : Set ℝ), ∀ z, (z, t) ∈ S.carrier ↔ (z, t) ∈ T.carrier) →
        ∀ M : S.ColumnMotion centre radius (0, 0) K.largeRadius a b,
          (∀ x, M.planeMap (K.outside x) = K.outside x) ∧
            (∀ i j, M.spaceMap (K.hole i j).1 = (K.hole i j).1) ∧
            ∀ j, M.spaceMap '' K.circle j = K.circle j := by
  have hab := hcol.lt.le
  obtain ⟨hproper, hlist, -, -, -, -, -, -, hrange⟩ := K.isPiece
  set R := PictureRegion.ofDisc (0, 0) K.largeRadius centre radius K.outside
  have hdiscHole : R.hole (Fin.castAdd K.numOutside 0) = .disc centre radius := by
    simp [R, PictureRegion.ofDisc]
  have hcrossHole : ∀ x, R.hole (Fin.natAdd 1 x) = .crossing (K.outside x) := fun x => by
    simp [R, PictureRegion.ofDisc]
  have hout := fun x (h : K.outside x ∈ openRoundDisc centre radius) =>
    K.outside_notMem x (le_of_lt (α := ℝ) h)
  have hfin : {z ∈ L.image |
      (z 0 - centre.1) ^ 2 + (z 1 - centre.2) ^ 2 = radius ^ 2}.Finite := by
    have h := hlist (Fin.castAdd K.numOutside 0)
    rw [hdiscHole] at h
    refine (finite_range fun j => (K.hole (Fin.castAdd K.numOutside 0) j).1).subset ?_
    rintro z ⟨hz, hzr⟩
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨j, hj⟩ := h.2.1 i s hzr
    exact ⟨j, hj⟩
  -- what stays under every motion of a nearby surface
  have hplane : ∀ x, ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier →
      (∀ t ∈ ({a, b} : Set ℝ), ∀ z, (z, t) ∈ S.carrier ↔ (z, t) ∈ T.carrier) →
      ∀ M : S.ColumnMotion centre radius (0, 0) K.largeRadius a b,
        M.planeMap (K.outside x) = K.outside x := fun x => by
    have h := hlist (Fin.natAdd 1 x)
    rw [hcrossHole] at h
    obtain ⟨-, u, v, -, hu, hv, hlt, -⟩ := h
    obtain ⟨ε, hε, hM⟩ := exists_planeMap_eq_of_resting hcol hrest V
      (mem_iUnion.2 ⟨u.1, u.2, rfl⟩) (mem_iUnion.2 ⟨v.1, v.2, rfl⟩)
      (fun e => hlt.ne' (congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) e)) (hu.trans hv.symm)
      (show L.shadow u.1 u.2 ∉ openRoundDisc centre radius from hu.symm ▸ hout x)
      (univ_mem (f := 𝓝 _))
    exact ⟨ε, hε, fun w hw S hS hends M => hu ▸ (hM w hw S hS hends M).1⟩
  have hspace : ∀ p : Σ i, Fin (K.numEnds i), ∃ ε > 0, ∀ w, IsSmallShift ε w →
      ∀ S : LinkCobordism L₀ L₁, S.carrier = (fun q => q + w q) '' T.carrier →
      (∀ t ∈ ({a, b} : Set ℝ), ∀ z, (z, t) ∈ S.carrier ↔ (z, t) ∈ T.carrier) →
      ∀ M : S.ColumnMotion centre radius (0, 0) K.largeRadius a b,
        M.spaceMap (K.hole p.1 p.2).1 = (K.hole p.1 p.2).1 := fun ⟨i, j⟩ => by
    have h := hlist i
    induction i using Fin.addCases with
    | left z =>
      obtain rfl : z = 0 := Subsingleton.elim _ _
      rw [hdiscHole] at h
      obtain ⟨k, s, hks, -⟩ := h.1 j
      obtain ⟨ε, hε, hM⟩ := exists_spaceMap_eq_of_rim hab hrest hfin
        (x := (K.hole (Fin.castAdd K.numOutside 0) j).1) (hks ▸ mem_iUnion.2 ⟨k, s, rfl⟩)
        (h.sq_add_sq j)
      exact ⟨ε, hε, fun w hw S hS hends M => hM w hw S hS hends M⟩
    | right x =>
      rw [hcrossHole] at h
      obtain ⟨hk, u, v, pos, hu, hv, hlt, -, -, -, heq⟩ := h
      have hne : L.curve u.1 u.2 ≠ L.curve v.1 v.2 :=
        fun e => hlt.ne' (congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) e)
      obtain ⟨ε, hε, hM⟩ := exists_spaceMap_eq_of_crossing hcol hrest V
        (mem_iUnion.2 ⟨u.1, u.2, rfl⟩) (mem_iUnion.2 ⟨v.1, v.2, rfl⟩) hne (hu.trans hv.symm)
        (show L.shadow u.1 u.2 ∉ openRoundDisc centre radius from hu.symm ▸ hout x)
      obtain ⟨ε', hε', hM'⟩ := exists_spaceMap_eq_of_crossing hcol hrest V
        (mem_iUnion.2 ⟨v.1, v.2, rfl⟩) (mem_iUnion.2 ⟨u.1, u.2, rfl⟩) hne.symm (hv.trans hu.symm)
        (show L.shadow v.1 v.2 ∉ openRoundDisc centre radius from hv.symm ▸ hout x)
      refine ⟨min ε ε', lt_min hε hε', fun w hw S hS hends M => ?_⟩
      have h₁ := hM w (hw.mono (min_le_left _ _)) S hS hends M
      have h₂ := hM' w (hw.mono (min_le_right _ _)) S hS hends M
      rw [heq j]
      generalize Fin.cast hk j = n
      fin_cases n <;> simp [h₁, h₂]
  have hcirc : ∀ j, ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier →
      (∀ t ∈ ({a, b} : Set ℝ), ∀ z, (z, t) ∈ S.carrier ↔ (z, t) ∈ T.carrier) →
      ∀ M : S.ColumnMotion centre radius (0, 0) K.largeRadius a b,
        M.spaceMap '' K.circle j = K.circle j := fun j => by
    obtain ⟨i, hi, hint⟩ := (hrange ▸ mem_range_self j : K.circle j ∈ _)
    have hclosed : ∀ k, IsCompact (range (L.curve k)) := fun k => by
      rw [← (L.periodic k).image_Icc one_pos 0]
      exact isCompact_Icc.image (L.smooth k).continuous
    have hO : IsClosed (openRoundDisc centre radius)ᶜ :=
      (isOpen_lt (by fun_prop) continuous_const).isClosed_compl
    have hrestC : IsClosed ((L.image ∩ cylinderOver (openRoundDisc centre radius)ᶜ) \
        range (L.curve i)) := by
      have e : L.image \ range (L.curve i) = ⋃ k ∈ {k | k ≠ i}, range (L.curve k) := by
        ext z
        constructor
        · rintro ⟨hz, hzi⟩
          obtain ⟨k, hk⟩ := mem_iUnion.1 hz
          exact mem_biUnion (fun e : k = i => hzi (e ▸ hk)) hk
        · intro hz
          obtain ⟨k, hk, s, rfl⟩ := mem_iUnion₂.1 hz
          exact ⟨mem_iUnion.2 ⟨k, s, rfl⟩, fun ⟨t, ht⟩ => hk (L.eq_imp i k t s ht).1.symm⟩
      rw [inter_sdiff_right_comm, e]
      exact ((toFinite _).isClosed_biUnion fun k _ => (hclosed k).isClosed).inter
        (hO.preimage (by fun_prop))
    obtain ⟨ε, hε, hM⟩ := exists_spaceMap_image_eq hab hrest (hclosed i) (by
      rintro _ ⟨s, rfl⟩
      exact ⟨mem_iUnion.2 ⟨i, s, rfl⟩, fun h => (hint s).2 (mem_iUnion.2
        ⟨Fin.castAdd K.numOutside 0, by rw [hdiscHole]; exact le_of_lt (α := ℝ) h⟩)⟩) hrestC
    exact ⟨ε, hε, fun w hw S hS hends M => by rw [hi]; exact hM w hw S hS hends M⟩
  choose εp hεp hp using hplane
  choose εs hεs hs using hspace
  choose εc hεc hc using hcirc
  have h : ∀ᶠ e in 𝓝[>] (0 : ℝ), (∀ x, e ≤ εp x) ∧ (∀ p, e ≤ εs p) ∧ ∀ j, e ≤ εc j :=
    (eventually_all.2 fun x =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hεp x))).and
      ((eventually_all.2 fun p =>
        eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hεs p))).and
        (eventually_all.2 fun j =>
          eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hεc j))))
  obtain ⟨ε, ⟨hlep, hles, hlec⟩, hε⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨ε, hε, fun w hw S hS hends M => ⟨fun x => hp x w (hw.mono (hlep x)) S hS hends M,
    fun i j => hs ⟨i, j⟩ w (hw.mono (hles _)) S hS hends M,
    fun j => hc j w (hw.mono (hlec j)) S hS hends M⟩⟩

/-- The motion of a resting column fixes the crossings and ends outside and keeps each circle
there. -/
theorem motion_rigid (K : T.ColumnCut centre radius a b V V')
    (hcol : T.IsColumn centre radius a b)
    (hrest : ∀ t ∈ Icc a b, ∀ x, (x 0, x 1) ∉ openRoundDisc centre radius →
      ((x, t) ∈ T.carrier ↔ x ∈ L.image)) :
    (∀ x, K.motion.planeMap (K.outside x) = K.outside x) ∧
      (∀ i j, K.motion.spaceMap (K.hole i j).1 = (K.hole i j).1) ∧
      ∀ j, K.motion.spaceMap '' K.circle j = K.circle j :=
  let ⟨_, hε, h⟩ := K.exists_rigid hcol hrest
  h _ (isSmallShift_zero hε.le) T (by simp) (fun _ _ _ => Iff.rfl) K.motion

/-- Outside the disc a pair of cuts of a resting column has rigid points only, so that nearby
surfaces with the same slices at the two times have motions that agree with it there. -/
theorem exists_nearby_motion (K : T.ColumnCut centre radius a b V V')
    (hcol : T.IsColumn centre radius a b)
    (hrest : ∀ t ∈ Icc a b, ∀ x, (x 0, x 1) ∉ openRoundDisc centre radius →
      ((x, t) ∈ T.carrier ↔ x ∈ L.image)) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier →
      (∀ t ∈ ({a, b} : Set ℝ), ∀ z, (z, t) ∈ S.carrier ↔ (z, t) ∈ T.carrier) →
        S.IsColumn centre radius a b ∧
          ∃ M : S.ColumnMotion centre radius (0, 0) K.largeRadius a b,
            (∀ x, M.planeMap (K.outside x) = K.motion.planeMap (K.outside x)) ∧
            (∀ i j, M.spaceMap (K.hole i j).1 = K.motion.spaceMap (K.hole i j).1) ∧
            ∀ j, M.spaceMap '' K.circle j = K.motion.spaceMap '' K.circle j := by
  have hab := hcol.lt.le
  obtain ⟨hproper, -⟩ := K.isPiece
  have hbig : ∀ p ∈ T.carrier, p.2 ∈ Icc a b →
      shadowPoint p ∈ openRoundDisc (0, 0) K.largeRadius := fun p hp hpt => by
    by_cases hin : shadowPoint p ∈ openRoundDisc centre radius
    · have h := hproper.subset (Fin.castAdd K.numOutside 0)
      simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, Fin.append_left] at h
      exact h (le_of_lt (α := ℝ) hin)
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 ((hrest p.2 hpt p.1 hin).1 hp)
      rw [show shadowPoint p = L.shadow i s from congrArg (fun x => (x 0, x 1)) hs.symm]
      exact V.shadow_mem_of_cut K.isPiece K.isFilling K.cut K.crossingPoint_cut K.circleSet_cut i s
  obtain ⟨ε₂, hε₂, hrigid⟩ := K.exists_rigid hcol hrest
  obtain ⟨hp, hs, hc⟩ := K.motion_rigid hcol hrest
  obtain ⟨ε₀, hε₀, hS₀⟩ := hcol.exists_stable
  obtain ⟨ε₁, hε₁, hbig'⟩ := T.exists_size_forall
    (A := {p | shadowPoint p ∉ openRoundDisc (0, 0) K.largeRadius ∧ p.2 ∈ Icc a b})
    ((((isOpen_lt (by fun_prop) continuous_const :
        IsOpen (openRoundDisc (0, 0) K.largeRadius)).isClosed_compl.preimage
      (by unfold shadowPoint; fun_prop))).inter (isClosed_Icc.preimage continuous_snd))
    (P := fun _ _ => False) fun δ w x p _ _ hx hxp hp =>
      absurd (hbig p (T.isCompact.isClosed.mem_of_tendsto hxp (Eventually.of_forall hx)) hp.2) hp.1
  refine ⟨min ε₂ (min ε₀ ε₁), lt_min hε₂ (lt_min hε₀ hε₁), fun w hw S hS hends => ?_⟩
  have hw₀ := hw.mono ((min_le_right _ _).trans (min_le_left _ _))
  have hw₁ := hw.mono ((min_le_right _ _).trans (min_le_right _ _))
  have hScol := hS₀ w hw₀ S hS
  obtain ⟨M⟩ := hScol.exists_motion (c₀ := (0, 0)) (ρ := K.largeRadius) (fun p hp hpt => by
    by_contra hout'
    rw [hS] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact hbig' w hw₁ x hx ⟨x + w x, ⟨hout', hpt⟩, by simpa using hε₁.le⟩) (by
    have h := hproper.subset (Fin.castAdd K.numOutside 0)
    simpa [PictureRegion.ofDisc, PictureHole.carrier] using h)
  obtain ⟨hp', hs', hc'⟩ := hrigid w (hw.mono (min_le_left _ _)) S hS hends M
  exact ⟨hScol, M, fun x => (hp' x).trans (hp x).symm, fun i j => (hs' i j).trans (hs i j).symm,
    fun j => (hc' j).trans (hc j).symm⟩

end LinkCobordism.ColumnCut

end Canon
