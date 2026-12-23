import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.RimMotion
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CoarseOuterPicture
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.ListedRegrouping
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.ApartColumnMap

/-!
# Pictures along two columns apart from a disc

Two surfaces that agree outside a disc have common outer pictures there. Over the time of a column
apart from it they have a coarse picture with the disc of the column as a hole, carried to the
last time, and a picture with crossings for holes there. The cuts along the fine and the coarse
pictures are regrouped, and the maps of the two columns are pure at the hole of the column.

## Main definitions

* `LinkHomology.KhovanovRozansky.DiscCut.InducedAt`;
* `OuterPicture.ApartPictures`.

## Main results

* `OuterPicture.ListedSection.nonempty_apartPictures`.
-/

noncomputable section

open Set

namespace Canon

open LinkHomology.KhovanovRozansky

namespace LinkHomology.KhovanovRozansky.DiscCut

variable {N : ℕ} {k : Fin (1 + N) → ℕ} {A : ArcCode k 0} {D D' : LinkDiagram}

/-- The two cuts differ at the hole `x` only, with a generator there, and a pure chain map there
that is not null induces `χ`. -/
def InducedAt (m : ℕ) (d : ℤ) (C : DiscCut A D) (C' : DiscCut A D') (x : Fin (1 + N))
    (χ : GradedMap m D D') : Prop :=
  ∃ hsh : C.SharesPiecesOff C' x, HasGenerator m (C.tangle x) (C'.tangle x) d ∧
    resolutionParity D' - resolutionParity D =
      (d : ZMod 2) + (C.tangle x).numCrossings + (C'.tangle x).numCrossings ∧
    ∃ g, (holeReplacement hsh).IsChainMap m (resolutionParity D' - resolutionParity D)
        ((1 - m) * d) g ∧
      ¬ (holeReplacement hsh).IsNullHomotopic m (resolutionParity D' - resolutionParity D)
        ((1 - m) * d) g ∧
      (holeTangle hsh).source.IsPure (holeTangle hsh).target g ∧
      (holeReplacement hsh).Induces m ((1 - m) * d) g χ

end LinkHomology.KhovanovRozansky.DiscCut

/-- Equal fillings have their crossings and circles at the same places. -/
private theorem Link.HoleFilling.point_circle_eq {L : Link} {H : PictureHole} {k : ℕ}
    {e : Fin k → PictureEnd} {F F' : L.HoleFilling H e} (h : F' = F) :
    (∀ x, F'.point (Fin.cast (by rw [h]) x) = F.point x) ∧
      ∀ q, F'.circle (Fin.cast (by rw [h]) q) = F.circle q := by
  subst h
  exact ⟨fun _ => rfl, fun _ => rfl⟩

namespace OuterPicture

variable {L₀ L₁ K₀ K₁ : Link} {T : LinkCobordism L₀ L₁} {T' : LinkCobordism K₀ K₁}
  {c x : ℝ × ℝ} {r r' ρ s t : ℝ} {X X' Y Y' : DrawnDiagram} {n m : ℕ} {d d' : ℤ}
  {P : OuterPicture n} {l : P.Listing}

/-- The pictures of two columns apart from a disc for a pair of sections at the first time: a
coarse picture carried to the last time and a fine one there, the sections along them with the
codes over the disc kept, and the two maps of the columns pure at one hole. -/
structure ApartPictures (T : LinkCobordism L₀ L₁) (T' : LinkCobordism K₀ K₁) (s t : ℝ)
    (S : P.ListedSection l c r ρ X) (S' : P.ListedSection l c r ρ X') (d d' : ℤ)
    (χ : GradedMap m X.diagram Y.diagram) (χ' : GradedMap m X'.diagram Y'.diagram) where
  /-- The coarse picture at the first time. -/
  coarse : OuterPicture n
  /-- Its hole over the disc of the columns. -/
  hole : Fin coarse.numHoles
  /-- Its listing. -/
  listing : coarse.Listing
  /-- The plane is moved by this map. -/
  planeMap : ℝ × ℝ → ℝ × ℝ
  /-- Space is moved by this map. -/
  spaceMap : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  /-- The fillings at the last time. -/
  fillings : ∀ i, Y.link.HoleFilling ((coarse.moved planeMap spaceMap).place i)
    ((coarse.moved planeMap spaceMap).ends i)
  /-- The fine picture at the last time. -/
  fine : OuterPicture n
  fine_crossing : ∀ i, ∃ Q, fine.place i = .crossing Q
  /-- Its listing. -/
  fineListing : fine.Listing
  /-- The section of the first surface at the first time. -/
  first : coarse.ListedSection listing c r ρ X
  /-- That of the second. -/
  first' : coarse.ListedSection listing c r ρ X'
  /-- The coarse section of the first surface at the last time. -/
  last : ((coarse.moved planeMap spaceMap).withFillings fillings).ListedSection
    ⟨listing.code, listing.reindexing⟩ c r ρ Y
  /-- That of the second. -/
  last' : ((coarse.moved planeMap spaceMap).withFillings fillings).ListedSection
    ⟨listing.code, listing.reindexing⟩ c r ρ Y'
  /-- The fine section of the first surface at the last time. -/
  fineLast : fine.ListedSection fineListing c r ρ Y
  /-- That of the second. -/
  fineLast' : fine.ListedSection fineListing c r ρ Y'
  first_code : first.filling.code = S.filling.code
  first_code' : first'.filling.code = S'.filling.code
  last_code : last.filling.code = S.filling.code
  last_code' : last'.filling.code = S'.filling.code
  fineLast_code : fineLast.filling.code = S.filling.code
  fineLast_code' : fineLast'.filling.code = S'.filling.code
  isRimMotion : T.IsRimMotion c r s t P.rim fine.rim
  isRimMotion' : T'.IsRimMotion c r s t P.rim fine.rim
  /-- The gathering of the crossings at the first time. -/
  grouping : Grouping P coarse
  /-- Its reindexing. -/
  reindexing : ArcCode.Reindexing (k := Fin.cons n P.size) grouping.flatten
    (coarse.code.comp grouping.allCodes) P.code
  isDirected : ∀ i, (grouping.code i).IsDirected
    (fun j => (P.tangle (grouping.incl i j)).isInward) (coarse.tangle i).isInward
  isRegrouped : grouping.IsRegrouped reindexing l listing S.discCut first.discCut
  isRegrouped' : grouping.IsRegrouped reindexing l listing S'.discCut first'.discCut
  /-- The gathering of the crossings at the last time. -/
  lastGrouping : Grouping fine ((coarse.moved planeMap spaceMap).withFillings fillings)
  /-- Its reindexing. -/
  lastReindexing : ArcCode.Reindexing (k := Fin.cons n fine.size) lastGrouping.flatten
    (((coarse.moved planeMap spaceMap).withFillings fillings).code.comp lastGrouping.allCodes)
    fine.code
  lastIsDirected : ∀ i, (lastGrouping.code i).IsDirected
    (fun j => (fine.tangle (lastGrouping.incl i j)).isInward) (fillings i).code.isInward
  lastIsRegrouped : lastGrouping.IsRegrouped lastReindexing fineListing
    ⟨listing.code, listing.reindexing⟩ fineLast.discCut last.discCut
  lastIsRegrouped' : lastGrouping.IsRegrouped lastReindexing fineListing
    ⟨listing.code, listing.reindexing⟩ fineLast'.discCut last'.discCut
  inducedAt : DiscCut.InducedAt m d first.discCut last.discCut (Fin.natAdd 1 hole) χ
  inducedAt' : DiscCut.InducedAt m d' first'.discCut last'.discCut (Fin.natAdd 1 hole) χ'

/-- **Two columns apart from a disc have common pictures** for every pair of sections of a picture
with crossings for holes at the first time. -/
theorem ListedSection.nonempty_apartPictures (S : P.ListedSection l c r ρ X)
    (S' : P.ListedSection l c r ρ X') (hcrP : ∀ i, ∃ Q, P.place i = .crossing Q)
    (hr : 0 < r) (hag : LinkCobordism.AgreeOff T T' c r (Icc s t))
    (hdisj : Disjoint (roundDisc x r') (roundDisc c r))
    (hcol : T.IsColumn x r' s t) (hcol' : T'.IsColumn x r' s t)
    (hX : T.IsSliceAt s X.link) (hY : T.IsSliceAt t Y.link)
    (hX' : T'.IsSliceAt s X'.link) (hY' : T'.IsSliceAt t Y'.link)
    (hbig : ∀ p ∈ T.carrier, shadowPoint p ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ)
    (hbig' : ∀ p ∈ T'.carrier, shadowPoint p ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ)
    (hsubB : roundDisc x r' ⊆ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ)
    (M : T.ColumnMotion x r' (0, 0) ρ s t)
    (hkeep : (∀ u y, (M.planeFlow u y).1 ∈ openRoundDisc c r ↔ y.1 ∈ openRoundDisc c r) ∧
      (∀ u y, (M.planeFlow u y).1 ∈ roundDisc c r ↔ y.1 ∈ roundDisc c r) ∧
      ∀ y θ, y.1 = circlePlanePoint c r θ → ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = θ ∧
        ∀ u, (M.planeFlow u y).1 = circlePlanePoint c r (φ u))
    (M' : T'.ColumnMotion x r' (0, 0) ρ s t)
    (hkeep' : (∀ u y, (M'.planeFlow u y).1 ∈ openRoundDisc c r ↔ y.1 ∈ openRoundDisc c r) ∧
      (∀ u y, (M'.planeFlow u y).1 ∈ roundDisc c r ↔ y.1 ∈ roundDisc c r) ∧
      ∀ y θ, y.1 = circlePlanePoint c r θ → ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = θ ∧
        ∀ u, (M'.planeFlow u y).1 = circlePlanePoint c r (φ u))
    (hrimT : ∀ p ∈ T.carrier, p.2 ∈ Icc s t →
      ((p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2) →
      ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
        (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0)
    (hrimT' : ∀ p ∈ T'.carrier, p.2 ∈ Icc s t →
      ((p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2) →
      ∀ v ∈ tangentSpan T'.carrier p, v.2 = 0 →
        (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0)
    (K : T.ColumnCut x r' s t X.drawing Y.drawing)
    (K' : T'.ColumnCut x r' s t X'.drawing Y'.drawing)
    (hm : K.numEnds K.discHole = K'.numEnds K'.discHole)
    (he : ∀ j, K'.hole K'.discHole (Fin.cast hm j) = K.hole K.discHole j)
    (hpar : resolutionParity Y.diagram - resolutionParity X.diagram =
      (d : ZMod 2) + (K.tangle K.discHole).numCrossings + (K.tangle' K.discHole).numCrossings)
    (hpar' : resolutionParity Y'.diagram - resolutionParity X'.diagram =
      (d' : ZMod 2) + (K'.tangle K'.discHole).numCrossings +
        (K'.tangle' K'.discHole).numCrossings)
    {χ : GradedMap m X.diagram Y.diagram} (hχ : columnRule m K d χ)
    {χ' : GradedMap m X'.diagram Y'.diagram} (hχ' : columnRule m K' d' χ') :
    Nonempty (ApartPictures T T' s t S S' d d' χ χ') := by
  have hst := hcol.lt.le
  have hgenX := hX.isGeneric hcol.generic_start
  have hgenY := hY.isGeneric hcol.generic_end
  have hshadow : ∀ {J₀ J₁ : Link} {G : LinkCobordism J₀ J₁} {τ : ℝ} {L : Link},
      (∀ p ∈ G.carrier, shadowPoint p ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ) → G.IsSliceAt τ L →
      ∀ i u, L.shadow i u ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ := fun {_ _ _ τ L} h hs i u =>
    h (L.curve i u, τ) (hs.1.symm.subset (mem_iUnion.2 ⟨i, u, rfl⟩))
  have hρ := S.fits.radius_pos
  have hsub : roundDisc c r ⊆ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ := S.fits.isPiece.proper.subset 0
  have hlist : X.link.IsRimList x r' (K.hole K.discHole) := by
    have := K.isPiece.isHoleList K.discHole
    rwa [K.region_hole_disc] at this
  -- the coarse outer picture at the first time
  obtain ⟨C₀, i₀, hC₀, hrim, hi₀, hcr, hm₀, hends⟩ := exists_fits_apart hgenX S.shadow_mem hρ hr
    hsub hcol.radius_pos hsubB hdisj.symm S.fits.isRimList hlist
  have hCeq : ∀ (C : OuterPicture n) (e : Fin n → PictureEnd), C.rim = e →
      C = { C with rim := e } := by
    rintro C _ rfl
    rfl
  let C : OuterPicture n := { C₀ with rim := P.rim }
  have hC : C.Fits X.link c r ρ :=
    (congrArg (fun Q : OuterPicture n => Q.Fits X.link c r ρ) (hCeq C₀ _ hrim)).mp hC₀
  have hagX := hag.agreesOn hX hX' (left_mem_Icc.2 hst)
  have hagY := hag.agreesOn hY hY' (right_mem_Icc.2 hst)
  have hC' : C.Fits X'.link c r ρ := hC.of_agreesOn hagX
  obtain ⟨lC⟩ := exists_listing hC hgenX
  obtain ⟨SC, hSC⟩ := exists_listedSection lC hC S.shadow_mem S.filling
  obtain ⟨SC', hSC'⟩ := exists_listedSection lC hC' S'.shadow_mem S'.filling
  -- carried along
  obtain ⟨F, hsame, hfit, hfit', hmotion, -⟩ := hC.exists_carried_coarse (P := C) (i₀ := i₀) hi₀
    hcr hcol hag hX hY hY' (fun p hp _ => hbig p hp) hrimT M hkeep
  let F' : ∀ i, Y'.link.HoleFilling ((C.moved M.planeMap M.spaceMap).place i)
      ((C.moved M.planeMap M.spaceMap).ends i) := fun i =>
    ⟨(F i).code, (F i).point, (F i).ends, (F i).circle, (F i).isPlanar, hfit'.isFilling i⟩
  obtain ⟨hplace, hrim', hends', hcircle⟩ := hC.moved_fields_eq_of_agreeOff hag hst hX hX'
    X.drawing (x := x) (r' := r') (l := i₀.succ) hi₀
    (fun i c' r'' hi => by
      rcases eq_or_ne i i₀ with rfl | hne
      · obtain ⟨rfl, rfl⟩ : x = c' ∧ r' = r'' := PictureHole.disc.inj (hi₀.symm.trans hi)
        exact ⟨rfl, rfl⟩
      · obtain ⟨Q, hQ⟩ := hcr i hne
        exact PictureHole.noConfusion (hQ.symm.trans hi))
    M M' (fun u y => ⟨hkeep.1 u y, hkeep.2.1 u y⟩) fun u y => ⟨hkeep'.1 u y, hkeep'.2.1 u y⟩
  obtain ⟨S₂C, hS₂C, hind⟩ := SC.exists_pure_apart hcol hX hY M hkeep hrimT hi₀ hcr (fun _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) F K hm₀ hends (hshadow hbig hY) hsame hfit
    hpar hχ
  obtain ⟨S₂C', hS₂C', hind'⟩ := SC'.exists_pure_apart hcol' hX' hY' M' hkeep' hrimT' hi₀ hcr
    hplace (ψ := M.spaceMap) (fun j => (congrArg Prod.fst (hrim' j) :))
    (fun i j => (congrArg Prod.fst (hends' i j) :)) hcircle F' K' (hm.symm.trans hm₀)
    (fun j => by
      obtain ⟨k, rfl⟩ : ∃ k, Fin.cast hm k = j := ⟨Fin.cast hm.symm j, rfl⟩
      rw [he]
      exact hends k)
    (hshadow hbig' hY') hsame hfit' hpar' hχ'
  have hmotion' : T'.IsRimMotion c r s t P.rim fun j => Prod.map M.spaceMap id (P.rim j) := by
    have h := M'.isRimMotion_of_keeps hX' hst (fun u y => ⟨hkeep'.1 u y, hkeep'.2.1 u y⟩)
      hC'.isRimList fun j hin => disjoint_left.1 hdisj (le_of_lt (α := ℝ) hin)
        (hC.isRimList.mem_roundDisc j)
    exact (funext hrim' : (fun j => Prod.map M'.spaceMap id (P.rim j)) = _) ▸ h
  -- the crossings are gathered at both times
  obtain ⟨G₁, hG₁⟩ := S.fits.exists_grouping hgenX hC hcrP
  obtain ⟨P₀, hP₀, hrim₂, hcr₀⟩ := exists_fits hgenY (hshadow hbig hY) hρ hr hsub hfit.isRimList
  let P₂ : OuterPicture n :=
    { P₀ with rim := ((C.moved M.planeMap M.spaceMap).withFillings F).rim }
  have hP₂ : P₂.Fits Y.link c r ρ :=
    (congrArg (fun Q : OuterPicture n => Q.Fits Y.link c r ρ) (hCeq P₀ _ hrim₂)).mp hP₀
  obtain ⟨l₂⟩ := exists_listing hP₂ hgenY
  obtain ⟨S₂, hS₂⟩ := exists_listedSection l₂ hP₂ (hshadow hbig hY) S₂C.filling
  obtain ⟨S₂', hS₂'⟩ := exists_listedSection l₂ (hP₂.of_agreesOn hagY) (hshadow hbig' hY')
    S₂C'.filling
  obtain ⟨G₂, hG₂⟩ := hP₂.exists_grouping hgenY hfit hcr₀
  obtain ⟨h₁, hh₁⟩ := Grouping.exists_isRegrouped_sections hG₁ S.fits hC rfl
  obtain ⟨h₂, hh₂⟩ := Grouping.exists_isRegrouped_sections hG₂ hP₂ hfit rfl
  exact ⟨{
    coarse := C, hole := i₀, listing := lC, planeMap := M.planeMap, spaceMap := M.spaceMap
    fillings := F, fine := P₂, fine_crossing := hcr₀, fineListing := l₂
    first := SC, first' := SC', last := S₂C, last' := S₂C'
    fineLast := S₂, fineLast' := S₂'
    first_code := congrArg (·.code) hSC, first_code' := congrArg (·.code) hSC'
    last_code := hS₂C.trans (congrArg (·.code) hSC)
    last_code' := hS₂C'.trans (congrArg (·.code) hSC')
    fineLast_code := (congrArg (·.code) hS₂).trans (hS₂C.trans (congrArg (·.code) hSC))
    fineLast_code' := (congrArg (·.code) hS₂').trans (hS₂C'.trans (congrArg (·.code) hSC'))
    isRimMotion := hmotion, isRimMotion' := hmotion'
    grouping := G₁, reindexing := h₁, isDirected := hG₁.isDirected S.fits hC
    isRegrouped := hh₁ S SC ((hX.agreesOn hX).mono (subset_univ _)) (congrArg (·.code) hSC.symm)
      (Link.HoleFilling.point_circle_eq hSC).1 (Link.HoleFilling.point_circle_eq hSC).2
    isRegrouped' := hh₁ S' SC' hagX (congrArg (·.code) hSC'.symm)
      (Link.HoleFilling.point_circle_eq hSC').1 (Link.HoleFilling.point_circle_eq hSC').2
    lastGrouping := G₂, lastReindexing := h₂, lastIsDirected := hG₂.isDirected hP₂ hfit
    lastIsRegrouped := hh₂ S₂ S₂C ((hY.agreesOn hY).mono (subset_univ _)) (congrArg (·.code) hS₂)
      (Link.HoleFilling.point_circle_eq hS₂.symm).1 (Link.HoleFilling.point_circle_eq hS₂.symm).2
    lastIsRegrouped' := hh₂ S₂' S₂C' hagY (congrArg (·.code) hS₂')
      (Link.HoleFilling.point_circle_eq hS₂'.symm).1
      (Link.HoleFilling.point_circle_eq hS₂'.symm).2
    inducedAt := hind, inducedAt' := hind' }⟩

end OuterPicture

end Canon

end
