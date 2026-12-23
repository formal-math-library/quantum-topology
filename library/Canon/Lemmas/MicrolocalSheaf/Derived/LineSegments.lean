import Canon.Lemmas.MicrolocalSheaf.Derived.FibreProjection
import Canon.Lemmas.MicrolocalSheaf.Derived.FibreSegments
import Canon.Lemmas.MicrolocalSheaf.Derived.CutTriangle
import Canon.Lemmas.MicrolocalSheaf.Derived.CutCongr
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Segments in the fibres of a projection with fibre a line

For continuous `l ≤ r` on the base, pulling back, cutting to the segments `[l, r]` and pushing
forward is the identity; so half open segments give zero, and open segments give the cut to
`l < r` shifted by minus one.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Topology

noncomputable section

namespace TopCat.Sheaf.Microlocal

attribute [local instance] directImagePlusCommShift

variable {R : Type u} [Ring R] {Y : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

/-- The line in the universe of the base. -/
abbrev Line : Type u := ULift.{u} ℝ

variable (Y) in
/-- The projection forgetting a coordinate of the line. -/
abbrev lineProj : TopCat.of (Line.{u} × Y) ⟶ Y := fibreProj Line.{u} Y

/-- The segments `[l, r]` in the fibres. -/
def segmentRegion (l r : C(Y, ℝ)) : Closeds (TopCat.of (Line.{u} × Y)) :=
  ⟨{z | l z.2 ≤ z.1.down ∧ z.1.down ≤ r z.2},
    (isClosed_le (l.continuous.comp continuous_snd)
      (continuous_uliftDown.comp continuous_fst)).inter
    (isClosed_le (continuous_uliftDown.comp continuous_fst)
      (r.continuous.comp continuous_snd))⟩

/-- The part below the graph of a function. -/
def belowRegion (r : C(Y, ℝ)) : Opens (TopCat.of (Line.{u} × Y)) :=
  ⟨{z | z.1.down < r z.2}, isOpen_lt (continuous_uliftDown.comp continuous_fst)
    (r.continuous.comp continuous_snd)⟩

/-- The part above the graph of a function. -/
def aboveRegion (l : C(Y, ℝ)) : Opens (TopCat.of (Line.{u} × Y)) :=
  ⟨{z | l z.2 < z.1.down}, isOpen_lt (l.continuous.comp continuous_snd)
    (continuous_uliftDown.comp continuous_fst)⟩

/-- The points where the segment is not degenerate. -/
def positiveRegion (l r : C(Y, ℝ)) : Opens Y :=
  ⟨{y | l y < r y}, isOpen_lt l.continuous r.continuous⟩

/-- The complement of the part below a graph. -/
def notBelowRegion (r : C(Y, ℝ)) : Closeds (TopCat.of (Line.{u} × Y)) :=
  ⟨{z | r z.2 ≤ z.1.down}, isClosed_le (r.continuous.comp continuous_snd)
    (continuous_uliftDown.comp continuous_fst)⟩

/-- The complement of the part above a graph. -/
def notAboveRegion (l : C(Y, ℝ)) : Closeds (TopCat.of (Line.{u} × Y)) :=
  ⟨{z | z.1.down ≤ l z.2}, isClosed_le (continuous_uliftDown.comp continuous_fst)
    (l.continuous.comp continuous_snd)⟩

variable [T2Space Y] {l r : C(Y, ℝ)} {M : ℝ}

omit [T2Space Y] in
/-- The projection is closed on bounded segments. -/
theorem isClosedMap_segmentRegion (hl : ∀ y, -M ≤ l y) (hr : ∀ y, r y ≤ M) :
    IsClosedMap ((segmentRegion l r : Set (Line.{u} × Y)).domRestrict (lineProj Y)) := by
  let B : Set Line.{u} := ULift.up '' Set.Icc (-M) M
  have : CompactSpace B := isCompact_iff_compactSpace.1 (isCompact_Icc.image continuous_uliftUp)
  intro C hC
  obtain ⟨C', hC', rfl⟩ := isClosed_induced_iff.1 hC
  let D : Set (B × Y) := Prod.map Subtype.val id ⁻¹' (C' ∩ segmentRegion l r)
  have hD : IsClosed D := (hC'.inter (segmentRegion l r).isClosed).preimage
    (continuous_subtype_val.prodMap continuous_id)
  have e : (segmentRegion l r : Set (Line.{u} × Y)).domRestrict (lineProj Y) ''
      (Subtype.val ⁻¹' C') = Prod.snd '' D := by
    ext y
    constructor
    · rintro ⟨⟨⟨t, y⟩, hz⟩, hzC, rfl⟩
      exact ⟨(⟨t, t.down, ⟨(hl y).trans hz.1, hz.2.trans (hr y)⟩, rfl⟩, y), ⟨hzC, hz⟩, rfl⟩
    · rintro ⟨⟨t, y⟩, ⟨hzC, hz⟩, rfl⟩
      exact ⟨⟨(t.1, y), hz⟩, hzC, rfl⟩
  rw [e]
  exact isClosedMap_snd_of_compactSpace _ hD

/-- The transpose of a map invertible on the stalks of the segments into an object with stalks
there is invertible. -/
theorem isIso_segmentTranspose (hle : ∀ y, l y ≤ r y) (hl : ∀ y, -M ≤ l y) (hr : ∀ y, r y ≤ M)
    {G : DPlus R Y} {H : DPlus R (TopCat.of (Line.{u} × Y))}
    (φ : (inverseImagePlus R (lineProj Y)).obj G ⟶ H)
    (hH : HasStalksInPlus (segmentRegion l r : Set (Line.{u} × Y)) H)
    (hφ : ∀ z ∈ segmentRegion l r, IsIso ((stalkPlus R z).map φ)) :
    IsIso ((directImageAdjunction R (lineProj Y)).homEquiv G H φ) := by
  refine isIso_homEquiv_of_segments (segmentRegion l r).isClosed
    (isClosedMap_segmentRegion hl hr) (fun y ↦ ?_) φ (fun n z hz ↦ isZero_stalk_homology (hH z hz) n)
    fun n z hz ↦ isIso_stalk_homology (hφ z hz) n
  refine ⟨⟨fun t ↦ ((ULift.up t : Line.{u}), y), continuous_uliftUp.prodMk continuous_const⟩,
    l y, r y, hle y, fun t ↦ rfl, fun t _ t' _ e ↦ congrArg (fun z ↦ z.1.down) e, ?_⟩
  ext ⟨t, y'⟩
  constructor
  · rintro ⟨⟨h₁, h₂⟩, rfl⟩
    exact ⟨t.down, ⟨h₁, h₂⟩, rfl⟩
  · rintro ⟨t', ⟨h₁, h₂⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 e
    exact ⟨⟨h₁, h₂⟩, rfl⟩

variable (R) in
/-- The map from the identity to pulling back, cutting to a closed subset and pushing forward. -/
def segmentUnit (S : Closeds (TopCat.of (Line.{u} × Y))) :
    𝟭 (DPlus R Y) ⟶
      inverseImagePlus R (lineProj Y) ⋙ cutClosedPlus R S ⋙ directImagePlus R (lineProj Y) where
  app G := (directImageAdjunction R (lineProj Y)).unit.app G ≫
    (directImagePlus R (lineProj Y)).map
      ((cutClosedPlusMap R S).app ((inverseImagePlus R (lineProj Y)).obj G))
  naturality G G' f := by
    have h₁ := (directImageAdjunction R (lineProj Y)).unit.naturality f
    have h₂ := congrArg (directImagePlus R (lineProj Y)).map
      ((cutClosedPlusMap R S).naturality ((inverseImagePlus R (lineProj Y)).map f))
    simp only [Functor.comp_map, Functor.id_map, Functor.map_comp] at h₁ h₂
    simp only [Functor.comp_map, Functor.id_map, Category.assoc]
    rw [reassoc_of% h₁]
    exact congrArg _ h₂

/-- Pulling back, cutting to segments and pushing forward is the identity. -/
theorem isIso_segmentUnit (hle : ∀ y, l y ≤ r y) (hl : ∀ y, -M ≤ l y) (hr : ∀ y, r y ≤ M) :
    IsIso (segmentUnit R (segmentRegion l r)) :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun G ↦ by
    have := isIso_segmentTranspose hle hl hr
      ((cutClosedPlusMap R (segmentRegion l r)).app ((inverseImagePlus R (lineProj Y)).obj G))
      (hasStalksIn_cutClosedPlus _ _) fun _ hz ↦ isIso_stalk_cutClosedPlusMap _ hz _
    rwa [Adjunction.homEquiv_unit] at this

/-- The segment at an end of a family of segments gives the same direct image. -/
theorem isIso_endSegment {m : C(Y, ℝ)} (hle : ∀ y, l y ≤ r y) (hl : ∀ y, -M ≤ l y)
    (hr : ∀ y, r y ≤ M) (hm : ∀ y, l y ≤ m y ∧ m y ≤ r y)
    (N : Closeds (TopCat.of (Line.{u} × Y)))
    (hN : ∀ z, z ∈ N ∧ z ∈ segmentRegion l r ↔ z ∈ segmentRegion m m) (G : DPlus R Y) :
    IsIso ((directImagePlus R (lineProj Y)).map ((cutClosedPlusMap R N).app
      ((cutClosedPlus R (segmentRegion l r)).obj ((inverseImagePlus R (lineProj Y)).obj G)))) := by
  have h₁ := (isIso_segmentUnit (R := R) hle hl hr)
  have h₁' : IsIso ((segmentUnit R (segmentRegion l r)).app G) := inferInstance
  let f := (cutClosedPlusMap R (segmentRegion l r)).app ((inverseImagePlus R (lineProj Y)).obj G)
  let g := (cutClosedPlusMap R N).app
      ((cutClosedPlus R (segmentRegion l r)).obj ((inverseImagePlus R (lineProj Y)).obj G))
  have hS : ∀ z ∈ segmentRegion m m, z ∈ segmentRegion l r ∧ z ∈ N := fun z hz ↦
    ⟨((hN z).2 hz).2, ((hN z).2 hz).1⟩
  have h₂ : IsIso ((directImageAdjunction R (lineProj Y)).homEquiv G _ (f ≫ g)) := by
    refine isIso_segmentTranspose (l := m) (r := m) (fun _ ↦ le_rfl)
      (fun y ↦ (hl y).trans (hm y).1) (fun y ↦ (hm y).2.trans (hr y)) _ (fun z hz ↦ ?_)
      fun z hz ↦ ?_
    · by_cases hzN : z ∈ N
      · have := isIso_stalk_cutClosedPlusMap N hzN
          ((cutClosedPlus R (segmentRegion l r)).obj ((inverseImagePlus R (lineProj Y)).obj G))
        exact IsZero.of_iso (hasStalksIn_cutClosedPlus _ _ z fun hS' ↦ hz ((hN z).1 ⟨hzN, hS'⟩))
          (asIso ((stalkPlus R z).map g)).symm
      · exact hasStalksIn_cutClosedPlus N _ z hzN
    · rw [Functor.map_comp]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _
        (isIso_stalk_cutClosedPlusMap _ (hS z hz).1 _) (isIso_stalk_cutClosedPlusMap _ (hS z hz).2 _)
  rw [Adjunction.homEquiv_naturality_right] at h₂
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ ((segmentUnit R (segmentRegion l r)).app G) _ h₁' h₂

/-- Segments closed below and open above give zero. -/
theorem isZero_halfOpenAbove (hle : ∀ y, l y ≤ r y) (hl : ∀ y, -M ≤ l y) (hr : ∀ y, r y ≤ M)
    (G : DPlus R Y) :
    IsZero ((directImagePlus R (lineProj Y)).obj ((cutOpenPlus R (belowRegion r)).obj
      ((cutClosedPlus R (segmentRegion l r)).obj ((inverseImagePlus R (lineProj Y)).obj G)))) :=
  isZero_map_cutOpenPlus (C := notBelowRegion r)
    (fun z ↦ (not_le (a := r z.2) (b := z.1.down)).symm) _
    (isIso_endSegment hle hl hr (fun y ↦ ⟨hle y, le_rfl⟩) _
      (fun z ↦ ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, (hle z.2).trans h.1, h.2⟩⟩) G)

/-- Segments open below and closed above give zero. -/
theorem isZero_halfOpenBelow (hle : ∀ y, l y ≤ r y) (hl : ∀ y, -M ≤ l y) (hr : ∀ y, r y ≤ M)
    (G : DPlus R Y) :
    IsZero ((directImagePlus R (lineProj Y)).obj ((cutOpenPlus R (aboveRegion l)).obj
      ((cutClosedPlus R (segmentRegion l r)).obj ((inverseImagePlus R (lineProj Y)).obj G)))) :=
  isZero_map_cutOpenPlus (C := notAboveRegion l)
    (fun z ↦ (not_le (a := z.1.down) (b := l z.2)).symm) _
    (isIso_endSegment hle hl hr (fun y ↦ ⟨le_rfl, hle y⟩) _
      (fun z ↦ ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans (hle z.2)⟩⟩) G)

variable (R) in
/-- Pulling back, cutting to open segments and pushing forward. -/
abbrev openSegmentFunctor (l r : C(Y, ℝ)) : DPlus R Y ⥤ DPlus R Y :=
  inverseImagePlus R (lineProj Y) ⋙ cutClosedPlus R (segmentRegion l r) ⋙
    cutOpenPlus R (aboveRegion l ⊓ belowRegion r) ⋙ directImagePlus R (lineProj Y)

/-- Open segments give the cut to the points with non-degenerate segment, shifted. -/
def openSegmentIso (hle : ∀ y, l y ≤ r y) (hl : ∀ y, -M ≤ l y) (hr : ∀ y, r y ≤ M) :
    openSegmentFunctor R l r ⋙ shiftFunctor (DPlus R Y) (1 : ℤ) ≅
      cutOpenPlus R (positiveRegion l r) := by
  let F : DPlus R Y ⥤ DPlus R (TopCat.of (Line.{u} × Y)) := inverseImagePlus R (lineProj Y) ⋙
    cutClosedPlus R (segmentRegion l r) ⋙ cutOpenPlus R (aboveRegion l)
  let T := segmentRegion r r
  let W := (Opens.map (lineProj Y)).obj (positiveRegion l r)
  have hT : ∀ G, HasFibreSupport ((ULift.up : ℝ → Line.{u}) '' Set.Icc (-M) M)
      (((inverseImagePlus R (lineProj Y)) ⋙ cutClosedPlus R T).obj G) := fun G z hz ↦
    hasStalksIn_cutClosedPlus T _ z fun hzT ↦ hz
      ⟨z.1.down, ⟨(hl z.2).trans ((hle z.2).trans hzT.1), hzT.2.trans (hr z.2)⟩, rfl⟩
  have hB : IsCompact ((ULift.up : ℝ → Line.{u}) '' Set.Icc (-M) M) :=
    isCompact_Icc.image continuous_uliftUp
  haveI := isIso_segmentUnit (R := R) (l := r) (r := r) (fun _ ↦ le_rfl)
    (fun y ↦ (hl y).trans (hle y)) hr
  let e₁ : (F ⋙ cutClosedPlus R (notBelowRegion r)) ⋙ directImagePlus R (lineProj Y) ≅
      ((F ⋙ cutOpenPlus R (belowRegion r)) ⋙ directImagePlus R (lineProj Y)) ⋙
        shiftFunctor (DPlus R Y) (1 : ℤ) :=
    cutConnectingIso (U := belowRegion r) (C := notBelowRegion r)
      (fun z ↦ (not_le (a := r z.2) (b := z.1.down)).symm) _ F (isZero_halfOpenBelow hle hl hr)
  let e₂ : F ⋙ cutOpenPlus R (belowRegion r) ≅ inverseImagePlus R (lineProj Y) ⋙
      cutClosedPlus R (segmentRegion l r) ⋙ cutOpenPlus R (aboveRegion l ⊓ belowRegion r) :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (cutOpenPlusCompIso _ _))
  let e₃ : F ⋙ cutClosedPlus R (notBelowRegion r) ≅
      (inverseImagePlus R (lineProj Y) ⋙ cutClosedPlus R T) ⋙ cutOpenPlus R W :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (cutOpenClosedPlusIso _ _) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (cutClosedPlusCompIso _ _) _ ≪≫
      cutLocallyClosedPlusCongr (U' := W) (C' := T) (fun z ↦ by
        constructor
        · rintro ⟨h₁, h₂, h₃⟩
          exact ⟨lt_of_lt_of_le h₁ h₂.2, h₃, h₂.2⟩
        · rintro ⟨h₁, h₂, h₃⟩
          exact ⟨lt_of_lt_of_le h₁ h₂, ⟨(hle z.2).trans h₂, h₃⟩, h₂⟩)) ≪≫
      (Functor.associator _ _ _).symm
  exact Functor.isoWhiskerRight (Functor.isoWhiskerRight e₂ _ |>.symm) _ ≪≫ e₁.symm ≪≫
    Functor.isoWhiskerRight e₃ _ ≪≫
    (fibreCutOpenIso hB (positiveRegion l r) _ hT).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫ (asIso (segmentUnit R T)).symm) _ ≪≫
    Functor.leftUnitor _

end TopCat.Sheaf.Microlocal
