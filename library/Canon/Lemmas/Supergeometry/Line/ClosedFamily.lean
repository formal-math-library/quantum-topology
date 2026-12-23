import Canon.Lemmas.Supergeometry.Line.EmptyObject

/-!
# Closed bordisms

Families of circles are bordisms from the empty object to itself.

## Main definitions

* `Supermanifold.closedBordism Y hY`: the family `Y` of circles as a bordism.
* `Supermanifold.closedMap φ`: an isometry of families of circles as a map of bordisms.
* `Supermanifold.cutFirst`, `Supermanifold.cutSecond`: the parts of a family of circles that
  is cut along the core of an object.

## Main results

* `Supermanifold.bijective_closedMap`: the maps of these bordisms are the isometries.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

variable {M N S' S : Supermanifold.{u}}

theorem LocalHom.image_ofHom (f : Hom M N) (A : Set M.space) :
    (ofHom f).image A = f '' A := by
  ext x
  exact ⟨fun ⟨y, hy, e⟩ => ⟨y.1, hy, e⟩, fun ⟨y, hy, e⟩ => ⟨⟨y, trivial⟩, hy, e⟩⟩

theorem LineBordism.remainder_default {Y₀ Y₁ : LineObject S} :
    remainder (default : LocalHom Y₀.total M) (default : LocalHom Y₁.total M) = univ := by
  rw [remainder, LocalHom.image_default, LocalHom.image_default, union_self, compl_empty]

theorem LineObject.plus_union_core (Y : LineObject S) :
    (Y.plus ∪ range Y.incl : Set Y.total.space) = (Y.minus : Set Y.total.space)ᶜ := by
  refine subset_antisymm (union_subset (disjoint_left.1 Y.disjoint_sides) ?_) fun x hx => ?_
  · exact subset_compl_comm.1 (Y.compl_core ▸ subset_union_right)
  · by_cases h : x ∈ range Y.incl
    · exact .inr h
    · exact .inl ((Y.compl_core.subset h).resolve_right hx)

theorem LineObject.minus_union_core (Y : LineObject S) :
    (Y.minus ∪ range Y.incl : Set Y.total.space) = (Y.plus : Set Y.total.space)ᶜ := by
  refine subset_antisymm (union_subset (disjoint_right.1 Y.disjoint_sides) ?_) fun x hx => ?_
  · exact subset_compl_comm.1 (Y.compl_core ▸ subset_union_left)
  · by_cases h : x ∈ range Y.incl
    · exact .inr h
    · exact .inl ((Y.compl_core.subset h).resolve_left hx)

/-- A family of circles as a bordism. -/
def closedBordism (Y : LineFamily S) (hY : IsProperMap Y.proj) :
    LineBordism (emptyObject S) (emptyObject S) where
  family := Y
  source := default
  target := default
  isIsometry_source := LineFamily.isIsometry_default _ _ _
  isIsometry_target := LineFamily.isIsometry_default _ _ _
  core_subset_source := range_subset_iff.2 isEmptyElim
  core_subset_target := range_subset_iff.2 isEmptyElim
  injOn_source x := isEmptyElim x
  injOn_target x := isEmptyElim x
  disjoint_source := LocalHom.image_default _ ▸ empty_disjoint _
  disjoint_target := LocalHom.image_default _ ▸ empty_disjoint _
  isProperMap_core := hY.comp (IsClosed.isClosedEmbedding_subtypeVal
    (LineBordism.remainder_default.symm ▸ isClosed_univ)).isProperMap
  isThickening _ _ _ _ := by
    rw [LineBordism.remainder_default, univ_union, univ_union, interior_univ]

theorem core_closedBordism (Y : LineFamily S) (hY : IsProperMap Y.proj) :
    (closedBordism Y hY).core = univ :=
  LineBordism.remainder_default

/-- An isometry of families of circles as a map of bordisms. -/
def closedMap {f : Hom S' S} {Y' : LineFamily S'} {hY' : IsProperMap Y'.proj}
    {Y : LineFamily S} {hY : IsProperMap Y.proj} (φ : LineFamily.Isometry f Y' Y) :
    LineBordism.Map f (closedBordism Y' hY') (closedBordism Y hY) where
  onFamily := Quot.mk _ ⟨.ofHom φ.map, fun _ _ => trivial,
    (subset_univ _).trans (core_closedBordism Y hY).superset⟩
  isIsometric := ⟨_, rfl, φ.isIsometry⟩
  onSource := default
  onTarget := default
  incoming_comp := Subsingleton.elim _ _
  outgoing_comp := Subsingleton.elim _ _

/-- Such a map is fibrewise invertible if the isometry is bijective on the fibres. -/
theorem isFibrewise_closedMap {f : Hom S' S} {Y' : LineFamily S'}
    {hY' : IsProperMap Y'.proj} {Y : LineFamily S} {hY : IsProperMap Y.proj}
    {φ : LineFamily.Isometry f Y' Y}
    (h : ∀ s, BijOn φ.map (Y'.proj ⁻¹' {s}) (Y.proj ⁻¹' {f s})) :
    (closedMap φ (hY' := hY') (hY := hY)).IsFibrewise := by
  refine ⟨LineObject.Map.isFibrewise_of_isEmpty _, LineObject.Map.isFibrewise_of_isEmpty _,
    fun s => ⟨fun x hx => (h s).mapsTo hx, fun x hx x' hx' e => ?_, fun y hy => ?_⟩⟩
  · exact Subtype.ext ((h s).injOn hx hx' (congrArg Subtype.val e))
  · obtain ⟨x, hx, e⟩ := (h s).surjOn hy
    exact ⟨⟨x, (core_closedBordism Y' hY').superset trivial⟩, hx, Subtype.ext e⟩

theorem eq_of_comp_incl {U : Opens M.space} (hU : ∀ t, t ∈ U) {f g : Hom M N}
    (h : f.comp (M.incl U) = g.comp (M.incl U)) : f = g := by
  have k := congrArg (Hom.comp · ((Hom.id M).lift hU)) h
  simp only [Hom.comp_assoc] at k
  rwa [show (M.incl U).comp ((Hom.id M).lift hU) = .id M from incl_comp_lift _ _] at k

/-- The maps of families of circles as bordisms are the isometries. -/
theorem bijective_closedMap {f : Hom S' S} {Y' : LineFamily S'} {hY' : IsProperMap Y'.proj}
    {Y : LineFamily S} {hY : IsProperMap Y.proj} : Function.Bijective
      (closedMap : LineFamily.Isometry f Y' Y → LineBordism.Map f (closedBordism Y' hY')
        (closedBordism Y hY)) := by
  constructor
  · rintro ⟨φ, h₁, h₂⟩ ⟨ψ, h₃, h₄⟩ e
    obtain ⟨U, k, k', hU, e⟩ := Germ.mk_eq_mk_iff.1 (congrArg LineBordism.Map.onFamily e)
    have hU' (t : Y'.total.space) : t ∈ U := hU ((core_closedBordism Y' hY').superset trivial)
    obtain rfl : φ = ψ := eq_of_comp_incl hU' ((congrArg φ.comp (incl_comp_inclusion k)).symm.trans
      (e.trans (congrArg ψ.comp (incl_comp_inclusion k'))))
    rfl
  · intro φ
    obtain ⟨κ, e, hκ⟩ := φ.isIsometric
    have hd (t : Y'.total.space) : t ∈ κ.1.domain :=
      κ.2.1 ((core_closedBordism Y' hY').superset trivial)
    let i : Hom Y'.total (Y'.total.sub κ.1.domain) := (Hom.id Y'.total).lift hd
    have hi : (Y'.total.incl κ.1.domain).comp i = .id _ := incl_comp_lift _ _
    refine ⟨⟨κ.1.map.comp i, (congrArg (Hom.comp · i) hκ.1).trans
      (congrArg (fun k => f.comp (Y'.proj.comp k)) hi), fun c' hc' c hc y hy hy' => ?_⟩,
      LineBordism.Map.ext ?_ (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
    · have h₁ := (hκ.2 c' hc' c hc (i y) hy hy').map (φ := i) (p' := Y'.proj) (f := .id S')
        (congrArg Y'.proj.comp hi)
      have h₂ : (c'.pullback (Y'.total.incl κ.1.domain)).pullback i = c' :=
        congrArg c'.pullback hi
      exact h₂ ▸ h₁
    · refine (Quot.sound ⟨κ.1.domain, le_top, le_rfl, κ.2.1, ?_⟩).trans e.symm
      have h₃ : i.comp (Y'.total.incl κ.1.domain) = Y'.total.inclusion le_rfl :=
        incl_comp_injective ((congrArg (Hom.comp · (Y'.total.incl κ.1.domain)) hi).trans
          (incl_comp_inclusion le_rfl).symm)
      exact (congrArg (κ.1.map.comp i).comp (incl_comp_inclusion le_top)).trans
        (congrArg κ.1.map.comp h₃)

section Cut

variable {Y : LineObject S} {X : LineFamily S}
  (φ : LineFamily.Isometry (.id S) Y.toLineFamily X) (hφ : IsHomeomorph φ.map)
  (hX : IsProperMap X.proj)

include hφ in
theorem disjoint_image_ofHom : Disjoint ((LocalHom.ofHom φ.map).image Y.plus)
    ((LocalHom.ofHom φ.map).image (Y.minus ∪ range Y.incl)) := by
  rw [LocalHom.image_ofHom, LocalHom.image_ofHom, disjoint_image_iff hφ.injective,
    Y.minus_union_core]
  exact disjoint_compl_right

/-- Let an object `Y` consist of a family of circles.  Their positive side is a bordism from
the empty object to `Y`. -/
def cutFirst : LineBordism (emptyObject S) Y where
  family := X
  source := default
  target := .ofHom φ.map
  isIsometry_source := LineFamily.isIsometry_default _ _ _
  isIsometry_target := φ.isIsometry
  core_subset_source := range_subset_iff.2 isEmptyElim
  core_subset_target _ _ := trivial
  injOn_source x := isEmptyElim x
  injOn_target := (hφ.injective.comp Subtype.val_injective).injOn
  disjoint_source := LocalHom.image_default _ ▸ empty_disjoint _
  disjoint_target := disjoint_image_ofHom φ hφ
  isProperMap_core := hX.comp (IsClosed.isClosedEmbedding_subtypeVal (by
    rw [LineBordism.remainder, LocalHom.image_default, LocalHom.image_ofHom, empty_union]
    exact (hφ.isOpenMap _ Y.minus.2).isClosed_compl)).isProperMap
  isThickening V₀ V₁ _ h₁ := by
    rw [LineBordism.remainder, LocalHom.image_default, LocalHom.image_ofHom, LocalHom.image_ofHom,
      empty_union, ← image_compl_eq hφ.bijective, LocalHom.image_default, union_empty,
      ← image_union, ← Y.plus_union_core]
    refine (image_mono (union_subset_union_right _ h₁)).trans (interior_maximal (image_mono ?_)
      (hφ.isOpenMap _ (Y.plus.2.union V₁.2)))
    rw [Y.plus_union_core, union_inter_distrib_left, compl_union_self, inter_univ]
    exact union_subset_union_left _ (disjoint_left.1 Y.disjoint_sides)

/-- The negative side is a bordism from `Y` to the empty object. -/
def cutSecond : LineBordism Y (emptyObject S) where
  family := X
  source := .ofHom φ.map
  target := default
  isIsometry_source := φ.isIsometry
  isIsometry_target := LineFamily.isIsometry_default _ _ _
  core_subset_source _ _ := trivial
  core_subset_target := range_subset_iff.2 isEmptyElim
  injOn_source := (hφ.injective.comp Subtype.val_injective).injOn
  injOn_target x := isEmptyElim x
  disjoint_source := LocalHom.image_default _ ▸ disjoint_empty _
  disjoint_target := LocalHom.image_default _ ▸ empty_disjoint _
  isProperMap_core := hX.comp (IsClosed.isClosedEmbedding_subtypeVal (by
    rw [LineBordism.remainder, LocalHom.image_default, LocalHom.image_ofHom, union_empty]
    exact (hφ.isOpenMap _ Y.plus.2).isClosed_compl)).isProperMap
  isThickening V₀ V₁ h₀ _ := by
    rw [LineBordism.remainder, LocalHom.image_default, LocalHom.image_ofHom, LocalHom.image_ofHom,
      union_empty, ← image_compl_eq hφ.bijective, LocalHom.image_default, union_empty,
      ← image_union, ← Y.minus_union_core]
    refine (image_mono (union_subset_union_right _ h₀)).trans (interior_maximal (image_mono ?_)
      (hφ.isOpenMap _ (Y.minus.2.union V₀.2)))
    rw [Y.minus_union_core, union_inter_distrib_left, compl_union_self, inter_univ]
    exact union_subset_union_left _ (disjoint_right.1 Y.disjoint_sides)

theorem core_cutFirst : (cutFirst φ hφ hX).core = φ.map '' (Y.minus : Set Y.total.space)ᶜ := by
  rw [image_compl_eq hφ.bijective, ← LocalHom.image_ofHom]
  exact congrArg compl ((congrArg (· ∪ _) (LocalHom.image_default _)).trans (empty_union _))

theorem core_cutSecond : (cutSecond φ hφ hX).core = φ.map '' (Y.plus : Set Y.total.space)ᶜ := by
  rw [image_compl_eq hφ.bijective, ← LocalHom.image_ofHom]
  exact congrArg compl ((congrArg (_ ∪ ·) (LocalHom.image_default _)).trans (union_empty _))

/-- The circles are glued from the two sides. -/
theorem isGluing_cut : LineBordism.IsGluing (B₁ := cutFirst φ hφ hX) (B₂ := cutSecond φ hφ hX)
    (B := closedBordism X hX) (.ofSubset ((subset_univ _).trans (core_closedBordism X hX).superset))
    (.ofSubset ((subset_univ _).trans (core_closedBordism X hX).superset)) := by
  refine ⟨⟨⟨_, rfl, X.isIsometry_id⟩, _, rfl, X.isIsometry_id⟩,
    ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, rfl⟩, ?_⟩
  have h₁ (x : ((range (cutFirst φ hφ hX).outgoing.toFun)ᶜ : Set (cutFirst φ hφ hX).core)) :
      x.1.1 ∈ φ.map '' Y.plus := by
    obtain ⟨y, hy, e⟩ := (core_cutFirst φ hφ hX).subset x.1.2
    refine ⟨y, (Y.plus_union_core.superset hy).resolve_right fun h => x.2 ⟨⟨y, h⟩, ?_⟩, e⟩
    exact Subtype.ext e
  have h₂ (x : (cutSecond φ hφ hX).core) : x.1 ∉ φ.map '' Y.plus :=
    (image_compl_eq hφ.bijective).subset ((core_cutSecond φ hφ hX).subset x.2)
  refine ⟨.sumElim (fun x y e => ?_) (fun x y e => ?_) fun x y e => ?_, fun x => ?_⟩
  · exact Subtype.ext (Subtype.ext (congrArg (fun z => z.1) e))
  · exact Subtype.ext (congrArg (fun z => z.1) e)
  · exact h₂ y ((congrArg (fun z => z.1) e : x.1.1 = y.1) ▸ h₁ x)
  · by_cases hx : x.1 ∈ φ.map '' Y.plus
    · refine ⟨.inl ⟨⟨x.1, (core_cutFirst φ hφ hX).superset (image_mono
        (disjoint_left.1 Y.disjoint_sides) hx)⟩, ?_⟩, rfl⟩
      rintro ⟨y, e⟩
      obtain ⟨z, hz, e'⟩ := hx
      obtain rfl : y.1 = z := hφ.injective ((congrArg (fun z => z.1) e).trans e'.symm)
      exact disjoint_left.1 Y.disjoint_plus_core hz y.2
    · refine ⟨.inr ⟨x.1, (core_cutSecond φ hφ hX).superset ?_⟩, rfl⟩
      exact (image_compl_eq hφ.bijective).superset hx

end Cut

end Supermanifold

end
