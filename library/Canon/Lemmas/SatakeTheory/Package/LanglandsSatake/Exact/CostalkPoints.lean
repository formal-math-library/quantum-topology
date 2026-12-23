import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.Proper.HolonomicOperations
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.Tactic.Clean

/-!
# Costalks at rational points

Rational points lift through immersions; the costalks of a direct image from an open or a closed
subvariety vanish outside it; a holonomic complex with no costalks outside a closed subvariety is
the direct image of its restriction, and the map to the direct image of the restriction to an open
is invertible on the costalks there.

## Main results

* `LanglandsSatake.exists_comp_of_mem_range`
* `LanglandsSatake.isZero_pull_push_openInclusion`, `LanglandsSatake.isZero_pull_push_of_notMem`
* `LanglandsSatake.nonempty_push_pull_iso_of_support`
* `LanglandsSatake.isIso_pull_map_unit`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedGeometry TopologicalSpace

open ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison

namespace SatakePackage.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

omit [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- A morphism to the point is the structure morphism. -/
theorem eq_toPoint {X : SmoothVariety k} (f : X ⟶ point) : f = toPoint X :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((Category.comp_id _).symm.trans (Over.w f.hom)))

omit [CharZero k] in
/-- Lower bounds on degrees pass along isomorphisms of holonomic complexes. -/
theorem isGE_obj_of_iso {Z : SmoothVariety k} {A B : Hol.{w} Z} (e : A ≅ B) {n : ℤ}
    (h : A.obj.IsGE n) : B.obj.IsGE n :=
  @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ DerivedCategory.TStructure.t _ _
    ((holonomicComplexes Z.obj).ι.mapIso e) n h

omit [CharZero k] in
/-- A holonomic complex is zero when the underlying complex is. -/
theorem isZero_hol_of_isZero_obj {Z : SmoothVariety k} {A : Hol.{w} Z} (h : IsZero A.obj) :
    IsZero A :=
  IsZero.of_full_of_faithful_of_isZero (holonomicComplexes Z.obj).ι A h

variable [IsAlgClosed k]

omit [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- A closed point of a smooth variety is the image of a rational point. -/
theorem exists_pointImage_eq {X : SmoothVariety k} (s : X.obj.left) (hs : IsClosed {s}) :
    ∃ x : point ⟶ X, pointImage x = s :=
  ⟨ObjectProperty.homMk (Over.homMk (pointOfClosedPoint X.obj.hom s hs)
    (pointOfClosedPoint_comp X.obj.hom s hs)), pointOfClosedPoint_apply X.obj.hom s hs _⟩

omit [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- A rational point in the image of an immersion factors through it. -/
theorem exists_comp_of_mem_range {S X : SmoothVariety k} (f : S ⟶ X) [IsImmersion (toSchemeHom f)]
    (x : point ⟶ X) (hx : pointImage x ∈ Set.range (toSchemeHom f)) :
    ∃ x' : point ⟶ S, x' ≫ f = x := by
  obtain ⟨s, hs⟩ := hx
  have hc : IsClosed ({pointImage x} : Set X.obj.left) := by
    have h := (toSchemeHom x).isClosedEmbedding.isClosed_range
    rwa [Set.range_unique] at h
  have hsc : IsClosed ({s} : Set S.obj.left) := by
    have h := hc.preimage (toSchemeHom f).continuous
    rwa [← hs, ← Set.image_singleton,
      (toSchemeHom f).isEmbedding.injective.preimage_image] at h
  obtain ⟨x', hx'⟩ := exists_pointImage_eq s hsc
  refine ⟨x', ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (ext_of_apply_closedPoint_eq X.obj.hom (Over.w (x' ≫ f).hom) (Over.w x.hom) ?_))⟩
  refine ((congrArg (toSchemeHom (x' ≫ f)) (Subsingleton.elim
    (α := (point (k := k)).obj.left) _ default)).trans ?_).trans
    (congrArg (toSchemeHom x) (Subsingleton.elim (α := (point (k := k)).obj.left) default _))
  exact (congrArg (toSchemeHom f) hx').trans hs

/-- A holonomic complex with zero costalks is zero. -/
theorem isZero_of_isZero_pull (P : HolonomicPreservation.{w} k) {X : SmoothVariety k}
    {M : Hol.{w} X} (h : ∀ x : point ⟶ X, IsZero ((P.holPull x).obj M)) : IsZero M :=
  isZero_hol_of_isZero_obj (isZero_of_shriekPullback_at_points M.property fun x =>
    (holonomicComplexes (point (k := k)).obj).ι.map_isZero (h x))

/-- A holonomic complex on the empty variety is zero. -/
theorem isZero_of_isEmpty (P : HolonomicPreservation.{w} k) {X : SmoothVariety k}
    [IsEmpty X.obj.left] (M : Hol.{w} X) : IsZero M :=
  isZero_of_isZero_pull P fun x => isEmptyElim (pointImage x)

variable (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)

include I in
/-- The costalks of a direct image from an open vanish outside it. -/
theorem isZero_pull_push_openInclusion {X : SmoothVariety k} (W : X.obj.left.Opens)
    (M : Hol.{w} (restrictOpen X W)) (x : point ⟶ X) (hx : pointImage x ∉ W) :
    IsZero ((P.holPull x).obj ((P.holPush (openInclusion X W)).obj M)) :=
        zeta% reduceProj% clean% by
  let O := I.operations
  obtain ⟨e⟩ := O.baseChange (restrictHom x W _ le_rfl) (openInclusion point _) (openInclusion X W)
    x (Operations.isPullback_restrictHom x W).flip
  have : IsEmpty (restrictOpen point (toSchemeHom x ⁻¹ᵁ W)).obj.left :=
    ⟨fun z => hx (by
      have h : toSchemeHom x z.1 ∈ W := z.2
      rwa [Subsingleton.elim (z.1 : (point (k := k)).obj.left) default] at h)⟩
  exact ((P.holPush (openInclusion point (toSchemeHom x ⁻¹ᵁ W))).map_isZero
    (isZero_of_isEmpty P ((P.holPull (restrictHom x W _ le_rfl)).obj M))).of_iso (e.app M)

include I in
/-- The costalks of a direct image from a closed subvariety vanish outside it. -/
theorem isZero_pull_push_of_notMem {S X : SmoothVariety k} (i : S ⟶ X)
    [IsClosedImmersion (toSchemeHom i)] (M : Hol.{w} S) (x : point ⟶ X)
    (hx : pointImage x ∉ Set.range (toSchemeHom i)) :
    IsZero ((P.holPull x).obj ((P.holPush i).obj M)) := by
  let U : X.obj.left.Opens := ⟨(Set.range (toSchemeHom i))ᶜ,
    (toSchemeHom i).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  obtain ⟨x', hx'⟩ := exists_comp_of_mem_range (openInclusion X U) x (U.range_ι.ge hx)
  subst hx'
  have : IsEmpty (restrictOpen S (toSchemeHom i ⁻¹ᵁ U)).obj.left := ⟨fun z => z.2 ⟨z.1, rfl⟩⟩
  have h := I.operations.vanishesOn_push i (W := U) (M := M)
    (isZero_of_isEmpty P ((P.holPull (openInclusion S (toSchemeHom i ⁻¹ᵁ U))).obj M))
  obtain ⟨e⟩ := P.nonempty_holPullComp x' (openInclusion X U)
  exact ((P.holPull x').map_isZero h).of_iso (e.app _).symm

include I in
/-- A holonomic complex with no costalks outside a closed subvariety is the direct image of its
restriction. -/
theorem nonempty_push_pull_iso_of_support {S X : SmoothVariety k} (i : S ⟶ X)
    [IsClosedImmersion (toSchemeHom i)] (A : Hol.{w} X)
    (hA : ∀ x : point ⟶ X, pointImage x ∉ Set.range (toSchemeHom i) →
      IsZero ((P.holPull x).obj A)) :
    Nonempty ((P.holPush i).obj ((P.holPull i).obj A) ≅ A) := by
  obtain ⟨adj, hu⟩ := I.closedAdj i ‹_›
  let ε := adj.counit.app A
  obtain ⟨C, g, h, hT⟩ := distinguished_cocone_triangle ε
  have hε : IsIso ((P.holPull i).map ε) := by
    have : IsIso (adj.unit.app ((P.holPull i).obj A) ≫ (P.holPull i).map ε) := by
      rw [show adj.unit.app ((P.holPull i).obj A) ≫ (P.holPull i).map ε = 𝟙 _ from
        adj.right_triangle_components A]
      exact IsIso.id _
    exact IsIso.of_isIso_comp_left (adj.unit.app ((P.holPull i).obj A)) _
  have hC : IsZero C := isZero_of_isZero_pull P fun x => by
    by_cases hx : pointImage x ∈ Set.range (toSchemeHom i)
    · obtain ⟨x', rfl⟩ := exists_comp_of_mem_range i x hx
      obtain ⟨e⟩ := P.nonempty_holPullComp x' i
      exact ((P.holPull x').map_isZero (Triangle.isZero₃_of_isIso₁ _
        ((P.holPull i).map_distinguished _ hT) hε)).of_iso (e.app C).symm
    · exact Triangle.isZero₃_of_isIso₁ _ ((P.holPull x).map_distinguished _ hT)
        ⟨0, (isZero_pull_push_of_notMem P I i _ x hx).eq_of_src _ _,
          (hA x hx).eq_of_src _ _⟩
  exact ⟨@asIso _ _ _ _ ε ((Triangle.isZero₃_iff_isIso₁ _ hT).1 hC)⟩

omit [IsAlgClosed k] in
/-- The map to the direct image of the restriction to an open restricts to an isomorphism. -/
theorem isIso_pull_openInclusion_map_unit {X : SmoothVariety k} (W : X.obj.left.Opens)
    (K : Hol.{w} X) : IsIso ((P.holPull (openInclusion X W)).map
      ((P.holOpenAdjunction (openInclusion X W)).unit.app K)) := by
  let adj := P.holOpenAdjunction (openInclusion X W)
  have : IsIso ((P.holPull (openInclusion X W)).map (adj.unit.app K) ≫
      adj.counit.app ((P.holPull (openInclusion X W)).obj K)) := by
    rw [show (P.holPull (openInclusion X W)).map (adj.unit.app K) ≫
      adj.counit.app ((P.holPull (openInclusion X W)).obj K) = 𝟙 _ from
        adj.left_triangle_components K]
    exact IsIso.id _
  exact IsIso.of_isIso_comp_right ((P.holPull (openInclusion X W)).map (adj.unit.app K))
    (adj.counit.app ((P.holPull (openInclusion X W)).obj K))

/-- The map to the direct image of the restriction to an open is invertible on the costalks at the
points of the open. -/
theorem isIso_pull_map_unit {X : SmoothVariety k} (W : X.obj.left.Opens) (K : Hol.{w} X)
    (x : point ⟶ X) (hx : pointImage x ∈ W) :
    IsIso ((P.holPull x).map ((P.holOpenAdjunction (openInclusion X W)).unit.app K)) := by
  obtain ⟨x', rfl⟩ := exists_comp_of_mem_range (openInclusion X W) x (W.range_ι.ge hx)
  obtain ⟨e⟩ := P.nonempty_holPullComp x' (openInclusion X W)
  have := isIso_pull_openInclusion_map_unit P W K
  exact (NatIso.isIso_map_iff e _).1 (Functor.map_isIso (P.holPull x') _)

end SatakePackage.LanglandsSatake

end
