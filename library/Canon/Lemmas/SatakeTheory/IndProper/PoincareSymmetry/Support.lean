import Canon.Lemmas.SatakeTheory.IndProper.PoincareSymmetry.Diagonal

/-!
# Supports

An object vanishes on an open if its fibres at the points there are zero, and every object has a
part supported on the complement of an open, with the same fibres there.

## Main results

* `SatakeTheory.TraceOperations.vanishesOn_of_points`
* `SatakeTheory.TraceOperations.exists_supportPart`
* `SatakeTheory.TraceOperations.isIso_counit_app_of_points`: objects supported on a closed
  subvariety are direct images from it.
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace
  ClassicalLanglands ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakeTheory.TraceOperations

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)]
  (O : TraceOperations H) {X Y : SmoothVariety k}

/-- An object whose fibres at the points of an open are zero vanishes there. -/
theorem vanishesOn_of_points {U : X.obj.left.Opens} {M : H X}
    (h : ∀ x : point ⟶ X, pointImage x ∈ U → IsZero ((O.pull x).obj M)) : O.vanishesOn X U M :=
  O.isZero_of_point _ fun y =>
    (h (y ≫ openInclusion X U) (toSchemeHom y default).2).of_iso
      ((O.pullComp y (openInclusion X U)).some.app M)

/-- An open missing a point lies in the complement of its image. -/
theorem le_compl_pointImage {U : X.obj.left.Opens} (x : point ⟶ X) (hx : pointImage x ∉ U) :
    U ≤ ⟨(Set.range (toSchemeHom x))ᶜ,
      (toSchemeHom x).isClosedEmbedding.isClosed_range.isOpen_compl⟩ := by
  intro q hq hqx
  obtain ⟨p, rfl⟩ := hqx
  obtain rfl : p = default := Subsingleton.elim _ _
  exact hx hq

/-- The direct image from an open has zero fibres outside it. -/
theorem isZero_pull_push_openInclusion {U : X.obj.left.Opens} (A : H (restrictOpen X U))
    (x : point ⟶ X) (hx : pointImage x ∉ U) :
    IsZero ((O.pull x).obj ((O.push (openInclusion X U)).obj A)) := by
  refine (IsZero.iff_id_eq_zero _).2 ?_
  apply ((O.closedAdj x inferInstance).homEquiv _ _).symm.injective
  apply ((O.openAdj (openInclusion X U)).homEquiv _ _).symm.injective
  let W : X.obj.left.Opens :=
    ⟨(Set.range (toSchemeHom x))ᶜ, (toSchemeHom x).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  exact (O.vanishesOn_mono (U := W) (le_compl_pointImage x hx)
    (O.isZero_pull_push x inferInstance W rfl _)).eq_of_src _ _

/-- The direct image of a point vanishes on the opens missing it. -/
theorem vanishesOn_push_point {U : X.obj.left.Opens} (x : point ⟶ X) (hx : pointImage x ∉ U)
    (K : H point) : O.vanishesOn X U ((O.push x).obj K) :=
  O.vanishesOn_mono (U := ⟨(Set.range (toSchemeHom x))ᶜ,
    (toSchemeHom x).isClosedEmbedding.isClosed_range.isOpen_compl⟩) (le_compl_pointImage x hx)
    (O.isZero_pull_push x inferInstance _ rfl _)

/-- **The part supported outside an open.** It vanishes on the open, has the fibres of the object
outside it, and the object modulo it is the direct image of the restriction. -/
theorem exists_supportPart (U : X.obj.left.Opens) (M : H X) :
    ∃ (K : H X) (κ : K ⟶ M) (δ : (O.push (openInclusion X U)).obj
        ((O.pull (openInclusion X U)).obj M) ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk κ ((O.openAdj (openInclusion X U)).unit.app M) δ ∈ distTriang (H X) ∧
        O.vanishesOn X U K ∧
        ∀ x : point ⟶ X, pointImage x ∉ U → IsIso ((O.pull x).map κ) := by
  obtain ⟨K, κ, δ, hT⟩ :=
    distinguished_cocone_triangle₁ ((O.openAdj (openInclusion X U)).unit.app M)
  refine ⟨K, κ, δ, hT, ?_, fun x hx => ?_⟩
  · have hu : IsIso ((O.pull (openInclusion X U)).map
        ((O.openAdj (openInclusion X U)).unit.app M)) :=
      IsIso.of_isIso_fac_right (hh := inferInstanceAs (IsIso (𝟙 ((O.pull _).obj M))))
        ((O.openAdj (openInclusion X U)).left_triangle_components M)
    exact (Triangle.isZero₁_iff_isIso₂ _ ((O.pull _).map_distinguished _ hT)).2 hu
  · exact (Triangle.isZero₃_iff_isIso₁ _ ((O.pull x).map_distinguished _ hT)).1
      (O.isZero_pull_push_openInclusion _ x hx)

/-- **Objects supported on a closed subvariety.** An object with zero fibres outside the image
of a closed immersion is the direct image of its inverse image. -/
theorem isIso_counit_app_of_points (g : X ⟶ Y) [hg : IsClosedImmersion (toSchemeHom g)] {M : H Y}
    (h : ∀ y : point ⟶ Y, pointImage y ∉ Set.range (toSchemeHom g) →
      IsZero ((O.pull y).obj M)) : IsIso ((O.closedAdj g hg).counit.app M) := by
  have := (O.pushFullyFaithful g).full
  have := (O.pushFullyFaithful g).faithful
  let U : Y.obj.left.Opens :=
    ⟨(Set.range (toSchemeHom g))ᶜ, (toSchemeHom g).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  exact (O.closedAdj g hg).isIso_counit_app_iff_mem_essImage.2
    (O.essImage_push g hg U rfl M (O.vanishesOn_of_points (U := U) h))

/-- A non-zero map out of a point stays non-zero under a map inverted at the point. -/
theorem comp_ne_zero_of_isIso (x : point ⟶ X) {K : H point} {A B : H X}
    {c : (O.push x).obj K ⟶ A} (hc : c ≠ 0) (κ : A ⟶ B) [IsIso ((O.pull x).map κ)] :
    c ≫ κ ≠ 0 := fun h => hc <| by
  apply ((O.closedAdj x inferInstance).homEquiv _ _).injective
  have h' := congrArg ((O.closedAdj x inferInstance).homEquiv _ _) h
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit _ _ _ (0 : _ ⟶ B),
    Functor.map_zero, comp_zero] at h'
  rw [Adjunction.homEquiv_unit _ _ _ (0 : _ ⟶ A), Functor.map_zero, comp_zero]
  exact (cancel_mono ((O.pull x).map κ)).1 (h'.trans zero_comp.symm)

/-- A non-zero map out of a point of an open is non-zero on the open. -/
theorem pull_map_ne_zero (j : Y ⟶ X) (y : point ⟶ Y) {x : point ⟶ X} (hy : y ≫ j = x)
    {K : H point} {A : H X} {c : (O.push x).obj K ⟶ A} (hc : c ≠ 0) :
    (O.pull j).map c ≠ 0 := fun h => hc <| by
  apply ((O.closedAdj x inferInstance).homEquiv _ _).injective
  have hx : (O.pull x).map c = 0 := by
    have e := (O.nonempty_pullComp_eq y j hy).some
    have h' : (O.pull y).map ((O.pull j).map c) = 0 := by rw [h, Functor.map_zero]
    rw [← cancel_epi (e.hom.app _), comp_zero]
    exact (e.hom.naturality c).symm.trans (by rw [Functor.comp_map, h', zero_comp])
  rw [Adjunction.homEquiv_unit, hx, comp_zero, Adjunction.homEquiv_unit, Functor.map_zero,
    comp_zero]

end SatakeTheory.TraceOperations
