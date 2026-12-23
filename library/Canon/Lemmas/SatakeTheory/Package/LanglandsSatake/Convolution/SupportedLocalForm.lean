import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.SupportedClosed

/-!
# A map which is invertible at the points of a closed subvariety

Let `i : X ⟶ V` be a closed immersion and `a : A ⟶ N` a map of holonomic complexes on `V` which
the extraordinary inverse images to the points of `X` invert, with `A` vanishing off `X`. Then
`i^! a` is invertible and `A ≅ i_* i^! N`. For the sections of `q^! M` with support on a locus that
is, on `V`, the part of `X` over a closed set carrying `M`, this is their local form.

## Main results

* `LanglandsSatake.isIso_pull_map_of_points`
* `LanglandsSatake.nonempty_iso_push_pull_of_points`
* `LanglandsSatake.isIso_pull_map_point`: the criterion at a point of the local form.
-/

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakePackage.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)

include I in
/-- A map inverted at every point of `X` is inverted by `i^!`. -/
theorem isIso_pull_map_of_points {X V : SmoothVariety k} (i : X ⟶ V) {A N : Hol.{w} V} (a : A ⟶ N)
    (hx : ∀ x : point (k := k) ⟶ X, IsIso ((P.holPull (x ≫ i)).map a)) :
    IsIso ((P.holPull i).map a) := by
  let O := I.operations
  obtain ⟨C, b, c, hT⟩ := distinguished_cocone_triangle a
  have hC : IsZero ((O.pull i).obj C) := by
    refine IsZero.of_full_of_faithful_of_isZero (holonomicComplexes X.obj).ι _
      (isZero_of_shriekPullback_at_points ((O.pull i).obj C).property fun x => ?_)
    refine (holonomicComplexes (point (k := k)).obj).ι.map_isZero
      (X := (O.pull x).obj ((O.pull i).obj C)) ?_
    exact (Triangle.isZero₃_of_isIso₁ _ ((O.pull (x ≫ i)).map_distinguished _ hT) (hx x)).of_iso
      ((O.pullComp x i).some.app C)
  exact (Triangle.isZero₃_iff_isIso₁ _ ((O.pull i).map_distinguished _ hT)).1 hC

include I in
/-- **A complex supported on `X` and equal to `N` at the points of `X` is `i_* i^! N`.** -/
theorem nonempty_iso_push_pull_of_points {X V : SmoothVariety k} (i : X ⟶ V)
    [IsClosedImmersion (toSchemeHom i)] (U : V.obj.left.Opens)
    (hU : ∀ p, p ∈ U ∨ p ∈ Set.range (toSchemeHom i)) {A N : Hol.{w} V} (a : A ⟶ N)
    (hA : I.operations.vanishesOn V U A)
    (hx : ∀ x : point (k := k) ⟶ X, IsIso ((P.holPull (x ≫ i)).map a)) :
    Nonempty (A ≅ (P.holPush i).obj ((P.holPull i).obj N)) := by
  have := isIso_pull_map_of_points P I i a hx
  obtain ⟨e⟩ := nonempty_push_pull_iso_of_vanishesOn P I i U hU hA
  exact ⟨e.symm ≪≫ (P.holPush i).mapIso (asIso ((P.holPull i).map a))⟩

include I in
/-- At a point where a map of complexes on `O` is inverted, or where source and target vanish, the
composite to the point inverts its restriction. -/
theorem isIso_pull_map_point {X V O₀ : SmoothVariety k} (i : X ⟶ V) (j : V ⟶ O₀) (x : point ⟶ X)
    {A N : Hol.{w} O₀} (a : A ⟶ N)
    (h : IsIso ((P.holPull ((x ≫ i) ≫ j)).map a) ∨
      IsZero ((P.holPull ((x ≫ i) ≫ j)).obj A) ∧ IsZero ((P.holPull ((x ≫ i) ≫ j)).obj N)) :
    IsIso ((P.holPull (x ≫ i)).map ((P.holPull j).map a)) := by
  obtain ⟨c⟩ := I.operations.pullComp (x ≫ i) j
  refine (NatIso.isIso_map_iff c a).2 ?_
  rcases h with h | ⟨hA, hN⟩
  · exact h
  · exact ⟨0, hA.eq_of_src _ _, hN.eq_of_src _ _⟩

end SatakePackage.LanglandsSatake

end
