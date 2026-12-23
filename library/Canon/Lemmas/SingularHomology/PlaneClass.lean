import Canon.Lemmas.ComplementaryLemmas.LocalOrientation.OnePointInjective
import Canon.Lemmas.SingularHomology.ZeroSetClass

/-!
# The class of the complex plane and of the projective line

The complex orientation of the plane is the class of the plane relative to the complement of the
origin whose boundary is the unit circle, run through anticlockwise. The projective line is the
one-point compactification of the plane, and exactly one class of its second homology is near the
origin the class of the plane: the fundamental class of the complex orientation.

## Main definitions

* `AlgebraicTopology.circleClass`: the class of a map of the circle.
* `AlgebraicTopology.planeClass`: the class of the plane.
* `AlgebraicTopology.lineClass`: the class of the projective line.
-/

open CategoryTheory Set

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The class of a map of the circle in the first homology. -/
def circleClass (f : C(Circle, X)) : (singularChainComplexB ℤ X).homology 1 :=
  cycleClass ℤ (singularChainComplexB ℤ X) 1
    (singularChainComplexB.ofSimplex ℤ 1 (f.comp Circle.loopSimplex))

/-- A continuous map carries the class of a map of the circle to that of the composite. -/
theorem map_circleClass (f : C(X, Y)) (g : C(Circle, X)) :
    (HomologicalComplex.homologyMap (singularChainMap ℤ f) 1).hom (circleClass g) =
      circleClass (f.comp g) := by
  rw [circleClass, homologyMap_cycleClass ℤ _ 1 _ (Circle.isCycle_comp_loopSimplex ℤ g),
    singularChainComplexB.map_ofSimplex]
  rfl

/-- The unit circle in the punctured plane. -/
def puncturedCircle : C(Circle, ({0}ᶜ : Set ℂ)) :=
  ⟨fun z => ⟨z, z.coe_ne_zero⟩, by fun_prop⟩

/-- A contractible space has no homology in positive degrees. -/
theorem subsingleton_homology_of_contractibleSpace [ContractibleSpace X] {n : ℕ} (hn : n ≠ 0) :
    Subsingleton ((singularChainComplexB ℤ X).homology n) :=
  ModuleCat.subsingleton_of_isZero
    (isZero_singularHomologyFunctor_of_contractibleSpace _ hn (TopCat.of X))

/-- Exactly one class of the plane relative to the complement of the origin has the unit circle as
its boundary. -/
theorem existsUnique_planeClass :
    ∃! o : relativeHomology ℤ (univ : Set ℂ) {0}ᶜ (subset_univ _) 2,
      (relativeHomology.boundary ℤ univ {0}ᶜ (subset_univ _) 1).hom o =
        circleClass puncturedCircle := by
  have : ContractibleSpace (univ : Set ℂ) := (Homeomorph.Set.univ ℂ).contractibleSpace
  have h1 := subsingleton_homology_of_contractibleSpace (X := (univ : Set ℂ)) one_ne_zero
  have h2 := subsingleton_homology_of_contractibleSpace (X := (univ : Set ℂ)) two_ne_zero
  obtain ⟨o, ho⟩ := (relativeHomology.inclusionHomologyMap_eq_zero_iff ℤ (univ : Set ℂ) {0}ᶜ
    (subset_univ _) 1 (circleClass puncturedCircle)).1 (Subsingleton.elim _ _)
  refine ⟨o, ho, fun o' ho' => sub_eq_zero.1 ?_⟩
  obtain ⟨x, hx⟩ := (relativeHomology.boundary_eq_zero_iff ℤ (univ : Set ℂ) {0}ᶜ
    (subset_univ _) 1 (o' - o)).1 (by rw [map_sub, ho, ho', sub_self])
  rw [← hx, Subsingleton.elim x 0, map_zero]

/-- **The class of the plane** relative to the complement of the origin, for the complex
orientation: its boundary is the unit circle, run through anticlockwise. -/
def planeClass : relativeHomology ℤ (univ : Set ℂ) {0}ᶜ (subset_univ _) 2 :=
  existsUnique_planeClass.choose

theorem boundary_planeClass : (relativeHomology.boundary ℤ univ {0}ᶜ (subset_univ _) 1).hom
    planeClass = circleClass puncturedCircle :=
  existsUnique_planeClass.choose_spec.1

/-- The plane in its one-point compactification. -/
def planeToLine : C(ℂ, OnePoint ℂ) := ⟨(↑), OnePoint.continuous_coe⟩

theorem mapsTo_planeToLine : MapsTo planeToLine ({0}ᶜ : Set ℂ) {((0 : ℂ) : OnePoint ℂ)}ᶜ :=
  fun _ hx h => hx (OnePoint.coe_injective h)

variable (X) in
/-- A space has the homology of its subspace of all points. -/
theorem bijective_toUniv (n : ℕ) : Function.Bijective
    (HomologicalComplex.homologyMap (singularChainMap ℤ (ZeroSetChart.toUniv X)) n).hom :=
  ConcreteCategory.bijective_of_isIso (singularHomologyIsoOfHomeomorph
    (ModuleCat.of ℤ (ULift.{0} ℤ)) n (Homeomorph.Set.univ X).symm).hom

/-- A space has the second homology of its pair with a contractible subspace. -/
theorem bijective_toRelative_two (B : Set X) [ContractibleSpace B] :
    Function.Bijective (ZeroSetChart.toRelative ℤ B 2).hom := by
  have h1 := subsingleton_homology_of_contractibleSpace (X := B) one_ne_zero
  have h2 := subsingleton_homology_of_contractibleSpace (X := B) two_ne_zero
  refine Function.Bijective.comp (g := (relativeHomology.fromAbsolute ℤ univ B
    (subset_univ B) 2).hom) ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun z => ?_⟩
    (bijective_toUniv X 2)
  · obtain ⟨y, rfl⟩ := (relativeHomology.fromAbsolute_eq_zero_iff ℤ univ B _ 2 x).1 hx
    rw [Subsingleton.elim y 0, map_zero]
  · exact (relativeHomology.boundary_eq_zero_iff ℤ univ B _ 1 z).1 (Subsingleton.elim _ _)

/-- Exactly one class of the projective line is near the origin the class of the plane. -/
theorem existsUnique_lineClass :
    ∃! s : (singularChainComplexB ℤ (OnePoint ℂ)).homology 2,
      (ZeroSetChart.toRelative ℤ {((0 : ℂ) : OnePoint ℂ)}ᶜ 2).hom s =
        (relativeHomology.map ℤ planeToLine (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
          mapsTo_planeToLine 2).hom planeClass :=
  have := ComplementaryLemmas.contractibleSpace_onePoint_compl_singleton (Homeomorph.refl ℂ)
    ((0 : ℂ) : OnePoint ℂ)
  (bijective_toRelative_two _).existsUnique _

/-- **The fundamental class of the projective line** for the complex orientation. -/
def lineClass : (singularChainComplexB ℤ (OnePoint ℂ)).homology 2 :=
  existsUnique_lineClass.choose

theorem toRelative_lineClass :
    (ZeroSetChart.toRelative ℤ {((0 : ℂ) : OnePoint ℂ)}ᶜ 2).hom lineClass =
      (relativeHomology.map ℤ planeToLine (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
        mapsTo_planeToLine 2).hom planeClass :=
  existsUnique_lineClass.choose_spec.1

end AlgebraicTopology
