import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.GraphDimensions
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.LoopRoofs
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.GraphCrystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LiftDuality
import Canon.Lemmas.SatakeTheory.Existence.Proofs.SupportedComparison

/-!
# Crystals of lifts at the graphs of loops

At the graphs of loops the crystal of the lift of a Satake module is the pullback of the crystal of
the module along the lattice of a graph.

## Main results

* `SatakeTheory.IsSelfDual.graphLocus_subset_relativeDimensionPart`: the relative dimension.
* `SatakeTheory.OneLabel.nonempty_graphCrystal_iso`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory LanglandsStatement LanglandsSatake DerivedGeometry
open DerivedGeometry.ClassicalPrestack (restrictPointsι)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open ClassicalLanglands (dimensionLocus)
open LanglandsTheory.CrystalPoint (smooth_of_fullSubcategory isSeparated_of_fullSubcategory)

namespace SatakeTheory

section

attribute [local instance] smooth_graphAmbient MatrixRealisation.smooth_latticeAmbient

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} (hρ : IsSelfDual ρ) {a b : ℕ} (hab : a ≤ b)

include hρ hab

/-- The lattices of the graphs of loops lie in the part of one dimension. -/
theorem IsSelfDual.graphLattice_mem_dimensionLocus {x : (graphAmbient ρ a b).left}
    (hx : x ∈ graphLocus ρ a b) : (graphLattice ρ a b).left x ∈
      dimensionLocus (ρ.latticeAmbient b k) (∑ j, (b * ρ.size j) ^ 2) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hab
  refine closure_minimal ?_ (isClosed_dimensionLocus' _ _)
    (graphLattice_mem_closure_of_mem_loopGraphLocus ρ a N ((coe_graphLocus ρ a N).subset hx))
  rintro _ ⟨g, hg, rfl⟩
  exact hρ.loopClosedPoint_mem_dimensionLocus (hg.mono (Nat.le_add_left N a))

/-- **The graphs of loops lie in the part of one relative dimension** over the lattices. -/
theorem IsSelfDual.graphLocus_subset_relativeDimensionPart :
    (graphLocus ρ a b : Set (graphAmbient ρ a b).left) ⊆ relativeDimensionPart (graphLattice ρ a b)
      ((a + b) ^ 2 * ∑ j, ρ.size j ^ 2 - OneLabel.levelDegree ρ b) := fun x hx => by
  refine (mem_relativeDimensionPart_iff _ (hρ.graphLocus_subset_dimensionLocus hab hx)
    (hρ.graphLattice_mem_dimensionLocus hab hx)).2 ?_
  push_cast [OneLabel.levelDegree]
  simp only [mul_pow, ← Finset.mul_sum]

end

namespace OneLabel

section

variable {A B B' B'' C C' D : Type*} [Category* A] [Category* B] [Category* B'] [Category* B'']
  [Category* C] [Category* C'] [Category* D]

/-- An isomorphism of composites with other functors that have the same composites. -/
theorem nonempty_iso_of_comp_eq {Q : A ⥤ C} {G : C ⥤ C'} {S : C' ⥤ D} {R : C ⥤ D} {I : A ⥤ B}
    (e : Q ⋙ R ≅ Q ⋙ G ⋙ S) {L : B ⥤ B'} {i : B' ⥤ C'} (hL : (I ⋙ L) ⋙ i = Q ⋙ G) {K : B ⥤ B''}
    {j : B'' ⥤ C} (hK : (I ⋙ K) ⋙ j = Q) :
    Nonempty (((I ⋙ L) ⋙ i) ⋙ S ≅ ((I ⋙ K) ⋙ j) ⋙ R) := by
  rw [hL, hK]
  exact ⟨e.symm⟩

/-- The restriction of a functor with values in a full subcategory, as a functor to the category. -/
theorem ιOfLE_comp_lift_comp_ι {P Q : ObjectProperty A} {R : ObjectProperty B} (h : P ≤ Q)
    (F : A ⥤ B) (hF : ∀ M : Q.FullSubcategory, R (F.obj M.obj)) :
    (ObjectProperty.ιOfLE h ⋙ R.lift (Q.ι ⋙ F) hF) ⋙ R.ι = P.ι ⋙ F :=
  rfl

/-- The inclusion of a full subcategory in three steps. -/
theorem ιOfLE_comp_ιOfLE_comp_ι {P Q R : ObjectProperty A} (h : P ≤ Q) (h' : Q ≤ R) :
    (ObjectProperty.ιOfLE h ⋙ ObjectProperty.ιOfLE h') ⋙ R.ι = P.ι :=
  rfl

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X)

/-- The modules of a window belong to the Satake category. -/
theorem windowModules_le (a b : ℕ) : windowModules ρ P a b ≤ ρ.IsSatakeModule P b := fun _ h => h.1

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  smooth_graphAmbient MatrixRealisation.smooth_latticeAmbient

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H) (hρ : IsSelfDual ρ)
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (LanglandsTheory.CrystalPoint.schemePrestack Y.obj).deRham :
      SSet.{u + 1})}

include hG hρ

/-- **At the graphs of loops the crystals of lifts are those of the lattices**, for the modules of a
window. -/
theorem nonempty_graphCrystal_iso {a b : ℕ} (hab : a ≤ b) (hE : ∀ Y, IsCrystalComparison Y (E Y))
    (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
      (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
        ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
    (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
      Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
        ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
          (SSet.hoFunctor.map (Prestack.underlyingPullback
            ((Prestack.schemeDeRham k).map f.hom))).toFunctor)) :
    Nonempty (ObjectProperty.ιOfLE (windowModules_le P a b) ⋙ graphCrystal ρ P E a b ⋙
        crystalPullback (restrictPointsι _ (inGraphLocus ρ a b) inGraphLocus_of_hom) ≅
      ObjectProperty.ιOfLE (windowModules_le P a b) ⋙ levelCrystal ρ P E b ⋙
        crystalPullback (rangeLattice ρ a b)) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hab
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun _ => HasDerivedCategory.standard _
  have := smooth_graphLattice ρ a (a + N)
  obtain ⟨i⟩ := hpull (Y := ambientSmooth ρ (a + N)) (Z := graphSmooth ρ a (a + N))
    ⟨graphLattice ρ a (a + N)⟩
  obtain ⟨e⟩ := nonempty_graphLift_singleFunctor_iso hG P ρ (M := a) (N := N)
    (Q := windowModules ρ P a (a + N)) fun A hA => levelModules_of_windowModules hA
  have hq := (graphSmooth ρ a (a + N)).property.2.2
  obtain ⟨e'⟩ := nonempty_iso_of_comp_eq (B' := DModule (graphAmbient ρ a (a + N)))
    (B'' := DModule (ρ.latticeAmbient (a + N) k))
    (I := ObjectProperty.ιOfLE (windowModules_le P a (a + N))) e
    (L := satakeLift ρ P a (a + N)) (i := (isQuasicoherentDModule (graphAmbient ρ a (a + N))).ι)
    (ιOfLE_comp_lift_comp_ι _ _ _)
    (K := ObjectProperty.ιOfLE (isSatakeModule_le ρ P (a + N)))
    (j := (isQuasicoherentDModule (ρ.latticeAmbient (a + N) k)).ι) (ιOfLE_comp_ιOfLE_comp_ι _ _)
  exact (hE (graphSmooth ρ a (a + N))).nonempty_restricted_iso
    (graphLocus ρ a (a + N)) (Y := ambientSmooth ρ (a + N)) ⟨graphLattice ρ a (a + N)⟩
    (hρ.graphLocus_subset_relativeDimensionPart hab) (hloc _) i
    (ObjectProperty.ιOfLE (windowModules_le P a (a + N))) e'
    (d := (a + (a + N : ℕ)) ^ 2 * ∑ j, ρ.size j ^ 2) (m := graphDegree ρ a (a + N))
    (n := levelDegree ρ (a + N)) (by rfl) (by ring) (G := graphCrystal ρ P E a (a + N)) rfl
    (G' := levelCrystal ρ P E (a + N)) (levelCrystal_eq ρ P E (a + N))

end OneLabel

end SatakeTheory

end
