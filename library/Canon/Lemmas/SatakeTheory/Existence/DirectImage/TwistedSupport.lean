import Canon.Lemmas.LanglandsSatake.Fibre.ExternalProjection
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SelfDual
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LevelCodimension
import Canon.Lemmas.SatakeTheory.PinningPart2.FibreInstance.TwistedProduct
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.ProductMembers

/-!
# The support of a twisted product

For a self-dual realisation the lattices of all loops lie in the part of one dimension of the
ambient.  So the twisted product of any two modules lives over this part of the first factor, and
there the projection to the second factor is smooth of this relative dimension.

## Main results

* `SatakeTheory.smoothOfRelativeDimension_prod_snd`: the projection.
* `SatakeTheory.isZeroOn_twistedProduct`, `SatakeTheory.IsSelfDual.isZeroOn_twistedProduct`: the
  support.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSatake

namespace SatakeTheory

/-- Over the part of dimension `d` of the first factor the projection to the second one is smooth
of relative dimension `d`. -/
theorem smoothOfRelativeDimension_prod_snd {k : Type u} [Field k]
    (X Y : Over (Spec (CommRingCat.of k))) (d : ℕ) :
    SmoothOfRelativeDimension d (((prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ dimensionLocus X d).ι ≫
      (prod.snd : X ⨯ Y ⟶ Y).left) := by
  have h := (isPullback_morphismRestrict (prod.fst : X ⨯ Y ⟶ X).left
    (dimensionLocus X d)).paste_vert (isPullback_prod_left X Y)
  exact (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback h
    (ProperComparison.smoothOfRelativeDimension_dimensionLocus X d)

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_prod

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {ρ : MatrixRealisation k H}

omit [IsAlgClosed k] [CharZero k] in
/-- The lattices of loops lie in the part of one dimension. -/
theorem IsSelfDual.closure_loopClosedPoint_subset (hρ : IsSelfDual ρ) {M N : ℕ} (h : N ≤ M) :
    closure (ρ.loopClosedPoint M '' {g | ρ.IsBounded N g}) ⊆
      dimensionLocus (ρ.latticeAmbient M k) (OneLabel.levelDegree ρ M) := by
  refine closure_minimal ?_ (Semipurity.isClosed_dimensionLocus _)
  rintro _ ⟨g, hg, rfl⟩
  have := hρ.loopClosedPoint_mem_dimensionLocus (isBounded_mono ρ h hg)
  rwa [OneLabel.levelDegree, Finset.mul_sum, Finset.sum_congr rfl fun j _ => (mul_pow _ _ 2).symm]

/-- **A twisted product lives over the lattices of loops** in the first factor. -/
theorem isZeroOn_twistedProduct {a N : ℕ}
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
    (hA : IsHolonomicDModule A)
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hB : IsHolonomicDModule B) {V : (ρ.latticeAmbient (a + N) k).left.Opens}
    (hV : Disjoint (V : Set (ρ.latticeAmbient (a + N) k).left)
      (closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))) :
    IsZeroOn (((twistedProduct ρ a (a + N)).obj A).obj B)
      ((prod.fst : pairAmbient ρ (a + N) ⟶ _).left ⁻¹ᵁ V) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  have := smooth_graphAmbient ρ a (a + N)
  have h := isHolonomicDModule_externalProduct (graphPairs ρ a (a + N)).property.1
    (isHolonomicDModule_graphLift ρ (a := a) hA) hB
  rw [twistedProduct_obj_obj_eq]
  refine isZeroOn_homology_directImage_single (graphPairs ρ a (a + N)).property
    (latticePairs ρ (a + N)).property (graphPair ρ a (a + N)) h ?_ _
  refine isZeroOn_externalProduct ((graphLattice ρ a (a + N)).left ⁻¹ᵁ V).isOpen.isClosed_compl
    isClosed_univ (fun W hW => ?_) (isZeroOn_of_disjoint_univ B) _ ?_
  · intro O hO
    refine isZeroOn_graphLift_compl ρ A O fun x hx => ?_
    have hxV : (graphLattice ρ a (a + N)).left x ∈ V :=
      not_not.1 fun h' => Set.disjoint_left.1 hW (hO hx) h'
    exact Set.disjoint_left.1 hV hxV
  · have hp : (graphPair ρ a (a + N)).left ≫ (prod.fst : pairAmbient ρ (a + N) ⟶ _).left =
        (prod.fst : graphAmbient ρ a (a + N) ⨯ ρ.latticeAmbient a k ⟶ _).left ≫
          (graphLattice ρ a (a + N)).left :=
      congrArg Over.Hom.left (prod.lift_fst (prod.fst ≫ graphLattice ρ a (a + N))
        (graphAct ρ a (a + N)))
    refine Set.disjoint_left.2 fun x hx h' => h'.1 ?_
    exact (congrArg (fun f => f x ∈ V) hp).mp hx

/-- **A twisted product lives over the part of one dimension** of the first factor. -/
theorem IsSelfDual.isZeroOn_twistedProduct (hρ : IsSelfDual ρ) {a N : ℕ}
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
    (hA : IsHolonomicDModule A)
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hB : IsHolonomicDModule B) {V : (ρ.latticeAmbient (a + N) k).left.Opens}
    (hV : Disjoint V (dimensionLocus _ (OneLabel.levelDegree ρ (a + N)))) :
    IsZeroOn (((twistedProduct ρ a (a + N)).obj A).obj B)
      ((prod.fst : pairAmbient ρ (a + N) ⟶ _).left ⁻¹ᵁ V) :=
  SatakeTheory.isZeroOn_twistedProduct hA hB <| Set.disjoint_left.2 fun _ hx hc =>
    hV.le_bot ⟨hx, hρ.closure_loopClosedPoint_subset (Nat.le_add_left N a) hc⟩

end SatakeTheory

end
