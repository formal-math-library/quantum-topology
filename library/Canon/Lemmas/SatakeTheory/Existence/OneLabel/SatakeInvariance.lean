import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageIdentity
import Canon.Lemmas.LanglandsSatake.Fibre.JetPairs
import Canon.Lemmas.LanglandsSatake.InverseImage.PullbackComposition
import Canon.Lemmas.LanglandsStatement.Satake.SemisimpleLevel
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SmoothPullback
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.CoordinateInvariance
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.JetPowers

/-!
# D-modules on the lattice ambient that are invariant under jets

The lattice ambient and the ambients over smooth algebras are smooth separated schemes of finite
type.  The inverse image from the lattice ambient to the ambient over a smooth domain is fully
faithful.  Satake modules of a level are invariant under the jets of changes of coordinate and arcs
as soon as the levels are semisimple.

## Main definitions and results

* `SatakeTheory.OneLabel.ambientSmooth`: the lattice ambient among the smooth schemes.
* `SatakeTheory.OneLabel.bijective_map_transferDModule_projection`: the inverse images.
* `SatakeTheory.OneLabel.invariantModules`: the D-modules that are invariant under the jets.
* `SatakeTheory.OneLabel.invariantModules_of_isSatakeModule`: Satake modules are.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsStatement
open ClassicalLanglands (IsInvariantAlong sheafTensorTransferIdIso transferBimodule)
open LanglandsSatake (transferPullbackCongr transferPullbackCompIso)

namespace SatakeTheory.OneLabel

section Ambient

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ)

theorem smoothSeparatedFiniteType_latticeAmbient :
    smoothSeparatedFiniteType k (ρ.latticeAmbient N k) := by
  have := ρ.isProper_latticeAmbient N k
  exact ⟨ρ.smooth_latticeAmbient N k, inferInstance, inferInstance⟩

/-- The lattice ambient as a smooth separated scheme of finite type. -/
abbrev ambientSmooth : (smoothSeparatedFiniteType k).FullSubcategory :=
  ⟨ρ.latticeAmbient N k, smoothSeparatedFiniteType_latticeAmbient ρ N⟩

theorem smoothSeparatedFiniteType_ambientFamily (K : CommAlgCat.{u} k) [Algebra.Smooth k K] :
    smoothSeparatedFiniteType k (ambientFamily ρ N K) := by
  have := ρ.isProper_latticeAmbient N K
  refine ⟨ρ.smooth_latticeAmbient_of_smooth N K, ?_, ?_⟩
  · change IsSeparated ((ρ.latticeAmbient N K).hom ≫ Spec.map _)
    infer_instance
  · change QuasiCompact ((ρ.latticeAmbient N K).hom ≫ Spec.map _)
    infer_instance

variable [CharZero k]

/-- The D-modules on the lattice ambient that are invariant under jets over smooth domains. -/
def invariantModules : ObjectProperty (DModule (ρ.latticeAmbient N k)) := fun M =>
  ∀ (K : CommAlgCat.{u} k) [Algebra.Smooth k K] [IsDomain K] (_ : K →ₐ[k] k)
    (g : DiscJet k H K (2 * N)),
      IsInvariantAlong (ρ.discJetAction N g) (ρ.ambientProjection N K) M.obj

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

/-- **The inverse image along the projection from a smooth connected family** is fully faithful. -/
theorem bijective_map_transferDModule_projection (K : CommAlgCat.{u} k) [Algebra.Smooth k K]
    [IsDomain K] (ε : K →ₐ[k] k) (M M' : DModule (ρ.latticeAmbient N k)) :
    Function.Bijective ((transferDModule (ρ.ambientProjection N K)).map : (M ⟶ M') → _) := by
  have := ρ.smooth_latticeAmbient_of_smooth N K
  refine ⟨fun f g h => ?_, fun f => ?_⟩
  · have : (transferBimodule (ρ.ambientProjection N K)).sheafTensorOnSheaves.Faithful :=
      Functor.Faithful.of_comp_iso (transferPullbackCompIso (ρ.familySlice N ε)
        (ρ.ambientProjection N K) ≪≫ transferPullbackCongr (ρ.familySlice_projection N ε) ≪≫
          sheafTensorTransferIdIso (ρ.latticeAmbient N k))
    exact ObjectProperty.hom_ext _ ((transferBimodule
      (ρ.ambientProjection N K)).sheafTensorOnSheaves.map_injective (congrArg (·.hom) h))
  · obtain ⟨g, hg⟩ := LanglandsSatake.surjective_map_projection_of_smooth ρ N ε M.property
      M'.property f.hom
    exact ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ hg⟩

end Ambient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ}

include hG

/-- **Satake modules are invariant under changes of coordinate and arcs** at their level, when the
levels are semisimple. -/
theorem invariantModules_of_isSatakeModule (hdec : ρ.IsSumOfIntersectionCohomologyAtLevels P)
    {M : DModule (ρ.latticeAmbient N k)} (hM : ρ.IsSatakeModule P N M.obj) :
    invariantModules ρ N M := by
  intro K _ _ ε g
  obtain ⟨r, l, S, b, hS, hb, ⟨hb'⟩⟩ := hdec N M.obj hM
  let Q := IsInvariantAlong (ρ.discJetAction N g) (ρ.ambientProjection N K)
  have : Q.IsClosedUnderIsomorphisms := ⟨fun e h => h.of_iso e⟩
  have : Q.ContainsZero :=
    ⟨_, isZero_zero _, ClassicalLanglands.isInvariantAlong_of_zero _ _ (isZero_zero _)⟩
  have : Q.IsClosedUnderBinaryProducts := .mk' fun M hM => by
    obtain ⟨F, hF⟩ := hM
    exact Q.prop_of_iso (biprod.isoProd _ _ ≪≫ (HasLimit.isoOfNatIso (diagramIsoPair F)).symm)
      ((hF ⟨.left⟩).biprod (hF ⟨.right⟩))
  have : Q.IsClosedUnderFiniteProducts := .mk'
  exact hb ▸ Q.prop_of_isLimit_fan hb'.isLimit fun i =>
    MatrixRealisation.IsIntersectionCohomology.isInvariantAlong_discJetAction hG P ρ ε g (hS i).1
      (hS i).2

end SatakeTheory.OneLabel

end
