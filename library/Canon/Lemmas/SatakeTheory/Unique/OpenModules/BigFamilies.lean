import Canon.Lemmas.LanglandsSatake.Exact.ConvolutionSatake
import Canon.Lemmas.LanglandsSatake.ExternalProduct.AffineSections
import Canon.Lemmas.SatakeTheory.Unique.BigModules.Basic
import Canon.Lemmas.SatakeTheory.Unique.OpenModules.FactorModule

/-!
# Families of big Satake modules

The families over `U` of big Satake modules are D-modules on `U × W`, with `W` the ambient variety
of a level. For affine `U` they are big Satake modules on the other factor `W`, and they contain the
external products of quasi-coherent modules on `U` with big Satake modules.

## Main definitions and results

* `SatakeTheory.IsBigSatakeFamily`
* `SatakeTheory.IsBigSatakeFamily.factorModule`
* `SatakeTheory.IsBigSatakeModule.isBigSatakeFamily_externalProduct`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry LanglandsSatake
  LanglandsStatement Limits Opposite TopologicalSpace

namespace SatakeTheory

section Invariant

variable {k : Type u} [Field k] [CharZero k] {X Y Y' Z Z' : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [Smooth Y'.hom] [Smooth Z.hom] [Smooth Z'.hom] [IsAffine X.left]
  {p : Z ⟶ X} {q : Z ⟶ Y} (H : IsPullback p.left q.left X.hom Y.hom) {p' : Z' ⟶ X} {q' : Z' ⟶ Y'}
  (H' : IsPullback p'.left q'.left X.hom Y'.hom)

include H' in
/-- A module on `X × Y` invariant along `1 × a` and `1 × b` is so along `a` and `b` on `Y`. -/
theorem isInvariantAlong_factorModule {a b : Y' ⟶ Y} {A B : Z' ⟶ Z} (hpa : A ≫ p = p')
    (hqa : A ≫ q = q' ≫ a) (hpb : B ≫ p = p') (hqb : B ≫ q = q' ≫ b)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Z)} (hM : isQuasicoherentDModule Z M)
    (h : IsInvariantAlong A B M) : IsInvariantAlong a b ((factorModule H).obj M) :=
  have ⟨N, φ, ψ, hφ, hψ⟩ := h
  ⟨(factorModule H').obj N, factorMap H H' hpa hqa φ, factorMap H H' hpb hqb ψ,
    isUniversal_factorMap H H' hpa hqa hM hφ, isUniversal_factorMap H H' hpb hqb hM hψ⟩

end Invariant

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_prod

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X) (N : ℕ)
  (U : Over (Spec (CommRingCat.of k)))

/-- A D-module on `U × W`, with `W` the ambient variety of level `N`, is a family of big Satake
modules if it is quasi-coherent, vanishes off finitely many Schubert varieties and is equivariant
for the jets. -/
def IsBigSatakeFamily [CharZero k] :
    ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf (U ⨯ ρ.latticeAmbient N k))) :=
  fun M => isQuasicoherentDModule (U ⨯ ρ.latticeAmbient N k) M ∧
    (∃ S : Finset (X →+ ℤ), ∀ V : (U ⨯ ρ.latticeAmbient N k).left.Opens,
      Disjoint (V : Set (U ⨯ ρ.latticeAmbient N k).left)
        ((prod.snd : U ⨯ ρ.latticeAmbient N k ⟶ _).left ⁻¹' ⋃ l ∈ S, ρ.schubertVariety P N l) →
          IsZeroOn M V) ∧
    IsInvariantAlong (prod.map (𝟙 U) (ρ.ambientAction N))
      (prod.map (𝟙 U) (ρ.ambientProjection N (JetAlgebra k H (2 * N)))) M

variable {ρ P N U} [CharZero k] [Algebra.Smooth k H] [Smooth U.hom]

/-- Over an affine scheme such a family is a big Satake module on the other factor. -/
theorem IsBigSatakeFamily.factorModule [IsAffine U.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf (U ⨯ ρ.latticeAmbient N k))}
    (h : IsBigSatakeFamily ρ P N U M) :
    IsBigSatakeModule ρ P N
      ((factorModule (isPullback_prod_left U (ρ.latticeAmbient N k))).obj M) := by
  have := ρ.smooth_latticeAmbient_jets N
  refine ⟨isQuasicoherentDModule_factorModule _ h.1, h.2.1.imp fun S hS V hV W hW => ?_, ?_⟩
  · exact hS _ (hV.preimage _) _ (Scheme.Hom.preimage_mono _ hW)
  · exact isInvariantAlong_factorModule _ (isPullback_prod_left U _)
      ((prod.map_fst _ _).trans (Category.comp_id _)) (prod.map_snd _ _)
      ((prod.map_fst _ _).trans (Category.comp_id _)) (prod.map_snd _ _) h.1 h.2.2

/-- The external product of a quasi-coherent module with a big Satake module is such a family. -/
theorem IsBigSatakeModule.isBigSatakeFamily_externalProduct
    {I : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hI : IsBigSatakeModule ρ P N I) {E : SheafOfModules.{u} (differentialOperatorSheaf U)}
    (hE : isQuasicoherentDModule U E) :
    IsBigSatakeFamily ρ P N U (((externalProduct U (ρ.latticeAmbient N k)).obj E).obj I) := by
  have := ρ.smooth_latticeAmbient_jets N
  have hEI := isQuasicoherentDModule_externalProduct U (ρ.latticeAmbient N k) hE hI.1
  refine ⟨hEI, hI.2.1.imp fun S hS V hV => ?_, ?_⟩
  · refine isZeroOn_externalProduct (S := Set.univ) (T := ⋃ l ∈ S, ρ.schubertVariety P N l)
      isClosed_univ (S.finite_toSet.isClosed_biUnion fun l _ => isClosed_closure)
      (fun W hW T hT => ?_) hS V (by simpa using hV)
    exact subsingleton_of_forall_eq (0 : DSections E T) fun _ =>
      dSections_ext_nhds fun _ hz => (Set.disjoint_left.1 hW (hT hz) trivial).elim
  · exact isInvariantAlong_externalProduct _ _ _ _ hE hI.1 hEI
      ⟨_, _, _, isUniversal_transferUnit _ hE, isUniversal_transferUnit _ hE⟩ hI.2.2

instance : (IsBigSatakeFamily ρ P N U).IsClosedUnderIsomorphisms where
  of_iso e h := ⟨(isQuasicoherentDModule (U ⨯ ρ.latticeAmbient N k)).prop_of_iso e h.1,
    h.2.1.imp fun _ hS V hV => (hS V hV).of_iso e, h.2.2.of_iso e⟩

instance : (IsBigSatakeFamily ρ P N U).ContainsZero where
  exists_zero :=
    have ⟨M, hM⟩ := HasZeroObject.zero
      (C := SheafOfModules.{u} (differentialOperatorSheaf (U ⨯ ρ.latticeAmbient N k)))
    ⟨M, hM, (isQuasicoherentDModule _).prop_of_isZero hM, ⟨∅, fun _ _ W _ =>
      subsingleton_of_forall_eq 0 fun x => congr(($(hM.eq_of_src (𝟙 M) 0)).val.app (op W) x)⟩,
      isInvariantAlong_of_zero _ _ hM⟩

instance : (IsBigSatakeFamily ρ P N U).IsClosedUnderBinaryCoproducts := .mk' fun _ ⟨F, hF⟩ => by
  classical
  obtain ⟨h, ⟨S, hS⟩, hi⟩ := hF ⟨.left⟩
  obtain ⟨h', ⟨S', hS'⟩, hi'⟩ := hF ⟨.right⟩
  have e : F.obj ⟨.left⟩ ⊞ F.obj ⟨.right⟩ ≅ colimit F :=
    biprod.isoCoprod _ _ ≪≫ (HasColimit.isoOfNatIso (diagramIsoPair F)).symm
  have : (isQuasicoherentDModule (U ⨯ ρ.latticeAmbient N k)).IsClosedUnderFiniteCoproducts :=
    .of_isClosedUnderColimitsOfShape fun _ _ => inferInstance
  refine ⟨(isQuasicoherentDModule _).prop_of_isColimit (colimit.isColimit F) fun j => (hF j).1,
    ⟨S ∪ S', fun V hV => ((hS V ?_).biprod (hS' V ?_)).of_iso e⟩, (hi.biprod hi').of_iso e⟩
  · exact hV.mono_right (Set.preimage_mono (Set.biUnion_subset_biUnion_left
      fun l hl => Finset.mem_union_left _ hl))
  · exact hV.mono_right (Set.preimage_mono (Set.biUnion_subset_biUnion_left
      fun l hl => Finset.mem_union_right _ hl))

instance : (IsBigSatakeFamily ρ P N U).IsClosedUnderFiniteCoproducts := .mk'

end SatakeTheory

end
