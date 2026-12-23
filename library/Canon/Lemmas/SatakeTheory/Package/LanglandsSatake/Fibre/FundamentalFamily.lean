import Canon.Lemmas.LanglandsSatake.Fibre.GradedCorepresentation
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LevelDegrees
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Tactic.Clean

/-!
# Fundamental families of closed immersions

A closed immersion `g : X ⟶ Y` of smooth schemes of finite type over an algebraically closed
field may have different codimensions on different parts, as the immersion of the torsors into
the ambient spaces has. Composition with one family of classes of `O_Y` in `g_* O_X` then takes
families of classes out of `O_X` bijectively to families out of `O_Y`, and the component of the
family at the part of dimension `m` has degree `-m`.

## Main results

* `LanglandsSatake.exists_fundamentalFamily`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace DerivedGeometry
  DerivedCategory ClassicalLanglands LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt
  HasFiniteBiproducts.of_hasFiniteProducts

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [QuasiCompact X.hom] [Smooth Y.hom] [QuasiCompact Y.hom]

omit [CharZero k] [QuasiCompact X.hom] in
/-- The parts of the occurring dimensions split the structure module. -/
theorem sum_occurring_retraction_sectionsSupportedInι [Fintype (OccurringDimension X)] :
    ∑ i : OccurringDimension X, structureModuleRetraction X i.1 ≫
      sectionsSupportedInι (structureModule X) (dimensionLocus X i.1) = 𝟙 _ := by
  classical
  refine Eq.trans ?_ (sum_dimensionProjection X
    (s := Finset.univ.map (Function.Embedding.subtype fun n => dimensionLocus X n ≠ ⊥))
    fun n hn => by_contra fun h => hn (Finset.mem_map.2 ⟨⟨n, h⟩, Finset.mem_univ _, rfl⟩))
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => structureModuleRetraction_sectionsSupportedInι i.1

variable [IsAlgClosed k] (g : X ⟶ Y) [IsClosedImmersion g.left]
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]

/-- **Fundamental families exist**: for a closed immersion of smooth schemes of finite type, of
any codimensions, composition with some family of classes of `O_Y` in `g_* O_X` is bijective on
families of classes, and its component at the part of dimension `m` has degree `-m`. -/
theorem exists_fundamentalFamily :
    ∃ γ : ∀ c, Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c,
      (∀ M : SheafOfModules.{u} (differentialOperatorSheaf X), Function.Bijective
        fun x : ∀ l, Ext (structureModule X) M l =>
          gradedComp γ (LanglandsSatake.gradedMap (pushforwardDModule g) x)) ∧
        ∀ m : ℕ, gradedPost γ ((pushforwardDModule g).map (dimensionProjection X m)) ∈
          degreeClasses (-(m : ℤ)) (structureModule Y)
            ((pushforwardDModule g).obj (structureModule X)) := zeta% clean% by
  classical
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun Z => HasDerivedCategory.standard _
  have := Fintype.ofFinite (OccurringDimension X)
  have := Fintype.ofFinite (OccurringDimension Y)
  let F := pushforwardDModule g
  obtain ⟨G, hG⟩ := exists_deRhamSummands_comp_bijective g
  let eX := biproduct.mapIso fun i : OccurringDimension X =>
    (nonempty_deRhamSummandIso X i).some
  let eY := biproduct.mapIso fun q : OccurringDimension Y =>
    (nonempty_deRhamSummandIso Y q).some
  obtain ⟨γ, hγ, hsupp⟩ := exists_gradedComp_bijective F (fun i : OccurringDimension X => i.1)
    (fun q : OccurringDimension Y => q.1)
    (fun i => sectionsSupportedInι (structureModule X) (dimensionLocus X i.1))
    (fun i => structureModuleRetraction X i.1)
    (fun i => sectionsSupportedInι_retraction_self i.1)
    (fun i j h => sectionsSupportedInι_retraction_of_ne fun h' => h (Subtype.ext h'))
    sum_occurring_retraction_sectionsSupportedInι
    (fun q => sectionsSupportedInι (structureModule Y) (dimensionLocus Y q.1))
    (fun q => structureModuleRetraction Y q.1)
    (fun q => sectionsSupportedInι_retraction_self q.1)
    (fun q r h => sectionsSupportedInι_retraction_of_ne fun h' => h (Subtype.ext h'))
    sum_occurring_retraction_sectionsSupportedInι
    (eY.inv ≫ G ≫ F.mapDerivedCategory.map eX.hom) fun M e => by
      let K := ((singleFunctor _ 0).obj M)⟦e⟧
      have hK : TStructure.t.minus K :=
        ⟨-e, TStructure.t.isLE_shift ((singleFunctor _ 0).obj M) 0 e (-e) (by omega)⟩
      have heq : (fun f => (eY.inv ≫ G ≫ F.mapDerivedCategory.map eX.hom) ≫
          F.mapDerivedCategory.map f) =
          (eY.homCongr (Iso.refl _)) ∘ (fun f => G ≫ F.mapDerivedCategory.map f) ∘
            (eX.symm.homCongr (Iso.refl K)) := funext fun f => by simp
      rw [heq]
      exact (Equiv.bijective _).comp ((hG K hK).comp (Equiv.bijective _))
  refine ⟨γ, hγ, fun m => mem_degreeClasses_iff.2 (funext fun c => ?_)⟩
  rw [degreeProjection_apply]
  by_cases hm : dimensionLocus X m = ⊥
  · have h0 : gradedPost γ (F.map (dimensionProjection X m)) c = 0 := by
      rw [← structureModuleRetraction_sectionsSupportedInι, gradedPost,
        (isZero_sectionsSupportedIn (structureModule X) hm).eq_of_tgt
          (structureModuleRetraction X m) 0]
      simp
    rw [h0, Ext.zero_comp]
  · obtain ⟨z, hz, he⟩ := hsupp ⟨m, hm⟩ c
    rw [structureModuleRetraction_sectionsSupportedInι] at he
    rw [he, finset_sum_comp]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : q.1 = m + c
    · exact retraction_comp_mem_degreeClasses Y _ (by omega) (z q)
    · simp [hz q hq]

end SatakePackage.LanglandsSatake

end
