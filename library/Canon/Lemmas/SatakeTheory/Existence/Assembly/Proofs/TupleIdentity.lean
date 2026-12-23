import Canon.Lemmas.LanglandsTheory.FactorisationOperad.BaseOutputs
import Canon.Lemmas.SatakeTheory.Existence.KernelTensor
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.PushedTuples
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.StructureSection
import Canon.Lemmas.SatakeTheory.Existence.PointwiseTensor.FamilyUnit
import Canon.Lemmas.SatakeTheory.Existence.Proofs.CommonSource
import Canon.Lemmas.SatakeTheory.Existence.SeparateTuples
import Canon.Lemmas.SatakeTheory.Unique.Scalars.UnitScalars

/-!
# Kernels keep the sheaves on tuples

Over base colours the local Hecke spaces are the tuples of points, and a kernel that is universal
there is the structure sheaf.  So tensoring the sheaves on tuples with the kernel is their pullback
to the middle spaces, for a tensor product with a strict unit.

## Main results

* `SatakeTheory.kernelTensor_structureSection`: tensoring with the structure sheaves.
* `SatakeTheory.areNaturallyEquivalentOver_structureSection`: kernels over base colours.
* `SatakeTheory.areNaturallyEquivalentOver_kernelTensor`: sheaves on tuples tensored with a kernel.
-/

universe u w

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

/-- The tuples of base colours. -/
def baseColoured : ObjectProperty FactorisationOperad.{w} := fun Y =>
  ∀ a, (Y.colour a).isHecke = false

/-- There is one map from no colours to a tuple of base colours. -/
theorem hom_ext_of_noPositions {Y : FactorisationOperad.{w}} (hY : baseColoured Y)
    (f g : steps.{w} 0 ⟶ Y) : f = g :=
  FactorisationOperad.hom_ext_of_base hY (funext fun a : Fin 0 => a.elim0) fun a : Fin 0 => a.elim0

/-- A tuple of base colours has no labels of Hecke kind. -/
theorem labelCount_eq_zero {Y : FactorisationOperad.{w}} (hY : baseColoured Y) : labelCount Y = 0 :=
  Fintype.card_eq_zero_iff.2 ⟨fun x => absurd (x.1.2.symm.trans (hY x.1.1)) (by decide)⟩

/-- The map from no colours to the tuples of base colours. -/
def fromNoColours : (Functor.const _).obj (steps.{w} 0) ⟶ baseColoured.{w}.ι where
  app Y := eqToHom (congrArg steps (labelCount_eq_zero Y.property).symm) ≫ joinLabels Y.obj
  naturality _ Y _ := hom_ext_of_noPositions Y.property _ _

/-- Objects over no colours are isomorphic. -/
theorem HasTuples.exists_iso_zero {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
    (hP : HasTuples P) {x y : 𝒳} (hx : P.obj x = steps 0) (hy : P.obj y = steps 0) :
    ∃ i : x ≅ y, P.IsHomLift (𝟙 (steps 0)) i.hom := by
  obtain ⟨f, hf, -⟩ := hP.existsUnique_hom_zero (𝟙 _) hx hy
  obtain ⟨g, hg, -⟩ := hP.existsUnique_hom_zero (𝟙 _) hy hx
  have hl {z : 𝒳} (hz : P.obj z = steps 0) {h : z ⟶ z} (hh : P.IsHomLift (𝟙 _) h) : h = 𝟙 z :=
    (hP.existsUnique_hom_zero (𝟙 _) hz hz).unique hh (IsHomLift.id hz)
  exact ⟨⟨f, g, hl hx (isHomLift_comp hf hg (Category.comp_id _).symm),
    hl hy (isHomLift_comp hg hf (Category.comp_id _).symm)⟩, hf⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {W : Prestack k}

section Unit

variable {V : Over (operationTuples X).left} {τ : PointwiseTensor (moduleFamilyProj k)}

section Pair

variable {K : nerve FactorisationOperad.{u + 1} ⟶ middleSheaves k H V}
  (hK : K ≫ middleSheaves.proj k H V = 𝟙 _)

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]

/-- The first sheaf of the pair is the pullback. -/
theorem kernelPair_fst :
    kernelPair V H K hK ≫ pullback.fst _ _ = middleSheaves.fromSpace k H V :=
  pullback.lift_fst _ _ _

/-- The second sheaf of the pair is the kernel. -/
theorem kernelPair_snd : kernelPair V H K hK ≫ pullback.snd _ _ = spaceSheaves.proj V ≫ K :=
  pullback.lift_snd _ _ _

end Pair

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **Tensoring with the structure sheaves** is pullback to the middle spaces. -/
theorem kernelTensor_structureSection (hτ : τ.IsUnital (UnitPower.section_ k)) :
    kernelTensor V H τ (structureSection (middleSpace.toOperation k H V)
      (middleSpace.toAlgebras k H V)) (structureSection_proj _ _) =
        middleSheaves.fromSpace k H V := by
  have := quasicategory_dgAlgebra k
  have h := FamilyTransform.tensorSection_sectionFamilyOf
    (pullback.fst (middleSpace.toAlgebras k H V) (toAnimated k) ≫ middleSpace.toOperation k H V)
    (pullback.snd (middleSpace.toAlgebras k H V) (toAnimated k)) τ
    (isCoCartesianFibration_moduleFamilyProj k) (UnitPower.section_comp_proj k)
    (fun e => UnitPower.isCoCartesianEdge_section e) hτ
  refine Eq.trans ?_ ((congrArg (middleSheaves.fromSpace k H V ≫ ·) h).trans (Category.comp_id _))
  refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
  refine pullback.hom_ext ?_ ?_
  · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _).symm)
  · refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (middleSheaves.fromSpace k H V ≫ ·) (pullback.lift_snd
      (f := middleSheaves.proj k H V) (g := middleSheaves.proj k H V) (𝟙 _)
      (middleSheaves.proj k H V ≫ structureSection _ _) rfl).symm

end Unit

variable {K : nerve FactorisationOperad.{u + 1} ⟶ middleSheaves k H (spectralSpace X W)}
  (hK : K ≫ middleSheaves.proj k H (spectralSpace X W) = 𝟙 _)
  (hKj : ∀ Y : FactorisationOperad.{u + 1},
    (∀ b, (Y.colour b).isHecke = true → (Y.colour b).cluster = ⊥) →
      (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsStronglyCocartesian
        (joinLabels Y) ((nerveHoFunctor K).map (joinLabels Y)))

include hH hK hKj in
/-- **Kernels are structure sheaves over base colours** when they are universal there. -/
theorem areNaturallyEquivalentOver_structureSection :
    AreNaturallyEquivalentOver (middleSheaves.proj k H (spectralSpace X W))
      (nerveMap baseColoured.ι ≫ K) (nerveMap baseColoured.ι ≫
        structureSection (middleSpace.toOperation k H (spectralSpace X W))
          (middleSpace.toAlgebras k H (spectralSpace X W))) := by
  have hM := isCoCartesianFibration_middleSheaves (X := X) hH W
  have := hM.1
  have := quasicategory_of_innerFibration (middleSheaves.proj k H (spectralSpace X W))
  let u := structureSection (middleSpace.toOperation k H (spectralSpace X W))
    (middleSpace.toAlgebras k H (spectralSpace X W))
  have hobj {L : nerve FactorisationOperad.{u + 1} ⟶ middleSheaves k H (spectralSpace X W)}
      (hL : L ≫ middleSheaves.proj k H (spectralSpace X W) = 𝟙 _) :
      (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).obj
        ((nerveHoFunctor L).obj (steps 0)) = steps 0 :=
    (congrArg nerveEquiv (ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋0⦌))
      (nerveEquiv.symm (steps 0)))).trans (nerveEquiv.apply_symm_apply _)
  obtain ⟨i, hi⟩ := (hasTuples_middleSheaves (X := X) hH W).exists_iso_zero
    (x := (nerveHoFunctor K).obj (steps 0)) (y := (nerveHoFunctor u).obj (steps 0)) (hobj hK)
      (hobj rfl)
  refine areNaturallyEquivalentOver_of_common_source hM fromNoColours hK rfl (fun Y => ?_)
    (fun Y => ?_) i hi
  · have key : ∀ n, n = 0 → ∀ g : steps n ⟶ Y.obj, (indexFunctor
        (middleSheaves.proj k H (spectralSpace X W))).IsStronglyCocartesian g
          ((nerveHoFunctor K).map g) → (indexFunctor
        (middleSheaves.proj k H (spectralSpace X W))).IsStronglyCocartesian
          (fromNoColours.app Y) ((nerveHoFunctor K).map (fromNoColours.app Y)) := by
      rintro _ rfl g hg
      rwa [hom_ext_of_noPositions Y.property (fromNoColours.app Y) g]
    have := key _ (labelCount_eq_zero Y.property) _ (hKj Y.obj fun b hb =>
      absurd (hb.symm.trans (Y.property b)) (by decide))
    exact SegalFibration.isCoCartesianEdge_of_isStronglyCocartesian hM
      ((nerve.edgeMk (fromNoColours.app Y)).map K) (fromNoColours.app Y) (he := this)
  · have h := isCoCartesianEdge_fromChains_app hH W (isCoCartesianEdge_structureSection (X := X) hH
      (σ := ComposableArrows.mk₁ (fromNoColours.app Y)) fun _ (p : Fin 0) => p.elim0)
    exact (congrArg (fun s : nerve FactorisationOperad.{u + 1} ⟶
        middleSheaves k H (spectralSpace X W) => IsCoCartesianEdge _ (s.app (op ⦋1⦌)
          (ComposableArrows.mk₁ (fromNoColours.app Y))))
            (structureSection_pullback (middleSpace.toChains k H _) rfl rfl)).mp h

include hH hKj in
/-- **Tensoring sheaves on tuples with a kernel** is their pullback to the middle spaces, when the
kernel is universal over base colours. -/
theorem areNaturallyEquivalentOver_kernelTensor {τ : PointwiseTensor (moduleFamilyProj k)}
    (hτ : τ.IsUnital (UnitPower.section_ k)) :
    AreNaturallyEquivalentOver (middleSheaves.proj k H (spectralSpace X W))
      (automorphicPullback H X ≫ middleSheaves.fromChains k H (spectralSpace X W))
      ((tupleSheaves X).ι ≫ sheafFamily.pullback (spectralSpace X W).hom rfl rfl ≫
        kernelTensor (spectralSpace X W) H τ K hK) := by
  have hM := isCoCartesianFibration_middleSheaves (X := X) hH W
  have := hM.1
  let u := structureSection (middleSpace.toOperation k H (spectralSpace X W))
    (middleSpace.toAlgebras k H (spectralSpace X W))
  let j := (tupleSheaves X).ι ≫ sheafFamily.pullback (spectralSpace X W).hom rfl rfl
  let t := toNerveFull baseColoured.{u + 1} (j ≫ spaceSheaves.proj (spectralSpace X W))
    fun x => (vertex_mem_fullSubcomplex_iff _).1 x.2
  -- the kernel and the structure sheaves over the tuples
  have hu := CatTransfer.areNaturallyEquivalentOver_comp_left t
    (areNaturallyEquivalentOver_structureSection hH hK hKj)
  have hpair := areNaturallyEquivalentOver_of_members hM hM (IsPullback.of_hasPullback _ _)
    (f := j ≫ kernelPair (spectralSpace X W) H K hK)
    (g := j ≫ kernelPair (spectralSpace X W) H u (structureSection_proj _ _)) (by
      simp only [Category.assoc, kernelPair_fst]
      exact CatTransfer.areNaturallyEquivalentOver_rfl _) (by
      simp only [Category.assoc, kernelPair_snd]
      exact hu)
  have h := CatTransfer.areNaturallyEquivalentOver_comp_right (sheafTensor _ _ τ)
    (sheafTensor_proj _ _ τ) hpair
  have e : (j ≫ kernelPair (spectralSpace X W) H u (structureSection_proj _ _)) ≫
      sheafTensor _ _ τ =
        automorphicPullback H X ≫ middleSheaves.fromChains k H (spectralSpace X W) := by
    rw [automorphicPullback_fromChains, Category.assoc]
    exact (congrArg (j ≫ ·) (kernelTensor_structureSection hτ)).trans (Category.assoc _ _ _)
  exact CatTransfer.areNaturallyEquivalentOver_symm hM (e ▸ h)

end SatakeTheory

end
