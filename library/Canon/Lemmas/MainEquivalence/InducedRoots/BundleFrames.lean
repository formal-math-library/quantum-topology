import Canon.Lemmas.LanglandsTheory.DiscSectionsExamples.Frame
import Canon.Lemmas.MainEquivalence.InducedRoots.BundleSections

/-!
# Sections of the bundle of a representation on a disc with a frame

A map from a torsor on a punctured disc to the group that turns the action into right multiplication
gives a basis of the sections of the bundle of every representation.

## Main definitions

* `MainEquivalence.BundleSections.frameSection`: the section of a vector.
* `MainEquivalence.BundleSections.frameBasis`: the basis of sections of a basis.

## Main results

* `MainEquivalence.BundleSections.pullback_frameSection`: restriction keeps these sections.
* `MainEquivalence.BundleSections.injective_pullback`: restriction is injective.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry WithConv ClassicalLanglands
  HopfAlgebra
open LanglandsStatement
open LanglandsTheory (coefficientTwist coefficientTwist_mem_iff bijective_coefficientTwist
  coefficientTwist_natural comp_pointInverse coordinateMap)
open LanglandsTheory.DiscSections (coordinateInv existsUnique_toTotal_of_invariant)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open scoped MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.BundleSections

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {V : FDComod.{u, u} k H}
  {D D' : PuncturedDiscData X}
  {P : SchemeTorsor (hopfGroup k H) (testScheme (functionsFunctor.obj D))}
  {P' : SchemeTorsor (hopfGroup k H) (testScheme (functionsFunctor.obj D'))}
  (γ : P.tot ⟶ hopfGroup k H)
  (hγ : P.act ≫ γ = fst P.tot (hopfGroup k H) ≫ γ * snd P.tot (hopfGroup k H))

/-- The section that is the vector `v` where the coordinate is the unit. -/
def frameSection (v : V) : BundleSections V D P :=
  ⟨coefficientTwist V (coordinateInv γ) (1 ⊗ₜ[k] v),
    (coefficientTwist_mem_iff _ _ _ P.schemeAct P.schemeAct_proj ⊤
      (LanglandsTheory.groupMap_mul_actMap_coordinateInv P hγ) _).2 (by simp)⟩

theorem val_frameSection (v : V) :
    (frameSection γ hγ v).val = coefficientTwist V (coordinateInv γ) (1 ⊗ₜ[k] v) :=
  rfl

variable {I : Type*} [Fintype I]

/-- A combination of the sections of vectors is the twist of a function from the disc. -/
theorem val_sum_smul_frameSection (c : I → functionsFunctor.obj D) (b : I → V) :
    (∑ i, c i • frameSection γ hγ (b i)).val = coefficientTwist V (coordinateInv γ)
      (∑ i, (show totalSections (testScheme (functionsFunctor.obj D)).hom P.proj.left ⊤ from
        (P.proj.left.app ⊤).hom (DiscSections.globalHom D (c i))) ⊗ₜ[k] b i) := by
  let f : BundleSections V D P →+ totalSections (testScheme (functionsFunctor.obj D)).hom
      P.proj.left ⊤ ⊗[k] V := ⟨⟨val, rfl⟩, val_add⟩
  refine (map_sum f _ _).trans ((Finset.sum_congr rfl fun i _ => ?_).trans (map_sum _ _ _).symm)
  refine (val_smul _ _).trans ?_
  rw [val_frameSection, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- **The sections of the vectors of a basis give each section in exactly one way.** -/
theorem bijective_linearCombination_frameSection (b : Module.Basis I k V) :
    Function.Bijective fun c : I → functionsFunctor.obj D =>
      ∑ i, c i • frameSection γ hγ (b i) := by
  classical
  let S := testScheme (functionsFunctor.obj D)
  let A := totalSections S.hom P.proj.left ⊤
  let Φ := TensorProduct.equivFinsuppOfBasisRight (M := A) b
  have hglob : Function.Bijective (DiscSections.globalHom D) :=
    ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of (functionsFunctor.obj D))).inv
  have hrec (c : I → A) (j) : Φ (∑ i, c i ⊗ₜ[k] b i) j = c j := by
    simp [Φ, Finsupp.single_apply, eq_comm]
  constructor
  · intro c c' h
    have h' := congrArg val h
    simp only [val_sum_smul_frameSection] at h'
    funext j
    refine hglob.1 ((existsUnique_toTotal_of_invariant P
      ((P.proj.left.app ⊤).hom (DiscSections.globalHom D (c' j)))
      (actMap_app _ _ P.schemeAct P.schemeAct_proj ⊤ _).symm).unique ?_ rfl)
    have e := congrArg (fun z => Φ z j) ((bijective_coefficientTwist _ _).1 h')
    simp only [hrec] at e
    exact e
  · intro s
    obtain ⟨z, hz⟩ := (bijective_coefficientTwist V (coordinateInv γ)).2 s.val
    have hinv := (coefficientTwist_mem_iff _ _ _ P.schemeAct P.schemeAct_proj ⊤
      (LanglandsTheory.groupMap_mul_actMap_coordinateInv P hγ) z).1 (by rw [hz]; exact s.2)
    have hcoord (i) : projMap (H := H) S.hom P.proj.left ⊤ (Φ z i) =
        actMap S.hom P.proj.left P.schemeAct P.schemeAct_proj ⊤ (Φ z i) := by
      have h := congrArg (fun w => TensorProduct.equivFinsuppOfBasisRight b w i) hinv
      simp only [coords_rTensor] at h
      exact h
    choose r hr using fun i => (existsUnique_toTotal_of_invariant P (Φ z i) (hcoord i)).exists
    choose c hc using fun i => hglob.2 (r i)
    refine ⟨c, ext ?_⟩
    dsimp only
    rw [val_sum_smul_frameSection]
    refine Eq.trans (congrArg _ (Φ.injective (Finsupp.ext fun j => ?_))) hz
    rw [hrec, hc, hr]

/-- **The sections of a basis are a basis.** -/
def frameBasis (b : Module.Basis I k V) :
    Module.Basis I (functionsFunctor.obj D) (BundleSections V D P) :=
  .ofEquivFun (LinearEquiv.ofBijective (Fintype.linearCombination (functionsFunctor.obj D)
    fun i => frameSection γ hγ (b i)) (bijective_linearCombination_frameSection γ hγ b)).symm

theorem frameBasis_apply (b : Module.Basis I k V) (i : I) :
    frameBasis γ hγ b i = frameSection γ hγ (b i) := by
  classical
  simp [frameBasis, Module.Basis.coe_ofEquivFun, Fintype.linearCombination_apply, Pi.single_apply,
    ite_smul]

/-- Restriction along a map of torsors keeps the sections of vectors. -/
theorem pullback_frameSection {f : D ⟶ D'}
    (e : SchemeTorsor.MapOver (testHom (functionsFunctor.map f)) P' P)
    {γ' : P'.tot ⟶ hopfGroup k H}
    (hγ' : P'.act ≫ γ' = fst P'.tot (hopfGroup k H) ≫ γ' * snd P'.tot (hopfGroup k H))
    (he : e.hom ≫ γ = γ') (v : V) :
    pullback f e (frameSection γ hγ v) = frameSection γ' hγ' v := by
  refine ext ?_
  rw [val_pullback, val_frameSection, val_frameSection, coefficientTwist_natural,
    LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one, comp_pointInverse]
  have h : (DiscSections.totalMap e).comp (coordinateMap P γ) = coordinateMap P' γ' :=
    AlgHom.ext fun x => by
      change DiscSections.totalMap e (overMap γ.left ((Over.w γ).trans (Over.w P.proj).symm) le_top
          (toSpecSections H x)) =
        overMap γ'.left ((Over.w γ').trans (Over.w P'.proj).symm) le_top (toSpecSections H x)
      exact overMap_overMap (hg' := ((congrArg (_ ≫ ·) (Over.w P.proj)).trans
        (Over.w e.hom)).trans (Over.w P'.proj).symm) (congrArg CommaMorphism.left he) _
  rw [show (DiscSections.totalMap e).comp (toConv (coordinateMap P γ)).ofConv =
    coordinateMap P' γ' from h]

include hγ in
/-- The sections of a bundle with a frame are determined on a smaller disc. -/
theorem injective_pullback {f : D ⟶ D'} (hf : Function.Injective (functionsFunctor.map f).hom)
    (e : SchemeTorsor.MapOver (testHom (functionsFunctor.map f)) P' P) :
    Function.Injective (pullback (V := V) f e) := by
  have hγ' : P'.act ≫ e.hom ≫ γ =
      fst P'.tot (hopfGroup k H) ≫ (e.hom ≫ γ) * snd P'.tot (hopfGroup k H) := by
    rw [← Category.assoc, e.act_hom, Category.assoc, hγ, MonObj.comp_mul, lift_fst_assoc, lift_snd,
      Category.assoc]
  let b := frameBasis γ hγ (Module.finBasis k V)
  let b' := frameBasis (e.hom ≫ γ) hγ' (Module.finBasis k V)
  refine (injective_iff_map_eq_zero _).2 fun x hx => b.ext_elem fun i => hf ?_
  have h : pullback f e x = ∑ i, (functionsFunctor.map f).hom (b.repr x i) • b' i := by
    conv_lhs => rw [← b.sum_repr x]
    refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => (map_smulₛₗ _ _ _).trans ?_)
    refine congrArg (_ • ·) ?_
    rw [frameBasis_apply, frameBasis_apply]
    exact pullback_frameSection γ hγ e hγ' rfl _
  have h' := congrFun (b'.repr_sum_self fun i => (functionsFunctor.map f).hom (b.repr x i)) i
  rw [← h, hx, map_zero] at h'
  simpa using h'.symm

end MainEquivalence.BundleSections
