/-
The micro-support on a normed space in terms of non-characteristic systems of sections.
-/
import Canon.Lemmas.MicrolocalSheaf.Derived.Plus
import Canon.Lemmas.MicrolocalSheaf.Estimates.ConvexDeformation
import Canon.Lemmas.MicrolocalSheaf.Manifold.Basic
import Canon.Lemmas.MicrolocalSheaf.Manifold.Cotangent
import Canon.Lemmas.MicrolocalSheaf.SystemBridge
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Micro-support on a normed space

On a normed space covectors are pairs of a point and a linear form. For a bounded below complex of
injectives, the system of sections is non-characteristic outside the micro-support, and a covector
with a neighbourhood on which the system is non-characteristic lies outside the micro-support.

## Main results

* `MicrolocalSheaf.isNonCharacteristic_sectionsSystem`.
* `MicrolocalSheaf.notMem_microSupport_of_isNonCharacteristic`.
* `MicrolocalSheaf.exists_injective_complex`.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Set Filter Bundle Microlocal.Estimates
open scoped Manifold ContDiff Topology

noncomputable section

namespace MicrolocalSheaf

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (E) in
/-- The cotangent bundle of a normed space is the product with the dual space. -/
def modelCovectorHomeomorph : Manifold.CotangentBundle 𝓘(ℝ, E) E ≃ₜ E × (E →L[ℝ] ℝ) where
  toFun p := (p.proj, (p.2 : E →L[ℝ] ℝ))
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    obtain ⟨h₁, h₂⟩ := (continuousAt_hom_bundle (RingHom.id ℝ)
      (fun q : Manifold.CotangentBundle 𝓘(ℝ, E) E => q) (x₀ := p)).1 continuousAt_id
    refine h₁.prodMk (h₂.congr (Eventually.of_forall fun q => ?_))
    ext v
    simp [ContinuousLinearMap.inCoordinates]
    rfl
  continuous_invFun := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    refine (continuousAt_hom_bundle (RingHom.id ℝ) _).2
      ⟨continuousAt_fst, continuousAt_snd.congr (Eventually.of_forall fun q => ?_)⟩
    ext v
    simp [ContinuousLinearMap.inCoordinates]
    rfl

omit [NormedSpace ℝ E] in
/-- The sublevel set of a test function as used by the micro-support. -/
theorem below_eq {O : Opens E} {φ : E → ℝ} (hφ : ContinuousOn φ O) :
    below O φ = ⟨(O : Set E) ∩ φ ⁻¹' Iio 0, hφ.isOpen_inter_preimage O.2 isOpen_Iio⟩ :=
  Opens.ext (Set.ext fun _ => mem_below hφ)

variable {k : Type u} [Ring k] [FiniteDimensional ℝ E]
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of E))]
  {I : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of E)) ℤ} [I.IsKInjective]
  [∀ i, Injective (I.X i)] {n₀ : ℤ} (hb : ∀ i < n₀, IsZero (I.X i))

/-- The pairs of a point and a linear form outside the micro-support. -/
def microSupportCompl
    (F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of E))) :
    Set (E × (E →L[ℝ] ℝ)) :=
  (modelCovectorHomeomorph E).symm ⁻¹' (microSupport 𝓘(ℝ, E) F)ᶜ

theorem isOpen_microSupportCompl
    (F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of E))) :
    IsOpen (microSupportCompl F) :=
  isClosed_microSupport.isOpen_compl.preimage (modelCovectorHomeomorph E).symm.continuous

/-- The system of sections of a bounded below complex of injectives is non-characteristic outside
the micro-support. -/
theorem isNonCharacteristic_sectionsSystem :
    (TopCat.SheafComplex.sectionsSystem I (fun i => isFlasque_of_injective (I.X i))
      hb).IsNonCharacteristic 1 (microSupportCompl (DerivedCategory.Q.obj I)) := by
  intro O φ hφ x hxO hφx hd
  simp only [microSupportCompl, mem_preimage, mem_compl_iff, microSupport, mem_ofPred_eq,
    not_forall, exists_prop] at hd
  obtain ⟨U, hU, hno⟩ := hd
  rw [below_eq hφ.continuousOn]
  refine (supportStalkVanishes_iff_restrictionAcyclicAt hb _ x).1 (by_contra fun hv => hno ?_)
  refine ⟨x, φ, O, contMDiffOn_iff_contDiffOn.2 hφ, hxO, hφx, ?_, hv⟩
  convert mem_of_mem_nhds hU using 1
  exact cotangent_ext rfl mfderiv_eq_fderiv

/-- A covector with a neighbourhood on which the system of sections is non-characteristic lies
outside the micro-support. -/
theorem notMem_microSupport_of_isNonCharacteristic {C : Set (E × (E →L[ℝ] ℝ))}
    (hC : (TopCat.SheafComplex.sectionsSystem I (fun i => isFlasque_of_injective (I.X i))
      hb).IsNonCharacteristic 1 C)
    {p : Manifold.CotangentBundle 𝓘(ℝ, E) E} (hp : C ∈ 𝓝 (modelCovectorHomeomorph E p)) :
    p ∉ microSupport 𝓘(ℝ, E) (DerivedCategory.Q.obj I) := by
  intro h
  obtain ⟨x, φ, O, hφ, hxO, hφx, hxU, hv⟩ :=
    h _ ((modelCovectorHomeomorph E).continuous.continuousAt.preimage_mem_nhds hp)
  refine hv ((supportStalkVanishes_iff_restrictionAcyclicAt hb _ x).2 ?_)
  have hφ' : ContDiffOn ℝ 1 φ O := contMDiffOn_iff_contDiffOn.1 hφ
  rw [← below_eq hφ'.continuousOn]
  refine hC O φ hφ' x hxO hφx ?_
  have h0 : (x, fderiv ℝ φ x) =
      modelCovectorHomeomorph E ⟨x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x⟩ :=
    Prod.ext rfl (mfderiv_eq_fderiv (f := φ) (x := x)).symm
  rw [h0]
  exact hxU

omit [FiniteDimensional ℝ E] in
/-- Every bounded below object is that of a bounded below complex of injectives. -/
theorem exists_injective_complex {X : TopCat.{u}}
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
    (F : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{u} k) X)) :
    ∃ (J : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) X) ℤ) (m : ℤ),
      (∀ i < m, IsZero (J.X i)) ∧ (∀ i, Injective (J.X i)) ∧ J.IsKInjective ∧
        Nonempty (DerivedCategory.Q.obj J ≅ DerivedCategory.Plus.ι.obj F) := by
  let L := (DerivedCategory.Plus.modelFunctor _).objPreimage F
  let e := (DerivedCategory.Plus.modelFunctor _).objObjPreimageIso F
  let M := (InjectiveObject.ι (TopCat.Sheaf (ModuleCat.{u} k) X)).mapHomotopyCategoryPlus.obj L
  obtain ⟨m, hm⟩ : ∃ m, CochainComplex.IsStrictlyGE M.1.as m :=
    (HomotopyCategory.plus_quotient_obj_iff _).1 M.2
  have hinj : ∀ i, Injective (M.1.as.X i) := fun i => (L.1.as.X i).2
  exact ⟨M.1.as, m, fun i hi => CochainComplex.isZero_of_isStrictlyGE M.1.as m i hi, hinj,
    CochainComplex.isKInjective_of_injective _ m,
    ⟨((DerivedCategory.quotientCompQhIso _).app M.1.as).symm ≪≫
      DerivedCategory.Plus.ι.mapIso e⟩⟩

end MicrolocalSheaf
