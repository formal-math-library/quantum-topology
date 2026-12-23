/-
Smooth points of the stack of local systems.
-/
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SmoothLocus
import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.ConeClosed
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.SystemFamilies

/-!
# The stack of local systems is smooth where there are no horizontal sections

The singularities of the stack of local systems at a point over a field are the horizontal sections
of the coadjoint bundle. Where there are none, a smooth affine over the stack passes through the
point.

## Main results

* `SatakeTheory.MainEquivalence.IsSystemMap.exists_isDeformationPairing`: deformations pair with
  horizontal sections.
* `SatakeTheory.MainEquivalence.IsSystemMap.exists_smooth`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits Opposite ClassicalLanglands
  LanglandsStatement DerivedGeometry DerivedGeometry.Prestack InfinityCat SSet LanglandsSpectral
  MonoidalCategory CartesianMonoidalCategory SSet.ArrowRetraction HopfAlgebra

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {A : BundlePoint H X}
  (hA : A.toBunPoint.algebra = .of k k) {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {φ : SystemMap H X BG} (hφ : IsSystemMap η φ) (hH : IsReductive k H)
  (hη : IsClassifyingStack k H η)

namespace IsSystemMap

include hφ hH hη

/-- **Deformations over fields pair with horizontal coadjoint sections.** -/
theorem exists_isDeformationPairing (hK : IsField A.toBunPoint.algebra) :
    ∃ σ : (localSystems X BG).points _⦋0⦌,
      Nonempty (hoObj σ ≅ hoObj (φ.left.app (op ⦋0⦌) (nerveEquiv.symm ⟨A, trivial⟩))) ∧
      (localSystems X BG).proj.app _ σ = constantVertex A.toBunPoint.algebra ∧
      ∃ β : ∀ m : ℕ, ShiftDeformation A.toBunPoint.algebra (Fin m → A.toBunPoint.algebra) σ →
        A.horizontalSections (coadjointComodule k H) →ₗ[A.toBunPoint.algebra]
          (Fin m → A.toBunPoint.algebra), IsDeformationPairing β := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨ψ, ρ, hρ, hψη, hρc, hψ, hφ⟩ := hφ
  obtain ⟨G, hG₀, hG₁, hGi⟩ := areNaturallyEquivalent_ofAlgebraFunctor_const k
  have hfR : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (familyAt (propertyAlgebras (allBundles X H)) R Functor.Fiber.fiberInclusion
        Functor.Fiber.fiberInclusion_comp_eq_const φ) := fun R =>
    hφ.isWeakEquivalence_familyAt (hΦ := propertyTorsors_forget ⊤) (R := R)
      (x := Functor.Fiber.fiberInclusion) (hx := Functor.Fiber.fiberInclusion_comp_eq_const)
      (isEquivalence_toAnimated k) (fun _ => inferInstance) (schemeDeRham X).property hρc
      (fun _ => isLocalAlong_classicalPointsMap X
        (mappingFibration.leftFibrations_hom BG.property)) hψ
      (isEquivalence_curried_connectionTorsors ⊤ R fun _ _ => trivial)
  let LS := localSystems X BG
  let r := nerveMap (propertyAlgebras (allBundles X H))
  have hq : leftFibrations LS.proj := LS.property
  have := hq.innerFibration
  have : Quasicategory LS.points := quasicategory_of_innerFibration LS.proj
  have hw : φ.left ≫ LS.proj = r ≫ animatedAlgebras.ofAlgebraFunctor k := Over.w φ
  let Z : SSet.{u + 1} := nerve (allBundles X H).FullSubcategory
  obtain ⟨L, hL, -, hL₀⟩ := hq.exists_homotopy_lift (⊥ : Z.Subcomplex).ι (r ▷ Δ[1] ≫ G)
    (fst _ _ ≫ (⊥ : Z.Subcomplex).ι ≫ φ.left) φ.left
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim)
    (by rw [SSet.ι₀_comp_assoc, hG₀, hw])
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.elim)
  have hL₁ : (SSet.ι₁ ≫ L) ≫ LS.proj = r ≫ constantPoints k := by
    rw [Category.assoc, hL, SSet.ι₁_comp_assoc, hG₁]
  have hg : IsComparedBundlePoints ψ ρ hρ φ (SSet.ι₁ ≫ L) := ⟨hφ, hfR, hL₁, fun c =>
    isWeakEquivalence_fibrePushforward_end hq (W := Over.mk r) G hGi L hL hG₀ hG₁ hL₀ rfl hw hL₁
      c (isWeakEquivalence_fibrePushforward_of_familyAt φ hfR c),
    G, L, hG₀, hG₁, hGi, hL, hL₀, rfl⟩
  have hφL : AreNaturallyEquivalent (X := Z) φ.left (SSet.ι₁ ≫ L) :=
    ⟨L, hL₀, rfl, fun x => (isInvertibleEdge_iff_edge _).2 (hq.isInvertibleEdge_of_map (by
      change (animatedAlgebras k).IsInvertibleEdge
        (LS.proj.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 _) ≫ L)))
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hL, ← Category.assoc, lift_whiskerRight,
        SSet.const_comp]
      exact (isInvertibleEdge_iff_edge _).1 (hGi _)))⟩
  obtain ⟨e⟩ := hφL.symm.nonempty_iso_hoFunctor
  have := finite_horizontalSections A hK (coadjointComodule k H)
  exact ⟨bundlePoint (SSet.ι₁ ≫ L) A, ⟨e.app (hoObj (ComposableArrows.mk₀ (allBundlesObj A)))⟩,
    hg.proj_bundlePoint A, exists_coordinateChartCover (X := X).elim fun C h =>
      (exists_bundleClasses_readings h.1 h.2.1 h.2.2 hH hη hψη hψ hρc hg hG₀ hG₁ hGi hL hL₀
        rfl).elim fun cls hcls => ⟨_, (hcls.1 A hK).isDeformationPairing hK
          (coadjointDuality C A hK)⟩⟩

include hA in
/-- **The stack of local systems is smooth** where there are no horizontal coadjoint sections. -/
theorem exists_smooth (h : A.horizontalSections (coadjointComodule k H) = ⊥) :
    ∃ y : DiscretePoint (localSystems X BG).proj, IsSmoothPoint (localSystems X BG) y.pt ∧
      Algebra.Smooth k y.R ∧
        Nonempty (Edge y.pt (φ.left.app (op ⦋0⦌) (nerveEquiv.symm ⟨A, trivial⟩))) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (localSystems X BG).points :=
    quasicategory_of_leftFibrations (localSystems X BG).property
  have hK : IsField A.toBunPoint.algebra := hA ▸ Field.toIsField k
  have hs : Function.Surjective (algebraMap k A.toBunPoint.algebra) := hA ▸ fun x => ⟨x, rfl⟩
  obtain ⟨σ, ⟨b⟩, hσ, β, hβ⟩ := hφ.exists_isDeformationPairing hH hη hK
  obtain ⟨w, ⟨a⟩⟩ := exists_dgPoint_iso σ
  have hqs := (isQuasiSmoothStack_and_atlas_localSystems X hH BG η hη).1
  obtain ⟨c⟩ := nonempty_smoothChartAt_localSystems X hH BG η hη _ _ hK hσ w ⟨a⟩
  have hft := finiteType_zeroHomology_smoothPoints hqs.2.1
  have : Module.IsReflexive A.toBunPoint.algebra
      (A.horizontalSections (coadjointComodule k H)) := by
    have := finite_horizontalSections A hK (coadjointComodule k H)
    let := hK.toField
    infer_instance
  obtain ⟨Φ, -⟩ := exists_linearEquiv_singularityFibre
    (dgPoints.isEvaluationAlong_evaluationEquiv hσ a) (isEquivalence_toAnimated k) hft
      hqs.isQuasiSmoothAlgebra ⟨c⟩ hβ
  have : Subsingleton (A.horizontalSections (coadjointComodule k H)) := h ▸ inferInstance
  let _ := hK.toField
  have hy := exists_smooth_discretePoint (isEquivalence_toAnimated k) hft hqs.isQuasiSmoothAlgebra c
    (dgPoints.evaluationEquiv hσ a : _ →+* A.toBunPoint.algebra) fun x => by
      obtain ⟨r, rfl⟩ := hs x
      exact ⟨algebraMap _ _ r, ((dgPoints.evaluationEquiv hσ a).toAlgHom.comp
        (CommDGAlgCat.zeroHomologyMap c.map)).commutes r⟩
  obtain ⟨y, hy, hy', ⟨e⟩⟩ := hy Φ.symm.injective.subsingleton
  obtain ⟨i, -⟩ := TwoCells.exists_homMk_eq (edgeClass e ≫ a.hom ≫ b.hom)
  exact ⟨y, hy, hy', ⟨i⟩⟩

end IsSystemMap

end SatakeTheory.MainEquivalence
