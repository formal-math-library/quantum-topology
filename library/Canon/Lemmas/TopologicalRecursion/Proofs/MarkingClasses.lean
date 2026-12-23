/-
Every symplectic basis of the first homology of a compact Riemann surface is represented by cycles.
-/
import Canon.Lemmas.Checks.Surface.Proofs.SymplecticRepresentation
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.Proofs.Transport
import Canon.Lemmas.Manifold.HomologyIntersectionFormMap
import Canon.Lemmas.Surface.ClosedSymplecticBasis
import Canon.Lemmas.Surface.PairedCurves.Standard
import Canon.Lemmas.Surface.SmoothClassification
import Canon.Lemmas.TopologicalRecursion.PairedCycles

/-!
# Symplectic bases of homology and cycles

Let `X` be a compact connected Riemann surface of genus `g`.  The standard surface of genus `g` has
`2 g` curves which cross in pairs, and a diffeomorphism carries them to `X`.  Their classes are a
symplectic basis, and every other symplectic basis is its image under a diffeomorphism that
preserves the orientation.

## Main results

* `TopologicalRecursion.MarkingClasses.exists_isSymplecticBasis`: symplectic bases exist.
* `TopologicalRecursion.MarkingClasses.exists_diffeomorph_of_isometry`: isometries of homology come
  from diffeomorphisms.
* `TopologicalRecursion.MarkingClasses.exists_isMarking`: every symplectic basis of homology has
  cycles as in `TopologicalRecursion.IsMarking`.
-/

open CategoryTheory Set Function Module AlgebraicTopology StableMappingClass.Moduli
open StandardForms.Blanchfield (curveClass)
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace TopologicalRecursion.MarkingClasses

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {g : ℕ}
  {o : Manifold.Orientation 𝓘(ℝ, ℂ) X}

/-- A closed Riemann surface has as many pairs of crossing curves as handles. -/
theorem exists_isPairedCurves (hX : Surface.IsOfType X g 0 0) :
    ∃ c : Fin g ⊕ Fin g → C(Circle, X), Surface.IsPairedCurves 𝓘(ℝ, ℂ) c := by
  obtain ⟨T, -, o, d, -, -, -, -, -⟩ := FloerTheory.AbsoluteGrading.exists_planeModel X hX
  obtain ⟨e, -⟩ := Surface.exists_diffeomorph_standard_of_isOfType
    (hX.of_homeomorph d.toHomeomorph) o
  let Φ := (d.trans e).symm
  refine ⟨_, (Surface.isPairedCurves_standardPairs g).map ⟨Φ, Φ.continuous⟩ Φ.contMDiff Φ.injective
    fun x => ?_⟩
  change Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) Φ x)
  rw [← (Φ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv_coe (by simp)]
  exact ((Φ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective

/-- **A symplectic basis of homology exists** on a closed Riemann surface. -/
theorem exists_isSymplecticBasis (hX : Surface.IsOfType X g 0 0)
    (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation) :
    ∃ b : Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)), Surface.IsSymplecticBasis o b := by
  have := hX.compactSpace
  obtain ⟨T, oS, oT, d, -, hd, hoS, -, -⟩ := FloerTheory.AbsoluteGrading.exists_planeModel X hX
  obtain rfl : oS = o := Manifold.Orientation.ext fun x => (hoS x).trans (ho x).symm
  obtain ⟨b, Q, ⟨⟨μ, hμ, hs⟩, -⟩, -⟩ :=
    (hX.of_homeomorph d.toHomeomorph).exists_isSymplecticBasis_of_closed oT
  let f : C(T.carrier, X) := ⟨d.symm, d.symm.continuous⟩
  let f' : C(X, T.carrier) := ⟨d, d.continuous⟩
  let D := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso (TopCat.isoOfHomeo (X := TopCat.of T.carrier)
      (Y := TopCat.of X) d.toHomeomorph.symm)).toLinearEquiv
  have hμ' : Manifold.IsFundamentalCycle oS (singularChainPush 2 f μ) := by
    obtain ⟨hn, -, hloc⟩ := Manifold.isFundamentalCycle_iff.1 hμ
    refine Manifold.isFundamentalCycle_iff.2 ⟨Complex.finrank_real_complex, ?_, fun x _ => ?_⟩
    · rw [singularChainBoundary_singularChainPush, hμ.boundary_eq_zero, map_zero]
      exact zero_mem _
    · have h := Manifold.IsLocalCycleAt.push (o' := oS) hn f (x := d x)
        BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint
        (d.symm.mdifferentiable (by simp) _) (hd.diffeomorph_symm _)
        (fun y hy => d.symm.injective hy) (hloc _ BoundarylessManifold.isInteriorPoint)
      exact d.symm_apply_apply x ▸ h
  obtain ⟨Q', hQ', -⟩ := Manifold.existsUnique_isHomologyIntersectionForm (k := 1)
    (fun ν ν' h h' => by
      obtain ⟨w, hw⟩ := h'.exists_boundary_eq_sub h
      exact ⟨0, zero_mem _, w, by rw [hw, sub_zero]⟩) hμ' fun x => by
    obtain ⟨y, rfl⟩ := D.surjective x
    obtain ⟨α, hα⟩ := hs y
    refine ⟨⟨singularCochainMap ℤ ℤ 1 f' α.1,
      (Surface.CurveIntersection.mem_relativeCocycles_boundary
        (singularCocycleMap ℤ ℤ 1 f' ⟨α.1, α.2.2⟩).2)⟩, ?_⟩
    have h1 : singularCochainMap ℤ ℤ 1 f (singularCochainMap ℤ ℤ 1 f' α.1) = α.1 := by
      rw [← LinearMap.comp_apply, ← singularCochainMap_comp, show f'.comp f = .id _ from
        ContinuousMap.ext d.apply_symm_apply, singularCochainMap_id, LinearMap.id_apply]
    exact Manifold.IsHomologyIntersectionForm.IsCapClass.map f (p := 1) (h1.symm ▸ hα)
  obtain ⟨c₀, hc₀⟩ := exists_isPairedCurves hX
  obtain ⟨c, hc, hpos⟩ := exists_isPairedCurves_pos hc₀
  have h := apply_curveClass_of_isPairedCurves hX ho hQ' hc hpos
  obtain ⟨b', hb'⟩ := exists_basis_of_symplectic (b.map D) Q' h
  exact ⟨b', Q', hQ', fun i j => by rw [hb']; exact h i j⟩

/-- **Isometries of homology come from diffeomorphisms**, on a closed Riemann surface with the
complex orientation. -/
theorem exists_diffeomorph_of_isometry (hX : Surface.IsOfType X g 0 0)
    (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))}
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q)
    {b : Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))}
    (hb : ∀ i j, Q (b i) (b j) = -Matrix.J (Fin g) ℤ i j)
    {L : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) ≃ₗ[ℤ]
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))}
    (hL : ∀ x y, Q (L x) (L y) = Q x y) (hg : 1 ≤ g) :
    ∃ Ψ : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ X, o.Preserves o Ψ ∧
      (L : Module.End ℤ _) = Surface.homeomorphHomology Ψ.toHomeomorph := by
  obtain ⟨T, oS, oT, d, -, hd, hoS, -, -⟩ := FloerTheory.AbsoluteGrading.exists_planeModel X hX
  obtain rfl : oS = o := Manifold.Orientation.ext fun x => (hoS x).trans (ho x).symm
  let Tg : Surface.ClosedOriented T.carrier g := ⟨oT, hX.of_homeomorph d.toHomeomorph⟩
  obtain ⟨t, ht, h⟩ := Checks.SymplecticRepresentation.exists_coordinates_closed Tg hg
  let D := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso (TopCat.isoOfHomeo (X := TopCat.of T.carrier)
      (Y := TopCat.of X) d.toHomeomorph.symm)).toLinearEquiv
  refine Checks.SymplecticRepresentation.mem_of_forall_mem_isometries hb
    (G := {F | ∃ Ψ : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ X, oS.Preserves oS Ψ ∧
      F = Surface.homeomorphHomology Ψ.toHomeomorph}) ?_ (T := D.toLinearMap ∘ₗ t)
      (D.surjective.comp ht) (fun A hA => ?_) hL
  · rintro _ ⟨Ψ, hΨ, rfl⟩ x y
    exact hQ.apply_map_diffeomorph hQ Ψ hΨ x y
  · obtain ⟨φ, hφ⟩ := h A hA
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    let f' : T.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ T.carrier :=
      ⟨f.1.toEquiv, Surface.contMDiff_of_mem_diffeoGroup f.2,
        Surface.contMDiff_symm_of_mem_diffeoGroup f.2⟩
    refine ⟨_, ⟨(d.trans f').trans d.symm, ?_, rfl⟩, fun v => ?_⟩
    · have h1 : oS.Preserves oT (⇑f' ∘ ⇑d) := fun x =>
        Manifold.Orientation.PreservesAt.comp (f.2.1.1.2.2 (d x)) (hd x)
          (f'.mdifferentiable (by simp) _) (d.mdifferentiable (by simp) _)
      exact fun x => Manifold.Orientation.PreservesAt.comp (f := ⇑f' ∘ ⇑d)
        (hd.diffeomorph_symm _) (h1 x) (d.symm.mdifferentiable (by simp) _)
          ((d.trans f').mdifferentiable (by simp) _)
    · have hsq : TopCat.ofHom (⟨d.symm, d.symm.continuous⟩ : C(T.carrier, X)) ≫
          TopCat.ofHom (((d.trans f').trans d.symm).toHomeomorph : C(X, X)) =
          TopCat.ofHom ((f : T.carrier ≃ₜ T.carrier) : C(T.carrier, T.carrier)) ≫
          TopCat.ofHom (⟨d.symm, d.symm.continuous⟩ : C(T.carrier, X)) :=
        TopCat.hom_ext (ContinuousMap.ext fun y => congrArg (fun z => d.symm (f' z))
          (d.apply_symm_apply y))
      have hF := congrArg (fun u => (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map u).hom (t v)) hsq
      simp only [CategoryTheory.Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at hF
      exact hF.trans (congrArg D (hφ v))

/-- **Symplectic bases are represented by cycles.** -/
theorem exists_isMarking [CompactSpace X] [ConnectedSpace X]
    (ho : ∀ x, o.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {b : Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))} (hb : Surface.IsSymplecticBasis o b) :
    ∃ c : Fin g ⊕ Fin g → C(Circle, X),
      IsMarking (fun k t => c (.inl k) (Circle.exp (2 * π * t)))
        (fun k t => c (.inr k) (Circle.exp (2 * π * t))) ∧ ∀ x, curveClass (c x) = b x := by
  have hg : Surface.genus X = g := by
    have h1 := Published2.Links.AttachingCircles.finrank_homology (isOfType_genus X)
    have h2 := (finrank_eq_card_basis b).symm.trans h1
    rw [Fintype.card_sum, Fintype.card_fin] at h2
    omega
  have hX : Surface.IsOfType X g 0 0 := hg ▸ isOfType_genus X
  obtain ⟨Q, hQ, hQb⟩ := hb
  obtain ⟨c₀, hc₀⟩ := exists_isPairedCurves hX
  obtain ⟨c, hc, hpos⟩ := exists_isPairedCurves_pos hc₀
  obtain ⟨b₁, hb₁⟩ := exists_basis_of_symplectic b Q (v := fun x => curveClass (c x))
    (apply_curveClass_of_isPairedCurves hX ho hQ hc hpos)
  rcases Nat.eq_zero_or_pos g with rfl | hg1
  · exact ⟨c, isMarking_of_isPairedCurves hc hpos hg, fun x => isEmptyElim x⟩
  have hiso : ∀ x y, Q (b₁.equiv b (.refl _) x) (b₁.equiv b (.refl _) y) = Q x y := by
    have h : Q.comp (b₁.equiv b (.refl _)).toLinearMap (b₁.equiv b (.refl _)).toLinearMap = Q :=
      LinearMap.ext_basis b₁ b₁ fun i j => by
        rw [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe, Basis.equiv_apply,
          Basis.equiv_apply, hb₁]
        exact (hQb i j).trans (apply_curveClass_of_isPairedCurves hX ho hQ hc hpos i j).symm
    exact LinearMap.congr_fun₂ h
  obtain ⟨Ψ, hΨ, hL⟩ := exists_diffeomorph_of_isometry hX ho hQ hQb hiso hg1
  refine ⟨fun x => ⟨Ψ ∘ c x, Ψ.continuous.comp (c x).continuous⟩,
    isMarking_of_isPairedCurves (hc.map ⟨Ψ, Ψ.continuous⟩ Ψ.contMDiff Ψ.injective
      (FloerAnalysis.MOV.injective_mfderiv Ψ)) (fun k s t hst => ?_) hg, fun x => ?_⟩
  · have hsm : ∀ x, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c x) := fun x =>
      Published2.SymplecticSystem.contMDiff_iff.2 (hc.contMDiff x)
    have h1 := Ψ.injective hst
    change 0 < (conj (HeegaardFloer.velocity (Ψ ∘ c (.inl k)) s) *
      HeegaardFloer.velocity (Ψ ∘ c (.inr k)) t).im
    rw [FloerAnalysis.MOV.velocity_comp (hsm _) Ψ.contMDiff,
      FloerAnalysis.MOV.velocity_comp (hsm _) Ψ.contMDiff, ← h1]
    refine (FloerAnalysis.MOV.im_conj_mul_apply _ _ _).ge.trans_lt' ?_
    exact mul_pos (FloerAnalysis.Surgery.det_mfderiv_pos_of_preserves ho ho (hΨ _))
      (hpos k s t h1)
  · have h1 := LinearMap.congr_fun hL (b₁ x)
    rw [LinearEquiv.coe_coe, Basis.equiv_apply, hb₁] at h1
    exact (Published2.Homology.map_curveClass ⟨Ψ, Ψ.continuous⟩ (c x)).symm.trans
      h1.symm

end TopologicalRecursion.MarkingClasses
