import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ReciprocalSurgeryDehn
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeFillingGroup
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Manifold.Casson.ReciprocalSurgery
import Canon.Other.Proofs.Manifold.HomologySphere

/-!
# Surgeries with coefficient `1 / n` on homology spheres are homology spheres

The surgery is a Dehn filling along `μ + n λ`, so its group is a quotient of the group of the
complement in which that slope dies. The longitude is null-homologous and the meridian generates
the homology of the complement, so the first homology of the result vanishes.

## Main results

* `Canon.IsReciprocalGluing.isIntegralHomologySphere`
-/

noncomputable section

open Topology Module
open scoped Manifold ContDiff

namespace Canon

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
  {K : Set M} {n : ℤ} {τ : Circle × ℂ → M} {σ : Circle × ℂ → N} {ψ : M → N}

/-- In first homology of the complement the slope `p μ + q λ` of a Seifert-framed tube is
`p μ`. -/
theorem map_slopeLoopClass_of_isSeifertFramed {X : Type*} [TopologicalSpace X]
    {τ : SolidTorus → X} (hτ : IsTube τ) (hS : IsSeifertFramed τ) {A : Type*} [CommGroup A]
    (ψ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusInCompl (1, 1)) →* A) (p q : ℤ) :
    ψ (hτ.slopeLoopClass p q) = ψ (hτ.slopeLoopClass 1 0) ^ p := by
  obtain ⟨_, hnull⟩ := hS
  have e : FundamentalGroup.mapOfEq hτ.torusInCompl (y := hτ.torusInCompl 1) rfl
      (torusBaseClass 0 1) = curveClass hτ.longitudeLoop :=
    mapOfEq_torusBaseClass hτ.torusInCompl hτ.longitudeLoop 0 1
      (fun z => by simp [IsTube.longitudeLoop, torusCurve]; rfl) rfl
  have h01 : Abelianization.of (hτ.slopeLoopClass 0 1) = 1 := by
    have h : abelianizedClass (curveClass hτ.longitudeLoop) = 0 := hnull
    rw [← e] at h
    exact Additive.ofMul.injective h
  have hψ : ψ (hτ.slopeLoopClass 0 1) = 1 := by
    rw [← Abelianization.lift_apply_of ψ (hτ.slopeLoopClass 0 1), h01, map_one]
  rw [hτ.slopeLoopClass_zpow, map_mul, map_zpow, map_zpow, hψ, one_zpow, mul_one]

/-- A homomorphism to the permutations of a commutative group with values in translations fixes
`1` when its source has trivial abelianisation. -/
theorem _root_.MonoidHom.apply_one_eq_one_of_perfect {H A : Type*} [Group H] [CommGroup A]
    [Subsingleton (Additive (Abelianization H))] (Ψ : H →* Equiv.Perm A)
    (hran : ∀ a, ∃ c, Ψ a = Equiv.mulRight c) (h : H) : Ψ h 1 = 1 := by
  let val : H →* A :=
    { toFun := fun a => Ψ a 1
      map_one' := by simp only [map_one]; exact Equiv.Perm.one_apply 1
      map_mul' := fun a b => by
        obtain ⟨c₁, hc₁⟩ := hran a
        obtain ⟨c₂, hc₂⟩ := hran b
        rw [map_mul, hc₁, hc₂]
        simp [mul_comm] }
  have h1 : Abelianization.of h = 1 := Additive.ofMul.injective (Subsingleton.elim _ _)
  show val h = 1
  rw [← Abelianization.lift_apply_of val h, h1, map_one]

/-- In an integral homology sphere a homomorphism of the group of a knot complement to a
commutative group is trivial when it kills the meridian: it extends to the group of the
manifold. -/
theorem IsTube.eq_one_of_meridian_of_homologySphere {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] (hX : IsIntegralHomologySphere X)
    {τ : SolidTorus → X} (hτ : IsTube τ) {A : Type*} [CommGroup A]
    (χ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusInCompl (1, 1)) →* A)
    (hχ : χ (hτ.slopeLoopClass 1 0) = 1) : χ = 1 := by
  have := hX.isClosedManifold.t2Space
  have := hX.connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X
  obtain ⟨Ψ, hΨ, hran⟩ := hτ.exists_perm_surgery_range hτ.isDehnFillingBy_meridian
    (p := 1) (q := 0) (hpq := isCoprime_one_left) rfl (EuclideanSpace ℝ (Fin 3)) χ hχ
  refine MonoidHom.ext fun c => ?_
  obtain ⟨m, hm⟩ := hΨ c
  have := hX.subsingleton_firstHomology (Subtype.val (hτ.isTubeFamily.boundaryTorus () (1, 1)))
  have hone := Ψ.apply_one_eq_one_of_perfect
    (fun a => (hran a).imp' (fun c => (χ c)⁻¹) fun _ h => h) m
  simpa [hm] using hone

/-- The result of a surgery with coefficient `1 / n` on a knot in an integral homology sphere is
an integral homology sphere, when it is compact and Hausdorff. -/
theorem IsReciprocalGluing.isIntegralHomologySphere [CompactSpace N] [T2Space N]
    (h : IsReciprocalGluing o o' K n τ σ ψ) (hM : IsIntegralHomologySphere M) :
    IsIntegralHomologySphere N := by
  have := hM.isClosedManifold.compactSpace
  have := hM.isClosedManifold.t2Space
  have := hM.connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨hτ, hnull⟩ := id h.tube
  set τ' : SolidTorus → M := fun p => τ (p.1, p.2) with hτ'
  have hT : IsTube τ' := ⟨τ, hτ.isOpenEmbedding, fun _ => rfl⟩
  have hS : IsSeifertFramed τ' := by
    refine ⟨hT, ?_⟩
    have hK : K = tubeCore τ' := hτ.tubeCore_eq.symm
    subst hK
    exact hnull
  obtain ⟨hfam, j, g, hf₀⟩ := h.isDehnSurgery
  have hf : IsDehnFillingBy (M := knotExterior τ')
      (fun _ : Unit => hT.isTubeFamily.boundaryTorus ())
      (fun _ => Slope.ofCoprime 1 n isCoprime_one_left) j g := hf₀
  have := hT.pathConnectedSpace_knotExterior
  have hpc : PathConnectedSpace N := hf.pathConnectedSpace
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  let x₀ : N := j (hT.isTubeFamily.boundaryTorus () (1, 1))
  obtain ⟨Φ, hΦs, hΦ⟩ :
      ∃ Φ : FundamentalGroup ↥(tubeCore τ')ᶜ (hT.torusInCompl (1, 1)) →* FundamentalGroup N x₀,
        Function.Surjective Φ ∧ Φ (hT.slopeLoopClass 1 n) = 1 :=
    hT.exists_hom_surgery hf (p := 1) (q := n) (hpq := isCoprime_one_left) rfl
  have hab : Subsingleton (Abelianization (FundamentalGroup N x₀)) := by
    set χ := (Abelianization.of (G := FundamentalGroup N x₀)).comp Φ with hχ
    have hχ1 : χ (hT.slopeLoopClass 1 0) = 1 := by
      have h1 : χ (hT.slopeLoopClass 1 n) = 1 :=
        (congrArg (Abelianization.of (G := FundamentalGroup N x₀)) hΦ).trans (map_one _)
      rwa [map_slopeLoopClass_of_isSeifertFramed hT hS, zpow_one] at h1
    have htriv := hT.eq_one_of_meridian_of_homologySphere hM χ hχ1
    refine ⟨fun a b => ?_⟩
    suffices ∀ a : Abelianization (FundamentalGroup N x₀), a = 1 by rw [this a, this b]
    intro a
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨d, rfl⟩ := hΦs c
    show χ d = 1
    rw [htriv]; rfl
  refine ⟨⟨⟨inferInstance, inferInstance, inferInstance, manifoldInterior_eq_univ_of_chartedSpace⟩,
    inferInstance, isOrientableManifold_of_manifoldOrientation o'⟩, fun x => ?_⟩
  have : Subsingleton (Abelianization (FundamentalGroup N x)) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath x x₀)).abelianizationCongr.injective.subsingleton
  exact Additive.toMul.injective.subsingleton

end Canon

end
