/-
Polar families with diagonal values joining two polar kernels.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Family.Existence
import Canon.Lemmas.StatementNotions.AxelrodSinger.DiagonalValues
import Canon.Lemmas.StatementNotions.AxelrodSinger.LoopPrimitive

/-!
# Families joining two polar kernels

Around an acyclic flat connection any two polar kernels, for the two ends of a smooth path of
framings with connection data, are the ends of a polar family with diagonal values, whose diagonal
part joins those of the kernels.  No contraction is asked to vanish.

## Main results

* `StatementNotions.AxelrodSinger.exists_isLoopFamily_of_sections`: the family, given parallel
  sections.
* `StatementNotions.AxelrodSinger.exists_isLoopFamily_joining`: the family of a framed flat bundle.
-/

open MulOpposite Set Filter Manifold Module Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology
open Manifold3.KKT (familyModel)

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {B : LinearMap.BilinForm ℝ E}
  {τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
  {hτ₀ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i p => τ 0 p (EuclideanSpace.single i 1)) univ}
  {hτ₁ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i p => τ 1 p (EuclideanSpace.single i 1)) univ}
  {L₀ L₁ : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ₀ ρ₁ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}

omit [LieGroup I ∞ G] [FiniteDimensional ℝ E] in
/-- The negative of a positive form on a space with a vector has no orthonormal basis, so every
contraction with the bracket vanishes there. -/
theorem hasZeroContraction_neg {X V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (hB : ∀ x, x ≠ 0 → 0 < B x x)
    (ρ : X → V [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) : HasZeroContraction I G (-B) ρ := by
  intro b hb p v a
  have h1 : -B (b a) (b a) = 1 := by simpa using hb a a
  linarith [hB (b a) (b.ne_zero a)]

omit [CompactSpace M] in
/-- **The odd part of a closed form with the polar value on the face**: its negative is a polar
family for the negative inner product. -/
theorem isPolarFamily_neg_familyAntisymm
    {Ω : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    {ρ : ℝ × P.E → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    (hd : IsFamilyData o τ α)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ 0 p (EuclideanSpace.single i 1)) univ)
    (hB : ∀ x y, B x y = B y x) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (he : ∀ (t : ℝ) (a b : G) (p q : P.E) (v : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 3)
      × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E), Ω t (op a • p) (op b • q) v ξ ζ =
        Ω t p q v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G b ζ))
    (hsc : ∀ (U W : Set M) (s t : M → P.E), IsParallelSection Θ U s → IsParallelSection Θ W t →
      ∀ ξ ζ : E, Manifold.IsSmoothFormOn familyModel (univ ×ˢ ((U ×ˢ W) ∩ distinctPairs M))
          (familyPairComponent Ω s t ξ ζ) ∧
        ∀ z ∈ (univ : Set ℝ) ×ˢ ((U ×ˢ W) ∩ distinctPairs M),
          Manifold.extDeriv familyModel (familyPairComponent Ω s t ξ ζ) z = 0)
    (hρe : ∀ (t : ℝ) (a : G) (p : P.E) (v : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      ρ (t, op a • p) v ξ ζ = ρ (t, p) v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G a ζ))
    (hv : ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ (ξ ζ : E) (x₀ : M),
      HasFaceValue familyModel (familyChartPair x₀) (univ ×ˢ chartPairDomain x₀ U) familyDepth
        familyFace (familyPairComponent Ω s s ξ ζ) fun q =>
          (show (ℝ × PolarSpace) [⋀^Fin 2]→L[ℝ] ℝ from
            Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) (𝓘(ℝ, ℝ).prod (𝓡 3)) (familyPlace x₀)
              (familyDiagComponent ρ s ξ ζ) q) -
            B ξ ζ • angularForm (fun q => framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2))
              (familyConnection α x₀) q) :
    IsPolarFamily Θ (-B) τ α (-familyAntisymm Ω) (-diagonalAntisymm ρ) := by
  have hneg : ∀ (s t : M → P.E) (ξ ζ : E),
      familyPairComponent (-Ω) s t ξ ζ = (-1 : ℝ) • familyPairComponent Ω s t ξ ζ := fun s t ξ ζ =>
    funext fun z => ContinuousAlternatingMap.ext fun v => (neg_one_mul (Ω z.1 _ _ v ξ ζ)).symm
  have hpolar : IsPolarFamily Θ (-B) τ α (familyAntisymm (-Ω)) (diagonalAntisymm (-ρ)) := by
    refine isPolarFamily_familyAntisymm hd hτ (fun x y => congrArg Neg.neg (hB x y))
      (fun t a b p q v ξ ζ => congrArg Neg.neg (he t a b p q v ξ ζ)) (fun U W s t hs ht ξ ζ => ?_)
      (fun t a p v ξ ζ => congrArg Neg.neg (hρe t a p v ξ ζ)) (hasZeroContraction_neg hpos _)
      fun U s hs ξ ζ x₀ => ?_
    · obtain ⟨h1, h2⟩ := hsc U W s t hs ht ξ ζ
      rw [hneg]
      refine ⟨h1.smul _, fun z hz => ?_⟩
      rw [Manifold.extDeriv_smul, Pi.smul_apply, h2 z hz, smul_zero]
    · rw [hneg]
      refine ((hv U s hs ξ ζ x₀).smul (-1 : ℝ)).congr_value fun q _ _ => ?_
      refine congrArg (fun A : (ℝ × PolarSpace) [⋀^Fin 2]→L[ℝ] ℝ =>
        A.compContinuousLinearMap familyFace) (ContinuousAlternatingMap.ext fun u => ?_)
      simp only [Pi.smul_apply]
      generalize angularForm (fun q => framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2))
        (familyConnection α x₀) q = A₁
      have hp : ∀ η : (y : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) y [⋀^Fin 2]→L[ℝ] ℝ,
          Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) (𝓘(ℝ, ℝ).prod (𝓡 3)) (familyPlace x₀) η q u =
            η (familyPlace x₀ q) fun i => mfderiv 𝓘(ℝ, ℝ × PolarSpace) (𝓘(ℝ, ℝ).prod (𝓡 3))
              (familyPlace x₀) q (u i) := fun η => Manifold.pullback_apply ..
      show -1 * (Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) (𝓘(ℝ, ℝ).prod (𝓡 3)) (familyPlace x₀)
            (familyDiagComponent ρ s ξ ζ) q u - B ξ ζ * A₁ u) =
        Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) (𝓘(ℝ, ℝ).prod (𝓡 3)) (familyPlace x₀)
          (familyDiagComponent (-ρ) s ξ ζ) q u - -B ξ ζ * A₁ u
      rw [hp, hp]
      show _ = -familyDiagComponent ρ s ξ ζ (familyPlace x₀ q) (fun i => mfderiv
        𝓘(ℝ, ℝ × PolarSpace) (𝓘(ℝ, ℝ).prod (𝓡 3)) (familyPlace x₀) q (u i)) - _
      ring
  have h1 : familyAntisymm (-Ω) = -familyAntisymm Ω := by
    funext t p q
    ext v ξ ζ
    show 2⁻¹ * (-Ω t p q v ξ ζ - -Ω t q p _ ζ ξ) = -(2⁻¹ * (Ω t p q v ξ ζ - Ω t q p _ ζ ξ))
    ring
  have h2 : diagonalAntisymm (-ρ) = -diagonalAntisymm ρ := by
    funext x
    ext v ξ ζ
    show 2⁻¹ * (-ρ x v ξ ζ - -ρ x v ζ ξ) = -(2⁻¹ * (ρ x v ξ ζ - ρ x v ζ ξ))
    ring
  rwa [h1, h2] at hpolar

/-- **Two polar kernels are joined by a polar family with diagonal values.** -/
theorem exists_isLoopFamily_of_sections
    (hsec : ∀ x : M, ∃ (U : Set M) (s : M → P.E), IsParallelSection Θ U s ∧ x ∈ U)
    (hΘ : IsAcyclic Θ)
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B)
    (hd : IsFamilyData o τ α) (hα₀ : ∀ x v, α (0, x) (0, v) = frameConnectionVector hτ₀ x v)
    (hα₁ : ∀ x v, α (1, x) (0, v) = frameConnectionVector hτ₁ x v)
    (hL₀ : IsPolarKernel Θ B (τ 0) hτ₀ L₀ ρ₀) (hL₁ : IsPolarKernel Θ B (τ 1) hτ₁ L₁ ρ₁) :
    ∃ Ω ρ, IsLoopFamily Θ B τ α Ω ρ ∧
      (∀ p q, P.proj p ≠ P.proj q →
        familySlice Ω 0 p q = L₀ p q ∧ familySlice Ω 1 p q = L₁ p q) ∧
      ∀ (p : P.E) (v : Fin 2 → EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
        ρ (0, p) (fun i => (0, v i)) ξ ζ = ρ₀ p v ξ ζ ∧
          ρ (1, p) (fun i => (0, v i)) ξ ζ = ρ₁ p v ξ ζ := by
  obtain ⟨C⟩ := nonempty_collar hτ₀
  obtain ⟨χ, hχ, hχs, hχ1⟩ := exists_diagonalCutoff M
    ((Collar.isOpen_transportDomain (C := C) (Θ := Θ)).inter C.isOpen_near)
    fun y => ⟨Collar.mem_transportDomain_self hsec y, C.mem_near_self y⟩
  have hχT : tsupport χ ⊆ C.transportDomain Θ := hχs.trans inter_subset_left
  obtain ⟨θ, hθ, hθd, hθs, hθ0, hθv⟩ :=
    exists_familyPrimitive hd hτ₀ hα₀ C hχ (hχs.trans inter_subset_right) hχ1
  obtain ⟨T, hT, hTv⟩ := C.exists_invariantTransport (Θ := Θ) B hB.2.2
  obtain ⟨hD, hDd, hDv⟩ :=
    C.hasDiagonalValue_difference hd hsec hα₁ hL₀ hL₁ hT hTv hχT hθ hθd hθs hθv
  set D := L₁ - L₀ +
    tensorPair T (Manifold.pullback ((𝓡 3).prod (𝓡 3)) familyModel (timeSlice 1) θ)
  have hσe : ∀ (a : G) (p : P.E) (v : Fin 2 → EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      (ρ₁ - ρ₀) (op a • p) v ξ ζ = (ρ₁ - ρ₀) p v (adjointMap I a ξ) (adjointMap I a ζ) :=
    fun a p v ξ ζ => congrArg₂ (· - ·) (hL₁.equivariant_rho a p v ξ ζ)
      (hL₀.equivariant_rho a p v ξ ζ)
  obtain ⟨μ, β, hμ, hμd, hμv, hβ, hβd⟩ := exists_primitive C hsec hΘ hB hD hDd hσe hDv
  set Ω := familyKernel L₀ D μ T θ
  set R := familyDiagonal ρ₀ (ρ₁ - ρ₀) β
  have hsc := fun (U W : Set M) (s t : M → P.E) (hs : IsParallelSection Θ U s)
      (ht : IsParallelSection Θ W t) =>
    C.familyKernel_smooth_closed hT hTv hχT hθ hθd hθs hL₀.isTwistedOn hL₀.isTwistedDerivOn hμ
      hμd hs ht
  have hpolar : IsPolarFamily Θ (-B) τ α (-familyAntisymm Ω) (-diagonalAntisymm R) := by
    refine isPolarFamily_neg_familyAntisymm hd hτ₀ (fun x y => hB.1.eq x y) hB.2.1
      (fun t a b p q v ξ ζ => ?_) hsc (fun t a p v ξ ζ => ?_)
      fun U s hs ξ ζ x₀ => C.hasFaceValue_familyKernel hTv hL₀ hμ hμd hμv hβ hβd hθv hs ξ ζ x₀
        (hsc U U s s hs hs ξ ζ).1
    · refine (familyKernel_apply ..).trans (Eq.trans ?_ (familyKernel_apply ..).symm)
      rw [P.proj_smul, P.proj_smul]
      exact congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
          (hL₀.isTwistedOn.equivariant a b p q _ ξ ζ)
          (congrArg (t * ·) (hD.equivariant a b p q _ ξ ζ)))
        (congrArg₂ (· - ·) (congrArg ((v 0).1 * ·) (hμ.equivariant a b p q _ ξ ζ))
          (congrArg ((v 1).1 * ·) (hμ.equivariant a b p q _ ξ ζ))))
        (congrArg (θ (t, (P.proj p, P.proj q)) v * ·) (hT a b p q ![] ξ ζ))
    · refine (familyDiagonal_apply ..).trans (Eq.trans ?_ (familyDiagonal_apply ..).symm)
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (hL₀.equivariant_rho a p _ ξ ζ)
          (congrArg (t * ·) (hσe a p _ ξ ζ)))
        (congrArg₂ (· - ·) (congrArg ((v 0).1 * ·) (hβ.equivariant a p _ ξ ζ))
          (congrArg ((v 1).1 * ·) (hβ.equivariant a p _ ξ ζ)))
  obtain ⟨Ω', hΩ', hoff⟩ := exists_isLoopFamily hpolar
  refine ⟨Ω', _, hΩ', fun p q hne => ?_, fun p v ξ ζ => ?_⟩
  · have h0 : ∀ p q, P.proj p ≠ P.proj q → familySlice Ω 0 p q = L₀ p q := fun p q h => by
      rw [familySlice_familyKernel, show (0 : ℝ) • D p q = 0 by ext v ξ ζ; exact zero_mul _,
        add_zero]
      refine sub_eq_self.2 ?_
      show (ContinuousLinearMap.toSpanSingleton ℝ (T p q ![])).compContinuousAlternatingMap
        (Manifold.pullback I₂ familyModel (timeSlice 0) θ (P.proj p, P.proj q)) = 0
      rw [hθ0 (P.proj p, P.proj q) h]
      ext v ξ ζ
      exact zero_mul _
    have h1 : ∀ p q, P.proj p ≠ P.proj q → familySlice Ω 1 p q = L₁ p q := fun p q h => by
      rw [familySlice_familyKernel, one_smul]
      show L₀ p q + (L₁ p q - L₀ p q + tensorPair T _ p q) - tensorPair T _ p q = _
      abel
    have hs : ∀ t, familySlice Ω' t p q = familySlice (familyAntisymm Ω) t p q := fun t =>
      congrArg (fun A : (ℝ × E₃ × E₃) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) =>
        A.compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ (E₃ × E₃))) (hoff t p q hne)
    rw [hs, hs]
    exact ⟨familySlice_familyAntisymm h0 hL₀.antisymm hne,
      familySlice_familyAntisymm h1 hL₁.antisymm hne⟩
  · have hR : ∀ (t : ℝ) (ξ ζ : E), R (t, p) (fun i => (0, v i)) ξ ζ =
        ρ₀ p v ξ ζ + t * (ρ₁ p v ξ ζ - ρ₀ p v ξ ζ) := fun t ξ ζ => by
      refine (familyDiagonal_apply ..).trans ?_
      show ρ₀ p v ξ ζ + t * (ρ₁ p v ξ ζ - ρ₀ p v ξ ζ) +
        ((0 : ℝ) * β p ![v 1] ξ ζ - (0 : ℝ) * β p ![v 0] ξ ζ) = _
      ring
    rw [diagonalAntisymm_apply, diagonalAntisymm_apply, hR, hR, hR, hR, hL₀.antisymm_rho p v ξ ζ,
      hL₁.antisymm_rho p v ξ ζ]
    constructor <;> ring

end General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G]

/-- **The polar family with diagonal values of a framed flat bundle**: around an acyclic flat
connection any two polar kernels are joined along every family of data between their framings. -/
theorem exists_isLoopFamily_joining (X : FramedFlatBundle 𝓘(ℝ, E) G) {B : LinearMap.BilinForm ℝ E}
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B)
    (hΘ : IsAcyclic (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩)
    {τ : ℝ → (p : X.manifold.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    {α : ℝ × X.manifold.carrier → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hd : IsFamilyData X.manifold.orientation τ α)
    {τ₀ τ₁ : (p : X.manifold.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    {hτ₀ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ₀ p (EuclideanSpace.single i 1)) univ}
    {hτ₁ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ₁ p (EuclideanSpace.single i 1)) univ}
    (h0 : τ 0 = τ₀) (h1 : τ 1 = τ₁)
    (hα₀ : ∀ x v, α (0, x) (0, v) = frameConnectionVector hτ₀ x v)
    (hα₁ : ∀ x v, α (1, x) (0, v) = frameConnectionVector hτ₁ x v)
    {L₀ L₁ : X.bundle.E → X.bundle.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    {ρ₀ ρ₁ : X.bundle.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    (hL₀ : IsPolarKernel (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ B τ₀ hτ₀
      L₀ ρ₀)
    (hL₁ : IsPolarKernel (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ B τ₁ hτ₁
      L₁ ρ₁) :
    ∃ Ω ρ, IsLoopFamily (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ B τ α Ω ρ ∧
      (∀ p q, X.bundle.proj p ≠ X.bundle.proj q →
        familySlice Ω 0 p q = L₀ p q ∧ familySlice Ω 1 p q = L₁ p q) ∧
      ∀ (p : X.bundle.E) (v : Fin 2 → EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
        familySlice Ω 0 p p (fun i => (v i, v i)) ξ ζ = ρ₀ p v ξ ζ ∧
          familySlice Ω 1 p p (fun i => (v i, v i)) ξ ζ = ρ₁ p v ξ ζ := by
  subst h0 h1
  obtain ⟨Ω, ρ, hΩ, hoff, hρ⟩ := exists_isLoopFamily_of_sections (fun x => by
    obtain ⟨p, rfl⟩ := X.bundle.surjective_proj x
    obtain ⟨U, s, -, hpU, hs, -⟩ := exists_isParallelSection (hP := X.isSmooth)
      ⟨X.form, X.mem_connections, X.isFlat⟩ p isOpen_univ (mem_univ _)
    exact ⟨U, s, hs, hpU⟩) hΘ hB hd hα₀ hα₁ hL₀ hL₁
  exact ⟨Ω, ρ, hΩ, hoff, fun p v ξ ζ =>
    ⟨(hΩ.diagonal 0 p (fun i => (0, v i)) ξ ζ).trans (hρ p v ξ ζ).1,
      (hΩ.diagonal 1 p (fun i => (0, v i)) ξ ζ).trans (hρ p v ξ ζ).2⟩⟩

end StatementNotions.AxelrodSinger

end
