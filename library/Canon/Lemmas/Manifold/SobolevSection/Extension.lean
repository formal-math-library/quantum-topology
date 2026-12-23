/-
Extensions of differential operators to the Sobolev spaces of sections.
-/
import Canon.Lemmas.Manifold.DifferentialOperator.SobolevBasic
import Canon.Lemmas.Manifold.DifferentialOperator.Algebra

/-!
# Extensions to Sobolev spaces

The smooth sections are dense in `sobolevSections g 𝕜 F V k`. An operator `D` of order at most
`m` extends to a continuous linear map `Hᵏ⁺ᵐ → Hᵏ`, since the component at a test operator `Q`
is the component at `Q ∘ D`; the spaces of lower order contain those of higher order likewise.

## Main definitions

* `Manifold.sobolevExtension g k hD`: the extension of `D`.
* `Manifold.sobolevInclusion g hkl`: the map `Hˡ → Hᵏ` for `k ≤ l`.

## Main results

* `Manifold.eq_sobolevExtension`: uniqueness of extensions.
-/

open Bundle MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace 𝕜 (W x)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]

variable (n 𝕜 F V) in
/-- The test operators of `Hᵏ`: the operators of order at most `k` to functions. -/
abbrev SobolevTestOperator (k : ℕ) : Type _ :=
  {P : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) //
    IsDifferentialOperator k P}

variable [FiniteDimensional 𝕜 F] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  [FiniteDimensional 𝕜 F'] [∀ x, Module ℝ (W x)] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W (𝓡 n)]

/-- Two continuous maps on a Sobolev space that agree on smooth sections are equal. -/
theorem sobolevSections_ext {Z : Type*} [TopologicalSpace Z] [T2Space Z] {k : ℕ}
    {A B : sobolevSections g 𝕜 F V k → Z} (hA : Continuous A) (hB : Continuous B)
    (h : ∀ s, A (toSobolevSections g k s) = B (toSobolevSections g k s)) : A = B :=
  (denseRange_toSobolevSections g k).equalizer hA hB (funext h)

section pullback

variable {k l : ℕ} (τ : SobolevTestOperator n 𝕜 F' W k →
    SobolevTestOperator n 𝕜 F V l)
  {T : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}

/-- The map that takes the component at a test operator `Q` from the one at `τ Q`. -/
def sobolevPullback (hτ : ∀ Q, (τ Q).1 = Q.1 ∘ₗ T) :
    sobolevSections g 𝕜 F V l →L[𝕜] sobolevSections g 𝕜 F' W k :=
  ((ContinuousLinearMap.pi fun Q => ContinuousLinearMap.proj (τ Q)) ∘L
      (sobolevSections g 𝕜 F V l).subtypeL).codRestrict _ fun u => by
    refine map_mem_closure (f := fun v Q => v (τ Q))
      (continuous_pi fun Q => continuous_apply (τ Q)) u.2 ?_
    rintro _ ⟨s, rfl⟩
    exact ⟨T s, funext fun Q => by
      change smoothFunToL2 g (Q.1 (T s)) = smoothFunToL2 g ((τ Q).1 s)
      rw [hτ]; rfl⟩

/-- The pullback on smooth sections. -/
theorem sobolevPullback_toSobolevSections (hτ : ∀ Q, (τ Q).1 = Q.1 ∘ₗ T)
    (s : contMDiffSections (𝓡 n) 𝕜 F V) :
    sobolevPullback g τ hτ (toSobolevSections g l s) = toSobolevSections g k (T s) :=
  Subtype.ext (funext fun Q => by
    change smoothFunToL2 g ((τ Q).1 s) = smoothFunToL2 g (Q.1 (T s))
    rw [hτ]; rfl)

end pullback

/-- The extension of an operator of order at most `m` to `Hᵏ⁺ᵐ → Hᵏ`. -/
def sobolevExtension (k : ℕ) {m : ℕ}
    {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
    (hD : IsDifferentialOperator m D) :
    sobolevSections g 𝕜 F V (k + m) →L[𝕜] sobolevSections g 𝕜 F' W k :=
  sobolevPullback g (fun Q => ⟨Q.1 ∘ₗ D, Q.2.comp hD⟩) fun _ => rfl

/-- The extension agrees with the operator on smooth sections. -/
@[simp]
theorem sobolevExtension_toSobolevSections (k : ℕ) {m : ℕ}
    {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
    (hD : IsDifferentialOperator m D) (s : contMDiffSections (𝓡 n) 𝕜 F V) :
    sobolevExtension g k hD (toSobolevSections g (k + m) s) = toSobolevSections g k (D s) :=
  sobolevPullback_toSobolevSections g _ _ s

/-- A continuous extension is the extension. -/
theorem eq_sobolevExtension {k m : ℕ}
    {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
    (hD : IsDifferentialOperator m D)
    {A : sobolevSections g 𝕜 F V (k + m) →L[𝕜] sobolevSections g 𝕜 F' W k}
    (hA : ∀ s, A (toSobolevSections g (k + m) s) = toSobolevSections g k (D s)) :
    A = sobolevExtension g k hD :=
  ContinuousLinearMap.ext <| congrFun <| sobolevSections_ext g A.continuous
    (sobolevExtension g k hD).continuous fun s => by
      rw [hA, sobolevExtension_toSobolevSections]

/-- The extensions are additive in the operator. -/
theorem sobolevExtension_add {k m : ℕ}
    {D D₁ : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
    (hD : IsDifferentialOperator m D) (hD₁ : IsDifferentialOperator m D₁) :
    sobolevExtension g k (hD.add hD₁) = sobolevExtension g k hD + sobolevExtension g k hD₁ :=
  (eq_sobolevExtension g _ fun s => by simp).symm

/-- The extensions are homogeneous in the operator. -/
theorem sobolevExtension_smul {k m : ℕ}
    {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
    (hD : IsDifferentialOperator m D) (c : 𝕜) :
    sobolevExtension g k (hD.const_smul c) = c • sobolevExtension g k hD :=
  (eq_sobolevExtension g _ fun s => by simp).symm

/-- The map `Hˡ → Hᵏ` for `k ≤ l`. -/
def sobolevInclusion {k l : ℕ} (hkl : k ≤ l) :
    sobolevSections g 𝕜 F V l →L[𝕜] sobolevSections g 𝕜 F V k :=
  sobolevPullback g (T := LinearMap.id) (fun Q => ⟨Q.1, Q.2.mono hkl⟩) fun _ =>
    (LinearMap.comp_id _).symm

/-- The inclusion on smooth sections. -/
@[simp]
theorem sobolevInclusion_toSobolevSections {k l : ℕ} (hkl : k ≤ l)
    (s : contMDiffSections (𝓡 n) 𝕜 F V) :
    sobolevInclusion g hkl (toSobolevSections g l s) = toSobolevSections g k s :=
  sobolevPullback_toSobolevSections g _ _ s

/-- The extensions commute with the inclusions. -/
theorem sobolevInclusion_extension {k k' m : ℕ} (hk : k ≤ k')
    {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
    (hD : IsDifferentialOperator m D) (u : sobolevSections g 𝕜 F V (k' + m)) :
    sobolevExtension g k hD (sobolevInclusion g (Nat.add_le_add_right hk m) u) =
      sobolevInclusion g hk (sobolevExtension g k' hD u) :=
  congrFun (sobolevSections_ext g (A := fun u => sobolevExtension g k hD
      (sobolevInclusion g (Nat.add_le_add_right hk m) u))
    (B := fun u => sobolevInclusion g hk (sobolevExtension g k' hD u)) (by fun_prop) (by fun_prop)
    fun s => by simp) u

end Manifold
