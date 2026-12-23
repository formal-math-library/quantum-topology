/-
Gauge transformations by a Lie group and by a group of matrices.
-/
import Canon.Gauge.GaugeEquivalence
import Canon.Gauge.LieGaugeTransform

/-!
# Gauge transformations by a Lie group and by a group of matrices

A connection on a trivial bundle with group `G` is a one-form with values in the Lie algebra of `G`,
and one with values in an algebra of matrices when `G` consists of matrices. The transformation
`g⁻¹ A g + g⁻¹ dg` is written in both ways, and the second is the first seen in the matrices.

## Main results

* `SharedLemmasB.mfderiv_gaugeTransform`: a representation carries the one formula to the other.
* `SharedLemmasB.carries_iff_gaugeTransform_eq`: for a Lie group of matrices the two notions agree.
-/

noncomputable section

open scoped Manifold ContDiff

namespace SharedLemmasB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] {𝔸 : Type*}
  [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The derivative of a map into an algebra followed by a continuous linear map. -/
theorem mfderiv_linear {f : G → 𝔸} {a : G} (hf : ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ f a) (L : 𝔸 →L[ℝ] 𝔸)
    (w : E) : (mfderiv I 𝓘(ℝ, 𝔸) (fun b => L (f b)) a : E →L[ℝ] 𝔸) w =
      L ((mfderiv I 𝓘(ℝ, 𝔸) f a : E →L[ℝ] 𝔸) w) :=
  congrArg (fun T => T w)
    (L.hasMFDerivAt.comp a (hf.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv

/-- The derivative of a map into an algebra after a map of manifolds. -/
theorem mfderiv_after {f : M → G} {r : G → 𝔸} {x : M} {a : G} (ha : f x = a)
    (hr : ContMDiff I 𝓘(ℝ, 𝔸) ∞ r) (hf : ContMDiffAt J I ∞ f x) (v : E') :
    (mfderiv I 𝓘(ℝ, 𝔸) r a : E →L[ℝ] 𝔸) ((mfderiv J I f x : E' →L[ℝ] E) v) =
      (mfderiv J 𝓘(ℝ, 𝔸) (fun y => r (f y)) x : E' →L[ℝ] 𝔸) v := by
  subst ha
  exact congrArg (fun T => T v) (mfderiv_comp x (hr.contMDiffAt.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))).symm

variable [Group G] [LieGroup I ∞ G] [IsManifold J ∞ M] {ρ : G →* 𝔸}

/-- A smooth representation `ρ` of a Lie group in an algebra carries the gauge transformation of a
connection with values in the Lie algebra to the formula `g⁻¹ A g + g⁻¹ dg` in the algebra. -/
theorem mfderiv_gaugeTransform (hρ : ContMDiff I 𝓘(ℝ, 𝔸) ∞ ρ)
    (A : ∀ x : M, TangentSpace J x →L[ℝ] GroupLieAlgebra I G) (g : C^∞⟮J, M; I, G⟯) (x : M)
    (v : TangentSpace J x) :
    NormedSpace.fromTangentSpace _
        (mfderiv I 𝓘(ℝ, 𝔸) ρ 1 (LieGroup.gaugeTransform I J A g x v)) =
      ρ (g x)⁻¹ * NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ, 𝔸) ρ 1 (A x v)) * ρ (g x) +
        ρ (g x)⁻¹ * NormedSpace.fromTangentSpace (ρ (g x))
          (mfderiv J 𝓘(ℝ, 𝔸) (fun y => ρ (g y)) x v) := by
  have hg : ContMDiff I I ∞ fun h : G => (g x)⁻¹ * h := contMDiff_mul_left
  have h₁ := mfderiv_after (J := I) (f := fun h : G => (g x)⁻¹ * h * g x) (x := 1) (a := 1)
    (by simp) hρ ((contMDiff_mul_right (a := g x)).comp hg).contMDiffAt (A x v)
  have h₂ := mfderiv_after (J := I) (f := fun h : G => (g x)⁻¹ * h) (x := g x) (a := 1)
    (by simp) hρ hg.contMDiffAt ((mfderiv J I g x : E' →L[ℝ] E) v)
  have h₃ := mfderiv_linear (hρ.contMDiffAt (x := 1))
    (((ContinuousLinearMap.mul ℝ 𝔸).flip (ρ (g x))).comp (ContinuousLinearMap.mul ℝ 𝔸 (ρ (g x)⁻¹)))
    (A x v)
  have h₄ := mfderiv_linear (hρ.contMDiffAt (x := g x)) (ContinuousLinearMap.mul ℝ 𝔸 (ρ (g x)⁻¹))
    ((mfderiv J I g x : E' →L[ℝ] E) v)
  have h₅ := mfderiv_after (x := x) rfl hρ (g.contMDiff x) v
  have e₁ : (fun h : G => ρ ((g x)⁻¹ * h * g x)) = fun h => ρ (g x)⁻¹ * ρ h * ρ (g x) :=
    funext fun h => by rw [map_mul, map_mul]
  have e₂ : (fun h : G => ρ ((g x)⁻¹ * h)) = fun h => ρ (g x)⁻¹ * ρ h :=
    funext fun h => map_mul _ _ _
  rw [e₁] at h₁
  rw [e₂] at h₂
  exact (map_add (mfderiv I 𝓘(ℝ, 𝔸) ρ 1 : E →L[ℝ] 𝔸) _ _).trans (congrArg₂ (· + ·) (h₁.trans h₃)
    ((h₂.trans h₄).trans (congrArg (ρ (g x)⁻¹ * ·) h₅)))

/-- For a Lie group of matrices, one whose inclusion `ρ` has an injective differential, the map `g`
transforms the connection `A` into `A'` exactly when it carries the matrices of `A` to those
of `A'`. -/
theorem carries_iff_gaugeTransform_eq (hρ : ContMDiff I 𝓘(ℝ, 𝔸) ∞ ρ)
    (hi : Function.Injective (mfderiv I 𝓘(ℝ, 𝔸) ρ 1)) {S : Submonoid 𝔸}
    {B B' : Gauge.Connection J M S} {A A' : ∀ x : M, TangentSpace J x →L[ℝ] GroupLieAlgebra I G}
    (hB : ∀ x v, B x ![v] = NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ, 𝔸) ρ 1 (A x v)))
    (hB' : ∀ x v, B' x ![v] = NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ, 𝔸) ρ 1 (A' x v)))
    {g : C^∞⟮J, M; I, G⟯} {g' : Gauge.GaugeTransformation J M S} (hg : ∀ x, g' x = ρ (g x)) :
    g'.Carries B B' ↔ LieGroup.gaugeTransform I J A g = A' := by
  have hr : ∀ x, Ring.inverse (g' x) = ρ (g x)⁻¹ := fun x => by
    rw [hg]
    exact Ring.inverse_unit (⟨ρ (g x), ρ (g x)⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
      by rw [← map_mul, inv_mul_cancel, map_one]⟩ : 𝔸ˣ)
  have hf : g'.toFun = fun y => ρ (g y) := funext hg
  have h : ∀ x v, Ring.inverse (g' x) * B x ![v] * g' x + Ring.inverse (g' x) *
      NormedSpace.fromTangentSpace (g' x) (mfderiv J 𝓘(ℝ, 𝔸) g' x v) =
        NormedSpace.fromTangentSpace _
          (mfderiv I 𝓘(ℝ, 𝔸) ρ 1 (LieGroup.gaugeTransform I J A g x v)) := fun x v => by
    rw [mfderiv_gaugeTransform hρ, hr, hB, hf]
  constructor
  · intro hc
    funext x
    ext1 v
    exact hi ((h x v).symm.trans ((hc x v).symm.trans (hB' x v)))
  · rintro rfl x v
    exact (hB' x v).trans (h x v).symm

end SharedLemmasB

end
