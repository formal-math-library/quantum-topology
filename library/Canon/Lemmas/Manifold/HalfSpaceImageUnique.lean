/-
Immersed compact manifolds with boundary with one image differ by a diffeomorphism.
-/
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Uniqueness of an embedded manifold with boundary with a given image

An injective immersion of full dimension of a compact manifold with boundary has a left inverse
which is smooth on the image of a small open set, so two of them with the same image differ by a
diffeomorphism, and it preserves orientation if both do.

## Main results

* `Manifold.HalfSpace.exists_diffeomorph_of_range_eq`: the diffeomorphism.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.HalfSpace

variable {n : ℕ} [NeZero n] {A B X : Type*} [TopologicalSpace A] [CompactSpace A]
  [ChartedSpace (EuclideanHalfSpace n) A] [IsManifold (𝓡∂ n) ∞ A]
  [TopologicalSpace B] [CompactSpace B] [ChartedSpace (EuclideanHalfSpace n) B]
  [IsManifold (𝓡∂ n) ∞ B] [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace n) X] [IsManifold (𝓡∂ n) ∞ X] {j : A → X} {e : B → X}

omit [CompactSpace A] [IsManifold (𝓡∂ n) ∞ A] in
/-- A continuous lift of a smooth map through an injective immersion of full dimension is
smooth. -/
theorem contMDiff_lift (hes : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ e) (hei : Injective e)
    (hed : ∀ x, Injective (mfderiv (𝓡∂ n) (𝓡∂ n) e x)) (hjs : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ j)
    {d : A → B} (hd : ∀ x, e (d x) = j x) : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ d := by
  have hemb : IsEmbedding e := (hes.continuous.isClosedEmbedding hei).isEmbedding
  have hdc : Continuous d := hemb.continuous_iff.2
    (show Continuous (e ∘ d) by rw [show e ∘ d = j from funext hd]; exact hjs.continuous)
  intro x
  have hbij : Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) e (d x)) := by
    refine ⟨hed _, ?_⟩
    let D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv (𝓡∂ n) (𝓡∂ n) e (d x)
    exact (LinearMap.injective_iff_surjective (K := ℝ) (f := D.toLinearMap)).1 (hed _)
  obtain ⟨U, g, hUo, hxU, -, hleft, hg⟩ :=
    exists_contMDiffOn_leftInverse hes hbij (U₀ := univ) univ_mem
  have hmem : ∀ᶠ y in 𝓝 x, j y ∈ e '' U ∧ d y = g (j y) := by
    filter_upwards [hdc.continuousAt.eventually (hUo.mem_nhds hxU)] with y hy
    exact ⟨⟨d y, hy, hd y⟩, by rw [← hd y, hleft _ hy]⟩
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (hmem.mono fun y hy => hy.2)
  exact ((hg _ hmem.self_of_nhds.1).comp x (hjs x).contMDiffWithinAt
    (s := j ⁻¹' (e '' U)) fun y hy => hy).contMDiffAt (hmem.mono fun y hy => hy.1)

/-- Two injective immersions of full dimension of compact manifolds with boundary with the same
image differ by a diffeomorphism, which preserves orientation if they do. -/
theorem exists_diffeomorph_of_range_eq {o : Orientation (𝓡∂ n) A} {o' : Orientation (𝓡∂ n) B}
    {oX : Orientation (𝓡∂ n) X} (hjs : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ j) (hji : Injective j)
    (hjd : ∀ x, Injective (mfderiv (𝓡∂ n) (𝓡∂ n) j x)) (hjo : o.Preserves oX j)
    (hes : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ e) (hei : Injective e)
    (hed : ∀ x, Injective (mfderiv (𝓡∂ n) (𝓡∂ n) e x)) (heo : o'.Preserves oX e)
    (hr : range j = range e) :
    ∃ d : A ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ B, o.Preserves o' d ∧ ∀ x, e (d x) = j x := by
  have h₁ : ∀ x, ∃ y, e y = j x := fun x => hr.le (mem_range_self x)
  have h₂ : ∀ y, ∃ x, j x = e y := fun y => hr.ge (mem_range_self y)
  choose d hd using h₁
  choose d' hd' using h₂
  let D : A ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ B :=
    { toFun := d
      invFun := d'
      left_inv := fun x => hji ((hd' _).trans (hd x))
      right_inv := fun y => hei ((hd _).trans (hd' y))
      contMDiff_toFun := contMDiff_lift hes hei hed hjs hd
      contMDiff_invFun := contMDiff_lift hjs hji hjd hes hd' }
  refine ⟨D, fun x => ?_, hd⟩
  refine Orientation.PreservesAt.of_comp_left (g := e) (heo (D x)) ?_
    (hes.mdifferentiable (by simp) _) (D.mdifferentiable (by simp) x)
  rw [show e ∘ D = j from funext hd]
  exact hjo x

end Manifold.HalfSpace

end
