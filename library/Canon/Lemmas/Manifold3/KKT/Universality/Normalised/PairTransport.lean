/-
Forms of pairs of points pulled back along a map applied to both points.
-/
import Canon.Lemmas.Manifold.Propagator.DirectionForm
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.PairPush

/-!
# Pull-back along a map applied to both points

A smooth map of three-manifolds, applied to both points, carries antisymmetric closed two-forms,
direction maps, their solid angles and forms vanishing on the diagonal back to such.

## Main results

* `Manifold.isSmoothFormOn_pullback_pairs`, `Manifold.extDeriv_pullback_pairs`,
  `Manifold.pullback_swap_pullback_pairs`: the forms.
* `Manifold.pullback_pairs_eq_add`, `Manifold.pullback_diag_pullback_pairs`,
  `Manifold.mfderiv_comp_pairs`: the decompositions.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E₃ M'] [IsManifold (𝓡 3) ∞ M'] {g : M' → M}
  {U : Set M'} (hg : ∀ x ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ g x)
  {η β : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ} {G : M × M → E₃}

include hg

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ M'] in
/-- The differential of the map of pairs. -/
theorem hasMFDerivAt_pairs {p : M' × M'} (hp : p ∈ U ×ˢ U) :
    HasMFDerivAt I₂ I₂ (Prod.map g g) p
      (((mfderiv (𝓡 3) (𝓡 3) g p.1).comp (ContinuousLinearMap.fst ℝ E₃ E₃)).prod
        ((mfderiv (𝓡 3) (𝓡 3) g p.2).comp (ContinuousLinearMap.snd ℝ E₃ E₃))) :=
  (((hg p.1 hp.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓡 3) p)).prodMk
    (((hg p.2 hp.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓡 3) p))

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ M'] in
/-- The values of a pull-back on pairs of vectors. -/
theorem pullback_pairs_apply {x y : M'} (hx : x ∈ U) (hy : y ∈ U) (a b a' b' : E₃) :
    pullback I₂ I₂ (Prod.map g g) η (x, y) ![(a, b), (a', b')] =
      η (g x, g y) ![(mfderiv (𝓡 3) (𝓡 3) g x a, mfderiv (𝓡 3) (𝓡 3) g y b),
        (mfderiv (𝓡 3) (𝓡 3) g x a', mfderiv (𝓡 3) (𝓡 3) g y b')] := by
  rw [pullback_apply, (hasMFDerivAt_pairs hg (p := (x, y)) ⟨hx, hy⟩).mfderiv]
  exact congrArg (η (g x, g y)) (funext fun i => by fin_cases i <;> rfl)

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ M'] in
/-- **Antisymmetry is carried back.** -/
theorem pullback_swap_pullback_pairs {x y : M'} (hx : x ∈ U) (hy : y ∈ U)
    (h : pullback I₂ I₂ Prod.swap η (g x, g y) = -η (g x, g y)) :
    pullback I₂ I₂ Prod.swap (pullback I₂ I₂ (Prod.map g g) η) (x, y) =
      -pullback I₂ I₂ (Prod.map g g) η (x, y) := by
  refine ext_pairs fun a b a' b' => ?_
  rw [pullback_swap_apply_pair, pullback_pairs_apply hg hy hx, ContinuousAlternatingMap.neg_apply,
    pullback_pairs_apply hg hx hy]
  exact (pullback_swap_apply_pair η (g x) (g y) _ _ _ _).symm.trans
    (congrArg (fun A : TangentSpace I₂ (g x, g y) [⋀^Fin 2]→L[ℝ] ℝ =>
      A ![(mfderiv (𝓡 3) (𝓡 3) g x a, mfderiv (𝓡 3) (𝓡 3) g y b),
        (mfderiv (𝓡 3) (𝓡 3) g x a', mfderiv (𝓡 3) (𝓡 3) g y b')]) h)

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ M'] in
/-- The differential of a direction map carried back, along the second point. -/
theorem mfderiv_comp_pairs {x : M'} (hx : x ∈ U)
    (hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E₃) (fun z => G (g x, z)) (g x)) (w : E₃) :
    mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => G (g x, g y)) x w =
      mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun z => G (g x, z)) (g x) (mfderiv (𝓡 3) (𝓡 3) g x w) := by
  rw [show (fun y => G (g x, g y)) = (fun z => G (g x, z)) ∘ g from rfl,
    mfderiv_comp x hG ((hg x hx).mdifferentiableAt (by simp))]
  rfl

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ M'] in
/-- **A decomposition is carried back.** -/
theorem pullback_pairs_eq_add {p : M' × M'} (hp : p ∈ U ×ˢ U)
    (hG : MDifferentiableAt I₂ 𝓘(ℝ, E₃) G (Prod.map g g p))
    (h : η (Prod.map g g p) = directionAngle I₂ G (Prod.map g g p) + β (Prod.map g g p)) :
    pullback I₂ I₂ (Prod.map g g) η p =
      directionAngle I₂ (G ∘ Prod.map g g) p + pullback I₂ I₂ (Prod.map g g) β p := by
  rw [← pullback_directionAngle_apply hG (hasMFDerivAt_pairs hg hp).mdifferentiableAt]
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [pullback_apply, ContinuousAlternatingMap.add_apply, h]

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ M'] in
/-- **Vanishing on the diagonal is carried back.** -/
theorem pullback_diag_pullback_pairs {x : M'} (hx : x ∈ U)
    (h : pullback (𝓡 3) I₂ (fun z : M => (z, z)) β (g x) = 0) :
    pullback (𝓡 3) I₂ (fun z : M' => (z, z)) (pullback I₂ I₂ (Prod.map g g) β) x = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hd' : ∀ (z : M') (w : E₃), mfderiv (𝓡 3) I₂ (fun z : M' => (z, z)) z w = (w, w) :=
    fun z w => congrArg (fun L : E₃ →L[ℝ] E₃ × E₃ => L w)
      (((hasMFDerivAt_id (I := 𝓡 3) z).prodMk (hasMFDerivAt_id (I := 𝓡 3) z)).mfderiv :)
  have hd : ∀ (z : M) (w : E₃), mfderiv (𝓡 3) I₂ (fun z : M => (z, z)) z w = (w, w) :=
    fun z w => congrArg (fun L : E₃ →L[ℝ] E₃ × E₃ => L w)
      (((hasMFDerivAt_id (I := 𝓡 3) z).prodMk (hasMFDerivAt_id (I := 𝓡 3) z)).mfderiv :)
  have h' := congrArg (fun A : TangentSpace (𝓡 3) (g x) [⋀^Fin 2]→L[ℝ] ℝ =>
    A fun i => mfderiv (𝓡 3) (𝓡 3) g x (v i)) h
  rw [pullback_apply, pullback_apply, (hasMFDerivAt_pairs hg (p := (x, x)) ⟨hx, hx⟩).mfderiv]
  rw [pullback_apply] at h'
  refine Eq.trans (congrArg (β (g x, g x)) (funext fun i => ?_)) h'
  erw [hd' x (v i), hd (g x) (mfderiv (𝓡 3) (𝓡 3) g x (v i))]
  rfl

/-- **Smoothness is carried back.** -/
theorem isSmoothFormOn_pullback_pairs {W : Set (M × M)} (hη : IsSmoothFormOn I₂ W η)
    {W' : Set (M' × M')} (hW' : IsOpen W') (hW'U : W' ⊆ U ×ˢ U)
    (hmap : MapsTo (Prod.map g g) W' W) :
    IsSmoothFormOn I₂ W' (pullback I₂ I₂ (Prod.map g g) η) :=
  hη.pullback hW' (fun p hp => (hg p.1 (hW'U hp).1).prodMap' (hg p.2 (hW'U hp).2)) hmap

/-- **Closedness is carried back.** -/
theorem extDeriv_pullback_pairs {W : Set (M × M)} (hη : IsSmoothFormOn I₂ W η)
    {W' : Set (M' × M')} (hW' : IsOpen W') (hW'U : W' ⊆ U ×ˢ U)
    (hmap : MapsTo (Prod.map g g) W' W) {p : M' × M'} (hp : p ∈ W')
    (hd : extDeriv I₂ η (Prod.map g g p) = 0) :
    extDeriv I₂ (pullback I₂ I₂ (Prod.map g g) η) p = 0 := by
  rw [hη.extDeriv_pullback hW' (fun q hq => (hg q.1 (hW'U hq).1).prodMap' (hg q.2 (hW'U hq).2))
    hmap hp]
  exact ContinuousAlternatingMap.ext fun v => by rw [pullback_apply, hd]; rfl

end Manifold

end
