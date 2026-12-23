/-
Bifolds carried by homeomorphisms.
-/
import Canon.InstantonFloer.Webs.Bifold
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Bifolds carried by homeomorphisms

A homeomorphism that is a local diffeomorphism in the charts at the free points carries a bifold
structure on a manifold with a singular set to one with the image of that set.  The charts keep
their domains and their changes, so a metric is carried along.

## Main definitions

* `StatementNotions.ConicalBifold.move`, `StatementNotions.ConicalBifold.moveMetric`: a bifold and a
  metric on it carried by a homeomorphism.

## Main result

* `StatementNotions.ConicalBifold.bijective_mfderiv_comp`: diffeomorphisms are such homeomorphisms.
-/

noncomputable section

namespace StatementNotions.ConicalBifold

open scoped Manifold ContDiff
open Set InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S S' : Set M}

/-- A bifold atlas carried by a homeomorphism that takes the singular set to `S'` and is a local
diffeomorphism in the charts at the free points. -/
def move (A : BifoldAtlas n I M S) (Θ : M ≃ₜ M) (hS : ∀ p, Θ p ∈ S' ↔ p ∈ S)
    (hs : ∀ i, ∀ x ∈ A.domain i, IsFree (A.axes i) x →
      ContMDiffAt 𝓘(ℝ, Coord n) I ∞ (Θ ∘ A.chart i) x ∧
        Function.Bijective (mfderiv 𝓘(ℝ, Coord n) I (Θ ∘ A.chart i) x)) :
    BifoldAtlas n I M S' where
  Index := A.Index
  axes := A.axes
  card_axes := A.card_axes
  domain := A.domain
  isOpen_domain := A.isOpen_domain
  stable_domain := A.stable_domain
  chart i := Θ ∘ A.chart i
  continuousOn_chart i := Θ.continuous.comp_continuousOn (A.continuousOn_chart i)
  isOpen_image i U hU hUd := by
    rw [image_comp]
    exact Θ.isOpenMap _ (A.isOpen_image i U hU hUd)
  chart_eq_iff i x hx y hy := Θ.injective.eq_iff.trans (A.chart_eq_iff i x hx y hy)
  chart_mem_iff i x hx := (hS _).trans (A.chart_mem_iff i x hx)
  exists_chart p := by
    obtain ⟨i, x, hx, e⟩ := A.exists_chart (Θ.symm p)
    exact ⟨i, x, hx, by rw [Function.comp_apply, e, Θ.apply_symm_apply]⟩
  contMDiffAt_chart i x hx hf := (hs i x hx hf).1
  bijective_mfderiv i x hx hf := (hs i x hx hf).2
  exists_lift i j x hx y hy h := by
    obtain ⟨U, ψ, hU, hxU, hUd, e, hm, hψ, hc⟩ := A.exists_lift i j x hx y hy (Θ.injective h)
    exact ⟨U, ψ, hU, hxU, hUd, e, hm, hψ, fun r hr => congrArg Θ (hc r hr)⟩

section

variable {A : BifoldAtlas n I M S} {Θ : M ≃ₜ M} {hS : ∀ p, Θ p ∈ S' ↔ p ∈ S}
  {hs : ∀ i, ∀ x ∈ A.domain i, IsFree (A.axes i) x →
    ContMDiffAt 𝓘(ℝ, Coord n) I ∞ (Θ ∘ A.chart i) x ∧
      Function.Bijective (mfderiv 𝓘(ℝ, Coord n) I (Θ ∘ A.chart i) x)}

/-- The changes of charts are kept. -/
theorem isLift_of_move {i j : A.Index} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (h : (move A Θ hS hs).IsLift i j U ψ) : A.IsLift i j U ψ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun r hr => Θ.injective (h.2.2.2.2 r hr)⟩

/-- A metric on the bifold carried by a homeomorphism. -/
def moveMetric (g : BifoldMetric A) : BifoldMetric (move A Θ hS hs) where
  gram := g.gram
  contDiffOn_gram := g.contDiffOn_gram
  posDef_gram := g.posDef_gram
  gram_lift i j U ψ h := g.gram_lift i j U ψ (isLift_of_move h)

end

/-- A diffeomorphism is a local diffeomorphism in the charts at the free points. -/
theorem bijective_mfderiv_comp (A : BifoldAtlas n I M S) (Θ : M ≃ₘ^∞⟮I, I⟯ M) (i : A.Index) :
    ∀ x ∈ A.domain i, IsFree (A.axes i) x →
      ContMDiffAt 𝓘(ℝ, Coord n) I ∞ (Θ.toHomeomorph ∘ A.chart i) x ∧
        Function.Bijective (mfderiv 𝓘(ℝ, Coord n) I (Θ.toHomeomorph ∘ A.chart i) x) := by
  intro x hx hf
  have h := A.contMDiffAt_chart i x hx hf
  refine ⟨Θ.contMDiff.contMDiffAt.comp x h, ?_⟩
  have e := mfderiv_comp x (Θ.contMDiff.mdifferentiableAt (by simp)) (h.mdifferentiableAt (by simp))
  rw [show (Θ.toHomeomorph ∘ A.chart i) = Θ ∘ A.chart i from rfl, e]
  exact (Θ.mfderivToContinuousLinearEquiv (by simp) (A.chart i x)).bijective.comp
    (A.bijective_mfderiv i x hx hf)

end StatementNotions.ConicalBifold

end
