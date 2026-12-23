/-
Values of the sewing tensors and linearity of the sewn series.
-/
import Canon.TopologicalTheories.ConformalBlocks.Sewing

/-!
# The sewn series

A pure sewing element is put at the two points, the first factor at the first, and being sewn at a
parameter is linear: the forms may be added, and the factor of the series scales the sewn form.

## Main results

* `FarTopology.ConformalBlocks.sewingTensor_of_eq_tmul`: a pure sewing element at `p` and `q`.
* `FarTopology.ConformalBlocks.IsSewnAt.add`, `FarTopology.ConformalBlocks.IsSewnAt.smul_factor`:
  linearity.
* `FarTopology.ConformalBlocks.IsSewnAt.apply_eq_zero`: from zero only zero is sewn.
-/

noncomputable section

open scoped TensorProduct Manifold
open BordismB CFT ModularFunctor

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ} {G : S.Glueing p q g S'} {γ : SewingFamily hN K} {l : S'.points → LevelLabel hN K}

/-- **A pure sewing element `a ⊗ b` is put at the points with `a` at `p` and `b` at `q`.** -/
theorem sewingTensor_of_eq_tmul (μ : LevelLabel hN K) (d : ℤ)
    (a : slModule hN μ.weight) (b : slModule hN (LabelSet.dual μ).weight) (hγ : γ μ d = a ⊗ₜ b)
    (u : ∀ i, slModule hN
      (pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i)) :
    haveI : DecidableEq
        (PointIndex (MarkedSurface.Labeled.mk S (G.label l μ)).toMarkedSurface m) :=
      Classical.decEq _
    sewingTensor G γ l μ d u = PiTensorProduct.tprod ℂ
      (Function.update (Function.update u (Sum.inl p)
        (moduleCast hN (congrArg LevelLabel.weight (G.label_left l μ).symm) a)) (Sum.inl q)
        (moduleCast hN (congrArg LevelLabel.weight (G.label_right l μ).symm) b)) := by
  rw [sewingTensor, hγ]
  rfl

variable {c : PointedCurve S m} {h : ℂ → ℂ} {t : ℝ}
  {Φ Φ' : FormFamily hN (labelWeight (MarkedSurface.Labeled.mk S' l))}
  {Ψ Ψ' : ∀ μ, FormFamily hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ)))}

/-- Sums of sewn forms are sewn from the sums. -/
theorem IsSewnAt.add (H : IsSewnAt G γ h t l c Φ Ψ) (H' : IsSewnAt G γ h t l c Φ' Ψ') :
    IsSewnAt G γ h t l c (Φ + Φ') fun μ => Ψ μ + Ψ' μ := by
  intro c' hpl u' u hu hk
  have h1 := (H c' hpl u' u hu hk).add (H' c' hpl u' u hu hk)
  exact h1.congr_fun fun i => mul_add _ _ _

/-- **The factor of the series scales the sewn form.** -/
theorem IsSewnAt.smul_factor (H : IsSewnAt G γ h t l c Φ Ψ) (r : ℂ) :
    IsSewnAt G γ (fun z => r * h z) t l c (r • Φ) Ψ := by
  intro c' hpl u' u hu hk
  have h1 := (H c' hpl u' u hu hk).mul_left r
  exact h1.congr_fun fun i => by
    simp only [sewnTerm, sewingCoefficient]
    ring

/-- **A form sewn from zero ones vanishes on the plumbed curves**, on every tensor that has
compatible tensors. -/
theorem IsSewnAt.apply_eq_zero (H : IsSewnAt G γ h t l c Φ fun _ => 0)
    {c' : PointedCurve S' m} (hpl : PointedCurve.IsPlumbed G c t c')
    {u' : ∀ i, slModule hN (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S' l)) i)}
    {u : ∀ μ i, slModule hN
      (pointWeight hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i)}
    (hu : ∀ μ (y : S'.points) (x : S.points) (hx : G.collapse y = x),
      moduleCast hN
        (w' := pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S' l)) (Sum.inl y))
        (congrArg LevelLabel.weight (G.label_collapse l μ y x hx)) (u μ (Sum.inl x)) =
          u' (Sum.inl y))
    (hk : ∀ μ k, u μ (Sum.inr k) = u' (Sum.inr k)) :
    Φ m c' (PiTensorProduct.tprod ℂ u') = 0 :=
  (H c' hpl u' u hu hk).unique (hasSum_zero.congr_fun fun _ => mul_zero _)

end FarTopology.ConformalBlocks

end
