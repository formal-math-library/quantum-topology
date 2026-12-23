/-
Bounds of functions which give further unknowns and equations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PathMean
import Canon.Lemmas.SeibergWitten.VortexSurface.SignedSystem
import Canon.Lemmas.SeibergWitten.VortexSurface.UniformRules

/-!
# Bounds of the unknowns and equations of signed systems

The systems of a current have the unknowns and equations of its ends, moved in time, and those of
its middle. If they are bounded, then so are their parts.

## Main results

* `SeibergWitten.VortexSurface.FunctionBorder.IsBounded.left`,
  `SeibergWitten.VortexSurface.FunctionBorder.IsBounded.right`: parts of a list.
* `SeibergWitten.VortexSurface.IsSignedSystem.isBounded_of_mem`: the parts of a signed system.
-/

open Manifold Set SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {b c : FunctionBorder Y} {Ω Ω' : Set (ℝ × Y)}
  {K K' : ℝ}

namespace FunctionBorder.IsBounded

theorem mono (h : b.IsBounded e Ω K) (hΩ : Ω ⊆ Ω') (hK : K ≤ K') : b.IsBounded e Ω' K' :=
  fun f hf =>
    have ⟨h1, h2, a, h3⟩ := h f hf
    ⟨⟨h1.1, h1.2.1, h1.2.2.trans hΩ⟩, fun t y i => ⟨(h2 t y i).1.trans hK, (h2 t y i).2.trans hK⟩,
      a, fun t y h => ⟨(h3 t y h).1, (h3 t y h).2.trans (add_le_add_right hK a)⟩⟩

theorem left (h : (b.append c).IsBounded e Ω K) : b.IsBounded e Ω K := fun f hf => h f <|
  hf.imp (fun ⟨i, hi⟩ => ⟨i.castAdd c.m, (Fin.append_left _ _ i).trans hi⟩)
    fun ⟨i, hi⟩ => ⟨i.castAdd c.n, (Fin.append_left _ _ i).trans hi⟩

theorem right (h : (b.append c).IsBounded e Ω K) : c.IsBounded e Ω K := fun f hf => h f <|
  hf.imp (fun ⟨i, hi⟩ => ⟨i.natAdd b.m, (Fin.append_right _ _ i).trans hi⟩)
    fun ⟨i, hi⟩ => ⟨i.natAdd b.n, (Fin.append_right _ _ i).trans hi⟩

theorem of_double {v : Y → Fin 3 → ℝ} (h : (b.double v).IsBounded e Ω K) : b.IsBounded e Ω K := by
  have h0 {m : ℕ} (i : Fin m) : ∃ j : Fin (m * 2), j.divNat = i ∧ j.modNat = 0 :=
    ⟨finProdFinEquiv (i, 0), congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, (0 : Fin 2))),
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, (0 : Fin 2)))⟩
  refine fun f hf => h f (hf.imp (fun ⟨i, hi⟩ => ?_) fun ⟨i, hi⟩ => ?_) <;>
  · obtain ⟨j, hj, hj'⟩ := h0 i
    refine ⟨j, funext fun t => funext fun y => ?_⟩
    simp only [double, hj, hj', hi, if_true]

theorem of_move {a : ℝ} (h : (b.move a).IsBounded e univ K) : b.IsBounded e univ K := fun f hf => by
  have h1 : (fun t => f (t - a)) ∈ range (b.move a).unknown ∪ range (b.move a).equation :=
    hf.imp (fun ⟨i, hi⟩ => ⟨i, by rw [← hi]; rfl⟩) fun ⟨i, hi⟩ => ⟨i, by rw [← hi]; rfl⟩
  obtain ⟨h2, h3, d, h4⟩ := h _ h1
  have h5 : (fun t => (fun t => f (t - a)) (a + t)) = f := funext fun t => congrArg f (by ring)
  refine ⟨h5 ▸ h2.comp_add a, fun t y i => ?_, d - a, fun t y ht => ?_⟩
  · have h6 := h3 (a + t) y i
    rw [← pathDeriv_comp_add, h5, add_sub_cancel_left] at h6
    exact h6
  · have h6 := h4 (a + t) y (by rwa [add_sub_cancel_left])
    constructor <;> linarith [h6.1, h6.2]

end FunctionBorder.IsBounded

variable [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {r δ a s₀ : ℝ}

/-- Equations that can be solved with a constant can be solved with larger ones. -/
theorem IsBorderedOnto.mono {A φ φ₀ : ℝ → Y → ℍ[ℝ]} {θ : ℝ → ℝ} {X : Matrix (Fin b.n) (Fin b.m) ℝ}
    (h : IsBorderedOnto he u v r A φ φ₀ θ δ b X K) (hK : K ≤ K') :
    IsBorderedOnto he u v r A φ φ₀ θ δ b X K' := fun F y ε hF hε =>
  have ⟨W, s, hW, h1, h2⟩ := h F y ε hF hε
  ⟨W, s, hW, h1.trans (mul_le_mul_of_nonneg_right hK (add_nonneg (pathMean_nonneg _)
    (norm_nonneg _))), h2⟩

/-- The unknowns and equations of a signed system are bounded. -/
theorem IsSignedSystem.isBounded_of_mem
    {z : ℝ → MonopoleFloer.Field Y} {χ : ℝ → Y → ℝ} {c F F' F₁ : FunctionBorder Y} {ς : ℤ}
    {𝒮 : (ℝ → ℝ) → (b : FunctionBorder Y) → Matrix (Fin b.n) (Fin b.m) ℝ → Prop}
    (h : IsSignedSystem he u v r δ a s₀ K z χ c F F' F₁ ς 𝒮) :
    ∀ b ∈ ({translationBorder v χ, F, F', F₁, c} : Set (FunctionBorder Y)),
      b.IsBounded e univ K := by
  have h1 := (h.isBounded (h.before (s := s₀) (s' := s₀ + s₀) le_rfl le_rfl)).2.2.1
  have h2 := (h.isBounded (h.after (s := s₀) (s' := s₀) le_rfl le_rfl)).2.2.1
  rintro b (rfl | rfl | rfl | rfl | rfl)
  exacts [h1.left.left, h1.left.right.of_move, h1.right.of_move, h2.left.left.of_move,
    h2.left.right.of_double]

end SeibergWitten.VortexSurface
