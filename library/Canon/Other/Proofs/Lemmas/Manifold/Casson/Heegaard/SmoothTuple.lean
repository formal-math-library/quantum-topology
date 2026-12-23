import Canon.Other.Proofs.Lemmas.Manifold.Casson.WordDifferential
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth families of maps of tuples in `SU(2)`

A family of functions on tuples with values in `SU(2)` is smooth when its entries extend smoothly,
jointly with the parameter, to all tuples of matrices.

## Main definitions

* `Canon.CassonHeegaard.IsSmoothValue`, `Canon.CassonHeegaard.IsSmoothFamily`

## Main results

* `Canon.CassonHeegaard.isSmoothFamily_iff`
* `Canon.CassonHeegaard.isSmoothFamily_wordMap`, `Canon.CassonHeegaard.IsSmoothFamily.comp`
-/

noncomputable section

open Matrix Function
open scoped ContDiff Topology

namespace Canon.CassonHeegaard

variable {ι κ μ : Type*} [Fintype κ]

/-- The entries of the values extend smoothly, jointly in the parameter and the tuple. -/
def IsSmoothValue (φ : ℝ → SUTwoTuple κ → SUTwoGroup) : Prop :=
  ∃ F : ℝ × (κ → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ, ContDiff ℝ ∞ F ∧
    ∀ t u r c, F (t, entries u) r c = (φ t u : Matrix (Fin 2) (Fin 2) ℂ) r c

/-- Every member of the values is smooth. -/
def IsSmoothFamily (φ : ℝ → SUTwoTuple κ → SUTwoTuple ι) : Prop :=
  ∀ i, IsSmoothValue fun t u => φ t u i

/-- A smooth family has one smooth extension to tuples of matrices, and conversely. -/
theorem isSmoothFamily_iff [Fintype ι] {φ : ℝ → SUTwoTuple κ → SUTwoTuple ι} :
    IsSmoothFamily φ ↔
      ∃ F : ℝ → (κ → Fin 2 → Fin 2 → ℂ) → ι → Fin 2 → Fin 2 → ℂ,
        ContDiff ℝ ∞ (uncurry F) ∧ ∀ t u, F t (entries u) = entries (φ t u) := by
  constructor
  · intro h
    choose F hF hFφ using h
    exact ⟨fun t e i => F i (t, e), contDiff_pi.2 hF,
      fun t u => funext fun i => funext fun r => funext fun c => hFφ i t u r c⟩
  · rintro ⟨F, hF, hFφ⟩ i
    exact ⟨fun p => uncurry F p i, contDiff_pi.1 hF i,
      fun t u r c => congrFun (congrFun (congrFun (hFφ t u) i) r) c⟩

/-- A member of a smooth family extends differentiably at every tuple. -/
theorem IsSmoothFamily.exists_differentiableAt [Fintype ι] {φ : ℝ → SUTwoTuple κ → SUTwoTuple ι}
    (h : IsSmoothFamily φ) (t : ℝ) (u : SUTwoTuple κ) :
    ∃ F : (κ → Fin 2 → Fin 2 → ℂ) → ι → Fin 2 → Fin 2 → ℂ,
      DifferentiableAt ℝ F (entries u) ∧ ∀ᶠ x in 𝓝 u, F (entries x) = entries (φ t x) := by
  obtain ⟨F, hF, hFφ⟩ := isSmoothFamily_iff.1 h
  exact ⟨F t, ((hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _,
    .of_forall fun x => hFφ t x⟩

theorem isSmoothValue_const (A : SUTwoGroup) :
    IsSmoothValue (κ := κ) fun _ _ => A :=
  ⟨fun _ r c => (A : Matrix (Fin 2) (Fin 2) ℂ) r c, contDiff_const, fun _ _ _ _ => rfl⟩

theorem isSmoothValue_apply (k : κ) : IsSmoothValue fun _ (u : SUTwoTuple κ) => u k :=
  ⟨fun p => p.2 k, (contDiff_apply ℝ _ k).comp contDiff_snd, fun _ _ _ _ => rfl⟩

theorem IsSmoothValue.mul {φ ψ : ℝ → SUTwoTuple κ → SUTwoGroup} (hφ : IsSmoothValue φ)
    (hψ : IsSmoothValue ψ) : IsSmoothValue fun t u => φ t u * ψ t u := by
  obtain ⟨F, hF, hFφ⟩ := hφ
  obtain ⟨G, hG, hGψ⟩ := hψ
  refine ⟨fun p r c => ∑ m, F p r m * G p m c, contDiff_pi.2 fun r => contDiff_pi.2 fun c =>
    ContDiff.sum fun m _ => (contDiff_pi.1 (contDiff_pi.1 hF r) m).mul
      (contDiff_pi.1 (contDiff_pi.1 hG m) c), fun t u r c => ?_⟩
  simp only [hFφ, hGψ, coe_mul, Matrix.mul_apply]

theorem IsSmoothValue.inv {φ : ℝ → SUTwoTuple κ → SUTwoGroup} (hφ : IsSmoothValue φ) :
    IsSmoothValue fun t u => (φ t u)⁻¹ := by
  obtain ⟨F, hF, hFφ⟩ := hφ
  refine ⟨fun p r c => star (F p c r), contDiff_pi.2 fun r => contDiff_pi.2 fun c =>
    Complex.conjCLE.contDiff.comp (contDiff_pi.1 (contDiff_pi.1 hF c) r), fun t u r c => ?_⟩
  simp only [hFφ, coe_inv, Matrix.star_apply]

theorem isSmoothValue_lift (w : FreeGroup κ) :
    IsSmoothValue fun _ (u : SUTwoTuple κ) => FreeGroup.lift u w := by
  induction w using FreeGroup.induction_on with
  | C1 => simpa using isSmoothValue_const 1
  | of i => simpa using isSmoothValue_apply i
  | inv_of i h => simpa using h.inv
  | mul a b ha hb => simpa using ha.mul hb

/-- A word map is smooth. -/
theorem isSmoothFamily_wordMap (w : ι → FreeGroup κ) :
    IsSmoothFamily fun _ => wordMap w := fun i => isSmoothValue_lift (w i)

/-- Composites of smooth families are smooth. -/
theorem IsSmoothValue.comp [Fintype μ] {ψ : ℝ → SUTwoTuple μ → SUTwoGroup}
    {φ : ℝ → SUTwoTuple κ → SUTwoTuple μ} (hψ : IsSmoothValue ψ) (hφ : IsSmoothFamily φ) :
    IsSmoothValue fun t u => ψ t (φ t u) := by
  obtain ⟨G, hG, hGψ⟩ := hψ
  obtain ⟨F, hF, hFφ⟩ := isSmoothFamily_iff.1 hφ
  exact ⟨fun p => G (p.1, uncurry F p), hG.comp (contDiff_fst.prodMk hF),
    fun t u r c => by simp only [uncurry, hFφ, hGψ]⟩

/-- Composites of smooth families are smooth. -/
theorem IsSmoothFamily.comp [Fintype μ] {ψ : ℝ → SUTwoTuple μ → SUTwoTuple ι}
    {φ : ℝ → SUTwoTuple κ → SUTwoTuple μ} (hψ : IsSmoothFamily ψ) (hφ : IsSmoothFamily φ) :
    IsSmoothFamily fun t u => ψ t (φ t u) := fun i => (hψ i).comp hφ

/-- A smooth change of the parameter keeps a family smooth. -/
theorem IsSmoothValue.reparam {φ : ℝ → SUTwoTuple κ → SUTwoGroup} (hφ : IsSmoothValue φ)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) : IsSmoothValue fun t u => φ (σ t) u := by
  obtain ⟨F, hF, hFφ⟩ := hφ
  exact ⟨fun p => F (σ p.1, p.2), hF.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd),
    fun t u r c => hFφ _ u r c⟩

end Canon.CassonHeegaard

end
