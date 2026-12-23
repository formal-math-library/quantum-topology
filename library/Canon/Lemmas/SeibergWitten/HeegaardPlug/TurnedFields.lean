/-
Exact fields whose lines are turned about the axes of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExactField

/-!
# Turned handles

The lines of a handle leave the core near the plane `p 2 = 0`. We allow that they are bent and
turned about the axis on their way, if they still lead away from the axis, or to this plane.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsWinding`: diffeomorphisms that turn the points about the axis.
* `SeibergWitten.HeegaardPlug.AlignedField.HasTurnedHandles`: fields with such lines.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.HasTurnedHandles.combination`: they are a convex class.
-/

open Manifold Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The diffeomorphism `Ψ` turns the points about the axis. It moves them along the axis only near
the plane `p 2 = 0` and at a distance of more than `r` from the axis, and keeps this plane. -/
structure IsWinding (r l : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) : Prop where
  sq_add_sq (p : EuclideanSpace ℝ (Fin 3)) : Ψ p 0 ^ 2 + Ψ p 1 ^ 2 = p 0 ^ 2 + p 1 ^ 2
  apply_two (p : EuclideanSpace ℝ (Fin 3)) (hp : √(p 0 ^ 2 + p 1 ^ 2) ≤ r ∨ l ≤ |p 2|) :
    Ψ p 2 = p 2
  abs_apply_two_lt (p : EuclideanSpace ℝ (Fin 3)) (hp : |p 2| < l) : |Ψ p 2| < l
  apply_two_eq_zero (p : EuclideanSpace ℝ (Fin 3)) (hp : p 2 = 0) : Ψ p 2 = 0

variable {w d : ℝ}

/-- The points of a handle whose distance from the axis is that of the neck, or more, and those far
from the plane `p 2 = 0`. -/
def Handle.shell (H : Handle w d) (l C : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ‖p‖ ≤ C ∧ (H.radius 1 ≤ √(p 0 ^ 2 + p 1 ^ 2) ∨ 2 * l ≤ |p 2|)}

/-- The vector `y` at the point `p` does not lead to the axis, and for `|p 2| ≥ l` not away from the
plane `p 2 = 0`. In the neck, and farther from the axis, it leads away from the axis. Nearer to the
axis it leads to the plane if `|p 2| ≥ 2 l`. -/
structure Handle.IsOutward (H : Handle w d) (l C : ℝ) (p y : EuclideanSpace ℝ (Fin 3)) : Prop where
  norm_le : ‖y‖ ≤ C
  apply_two_eq_zero (h : p 2 = 0) : y 2 = 0
  nonneg : 0 ≤ p 0 * y 0 + p 1 * y 1
  nonpos (h : l ≤ |p 2|) : p 2 * y 2 ≤ 0
  one_le (h : H.radius 1 ≤ √(p 0 ^ 2 + p 1 ^ 2)) : 1 ≤ C * (p 0 * y 0 + p 1 * y 1)
  one_le_neg (h : √(p 0 ^ 2 + p 1 ^ 2) < H.radius 1) (h' : 2 * l ≤ |p 2|) : 1 ≤ -(C * (p 2 * y 2))

/-- The directions of the lines at a point form a convex set. -/
theorem Handle.convex_isOutward (H : Handle w d) (l C : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    Convex ℝ {y | H.IsOutward l C p y} := by
  intro y hy z hz a b ha hb hab
  have h0 (k : Fin 3) : (a • y + b • z) k = a * y k + b * z k := rfl
  refine ⟨?_, fun h => ?_, ?_, fun h => ?_, fun h => ?_, fun h h' => ?_⟩
  · simpa using convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) C (by simpa using hy.norm_le)
      (by simpa using hz.norm_le) ha hb hab
  all_goals simp only [h0]
  · rw [hy.apply_two_eq_zero h, hz.apply_two_eq_zero h, mul_zero, mul_zero, add_zero]
  · linear_combination a * hy.nonneg + b * hz.nonneg
  · linear_combination a * hy.nonpos h + b * hz.nonpos h
  · linear_combination a * hy.one_le h + b * hz.one_le h - hab
  · linear_combination a * hy.one_le_neg h h' + b * hz.one_le_neg h h' - hab

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- Off the shells of the handles the one-form of `G` is between those of the plug and of the
aligned field `N`. In the shells its lines lead away from the axis, or to the plane `p 2 = 0`. -/
structure AlignedField.HasTurnedHandles (N : AlignedField F A H P ν ε δ μ B) (l C t : ℝ)
    (G : ExactField o) : Prop where
  frame_eq : G.frame = N.frame
  form_eq (x : M) (hx : ∀ j, x ∉ N.handle j '' H.shell l C) :
    G.form x = (1 - t) • F.form x + t • N.form x
  exists_vector_eq (j : Fin g ⊕ Fin g) (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ H.shell l C) :
    ∃ y : EuclideanSpace ℝ (Fin 3), H.IsOutward l C p y ∧ ∃ k : ℝ, 0 < k ∧
      G.vector (G.field (N.handle j p)) (N.handle j p) =
        (zeroSign j * k) • mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y
  abs_form_sub_le (j : Fin g ⊕ Fin g) (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ H.shell l C)
    (y : EuclideanSpace ℝ (Fin 3)) :
    let x := N.handle j p
    let y' : TangentSpace (𝓡 3) x := mfderiv (𝓡 3) (𝓡 3) (N.handle j) p y
    |G.form x (fun _ => y') - N.form x (fun _ => y')| ≤ C * μ ^ 2 * ‖y‖

/-- **Fields with turned handles form a convex class.** -/
theorem AlignedField.HasTurnedHandles.combination {N : AlignedField F A H P ν ε δ μ B}
    {l C t t' s : ℝ} {G G' G'' : ExactField o} (hG : N.HasTurnedHandles l C t G)
    (hG' : N.HasTurnedHandles l C t' G') (hs : s ∈ Icc 0 1) (hf : G''.frame = N.frame)
    (h : G''.form = (1 - s) • G.form + s • G'.form) :
    N.HasTurnedHandles l C ((1 - s) * t + s * t') G'' where
  frame_eq := hf
  form_eq x hx := by
    rw [h, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hG.form_eq x hx, hG'.form_eq x hx]
    module
  exists_vector_eq j p hp := by
    obtain ⟨y, hy, k, hk, hGy⟩ := hG.exists_vector_eq j p hp
    obtain ⟨z, hz, m, hm, hGz⟩ := hG'.exists_vector_eq j p hp
    have h1 : extDeriv (𝓡 3) G''.form = (1 - s) • extDeriv (𝓡 3) G.form +
        s • extDeriv (𝓡 3) G'.form := by
      rw [h, extDeriv_add (G.isSmoothForm.const_smul _) (G'.isSmoothForm.const_smul _),
        Manifold.extDeriv_smul, Manifold.extDeriv_smul]
    have h2 : G''.field (N.handle j p) =
        (1 - s) • G.field (N.handle j p) + s • G'.field (N.handle j p) := by
      funext i
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, G''.field_apply, G.field_apply,
        G'.field_apply, h1, hf, hG.frame_eq, hG'.frame_eq]
      rfl
    have hK : 0 < (1 - s) * k + s * m :=
      convex_Ioi (0 : ℝ) hk hm (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
    set K := (1 - s) * k + s * m
    refine ⟨((1 - s) * k / K) • y + (s * m / K) • z, H.convex_isOutward l C p hy hz
      (div_nonneg (mul_nonneg (sub_nonneg.2 hs.2) hk.le) hK.le)
      (div_nonneg (mul_nonneg hs.1 hm.le) hK.le) (by rw [← add_div, div_self hK.ne']), K, hK, ?_⟩
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) (N.handle j p) :=
      mfderiv (𝓡 3) (𝓡 3) (N.handle j) p
    calc
      G''.vector (G''.field (N.handle j p)) (N.handle j p) =
          (1 - s) • G.vector (G.field (N.handle j p)) (N.handle j p) +
            s • G'.vector (G'.field (N.handle j p)) (N.handle j p) := by
        simp only [ExactField.vector, h2, hf, hG.frame_eq, hG'.frame_eq, Finset.smul_sum,
          ← Finset.sum_add_distrib, smul_smul, ← add_smul]
        rfl
      _ = (1 - s) • (zeroSign j * k) • D y + s • (zeroSign j * m) • D z :=
        congrArg₂ (fun v w => (1 - s) • v + s • w) hGy hGz
      _ = (zeroSign j * K) • D (((1 - s) * k / K) • y + (s * m / K) • z) := by
        rw [map_add, map_smul, map_smul, smul_add]
        simp only [smul_smul]
        congr 2 <;> field_simp
  abs_form_sub_le j p hp y := by
    intro x y'
    rw [h]
    exact convex_closedBall (N.form x fun _ => y') (C * μ ^ 2 * ‖y‖) (hG.abs_form_sub_le j p hp y)
      (hG'.abs_form_sub_le j p hp y) (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)

end SeibergWitten.HeegaardPlug
