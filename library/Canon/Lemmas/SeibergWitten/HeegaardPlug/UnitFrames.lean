/-
Quarter turns in the metrics that fit to a two-form and a one-form.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FrameMetric

/-!
# Quarter turns

In a metric that fits to a two-form and a one-form there is a quarter turn about the unit vector
that belongs to both. The metric determines this turn, and it is determined by the turn of a single
vector.

## Main definitions

* `SeibergWitten.HeegaardPlug.TurnsTo`: the quarter turn takes a vector to another one.

## Main results

* `SeibergWitten.HeegaardPlug.IsUnitAt.hasSameLengths`: metrics with the same turn of a vector.
* `SeibergWitten.HeegaardPlug.HasSameLengths.turnsTo`: a metric has one turn.
-/

open Manifold Matrix Module Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The square of the volume of three vectors. -/
theorem sq_dotProduct_cross (u v w : Fin 3 → ℝ) : (u ⬝ᵥ (v ⨯₃ w)) ^ 2 =
    (u ⬝ᵥ u) * (v ⬝ᵥ v) * (w ⬝ᵥ w) + 2 * (u ⬝ᵥ v) * (v ⬝ᵥ w) * (u ⬝ᵥ w) -
      (u ⬝ᵥ u) * (v ⬝ᵥ w) ^ 2 - (v ⬝ᵥ v) * (u ⬝ᵥ w) ^ 2 - (w ⬝ᵥ w) * (u ⬝ᵥ v) ^ 2 := by
  simp only [cross_apply, vec3_dotProduct, cons_val_zero, cons_val_one, cons_val]
  ring

theorem dotProduct_cross_cross (u v w : Fin 3 → ℝ) :
    u ⬝ᵥ (v ⨯₃ (u ⨯₃ w)) = (u ⬝ᵥ u) * (v ⬝ᵥ w) - (u ⬝ᵥ v) * (u ⬝ᵥ w) := by
  simp only [cross_apply, vec3_dotProduct, cons_val_zero, cons_val_one, cons_val]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {f f' f'' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {x : M} {a b c d : Fin 3 → ℝ}
  {v w : TangentSpace (𝓡 3) x}

/-- In the metric of the frame `f` the quarter turn about the vector whose scalar product is `η`
takes `v` to `w`. -/
def TurnsTo (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) (x : M) (v w : TangentSpace (𝓡 3) x) : Prop :=
  ∃ a : Fin 3 → ℝ, v = ∑ k, a k • f k x ∧
    w = ∑ k, ((fun k => η x fun _ => f k x) ⨯₃ a) k • f k x

omit [IsManifold (𝓡 3) ∞ M] in
/-- Frames with the same lengths have the same scalar products. -/
theorem HasSameLengths.dotProduct_congr (h : HasSameLengths f f' x)
    (hab : ∑ k, a k • f k x = ∑ k, b k • f' k x) (hcd : ∑ k, c k • f k x = ∑ k, d k • f' k x) :
    a ⬝ᵥ c = b ⬝ᵥ d := by
  have h1 := h (a + c) (b + d) (by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hab, hcd])
  simp only [add_dotProduct, dotProduct_add, h a b hab, h c d hcd, dotProduct_comm c a,
    dotProduct_comm d b] at h1
  linarith

omit [IsManifold (𝓡 3) ∞ M] in
/-- The one-form on a combination of the vectors of a frame. -/
theorem form_sum_smul (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) (x : M) (a : Fin 3 → ℝ) :
    (η x fun _ => ∑ k, a k • f k x) = (fun k => η x fun _ => f k x) ⬝ᵥ a :=
  (oneForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) (η x) (fun k => f k x) a).trans
    (dotProduct_comm _ _)

section Basis

variable {U U' : Set M} (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f U) (hx : x ∈ U)
  (hf' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f' U') (hx' : x ∈ U')

include hf hx

/-- Vectors are combinations of those of a frame. -/
theorem exists_eq_sum_smul (v : TangentSpace (𝓡 3) x) : ∃ a : Fin 3 → ℝ, v = ∑ k, a k • f k x := by
  have h := (hf.toBasisAt hx).sum_repr v
  simp only [IsLocalFrameOn.toBasisAt_coe] at h
  exact ⟨_, h.symm⟩

theorem hasSameLengths_refl : HasSameLengths f f x := fun a b hab => by
  have h1 (c : Fin 3 → ℝ) := (hf.toBasisAt hx).repr_sum_self c
  simp only [IsLocalFrameOn.toBasisAt_coe] at h1
  rw [← h1 a, hab, h1 b]

omit hf hx [IsManifold (𝓡 3) ∞ M] in
theorem HasSameLengths.symm (h : HasSameLengths f f' x) : HasSameLengths f' f x :=
  fun a b hab => (h b a hab.symm).symm

theorem HasSameLengths.trans (h : HasSameLengths f' f x) (h' : HasSameLengths f f'' x) :
    HasSameLengths f' f'' x := fun a b hab => by
  obtain ⟨c, hc⟩ := exists_eq_sum_smul hf hx (∑ k, a k • f' k x)
  exact (h a c hc).trans (h' c b (hc.symm.trans hab))

include hf' hx'

/-- The vector whose scalar product is a given one-form depends on the metric only. -/
theorem HasSameLengths.sum_form_smul (h : HasSameLengths f f' x) :
    ∑ k, (η x fun _ => f k x) • f k x = ∑ k, (η x fun _ => f' k x) • f' k x := by
  obtain ⟨d, hd⟩ := exists_eq_sum_smul hf' hx' (∑ k, (η x fun _ => f k x) • f k x)
  refine hd.trans ?_
  have h1 : d = fun k => η x fun _ => f' k x := dotProduct_eq _ _ fun c' => ?_
  · simp only [h1]
  · obtain ⟨c, hc⟩ := exists_eq_sum_smul hf hx (∑ k, c' k • f' k x)
    rw [← h.dotProduct_congr hd hc.symm, ← form_sum_smul, ← form_sum_smul, hc]

/-- **A metric has one quarter turn.** -/
theorem HasSameLengths.turnsTo (h : HasSameLengths f f' x)
    (hu : IsUnitAt α η f x) (hu' : IsUnitAt α η f' x) (hvw : TurnsTo η f x v w) :
    TurnsTo η f' x v w := by
  obtain ⟨a, rfl, rfl⟩ := hvw
  obtain ⟨b, hb⟩ := exists_eq_sum_smul hf' hx' (∑ k, a k • f k x)
  obtain ⟨d, hd⟩ := exists_eq_sum_smul hf' hx'
    (∑ k, ((fun k => η x fun _ => f k x) ⨯₃ a) k • f k x)
  refine ⟨b, hb, hd.trans ?_⟩
  have h1 : d = (fun k => η x fun _ => f' k x) ⨯₃ b := dotProduct_eq _ _ fun c' => ?_
  · rw [h1]
  · obtain ⟨c, hc⟩ := exists_eq_sum_smul hf hx (∑ k, c' k • f' k x)
    have h2 (u v w : Fin 3 → ℝ) : (u ⨯₃ v) ⬝ᵥ w = u ⬝ᵥ (v ⨯₃ w) := by
      rw [dotProduct_comm, triple_product_permutation, triple_product_permutation]
    rw [← h.dotProduct_congr hd hc.symm, h2, h2, ← hu.extDeriv_apply, ← hu'.extDeriv_apply, hb, hc]

end Basis

/-- A metric that fits, in terms of the two-form, the one-form and the turn of a vector. -/
theorem IsUnitAt.dotProduct_eq (hf : IsUnitAt α η f x) (hv : v ≠ 0) (hv0 : (η x fun _ => v) = 0)
    (hvw : TurnsTo η f x v w) (a : Fin 3 → ℝ) :
    a ⬝ᵥ a = (η x fun _ => ∑ k, a k • f k x) ^ 2 +
      (extDeriv (𝓡 3) α x ![∑ k, a k • f k x, w] ^ 2 +
        extDeriv (𝓡 3) α x ![v, ∑ k, a k • f k x] ^ 2) / extDeriv (𝓡 3) α x ![v, w] := by
  obtain ⟨b, rfl, rfl⟩ := hvw
  rw [form_sum_smul] at hv0
  have h1 := hf.dotProduct_self
  simp only [hf.extDeriv_apply, form_sum_smul]
  obtain ⟨h, hh⟩ : ∃ h : Fin 3 → ℝ, h = fun k => η x fun _ => f k x := ⟨_, rfl⟩
  rw [← hh] at h1 hv0 ⊢
  have hb : b ⬝ᵥ b ≠ 0 := fun h0 => hv (by simp [dotProduct_self_eq_zero.1 h0])
  rw [dotProduct_cross_cross, dotProduct_cross_cross, sq_dotProduct_cross, h1, hv0,
    dotProduct_comm a b, ← sub_eq_iff_eq_add', eq_div_iff (by simpa using hb)]
  ring

/-- **Metrics with the same turn of a vector** are the same, if both fit. -/
theorem IsUnitAt.hasSameLengths (hf : IsUnitAt α η f x) (hf' : IsUnitAt α η f' x) (hv : v ≠ 0)
    (hv0 : (η x fun _ => v) = 0) (h : TurnsTo η f x v w) (h' : TurnsTo η f' x v w) :
    HasSameLengths f f' x := fun a b hab => by
  rw [hf.dotProduct_eq hv hv0 h a, hf'.dotProduct_eq hv hv0 h' b, hab]

end SeibergWitten.HeegaardPlug
