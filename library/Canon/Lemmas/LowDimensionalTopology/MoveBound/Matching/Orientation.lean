/-
A disc given by flags is orientable.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bordered
import Canon.Lemmas.LinkPoly.Contraction

/-!
# Discs are orientable

On a connected surface with boundary of Euler characteristic one, a mark of the flags that changes
along the sides and the polygons at a point gives, from the exactness of the double, a sign of all
flags that changes with the end, the side and, off the boundary, the polygon.

## Main results

* `LowDimensionalTopology.Matching.exists_orientation`: **the sign**.
-/

namespace LowDimensionalTopology.Matching

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness

variable {Φ : Type*} {r₀ r₁ r₂ : Perm Φ}

/-- **A disc is orientable.** The mark `t` changes with the side and with the polygon, and the mark
`s` with the end and the side. -/
theorem exists_orientation [Finite Φ] (h : IsBorderedSurface r₀ r₁ r₂)
    (hc : IsConnected r₀ r₁ r₂) (hχ : eulerChar r₀ r₁ r₂ = 1) {φ₀ : Φ} (hφ₀ : r₂ φ₀ = φ₀)
    {t : Φ → Bool} (ht₁ : ∀ φ, t (r₁ φ) = !t φ) (ht₂ : ∀ φ, r₂ φ ≠ φ → t (r₂ φ) = !t φ)
    {s : Φ → Bool} (hs₀ : ∀ φ, s (r₀ φ) = !s φ) (hs₁ : ∀ φ, s (r₁ φ) = !s φ) :
    ∃ ε : Φ → Bool, (∀ φ, ε (r₀ φ) = !ε φ) ∧ (∀ φ, ε (r₁ φ) = !ε φ) ∧
      ∀ φ, r₂ φ ≠ φ → ε (r₂ φ) = !ε φ := by
  classical
  set d₀ := doublePerm r₀
  set d₁ := doublePerm r₁
  set d₂ := doubleSwap r₂ h.invol₂
  have hD := h.isFlagSurface_double
  have hdual : IsFlagSurface d₂ d₁ d₀ :=
    ⟨hD.invol₂, hD.invol₁, hD.invol₀, hD.ne₂, hD.ne₁, hD.ne₀, fun u => (hD.comm u).symm,
      fun u e => hD.ne₀₂ u e.symm⟩
  have hχ2 : eulerChar d₂ d₁ d₀ = 2 := by
    have := h.eulerChar_double
    rw [hχ] at this
    change eulerChar d₀ d₁ d₂ = _ at this
    simp only [eulerChar, Contraction.numCircles_comm d₁ d₀, Contraction.numCircles_comm d₂ d₀,
      Contraction.numCircles_comm d₂ d₁] at this ⊢
    omega
  have hconn : IsConnected d₂ d₁ d₀ := fun u v =>
    flagSetoid_le (flagSetoid_apply₂ d₂ d₁ d₀) (flagSetoid_apply₁ d₂ d₁ d₀)
      (flagSetoid_apply₀ d₂ d₁ d₀) (h.isConnected_double hc hφ₀ u v)
  -- the two marks on the double, mod 2
  let z : Bool → ZMod 2 := fun b => if b then 1 else 0
  have hz : ∀ b, z (!b) = z b + 1 := by decide
  let σ : Φ × Bool → ZMod 2 := fun u => z (s u.1) + z u.2
  let τ : Φ × Bool → ZMod 2 := fun u => z (t u.1) + z u.2
  have hσ₁ : ∀ u, σ (d₁ u) = σ u + 1 := fun u => by simp [σ, d₁, hs₁, hz]; ring
  have hσ₀ : ∀ u, σ (d₀ u) = σ u + 1 := fun u => by simp [σ, d₀, hs₀, hz]; ring
  have hτ₁ : ∀ u, τ (d₁ u) = τ u + 1 := fun u => by simp [τ, d₁, ht₁, hz]; ring
  have hτ₂ : ∀ u, τ (d₂ u) = τ u + 1 := fun u => by
    simp only [d₂, doubleSwap_apply]
    by_cases hu : r₂ u.1 = u.1
    · simp [τ, hu, hz]; ring
    · simp [τ, hu, ht₂ _ hu, hz]; ring
  let c : Φ × Bool → ZMod 2 := fun u => σ (d₂ u) + σ u + 1
  have hcochain : IsCochain d₂ d₀ c := by
    refine ⟨fun u => ?_, fun u => ?_⟩
    · simp only [c, d₂, hD.invol₂, CharTwo.neg_eq]
      ring
    · simp only [c]
      rw [show d₂ (d₀ u) = d₀ (d₂ u) from (hD.comm u).symm, hσ₀, hσ₀]
      generalize σ (d₂ u) = a
      generalize σ u = b
      revert a b
      decide
  have hclosed : IsClosed d₂ d₁ c := by
    intro u a a' e
    have hle : circleSetoid (liftPerm d₂ c) (liftPerm d₁ (0 : Φ × Bool → ZMod 2)) ≤
        Setoid.ker fun x : (Φ × Bool) × ZMod 2 => x.2 + σ x.1 + τ x.1 := by
      refine circleSetoid_le (fun x => ?_) fun x => ?_ <;> rw [Setoid.ker_def]
      · simp only [liftPerm_apply, c, hτ₂]
        generalize σ (d₂ x.1) = a
        generalize σ x.1 = b
        generalize τ x.1 = e
        generalize x.2 = f
        revert a b e f
        decide
      · simp only [liftPerm_apply, Pi.zero_apply, add_zero, hσ₁, hτ₁]
        generalize σ x.1 = b
        generalize τ x.1 = e
        generalize x.2 = f
        revert b e f
        decide
    simpa [Setoid.ker_def] using hle e
  obtain ⟨Q, hQ₁, hQ₀, hQ⟩ := isExact_of_eulerChar_eq_two hdual hconn hcochain hclosed hχ2
  refine ⟨fun φ => decide (z (s φ) + Q (φ, false) = 1), fun φ => ?_, fun φ => ?_, fun φ hφ => ?_⟩
  all_goals rw [← decide_not, decide_eq_decide]
  · have := hQ₀ (φ, false)
    simp only [d₀, doublePerm, Equiv.prodCongr_apply, Prod.map, Equiv.coe_refl, id] at this
    rw [hs₀, hz, this]
    generalize z (s φ) = a
    generalize Q (φ, false) = b
    revert a b
    decide
  · have := hQ₁ (φ, false)
    simp only [d₁, doublePerm, Equiv.prodCongr_apply, Prod.map, Equiv.coe_refl, id] at this
    rw [hs₁, hz, this]
    generalize z (s φ) = a
    generalize Q (φ, false) = b
    revert a b
    decide
  · have := hQ (φ, false)
    simp only [c, σ, d₂, doubleSwap_apply, if_neg hφ] at this
    have h0 : z false = 0 := rfl
    rw [h0, add_zero, add_zero] at this
    revert this
    generalize z (s φ) = a
    generalize z (s (r₂ φ)) = a'
    generalize Q (φ, false) = b
    generalize Q (r₂ φ, false) = b'
    revert a a' b b'
    decide

end LowDimensionalTopology.Matching
