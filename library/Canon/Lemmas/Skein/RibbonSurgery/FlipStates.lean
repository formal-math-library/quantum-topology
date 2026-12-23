/-
Turning a closed band of a tangle over; the ends of the parametrisations of one tangle.
-/
import Canon.Lemmas.Skein.CableInvariance
import Canon.Lemmas.Skein.TangleStates

/-!
# Turning a closed band over, and the states of a parametrisation

The bands of a boundary tangle are not oriented across: a closed band may be run through with
its transverse variable reversed, and the result is a parametrisation of the same tangle.  The
ends of the rectangles, on the other hand, are determined by the set of points of the tangle.
So two parametrisations of one tangle have the same ends, and every state of one of them is a
state of the other.

## Main results

* `Skein.bandSet_comp_sign`: multiplying the transverse variables of a family of annuli by signs
  does not change the set of their points.
* `Skein.IsTangleParam.comp_sign`, `Skein.IsTangleParam.update_flip`: the closed bands of a
  parametrisation of a tangle may be turned over.
* `Skein.IsTangleParam.exists_bandEnds_eq`: a state of one parametrisation of a tangle is a state
  of every other one.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- Reflecting some annuli of a family in their middle lines does not change the set of their
points. -/
theorem bandSet_comp_sign {M : Type*} {n : ℕ} (b : Fin n → ℝ × ℝ → M) {ε : Fin n → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    bandSet (fun i p => b i (p.1, ε i * p.2)) = bandSet b := by
  rw [bandSet_eq_iUnion, bandSet_eq_iUnion]
  exact iUnion_congr (band_comp_sign b hε)

variable {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **The closed bands of a tangle may be turned over.**  If the transverse variable of each
closed band of a parametrisation of a boundary tangle is multiplied by a sign, the result is a
parametrisation of the same tangle. -/
theorem IsTangleParam.comp_sign (hp : IsTangleParam I X c a) {ε : Fin n → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    IsTangleParam I X (fun i p => c i (p.1, ε i * p.2)) a ∧
      bandSystemSet (fun i p => c i (p.1, ε i * p.2)) a = bandSystemSet c a := by
  have hset : bandSystemSet (fun i p => c i (p.1, ε i * p.2)) a = bandSystemSet c a := by
    rw [bandSystemSet, bandSet_comp_sign c hε, bandSystemSet]
  obtain ⟨⟨hc, ha1, ha2, ha3, ha4, hd⟩, h2, h3, h4⟩ := hp
  refine ⟨⟨⟨hc.comp_sign hε, ha1, ha2, ha3, ha4, ?_⟩, h2, h3, ?_⟩, hset⟩
  · rw [bandSet_comp_sign c hε]
    exact hd
  · rw [hset]
    exact h4

/-- **A closed band of a tangle may be turned over**: reversing the transverse variable of one
closed band of a parametrisation of a boundary tangle gives a parametrisation of the same
tangle. -/
theorem IsTangleParam.update_flip (hp : IsTangleParam I X c a) (i : Fin n) :
    IsTangleParam I X (Function.update c i fun q => c i (q.1, -q.2)) a ∧
      bandSystemSet (Function.update c i fun q => c i (q.1, -q.2)) a = bandSystemSet c a := by
  have hε : ∀ k : Fin n, (if k = i then (-1 : ℝ) else 1) = 1 ∨
      (if k = i then (-1 : ℝ) else 1) = -1 := fun k => by
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hupd : (Function.update c i fun q => c i (q.1, -q.2)) =
      fun k q => c k (q.1, (if k = i then (-1 : ℝ) else 1) * q.2) := by
    funext k q
    by_cases hk : k = i
    · subst hk
      simp
    · simp [hk]
  rw [hupd]
  exact hp.comp_sign hε

/-- **Two parametrisations of one tangle have the same ends**: every state of the one is a state
of the other. -/
theorem IsTangleParam.exists_bandEnds_eq [T2Space S] (hp : IsTangleParam I X c a)
    {n' m' : ℕ} {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}
    (hp' : IsTangleParam I X c' a') (hset : bandSystemSet c a = bandSystemSet c' a')
    {Λ : Type*} (σ' : Fin m' → Bool → Λ) :
    ∃ σ : Fin m → Bool → Λ, bandEnds a σ = bandEnds a' σ' := by
  let T : StatedTangle I X Λ :=
    ⟨(bandSystemSet c' a', bandEnds a' σ'), n', m', c', a', σ', hp', rfl, rfl⟩
  obtain ⟨σ, hσ⟩ := T.exists_labels_of_bands_eq hp hset.symm
  exact ⟨σ, hσ.symm⟩

end Skein
