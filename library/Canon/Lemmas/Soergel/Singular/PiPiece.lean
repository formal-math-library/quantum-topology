import Canon.Lemmas.Soergel.Internal
import Mathlib.LinearAlgebra.Pi

/-!
# A finite product of graded modules as a bigraded module

A finite family of graded modules, the `i`-th one placed in homological degree `σ i` with its
degrees shifted by `c i`, is a bigraded module.

## Main results

* `Soergel.Internal.isInternal_placedPiece`: the pieces form an internal direct sum.
-/

noncomputable section

namespace Soergel.Internal

variable {k : Type*} [CommRing k] {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (σ c : I → ℤ)
  (Q : ∀ i, ℤ → Submodule k (V i))

/-- The part of bidegree `(p, h)`: in the factors with `σ i = h`, the part of degree `p + c i`. -/
def placedPiece (p h : ℤ) : Submodule k (∀ i, V i) :=
  Submodule.pi Set.univ fun i => if h = σ i then Q i (p + c i) else ⊥

variable {σ c Q}

omit [Fintype I] [DecidableEq I] in
/-- Membership is checked factor by factor. -/
theorem mem_placedPiece {p h : ℤ} {v : ∀ i, V i} :
    v ∈ placedPiece σ c Q p h ↔
      ∀ i, (h = σ i → v i ∈ Q i (p + c i)) ∧ (h ≠ σ i → v i = 0) := by
  simp only [placedPiece, Submodule.mem_pi, Set.mem_univ, forall_true_left]
  refine forall_congr' fun i => ?_
  by_cases hi : h = σ i <;> simp [hi]

omit [Fintype I] in
/-- A single homogeneous entry is homogeneous. -/
theorem single_mem_placedPiece {i : I} {a : ℤ} {x : V i} (hx : x ∈ Q i a) :
    Pi.single i x ∈ placedPiece σ c Q (a - c i) (σ i) := by
  refine mem_placedPiece.mpr fun j => ?_
  by_cases hj : j = i
  · subst hj
    simp [hx]
  · simp [hj]

/-- The pieces form an internal direct sum. -/
theorem isInternal_placedPiece (hQ : ∀ i, DirectSum.IsInternal (Q i)) :
    DirectSum.IsInternal (fun q : ℤ × ℤ => placedPiece σ c Q q.1 q.2) := by
  refine isInternal_of_proj _ ?_ (fun q => LinearMap.pi fun i =>
    if q.2 = σ i then proj (Q i) (hQ i) (q.1 + c i) ∘ₗ LinearMap.proj i else 0) ?_ ?_
  · rw [eq_top_iff]
    intro v _
    rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun i _ => ?_
    induction v i using Internal.induction_of_isInternal (Q i) (hQ i) with
    | zero => simp
    | mem a x hx => exact Submodule.mem_iSup_of_mem (a - c i, σ i) (single_mem_placedPiece hx)
    | add x y hx hy => rw [Pi.single_add]; exact add_mem hx hy
  · rintro ⟨p, h⟩ v hv
    funext i
    obtain ⟨h1, h2⟩ := mem_placedPiece.mp hv i
    by_cases hi : h = σ i
    · simp [hi, proj_of_mem _ (hQ i) (h1 hi)]
    · simp [hi, h2 hi]
  · rintro ⟨p, h⟩ ⟨p', h'⟩ hne v hv
    funext i
    obtain ⟨h1, h2⟩ := mem_placedPiece.mp hv i
    by_cases hi : h = σ i
    · by_cases hi' : h' = σ i
      · have hp : p + c i ≠ p' + c i := fun he => hne (by simp [hi, hi', add_right_cancel he])
        simp [hi, proj_of_mem_ne _ (hQ i) hp (h1 hi')]
      · simp [hi, h2 hi']
    · simp [hi]

omit [Fintype I] [DecidableEq I] in
/-- A map acting factor by factor, of degree `w`. -/
theorem pi_comp_proj_mem {w : ℤ} (f : ∀ i, V i →ₗ[k] V i)
    (hf : ∀ i a x, x ∈ Q i a → f i x ∈ Q i (a + w)) {p h : ℤ} {v : ∀ i, V i}
    (hv : v ∈ placedPiece σ c Q p h) :
    (LinearMap.pi fun i => f i ∘ₗ LinearMap.proj i) v ∈ placedPiece σ c Q (p + w) h := by
  refine mem_placedPiece.mpr fun i => ⟨fun hi => ?_, fun hi => ?_⟩
  · have := hf i _ _ ((mem_placedPiece.mp hv i).1 hi)
    rwa [show p + c i + w = p + w + c i by ring] at this
  · simp [(mem_placedPiece.mp hv i).2 hi]

end Soergel.Internal
