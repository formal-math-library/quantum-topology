/-
The state matrix of a fan of corner arcs at two corners of a triangle is injective.
-/
import Canon.Lemmas.QuantumTrace.Unique.ArcSystem
import Canon.Lemmas.QuantumTrace.CornerStack

/-!
# The state matrix of a fan of corner arcs

A fan of corner arcs of a triangle leaves the side `l`, some of the arcs to the side `l + 2` and
the others to the side `l + 1`.  Its values `Skein.IsQuantumTrace.fanValue`, indexed by the
states on the side `l` and the states on the two other sides, form a matrix which is triangular
for a product order on the states, with unit multiples of monomials on the diagonal.  Hence a
family of elements of a module whose sums against the columns of this matrix vanish is zero.

## Main results

* `Skein.IsQuantumTrace.eq_zero_of_forall_sum_tmul_fanValue`: the state matrix of a fan of
  corner arcs is injective.
-/

open scoped TensorProduct

noncomputable section

namespace Skein.IsQuantumTrace

/-- **The state matrix of a fan of corner arcs is injective.**  If the elements `X t` of a
module, indexed by the states `t` on the side `l` of a fan of `n` corner arcs of a triangle,
satisfy `∑ t, X t ⊗ₜ fanValue w side₂ f₂ l κ ord t s = 0` for all states `s` on the two other
sides, then they all vanish.  The fan is a stack of corner arcs at the corners `l` and `l + 2`,
the state on the side `l` being that of the second end of an arc at the corner `l` and of the
first end of an arc at the corner `l + 2`. -/
theorem eq_zero_of_forall_sum_tmul_fanValue {R : Type*} [CommRing R] {F₂ E₂ : Type*}
    [Fintype F₂] [Subsingleton F₂] (w : Rˣ) (side₂ : F₂ → Fin 3 → E₂) (f₂ : F₂)
    (hf : Function.Injective (side₂ f₂)) (l : Fin 3) {n : ℕ} (κ : Fin n → Bool)
    {ord : List (Fin n)} (hord : ord.Perm (List.finRange n)) {A : Type*} [AddCommGroup A]
    [Module R A] (X : (Fin n → ℤˣ) → A)
    (h : ∀ s : Fin n → ℤˣ,
      ∑ t : Fin n → ℤˣ, X t ⊗ₜ[R] fanValue (R := R) w side₂ f₂ l κ ord t s = 0)
    (t : Fin n → ℤˣ) : X t = 0 := by
  have hfan : ∀ t s : Fin n → ℤˣ, fanValue (R := R) w side₂ f₂ l κ ord t s =
      (ord.map fun i => cornerValue (R := R) w side₂ f₂ (if κ i then l else l + 2)
        (if !κ i then t i else s i) (if !κ i then s i else t i)).prod := by
    intro t s
    rw [fanValue]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    cases κ i <;> simp
  refine eq_zero_of_forall_sum_tmul_prod_cornerValue_of_mem w side₂ f₂ hf
    (fun i => if κ i then l else l + 2) (fun i => !κ i)
    (fun i => hord.mem_iff.2 (List.mem_finRange i)) X (fun s => ?_) t
  simpa only [hfan] using h s

end Skein.IsQuantumTrace
