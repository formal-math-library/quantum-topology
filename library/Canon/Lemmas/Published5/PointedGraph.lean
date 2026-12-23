import Canon.Lemmas.Published5.PathMatrix
import Canon.Published5.PointedGraph
import Mathlib.Analysis.Matrix.Order

/-!
# Paths of a pointed graph and their trace
-/

open Filter
open scoped ComplexConjugate ComplexOrder Matrix

noncomputable section

namespace Published5.PointedGraph

variable {K : PointedGraph}

/-- Reading the edges backwards. -/
def revEquiv (u v : K.Vertex) : K.Edge u v ≃ K.Edge v u :=
  ⟨K.rev, K.rev, K.rev_rev, K.rev_rev⟩

section Trace

variable {P Q : K.Vertex → Type} [∀ v, Fintype (P v)] [∀ v, Fintype (Q v)]

theorem stringTrace_apply (n : ℕ) (a : ∀ v, Matrix (P v) (P v) ℂ) :
    stringTrace n a = (K.norm : ℂ)⁻¹ ^ n * ∑ v, (K.weight v : ℂ) * (a v).trace := by
  simp [stringTrace]

theorem stringTrace_amplify (n : ℕ) (a : ∀ v, Matrix (P v) (P v) ℂ) :
    stringTrace (n + 1) (amplify K.Edge a) = stringTrace n a := by
  have h2 : ∀ u, ∑ v, (K.weight v : ℂ) * Fintype.card (K.Edge u v) = K.norm * K.weight u :=
    fun u => by
      have := congrArg (fun r : ℝ => (r : ℂ)) (K.sum_weight u)
      push_cast at this
      rw [← this]
      exact Finset.sum_congr rfl fun v _ => mul_comm _ _
  rw [stringTrace_apply, stringTrace_apply]
  simp only [matrix_trace_amplify, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h3 : (K.norm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 K.norm_pos.ne'
  calc ∑ v, (K.norm : ℂ)⁻¹ ^ (n + 1) * (K.weight v * ((a u).trace * Fintype.card (K.Edge u v)))
      = (K.norm : ℂ)⁻¹ ^ (n + 1) * (a u).trace *
          ∑ v, (K.weight v : ℂ) * Fintype.card (K.Edge u v) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = _ := by
        rw [h2, pow_succ]
        field_simp

/-- The weights are normalised: the unit matrices have the trace `1`. -/
theorem stringTrace_one (n : ℕ) :
    stringTrace n (fun v => (1 : Matrix (K.Path n v) (K.Path n v) ℂ)) = 1 := by
  induction n with
  | zero =>
    rw [stringTrace_apply, pow_zero, one_mul, Finset.sum_eq_single_of_mem K.base
      (Finset.mem_univ _)]
    · have h : Fintype.card (K.Path 0 K.base) = 1 := Fintype.card_eq_one_iff.2 ⟨⟨rfl⟩, fun _ => rfl⟩
      rw [K.weight_base, Matrix.trace_one, h, Nat.cast_one, Complex.ofReal_one, one_mul]
    · intro v _ hv
      have h : Fintype.card (K.Path 0 v) = 0 := Fintype.card_eq_zero_iff.2 ⟨fun p => hv p.down.symm⟩
      rw [Matrix.trace_one, h, Nat.cast_zero, mul_zero]
  | succ n ih =>
    refine Eq.trans ?_ ((stringTrace_amplify n _).trans ih)
    exact congrArg (stringTrace (n + 1)) (funext fun v =>
      (amplify_one (P := K.Path n) (E := K.Edge) v).symm)

theorem stringTrace_mul_comm (n : ℕ) (a : ∀ v, Matrix (P v) (Q v) ℂ)
    (b : ∀ v, Matrix (Q v) (P v) ℂ) :
    stringTrace n (fun v => a v * b v) = stringTrace n fun v => b v * a v := by
  rw [stringTrace_apply, stringTrace_apply]
  simp only [Matrix.trace_mul_comm (a _)]

theorem stringTrace_conjTranspose (n : ℕ) (a : ∀ v, Matrix (P v) (P v) ℂ) :
    stringTrace n (fun v => (a v)ᴴ) = conj (stringTrace n a) := by
  rw [stringTrace_apply, stringTrace_apply, map_mul, map_sum, map_pow, map_inv₀,
    Complex.conj_ofReal]
  simp only [map_mul, Complex.conj_ofReal, Matrix.trace_conjTranspose, Complex.star_def]

theorem stringTrace_nonneg (n : ℕ) {a : ∀ v, Matrix (P v) (P v) ℂ} (ha : ∀ v, (a v).PosSemidef) :
    0 ≤ stringTrace n a := by
  rw [stringTrace_apply]
  refine mul_nonneg (pow_nonneg ?_ _) (Finset.sum_nonneg fun v _ =>
    mul_nonneg ?_ (ha v).trace_nonneg)
  · rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.2 (inv_nonneg.2 K.norm_pos.le)
  · exact Complex.zero_le_real.2 (K.weight_pos v).le

end Trace

/-- The length of a path gives the side of its end. -/
theorem odd_eq_bodd : ∀ {n : ℕ} {v : K.Vertex}, K.Path n v → K.odd v = n.bodd
  | 0, _, ⟨h⟩ => h ▸ K.odd_base
  | n + 1, _, ⟨_, p, e⟩ => by rw [K.odd_of_edge e, odd_eq_bodd p, Nat.bodd_succ]

/-- Every vertex is the end of an edge. -/
theorem exists_edge (u : K.Vertex) : ∃ v, Nonempty (K.Edge u v) := by
  by_contra! h
  have h1 := K.sum_weight u
  have h2 : ∀ v, IsEmpty (K.Edge u v) := fun v => by simpa using h v
  rw [Finset.sum_eq_zero fun v _ => by rw [Fintype.card_eq_zero, Nat.cast_zero, zero_mul]] at h1
  exact (mul_pos K.norm_pos (K.weight_pos u)).ne h1

theorem exists_path (v : K.Vertex) : ∃ n, Nonempty (K.Path n v) := by
  induction K.connected v with
  | refl => exact ⟨0, ⟨⟨rfl⟩⟩⟩
  | tail _ h ih =>
    obtain ⟨n, ⟨p⟩⟩ := ih
    exact ⟨n + 1, h.map fun e => ⟨_, p, e⟩⟩

theorem nonempty_path_add {n : ℕ} {v : K.Vertex} (h : Nonempty (K.Path n v)) (k : ℕ) :
    Nonempty (K.Path (n + 2 * k) v) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    obtain ⟨w, ⟨e⟩⟩ := K.exists_edge v
    exact ih.map fun p => ⟨w, ⟨v, p, e⟩, K.rev e⟩

variable (K) in
/-- All vertices on the right side are ends of paths of a large length. -/
theorem eventually_nonempty_path :
    ∀ᶠ n in atTop, ∀ v, K.odd v = n.bodd → Nonempty (K.Path n v) := by
  refine eventually_all.2 fun v => ?_
  obtain ⟨m, hm⟩ := exists_path v
  refine eventually_atTop.2 ⟨m, fun n hn h => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [odd_eq_bodd hm.some, Nat.bodd_add] at h
  have hd : d.bodd = false := by
    revert h
    cases m.bodd <;> cases d.bodd <;> simp
  have h2 := Nat.bodd_add_div2 d
  rw [hd, Bool.toNat_false, zero_add] at h2
  rw [← h2]
  exact nonempty_path_add hm _

end Published5.PointedGraph
