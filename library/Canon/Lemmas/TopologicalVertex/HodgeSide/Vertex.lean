/-
The contributions of a vertex as a function of the markings of its flags.
-/
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.Localization.FlagNumber
import Canon.Lemmas.TopologicalVertex.HodgeSide.Marking

/-!
# The vertex of localisation on markings

A flag at a fixed point with weights `w` is a marking `(i, d)`, with the parameter `w i / d`.  The
contribution of a vertex depends only on the multiset of its markings, and in one marking, times
`d / w i` and the factor of its leg, it is a polynomial in `d / w i`, or such a polynomial over
`d / w i + d' / w i'` for the two-pointed genus-zero vertex.

## Main definitions

* `TopologicalVertex.HodgeSide.flagParameter`, `TopologicalVertex.HodgeSide.vertexNumber`: the
  parameter and the contribution.

## Main results

* `TopologicalVertex.HodgeSide.isContinued_vertexNumber`: **the contribution is continued**.
-/

noncomputable section

open Finset GromovWitten Homfly.TorusKnot TopologicalVertex.Continuation

namespace TopologicalVertex.HodgeSide

/-- Two listings of one multiset differ by a relabelling. -/
theorem exists_equiv_of_map_eq {A H H' : Type*} [Fintype H] [Fintype H'] {v : H → A} {v' : H' → A}
    (h : univ.val.map v = univ.val.map v') : ∃ e : H ≃ H', ∀ x, v' (e x) = v x := by
  classical
  have hc : ∀ a, Fintype.card {x // v x = a} = Fintype.card {x // v' x = a} := fun a => by
    have := congrArg (Multiset.count a) h
    rw [Multiset.count_map, Multiset.count_map] at this
    simp only [Fintype.card_subtype, Finset.card_def, Finset.filter_val, eq_comm (b := a)]
    exact this
  exact ⟨Equiv.ofFiberEquiv fun a => Fintype.equivOfCardEq (hc a),
    fun x => Equiv.ofFiberEquiv_map _ x⟩

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The parameter `w i / d` of a flag. -/
def flagParameter (w : Fin 3 → K) (p : Fin 3 × ℕ) : K :=
  w p.1 / (p.2 : K)

/-- The contribution of a vertex with the markings `M`, times the weights of its flags. -/
def vertexNumber (g : ℕ) (w : Fin 3 → K) (M : Multiset (Fin 3 × ℕ)) : K :=
  flagNumber g w fun j : Fin M.toList.length => flagParameter w M.toList[j]

/-- The values of the listing of a multiset. -/
theorem map_univ_toList {A : Type*} (M : Multiset A) :
    (univ.val.map fun j : Fin M.toList.length => M.toList[j]) = M := by
  rw [Fin.univ_val_map]
  exact (congrArg _ List.ofFn_getElem).trans M.coe_toList

/-- **Any listing of the markings gives the contribution.** -/
theorem vertexNumber_eq (g : ℕ) (w : Fin 3 → K) {m : ℕ} (v : Fin m → Fin 3 × ℕ) :
    vertexNumber g w (univ.val.map v) =
      flagNumber g w fun j => flagParameter w (v j) := by
  obtain ⟨e, he⟩ := exists_equiv_of_map_eq
    (v := fun j : Fin (univ.val.map v).toList.length => (univ.val.map v).toList[j]) (v' := v)
    (map_univ_toList _)
  rw [← flagNumber_comp_equiv g w e]
  simp only [he]
  rfl

/-- **In one marking the contribution is continued** between adjacent legs, in the normalisation
of the framed amplitude of the vertex. -/
theorem isContinued_vertexNumber {w : Fin 3 → K} (hw : ∀ i, w i ≠ 0) (hs : w 0 + w 1 + w 2 = 0)
    (hirr : ∀ i (r : ℚ), w (i + 2) / w i ≠ r) (g : ℕ) {S : Multiset (Fin 3 × ℕ)}
    (hS : ∀ p ∈ S, 0 < p.2) (i : Fin 3) :
    IsContinued (w (i + 2) / w i)
      (fun m => (-1) ^ (m - 1) * (w (i + 2) / w i * m) *
        (vertexNumber g w ((i, m) ::ₘ S) * legWeight w i m))
      fun l => nextFraming (w (i + 2) / w i) * l *
        (vertexNumber g w ((i + 1, l) ::ₘ S) * legWeight w (i + 1) l) := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  obtain ⟨n, v, rfl⟩ : ∃ (n : ℕ) (v : Fin n → Fin 3 × ℕ), univ.val.map v = S :=
    ⟨S.toList.length, _, map_univ_toList S⟩
  have hcons : ∀ x, x ::ₘ univ.val.map v = univ.val.map (Fin.cons x v : Fin (n + 1) → _) :=
    fun x => by simp [Fin.univ_val_map, List.ofFn_succ]
  have hv : ∀ k, 0 < (v k).2 := fun k => hS _ (Multiset.mem_map_of_mem v (mem_univ k))
  have hX : ∀ j (d : ℕ), 0 < d → (d : K) / w j * flagParameter w (j, d) = 1 := fun j d hd => by
    have := hw j
    have : (d : K) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
    rw [flagParameter]
    field_simp
  have hinv : ∀ j (d : ℕ), (flagParameter w (j, d))⁻¹ = (d : K) / w j := fun j d => by
    rw [flagParameter, inv_div]
  have key : ∀ j (d : ℕ), vertexNumber g w ((j, d) ::ₘ univ.val.map v) =
      flagNumber g w
        (Fin.cons (flagParameter w (j, d)) fun k => flagParameter w (v k) : Fin (n + 1) → K) :=
    fun j d => by
      rw [hcons, vertexNumber_eq]
      congr 1
      funext k
      cases k using Fin.cases <;> simp
  by_cases h1 : g = 0 ∧ n + 1 = 1
  · refine isContinued_of_polynomial (X := fun j d =>
      vertexNumber g w ((j, d) ::ₘ univ.val.map v) * legWeight w j d) hw hs 1 (fun j d hd => ?_) i
    obtain rfl : n = 0 := by omega
    obtain rfl := h1.1
    rw [key, flagNumber_zero_one, Fin.cons_zero, Polynomial.eval_one, ← mul_assoc, hX j d hd, one_mul]
  by_cases h2 : g = 0 ∧ n + 1 = 2
  · obtain rfl : n = 1 := by omega
    obtain rfl := h2.1
    refine isContinued_of_pole (X := fun j d =>
      vertexNumber 0 w ((j, d) ::ₘ univ.val.map v) * legWeight w j d) hw hs hirr
      (Polynomial.C ((∏ i, w i) * ((v 0).2 / w (v 0).1)) * Polynomial.X ^ 2) (v 0).1 (hv 0)
      (fun j d hd => ?_) i
    have e1 := hw j
    have e2 := hw (v 0).1
    have e3 : (d : K) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
    have e4 : ((v 0).2 : K) ≠ 0 := Nat.cast_ne_zero.2 (hv 0).ne'
    rw [key, flagNumber_zero_two _ fun k => ?_, Fin.cons_zero, Fin.cons_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Fin.prod_univ_three]
    · simp only [flagParameter]
      field_simp
      ring
    · refine Fin.cases (div_ne_zero e1 e3) (fun k => ?_) k
      rw [Subsingleton.elim k 0]
      exact div_ne_zero e2 e4
  refine isContinued_of_polynomial (X := fun j d =>
    vertexNumber g w ((j, d) ::ₘ univ.val.map v) * legWeight w j d) hw hs
    (Polynomial.C ((∏ i, w i) ^ (((n + 1 : ℕ) : ℤ) - 1)) *
      ∑ k : Fin (n + 1) → Fin (3 * g + (n + 1) + 1), Polynomial.C
        ((∏ x : Fin n, (flagParameter w (v x))⁻¹ ^ ((k x.succ : ℕ) + 1)) *
          hodgeNumber g (univ.val.map fun x => (k x : ℕ)) (∏ i, dualHodgePolynomial g (w i))) *
        Polynomial.X ^ ((k 0 : ℕ) + 2)) (fun j d _ => ?_) i
  rw [key, flagNumber_eq_sum _ _ _ fun hg => ⟨fun hm => h1 ⟨hg, hm⟩, fun hm => h2 ⟨hg, hm⟩⟩,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum, mul_sum, sum_mul, mul_sum,
    mul_sum, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  generalize ((∏ i, w i) ^ (((n + 1 : ℕ) : ℤ) - 1)) = W
  rw [Fin.prod_univ_succ, Fin.cons_zero, hinv, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  simp only [Fin.cons_succ]
  ring

end TopologicalVertex.HodgeSide
