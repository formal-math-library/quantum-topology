/-
Reordering the letters of the two signs in words of the idempotented quantum group.
-/
import Canon.Lemmas.QuantumGroup.IdempotentedCanonical
import Canon.Lemmas.QuantumGroup.LusztigForm

/-!
# Reordering the two signs in words of the idempotented quantum group

The class of the word `F_{j₁} ⋯ F_{jₙ} E_{i₁} ⋯ E_{iₘ} 1_lam` differs from the class of the sorted
word `E_{i₁} ⋯ E_{iₘ} F_{j₁} ⋯ F_{jₙ} 1_lam` by a combination of classes of sorted words with
fewer than `m` letters `E` and fewer than `n` letters `F`.

* `QuantumGroup.UdotOver.mkFrom_cons_map_append_sub_mem`: one letter of the other sign is moved
  to the right of a block of letters of one sign.
* `QuantumGroup.UdotOver.mkFrom_map_append_map_sub_mem`: a block of letters of one sign is moved
  to the right of a block of letters of the other sign.
* `QuantumGroup.Udot.mkFrom_divWordFree_FE_sub_mem`: `F_i^(b) E_i^(a) 1_lam` is
  `E_i^(a) F_i^(b) 1_lam` plus a combination of products `E_w F_w' 1_lam` with `w` shorter than
  `a` and `w'` shorter than `b`.
-/

namespace QuantumGroup

namespace UdotOver

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ) (k : Type*) [Field k] (q : kˣ)

/-- Moving the letter `(-e, j)` to the right of the letters `(e, i)`, `i ∈ u`, changes the class
of a word by a combination of classes of words in which the block `u` is replaced by a shorter
one and the letter `(-e, j)` is dropped. -/
theorem mkFrom_cons_map_append_sub_mem (lam : X) (e : ℤˣ) (j : I) (u : List I)
    (z : List (ℤˣ × I)) :
    mkFrom C α h k q lam (word k ((-e, j) :: (u.map (fun i => (e, i)) ++ z))) -
        mkFrom C α h k q lam (word k (u.map (fun i => (e, i)) ++ (-e, j) :: z)) ∈
      Submodule.span k {x | ∃ u' : List I, u'.length < u.length ∧
        x = mkFrom C α h k q lam (word k (u'.map (fun i => (e, i)) ++ z))} := by
  classical
  induction u with
  | nil =>
    rw [List.map_nil, List.nil_append, List.nil_append, sub_self]
    exact Submodule.zero_mem _
  | cons i u ih =>
    rw [List.map_cons, List.cons_append, mkFrom_swap, List.cons_append,
      mkFrom_word_cons C α h k q lam (e, i), mkFrom_word_cons C α h k q lam (e, i), sub_right_comm,
      ← smul_sub]
    refine Submodule.sub_mem _ ?_ ?_
    · have hmap : ∀ x ∈ Submodule.span k {x | ∃ u' : List I, u'.length < u.length ∧
          x = mkFrom C α h k q lam (word k (u'.map (fun i => (e, i)) ++ z))},
          FreeAlgebra.ι k (e, i) • x ∈ Submodule.span k {x | ∃ u' : List I,
            u'.length < (i :: u).length ∧
              x = mkFrom C α h k q lam (word k (u'.map (fun i => (e, i)) ++ z))} := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨u', hu', rfl⟩ := hx
          rw [← mkFrom_word_cons]
          exact Submodule.subset_span ⟨i :: u', by simpa using hu', rfl⟩
        | zero => rw [smul_zero]; exact Submodule.zero_mem _
        | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
        | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ c hx
      exact hmap _ ih
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, by simp, rfl⟩)

/-- Moving the letters `(-e, j)`, `j ∈ v`, to the right of the letters `(e, i)`, `i ∈ u`, changes
the class of the word by a combination of classes of sorted words with fewer letters of each
sign: `F_v E_u 1_lam - E_u F_v 1_lam` lies in the span of the `E_{u'} F_{v'} 1_lam` with `u'`
shorter than `u` and `v'` shorter than `v`. -/
theorem mkFrom_map_append_map_sub_mem (lam : X) (e : ℤˣ) (u v : List I) :
    mkFrom C α h k q lam (word k (v.map (fun j => (-e, j)) ++ u.map (fun i => (e, i)))) -
        mkFrom C α h k q lam (word k (sortedWord e u v)) ∈
      Submodule.span k {x | ∃ u' v' : List I, u'.length < u.length ∧ v'.length < v.length ∧
        x = mkFrom C α h k q lam (word k (sortedWord e u' v'))} := by
  induction v with
  | nil =>
    rw [List.map_nil, List.nil_append, sortedWord, List.map_nil, List.append_nil, sub_self]
    exact Submodule.zero_mem _
  | cons j v ih =>
    -- the letter `(-e, j)` moves to the right of a sorted word, at the cost of shorter words
    have hstep : ∀ u' v' : List I, u'.length ≤ u.length → v'.length ≤ v.length →
        FreeAlgebra.ι k (-e, j) • mkFrom C α h k q lam (word k (sortedWord e u' v')) -
            mkFrom C α h k q lam (word k (sortedWord e u' (j :: v'))) ∈
          Submodule.span k {x | ∃ u'' v'' : List I, u''.length < u.length ∧
            v''.length < (j :: v).length ∧
              x = mkFrom C α h k q lam (word k (sortedWord e u'' v''))} := by
      intro u' v' hu' hv'
      rw [← mkFrom_word_cons]
      have h1 := mkFrom_cons_map_append_sub_mem C α h k q lam e j u' (v'.map fun j => (-e, j))
      refine Submodule.span_mono ?_ h1
      rintro x ⟨u'', hu'', rfl⟩
      exact ⟨u'', v', by omega, by rw [List.length_cons]; omega, rfl⟩
    have hsmul : ∀ x ∈ Submodule.span k {x | ∃ u' v' : List I, u'.length < u.length ∧
        v'.length < v.length ∧ x = mkFrom C α h k q lam (word k (sortedWord e u' v'))},
        FreeAlgebra.ι k (-e, j) • x ∈ Submodule.span k {x | ∃ u'' v'' : List I,
          u''.length < u.length ∧ v''.length < (j :: v).length ∧
            x = mkFrom C α h k q lam (word k (sortedWord e u'' v''))} := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨u', v', hu', hv', rfl⟩ := hx
        have h1 := hstep u' v' hu'.le hv'.le
        have h2 : mkFrom C α h k q lam (word k (sortedWord e u' (j :: v'))) ∈
            Submodule.span k {x | ∃ u'' v'' : List I, u''.length < u.length ∧
              v''.length < (j :: v).length ∧
                x = mkFrom C α h k q lam (word k (sortedWord e u'' v''))} :=
          Submodule.subset_span ⟨u', j :: v', hu', by simpa using hv', rfl⟩
        have h3 := Submodule.add_mem _ h1 h2
        rwa [sub_add_cancel] at h3
      | zero => rw [smul_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ c hx
    have h1 := hsmul _ ih
    have h2 := hstep u v le_rfl le_rfl
    have h3 := Submodule.add_mem _ h1 h2
    rw [smul_sub, sub_add_sub_cancel, ← mkFrom_word_cons] at h3
    exact h3

end UdotOver

namespace Udot

open UdotOver

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- Replacing every `θ_i` by the letter `(e, i)` in the monomial `θ_w` gives the monomial of the
word with the letters `(e, i)`, `i ∈ w`. -/
theorem lift_lusztigWord (e : ℤˣ) (w : List I) :
    FreeAlgebra.lift (RatFunc ℚ) (fun i => FreeAlgebra.ι (RatFunc ℚ) (e, i))
        (LusztigFree.word w) = word (RatFunc ℚ) (w.map fun i => (e, i)) := by
  induction w with
  | nil => rw [LusztigFree.word_nil, map_one, List.map_nil, word_nil]
  | cons i w ih =>
    rw [LusztigFree.word_cons, map_mul, FreeAlgebra.lift_ι_apply, ih, List.map_cons, word_cons]

/-- The leading term of `F_i^(b) E_i^(a) 1_lam`: it differs from `E_i^(a) F_i^(b) 1_lam`, the
class of `(θ_i^(a))⁺ (θ_i^(b))⁻`, by a combination of the classes of the products
`θ_w⁺ θ_w'⁻` with `w` shorter than `a` and `w'` shorter than `b`. -/
theorem mkFrom_divWordFree_FE_sub_mem (lam : X) (i : I) (a b : ℕ) :
    mkFrom C α h (RatFunc ℚ) indeterminate lam
        (divWordFree C (RatFunc ℚ) indeterminate [(-1, i, b), (1, i, a)]) -
      mkFrom C α h (RatFunc ℚ) indeterminate lam
        (FreeAlgebra.lift (RatFunc ℚ) (fun j => FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), j))
            (dividedPowerB (indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) i) a) *
          FreeAlgebra.lift (RatFunc ℚ) (fun j => FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), j))
            (dividedPowerB (indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) i) b)) ∈
      Submodule.span (RatFunc ℚ) {z | ∃ w w' : List I, w.length < a ∧ w'.length < b ∧
        z = mkFrom C α h (RatFunc ℚ) indeterminate lam
          (FreeAlgebra.lift (RatFunc ℚ) (fun j => FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), j))
              (LusztigFree.word w) *
            FreeAlgebra.lift (RatFunc ℚ) (fun j => FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), j))
              (LusztigFree.word w'))} := by
  have e1 : divWordFree C (RatFunc ℚ) indeterminate [(-1, i, b), (1, i, a)] =
      (Ring.inverse (qFactorial (indeterminate ^ C.d i) b : RatFunc ℚ) *
        Ring.inverse (qFactorial (indeterminate ^ C.d i) a : RatFunc ℚ)) •
        word (RatFunc ℚ) (((List.replicate b i).map fun j => ((-(1 : ℤˣ)), j)) ++
          (List.replicate a i).map fun j => ((1 : ℤˣ), j)) := by
    rw [word_append, word_map_replicate, word_map_replicate]
    simp [divWordFree, dividedPowerB, smul_smul, mul_comm]
  have e2 : FreeAlgebra.lift (RatFunc ℚ) (fun j => FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), j))
        (dividedPowerB (indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) i) a) *
      FreeAlgebra.lift (RatFunc ℚ) (fun j => FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), j))
        (dividedPowerB (indeterminate ^ C.d i) (FreeAlgebra.ι (RatFunc ℚ) i) b) =
      (Ring.inverse (qFactorial (indeterminate ^ C.d i) b : RatFunc ℚ) *
        Ring.inverse (qFactorial (indeterminate ^ C.d i) a : RatFunc ℚ)) •
        word (RatFunc ℚ) (sortedWord 1 (List.replicate a i) (List.replicate b i)) := by
    rw [sortedWord, word_append, word_map_replicate, word_map_replicate, map_dividedPower,
      map_dividedPower, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, dividedPowerB,
      dividedPowerB, smul_mul_smul_comm, mul_comm (Ring.inverse _)]
  rw [e1, e2, mkFrom_smul, mkFrom_smul, ← smul_sub]
  refine Submodule.smul_mem _ _ (Submodule.span_mono ?_
    (mkFrom_map_append_map_sub_mem C α h (RatFunc ℚ) indeterminate lam 1
      (List.replicate a i) (List.replicate b i)))
  rintro z ⟨u', v', hu', hv', rfl⟩
  refine ⟨u', v', by simpa using hu', by simpa using hv', ?_⟩
  rw [sortedWord, word_append, lift_lusztigWord, lift_lusztigWord]

end Udot

end QuantumGroup
