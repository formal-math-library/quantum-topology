/-
Graded subspaces of the positive part of a quantum group that are stable under the skew
derivations.
-/
import Canon.Lemmas.QuantumGroup.PBW.Taylor
import Canon.Lemmas.QuantumGroup.HighestWeight.ReducedVerma
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.QuantumGroup.Hopf
import Canon.QuantumGroup.RootLattice

/-!
# Stable subspaces of the positive part

Let `U = U_q(𝔤)` be the quantum group of the root lattice datum of a Cartan datum `C` over a
field `k`, with `q` not a root of unity.  Elements of the positive part `U⁺` are written
`x⁺ = Words.eval E x` for `x` in the space of words; the kernel of `x ↦ x⁺` contains the radical
of the form on words when the hypothesis `hrad` holds, and is contained in it.  The skew
derivations `derL i`, `derR i` of the space of words then descend to `U⁺`.

## Main results

* `Uq.eval_E_mem_gradedPart`, `Uq.eval_E_comp`: `x ↦ x⁺` is compatible with the gradings.
* `Uq.mem_radical_of_eval_E_eq_zero`: the kernel of `x ↦ x⁺` lies in the radical.
* `Uq.derL_mem_radical_of_stable`: a graded subspace `B` of `U`, stable under all `derR j` and
  without elements of degree `α_i`, is killed by `derL i`.
-/

namespace QuantumGroup

namespace Words

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] (q : kˣ) (C : CartanDatum I)

/-- An element without constant term all of whose right derivatives lie in the radical lies in
the radical. -/
theorem mem_radical_of_derR_mem {x : List I →₀ k} (h0 : x [] = 0)
    (h : ∀ i, derR q C i x ∈ radical q C) : x ∈ radical q C := by
  have h1 : rev x ∈ radical q C := by
    refine mem_radical_of_derL_eq_zero q C (by rw [rev_apply_nil, h0]) fun i => ?_
    rw [derL_rev]
    exact rev_mem_radical q C (h i)
  have h2 := rev_mem_radical q C h1
  rwa [rev_rev] at h2

/-- An element of the space of words is the sum of its weight components. -/
theorem sum_comp (x : List I →₀ k) :
    ∑ ν ∈ x.support.image (fun w : List I => (w : Multiset I)), comp ν x = x := by
  classical
  have h := scale_eq_sum_comp (fun _ => (1 : k)) x
    (x.support.image fun w : List I => (w : Multiset I)) fun w hw => Finset.mem_image_of_mem _ hw
  simp only [one_smul] at h
  rw [← h]
  ext w
  rw [scale_apply, one_mul]

end Words

namespace Uq

section general

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
  (q : kˣ) (R : LatticeDatum C Λ)

/-- A product of generators `E i` along a word is homogeneous of degree the sum of the simple
roots of its letters. -/
theorem prod_E_mem_gradedPart (w : List I) :
    (w.map (E k q R)).prod ∈ gradedPart k q R (w.map R.root).sum := by
  induction w with
  | nil => exact SetLike.GradedOne.one_mem
  | cons i w ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons]
    exact SetLike.mul_mem_graded (E_mem_gradedPart k q R i) ih

/-- The image in `U⁺` of an element of weight `ν` of the space of words is homogeneous of
degree the sum of the simple roots in `ν`. -/
theorem eval_E_mem_gradedPart {ν : Multiset I} {x : List I →₀ k} (hx : x ∈ Words.wt k ν) :
    Words.eval (E k q R) x ∈ gradedPart k q R (ν.map R.root).sum := by
  refine (Words.wt_le_comap (Words.eval (E k q R)) (gradedPart k q R (ν.map R.root).sum) ν
    fun w hw => ?_) hx
  rw [Words.eval_single, one_smul, ← hw, Multiset.map_coe, Multiset.sum_coe]
  exact prod_E_mem_gradedPart q R w

variable [DecidableEq I]

/-- If `q` is not a root of unity, an element of the space of words whose image in `U⁺` is zero
lies in the radical of the form. -/
theorem mem_radical_of_eval_E_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hR : ∀ i, ∃ wt' : Λ →+ ℤ, wt' (R.root i) ≠ 0) {x : List I →₀ k}
    (h : Words.eval (E k q R) x = 0) : x ∈ Words.radical q C := by
  have h1 : Words.eval (F k q R) x = 0 := by
    have h2 := congrArg (chevalleyHom k q R) h
    rw [map_zero, Words.map_eval] at h2
    simpa using h2
  have h0 : evalVec q R (vermaVac q R 0) x = 0 := by
    rw [evalVec_apply, h1, zero_smul]
  exact Words.serreSub_le_radical q R hq hR ((evalVec_vermaVac_eq_zero_iff _).mp h0)

end general

section rootLattice

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] (q : kˣ) (C : CartanDatum I)

/-- The coefficient of the simple root `α_i` in the sum of the simple roots of a multiset of
letters is the multiplicity of `i`. -/
theorem sum_map_root_apply (ν : Multiset I) (i : I) :
    (ν.map (RootDatum.rootLattice C).root).sum i = (ν.count i : ℤ) := by
  induction ν using Multiset.induction with
  | empty => simp
  | cons j ν ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply, ih, LatticeDatum.rootLattice_root,
      Multiset.count_cons, Finsupp.single_apply]
    split_ifs with h1 h2 h2
    · push_cast; ring
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · push_cast; ring

/-- A multiset of letters is determined by the sum of its simple roots in the root lattice. -/
theorem sum_map_root_injective :
    Function.Injective fun ν : Multiset I => (ν.map (RootDatum.rootLattice C).root).sum := by
  intro ν μ h
  ext i
  have h1 := DFunLike.congr_fun h i
  simp only [sum_map_root_apply] at h1
  exact_mod_cast h1

omit [DecidableEq I] in
/-- Every simple root of the root lattice datum is separated from zero by an integral weight. -/
theorem exists_weight_root_ne_zero (i : I) :
    ∃ wt' : (I →₀ ℤ) →+ ℤ, wt' ((RootDatum.rootLattice C).root i) ≠ 0 :=
  ⟨Finsupp.applyAddHom i, by simp⟩

/-- The image in `U⁺` of the component of weight `ν` of an element of the space of words is the
homogeneous component of the image, of degree the sum of the simple roots in `ν`. -/
theorem eval_E_comp (ν : Multiset I) (x : List I →₀ k) :
    Words.eval (E k q (RootDatum.rootLattice C)) (Words.comp ν x) =
      degreeProj k q (RootDatum.rootLattice C) (ν.map (RootDatum.rootLattice C).root).sum
        (Words.eval (E k q (RootDatum.rootLattice C)) x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single w c =>
    rw [Words.comp_single, degreeProj_of_mem k q _
      (eval_E_mem_gradedPart q (RootDatum.rootLattice C) (Words.single_mem_wt w c))]
    by_cases h : (w : Multiset I) = ν
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg fun h' => h (sum_map_root_injective C h'), map_zero]

variable {q C}

/-- If `q` is not a root of unity and the radical of the form on words is killed in `U⁺`, then
the kernel of `x ↦ x⁺` is the radical. -/
theorem eval_E_eq_zero_iff (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hrad : ∀ x ∈ Words.radical q C, Words.eval (E k q (RootDatum.rootLattice C)) x = 0)
    (x : List I →₀ k) :
    Words.eval (E k q (RootDatum.rootLattice C)) x = 0 ↔ x ∈ Words.radical q C :=
  ⟨mem_radical_of_eval_E_eq_zero q _ hq (exists_weight_root_ne_zero C), hrad x⟩

/-- A graded subspace `B` of `U`, stable under the skew derivations `derR j` of `U⁺` and without
nonzero elements of degree `α_i`, is killed by the skew derivation `derL i`: if `x⁺` lies in
`B`, then `derL i x` lies in the radical. -/
theorem derL_mem_radical_of_stable (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (B : Submodule k (Uq k q (RootDatum.rootLattice C)))
    (hgr : ∀ (μ : I →₀ ℤ) (u : Uq k q (RootDatum.rootLattice C)), u ∈ B →
      degreeProj k q (RootDatum.rootLattice C) μ u ∈ B)
    (hr : ∀ (j : I) (x : List I →₀ k), Words.eval (E k q (RootDatum.rootLattice C)) x ∈ B →
      Words.eval (E k q (RootDatum.rootLattice C)) (Words.derR q C j x) ∈ B)
    (i : I)
    (hi : ∀ u ∈ B, u ∈ gradedPart k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) →
      u = 0)
    (x : List I →₀ k) (hx : Words.eval (E k q (RootDatum.rootLattice C)) x ∈ B) :
    Words.derL q C i x ∈ Words.radical q C := by
  have hc := Words.cst_ne_zero (C := C) hq i
  -- the homogeneous case, by induction on the length
  have key : ∀ (n : ℕ) (ν : Multiset I) (x : List I →₀ k), Multiset.card ν = n →
      x ∈ Words.wt k ν → Words.eval (E k q (RootDatum.rootLattice C)) x ∈ B →
      Words.derL q C i x ∈ Words.radical q C := by
    intro n
    induction n with
    | zero =>
      intro ν x hν hx _
      have hi' : i ∉ ν := by
        rw [Multiset.card_eq_zero.mp hν]
        exact Multiset.notMem_zero i
      rw [Words.derL_eq_zero_of_notMem q C hx hi']
      exact Submodule.zero_mem _
    | succ n ih =>
      intro ν x hν hx hxB
      by_cases hi' : i ∈ ν
      swap
      · rw [Words.derL_eq_zero_of_notMem q C hx hi']
        exact Submodule.zero_mem _
      obtain ⟨ν', rfl⟩ := Multiset.exists_cons_of_mem hi'
      rw [Multiset.card_cons, Nat.succ_inj] at hν
      by_cases hν' : ν' = 0
      · subst hν'
        have h1 := eval_E_mem_gradedPart q (RootDatum.rootLattice C) hx
        rw [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero,
          add_zero] at h1
        have h2 := hi _ hxB h1
        exact Words.derL_mem_radical q C hc
          (mem_radical_of_eval_E_eq_zero q _ hq (exists_weight_root_ne_zero C) h2)
      · refine Words.mem_radical_of_derR_mem q C
          (Words.apply_nil_of_mem_wt (Words.derL_mem_wt q C hx) hν') fun j => ?_
        rw [← Words.derL_derR_comm]
        by_cases hj : j ∈ i ::ₘ ν'
        · obtain ⟨ν'', hν''⟩ := Multiset.exists_cons_of_mem hj
          rw [hν''] at hx
          refine ih ν'' _ ?_ (Words.derR_mem_wt q C hx) (hr j x hxB)
          have h3 := congrArg Multiset.card hν''
          rw [Multiset.card_cons, Multiset.card_cons, hν] at h3
          omega
        · rw [Words.derR_eq_zero_of_notMem q C hx hj, map_zero]
          exact Submodule.zero_mem _
  rw [← Words.sum_comp x, map_sum]
  refine Submodule.sum_mem _ fun ν _ => ?_
  refine key _ ν _ rfl (Words.comp_mem_wt ν x) ?_
  rw [eval_E_comp]
  exact hgr _ _ hx

end rootLattice

end Uq

end QuantumGroup
