/-
Spanning sets of symmetric pair coideal subalgebras.
-/
import Canon.Lemmas.QuantumGroup.SymmetricPair.SerreRelation

/-!
# `B_{c,s}` is spanned by the `a B_J`

If the products `F_J` along the words of a set `W` span `U⁻`, weight by weight, then the products
`a B_J` with `a ∈ P_Θ` and `J ∈ W` span `B_{c,s}` (`Uq.wordSubalgebra_le_span`).

By induction on the length `n` of `J`: a linear relation between the `F_J` comes from the quantum
Serre relations (`Uq.mem_span_serreRelator`), and the Serre elements of the `B_i` are combinations
of shorter products (`Uq.qSerre_coidealGen_mem_coidealSpan`), so every relation between the `F_J`
of length `n` holds between the `B_J` up to shorter ones.
-/

namespace QuantumGroup.Uq

open Finsupp

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {σ : RatFunc ℚ →+* k} {X : Set I} {τ : Equiv.Perm I} {w : List I}
  {c s : {i // i ∉ X} → k}
variable (hσ : σ RatFunc.X = q) (hC : C.IsFiniteType) (hadm : C.IsFormAdmissiblePair X τ)
  (hw : C.IsLongestWordIn X w) (hcs : C.IsWordAdmissibleParameters X τ w c s)
include hσ hC hadm hw hcs

/-- Every `B_J` is in the span of the `a B_J'` with `J'` in a spanning set of words. -/
theorem coidealWord_mem_coidealSpan_of_spanning (W : Set (List I))
    (hW : ∀ J, negWord k q C J ∈
      Submodule.span k (negWord k q C '' {J' | J' ∈ W ∧ J'.Perm J}))
    (J : List I) : coidealWord k q C X τ w c s J ∈ coidealSpan q C τ w c s W := by
  classical
  have hstep := fun i a => coidealGen_mul_mem_of_isAdmissiblePair (c := c) (s := s) hσ hC hadm hw
    hcs i (a := a)
  induction hn : J.length using Nat.strong_induction_on generalizing J with
  | _ n ih =>
    have hlt : coidealSpan q C τ w c s {J' | J'.length < n} ≤ coidealSpan q C τ w c s W := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, ha, J', hJ', rfl⟩
      exact mul_mem_coidealSpan ha (ih _ hJ' J' rfl)
    obtain ⟨l, hl, hlJ⟩ :=
      (Finsupp.mem_span_image_iff_linearCombination k).mp (hW J)
    have hker : linearCombination k (negWord k q C) (single J 1 - l) = 0 := by
      rw [map_sub, linearCombination_single, one_smul, hlJ, sub_self]
    set Φ : List I → Uq k q (RootDatum.rootLattice C) :=
      fun J' => if J'.length = n then coidealWord k q C X τ w c s J' else 0
    have hrel : linearCombination k Φ (single J 1 - l) ∈
        coidealSpan q C τ w c s {J' | J'.length < n} := by
      have hmem := mem_span_serreRelator hker
      generalize single J 1 - l = x at hmem
      induction hmem using Submodule.span_induction with
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
      | mem x hx =>
        obtain ⟨a, b, u, t, hab, rfl⟩ := hx
        rw [sum_serreRelator_eq]
        set N := C.serreExp a b
        have hlen : ∀ m ∈ Finset.range (N + 1),
            (u ++ serreWord a b N m ++ t).length = u.length + (N + 1) + t.length := fun m hm => by
          simp [length_serreWord a b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), add_assoc]
        by_cases hsum : u.length + (N + 1) + t.length = n
        · have hY : ∑ m ∈ Finset.range (N + 1), ((-1 : k) ^ m * qBinomial (q ^ C.d a) N m) •
              Φ (u ++ serreWord a b N m ++ t) =
              coidealWord k q C X τ w c s u *
                qSerre k (q ^ C.d a) N (coidealGen k q C X τ w c s a)
                  (coidealGen k q C X τ w c s b) *
                coidealWord k q C X τ w c s t := by
            rw [qSerre_eq_sum_serreWord, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m hm => ?_
            simp only [Φ]
            rw [if_pos ((hlen m hm).trans hsum), coidealWord_append, coidealWord_append,
              mul_smul_comm, smul_mul_assoc]
            rfl
          rw [hY]
          have hmem := qSerre_coidealGen_mem_coidealSpan hσ hC hadm hw hcs hab
          generalize qSerre k (q ^ C.d a) N (coidealGen k q C X τ w c s a)
            (coidealGen k q C X τ w c s b) = y at hmem
          induction hmem using Submodule.span_induction with
          | zero => rw [mul_zero, zero_mul]; exact zero_mem _
          | add x y _ _ hx hy => rw [mul_add, add_mul]; exact add_mem hx hy
          | smul r x _ hx => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
          | mem y hy =>
            obtain ⟨p, hp, J', hJ', rfl⟩ := hy
            rw [← mul_assoc, mul_assoc, ← coidealWord_append]
            have hu := coidealWord_mul_mem hstep u hp
            generalize coidealWord k q C X τ w c s u * p = z at hu
            induction hu using Submodule.span_induction with
            | zero => rw [zero_mul]; exact zero_mem _
            | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
            | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
            | mem z hz =>
              obtain ⟨p', hp', u', hu', rfl⟩ := hz
              rw [mul_assoc, ← coidealWord_append]
              refine Submodule.subset_span ⟨p', hp', _, ?_, rfl⟩
              have h1 := hu'.length_le
              simp only [Set.mem_ofPred_eq, List.length_append] at hJ' ⊢
              omega
        · rw [Finset.sum_eq_zero fun m hm => by
            simp only [Φ]
            rw [if_neg (by rw [hlen m hm]; exact hsum), smul_zero]]
          exact zero_mem _
    rw [map_sub, linearCombination_single, one_smul,
      show Φ J = coidealWord k q C X τ w c s J from if_pos hn] at hrel
    rw [← sub_add_cancel (coidealWord k q C X τ w c s J) (linearCombination k Φ l)]
    refine add_mem (hlt hrel) ?_
    rw [linearCombination_apply]
    refine Submodule.sum_mem _ fun J' hJ' => Submodule.smul_mem _ _ ?_
    obtain ⟨hJW, hperm⟩ := (Finsupp.mem_supported _ _).mp hl hJ'
    simp only [Φ]
    rw [if_pos (hperm.length_eq.trans hn)]
    exact coidealWord_mem_coidealSpan hJW

/-- **`B_{c,s}` is spanned by the `a B_J`**, `a ∈ P_Θ`, for the words `J` of a set whose `F_J`
span `U⁻` weight by weight. -/
theorem wordSubalgebra_le_span (W : Set (List I))
    (hW : ∀ J, negWord k q C J ∈
      Submodule.span k (negWord k q C '' {J' | J' ∈ W ∧ J'.Perm J})) :
    Subalgebra.toSubmodule (wordSubalgebra k q C X τ w c s) ≤
      Submodule.span k {x | ∃ a ∈ thetaPositive k q C X τ w, ∃ J ∈ W,
        x = a * coidealWord k q C X τ w c s J} := by
  have hall := coidealWord_mem_coidealSpan_of_spanning hσ hC hadm hw hcs W hW
  have hle : coidealSpan q C τ w c s Set.univ ≤ coidealSpan q C τ w c s W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, J, -, rfl⟩
    exact mul_mem_coidealSpan ha (hall J)
  have hstep := fun i a => coidealGen_mul_mem_of_isAdmissiblePair (c := c) (s := s) hσ hC hadm hw
    hcs i (a := a)
  intro x hx
  rw [Subalgebra.mem_toSubmodule,
    wordSubalgebra_eq_adjoin fun _ hj => hadm.thetaWord_single_of_mem hw hj] at hx
  suffices h : ∀ y ∈ coidealSpan q C τ w c s Set.univ, x * y ∈ coidealSpan q C τ w c s Set.univ by
    have h1 := h 1 (coidealWord_mem_coidealSpan (J := []) trivial)
    rw [mul_one] at h1
    exact hle h1
  induction hx using Algebra.adjoin_induction with
  | mem g hg =>
    intro y hy
    rcases hg with hg | ⟨i, rfl⟩
    · exact mul_mem_coidealSpan hg hy
    · exact coidealGen_mul_mem_coidealSpan hstep (fun _ _ => trivial) (fun _ _ => trivial) hy
  | algebraMap r => intro y hy; rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ hy
  | add a b _ _ ha hb => intro y hy; rw [add_mul]; exact add_mem (ha y hy) (hb y hy)
  | mul a b _ _ ha hb => intro y hy; rw [mul_assoc]; exact ha _ (hb y hy)

end QuantumGroup.Uq
