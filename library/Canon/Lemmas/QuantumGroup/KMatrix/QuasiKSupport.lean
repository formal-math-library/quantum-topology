/-
The degrees of the components of a quasi-K-matrix.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.QuasiKFamily
import Canon.Lemmas.QuantumGroup.SymmetricPair.CoidealComm
import Canon.Lemmas.QuantumGroup.DCK.BracketWeight

/-!
# The degrees of the components of a quasi-K-matrix

A component `Υ_μ` of a quasi-K-matrix is nonzero only for `Θ μ = -μ`.  An element of `U⁺` of
nonzero degree is determined by its skew derivations, so a nonzero `Υ_μ` comes from a nonzero
`Υ_(μ-β_i)`, or from a nonzero `t_i` and `Υ_(μ-α_i)`; `Θ` negates `β_i = α_i - Θ α_i`, and it
negates `α_i` when `t_i` is not zero.

## Main results

* `Uq.exists_eval_eq_of_mem_gradedPart`: an element of `U⁺` of nonzero degree is a combination of
  nonempty products of the `E_i`.
* `Uq.thetaWord_eq_neg_of_quasiKRight_ne_zero`: one step of the recursion.
* `Uq.IsQuasiKFamily.thetaWord_eq_neg`: `Θ μ = -μ` when `Υ_μ` is not zero.
* `Uq.IsQuasiKFamily.commute_K`: the components commute with `K_β` for `Θ β = β`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} {C : CartanDatum I} {X : Set I} {τ : Equiv.Perm I} {w : List I}

/-- The form of the root lattice is invariant under the diagram automorphisms. -/
theorem latticeForm_mapDomain (hτ : C.IsFormAutomorphism τ) (μ ν : I →₀ ℤ) :
    C.latticeForm (Finsupp.mapDomain τ μ) (Finsupp.mapDomain τ ν) = C.latticeForm μ ν := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [Finsupp.mapDomain_add, map_add, AddMonoidHom.add_apply, hf, hg]
  | single i m =>
    induction ν using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [Finsupp.mapDomain_add, map_add, hf, hg]
    | single j n =>
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, latticeForm_single_single,
        latticeForm_single_single, hτ.cartan_apply, hτ.d_apply]

/-- The form is invariant under `Θ`. -/
theorem latticeForm_thetaWord (hτ : C.IsFormAutomorphism τ) (μ ν : I →₀ ℤ) :
    C.latticeForm (C.thetaWord τ w μ) (C.thetaWord τ w ν) = C.latticeForm μ ν := by
  rw [thetaWord_apply, thetaWord_apply, map_neg, map_neg, AddMonoidHom.neg_apply, neg_neg,
    latticeForm_wordProd, latticeForm_mapDomain hτ]

variable [Fintype I]

/-- `-Θ α_i` is a positive root for `i` outside `X`. -/
theorem IsFormAdmissiblePair.neg_satakeTheta_single_nonneg (hadm : C.IsFormAdmissiblePair X τ)
    (hw : C.IsLongestWordIn X w) {i : I} (hi : i ∉ X) :
    0 ≤ -C.thetaWord τ w (Finsupp.single i 1) := by
  have hτi : τ i ∉ X := fun h => hi ((hadm.apply_mem_iff i).1 h)
  rw [thetaWord_apply, neg_neg, Finsupp.mapDomain_single]
  refine (C.wordProd_single_nonneg_or_nonpos w (τ i)).resolve_right fun h => ?_
  have h1 := Finsupp.le_def.mp h (τ i)
  rw [C.wordProd_apply_of_not_mem fun h' => hτi (hw.1 _ h'), Finsupp.single_eq_same,
    Finsupp.zero_apply] at h1
  omega

omit [Fintype I] in
/-- `Θ α_i = -α_i` when `i` is fixed by `τ` and orthogonal to `X`. -/
theorem thetaWord_single_eq_neg (hwX : ∀ l ∈ w, l ∈ X) {i : I} (hi : τ i = i)
    (h : ∀ l ∈ X, C.cartan i l = 0) :
    C.thetaWord τ w (Finsupp.single i 1) = -Finsupp.single i 1 := by
  rw [thetaWord_apply, Finsupp.mapDomain_single, hi, neg_inj]
  clear hi
  induction w with
  | nil => rfl
  | cons l w ih =>
    have hl : C.cartan l i = 0 := by
      have h' := C.symm i l
      rw [h l (hwX l (List.mem_cons_self ..)), mul_zero] at h'
      exact (mul_eq_zero.mp h'.symm).resolve_left (by exact_mod_cast (C.d_pos l).ne')
    rw [wordProd_cons, AddMonoidHom.comp_apply, ih fun x hx => hwX x (List.mem_cons_of_mem _ hx),
      rootLatticeReflection_apply, simpleCoroot_single, hl]
    simp

end CartanDatum

namespace Uq

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

omit [DecidableEq I] in
/-- An element of `U⁺` of nonzero degree is a combination of nonempty products of the `E_i`. -/
theorem exists_eval_eq_of_mem_gradedPart {μ : I →₀ ℤ} (hμ : μ ≠ 0)
    {u : Uq k q (RootDatum.rootLattice C)} (hu : u ∈ posSub q (RootDatum.rootLattice C))
    (hμu : u ∈ gradedPart k q (RootDatum.rootLattice C) μ) :
    ∃ x : List I →₀ k, x [] = 0 ∧
      Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = u := by
  classical
  obtain ⟨y, rfl⟩ := hu
  set R := RootDatum.rootLattice C
  refine ⟨∑ w ∈ y.support,
    if (w.map R.root).sum = μ then Finsupp.single w (y w) else 0, ?_, ?_⟩
  · rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    split_ifs with h
    · refine Finsupp.single_eq_of_ne fun h' => hμ ?_
      subst h'
      simpa using h.symm
    · rfl
  · rw [map_sum]
    conv_rhs => rw [← (degreeProj_of_mem k q R hμu μ).trans (if_pos rfl)]
    conv_rhs => rw [← Finsupp.sum_single y, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Words.eval_single, map_smul, degreeProj_of_mem k q R (prod_E_mem_gradedPart q R w) μ]
    split_ifs
    · rw [Words.eval_single]
    · rw [map_zero, smul_zero]

variable [Fintype I] {X : Set I} {τ : Equiv.Perm I} {w : List I} {c t : {i // i ∉ X} → k}
  {Υ : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C)}

/-- A step of the recursion keeps the degrees negated by `Θ`. -/
theorem thetaWord_eq_neg_of_quasiKRight_ne_zero (hadm : C.IsFormAdmissiblePair X τ)
    (hw : C.IsLongestWordIn X w) (ht : ∀ j, t j ≠ 0 → τ j = j ∧ ∀ l ∈ X, C.cartan j l = 0)
    {μ : I →₀ ℤ} {i : I} (hi : quasiKRight k q C X τ w c t Υ μ i ≠ 0)
    (hα : Υ (μ - Finsupp.single i 1) ≠ 0 →
      C.thetaWord τ w (μ - Finsupp.single i 1) = -(μ - Finsupp.single i 1))
    (hβ : Υ (μ - (Finsupp.single i 1 - C.thetaWord τ w (Finsupp.single i 1))) ≠ 0 →
      C.thetaWord τ w (μ - (Finsupp.single i 1 - C.thetaWord τ w (Finsupp.single i 1))) =
        -(μ - (Finsupp.single i 1 - C.thetaWord τ w (Finsupp.single i 1)))) :
    C.thetaWord τ w μ = -μ := by
  rw [quasiKRight] at hi
  by_cases hiX : i ∈ X
  · exact absurd (dif_pos hiX) hi
  rw [dif_neg hiX] at hi
  by_cases h1 : Υ (μ - (Finsupp.single i 1 - C.thetaWord τ w (Finsupp.single i 1))) = 0
  · have h2 : t ⟨i, hiX⟩ ≠ 0 ∧ Υ (μ - Finsupp.single i 1) ≠ 0 := by
      refine ⟨fun h => hi ?_, fun h => hi ?_⟩ <;> simp [h1, h]
    obtain ⟨hτi, hperp⟩ := ht _ h2.1
    have h := hα h2.2
    rw [map_sub, C.thetaWord_single_eq_neg hw.1 hτi hperp] at h
    linear_combination (norm := abel) h
  · have h := hβ h1
    rw [map_sub, map_sub, hadm.thetaWord_thetaWord hw] at h
    linear_combination (norm := abel) h

/-- A component of a quasi-K-matrix is zero, or its degree is negated by `Θ`. -/
theorem IsQuasiKFamily.thetaWord_eq_neg (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hadm : C.IsFormAdmissiblePair X τ)
    (hw : C.IsLongestWordIn X w) (ht : ∀ j, t j ≠ 0 → τ j = j ∧ ∀ l ∈ X, C.cartan j l = 0)
    (hΥ : IsQuasiKFamily k q C X τ w c t Υ) :
    ∀ μ, Υ μ ≠ 0 → C.thetaWord τ w μ = -μ := by
  classical
  suffices h : ∀ (n : ℕ) (μ : I →₀ ℤ), (∑ i, μ i).toNat = n → Υ μ ≠ 0 →
      C.thetaWord τ w μ = -μ from fun μ => h _ μ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro μ hn hμ0
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have hnn : ∀ ν, Υ ν ≠ 0 → 0 ≤ ν := fun ν hν => by_contra fun h =>
    hν (hΥ.apply_of_not_nonneg ν h)
  obtain ⟨i, hi⟩ : ∃ i, derRU q (RootDatum.rootLattice C) i (Υ μ) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    obtain ⟨x, h0, hx⟩ :=
      exists_eval_eq_of_mem_gradedPart hμ (hΥ.mem_posSub μ) (hΥ.mem_gradedPart μ)
    exact hμ0 (hx ▸ eval_eq_zero_of_forall_derRU_eq_zero hq
      (eval_E_eq_zero_iff_mem_radical hC hq) h0 fun j => hx.symm ▸ h j)
  rw [hΥ.derRU_apply] at hi
  have hiX : i ∉ X := fun h => hi (dif_pos h)
  have hsum : ∀ β : I →₀ ℤ, 1 ≤ ∑ l, β l → Υ (μ - β) ≠ 0 →
      C.thetaWord τ w (μ - β) = -(μ - β) := fun β h1 hne => by
    have h2 : ∑ l, (μ - β) l = ∑ l, μ l - ∑ l, β l := by simp [Finset.sum_sub_distrib]
    have h0 : 0 ≤ ∑ l, (μ - β) l :=
      Finset.sum_nonneg fun l _ => Finsupp.le_def.mp (hnn _ hne) l
    exact ih _ (by omega) _ rfl hne
  refine thetaWord_eq_neg_of_quasiKRight_ne_zero hadm hw ht hi
    (hsum _ (by simp [Finsupp.single_apply])) (hsum _ ?_)
  have h3 : ∀ l, C.thetaWord τ w (Finsupp.single i 1) l ≤ 0 := fun l => by
    have h4 := Finsupp.le_def.mp (hadm.neg_satakeTheta_single_nonneg hw hiX) l
    simp only [Finsupp.neg_apply, Finsupp.zero_apply] at h4
    omega
  have := Finset.sum_nonpos fun l (_ : l ∈ Finset.univ) => h3 l
  simp only [Finsupp.sub_apply, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i (fun l _ hl => Finsupp.single_eq_of_ne hl) (by simp),
    Finsupp.single_eq_same]
  omega

/-- The components of a quasi-K-matrix commute with `K_β` for `Θ β = β`. -/
theorem IsQuasiKFamily.commute_K (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w)
    (ht : ∀ j, t j ≠ 0 → τ j = j ∧ ∀ l ∈ X, C.cartan j l = 0)
    (hΥ : IsQuasiKFamily k q C X τ w c t Υ) {β : I →₀ ℤ} (hβ : C.thetaWord τ w β = β)
    (μ : I →₀ ℤ) : Commute (K k q (RootDatum.rootLattice C) β) (Υ μ) := by
  by_cases hμ : Υ μ = 0
  · rw [hμ]; exact Commute.zero_right _
  have h := C.latticeForm_thetaWord (w := w) hadm.isFormAutomorphism μ β
  rw [hΥ.thetaWord_eq_neg hC hq hadm hw ht μ hμ, hβ, map_neg, AddMonoidHom.neg_apply] at h
  have h0 : C.latticeForm μ β = 0 := by omega
  show _ = _
  rw [K_mul_of_mem_gradedPart (hΥ.mem_gradedPart μ), h0, zpow_zero, Units.val_one, one_smul]

end Uq

end QuantumGroup
