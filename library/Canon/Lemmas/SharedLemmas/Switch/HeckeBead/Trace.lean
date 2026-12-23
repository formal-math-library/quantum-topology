import Canon.Lemmas.SharedLemmas.Switch.HeckeBead.Weight
import Canon.Lemmas.Hecke.Bead.Rep
import Canon.Lemmas.Hecke.ConjAnti
import Canon.Lemmas.Hecke.IsOcneanuTrace

/-!
# The Ocneanu trace as a weighted trace of the path representation

At `q = exp (2 π i / l)` the Hecke algebra acts on the bead paths, and the weights of the
configurations at the ends of the paths give a weighted trace. Normalised with the quantum integer
`[k]`, which is `balancedInt` at `v = exp (π i / l)`, it is the Ocneanu trace with parameter
`v ^ (k + 1) / [k]`. Since the representation respects the star operations and the weights are
positive, this trace is positive.

## Main results

* `SharedLemmas.HeckeBead.isOcneanuTrace_apply`: the Ocneanu trace as a sum over paths.
* `SharedLemmas.HeckeBead.isOcneanuTrace_nonneg`: its positivity.
-/

open Finset HeckeAlgebraB HeckeAlgebraB.Bead
open HeckeAlgebraB.TensorRep (posL posR)
open scoped ComplexConjugate ComplexOrder Matrix

namespace SharedLemmas.HeckeBead

variable {l k n : ℕ}

/-- A path is determined by its last move and the path before it. -/
theorem path_ext_iff {g g' : Path l k (n + 1)} :
    g = g' ↔ g.last = g'.last ∧ g.init = g'.init := by
  rw [Subtype.ext_iff, Subtype.ext_iff, funext_iff, Fin.forall_fin_succ', and_comm, funext_iff]
  rfl

/-- The end of a path is the end of the path before the last move, with this move made. -/
theorem finish_eq_move (g : Path l k (n + 1)) : g.finish = move g.init.finish g.last := by
  conv_lhs => rw [← snocEquiv.apply_symm_apply g]
  exact Path.finish_snoc _ _ g.movable_last

variable [NeZero l]

/-- A weighted sum over paths as a sum over the last moves of the paths with one move less. -/
theorem sum_path_succ (F : Path l k n → ZMod l → ℂ) :
    ∑ g : Path l k (n + 1), (weight g.finish : ℂ) * F g.init g.last = ∑ p : Path l k n,
      ∑ c : {c // Movable p.finish c}, (weight (move p.finish c) : ℂ) * F p c := by
  rw [← Fintype.sum_sigma' (fun (p : Path l k n) (c : {c // Movable p.finish c}) =>
    (weight (move p.finish c) : ℂ) * F p c), ← snocEquiv.symm.sum_comp]
  exact sum_congr rfl fun g _ => by rw [finish_eq_move]; rfl

/-- A crossing among the first `n` moves does not see the last one. -/
theorem genMat_castLE (i : Fin (n - 1)) (g g' : Path l k (n + 1)) :
    genMat (Fin.castLE (Nat.sub_le_sub_right n.le_succ 1) i : Fin (n + 1 - 1)) g g' =
      if g.last = g'.last then genMat i g.init g'.init else 0 := by
  have hL : posL (Fin.castLE (Nat.sub_le_sub_right n.le_succ 1) i : Fin (n + 1 - 1)) =
    (posL i).castSucc := Fin.ext rfl
  have hR : posR (Fin.castLE (Nat.sub_le_sub_right n.le_succ 1) i : Fin (n + 1 - 1)) =
    (posR i).castSucc := Fin.ext rfl
  have hsw : g.1 = g'.1 ∘ Equiv.swap (posL i).castSucc (posR i).castSucc ↔
      g.last = g'.last ∧ g.init.1 = g'.init.1 ∘ Equiv.swap (posL i) (posR i) := by
    rw [funext_iff, Fin.forall_fin_succ', and_comm, funext_iff]
    simp only [Function.comp_apply, ← (Fin.castSucc_injective n).map_swap,
      Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne' (Fin.castSucc_lt_last _).ne']
    rfl
  simp only [genMat, hL, hR, path_ext_iff (g := g), hsw]
  by_cases h : g.last = g'.last
  · simp only [h, true_and, if_true]
    rfl
  · simp [h]

/-- An element of the algebra on fewer strands does not see the last move. -/
theorem rep_incl (hl : 3 ≤ l) (x : HeckeAlgebraB ℂ (root l - 1) (root l) n)
    (g g' : Path l k (n + 1)) :
    rep hl k (n + 1) (incl _ _ n.le_succ x) g g' =
      if g.last = g'.last then rep hl k n x g.init g'.init else 0 := by
  classical
  induction x using Induced.induction_left generalizing g g' with
  | h1 => simp only [map_one, Matrix.one_apply, path_ext_iff, ite_and]
  | hadd x y hx hy => simp only [map_add, Matrix.add_apply, hx, hy]; split <;> simp
  | hsmul r x hx => simp only [map_smul, Matrix.smul_apply, hx, smul_ite, smul_zero]
  | hmul i x hx =>
    simp only [map_mul, incl_T, rep_T, Matrix.mul_apply, genMat_castLE, hx, ite_mul, zero_mul,
      mul_ite, mul_zero, ← ite_and]
    by_cases h : g.last = g'.last
    · simp only [h, if_true, eq_comm (a := g'.last), and_self]
      rw [← sum_filter]
      refine sum_of_injOn Path.init (fun m hm m' hm' e => path_ext_iff.2 ⟨?_, e⟩)
        (fun _ _ => mem_coe.2 (mem_univ _)) (fun m _ hm => ?_) fun _ _ => rfl
      · rw [(mem_filter.1 hm).2, (mem_filter.1 hm').2]
      · refine mul_eq_zero_of_right _ (rep_apply_eq_zero hl x fun e => hm
          ⟨m.snoc g'.last (e ▸ g'.movable_last), mem_filter.2 ⟨mem_univ _, ?_⟩, Subtype.ext ?_⟩)
        · exact Fin.snoc_last (α := fun _ => ZMod l) _ _
        · exact Fin.init_snoc (α := fun _ => ZMod l) _ _
    · rw [if_neg h]
      exact sum_eq_zero fun m _ => if_neg fun hm => h (hm.2.trans hm.1)

/-- The diagonal of the product of an element on fewer strands with the last generator. -/
theorem rep_incl_mul_T_apply_self (hl : 3 ≤ l) (x : HeckeAlgebraB ℂ (root l - 1) (root l) (n + 1))
    (g : Path l k (n + 2)) :
    rep hl k (n + 2) (incl _ _ (n + 1).le_succ x * T _ _ (n := n + 2) (Fin.last n)) g g =
      rep hl k (n + 1) x g.init g.init * Bead.diag g.init.last g.last := by
  have hne := ne_posL_posR g (Fin.last n)
  rw [map_mul, rep_T, Matrix.mul_apply, sum_eq_single g (fun m _ hm => ?_) (by simp), rep_incl,
    if_pos rfl, genMat, if_pos rfl, if_neg fun e => hne ?_, add_zero]
  · rfl
  · have := congrFun e (posL (Fin.last n))
    rwa [Function.comp_apply, Equiv.swap_apply_left] at this
  · rw [rep_incl, genMat, if_neg hm, zero_add]
    split_ifs with h1 h2
    · have := congrFun h2 (posR (Fin.last n))
      rw [Function.comp_apply, Equiv.swap_apply_right] at this
      exact absurd (this.symm.trans h1.symm) hne
    all_goals simp

/-- The weighted trace of an element on fewer strands. -/
theorem sum_weight_mul_rep_incl (hl : 3 ≤ l) (hkl : k < l)
    (x : HeckeAlgebraB ℂ (root l - 1) (root l) n) :
    ∑ g : Path l k (n + 1), (weight g.finish : ℂ) * rep hl k (n + 1) (incl _ _ n.le_succ x) g g =
      balancedInt (halfUnit l) k *
        ∑ p : Path l k n, (weight p.finish : ℂ) * rep hl k n x p p := by
  simp only [rep_incl, if_true, sum_path_succ fun p _ => rep hl k n x p p, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_mul, sum_weight_move (by omega), Path.finish, p.2.card_beads hkl.le n le_rfl, mul_assoc]

/-- The weighted trace of the product of an element on fewer strands with the last generator. -/
theorem sum_weight_mul_rep_incl_mul_T (hl : 3 ≤ l) (hkl : k < l)
    (x : HeckeAlgebraB ℂ (root l - 1) (root l) (n + 1)) :
    ∑ g : Path l k (n + 2), (weight g.finish : ℂ) *
        rep hl k (n + 2) (incl _ _ (n + 1).le_succ x * T _ _ (n := n + 2) (Fin.last n)) g g =
      halfUnit l ^ (k + 1) *
        ∑ p : Path l k (n + 1), (weight p.finish : ℂ) * rep hl k (n + 1) x p p := by
  simp only [rep_incl_mul_T_apply_self,
    sum_path_succ fun p c => rep hl k (n + 1) x p p * Bead.diag p.last c, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  have ha : p.last + 1 ∈ p.finish := by
    rw [finish_eq_move]
    exact mem_move.2 (Or.inl rfl)
  have ha' : p.last ∉ p.finish := by
    rw [finish_eq_move, mem_move]
    rintro (e | ⟨h, -⟩)
    · exact p.movable_last.2 (e ▸ p.movable_last.1)
    · exact h rfl
  simp only [mul_left_comm _ (rep hl k (n + 1) x p p), ← mul_sum]
  rw [sum_weight_move_diag (by omega) ha ha', Path.finish, p.2.card_beads hkl.le _ le_rfl]
  ring

/-- **The Ocneanu trace as a sum over paths**: the one with parameter `v ^ (k + 1) / [k]`, where
`v = exp (π i / l)`, is the normalised weighted trace of the path representation. -/
theorem isOcneanuTrace_apply (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l)
    {tr : ∀ n, HeckeAlgebraB ℂ (root l - 1) (root l) n →ₗ[ℂ] ℂ}
    (htr : IsOcneanuTrace (root l - 1) (root l)
      (halfUnit l ^ (k + 1) / balancedInt (halfUnit l) k) tr)
    (x : HeckeAlgebraB ℂ (root l - 1) (root l) n) :
    tr n x = (∑ p : Path l k n, (weight p.finish : ℂ) * rep hl k n x p p) /
      (balancedInt (halfUnit l) k ^ n * weight (start l k)) := by
  have hk0 := (balancedInt_pos hk hkl).ne'
  have hw : (weight (start l k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (weight_pos _).ne'
  let tr' (n : ℕ) : HeckeAlgebraB ℂ (root l - 1) (root l) n →ₗ[ℂ] ℂ :=
    (balancedInt (halfUnit l) k ^ n * weight (start l k) : ℂ)⁻¹ • ∑ p : Path l k n,
      (weight p.finish : ℂ) • (Matrix.entryLinearMap ℂ ℂ p p ∘ₗ (rep hl k n).toLinearMap)
  have h' (n : ℕ) (x : HeckeAlgebraB ℂ (root l - 1) (root l) n) :
      tr' n x = (∑ p : Path l k n, (weight p.finish : ℂ) * rep hl k n x p p) /
        (balancedInt (halfUnit l) k ^ n * weight (start l k)) := by
    simp [tr', div_eq_inv_mul]
  have hincl (n : ℕ) (x : HeckeAlgebraB ℂ (root l - 1) (root l) n) :
      tr' (n + 1) (incl _ _ n.le_succ x) = tr' n x := by
    rw [h', h', sum_weight_mul_rep_incl hl hkl, pow_succ', mul_assoc, mul_div_mul_left _ _ hk0]
  rw [htr.eq (.of_markov_right (fun n => ?_) hincl (fun n x y => ?_) fun n x => ?_), h']
  · induction n with
    | zero =>
      have : Unique (Path l k 0) :=
        ⟨⟨Fin.elim0, (·.elim0)⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
      rw [h', map_one, Fintype.sum_unique, Matrix.one_apply_eq, mul_one, pow_zero, one_mul]
      exact div_self hw
    | succ n ih => rw [← map_one (incl _ _ n.le_succ), hincl, ih]
  · simp only [h', map_mul, Matrix.mul_apply, mul_sum]
    rw [sum_comm]
    refine congrArg (· / _) (sum_congr rfl fun m _ => sum_congr rfl fun p _ => ?_)
    rcases eq_or_ne p.finish m.finish with h | h
    · rw [h, mul_comm (rep hl k n x p m)]
    · simp [rep_apply_eq_zero hl x h]
  · rw [h', h', sum_weight_mul_rep_incl_mul_T hl hkl, pow_succ' _ (n + 1), mul_assoc,
      mul_div_mul_comm]

/-- The representation sends the star operation to the adjoint. -/
theorem rep_starAnti (hl : 3 ≤ l) (hq : 1 + root l ≠ 0)
    (hβ : conj (root l) = root l ∨ root l * conj (root l) = 1)
    (x : HeckeAlgebraB ℂ (root l - 1) (root l) n) :
    rep hl k n (starAnti (root l) hq hβ n x) = (rep hl k n x)ᴴ := by
  induction x using Induced.induction_left with
  | h1 => rw [starAnti_one, map_one, Matrix.conjTranspose_one]
  | hadd x y hx hy => rw [starAnti_add, map_add, hx, hy, map_add, Matrix.conjTranspose_add]
  | hsmul c x hx =>
    rw [starAnti_smul, map_smul, hx, map_smul, Matrix.conjTranspose_smul]
    rfl
  | hmul i x hx =>
    have hc : conj (root l) = (root l)⁻¹ := conj_phase 1
    have h0 : root l ≠ 0 := root_ne_zero
    rw [starAnti_mul, map_mul, hx, map_mul, Matrix.conjTranspose_mul, starAnti_T, rep_T, starGen,
      star_genMat, map_add, map_smul, map_smul, map_one, rep_T, smul_sub, smul_smul]
    congr 1
    match_scalars <;>
      · simp only [starA, starB, hc]
        field_simp
        ring

/-- **Positivity of the Ocneanu trace** with parameter `v ^ (k + 1) / [k]`. -/
theorem isOcneanuTrace_nonneg (hl : 3 ≤ l) (hk : 1 ≤ k) (hkl : k < l) (hq : 1 + root l ≠ 0)
    (hβ : conj (root l) = root l ∨ root l * conj (root l) = 1)
    {tr : ∀ n, HeckeAlgebraB ℂ (root l - 1) (root l) n →ₗ[ℂ] ℂ}
    (htr : IsOcneanuTrace (root l - 1) (root l)
      (halfUnit l ^ (k + 1) / balancedInt (halfUnit l) k) tr)
    (x : HeckeAlgebraB ℂ (root l - 1) (root l) n) :
    0 ≤ tr n (starAnti (root l) hq hβ n x * x) := by
  have hw (B : Finset (ZMod l)) : (0 : ℂ) ≤ weight B := by exact_mod_cast (weight_pos B).le
  rw [isOcneanuTrace_apply hl hk hkl htr, map_mul, rep_starAnti]
  exact div_nonneg
    (sum_nonneg fun p _ => mul_nonneg (hw _) (sum_nonneg fun m _ => star_mul_self_nonneg _))
    (mul_nonneg (pow_nonneg (balancedInt_pos hk hkl).le _) (hw _))

end SharedLemmas.HeckeBead
