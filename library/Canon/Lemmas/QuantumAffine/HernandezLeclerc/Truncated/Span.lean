/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.Current
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.RootExponents

/-!
# Truncations of simple modules of highest weight

For a choice of a point `c i` at each node, the truncation of a simple module with highest
monomial `m` consists of the eigenspaces of the monomials `m ∏ A (i, c i)^(-β i)`.  It is spanned
by the words in the projected lowering currents on the highest vector, and no vector of it of
positive degree is killed by all projected raising currents.

## Main definitions

* `QuantumAffine.LoopAction.swap`: the action with raising and lowering currents interchanged.
* `QuantumAffine.LoopAction.truncSpace`: a piece of the truncation.
* `QuantumAffine.LoopAction.wordSpan`: the span of the words with a given sequence of nodes.

## Main statements

* `QuantumAffine.LoopAction.truncSpace_le_iSup_wordSpan`.
* `QuantumAffine.LoopAction.eq_zero_of_forall_raising_eq_zero`.
-/

open Module Polynomial

namespace QuantumAffine

variable {K I V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {C : I → I → ℤ} {d : I → ℕ} {q : Kˣ}

/-- The eigenvalues of the inverse monomial for the inverse parameter. -/
theorem monomialEigen_inv_neg (m : I × Kˣ →₀ ℤ) :
    monomialEigen (K := K) d q⁻¹ (-m) = monomialEigen d q m := by
  have h : ∀ (r : I → Kˣ) (j : I) (n : I × Kˣ →₀ ℤ),
      monomialSeries (fun i => (r i)⁻¹) j (-n) = monomialSeries r j n := by
    intro r j n
    refine DFunLike.congr_fun (f := (monomialSeries (fun i => (r i)⁻¹) j).comp
      (-AddMonoidHom.id (I × Kˣ →₀ ℤ))) (Finsupp.addHom_ext fun x k => ?_) n
    classical
    rw [AddMonoidHom.comp_apply, AddMonoidHom.neg_apply, AddMonoidHom.id_apply, map_neg,
      monomialSeries_single, monomialSeries_single, ← zsmul_neg, ← ofMul_inv]
    congr 2
    split_ifs
    · exact (inv_eq_iff_eq_inv.mpr (shiftSeries_inv (r x.1) x.2))
    · exact inv_one
  have hinv : (fun i => q⁻¹ ^ d i) = fun i => (q ^ d i)⁻¹ := funext fun i => inv_pow q (d i)
  refine funext fun x => ?_
  rcases x with ⟨j, n⟩ | ⟨j, n⟩
  · simp only [monomialEigen, Sum.elim_inl, hinv, h]
  · simp only [monomialEigen, Sum.elim_inr, monomialSeriesInfty, AddMonoidHom.comp_apply, map_neg,
      inv_pow, inv_inv]
    rw [← map_neg (monomialSeries _ j), ← h (fun i => (q ^ d i)⁻¹)]
    simp only [inv_inv]

/-- A root exponent does not change when the parameter is inverted. -/
theorem rootExponent_inv [Fintype I] [DecidableEq I] (i : I) (c : Kˣ) :
    rootExponent C d q⁻¹ i c = rootExponent C d q i c := by
  rw [rootExponent, rootExponent, inv_pow, inv_inv, add_comm (Finsupp.single (i, c * q ^ d i) _)]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [inv_pow, inv_zpow', Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  congr 4
  push_cast
  ring

namespace LoopAction

variable (A : LoopAction C d q V)

/-- The action with raising and lowering currents interchanged, for the inverse parameter. -/
def swap : LoopAction C d q⁻¹ V where
  xPlus := A.xMinus
  xMinus := A.xPlus
  cartan := A.cartan
  cartan_comm := A.cartan_comm
  cartan_zero_mul := A.cartan_zero_mul
  lowering_exchange i := by simpa [zpow_neg, inv_zpow] using A.raising_exchange i
  raising_exchange i := by simpa [zpow_neg, inv_zpow] using A.lowering_exchange i
  commutator_ne i j n m hij := (A.commutator_ne j i m n (Ne.symm hij)).symm
  commutator i := (A.commutator i).imp (fun h n => ⟨(h n).2, (h n).1⟩) fun h n m => by
    rw [add_comm n m, ← h m n, Units.val_inv_eq_inv_val, inv_pow, inv_inv,
      ← neg_sub ((q : K) ^ d i), neg_smul, ← smul_neg, neg_sub]

/-- The eigenspaces of the interchanged action. -/
theorem swap_lSpace (r : I × Kˣ →₀ ℤ) :
    A.swap.lSpace (monomialEigen d q⁻¹ (-r)) = A.lSpace (monomialEigen d q r) := by
  rw [monomialEigen_inv_neg]
  rfl

variable [Fintype I] [DecidableEq I]

/-- The multiplicities `β i` at the points `(i, c i)`. -/
noncomputable def kept (c : I → Kˣ) (β : I → ℕ) : I × Kˣ →₀ ℕ :=
  ∑ i, Finsupp.single (i, c i) (β i)

omit [DecidableEq I] in
/-- The value of `kept`. -/
theorem kept_apply (c : I → Kˣ) (β : I → ℕ) (p : I × Kˣ)
    [Decidable (p.2 = c p.1)] : kept c β p = if p.2 = c p.1 then β p.1 else 0 := by
  rw [kept, Finsupp.finsetSum_apply, Finset.sum_eq_single p.1]
  · split_ifs with h
    · rw [show (p.1, c p.1) = p from Prod.ext rfl h.symm, Finsupp.single_eq_same]
    · exact Finsupp.single_eq_of_ne fun he => h (congrArg Prod.snd he)
  · exact fun j _ hj => Finsupp.single_eq_of_ne fun he => hj (congrArg Prod.fst he).symm
  · exact fun h => absurd (Finset.mem_univ _) h

/-- One more point. -/
theorem kept_add_single (c : I → Kˣ) (β : I → ℕ) (i : I) :
    kept c (β + Pi.single i 1) = kept c β + Finsupp.single (i, c i) 1 := by
  simp only [kept, Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

omit [DecidableEq I] in
/-- `kept` is injective. -/
theorem kept_injective (c : I → Kˣ) : Function.Injective (kept c) := fun β β' h => funext fun i => by
  classical
  simpa [kept_apply] using DFunLike.congr_fun h (i, c i)

/-- The piece of the truncation of degree `β`. -/
noncomputable def truncSpace (m : I × Kˣ →₀ ℤ) (c : I → Kˣ) (β : I → ℕ) : Submodule K V :=
  A.lSpace (monomialEigen d q (m - rootSum C d q (kept c β)))

/-- The sum of the images of a subspace under the currents of the multiples of `e`. -/
noncomputable def applied (i : I) (e : K[X]) (M : Submodule K V) : Submodule K V :=
  ⨆ p : K[X], M.map (A.current i (e * p))

omit [Fintype I] [DecidableEq I] in
/-- The image of an element. -/
theorem current_mem_applied {M : Submodule K V} {u : V} (hu : u ∈ M) (i : I) (e p : K[X]) :
    A.current i (e * p) u ∈ A.applied i e M :=
  le_iSup (fun p => M.map (A.current i (e * p))) p ⟨u, hu, rfl⟩

omit [Fintype I] [DecidableEq I] in
/-- `applied` is monotone. -/
theorem applied_mono {M N : Submodule K V} (h : M ≤ N) (i : I) (e : K[X]) :
    A.applied i e M ≤ A.applied i e N :=
  iSup_mono fun _ => Submodule.map_mono h

/-- The span of the words in projected currents at a sequence of nodes, on `v`. -/
noncomputable def wordSpan (e : I → K[X]) (v : V) : List I → Submodule K V
  | [] => Submodule.span K {v}
  | i :: l => A.applied i (e i) (wordSpan e v l)

omit [Fintype I] in
/-- The node counts of a sequence with one more node. -/
theorem count_cons_eq (i : I) (l : List I) :
    (fun k => (i :: l).count k) = (fun k => l.count k) + Pi.single i 1 := by
  funext k
  rcases eq_or_ne k i with rfl | h
  · simp
  · simp [h, Ne.symm h]

variable [IsAlgClosed K] [FiniteDimensional K V]
  {m : I × Kˣ →₀ ℤ} {c : I → Kˣ} {v : V}
  (hdiag : ∀ i, C i i = 2) (hoff : ∀ i j, i ≠ j → C i j ≤ 0) (hd : ∀ i, 0 < d i)
  (hq : ¬ IsOfFinOrder q)
include hdiag hoff hd hq

/-- A projected lowering current raises the degree at its node by one. -/
theorem current_mem_truncSpace {i : I} {e : K[X]} (he : A.IsProjectorAt i (c i) e) (p : K[X])
    {β : I → ℕ} {u : V} (hu : u ∈ A.truncSpace m c β) :
    A.current i (e * p) u ∈ A.truncSpace m c (β + Pi.single i 1) := by
  rw [truncSpace, kept_add_single, map_add, rootSum_single, one_smul, ← sub_sub]
  exact A.current_mul_mem_lSpace hdiag hoff hd hq he p hu

/-- Words lie in the piece of their node counts. -/
theorem wordSpan_le_truncSpace (hv : ∀ x, A.cartan x v = monomialEigen d q m x • v)
    {e : I → K[X]} (he : ∀ i, A.IsProjectorAt i (c i) (e i)) (l : List I) :
    A.wordSpan e v l ≤ A.truncSpace m c fun i => l.count i := by
  induction l with
  | nil =>
    rw [wordSpan, Submodule.span_singleton_le_iff_mem, truncSpace,
      show kept c (fun i => ([] : List I).count i) = 0 by simp [kept], map_zero, sub_zero]
    exact (Submodule.mem_iInf _).mpr fun x =>
      End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.mpr (hv x))
  | cons i l ih =>
    rw [count_cons_eq, wordSpan]
    refine iSup_le fun p => ?_
    rintro _ ⟨u, hu, rfl⟩
    exact A.current_mem_truncSpace hdiag hoff hd hq (he i) p (ih hu)

/-- The module is spanned by the words of degree `β` and the other eigenspaces. -/
theorem top_le_iSup_wordSpan_sup (hinj : Function.Injective (rootSum C d q))
    {e : I → K[X]} (he : ∀ i, A.IsProjectorAt i (c i) (e i))
    (hv : ∀ x, A.cartan x v = monomialEigen d q m x • v)
    (htop : ⨆ k, A.layer v k = ⊤) (β : I → ℕ) :
    (⊤ : Submodule K V) ≤ (⨆ l ∈ {l : List I | (fun i => l.count i) = β}, A.wordSpan e v l) ⊔
      A.otherSpaces (monomialEigen d q (m - rootSum C d q (kept c β))) := by
  classical
  set T := fun s => A.lSpace (monomialEigen d q (m - rootSum C d q s))
  set D : Submodule K V := ⨆ s ∈ {s : I × Kˣ →₀ ℕ | ∃ p, s p ≠ 0 ∧ p.2 ≠ c p.1}, T s
  set W : Submodule K V := ⨆ l, A.wordSpan e v l
  have hT : ∀ i p s, ∀ u ∈ T s,
      A.current i p u ∈ ⨆ c' : Kˣ, T (s + Finsupp.single (i, c') 1) := by
    intro i p s u hu
    simp only [T, map_add, rootSum_single, one_smul, ← sub_sub]
    exact A.current_apply_mem_iSup hdiag hoff hd hq p hu
  have hstep : ∀ i n, ∀ u ∈ W ⊔ D, A.xMinus i n u ∈ W ⊔ D := by
    intro i n
    obtain ⟨p, hp⟩ := A.xMinus_mem_range_current (ownDegree_mul_self_ne_one hdiag hd hq i) n
    rw [← hp]
    refine fun u hu => (sup_le (iSup_le fun l w hw => ?_) (iSup₂_le fun s hs w hw => ?_) :
      W ⊔ D ≤ (W ⊔ D).comap (A.current i p)) hu
    · show A.current i p w ∈ W ⊔ D
      rw [← add_sub_cancel (A.current i (e i * p) w) (A.current i p w)]
      refine add_mem (Submodule.mem_sup_left (le_iSup (A.wordSpan e v) (i :: l)
        (A.current_mem_applied hw i (e i) p))) (Submodule.mem_sup_right ?_)
      refine (iSup₂_le fun c' hc' => ?_ : (⨆ c' ∈ {c' : Kˣ | c' ≠ c i}, A.lSpace
        (monomialEigen d q (m - rootSum C d q (kept c fun k => l.count k) -
          rootExponent C d q i c'))) ≤ D)
        (A.current_sub_current_mul_mem hdiag hoff hd hq (he i) p
          (A.wordSpan_le_truncSpace hdiag hoff hd hq hv he l hw))
      refine le_trans (le_of_eq ?_) (le_biSup T
        (show kept c (fun k => l.count k) + Finsupp.single (i, c') 1 ∈
            {s : I × Kˣ →₀ ℕ | ∃ p, s p ≠ 0 ∧ p.2 ≠ c p.1} from ⟨(i, c'), by simp, hc'⟩))
      simp only [T, map_add, rootSum_single, one_smul, sub_sub]
    · refine Submodule.mem_sup_right ((iSup_le fun c' => ?_ :
        (⨆ c' : Kˣ, T (s + Finsupp.single (i, c') 1)) ≤ D) (hT i p s w hw))
      obtain ⟨x, hx, hxc⟩ := hs
      exact le_biSup T (show s + Finsupp.single (i, c') 1 ∈
        {s : I × Kˣ →₀ ℕ | ∃ p, s p ≠ 0 ∧ p.2 ≠ c p.1} from ⟨x, by simp [hx], hxc⟩)
  have hall : (⊤ : Submodule K V) ≤ W ⊔ D := by
    rw [← htop]
    refine iSup_le fun k => ?_
    induction k with
    | zero => exact le_trans (le_iSup (A.wordSpan e v) []) le_sup_left
    | succ k ih => exact A.lowered_le fun i n u hu => hstep i n u (ih hu)
  refine hall.trans (sup_le (iSup_le fun l => ?_) (iSup₂_le fun s hs => ?_))
  · by_cases hl : (fun i => l.count i) = β
    · exact le_trans (le_biSup (A.wordSpan e v)
        (show l ∈ {l : List I | (fun i => l.count i) = β} from hl)) le_sup_left
    · refine le_trans (le_trans (A.wordSpan_le_truncSpace hdiag hoff hd hq hv he l) ?_)
        le_sup_right
      refine le_biSup A.lSpace (show monomialEigen d q
        (m - rootSum C d q (kept c fun i => l.count i)) ∈ {r | r ≠ monomialEigen d q
          (m - rootSum C d q (kept c β))} from fun h => hl ?_)
      exact kept_injective c (hinj (sub_right_injective (monomialEigen_injective hd hq h)))
  · refine le_trans ?_ le_sup_right
    refine le_biSup A.lSpace (show monomialEigen d q (m - rootSum C d q s) ∈
      {r | r ≠ monomialEigen d q (m - rootSum C d q (kept c β))} from fun h => ?_)
    obtain ⟨p, hp, hpc⟩ := hs
    rw [hinj (sub_right_injective (monomialEigen_injective hd hq h)), kept_apply,
      if_neg hpc] at hp
    exact hp rfl

/-- **The truncation is spanned by words in projected lowering currents.** -/
theorem truncSpace_le_iSup_wordSpan (hinj : Function.Injective (rootSum C d q))
    {e : I → K[X]} (he : ∀ i, A.IsProjectorAt i (c i) (e i))
    (hv : ∀ x, A.cartan x v = monomialEigen d q m x • v)
    (htop : ⨆ k, A.layer v k = ⊤) (β : I → ℕ) :
    A.truncSpace m c β ≤ ⨆ l ∈ {l : List I | (fun i => l.count i) = β}, A.wordSpan e v l := by
  intro u hu
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp
    (A.top_le_iSup_wordSpan_sup hdiag hoff hd hq hinj he hv htop β (Submodule.mem_top (x := u)))
  have hle : (⨆ l ∈ {l : List I | (fun i => l.count i) = β}, A.wordSpan e v l) ≤
      A.truncSpace m c β := iSup₂_le fun l hl =>
    (A.wordSpan_le_truncSpace hdiag hoff hd hq hv he l).trans
      (le_of_eq (congrArg _ (show (fun i => l.count i) = β from hl)))
  rw [Submodule.disjoint_def.mp (A.iSupIndep_lSpace _) b
    ((Submodule.add_mem_iff_right _ (hle ha)).mp hu) hb, add_zero]
  exact ha

/-- On the truncation a raising current is its projection, and it lowers the degree by one. -/
theorem swap_current_eq (hinj : Function.Injective (rootSum C d q)) (hsh : ShortStrings C d)
    (hv : ∀ x, A.cartan x v = monomialEigen d q m x • v) (htop : ⨆ k, A.layer v k = ⊤)
    {i : I} {e : K[X]} (he : A.swap.IsProjectorAt i (c i) e) {β : I → ℕ} {u : V}
    (hu : u ∈ A.truncSpace m c β) (p : K[X]) :
    A.swap.current i p u = A.swap.current i (e * p) u ∧
      ((β i = 0 → A.swap.current i p u = 0) ∧ ∀ β' : I → ℕ, β = β' + Pi.single i 1 →
        A.swap.current i p u ∈ A.truncSpace m c β') := by
  have hq' : ¬ IsOfFinOrder q⁻¹ := fun h => hq (by simpa using h.inv)
  set r := m - rootSum C d q (kept c β)
  have hu' : u ∈ A.swap.lSpace (monomialEigen d q⁻¹ (-r)) := by rw [A.swap_lSpace]; exact hu
  have hspace : ∀ c', A.swap.lSpace (monomialEigen d q⁻¹ (-r - rootExponent C d q⁻¹ i c')) =
      A.lSpace (monomialEigen d q (r + rootExponent C d q i c')) := fun c' => by
    rw [rootExponent_inv, ← neg_add', A.swap_lSpace]
  -- only the point of the truncation can be removed
  have hbot : ∀ c', (c' ≠ c i ∨ β i = 0) →
      A.lSpace (monomialEigen d q (r + rootExponent C d q i c')) = ⊥ := by
    intro c' hc'
    by_contra hne
    obtain ⟨k, s, hs, he⟩ := (A.lSpace_highest hdiag hoff hd hq hsh hv htop).2 _ hne
    obtain ⟨s, rfl⟩ := exists_eq_neg_rootSum_of_mem_rootSums hs
    have h := monomialEigen_injective hd hq he
    have heq : rootSum C d q (s + Finsupp.single (i, c') 1) = rootSum C d q (kept c β) := by
      rw [map_add, rootSum_single, one_smul]
      simp only [r] at h
      linear_combination (norm := abel) h
    classical
    have h2 := DFunLike.congr_fun (hinj heq) (i, c')
    rw [Finsupp.add_apply, Finsupp.single_eq_same, kept_apply] at h2
    split_ifs at h2 with hcc
    · rcases hc' with hc' | hc'
      · exact hc' hcc
      · have : β i = s (i, c') + 1 := h2.symm
        omega
  have hproj : A.swap.current i p u = A.swap.current i (e * p) u := by
    refine sub_eq_zero.mp ((Submodule.mem_bot K).mp ?_)
    refine (iSup₂_le fun c' hc' => ?_ : (⨆ c' ∈ {c' : Kˣ | c' ≠ c i}, A.swap.lSpace
      (monomialEigen d q⁻¹ (-r - rootExponent C d q⁻¹ i c'))) ≤ ⊥)
      (A.swap.current_sub_current_mul_mem hdiag hoff hd hq' he p hu')
    rw [hspace, hbot c' (Or.inl hc')]
  have hmem := A.swap.current_mul_mem_lSpace hdiag hoff hd hq' he p hu'
  rw [hspace, ← hproj] at hmem
  refine ⟨hproj, fun h0 => ?_, fun β' hβ => ?_⟩
  · rwa [hbot (c i) (Or.inr h0), Submodule.mem_bot] at hmem
  · rw [truncSpace]
    convert hmem using 4
    simp only [r, hβ, kept_add_single, map_add, rootSum_single, one_smul]
    abel

/-- **No vector of positive degree is killed by all raising currents.** -/
theorem eq_zero_of_forall_raising_eq_zero (hinj : Function.Injective (rootSum C d q))
    (hsh : ShortStrings C d) (hv : ∀ x, A.cartan x v = monomialEigen d q m x • v) (hne : v ≠ 0)
    (hs : A.IsSimple) (htop : ⨆ k, A.layer v k = ⊤) {e : I → K[X]}
    (he : ∀ i, A.swap.IsProjectorAt i (c i) (e i)) {β : I → ℕ} (hβ : β ≠ 0) {u : V}
    (hu : u ∈ A.truncSpace m c β) (h : ∀ i p, A.swap.current i (e i * p) u = 0) : u = 0 := by
  have hq' : ¬ IsOfFinOrder q⁻¹ := fun h => hq (by simpa using h.inv)
  have hsing : u ∈ A.singularVectors := by
    refine A.mem_singularVectors.mpr fun i n => ?_
    obtain ⟨p, hp⟩ := A.swap.xMinus_mem_range_current (ownDegree_mul_self_ne_one hdiag hd hq' i) n
    change A.swap.xMinus i n u = 0
    rw [← hp, (A.swap_current_eq hdiag hoff hd hq hinj hsh hv htop (he i) hu p).1, h]
  refine (Submodule.eq_bot_iff _).mp (A.iSup_layer_succ_inf_singularVectors hdiag hoff hd hq hsh
    hv hne hs) u ⟨?_, hsing⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp
    ((sup_iSup_nat_succ (A.layer v)).trans htop ▸ Submodule.mem_top :
      u ∈ A.layer v 0 ⊔ ⨆ k, A.layer v (k + 1))
  suffices a = 0 by rwa [this, zero_add]
  have ha' : a ∈ A.lSpace (monomialEigen d q m) := by
    rw [(A.lSpace_highest hdiag hoff hd hq hsh hv htop).1]
    exact ha
  refine Submodule.disjoint_def.mp (A.iSupIndep_lSpace (monomialEigen d q m)) a ha' ?_
  rw [← add_sub_cancel_right a b]
  refine sub_mem (le_biSup A.lSpace (show monomialEigen d q (m - rootSum C d q (kept c β)) ∈
    {r | r ≠ monomialEigen d q m} from fun he' => hβ ?_) hu)
    ((iSup_le fun k => A.layer_succ_le_otherSpaces hdiag hoff hd hq hsh hv k :
      (⨆ k, A.layer v (k + 1)) ≤ A.otherSpaces (monomialEigen d q m)) hb)
  refine kept_injective c (hinj ?_)
  rw [show kept c (0 : I → ℕ) = 0 by simp [kept], map_zero]
  exact sub_eq_self.mp (monomialEigen_injective hd hq he')

end LoopAction

end QuantumAffine
