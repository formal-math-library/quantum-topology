import Canon.Other.Proofs.Lemmas.FiniteType.LMO.Forest
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.SymmetricVanishing
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.PartialPairing

/-!
# Sharing the points of one circle with another does not change `ι_n`

In a handle slide over a circle with `M` points each of these points either stays or moves to the
circle slid, whose `p` points come after. The forests of all the ways of sharing add up to the
forest on the `M` points beside that on the `p` points, up to classes that pair with every legged
graph into `D_{>n}`: the algebraic half of Le, Murakami and Ohtsuki's Proposition 3.3.

## Main definitions

* `Canon.FiniteType.LeggedGraph.pairingNull`: the classes pairing with everything into `D_{>n}`.

## Main results

* `Canon.FiniteType.LMO.sum_blockTerm_sub_mem_pairingNull`.
-/

noncomputable section

namespace Canon.FiniteType.LeggedGraph

variable {R : Type} [CommRing R] [Algebra ℚ R] {n m : ℕ} {J L : Type} [Fintype J] [Fintype L]

/-- The classes that pair with every legged graph into `D_{>n}`, a circle counting as `-2n`. -/
def pairingNull (R : Type) [CommRing R] (n : ℕ) (L : Type) [Fintype L] :
    Submodule R (LeggedSpace R L) :=
  ⨅ u : LeggedSpace R L, ((degreeGTIdeal R n).restrictScalars R).comap
    (TrivalentSpace.ofLegged ∘ₗ pairCls (-(2 * n : R)) u)

omit [Algebra ℚ R] in
/-- Membership in the null classes. -/
theorem mem_pairingNull {v : LeggedSpace R L} : v ∈ pairingNull R n L ↔
    ∀ u, TrivalentSpace.ofLegged (pairCls (-(2 * n : R)) u v) ∈ degreeGTIdeal R n := by
  simp [pairingNull]

omit [Algebra ℚ R] in
/-- A graft of a null class is null. -/
theorem graftCls_mem_pairingNull {v : LeggedSpace R (Fin (m + 1))}
    (hv : v ∈ pairingNull R n (Fin (m + 1))) (q : Fin (m + 1)) :
    graftCls R q v ∈ pairingNull R n (Fin (m + 2)) := by
  rw [mem_pairingNull] at hv ⊢
  intro u
  set a := q.castSucc
  set σ : Fin (m + 1) ≃ {l : Fin (m + 2) // l ≠ a} := finSuccAboveEquiv a
  have hac : a ≠ q.succ := by simp [a, Fin.ext_iff]
  have hσ : σ q = ⟨q.succ, hac.symm⟩ := Subtype.ext (Fin.succAbove_castSucc_self q)
  have key : graftCls R q v =
      mapLegsCls R (addBack a) (attachCls R ⟨q.succ, hac.symm⟩ (mapLegsCls R σ v)) := by
    rw [graftCls_apply, ← hσ, attachCls_mapLegs, mapLegsCls_trans]
    refine congrArg (fun e => mapLegsCls R e _) (Equiv.ext ?_)
    rintro (j | j) <;> rfl
  rw [key, ← pairCls_fuseLegsCls _ hac, ← σ.symm_symm, ← pairCls_mapLegsCls_left]
  exact hv _

omit [Algebra ℚ R] in
/-- Joining legs in two independent steps, in either order. -/
theorem joinLegsCls_comm {A B : Type} [Fintype A] [Fintype B] {σ : Equiv.Perm A}
    {τ : Equiv.Perm B} (hσ : Function.Involutive σ) (hσ' : ∀ j, σ j ≠ j)
    (hτ : Function.Involutive τ) (hτ' : ∀ j, τ j ≠ j) (c : R)
    (x : LeggedSpace R (A ⊕ (B ⊕ L))) :
    joinLegsCls R c hτ hτ' (joinLegsCls R c hσ hσ' x) = joinLegsCls R c hσ hσ'
      (joinLegsCls R c hτ hτ' (mapLegsCls R (((Equiv.sumAssoc A B L).symm.trans
        ((Equiv.sumComm A B).sumCongr (Equiv.refl L))).trans (Equiv.sumAssoc B A L)) x)) := by
  rw [joinLegsCls_compose, joinLegsCls_compose]
  refine ((mapLegsCls_refl _).symm.trans (joinLegsCls_mapLegsCls c
    (sumCongr_involutive.2 ⟨hσ, hτ⟩) (sumCongr_ne hσ' hτ') (sumCongr_involutive.2 ⟨hτ, hσ⟩)
    (sumCongr_ne hτ' hσ') (Equiv.sumComm A B) (Equiv.refl L)
    (by rintro (a | b) <;> rfl) _).symm).trans ?_
  rw [mapLegsCls_trans, mapLegsCls_trans]
  refine congrArg _ (congrArg (fun e => mapLegsCls R e x) (Equiv.ext ?_))
  rintro (a | b | l) <;> rfl

omit [Algebra ℚ R] in
/-- A sum over all pairings passes through a pairing. -/
theorem pairCls_joinAllPairings (c : R) (u : LeggedSpace R (J ⊕ L)) (v : LeggedSpace R L) :
    ∃ w : LeggedSpace R (J ⊕ Empty),
      pairCls c (joinAllPairings R J L c u) v = joinAllPairings R J Empty c w := by
  set π : J ⊕ (L ⊕ L) ≃ (L ⊕ L) ⊕ (J ⊕ Empty) :=
    (Equiv.sumComm _ _).trans ((Equiv.refl _).sumCongr (Equiv.sumEmpty J Empty).symm)
  refine ⟨joinLegsCls R c sumComm_involutive sumComm_ne
    (mapLegsCls R π (mapLegsCls R (Equiv.sumAssoc J L L) (unionCls R u v))), ?_⟩
  rw [joinAllPairings_apply, joinAllPairings_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [pairCls, LinearMap.compr₂_apply]
  rw [unionCls_joinLegsCls]
  conv_lhs =>
    rw [← joinLegsCls_mapLegsCls c σ.2.1 σ.2.2 σ.2.1 σ.2.2 (Equiv.refl J)
      (Equiv.sumEmpty (L ⊕ L) Empty).symm (fun _ => rfl), joinLegsCls_comm, mapLegsCls_trans]
  refine congrArg _ (congrArg _ ?_)
  rw [mapLegsCls_trans, mapLegsCls_trans]
  refine congrArg (fun e => mapLegsCls R e _) (Equiv.ext ?_)
  rintro ((j | l) | l) <;> rfl

/-- A class with more than `2n` legs which is symmetric in them up to null classes is null (Le,
Murakami and Ohtsuki, Lemma 3.1). -/
theorem mem_pairingNull_of_symmetric {M p : ℕ} (hM : 2 * n < M)
    {v : LeggedSpace R (Fin (M + p))}
    (hswap : ∀ (q : Fin M) (hq : (q : ℕ) + 1 < M),
      mapLegsCls R (Equiv.swap (Fin.castAdd p q) (Fin.castAdd p ⟨q + 1, hq⟩)) v - v ∈
        pairingNull R n (Fin (M + p))) :
    v ∈ pairingNull R n (Fin (M + p)) := by
  classical
  set c : R := -(2 * n : R)
  set N := (degreeGTIdeal R n).restrictScalars R
  let Φ : LeggedSpace R (Fin (M + p)) →ₗ[R] TrivalentSpace R ⧸ N :=
    N.mkQ ∘ₗ TrivalentSpace.ofLegged ∘ₗ (pairCls c).flip v
  let Ψ : LeggedSpace R (Fin M ⊕ Fin p) →ₗ[R] TrivalentSpace R ⧸ N :=
    Φ ∘ₗ mapLegsCls R finSumFinEquiv
  suffices hΨ : Ψ = 0 by
    rw [mem_pairingNull]
    intro u
    have h := LinearMap.congr_fun hΨ (mapLegsCls R finSumFinEquiv.symm u)
    rw [LinearMap.comp_apply, mapLegsCls_trans, Equiv.symm_trans_self, mapLegsCls_refl,
      LinearMap.zero_apply] at h
    exact (Submodule.Quotient.mk_eq_zero N).1 h
  refine eq_zero_of_symmetric n c (by simpa using hM) Ψ (fun π => ?_) fun u => ?_
  · -- the permutations that keep `Ψ` contain the exchanges of neighbours
    rcases M with _ | M
    · omega
    let G : Submonoid (Equiv.Perm (Fin (M + 1))) :=
      { carrier := {π | ∀ u, Ψ (mapLegsCls R (π.sumCongr (Equiv.refl (Fin p))) u) = Ψ u}
        one_mem' := fun u => by
          rw [show (1 : Equiv.Perm (Fin (M + 1))).sumCongr (Equiv.refl (Fin p)) = Equiv.refl _ by
            ext (x | x) <;> rfl, mapLegsCls_refl]
        mul_mem' := fun {a b} ha hb u => by
          rw [show (a * b).sumCongr (Equiv.refl (Fin p)) =
            (b.sumCongr (Equiv.refl _)).trans (a.sumCongr (Equiv.refl _)) by
              ext (x | x) <;> rfl, ← mapLegsCls_trans, ha, hb] }
    suffices h : π ∈ G from h
    refine (Equiv.Perm.mclosure_swap_castSucc_succ M ▸ Submonoid.closure_le.2 ?_ :
      (⊤ : Submonoid _) ≤ G) (Submonoid.mem_top π)
    rintro _ ⟨q, rfl⟩ u
    have h := mem_pairingNull.1 (hswap q.castSucc (by simp)) (mapLegsCls R finSumFinEquiv u)
    refine (Submodule.Quotient.eq N).2 ?_
    simp only [map_sub] at h
    show TrivalentSpace.ofLegged (pairCls c _ v) - TrivalentSpace.ofLegged (pairCls c _ v) ∈
      degreeGTIdeal R n
    convert h using 3
    rw [← Equiv.symm_swap (Fin.castAdd p _), ← pairCls_mapLegsCls_left,
      mapLegsCls_trans, mapLegsCls_trans]
    refine congrArg (fun e => pairCls c (mapLegsCls R e u) v) (Equiv.ext ?_)
    rintro (x | x)
    · simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]
      exact ((Fin.castAdd_injective _ p).swap_apply _ _ x).symm
    · simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
        finSumFinEquiv_apply_right]
      refine (Equiv.swap_apply_of_ne_of_ne ?_ ?_).symm <;>
        (intro e; have := congrArg Fin.val e; simp at this; omega)
  · obtain ⟨w, hw⟩ := pairCls_joinAllPairings c
      (mapLegsCls R ((Equiv.refl (Fin (2 * n + 2))).sumCongr finSumFinEquiv) u) v
    refine (Submodule.Quotient.mk_eq_zero N).2 ?_
    show TrivalentSpace.ofLegged (pairCls c (mapLegsCls R finSumFinEquiv _) v) ∈ degreeGTIdeal R n
    rw [← joinAllPairings_mapLegsCls c (Equiv.refl (Fin (2 * n + 2))) finSumFinEquiv, hw]
    exact ofLegged_joinAllPairings_mem n (by simp) w

end Canon.FiniteType.LeggedGraph

namespace Canon.FiniteType.LMO

open LeggedGraph

variable {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}

/-- A block that keeps to the first `M` points and misses one of them. -/
def IsProperShare (M : ℕ) {m : ℕ} (S : Finset (Fin m)) : Prop :=
  (∀ x ∈ S, (x : ℕ) < M) ∧ ∃ x : Fin m, (x : ℕ) < M ∧ x ∉ S

/-- The sum of the forests over the proper shares. -/
def properShares (R : Type) [CommRing R] [Algebra ℚ R] (n M m : ℕ) : LeggedSpace R (Fin m) :=
  open scoped Classical in
  ∑ S : Finset (Fin m), if IsProperShare M S then blockTerm (forest R n) (forest R n) S else 0

/-- Lifting along two neighbours among the first `M + 1` points keeps properness. -/
theorem isProperShare_liftBlock {M m : ℕ} {q : Fin (m + 1)} (hq : (q : ℕ) < M)
    {T : Finset (Fin (m + 1))} : IsProperShare (M + 1) (liftBlock q T) ↔ IsProperShare M T := by
  have hlt : ∀ j : Fin (m + 2), (Fin.predAbove q j : ℕ) < M ↔ (j : ℕ) < M + 1 := fun j => by
    simp only [Fin.predAbove]
    split_ifs with h <;> simp [Fin.lt_def] at h ⊢ <;> omega
  have hsurj : ∀ y, ∃ j, Fin.predAbove q j = y :=
    fun y => ⟨_, Fin.predAbove_succAbove q y⟩
  simp only [IsProperShare, mem_liftBlock, ← hlt]
  constructor
  · rintro ⟨h, j, hj, hj'⟩
    exact ⟨fun y hy => by obtain ⟨j, rfl⟩ := hsurj y; exact h j hy, _, hj, hj'⟩
  · rintro ⟨h, y, hy, hy'⟩
    obtain ⟨j, rfl⟩ := hsurj y
    exact ⟨fun j hj => h _ hj, j, hy, hy'⟩

/-- The proper shares behave like a solid circle on the first points. -/
theorem properShares_stu {M m : ℕ} {q : Fin (m + 1)} (hq : (q : ℕ) < M) :
    properShares R n (M + 1) (m + 2) -
        mapLegsCls R (Equiv.swap q.castSucc q.succ) (properShares R n (M + 1) (m + 2)) =
      graftCls R q (properShares R n M (m + 1)) := by
  classical
  refine sum_blockTerm_stu (forest_stu n) (forest_stu n) q (fun S => ?_)
    fun T => isProperShare_liftBlock hq
  set s := Equiv.swap q.castSucc q.succ
  have hlt : ∀ j, (s j : ℕ) < M + 1 ↔ (j : ℕ) < M + 1 := fun j => by
    simp only [s, Equiv.swap_apply_def]
    split_ifs with h h' <;> subst_vars <;> simp <;> omega
  have hmem : ∀ y, y ∈ S.map s.toEmbedding ↔ s y ∈ S := fun y => mem_map_swap
  simp only [IsProperShare, hmem]
  constructor
  · rintro ⟨h, x, hx, hx'⟩
    exact ⟨fun y hy => (hlt y).1 (h _ (by simpa [s] using hy)), s x, (hlt x).2 hx, hx'⟩
  · rintro ⟨h, x, hx, hx'⟩
    exact ⟨fun y hy => (hlt y).1 (h _ hy), s x, (hlt x).2 hx, by simpa [s] using hx'⟩

/-- The proper shares pair with every graph into `D_{>n}`. -/
theorem properShares_mem_pairingNull : ∀ M p : ℕ,
    properShares R n M (M + p) ∈ pairingNull R n (Fin (M + p)) := by
  intro M
  induction M with
  | zero =>
    intro p
    rw [properShares, Finset.sum_eq_zero fun S _ => if_neg fun ⟨_, x, hx, _⟩ => absurd hx
        (by omega)]
    exact zero_mem _
  | succ M ih =>
    intro p
    rcases le_or_gt (M + 1) (2 * n) with hle | hgt
    · rw [properShares, Finset.sum_eq_zero fun S _ => ?_]
      · exact zero_mem _
      split_ifs with hS
      · obtain ⟨h, x, hx, hx'⟩ := hS
        have hc : S.card < M + 1 := by
          have h1 : insert x S ⊆ Finset.univ.filter fun y : Fin (M + 1 + p) => (y : ℕ) < M + 1 :=
            Finset.insert_subset_iff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩,
              fun y hy => Finset.mem_filter.2 ⟨Finset.mem_univ _, h y hy⟩⟩
          have h2 := Finset.card_le_card h1
          rw [Finset.card_insert_of_notMem hx', Fin.card_filter_val_lt] at h2
          omega
        rw [blockTerm, forest_eq_zero (R := R) (show S.card < 2 * n by omega)]
        simp
      · rfl
    refine mem_pairingNull_of_symmetric hgt fun q hq => ?_
    obtain ⟨m, hm⟩ : ∃ m, M + p = m + 1 := ⟨M + p - 1, by omega⟩
    have key : ∀ {a : ℕ} (ha : a = m + 2) (x y : Fin a), (x : ℕ) = q → (y : ℕ) = q + 1 →
        mapLegsCls R (Equiv.swap x y) (properShares R n (M + 1) a) - properShares R n (M + 1) a ∈
          pairingNull R n (Fin a) := by
      intro a ha x y hx hy
      subst ha
      let q' : Fin (m + 1) := ⟨q, by omega⟩
      rw [show x = q'.castSucc from Fin.ext hx, show y = q'.succ from Fin.ext hy]
      rw [← neg_sub, properShares_stu (show (q' : ℕ) < M by simp [q']; omega)]
      refine neg_mem (graftCls_mem_pairingNull ?_ q')
      have := ih p
      rwa [hm] at this
    exact key (by omega) _ _ rfl rfl

/-- Summed over all shares of the first `M` points the forests give the forest on all `M` beside
the forest on the other `p`, up to null classes. -/
theorem sum_blockTerm_sub_mem_pairingNull (M p : ℕ) :
    (∑ S : Finset (Fin (M + p)) with ∀ x ∈ S, x.val < M,
        blockTerm (forest R n) (forest R n) S) -
      mapLegsCls R finSumFinEquiv (unionCls R (forest R n M) (forest R n p)) ∈
        pairingNull R n (Fin (M + p)) := by
  classical
  have hmain : mapLegsCls R finSumFinEquiv (unionCls R (forest R n M) (forest R n p)) =
      blockTerm (forest R n) (forest R n)
        (Finset.univ.filter fun x : Fin (M + p) => (x : ℕ) < M) := by
    refine (blockTerm_eq _ _ _ _ (fun i j h => ?_) (fun i j h => ?_) fun x => ?_).symm
    · simp only [finSumFinEquiv_apply_left]; exact h
    · simp only [finSumFinEquiv_apply_right]; exact Nat.add_lt_add_left h M
    · rcases x with i | i <;> simp
  convert properShares_mem_pairingNull (R := R) (n := n) M p using 1
  rw [hmain, properShares, ← Finset.sum_filter,
    ← Finset.sum_erase_add (s := Finset.univ.filter fun S : Finset (Fin (M + p)) =>
        ∀ x ∈ S, (x : ℕ) < M) _
      (show (Finset.univ.filter fun x : Fin (M + p) => (x : ℕ) < M) ∈ _ by simp),
    add_sub_cancel_right]
  refine Finset.sum_congr (Finset.ext fun S => ?_) fun _ _ => rfl
  rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_filter, IsProperShare]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨h, not_forall_not.1 fun hall => hne (Finset.ext fun y => ?_)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h y, fun hy => by_contra fun hn => hall y ⟨hy, hn⟩⟩
  · rintro ⟨h, x, hx, hx'⟩
    exact ⟨fun e => hx' (by simp [e, hx]), h⟩

end Canon.FiniteType.LMO
