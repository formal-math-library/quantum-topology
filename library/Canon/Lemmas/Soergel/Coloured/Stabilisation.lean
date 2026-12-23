import Canon.Lemmas.Braid.Cable.Stabilised
import Canon.Lemmas.Soergel.Coloured.Slide
import Canon.Lemmas.Soergel.Coloured.StabilisationCore

/-!
# The series of a stabilised coloured word

A stabilisation by a cable of the size of the last one multiplies the dimension series of
coloured homology by the Poincaré polynomial of a block of that size, up to a shift of the three
degrees.

## Main results

* `Soergel.seriesRel_stabilisation`: the relation of the two series.
* `Soergel.blockMoves`: the three moves of blocks.
-/

noncomputable section

namespace Soergel

open Braid BimoduleComplex Garside QuantumInvariant Symmetrizer

section Poincare

/-- Laurent monomials multiply. -/
theorem prod_single {α : Type*} (s : Finset α) (f : α → ℤ) :
    ∏ a ∈ s, HahnSeries.single (f a) (1 : ℤ) = HahnSeries.single (∑ a ∈ s, f a) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HahnSeries.single_zero_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, HahnSeries.single_mul_single, mul_one]

/-- The number of earlier variables in a colouring with one block `[p, p + r)` of more than one
variable. -/
theorem earlierCount_of_single_block {κ : Type*} {p r : ℕ} {c : Fin (p + r) → κ}
    (hc : ∀ x y, c x = c y ↔ x = y ∨ (p ≤ x.val ∧ x.val < p + r ∧ p ≤ y.val ∧ y.val < p + r))
    (b : Fin (p + r)) : earlierCount c b = b.val - p := by
  classical
  have hb := b.isLt
  refine (Finset.card_nbij (fun a : Fin (p + r) => a.val - p) (fun a ha => ?_)
    (fun a ha a' ha' h => ?_) fun y hy => ?_).trans (Finset.card_range _)
  · have h₁ := (Finset.mem_filter.1 ha).2
    rw [hc, Fin.lt_def, Fin.ext_iff] at h₁
    exact Finset.mem_range.2 (show a.val - p < b.val - p by omega)
  · have h₁ := (Finset.mem_filter.1 ha).2
    have h₂ := (Finset.mem_filter.1 ha').2
    rw [hc, Fin.lt_def, Fin.ext_iff] at h₁ h₂
    exact Fin.ext (by simp only at h; omega)
  · have hy' := Finset.mem_range.1 hy
    refine ⟨⟨p + y, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    rw [hc, Fin.lt_def]
    refine ⟨?_, Or.inr ?_⟩ <;> simp only <;> omega

/-- The exponents of the monomial basis of a block give its Poincaré polynomial. -/
theorem sum_single_blockExponents_intervalColour (p r : ℕ) :
    ∑ x : blockExponents (intervalColour p (p + r) : Fin (p + r) → ℕ),
        HahnSeries.single (2 * ∑ i, (x.1 i : ℤ)) (1 : ℤ) =
      blockPoincare fun _ : Fin 1 => r := by
  classical
  rw [Finset.sum_coe_sort (blockExponents (intervalColour p (p + r) : Fin (p + r) → ℕ))
      fun x => HahnSeries.single (2 * ∑ i, (x i : ℤ)) (1 : ℤ)]
  have h : ∏ b : Fin (p + r), ∑ t ∈ Finset.range (b.val - p + 1),
      HahnSeries.single (2 * (t : ℤ)) (1 : ℤ) = blockPoincare fun _ : Fin 1 => r := by
    rw [Fin.prod_univ_eq_prod_range
      (fun b => ∑ t ∈ Finset.range (b - p + 1), HahnSeries.single (2 * (t : ℤ)) (1 : ℤ)) (p + r),
      Finset.prod_range_add, Finset.prod_eq_one fun b hb => ?_, one_mul]
    · simp [blockPoincare]
    · rw [Finset.mem_range] at hb
      simp [Nat.sub_eq_zero_of_le hb.le, HahnSeries.single_zero_one]
  rw [← h, Finset.prod_univ_sum]
  refine Finset.sum_congr ?_ fun x _ => ?_
  · ext x
    simp [mem_blockExponents,
      earlierCount_of_single_block fun x y => intervalColour_eq_iff]
  · rw [prod_single, Finset.mul_sum]

end Poincare

variable {K : Type} [Field K]

/-- The complex of a coloured word whose cable is read by a word in the strands. -/
theorem htpyEquiv_colouredComplex_word {n : ℕ} {s : Fin n → ℕ} {N : ℕ} (hN : ∑ a, s a = N)
    {w : List (Fin (n - 1) × Bool)} {u : List (ℕ × Bool)}
    (hu : cableBraid s hN w (Equiv.refl _) = evalWord (BraidGroup.σNat N) u)
    (hclosed : s ∘ (slotsAfter w (Equiv.refl _)).symm = s) :
    HtpyEquiv (colouredComplex K s hN w)
      ((rouquierEH K N (word N u)).tensor (blockBimodule K (cableBlock s hN))) := by
  have hc : cableEndBlock s hN w = cableBlock s hN :=
    funext fun x => congrFun (cableBlock_congr hclosed _ _) x
  rw [colouredComplex, hc, hu]
  exact (htpyEquiv_rouquierBraid_of_mk_eq (mk_word N u)).tensor (HtpyEquiv.refl _)

/-- The block bimodule slides through the word of a cable that preserves the sizes. -/
theorem htpyEquiv_blockBimodule_tensor_word {n : ℕ} {s : Fin n → ℕ} {N : ℕ} (hN : ∑ a, s a = N)
    {w : List (Fin (n - 1) × Bool)} {u : List (ℕ × Bool)}
    (hu : cableBraid s hN w (Equiv.refl _) = evalWord (BraidGroup.σNat N) u)
    (hclosed : s ∘ (slotsAfter w (Equiv.refl _)).symm = s) :
    HtpyEquiv ((blockBimodule K (cableBlock s hN)).tensor (rouquierEH K N (word N u)))
      ((rouquierEH K N (word N u)).tensor (blockBimodule K (cableBlock s hN))) := by
  subst hN
  have hc : cableEndBlock s rfl w = cableBlock s rfl :=
    funext fun x => congrFun (cableBlock_congr hclosed _ _) x
  have h := htpyEquiv_blockBimodule_tensor_cableBraid K s w
  rw [hc, hu] at h
  have e := htpyEquiv_rouquierBraid_of_mk_eq (k := K) (mk_word (∑ a, s a) u)
  exact (((HtpyEquiv.refl _).tensor e.symm).trans h).trans (e.tensor (HtpyEquiv.refl _))

section Word

variable {n : ℕ} (w : List (Fin (n + 1 - 1) × Bool)) (e : Bool) (s : Fin (n + 1) → ℕ)

/-- The stabilised word. -/
theorem stabilised_eq_cons_map_liftLetter :
    ((Fin.last n, e) :: w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 + 1 - 1)), x.2)) =
      (Fin.last n, e) :: w.map liftLetter :=
  rfl

/-- The sizes of the stabilised word stay. -/
theorem snoc_comp_slotsAfter_stabilised (hs : ∀ a, s (strandPerm w a) = s a) :
    Fin.snoc (α := fun _ => ℕ) s (s (Fin.last n)) ∘
        (slotsAfter ((Fin.last n, e) :: w.map liftLetter) (Equiv.refl _)).symm =
      Fin.snoc (α := fun _ => ℕ) s (s (Fin.last n)) := by
  have h := slotsAfter_map_liftLetter_extendSlots w (Equiv.refl (Fin (n + 1)))
  have hrefl : extendSlots (Equiv.refl (Fin (n + 1))) = Equiv.refl _ :=
    Equiv.ext fun x => Fin.lastCases (by simp) (fun a => by simp) x
  rw [hrefl] at h
  rw [slotsAfter, Equiv.refl_trans, GridPosition.slotsAfter_eq_trans_strandPerm,
    ← Equiv.refl_trans (strandPerm (w.map liftLetter)),
    ← GridPosition.slotsAfter_eq_trans_strandPerm, h]
  funext x
  simp only [Function.comp_apply, Equiv.symm_trans_apply]
  refine (congrFun (snoc_comp_slotSwap_last s) _).trans ?_
  rw [← Function.comp_apply (f := Fin.snoc (α := fun _ => ℕ) s (s (Fin.last n))),
    snoc_comp_extendSlots_symm, comp_slotsAfter_symm hs]

/-- The cable of the stabilised word: the crossing of the last two cables, then the word. -/
theorem cableBraid_stabilised {M : ℕ}
    (hM : ∑ a, Fin.snoc (α := fun _ => ℕ) s (s (Fin.last n)) a = M) :
    cableBraid (Fin.snoc (α := fun _ => ℕ) s (s (Fin.last n))) hM
        ((Fin.last n, e) :: w.map liftLetter) (Equiv.refl _) =
      evalWord (BraidGroup.σNat M)
          (letterWord (Fin.snoc (α := fun _ => ℕ) s (s (Fin.last n))) (Fin.last n, e)) *
        cableBraid (Fin.snoc (α := fun _ => ℕ) s (s (Fin.last n))) hM (w.map liftLetter)
          (extendSlots (Equiv.refl _)) := by
  have hrefl : extendSlots (Equiv.refl (Fin (n + 1))) = Equiv.refl _ :=
    Equiv.ext fun x => Fin.lastCases (by simp) (fun a => by simp) x
  rw [cableBraid, cableStep_eq_evalWord, Equiv.refl_symm, Equiv.coe_refl, Function.comp_id, Equiv.refl_trans,
    hrefl, cableBraid_eq_relabel _ _ (w.map liftLetter) (slotSwap (Fin.last n)),
    Equiv.symm_trans_self]
  refine congrArg _ (cableBraid_congr ?_ _ _ _ _)
  rw [slotSwap, Equiv.symm_swap, ← slotSwap]
  exact snoc_comp_slotSwap_last s

end Word

/-- **A stabilisation of a coloured word** by a cable of the size of the last one multiplies the
series by the Poincaré polynomial of the new block, up to a shift. -/
theorem seriesRel_stabilisation (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)) (e : Bool)
    (s : Fin (n + 1) → ℕ) (hs : ∀ a, s (strandPerm w a) = s a) :
    SeriesRel (colouredSeries (Fin.snoc (α := fun _ => ℕ) s (s (Fin.last n))) K
        ((Fin.last n, e) :: w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 + 1 - 1)), x.2)))
      (blockPoincare (Fin.snoc (α := fun _ => ℕ) s (s (Fin.last n))))
      (colouredSeries s K w) (blockPoincare s) := by
  classical
  rw [stabilised_eq_cons_map_liftLetter]
  set s' := Fin.snoc (α := fun _ => ℕ) s (s (Fin.last n)) with hs'
  have hsum : ∑ a, s a = bundleOffset id s n + s (Fin.last n) := by
    have := bundleOffset_succ id s (Fin.last n)
    simp only [id_eq, Fin.val_last] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => (if_pos i.isLt).symm
  set p := bundleOffset id s n with hp
  have hsum' : ∑ a, s' a = p + s (Fin.last n) + s (Fin.last n) := by
    rw [Fin.sum_univ_castSucc]
    simp [hs', hsum]
  have hclosed : s ∘ (slotsAfter w (Equiv.refl _)).symm = s := comp_slotsAfter_symm hs
  have hclosed' := snoc_comp_slotsAfter_stabilised w e s hs
  rcases Nat.eq_zero_or_pos (s (Fin.last n)) with hr | hr
  · -- an empty cable
    obtain ⟨N, hN⟩ : ∃ N, ∑ a, s a = N := ⟨_, rfl⟩
    have hN' : ∑ a, s' a = N := by rw [hsum', ← hN, hsum, hr]
    obtain ⟨U, -, hU, hU'⟩ := exists_word_cableBraid_snoc s hN (s (Fin.last n)) hN' w
      (Equiv.refl _)
    have hW : cableBraid s' hN' ((Fin.last n, e) :: w.map liftLetter) (Equiv.refl _) =
        evalWord (BraidGroup.σNat N) U := by
      rw [cableBraid_stabilised, hU', letterWord_snoc_last, hr]
      cases e <;> simp
    have hB : blockBimodule K (cableBlock s' hN') = blockBimodule K (cableBlock s hN) := by
      have e : blockInvariants K (cableBlock s' hN') = blockInvariants K (cableBlock s hN) := by
        have h : ∀ x, cableBlock s' hN' x = (cableBlock s hN x).castSucc :=
          fun x => cableBlock_snoc_castLE s hN _ hN' le_rfl x
        ext f
        exact ⟨fun hf a b hab => hf a b (by rw [h, h, hab]),
          fun hf a b hab => hf a b (Fin.castSucc_injective _ (by rw [← h, ← h, hab]))⟩
      unfold blockBimodule
      congr 1
    refine ⟨0, 0, 0, fun j b => ?_⟩
    have hser : colouredSeries s' K ((Fin.last n, e) :: w.map liftLetter) j b =
        colouredSeries s K w j b := by
      rw [colouredSeries_eq s' hN', colouredSeries_eq s hN]
      have e₁ := htpyEquiv_colouredComplex_word (K := K) hN' hW hclosed'
      rw [hB] at e₁
      exact hhhSeries_congr fun a => (e₁.trans (htpyEquiv_colouredComplex_word (K := K) hN hU
        hclosed).symm).homotopyEquivalent.nonempty_linearEquiv_HHH a j b
    rw [hser, hs', blockPoincare_snoc, hr, show blockPoincare (fun _ : Fin 1 => 0) = 1 by
      simp [blockPoincare]]
    simp [HahnSeries.single_zero_one]
  · obtain ⟨l, hl⟩ : ∃ l, s (Fin.last n) = l + 1 := ⟨s (Fin.last n) - 1, by omega⟩
    have hN : ∑ a, s a = p + l + 1 := by omega
    have hN' : ∑ a, s' a = p + l + (l + 1) + 1 := by omega
    obtain ⟨U, hUlt, hU, hU'⟩ := exists_word_cableBraid_snoc s hN (s (Fin.last n)) hN' w
      (Equiv.refl _)
    have hW : cableBraid s' hN' ((Fin.last n, e) :: w.map liftLetter) (Equiv.refl _) =
        evalWord (BraidGroup.σNat _) (stabCrossingWord p l e ++ U) := by
      rw [cableBraid_stabilised, hU', letterWord_snoc_last, ← hp, hl, evalWord_append]
      rfl
    have hle : p + l + 1 ≤ p + l + (l + 1) + 1 := by omega
    have hold : ∀ x : Fin (p + l + 1), cableBlock s' hN' (x.castLE hle) =
        (cableBlock s hN x).castSucc := fun x => cableBlock_snoc_castLE s hN _ hN' hle x
    have hnew : ∀ x : Fin (p + l + (l + 1) + 1), p + l + 1 ≤ x.val →
        cableBlock s' hN' x = Fin.last (n + 1) :=
      fun x hx => cableBlock_snoc_of_le s hN _ hN' x hx
    obtain ⟨d, u, v, hiso⟩ := HHH.nonempty_linearEquiv_colouredStabilisation (k := K)
      (c := cableBlock s hN) (c' := cableBlock s' hN') (hasIntervalFibres_cableBlock _ _)
      (hasIntervalFibres_cableBlock _ _)
      (fun a b ha hb => by
        rw [cableBlock_eq_last s hN (hp ▸ ha), cableBlock_eq_last s hN (hp ▸ hb)])
      (fun a b => by rw [hold, hold, Fin.castSucc_inj])
      (fun a b ha hb => by rw [hnew a ha, hnew b hb])
      (fun a b ha hb hab => by
        rw [show a = (⟨a.val, ha⟩ : Fin (p + l + 1)).castLE hle from rfl, hold, hnew b hb] at hab
        exact Fin.castSucc_ne_last _ hab)
      U (fun x hx => by have := hUlt x hx; omega)
      (htpyEquiv_blockBimodule_tensor_word hN hU hclosed) e
    refine ⟨-d, u, v, fun j b => ?_⟩
    have hser : colouredSeries s' K ((Fin.last n, e) :: w.map liftLetter) j b =
        HahnSeries.single (-d) 1 * (blockPoincare fun _ : Fin 1 => s (Fin.last n)) *
          colouredSeries s K w (j + u) (b + v) := by
      have hr' : s (Fin.last n) = l + 1 := hl
      rw [hr', ← sum_single_blockExponents_intervalColour p (l + 1), Finset.mul_sum,
        Finset.sum_mul]
      ext a
      simp only [HahnSeries.coeff_sum, HahnSeries.single_mul_single, one_mul]
      rw [colouredSeries_coeff s' hN' K]
      have hfin := fun a' => (finite_colouredComplex s hN K w (j + u) (b + v)).1 a'
      obtain ⟨g⟩ := hiso a j b
      obtain ⟨g₁⟩ := (htpyEquiv_colouredComplex_word (K := K) hN'
        hW hclosed').homotopyEquivalent.nonempty_linearEquiv_HHH a j b
      have g₂ := fun a' => ((htpyEquiv_colouredComplex_word (K := K) hN
        hU hclosed).homotopyEquivalent.nonempty_linearEquiv_HHH a' (j + u) (b + v)).some
      rw [((g₁.trans g).trans (LinearEquiv.piCongrRight fun x => (g₂ _).symm)).finrank_eq,
        Module.finrank_pi_fintype]
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      conv_rhs => rw [show a = a + d - 2 * ∑ i, (x.1 i : ℤ) + (-d + 2 * ∑ i, (x.1 i : ℤ)) by ring]
      refine Eq.trans ?_ HahnSeries.coeff_single_mul_add.symm
      rw [one_mul, colouredSeries_coeff s hN K]
    rw [hser, hs', blockPoincare_snoc]
    ring

variable (K) in
/-- **The moves of blocks**: block bimodules are free on the right, slide through cables and are
compatible with stabilisation. -/
theorem blockMoves : BlockMoves K where
  free s := rightFree_blockBimodule_cableBlock s rfl
  slide s w := htpyEquiv_blockBimodule_tensor_cableBraid K s w
  stab := seriesRel_stabilisation

end Soergel
