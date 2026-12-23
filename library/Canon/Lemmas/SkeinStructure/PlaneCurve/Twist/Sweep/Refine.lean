/-
Good chains at the neighbouring index above coarse chains.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.Levels

/-!
# Good chains above coarse chains

Let `J₁ = J - σ`.  A frame at `J` whose products with `x y` follow the pattern up to higher moved
positions gives, after the multiplication by `x` of the vectors moved below zero, a frame at `J₁`
following the pattern; conversely every good chain at `J₁` comes from such a frame, and the coarse
chain below it is the chain of this frame.

## Main results

* `SkeinStructure.PlaneCurve.levelChain_mem_goodChains`.
* `SkeinStructure.PlaneCurve.exists_frame_levelChain`.
* `SkeinStructure.PlaneCurve.mapsTo_coarsen`.
-/

open Set Module Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {f : Polynomial (PowerSeries ℂ)} {μ : YoungDiagram} {D J J₁ l : ℕ} {σ : ℤ}
  {β : μ.cells → ChainWindow f l → ℂ}

/-- One period is added to a moved residue below zero. -/
def levelShift (μ : YoungDiagram) (D J : ℕ) (σ : ℤ) (p : μ.cells) : ℕ :=
  if levelPosition μ D J σ p < 0 then 1 else 0

/-- The frame at the neighbouring index. -/
def levelVector (f : Polynomial (PowerSeries ℂ)) (μ : YoungDiagram) (D J l : ℕ) (σ : ℤ)
    (β : μ.cells → ChainWindow f l → ℂ) (p : μ.cells) : ChainWindow f l → ℂ :=
  (mulX (chainBound f.natDegree l) f.natDegree ^ levelShift μ D J σ p) (β p)

/-- The shift at a position: the summand of the total shift is the number of periods. -/
theorem neg_ediv_eq_of_eq {D j : ℕ} {c k : ℤ} {v : ℕ} (hv : v < D)
    (h : k * D - j * c = v) : -(-((j : ℤ) * c) / D) = k := by
  rw [show -((j : ℤ) * c) = v + -k * D by linarith, Int.add_mul_ediv_right _ _ (by omega),
    Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  ring

/-- The residues at the neighbouring index are the moved residues. -/
theorem cellResidue_eq_levelPosition (hord : KeepsOrder f.natDegree D J σ) (hD : 0 < D)
    (hμ : μ.cells.card = f.natDegree) (hJJ : (J₁ : ℤ) = J - σ) (p : μ.cells) :
    (cellResidue D J₁ p.1 : ℤ) = levelPosition μ D J σ p + levelShift μ D J σ p * D := by
  obtain ⟨h1, h2, h3⟩ := levelPosition_bounds hord hD hμ p
  have hnn : 0 ≤ levelPosition μ D J σ p + levelShift μ D J σ p * D := by
    unfold levelShift
    split <;> simp <;> omega
  have hlt : levelPosition μ D J σ p + levelShift μ D J σ p * D < D := by
    unfold levelShift
    split <;> simp <;> omega
  rw [cellResidue_eq (v := (levelPosition μ D J σ p + levelShift μ D J σ p * D).toNat)
    (by omega) ?_, Int.toNat_of_nonneg hnn]
  rw [Int.toNat_of_nonneg hnn, hJJ, levelPosition]
  obtain ⟨e, he⟩ := dvd_cellResidue_add (j := J) hD p.1
  exact ⟨e + levelShift μ D J σ p, by linarith⟩

/-- A moved residue below zero has residue zero. -/
theorem cellResidue_eq_zero_of_levelShift (hord : KeepsOrder f.natDegree D J σ) (hD : 0 < D)
    (hμ : μ.cells.card = f.natDegree) {p : μ.cells} (h : levelPosition μ D J σ p < 0) :
    cellResidue D J p.1 = 0 := by
  by_contra hne
  have := (levelPosition_bounds hord hD hμ p).2.2 (Nat.pos_of_ne_zero hne)
  omega

/-- The total shift grows by the number of moved residues below zero. -/
theorem cellShift_eq_add_levelShift (hord : KeepsOrder f.natDegree D J σ) (hD : 0 < D)
    (hμ : μ.cells.card = f.natDegree) (hJJ : (J₁ : ℤ) = J - σ) :
    cellShift μ D J₁ = cellShift μ D J + ∑ p : μ.cells, (levelShift μ D J σ p : ℤ) := by
  rw [cellShift, cellShift, ← Finset.sum_coe_sort μ.cells, ← Finset.sum_coe_sort μ.cells,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨e, he⟩ := dvd_cellResidue_add (j := J) hD p.1
  rw [neg_ediv_eq_of_eq (j := J) (k := e) (cellResidue_lt (j := J) hD p.1) (by linarith),
    neg_ediv_eq_of_eq (j := J₁) (k := e + levelShift μ D J σ p)
      (cellResidue_lt (j := J₁) hD p.1) (by
      rw [cellResidue_eq_levelPosition hord hD hμ hJJ, hJJ, levelPosition]
      linarith)]

/-- The members of the frame at the neighbouring index are the moved members. -/
theorem frameSpan_levelVector (hord : KeepsOrder f.natDegree D J σ) (hD : 0 < D)
    (hμ : μ.cells.card = f.natDegree) (hJJ : (J₁ : ℤ) = J - σ) {u : ℤ} (hu : 0 ≤ u) :
    frameSpan f μ D J₁ l (levelVector f μ D J l σ β) u = levelSpanAt f μ D J l σ β u := by
  rw [frameSpan, funext (cellResidue_eq_levelPosition hord hD hμ hJJ)]
  refine chainSpan_shift (levelShift μ D J σ) fun p q hq => ?_
  unfold levelShift
  split
  · rcases q with _ | q
    · simp only [Nat.cast_zero, zero_mul, zero_add] at hq
      omega
    · omega
  · omega

/-- The moved position of the next cell. -/
theorem levelPosition_nextCell (hD : 0 < D) (hJJ : (J₁ : ℤ) = J - σ) (p : μ.cells)
    (h : nextCell p.1 ∈ μ.cells) :
    (((cellResidue D J p.1 + J) / D : ℕ) : ℤ) * D + levelPosition μ D J σ ⟨nextCell p.1, h⟩ =
      levelPosition μ D J σ p + J₁ := by
  have h1 : ((((cellResidue D J p.1 + J) / D : ℕ) : ℤ)) * D +
      (((cellResidue D J p.1 + J) % D : ℕ) : ℤ) = cellResidue D J p.1 + J := by
    exact_mod_cast Nat.div_add_mod' (cellResidue D J p.1 + J) D
  simp only [levelPosition, cellResidue_nextCell hD, content_nextCell, hJJ]
  linarith

/-- The pattern of the frame at the neighbouring index is the pattern at the moved positions. -/
theorem levelVector_pattern (hord : KeepsOrder f.natDegree D J σ) (hf : f.Monic) (hD : 0 < D)
    (hμ : μ.cells.card = f.natDegree) (hJJ : (J₁ : ℤ) = J - σ) (p : μ.cells) :
    mulX (chainBound f.natDegree l) f.natDegree (mulY f (chainBound f.natDegree l) f.natDegree
        (levelVector f μ D J l σ β p)) -
      (mulX (chainBound f.natDegree l) f.natDegree ^ ((cellResidue D J₁ p.1 + J₁) / D))
        (goodNext μ (levelVector f μ D J l σ β) p) =
    (mulX (chainBound f.natDegree l) f.natDegree ^ levelShift μ D J σ p)
      (mulX (chainBound f.natDegree l) f.natDegree (mulY f (chainBound f.natDegree l) f.natDegree
        (β p)) -
      (mulX (chainBound f.natDegree l) f.natDegree ^ ((cellResidue D J p.1 + J) / D))
        (goodNext μ β p)) := by
  rw [map_sub, levelVector, mulX_mulY_pow_apply hf]
  congr 1
  unfold goodNext
  split
  · rename_i h
    rw [levelVector, ← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_add, ← pow_add]
    congr 2
    have h1 := levelPosition_nextCell (σ := σ) hD hJJ p h
    have h2 := cellResidue_eq_levelPosition hord hD hμ hJJ ⟨nextCell p.1, h⟩
    have h3 := cellResidue_eq_levelPosition hord hD hμ hJJ p
    simp only [cellResidue_nextCell hD] at h2
    have h4 : ((((cellResidue D J₁ p.1 + J₁) / D : ℕ) : ℤ)) * D +
        (((cellResidue D J₁ p.1 + J₁) % D : ℕ) : ℤ) = cellResidue D J₁ p.1 + J₁ := by
      exact_mod_cast Nat.div_add_mod' (cellResidue D J₁ p.1 + J₁) D
    have hD' : (D : ℤ) ≠ 0 := by omega
    have : ((((cellResidue D J₁ p.1 + J₁) / D + levelShift μ D J σ ⟨nextCell p.1, h⟩ : ℕ)) : ℤ) =
        ((levelShift μ D J σ p + (cellResidue D J p.1 + J) / D : ℕ) : ℤ) := by
      refine mul_right_cancel₀ hD' ?_
      push_cast at h1 h2 h3 h4 ⊢
      linarith
    exact_mod_cast this
  · simp

/-- The member at zero is spanned by the vectors moved to nonnegative positions and the member of
the frame at the period. -/
theorem levelSpanAt_zero (hord : KeepsOrder f.natDegree D J σ) (hD : 0 < D)
    (hμ : μ.cells.card = f.natDegree) :
    levelSpanAt f μ D J l σ β 0 =
      Submodule.span ℂ (β '' {p | 0 ≤ levelPosition μ D J σ p}) ⊔ frameSpan f μ D J l β D := by
  refine le_antisymm (chainSpan_le_iff.2 fun q p hq => ?_) (sup_le ?_ ?_)
  · rcases q with _ | q
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨p, by simpa using hq, by simp⟩)
    · refine Submodule.mem_sup_right (pow_mem_chainSpan _ p ?_)
      have := (cellResidue_bounds (J := J) hD p).1
      have : (0 : ℤ) ≤ (q : ℤ) * D := by positivity
      push_cast
      linarith
  · rw [Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩
    exact mem_chainSpan p hp
  · refine chainSpan_le_iff.2 fun q p hq => pow_mem_chainSpan q p ?_
    have h := add_lt_of_lt_position hord hD hμ (V := 0) (m := 0) (by simp) (by simp) q p
      (by omega)
    omega

/-- The dimension of the member at zero. -/
theorem finrank_levelSpanAt_zero (hord : KeepsOrder f.natDegree D J σ) (hD : 0 < D)
    (hμ : μ.cells.card = f.natDegree)
    (hker : LinearMap.ker (mulX (chainBound f.natDegree l) f.natDegree) ≤
      frameSpan f μ D J l β D) :
    (finrank ℂ (levelSpanAt f μ D J l σ β 0) : ℤ) + ∑ p : μ.cells, (levelShift μ D J σ p : ℤ) =
      finrank ℂ (frameSpan f μ D J l β 0) := by
  classical
  have hL := chainBound_pos f.natDegree l
  have hC := (Fintype.card_coe μ.cells).trans hμ
  have hr := fun p : μ.cells => cellResidue_bounds (J := J) hD p
  have hsum : ∑ p : μ.cells, (levelShift μ D J σ p : ℤ) =
      ((Finset.univ.filter fun p : μ.cells => ¬0 ≤ levelPosition μ D J σ p).card : ℤ) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold levelShift
    split_ifs <;> simp <;> omega
  rw [levelSpanAt_zero hord hD hμ, hsum, frameSpan, frameSpan,
    finrank_span_sup_eq_add_card hL hC hr hker _,
    finrank_chainSpan_eq_add_card (u := (0 : ℤ)) hL hC hr hker (by omega)]
  rw [show (Finset.univ.filter fun p : μ.cells => (0 : ℤ) ≤ (cellResidue D J p.1 : ℤ)) =
    Finset.univ from Finset.filter_true_of_mem fun p _ => Int.natCast_nonneg _]
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset μ.cells))
    fun p => 0 ≤ levelPosition μ D J σ p
  push_cast
  omega

/-- **A frame following the pattern at the moved positions gives a good chain.** -/
theorem levelChain_mem_goodChains (hβ : IsFrame f μ D J l β) (hf : f.Monic)
    (hord : KeepsOrder f.natDegree D J σ) (hD : 0 < D) (hJ : J ≤ D)
    (hJ₁ : J₁ ≤ D) (hJJ : (J₁ : ℤ) = J - σ) (hn : 0 < f.natDegree)
    (hμ : μ.cells.card = f.natDegree)
    (hpat : ∀ p : μ.cells, mulX (chainBound f.natDegree l) f.natDegree
          (mulY f (chainBound f.natDegree l) f.natDegree (β p)) -
        (mulX (chainBound f.natDegree l) f.natDegree ^ ((cellResidue D J p.1 + J) / D))
          (goodNext μ β p) ∈
        levelSpanAt f μ D J l σ β (levelPosition μ D J σ p + J₁ + 1))
    (hdiag : ∀ p : μ.cells, cellResidue D J p.1 = 0 → 0 ≤ σ * content p.1 →
      ∀ q : ChainWindow f l, (q.1 : ℕ) + 1 = f.natDegree → (q.2 : ℕ) + 1 = f.natDegree →
        β p q = diagValue p.1) :
    levelChain f μ D J l σ β ∈ goodChains f μ D J₁ l := by
  classical
  set b := levelVector f μ D J l σ β
  have hspan : ∀ {u : ℤ}, 0 ≤ u → frameSpan f μ D J₁ l b u = levelSpanAt f μ D J l σ β u :=
    frameSpan_levelVector hord hD hμ hJJ
  have hchain : levelChain f μ D J l σ β = frameChain f μ D J₁ l b :=
    congrArg tupleSubspace (funext fun u => (hspan (by omega)).symm)
  have hres := cellResidue_eq_levelPosition hord hD hμ hJJ
  have hdeep : ∀ p : μ.cells, mulX (chainBound f.natDegree l) f.natDegree
        (mulY f (chainBound f.natDegree l) f.natDegree (b p)) -
      (mulX (chainBound f.natDegree l) f.natDegree ^ ((cellResidue D J₁ p.1 + J₁) / D))
        (goodNext μ b p) ∈ frameSpan f μ D J₁ l b ((cellResidue D J₁ p.1 + J₁ + 1 : ℕ) : ℤ) := by
    intro p
    rw [levelVector_pattern hord hf hD hμ hJJ, hspan (by omega)]
    refine chainSpan_anti (le_of_eq ?_)
      (map_pow_chainSpan_le _ _ (Submodule.mem_map_of_mem (hpat p)))
    push_cast
    linarith [hres p]
  have hframe : IsFrame f μ D J₁ l b := by
    refine ⟨fun p => ?_, fun p q h1 h2 => ?_, ?_⟩
    · have h := add_mem (chainSpan_anti (Int.ofNat_le.2 (Nat.le_succ _)) (hdeep p))
        (pow_goodNext_mem hD p)
      rwa [sub_add_cancel] at h
    · have hp := hres p
      simp only [b, levelVector]
      by_cases hneg : levelPosition μ D J σ p < 0
      · have h0 := cellResidue_eq_zero_of_levelShift hord hD hμ hneg
        rw [levelShift, if_pos hneg, mulX_pow_apply]
        split
        · refine hβ.top_eq_zero p _ h1 ?_
          rw [if_pos h0]
          simp only
          split_ifs at h2 <;> omega
        · rfl
      · rw [levelShift, if_neg hneg] at hp ⊢
        rw [pow_zero, Module.End.one_apply]
        by_cases h0 : cellResidue D J p.1 = 0
        · by_cases hlt : (q.1 : ℕ) + 1 < f.natDegree
          · exact hβ.top_eq_zero p q h1 (by rw [if_pos h0]; omega)
          · have hne : cellResidue D J₁ p.1 ≠ 0 := fun e => by
              rw [if_pos e] at h2
              omega
            rw [if_neg hne] at h2
            simp only [levelPosition, h0] at hneg hp
            rw [hdiag p h0 (by omega) q (by omega) h1, diagValue, if_neg]
            intro hd
            have hc : content p.1 = 0 := by simp [content, hd]
            simp [hc] at hp
            exact hne hp
        · refine hβ.top_eq_zero p q h1 ?_
          rw [if_neg h0]
          split_ifs at h2 <;> omega
    · have h1 := hβ.index
      have h2 := finrank_levelSpanAt_zero hord hD hμ (hβ.ker_le hD hJ hn hμ)
      rw [hspan le_rfl, cellShift_eq_add_levelShift hord hD hμ hJJ]
      linarith
  rw [hchain]
  refine frameChain_mem_goodChains hframe hf hD hJ₁ hn hμ hdeep fun p h0 q h1 h2 => ?_
  have hp := hres p
  have hneg : ¬levelPosition μ D J σ p < 0 := fun hneg => by
    rw [levelShift, if_pos hneg, h0] at hp
    have := (levelPosition_bounds hord hD hμ p).1
    omega
  rw [levelShift, if_neg hneg, h0, levelPosition] at hp
  have hres0 : cellResidue D J p.1 = 0 := by
    by_contra hne
    have := (levelPosition_bounds hord hD hμ p).2.2 (Nat.pos_of_ne_zero hne)
    rw [levelPosition] at this
    omega
  simp only [b, levelVector, levelShift, if_neg hneg, pow_zero, Module.End.one_apply]
  refine hdiag p hres0 ?_ q h1 h2
  rw [hres0] at hp
  push_cast at hp
  omega

/-- A vector whose products with powers of `x y` have no low top coefficient is a multiple of
`x`. -/
theorem mem_range_mulX_of_pow_top {L : ℕ} (hL : f.natDegree ≤ L) (v : Fin L × Fin f.natDegree → ℂ)
    (h : ∀ i < f.natDegree, ∀ q : Fin L × Fin f.natDegree, (q.1 : ℕ) = i →
      (q.2 : ℕ) + 1 = f.natDegree →
      ((mulX L f.natDegree * mulY f L f.natDegree) ^ i) v q = 0) :
    v ∈ LinearMap.range (mulX L f.natDegree) := by
  set Z := mulX L f.natDegree * mulY f L f.natDegree
  have hrec : ∀ i < f.natDegree, ∀ q : Fin L × Fin f.natDegree, ((q.1 : ℕ) < i → (Z ^ i) v q = 0) ∧
      ((q.1 : ℕ) = i → (Z ^ i) v q = if hk : i ≤ (q.2 : ℕ) then
        v (⟨0, lt_of_le_of_lt (Nat.zero_le _) q.1.isLt⟩,
          ⟨q.2 - i, lt_of_le_of_lt (Nat.sub_le _ _) q.2.isLt⟩) else 0) := by
    intro i hi
    induction i with
    | zero =>
      refine fun q => ⟨fun h => absurd h (Nat.not_lt_zero _), fun h0 => ?_⟩
      rw [dif_pos (Nat.zero_le _), pow_zero, Module.End.one_apply]
      exact congrArg v (Prod.ext (Fin.ext h0) (Fin.ext (by simp)))
    | succ i ih =>
      specialize ih (by omega)
      intro q
      have hstep : (Z ^ (i + 1)) v q = if h0 : 0 < (q.1 : ℕ) then mulY f L f.natDegree ((Z ^ i) v)
          (⟨q.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) q.1.isLt⟩, q.2) else 0 := by
        rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        conv_lhs => rw [mulX, LinearMap.pi_apply]
        split <;> rfl
      have hy : ∀ r : Fin L × Fin f.natDegree, (r.1 : ℕ) ≤ i → mulY f L f.natDegree ((Z ^ i) v) r =
          if h0 : 0 < (r.2 : ℕ) then
            (Z ^ i) v (r.1, ⟨r.2 - 1, lt_of_le_of_lt (Nat.sub_le _ _) r.2.isLt⟩) else 0 := by
        intro r hr
        rw [mulY, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.sum_apply,
          Finset.sum_eq_zero fun k _ => ?_, sub_zero]
        · split <;> rfl
        · split
          · rename_i hk
            rw [LinearMap.smul_apply, LinearMap.proj_apply]
            rcases Nat.lt_or_ge (k : ℕ) i with hki | hki
            · rw [(ih (k, ⟨f.natDegree - 1, by omega⟩)).1 hki, smul_zero]
            · rw [h i (by omega) (k, ⟨f.natDegree - 1, by omega⟩) (by simp only; omega)
              (by simp only; omega),
                smul_zero]
          · rfl
      refine ⟨fun hq => ?_, fun hq => ?_⟩
      · rw [hstep]
        split
        · rw [hy _ (by simp only; omega)]
          split
          · exact (ih _).1 (by simp only; omega)
          · rfl
        · rfl
      · rw [hstep, dif_pos (by omega), hy _ (by simp only; omega)]
        by_cases h0 : 0 < (q.2 : ℕ)
        · rw [dif_pos h0, (ih _).2 (by simp only; omega)]
          by_cases hk : i + 1 ≤ (q.2 : ℕ)
          · rw [dif_pos hk, dif_pos (by simp only; omega)]
            congr 2
            exact Fin.ext (by simp only; omega)
          · rw [dif_neg hk, dif_neg (by simp only; omega)]
        · rw [dif_neg h0, dif_neg (by omega)]
  have hrow : ∀ q : Fin L × Fin f.natDegree, (q.1 : ℕ) = 0 → v q = 0 := by
    intro q hq
    have hn : 0 < f.natDegree := by
      have := q.2.isLt
      omega
    have hq2 := q.2.isLt
    have h1 := (hrec (f.natDegree - 1 - (q.2 : ℕ)) (by omega)
      (⟨f.natDegree - 1 - q.2, by omega⟩, ⟨f.natDegree - 1, by omega⟩)).2 rfl
    rw [h (f.natDegree - 1 - (q.2 : ℕ)) (by omega) (⟨f.natDegree - 1 - q.2, by omega⟩,
      ⟨f.natDegree - 1, by omega⟩) rfl (by simp only; omega), dif_pos (by simp only; omega)] at h1
    rw [h1]
    congr 1
    exact Prod.ext (Fin.ext hq) (Fin.ext (by simp only; omega))
  refine ⟨fun q => if hq : (q.1 : ℕ) + 1 < L then v (⟨q.1 + 1, hq⟩, q.2) else 0,
    funext fun q => ?_⟩
  rw [← pow_one (mulX L f.natDegree), mulX_pow_apply]
  split
  · rw [dif_pos (by simp only; omega)]
    congr 2
    exact Fin.ext (by simp only; omega)
  · exact (hrow q (by omega)).symm

/-- **Every good chain at the neighbouring index comes from a frame.** -/
theorem exists_frame_levelChain (hf : f.Monic) (hord : KeepsOrder f.natDegree D J σ)
    (hD : 0 < D) (hJ : J ≤ D) (hJ₁ : J₁ ≤ D) (hJJ : (J₁ : ℤ) = J - σ)
    (hn : 0 < f.natDegree) (hμ : μ.cells.card = f.natDegree)
    {P : Submodule ℂ (Fin D × ChainWindow f l → ℂ)} (hP : P ∈ goodChains f μ D J₁ l) :
    ∃ β : μ.cells → ChainWindow f l → ℂ, IsFrame f μ D J l β ∧ P = levelChain f μ D J l σ β ∧
      coarsen f μ D J l σ P = frameChain f μ D J l β ∧
      (∀ p : μ.cells, mulX (chainBound f.natDegree l) f.natDegree
          (mulY f (chainBound f.natDegree l) f.natDegree (β p)) -
        (mulX (chainBound f.natDegree l) f.natDegree ^ ((cellResidue D J p.1 + J) / D))
          (goodNext μ β p) ∈
        levelSpanAt f μ D J l σ β (levelPosition μ D J σ p + J₁ + 1)) ∧
      ∀ p : μ.cells, cellResidue D J p.1 = 0 → 0 ≤ σ * content p.1 →
        ∀ q : ChainWindow f l, (q.1 : ℕ) + 1 = f.natDegree → (q.2 : ℕ) + 1 = f.natDegree →
          β p q = diagValue p.1 := by
  classical
  obtain ⟨b, hb, hPb, hpat, hdiag⟩ := exists_frame_of_mem_goodChains hD hP
  set L := chainBound f.natDegree l
  have hres := cellResidue_eq_levelPosition hord hD hμ hJJ
  have hrange : ∀ p : μ.cells, ∃ w, (mulX L f.natDegree ^ levelShift μ D J σ p) w = b p := by
    intro p
    by_cases hneg : levelPosition μ D J σ p < 0
    · rw [levelShift, if_pos hneg, pow_one]
      refine mem_range_mulX_of_pow_top ?_ (b p) fun i hin q hqi hq => ?_
      · have := Nat.le_mul_self f.natDegree
        simp only [chainBound, mul_assoc]
        omega
      have hmem : ∀ k : ℕ, ((mulX L f.natDegree * mulY f L f.natDegree) ^ k) (b p) ∈
          frameSpan f μ D J₁ l b (cellResidue D J₁ p.1 + k * J₁) := by
        intro k
        induction k with
        | zero => simpa using mem_frameSpan_self p
        | succ k ih =>
          rw [pow_succ', Module.End.mul_apply]
          have := hb.mulX_mulY_mem hf ih
          rwa [show (cellResidue D J₁ p.1 : ℤ) + k * J₁ + J₁ =
            cellResidue D J₁ p.1 + ((k + 1 : ℕ) : ℤ) * J₁ by push_cast; ring] at this
      refine hb.top_eq_zero_of_mem (hmem i) hq ?_
      have h := hres p
      rw [levelShift, if_pos hneg] at h
      push_cast at h
      have := (levelPosition_bounds hord hD hμ p).1
      have : (0 : ℤ) ≤ (i : ℤ) * J₁ := by positivity
      rw [if_neg (by omega), hqi]
      omega
    · exact ⟨b p, by simp [levelShift, hneg]⟩
  choose β hβ using hrange
  have hvec : levelVector f μ D J l σ β = b := funext hβ
  have hspan : ∀ {u : ℤ}, 0 ≤ u →
      frameSpan f μ D J₁ l b u = levelSpanAt f μ D J l σ β u := fun hu =>
    hvec ▸ frameSpan_levelVector hord hD hμ hJJ hu
  have hker2 : LinearMap.ker (mulX L f.natDegree) ≤ levelSpanAt f μ D J l σ β (2 * D) := by
    rw [← hspan (by omega)]
    exact hb.ker_le_two hD hJ₁ hn hμ
  have hkerD : LinearMap.ker (mulX L f.natDegree) ≤ frameSpan f μ D J l β D :=
    hker2.trans (levelSpanAt_le_frameSpan hord hD hμ (m := 0) (by simp) (by simp) (by omega))
  have hgood : ∀ p : μ.cells, mulX L f.natDegree (mulY f L f.natDegree (β p)) -
      (mulX L f.natDegree ^ ((cellResidue D J p.1 + J) / D)) (goodNext μ β p) ∈
        levelSpanAt f μ D J l σ β (levelPosition μ D J σ p + J₁ + 1) := by
    intro p
    have h := hpat p
    rw [← hvec, levelVector_pattern hord hf hD hμ hJJ, hvec, hspan (by omega)] at h
    have hp := hres p
    by_cases hneg : levelPosition μ D J σ p < 0
    · rw [levelShift, if_pos hneg] at h hp
      rw [pow_one] at h
      set u := levelPosition μ D J σ p + J₁ + 1 with hu
      have hm : |content p.1 - 1| ≤ f.natDegree := by
        have h := abs_content_lt_card p.2
        rw [hμ, abs_lt] at h
        rw [abs_le]
        omega
      have hV : ∀ q : ℤ, (D : ℤ) ∣ (cellResidue D J p.1 + J + q * D) + J * (content p.1 - 1) :=
        fun q => by
          obtain ⟨e, he⟩ := dvd_cellResidue_add (j := J) hD p.1
          exact ⟨e + q, by linarith⟩
      have hlt : ∀ p', levelPosition μ D J σ p' < u + D := fun p' => by
        have := add_lt_of_position_lt hord hD hμ hm (hV 1) 0 p' (by
          have := (cellResidue_bounds (J := J) hD p').2
          omega)
        simp only [hu, levelPosition] at this ⊢
        rw [hJJ]
        linarith
      have hle : u ≤ 2 * D := by
        have := hord (v := cellResidue D J p.1 + J + 0 * D) (v' := 2 * D) (c := content p.1 - 1)
          (c' := 0) (by rw [sub_zero]; omega) (hV 0) (by simp) (by
          have := (cellResidue_bounds (J := J) hD p).2
          omega)
        simp only [hu, levelPosition, hJJ]
        linarith
      have hcast : ((cellResidue D J₁ p.1 + J₁ + 1 : ℕ) : ℤ) = u + D := by
        push_cast at hp ⊢
        linarith
      rw [hcast, levelSpanAt, chainSpan_add_period hlt] at h
      obtain ⟨w, hw, hwx⟩ := h
      have hd := chainSpan_anti hle (hker2 (show (mulX L f.natDegree (mulY f L f.natDegree (β p)) -
          (mulX L f.natDegree ^ ((cellResidue D J p.1 + J) / D)) (goodNext μ β p)) - w ∈
            LinearMap.ker (mulX L f.natDegree) by
        rw [LinearMap.mem_ker, map_sub, hwx, sub_self]))
      have hadd := add_mem hd hw
      simp only [sub_add_cancel] at hadd
      exact hadd
    · rw [levelShift, if_neg hneg] at h hp
      rw [pow_zero, Module.End.one_apply] at h
      push_cast at h hp
      rw [hp, zero_mul, add_zero] at h
      exact h
  have hdiag' : ∀ p : μ.cells, cellResidue D J p.1 = 0 → 0 ≤ σ * content p.1 →
      ∀ q : ChainWindow f l, (q.1 : ℕ) + 1 = f.natDegree → (q.2 : ℕ) + 1 = f.natDegree →
        β p q = diagValue p.1 := by
    intro p h0 hc q h1 h2
    have hp := hres p
    have hneg : ¬levelPosition μ D J σ p < 0 := by
      simp only [levelPosition, h0]
      omega
    have hb' : β p = b p := by
      rw [← hβ p]
      simp [levelShift, hneg]
    rw [hb']
    rw [levelShift, if_neg hneg, levelPosition, h0] at hp
    by_cases hzero : cellResidue D J₁ p.1 = 0
    · exact hdiag p hzero q h1 h2
    · rw [hb.top_eq_zero p q h2 (by rw [if_neg hzero]; omega), diagValue, if_neg]
      intro hd
      have hc0 : content p.1 = 0 := by simp [content, hd]
      simp [hc0] at hp
      exact hzero hp
  have hframe : IsFrame f μ D J l β := by
    refine ⟨fun p => ?_, fun p q h1 h2 => ?_, ?_⟩
    · have hm : |content p.1 - 1| ≤ f.natDegree := by
        have h := abs_content_lt_card p.2
        rw [hμ, abs_lt] at h
        rw [abs_le]
        omega
      have hV : (D : ℤ) ∣ (((cellResidue D J p.1 + J : ℕ) : ℤ)) + J * (content p.1 - 1) := by
        obtain ⟨e, he⟩ := dvd_cellResidue_add (j := J) hD p.1
        exact ⟨e, by push_cast; linarith⟩
      have h := add_mem (levelSpanAt_le_frameSpan hord hD hμ hm hV
        (by simp only [levelPosition, hJJ]; push_cast; linarith) (hgood p))
        (pow_goodNext_mem hD p)
      rwa [sub_add_cancel] at h
    · have hp := hres p
      by_cases hneg : levelPosition μ D J σ p < 0
      · have h0 := cellResidue_eq_zero_of_levelShift hord hD hμ hneg
        rw [if_pos h0] at h2
        have hb' : b p = mulX L f.natDegree (β p) := by
          rw [← hβ p, levelShift, if_pos hneg, pow_one]
        rw [levelShift, if_pos hneg] at hp
        have hne : cellResidue D J₁ p.1 ≠ 0 := fun e => by
          have := (levelPosition_bounds hord hD hμ p).1
          rw [e] at hp
          push_cast at hp
          omega
        have hL : f.natDegree ≤ L := by
          have := Nat.le_mul_self f.natDegree
          simp only [L, chainBound, mul_assoc]
          omega
        have h := hb.top_eq_zero p (⟨q.1 + 1, by omega⟩, q.2) h1
          (by rw [if_neg hne]; simp only; omega)
        rw [hb', ← pow_one (mulX L f.natDegree), mulX_pow_apply, if_pos (by simp)] at h
        simpa using h
      · rw [levelShift, if_neg hneg] at hp
        have hb' : β p = b p := by
          rw [← hβ p]
          simp [levelShift, hneg]
        rw [hb']
        refine hb.top_eq_zero p q h1 ?_
        by_cases h0 : cellResidue D J p.1 = 0
        · rw [if_pos h0] at h2
          split_ifs <;> omega
        · rw [if_neg h0] at h2
          have := (levelPosition_bounds hord hD hμ p).2.2 (Nat.pos_of_ne_zero h0)
          rw [if_neg (by push_cast at hp; omega)]
          omega
    · have h1 := hb.index
      have h2 := finrank_levelSpanAt_zero hord hD hμ hkerD
      rw [hspan le_rfl, cellShift_eq_add_levelShift hord hD hμ hJJ] at h1
      linarith
  have hchain : P = levelChain f μ D J l σ β :=
    hPb.trans (congrArg tupleSubspace (funext fun u => hspan (by omega)))
  exact ⟨β, hframe, hchain, hchain ▸ coarsen_levelChain hord hD hμ hkerD, hgood, hdiag'⟩

/-- **Coarsening** sends the good chains at the neighbouring index to coarse chains. -/
theorem mapsTo_coarsen (hf : f.Monic) (hord : KeepsOrder f.natDegree D J σ)
    (hD : 0 < D) (hJ : J ≤ D) (hJ₁ : J₁ ≤ D) (hJJ : (J₁ : ℤ) = J - σ)
    (hn : 0 < f.natDegree) (hμ : μ.cells.card = f.natDegree) :
    MapsTo (coarsen f μ D J l σ) (goodChains f μ D J₁ l) (coarseChains f μ D J l) := fun _ hP => by
  obtain ⟨β, hβ, -, hc, -, -⟩ := exists_frame_levelChain hf hord hD hJ hJ₁ hJJ hn hμ hP
  exact ⟨β, hβ, hc⟩

end SkeinStructure.PlaneCurve

end
