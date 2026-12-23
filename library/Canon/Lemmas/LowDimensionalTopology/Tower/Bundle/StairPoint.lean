/-
Points of staircases with labels.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ConvexFan
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.Staircase

/-!
# Points of labelled staircases

Weights on the vertices of a triangle and a level give a point on labels of the cells over it.
Where two triangles share the weights and their labels differ by an exchange of sides, they give
one point; conversely the point determines the weights as far as the labels separate the vertices,
and then the level.

## Main definitions and results

* `LowDimensionalTopology.Tower.Bundle.stairPoint`.
* `LowDimensionalTopology.Tower.Bundle.stairPoint_congr`, `eq_of_stairPoint_eq`,
  `level_eq_of_stairPoint_eq`.
-/

open Set Function

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

variable {V N : Type*} [DecidableEq N]

/-- The point on labels of weights and a level. -/
def stairPoint (lam : Fin 3 × Level → N) (Y : Fin 3 → ℝ) (z : ℝ) : N → ℝ :=
  ∑ p, Pi.single (lam p) (stair Y z p)

variable {lam lam' : Fin 3 × Level → N} {c c' : Fin 3 → V} {Y Y' : V → ℝ} {z z' : ℝ}

/-- A point of a staircase is zero off its labels. -/
theorem stairPoint_eq_zero {Z : Fin 3 → ℝ} {i : N} (h : ∀ p, stair Z z p ≠ 0 → lam p ≠ i) :
    stairPoint lam Z z i = 0 := by
  rw [stairPoint, Finset.sum_apply, Finset.sum_eq_zero fun p _ => ?_]
  by_cases hp : stair Z z p = 0
  · simp [hp]
  · exact Pi.single_eq_of_ne (h p hp).symm _

/-- At a label it has the weight of the cell. -/
theorem stairPoint_apply (hlam : Injective lam) (Z : Fin 3 → ℝ) (p : Fin 3 × Level) :
    stairPoint lam Z z (lam p) = stair Z z p := by
  rw [stairPoint, Finset.sum_apply, Finset.sum_eq_single p (fun q _ hq => ?_) (by simp),
    Pi.single_eq_same]
  exact Pi.single_eq_of_ne (hlam.ne hq).symm _

/-- A label with weight is over a corner with weight. -/
theorem exists_of_stairPoint_ne_zero {Z : Fin 3 → ℝ} {i : N} (h : stairPoint lam Z z i ≠ 0) :
    ∃ k l, lam (k, l) = i ∧ Z k ≠ 0 ∧ stair Z z (k, l) ≠ 0 := by
  by_contra! g
  refine h (stairPoint_eq_zero fun ⟨k, l⟩ hkl e => hkl ?_)
  exact g k l e fun hk => hkl (stair_eq_zero hk l)

/-- A corner with weight has a label with weight. -/
theorem exists_stair_ne_zero {Z : Fin 3 → ℝ} {k : Fin 3} (hk : Z k ≠ 0) (z : ℝ) :
    ∃ l, stair Z z (k, l) ≠ 0 := by
  by_contra! g
  exact hk ((congrFun (levelSums_stair Z z) k).symm.trans (Finset.sum_eq_zero fun l _ => g l))

/-- **One point from two triangles**, the sides of one exchanged by `ε`. -/
theorem stairPoint_congr [DecidableEq V] (hc : Injective c)
    (hsub : ∀ v, Y v ≠ 0 → v ∈ range c ∧ v ∈ range c')
    (hord : ∀ i i' j j', Y (c i) ≠ 0 → Y (c i') ≠ 0 → c i = c' j → c i' = c' j' → i < i' → j < j')
    (hc' : Injective c') (ε : Bool)
    (hlab : ∀ i j, c i = c' j → Y (c i) ≠ 0 → ∀ l, lam' (j, l) = lam (i, flipLevel ε l)) :
    stairPoint lam' (Y ∘ c') (sideSign (!ε) z) = stairPoint lam (Y ∘ c) z := by
  classical
  let r : Fin 3 → Fin 3 := fun i => if h : c i ∈ range c' then h.choose else i
  have hr : ∀ i, Y (c i) ≠ 0 → c' (r i) = c i := fun i hi => by
    simp only [r, dif_pos (hsub _ hi).2]
    exact (hsub _ hi).2.choose_spec
  have hmono : ∀ i k, (Y ∘ c) i ≠ 0 → (Y ∘ c) k ≠ 0 → i < k → r i < r k := fun i k hi hk =>
    hord i k _ _ hi hk (hr i hi).symm (hr k hk).symm
  have hY : Y ∘ c' = fun j => ∑ k, if r k = j then (Y ∘ c) k else 0 := funext fun j => by
    by_cases hj : Y (c' j) = 0
    · rw [comp_apply, hj, Finset.sum_eq_zero fun k _ => ?_]
      split_ifs with e
      · by_contra g
        exact g (by rw [comp_apply, ← hr k g, e, hj])
      · rfl
    · obtain ⟨k, hk⟩ := (hsub _ hj).1
      rw [Finset.sum_eq_single k (fun i _ hik => ?_) (by simp),
        if_pos (hc' ((hr k (hk.symm ▸ hj)).trans hk)), comp_apply, comp_apply, hk]
      split_ifs with e
      · by_contra g
        exact hik (hc (((hr i g).symm.trans (congrArg c' e)).trans hk.symm))
      · rfl
  have hflip : ∀ k l, stair (Y ∘ c') (sideSign (!ε) z) (k, l) =
      ∑ i, if r i = k then stair (Y ∘ c) z (i, flipLevel ε l) else 0 := fun k l => by
    rw [hY, stair_pushforward r hmono]
    exact Finset.sum_congr rfl fun i _ => by rw [stair_flip]
  have hswap : ∀ l : Level, flipLevel ε (flipLevel ε l) = l := fun l => by
    cases l <;> cases ε <;> simp [flipLevel]
  calc stairPoint lam' (Y ∘ c') (sideSign (!ε) z)
      = ∑ k, ∑ l, ∑ i, if r i = k then
          Pi.single (lam' (k, l)) (stair (Y ∘ c) z (i, flipLevel ε l)) else 0 := by
        rw [stairPoint, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [hflip]
        funext a
        rw [Finset.sum_apply]
        rcases eq_or_ne a (lam' (k, l)) with rfl | g
        · rw [Pi.single_eq_same]
          exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
        · rw [Pi.single_eq_of_ne g, Finset.sum_eq_zero fun i _ => ?_]
          split_ifs <;> simp [g]
    _ = ∑ i, ∑ l, Pi.single (lam' (r i, l)) (stair (Y ∘ c) z (i, flipLevel ε l)) := by
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    _ = stairPoint lam (Y ∘ c) z := by
        rw [stairPoint, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : Y (c i) = 0
        · simp [stair_eq_zero (Y := Y ∘ c) hi]
        rw [Finset.sum_congr rfl fun l _ => by rw [hlab i (r i) (hr i hi).symm hi l]]
        exact Fintype.sum_equiv (Involutive.toPerm _ hswap) _ _ fun l => rfl

variable [Fintype V] [DecidableEq V]

/-- The sum over the corners. -/
theorem sum_comp {σ : Finset V} (hY : Y ∈ weightsOn σ) (hc : Injective c) (hσ : ↑σ ⊆ range c) :
    ∑ i, (Y ∘ c) i = 1 := by
  rw [← hY.2.1, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image c))
    fun v _ hv => hY.2.2 v fun g => hv ?_, Finset.sum_image hc.injOn]
  · rfl
  · obtain ⟨i, rfl⟩ := hσ g
    exact Finset.mem_image_of_mem c (Finset.mem_univ i)

omit [Fintype V] [DecidableEq V] in
/-- **The weights are known from the point** where the labels separate the vertices. -/
theorem eq_of_stairPoint_eq (hlam : Injective lam) (hlam' : Injective lam') (hc : Injective c)
    (hc' : Injective c') (hY : ∀ v, Y v ≠ 0 → v ∈ range c)
    (hY' : ∀ v, Y' v ≠ 0 → v ∈ range c')
    (hsep : ∀ i j l l', Y (c i) ≠ 0 → Y' (c' j) ≠ 0 → lam (i, l) = lam' (j, l') → c i = c' j)
    (he : stairPoint lam (Y ∘ c) z = stairPoint lam' (Y' ∘ c') z') : Y = Y' := by
  -- the weight over a vertex is the sum over its labels
  have key : ∀ i j, Y (c i) ≠ 0 → c i = c' j → Y (c i) = Y' (c' j) := by
    intro i j hi hij
    rw [show Y (c i) = ∑ l, stair (Y ∘ c) z (i, l) from
        (congrFun (levelSums_stair (Y ∘ c) z) i).symm,
      show Y' (c' j) = ∑ l, stair (Y' ∘ c') z' (j, l) from
        (congrFun (levelSums_stair (Y' ∘ c') z') j).symm]
    refine Finset.sum_bij_ne_zero (fun l _ _ => ?_) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · exact if h : ∃ l', lam' (j, l') = lam (i, l) then h.choose else none
    all_goals
      have hval : ∀ l, stair (Y ∘ c) z (i, l) ≠ 0 → ∃ l', lam' (j, l') = lam (i, l) ∧
          stair (Y' ∘ c') z' (j, l') = stair (Y ∘ c) z (i, l) := fun l hl => by
        have h₁ := stairPoint_apply hlam (Y ∘ c) (i, l) (z := z)
        rw [he] at h₁
        obtain ⟨j', l', e, hj', -⟩ := exists_of_stairPoint_ne_zero (h₁ ▸ hl)
        obtain rfl : j' = j := hc' ((hsep i j' l l' hi hj' e.symm).symm.trans hij)
        rw [← e, stairPoint_apply hlam'] at h₁
        exact ⟨l', e, h₁⟩
    · intro l _ hl l₂ _ hl₂ e
      obtain ⟨m, hm, -⟩ := hval l hl
      obtain ⟨m₂, hm₂, -⟩ := hval l₂ hl₂
      simp only [dif_pos (⟨m, hm⟩ : ∃ l', lam' (j, l') = lam (i, l)),
        dif_pos (⟨m₂, hm₂⟩ : ∃ l', lam' (j, l') = lam (i, l₂))] at e
      have h₁ := (⟨m, hm⟩ : ∃ l', lam' (j, l') = lam (i, l)).choose_spec
      rw [e, (⟨m₂, hm₂⟩ : ∃ l', lam' (j, l') = lam (i, l₂)).choose_spec] at h₁
      exact (Prod.ext_iff.1 (hlam h₁)).2.symm
    · intro l' _ hl'
      have h₁ := stairPoint_apply hlam' (Y' ∘ c') (j, l') (z := z')
      rw [← he] at h₁
      obtain ⟨i', l, e, hi', hil⟩ := exists_of_stairPoint_ne_zero (h₁ ▸ hl')
      obtain rfl : i' = i := hc ((hsep i' j l l' hi'
        (fun g => hl' (stair_eq_zero g l')) e).trans hij.symm)
      refine ⟨l, Finset.mem_univ _, hil, ?_⟩
      simp only [dif_pos (⟨l', e.symm⟩ : ∃ l'', lam' (j, l'') = lam (i', l))]
      exact (Prod.ext_iff.1 (hlam'
        ((⟨l', e.symm⟩ : ∃ l'', lam' (j, l'') = lam (i', l)).choose_spec.trans e))).2
    · intro l _ hl
      obtain ⟨m, hm, hm'⟩ := hval l hl
      simp only [dif_pos (⟨m, hm⟩ : ∃ l', lam' (j, l') = lam (i, l))]
      rw [show (⟨m, hm⟩ : ∃ l', lam' (j, l') = lam (i, l)).choose = m from
        (Prod.ext_iff.1 (hlam' ((⟨m, hm⟩ : ∃ l', lam' (j, l') = lam (i, l)).choose_spec.trans
          hm.symm))).2, hm']
  have hex : ∀ v, Y v ≠ 0 → Y' v = Y v := fun v hv => by
    obtain ⟨i, rfl⟩ := hY v hv
    obtain ⟨l, hl⟩ := exists_stair_ne_zero (Z := Y ∘ c) hv z
    have h₁ := stairPoint_apply hlam (Y ∘ c) (i, l) (z := z)
    rw [he] at h₁
    obtain ⟨j, l', e, hj, -⟩ := exists_of_stairPoint_ne_zero (h₁ ▸ hl)
    have hij := hsep i j l l' hv hj e.symm
    rw [hij, ← key i j hv hij, hij]
  funext v
  by_cases hv : Y v = 0
  · by_contra g
    have hv' : Y' v ≠ 0 := fun e => g (hv.trans e.symm)
    obtain ⟨j, rfl⟩ := hY' v hv'
    obtain ⟨l', hl'⟩ := exists_stair_ne_zero (Z := Y' ∘ c') hv' z'
    have h₁ := stairPoint_apply hlam' (Y' ∘ c') (j, l') (z := z')
    rw [← he] at h₁
    obtain ⟨i, l, e, hi, -⟩ := exists_of_stairPoint_ne_zero (h₁ ▸ hl')
    exact hi (show Y (c i) = 0 by rw [hsep i j l l' hi hv' e, hv])
  · exact (hex v hv).symm

/-- **Then the level is known.** -/
theorem level_eq_of_stairPoint_eq {σ : Finset V} (hlam' : Injective lam') (hc : Injective c)
    (hc' : Injective c') (hY : Y ∈ weightsOn σ) (hσ : ↑σ ⊆ range c') (hz : |z| ≤ 1)
    (hz' : |z'| ≤ 1) (hsub : ∀ v, Y v ≠ 0 → v ∈ range c ∧ v ∈ range c')
    (hord : ∀ i i' j j', Y (c i) ≠ 0 → Y (c i') ≠ 0 → c i = c' j → c i' = c' j' → i < i' → j < j')
    (ε : Bool)
    (hlab : ∀ i j, c i = c' j → Y (c i) ≠ 0 → ∀ l, lam' (j, l) = lam (i, flipLevel ε l))
    (he : stairPoint lam (Y ∘ c) z = stairPoint lam' (Y ∘ c') z') :
    z' = sideSign (!ε) z := by
  rw [← stairPoint_congr hc hsub hord hc' ε hlab] at he
  have hst : stair (Y ∘ c') (sideSign (!ε) z) = stair (Y ∘ c') z' := funext fun p => by
    rw [← stairPoint_apply hlam' (Y ∘ c') p, he, stairPoint_apply hlam']
  have hsum := sum_comp hY hc' hσ
  have h := congrArg signedSum hst
  rw [signedSum_stair (Y := Y ∘ c') (fun k => hY.1 _)
      (by rw [hsum]; cases ε <;> simpa [sideSign] using hz),
    signedSum_stair (Y := Y ∘ c') (fun k => hY.1 _) (hsum.symm ▸ hz')] at h
  exact h.symm

end LowDimensionalTopology.Tower.Bundle
