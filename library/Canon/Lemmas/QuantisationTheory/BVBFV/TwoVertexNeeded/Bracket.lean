/-
Criteria for the classical master equation and for unimodularity.
-/
import Canon.FieldTheory.BVBFV.Interaction
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingSign

/-!
# Contractions with a common field

If, after any contraction of `∂V/∂A^i` with `∂V/∂B_i`, either the product of the coefficients is
zero or both monomials keep one and the same odd field, then the classical master equation holds:
the two places of this field exchange with opposite signs.  An interaction is unimodular if its
loops cancel in pairs.

## Main definitions

* `QuantisationTheory.BVBFV.loopTerm`: what two fields of a monomial give to the loop contraction.

## Main results

* `QuantisationTheory.BVBFV.sortingSign_comp_swap`: exchanging the keys of two odd factors.
* `QuantisationTheory.BVBFV.satisfiesCME_of_common_field`: the criterion for the master equation.
* `QuantisationTheory.BVBFV.isUnimodular_of_involution`: that for unimodularity.

This file contains lemmas and an auxiliary definition only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

/-- Exchanging the keys of two factors of odd degree reverses the sign of sorting. -/
theorem sortingSign_comp_swap {α ι : Type*} [LinearOrder α] [DecidableEq ι] (deg : ι → ℤ)
    {key : ι → α} (hkey : Function.Injective key) {L : List ι} (hL : L.Nodup) {x y : ι}
    (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) (hodd : Odd (deg x)) (hdeg : deg y = deg x) :
    sortingSign (keyed deg (key ∘ Equiv.swap x y) L) = -sortingSign (keyed deg key L) := by
  set R := (L.erase x).erase y
  have hR : L.Perm (x :: y :: R) :=
    (List.perm_cons_erase hx).trans
      ((List.perm_cons_erase ((List.mem_erase_of_ne hne.symm).2 hy)).cons x)
  have hnodup := hR.nodup_iff.1 hL
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup
  have hswap : Function.Injective (key ∘ Equiv.swap x y) := hkey.comp (Equiv.swap x y).injective
  have hperm := sortingSign_mul_sortingSign_perm deg hR (hL.map hkey) (hL.map hswap)
  have hrest : keyed deg (key ∘ Equiv.swap x y) R = keyed deg key R := by
    refine List.map_congr_left fun z hz => ?_
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne]
    · rintro rfl; exact hnodup.1.2 hz
    · rintro rfl; exact hnodup.2.1 hz
  have hfront := sortingSign_swap_adjacent (x := (deg x, key x)) (y := (deg x, key y)) []
    (keyed deg key R) (hkey.ne hne)
  simp only [List.nil_append] at hfront
  simp only [keyed, List.map_cons] at hperm hrest hfront ⊢
  rw [hrest, hdeg] at hperm
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hperm
  rw [hfront, Int.negOnePow_odd _ (hodd.mul hodd), neg_one_mul, neg_mul, Int.units_mul_self]
    at hperm
  have h := congrArg (fun u => sortingSign (keyed deg key L) * u) hperm
  simp only [keyed, ← mul_assoc, Int.units_mul_self, one_mul, mul_neg, mul_one] at h
  exact h

/-- The two coefficients of a product of two monomials, with least keys, come out with a sign
that depends only on the degrees. -/
theorem sortingSign_least_keys {α : Type*} [LinearOrder α] {ι : Type*} (d d' : ℤ) (deg : ι → ℤ)
    (key : ι → α) (L L' : List ι) :
    sortingSign (α := WithBot α) ((d, ⊥) :: keyed deg (fun z => (key z : WithBot α)) L ++
        (d', ⊥) :: keyed deg (fun z => (key z : WithBot α)) L') =
      ((L.map deg).sum * d').negOnePow * sortingSign (keyed deg key (L ++ L')) := by
  have hbot : ∀ (e : ℤ) (l : List (ℤ × WithBot α)), crossParity [(e, ⊥)] l = 0 := fun e l =>
    crossParity_eq_zero fun x hx y _ => by
      rw [List.mem_singleton.1 hx]; exact bot_le
  have hcoe : sortingSign (keyed deg key (L ++ L')) =
      sortingSign (keyed deg (fun z => (key z : WithBot α)) (L ++ L')) :=
    sortingSign_congr_key deg _ fun a _ b _ => WithBot.coe_lt_coe.symm
  have hcross : ∀ K : List ι, crossParity (keyed deg (fun z => (key z : WithBot α)) K)
      [(d', (⊥ : WithBot α))] = (K.map deg).sum * d' := fun K => by
    rw [crossParity_eq_mul fun x hx y hy => by
      rw [List.mem_singleton.1 hy]
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
      exact WithBot.bot_lt_coe _]
    simp [degreeTotal, Function.comp_def]
  set K : List ι → List (ℤ × WithBot α) := keyed deg fun z => (key z : WithBot α)
  have hsplit : crossParity (K L) ((d', ⊥) :: K L') =
      (L.map deg).sum * d' + crossParity (K L) (K L') := by
    rw [← hcross L]
    simp only [crossParity, ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
    simp only [List.filter_cons, List.filter_nil]
    split_ifs <;> simp [mul_add]
  rw [List.cons_append, sortingSign_cons, hbot, Int.negOnePow_zero, mul_one, sortingSign_append,
    sortingSign_cons, hbot, Int.negOnePow_zero, mul_one, hsplit, hcoe,
    show K (L ++ L') = K L ++ K L' from List.map_append,
    sortingSign_append, Int.negOnePow_add]
  ac_rfl

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {ι : Type} [Fintype ι] [DecidableEq ι] {V : Interaction n M ι}

/-- **The master equation holds** if every contraction leaves a common odd field in the two
monomials or multiplies coefficients with product zero. -/
theorem satisfiesCME_of_common_field
    (h : ∀ (i : ι) (s t : V.Monomial) (a : Fin (V.arity s)) (b : Fin (V.arity t)),
      V.field s a = Sum.inl i → V.field t b = Sum.inr i →
        (∀ (x : M) (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
          wedgeValue [V.coeffAt s x, V.coeffAt t x] v = 0) ∨
        ∃ p r, p ≠ a ∧ r ≠ b ∧ V.field t r = V.field s p ∧
          Odd (fieldDegree n (V.field s p))) :
    V.SatisfiesCME := by
  classical
  intro w x q v
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ =>
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases hab : V.field s a = Sum.inl i ∧ V.field t b = Sum.inr i
  swap
  · exact Finset.sum_eq_zero fun σ _ => if_neg fun hc => hab ⟨hc.1, hc.2.1⟩
  rcases h i s t a b hab.1 hab.2 with hzero | ⟨p, r, hp, hr, heq, hodd⟩
  · exact Finset.sum_eq_zero fun σ _ => by simp [hzero]
  set X : {p // p ≠ a} ⊕ {r // r ≠ b} := Sum.inl ⟨p, hp⟩
  set Y : {p // p ≠ a} ⊕ {r // r ≠ b} := Sum.inr ⟨r, hr⟩
  set f : {p // p ≠ a} ⊕ {r // r ≠ b} → ι ⊕ ι :=
    Sum.elim (fun p => V.field s p.1) (fun r => V.field t r.1)
  set L₁ : List ({p // p ≠ a} ⊕ {r // r ≠ b}) := (List.finRange (V.arity s)).filterMap fun p =>
    if h : p ≠ a then some (Sum.inl ⟨p, h⟩) else none
  set L₂ : List ({p // p ≠ a} ⊕ {r // r ≠ b}) := (List.finRange (V.arity t)).filterMap fun r =>
    if h : r ≠ b then some (Sum.inr ⟨r, h⟩) else none
  have hXY : X ≠ Y := Sum.inl_ne_inr
  have hswap : ∀ z, f (Equiv.swap X Y z) = f z := fun z => by
    rcases eq_or_ne z X with rfl | hX
    · simpa [f, X, Y] using heq
    rcases eq_or_ne z Y with rfl | hY
    · simpa [f, X, Y] using heq.symm
    · rw [Equiv.swap_apply_of_ne_of_ne hX hY]
  have hnodup : (L₁ ++ L₂).Nodup := by
    refine List.Nodup.append ((List.nodup_finRange _).filterMap ?_)
      ((List.nodup_finRange _).filterMap ?_) ?_
    · intro y y' z hz hz'
      simp only [Option.mem_def, dite_eq_iff, reduceCtorEq, exists_false, or_false,
        Option.some.injEq] at hz hz'
      obtain ⟨_, rfl⟩ := hz
      obtain ⟨_, e⟩ := hz'
      simpa using e.symm
    · intro y y' z hz hz'
      simp only [Option.mem_def, dite_eq_iff, reduceCtorEq, exists_false, or_false,
        Option.some.injEq] at hz hz'
      obtain ⟨_, rfl⟩ := hz
      obtain ⟨_, e⟩ := hz'
      simpa using e.symm
    · intro z hz hz'
      obtain ⟨_, -, h1⟩ := List.mem_filterMap.1 hz
      obtain ⟨_, -, h2⟩ := List.mem_filterMap.1 hz'
      split at h1 <;> split at h2 <;>
        simp only [Option.some.injEq, reduceCtorEq] at h1 h2
      exact Sum.inl_ne_inr (h1.trans h2.symm)
  have hX : X ∈ L₁ ++ L₂ := List.mem_append_left _
    (List.mem_filterMap.2 ⟨p, List.mem_finRange p, dif_pos hp⟩)
  have hY : Y ∈ L₁ ++ L₂ := List.mem_append_right _
    (List.mem_filterMap.2 ⟨r, List.mem_finRange r, dif_pos hr⟩)
  set S : (({p // p ≠ a} ⊕ {r // r ≠ b}) → Fin w.length) → ℤˣ := fun σ =>
    sortingSign (α := WithBot (Fin w.length))
      (((V.coeffDegree s : ℤ), ⊥) ::
        (List.finRange (V.arity s)).filterMap (fun p => if h : p ≠ a then
            some (fieldDegree n (V.field s p),
              ((σ (Sum.inl ⟨p, h⟩) : Fin w.length) : WithBot (Fin w.length))) else none) ++
        ((V.coeffDegree t : ℤ), ⊥) ::
        (List.finRange (V.arity t)).filterMap (fun p => if h : p ≠ b then
            some (fieldDegree n (V.field t p),
              ((σ (Sum.inr ⟨p, h⟩) : Fin w.length) : WithBot (Fin w.length))) else none))
  have hS : ∀ σ, S σ = ((L₁.map fun z => fieldDegree n (f z)).sum *
      (V.coeffDegree t : ℤ)).negOnePow *
        sortingSign (keyed (fun z => fieldDegree n (f z)) σ (L₁ ++ L₂)) := fun σ => by
    rw [← sortingSign_least_keys (V.coeffDegree s : ℤ)]
    simp only [S, L₁, L₂, keyed, List.map_filterMap]
    refine congrArg sortingSign (congrArg₂ (· ++ ·) (congrArg _ ?_) (congrArg _ ?_)) <;>
      refine List.filterMap_congr fun y _ => ?_ <;> split <;> rfl
  refine Finset.sum_involution (fun σ _ => σ ∘ Equiv.swap X Y) (fun σ _ => ?_) (fun σ _ hne => ?_)
    (fun σ _ => Finset.mem_univ _) fun σ _ => ?_
  · by_cases hc : Function.Bijective σ ∧ (∀ z, w.get (σ z) = f z)
    · have hc' : Function.Bijective (σ ∘ Equiv.swap X Y) ∧
          ∀ z, w.get ((σ ∘ Equiv.swap X Y) z) = f z :=
        ⟨hc.1.comp (Equiv.swap X Y).bijective, fun z => (hc.2 _).trans (hswap z)⟩
      rw [if_pos ⟨hab.1, hab.2, hc.1, fun p => hc.2 (Sum.inl p), fun p => hc.2 (Sum.inr p)⟩,
        if_pos ⟨hab.1, hab.2, hc'.1, fun p => hc'.2 (Sum.inl p), fun p => hc'.2 (Sum.inr p)⟩]
      have hneg : S (σ ∘ Equiv.swap X Y) = -S σ := by
        rw [hS, hS, sortingSign_comp_swap _ hc.1.1 hnodup hX hY hXY hodd
          (congrArg (fieldDegree n) heq), mul_neg]
      show ((_ * _ * S σ : ℤˣ) : ℤ) * _ + ((_ * _ * S (σ ∘ Equiv.swap X Y) : ℤˣ) : ℤ) * _ = (0 : ℝ)
      rw [hneg]
      simp
    · rw [if_neg fun h' => hc ⟨h'.2.2.1, Sum.rec h'.2.2.2.1 h'.2.2.2.2⟩,
        if_neg fun h' => hc ?_, add_zero]
      have e : σ = (σ ∘ Equiv.swap X Y) ∘ Equiv.swap X Y := funext fun z => by simp
      refine ⟨e ▸ h'.2.2.1.comp (Equiv.swap X Y).bijective, fun z => ?_⟩
      have hz := (Sum.rec h'.2.2.2.1 h'.2.2.2.2 :
        ∀ z, w.get ((σ ∘ Equiv.swap X Y) z) = f z) (Equiv.swap X Y z)
      simpa [hswap] using hz
  · intro hfix
    apply hne
    refine if_neg fun hc => hXY (hc.2.2.1.1 ?_)
    simpa using congrFun hfix Y
  · funext z
    simp

section Loop

variable (w : List (ι ⊕ ι)) {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1)))

/-- What the fields `a` and `b` of a monomial with the fields `f` and the coefficient `c` give to
the loop contraction. -/
def loopTerm {m : ℕ} (f : Fin m → ι ⊕ ι) (c : HomForm (EuclideanSpace ℝ (Fin (n + 1))))
    (a b : Fin m) : ℝ :=
  ∑ i : ι, ∑ σ : {p // p ≠ a ∧ p ≠ b} → Fin w.length,
    if f a = Sum.inl i ∧ f b = Sum.inr i ∧ Function.Bijective σ ∧ (∀ p, w.get (σ p) = f p.1) then
      ((sortingSign (α := WithBot (WithBot (WithBot (Fin w.length))))
          (((c.1 : ℤ), WithBot.some (WithBot.some ⊥)) ::
            (List.finRange m).map fun p => (fieldDegree n (f p),
              if h : p ≠ a ∧ p ≠ b then WithBot.some (WithBot.some (WithBot.some (σ ⟨p, h⟩)))
              else if p = a then ⊥ else WithBot.some ⊥)) : ℤˣ) : ℤ) * wedgeValue [c] v
    else 0

/-- Two monomials with the same fields off a loop and opposite coefficients cancel. -/
theorem loopTerm_add_eq_zero {m : ℕ} {f f' : Fin m → ι ⊕ ι}
    {c c' : HomForm (EuclideanSpace ℝ (Fin (n + 1)))} {a b : Fin m} {i i' : ι}
    (hf : f a = Sum.inl i ∧ f b = Sum.inr i) (hf' : f' a = Sum.inl i' ∧ f' b = Sum.inr i')
    (hfield : ∀ p, p ≠ a ∧ p ≠ b → f' p = f p) (hdeg : c'.1 = c.1)
    (hc : wedgeValue [c'] v = -wedgeValue [c] v) :
    loopTerm w v f c a b + loopTerm w v f' c' a b = 0 := by
  unfold loopTerm
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i', ← Finset.sum_add_distrib]
  · refine Finset.sum_eq_zero fun σ _ => ?_
    by_cases h : Function.Bijective σ ∧ ∀ p, w.get (σ p) = f p.1
    · rw [if_pos ⟨hf.1, hf.2, h⟩,
        if_pos ⟨hf'.1, hf'.2, h.1, fun p => (h.2 p).trans (hfield p.1 p.2).symm⟩, hdeg, hc]
      have hL : ((List.finRange m).map fun p =>
          (fieldDegree n (f' p), if h : p ≠ a ∧ p ≠ b then
            WithBot.some (WithBot.some (WithBot.some (σ ⟨p, h⟩)))
            else if p = a then ⊥ else WithBot.some ⊥)) =
          (List.finRange m).map fun p =>
          (fieldDegree n (f p), if h : p ≠ a ∧ p ≠ b then
            WithBot.some (WithBot.some (WithBot.some (σ ⟨p, h⟩)))
            else if p = a then ⊥ else WithBot.some ⊥) := by
        refine List.map_congr_left fun p _ => Prod.ext ?_ rfl
        show fieldDegree n (f' p) = fieldDegree n (f p)
        by_cases hp : p ≠ a ∧ p ≠ b
        · rw [hfield p hp]
        · rcases (Classical.not_and_iff_not_or_not.1 hp) with h | h <;> rw [not_not.1 h]
          · rw [hf.1, hf'.1]; rfl
          · rw [hf.2, hf'.2]; rfl
      rw [hL, mul_neg, add_neg_cancel]
    · rw [if_neg fun h' => h ⟨h'.2.2.1, h'.2.2.2⟩,
        if_neg fun h' => h ⟨h'.2.2.1, fun p => (h'.2.2.2 p).trans (hfield p.1 p.2)⟩, add_zero]
  all_goals first
    | exact fun h => absurd (Finset.mem_univ _) h
    | (intro j _ hj
       refine Finset.sum_eq_zero fun σ _ => if_neg fun h => ?_
       first
         | exact hj (Sum.inl_injective (h.1.symm.trans hf.1))
         | exact hj (Sum.inl_injective (h.1.symm.trans hf'.1)))

/-- **An interaction is unimodular** if an involution of the pairs of places in its monomials moves
each loop to one that cancels it. -/
theorem isUnimodular_of_involution
    (g : (Σ t : V.Monomial, Fin (V.arity t) × Fin (V.arity t)) →
      Σ t : V.Monomial, Fin (V.arity t) × Fin (V.arity t)) (hg : ∀ p, g (g p) = p)
    (h : ∀ p i, V.field p.1 p.2.1 = Sum.inl i → V.field p.1 p.2.2 = Sum.inr i → g p ≠ p ∧
      ∀ (w : List (ι ⊕ ι)) (x : M) {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        loopTerm w v (V.field p.1) (V.coeffAt p.1 x) p.2.1 p.2.2 +
          loopTerm w v (V.field (g p).1) (V.coeffAt (g p).1 x) (g p).2.1 (g p).2.2 = 0) :
    V.IsUnimodular := by
  intro w x q v
  let F : (Σ t : V.Monomial, Fin (V.arity t) × Fin (V.arity t)) → ℝ := fun p =>
    loopTerm w v (V.field p.1) (V.coeffAt p.1 x) p.2.1 p.2.2
  have hloop : ∀ p, F p ≠ 0 → ∃ i, V.field p.1 p.2.1 = Sum.inl i ∧ V.field p.1 p.2.2 = Sum.inr i :=
    fun p hp => by
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
      by_contra hne
      exact hσ (if_neg fun h' => hne ⟨i, h'.1, h'.2.1⟩)
  have hsum : V.loopCoefficient w x v = ∑ p, F p := by
    rw [Fintype.sum_sigma, Interaction.loopCoefficient, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Finset.sum_comm
  rw [hsum]
  refine Finset.sum_involution (fun p _ => g p) (fun p _ => ?_) (fun p _ hp => ?_)
    (fun _ _ => Finset.mem_univ _) fun p _ => hg p
  · by_cases hp : F p = 0
    · by_cases hp' : F (g p) = 0
      · rw [hp, hp', add_zero]
      · obtain ⟨i, ha, hb⟩ := hloop _ hp'
        have e := (h _ i ha hb).2 w x v
        rw [hg] at e
        exact (add_comm _ _).trans e
    · obtain ⟨i, ha, hb⟩ := hloop p hp
      exact (h p i ha hb).2 w x v
  · obtain ⟨i, ha, hb⟩ := hloop p hp
    exact (h p i ha hb).1

end Loop

end QuantisationTheory.BVBFV

end
