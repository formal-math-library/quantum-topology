/-
Pull-backs of forms which jump along coordinate strata by maps that meet them flatly.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.FlatPullback

/-!
# Pull-back across strata

A form on `X × (ι → ℝ)` is split by inclusion and exclusion into one part for each set `S` of
heights, read with all of them positive after a choice of signs, which is zero on tangential
vectors when one of them vanishes.  When these parts are smooth and grow moderately, the pull-back
by a map whose heights are differences of flat functions with product zero is smooth.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.strataPart`: the part of a set with signs.
* `QuantisationTheory.BVBFV.SeamRegularisation.IsStrataRegular`: the conditions.
* `QuantisationTheory.BVBFV.SeamRegularisation.strataPullback`: the pull-back.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.contDiffOn_strataPullback`: it is smooth.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
open scoped ContDiff Topology

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {p : ℕ}

/-- The pull-back of a form by a linear map. -/
def linearPullback {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] (L : A →L[ℝ] B) (F : B → B [⋀^Fin p]→L[ℝ] ℝ) (z : A) :
    A [⋀^Fin p]→L[ℝ] ℝ :=
  (F (L z)).compContinuousLinearMap L

/-- The projection which keeps the heights in `S`. -/
def keepHeights (S : Finset ι) : X × (ι → ℝ) →L[ℝ] X × (ι → ℝ) :=
  (ContinuousLinearMap.id ℝ X).prodMap
    (ContinuousLinearMap.pi fun i => if i ∈ S then ContinuousLinearMap.proj i else 0)

/-- The inclusion of the heights in `S`, with signs. -/
def signedHeights (S : Finset ι) (c : S → Bool) : X × (S → ℝ) →L[ℝ] X × (ι → ℝ) :=
  (ContinuousLinearMap.id ℝ X).prodMap (ContinuousLinearMap.pi fun i =>
    if h : i ∈ S then (if c ⟨i, h⟩ then (1 : ℝ) else -1) • ContinuousLinearMap.proj ⟨i, h⟩ else 0)

/-- The alternating sum over the subsets of `S`. -/
def stratumSum (S : Finset ι) (F : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ)
    (z : X × (ι → ℝ)) : (X × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S \ T).card • linearPullback (keepHeights T) F z

/-- The part of `S` with the signs `c`. -/
def strataPart (S : Finset ι) (c : S → Bool)
    (F : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ) :
    X × (S → ℝ) → (X × (S → ℝ)) [⋀^Fin p]→L[ℝ] ℝ :=
  linearPullback (signedHeights S c) (stratumSum S F)

/-- The conditions on a form along the strata: each part is smooth and of moderate growth. -/
structure IsStrataRegular {κ : Type*} (b : Basis κ ℝ X) (U : Set X)
    (F : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ) : Prop where
  isOpen : IsOpen U
  contDiffOn : ∀ (S : Finset ι) (c : S → Bool),
    ContDiffOn ℝ ∞ (strataPart S c F) (U ×ˢ univ.pi fun _ => Ioi 0)
  order : ∀ (S : Finset ι) (c : S → Bool) (w : Fin p → κ ⊕ S) (r : ℕ), ∃ k : S → ℝ,
    (∀ i, k i < normalCount w i) ∧
      HasOrder U r k fun z => strataPart S c F z fun s => heightVector b (w s)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → X} {gp gm : ι → E → ℝ}

/-- The pull-back by the map with the differences as heights. -/
def strataPullback (F : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ) (φ : E → X)
    (gp gm : ι → E → ℝ) (y : E) : E [⋀^Fin p]→L[ℝ] ℝ :=
  (F (φ y, fun i => gp i y - gm i y)).compContinuousLinearMap
    ((fderiv ℝ φ y).prod (ContinuousLinearMap.pi fun i => fderiv ℝ (gp i - gm i) y))

omit [Fintype ι] in
theorem keepHeights_apply (S : Finset ι) (z : X × (ι → ℝ)) :
    keepHeights S z = (z.1, fun i => if i ∈ S then z.2 i else 0) := by
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases h : i ∈ S <;> simp [keepHeights, h]

omit [Fintype ι] in
theorem keepHeights_keepHeights {S T : Finset ι} (h : T ⊆ S) (z : X × (ι → ℝ)) :
    keepHeights T (keepHeights S z) = keepHeights T z := by
  simp only [keepHeights_apply]
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases hi : i ∈ T <;> simp [hi, @h i]

omit [Fintype ι] in
theorem signedHeights_apply (S : Finset ι) (c : S → Bool) (z : X × (S → ℝ)) :
    signedHeights S c z = (z.1, fun i =>
      if h : i ∈ S then (if c ⟨i, h⟩ then (1 : ℝ) else -1) * z.2 ⟨i, h⟩ else 0) := by
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases h : i ∈ S
  · by_cases hc : c ⟨i, h⟩ <;> simp [signedHeights, h, hc]
  · simp [signedHeights, h]

/-- An alternating sum over the subsets of each subset of `s` leaves the term of `s`. -/
theorem sum_powerset_alternating {α : Type*} [AddCommGroup α] [Module ℝ α] (s : Finset ι)
    (a : Finset ι → α) :
    ∑ S ∈ s.powerset, ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S \ T).card • a T = a s := by
  classical
  rw [Finset.sum_comm' (t' := s.powerset) (s' := fun T => s.powerset.filter fun S => T ⊆ S)
    (fun S T => by
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.2.trans h.1⟩, fun h => ⟨h.1.1, h.1.2⟩⟩)]
  simp only [← Finset.sum_smul]
  have key : ∀ T ∈ s.powerset, (∑ S ∈ s.powerset.filter fun S => T ⊆ S,
      (-1 : ℝ) ^ (S \ T).card) = if T = s then 1 else 0 := fun T hT => by
    rw [Finset.mem_powerset] at hT
    rw [Finset.sum_nbij' (t := (s \ T).powerset) (g := fun R => (-1 : ℝ) ^ R.card)
      (fun S => S \ T) (fun R => R ∪ T)
      (fun S hS => by
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
        exact Finset.sdiff_subset_sdiff hS.1 le_rfl)
      (fun R hR => by
        simp only [Finset.mem_filter, Finset.mem_powerset] at hR ⊢
        exact ⟨Finset.union_subset (hR.trans Finset.sdiff_subset) hT,
          Finset.subset_union_right⟩)
      (fun S hS => Finset.sdiff_union_of_subset (Finset.mem_filter.1 hS).2)
      (fun R hR => by
        simp only [Finset.mem_powerset] at hR
        exact Finset.union_sdiff_cancel_right (Finset.disjoint_sdiff.symm.mono_left hR))
      (fun S _ => rfl)]
    have h := Finset.sum_powerset_neg_one_pow_card (x := s \ T)
    rw [show (∑ R ∈ (s \ T).powerset, (-1 : ℝ) ^ R.card) =
      ((∑ R ∈ (s \ T).powerset, (-1 : ℤ) ^ R.card : ℤ) : ℝ) by push_cast; rfl, h]
    by_cases heq : T = s
    · subst heq
      simp
    · rw [if_neg heq, if_neg]
      · norm_num
      · exact fun h0 => heq (Finset.Subset.antisymm hT (Finset.sdiff_eq_empty_iff_subset.1 h0))
  rw [Finset.sum_congr rfl fun T hT => by rw [key T hT]]
  simp

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] {U : Set X} {V : Set E}
  {F : X × (ι → ℝ) → (X × (ι → ℝ)) [⋀^Fin p]→L[ℝ] ℝ}

open scoped Classical in
/-- **Pull-back across strata is smooth.** -/
theorem contDiffOn_strataPullback {κ : Type*} [Fintype κ] (b : Basis κ ℝ X)
    (hF : IsStrataRegular b U F) (hV : IsOpen V) (hgp : ∀ i, IsFlat V (gp i))
    (hgm : ∀ i, IsFlat V (gm i)) (hzero : ∀ i, ∀ y ∈ V, gp i y = 0 ∨ gm i y = 0)
    (hφ : ContDiffOn ℝ ∞ φ V) (hmap : MapsTo φ V U) :
    ContDiffOn ℝ ∞ (strataPullback F φ gp gm) V := by
  set g : (S : Finset ι) → (S → Bool) → S → E → ℝ :=
    fun _ c j => if c j then gp j else gm j
  have hg : ∀ S c j, IsFlat V (g S c j) := fun S c j => by
    by_cases h : c j <;> simp only [g, h] <;> first | exact hgp _ | exact hgm _
  refine (ContDiffOn.sum (s := (Finset.univ : Finset ι).powerset) fun S _ =>
    ContDiffOn.sum (s := (Finset.univ : Finset (S → Bool))) fun c _ =>
      contDiffOn_flatPullback b hF.isOpen hV (hg S c) hφ hmap (hF.contDiffOn S c)
        (hF.order S c)).congr fun y hy => ?_
  have hzd : ∀ {f : E → ℝ}, IsFlat V f → f y = 0 → fderiv ℝ f y = 0 := fun hf h0 =>
    IsLocalMin.fderiv_eq_zero (eventually_of_mem (hV.mem_nhds hy) fun z hz =>
      h0.symm ▸ hf.2.1 z hz)
  have hd : ∀ i, fderiv ℝ (gp i - gm i) y = fderiv ℝ (gp i) y - fderiv ℝ (gm i) y := fun i =>
    fderiv_sub (((hgp i).1.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp))
      (((hgm i).1.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp))
  set z : X × (ι → ℝ) := (φ y, fun i => gp i y - gm i y) with hz
  set L : E →L[ℝ] X × (ι → ℝ) :=
    (fderiv ℝ φ y).prod (ContinuousLinearMap.pi fun i => fderiv ℝ (gp i - gm i) y) with hL
  set a : Finset ι → E [⋀^Fin p]→L[ℝ] ℝ := fun T =>
    (linearPullback (keepHeights T) F z).compContinuousLinearMap L
  have hgoal : strataPullback F φ gp gm y = a Finset.univ := by
    have hid : (keepHeights (Finset.univ : Finset ι) : X × (ι → ℝ) →L[ℝ] X × (ι → ℝ)) =
        ContinuousLinearMap.id ℝ _ := ContinuousLinearMap.ext fun w => by
      simp [keepHeights_apply]
    simp only [a, linearPullback, hid]
    rfl
  rw [hgoal, ← sum_powerset_alternating Finset.univ a]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hstep : (∑ T ∈ S.powerset, (-1 : ℝ) ^ (S \ T).card • a T) =
      (stratumSum S F z).compContinuousLinearMap L := by
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp [stratumSum, a]
  rw [hstep]
  by_cases hnz : ∀ j : S, gp j y - gm j y ≠ 0
  · -- one choice of signs is left
    set c₀ : S → Bool := fun j => decide (0 < gp j y)
    have hpos : ∀ j : S, g S c₀ j y = |gp j y - gm j y| ∧ 0 < g S c₀ j y := fun j => by
      have h1 := (hgp j).2.1 y hy
      have h2 := (hgm j).2.1 y hy
      by_cases h : 0 < gp j y
      · have : gm (j : ι) y = 0 := (hzero j y hy).resolve_left h.ne'
        simp [g, c₀, h, this, abs_of_pos h]
      · have h0 : gp (j : ι) y = 0 := le_antisymm (not_lt.1 h) h1
        have : 0 < gm (j : ι) y := h2.lt_of_ne fun e => hnz j (by rw [h0, ← e, sub_zero])
        simp [g, c₀, h0, this, abs_of_pos this]
    rw [Finset.sum_eq_single c₀ (fun c _ hc => ?_) (fun h => absurd (Finset.mem_univ _) h)]
    · rw [flatPullback, if_pos fun j => (hpos j).2]
      have hval : ∀ j : S, (if c₀ j then (1 : ℝ) else -1) * g S c₀ j y = gp j y - gm j y ∧
          (if c₀ j then (1 : ℝ) else -1) • fderiv ℝ (g S c₀ j) y = fderiv ℝ (gp j - gm j) y :=
        fun j => by
        by_cases h : 0 < gp j y
        · have h0 : gm (j : ι) y = 0 := (hzero j y hy).resolve_left h.ne'
          simp [g, c₀, h, h0, hd, hzd (hgm _) h0]
        · have h0 : gp (j : ι) y = 0 := le_antisymm (not_lt.1 h) ((hgp j).2.1 y hy)
          simp [g, c₀, h0, hd, hzd (hgp _) h0]
      have hpt : signedHeights S c₀ (φ y, fun j => g S c₀ j y) = keepHeights S z := by
        rw [signedHeights_apply, keepHeights_apply]
        refine Prod.ext rfl (funext fun i => ?_)
        by_cases hi : i ∈ S
        · simp only [hi, dif_pos, if_true, z]
          exact (hval ⟨i, hi⟩).1
        · simp [hi]
      refine ContinuousAlternatingMap.ext fun v => ?_
      simp only [strataPart, linearPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply]
      rw [hpt]
      have hvec : (⇑(signedHeights S c₀) ∘ ⇑((fderiv ℝ φ y).prod
          (ContinuousLinearMap.pi fun j => fderiv ℝ (g S c₀ j) y)) ∘ v) =
          ⇑(keepHeights S) ∘ ⇑L ∘ v := funext fun s => by
        simp only [Function.comp_apply, signedHeights_apply, keepHeights_apply, hL]
        refine Prod.ext rfl (funext fun i => ?_)
        by_cases hi : i ∈ S
        · have hv2 := congrArg (fun M : E →L[ℝ] ℝ => M (v s)) (hval ⟨i, hi⟩).2
          by_cases hc : c₀ ⟨i, hi⟩ <;> simpa [hi, hc] using hv2
        · simp [hi]
      simp only [stratumSum, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
        linearPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hTS := Finset.mem_powerset.1 hT
      rw [keepHeights_keepHeights hTS]
      refine congrArg _ (congrArg (F (keepHeights T z)) (funext fun s => ?_))
      have := congrFun hvec s
      simp only [Function.comp_apply] at this ⊢
      rw [this, keepHeights_keepHeights hTS]
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
      rw [flatPullback, if_neg fun h => ?_]
      have hh := h j
      have h1 := (hgp j).2.1 y hy
      by_cases hp : 0 < gp (j : ι) y
      · have h0 : gm (j : ι) y = 0 := (hzero j y hy).resolve_left hp.ne'
        simp [c₀, hp] at hj
        simp [g, hj, h0] at hh
      · simp [c₀, hp] at hj
        simp [g, hj, le_antisymm (not_lt.1 hp) h1] at hh
  · -- a height vanishes and the terms cancel in pairs
    obtain ⟨j, hj⟩ := not_forall_not.1 hnz
    rw [Finset.sum_eq_zero fun c _ => ?_]
    · refine ContinuousAlternatingMap.ext fun v => ?_
      simp only [stratumSum, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, linearPullback]
      change _ = (0 : ℝ)
      have hjz : gp (j : ι) y = 0 ∧ gm (j : ι) y = 0 := by
        rcases hzero j y hy with h | h <;> constructor <;> linarith
      have hdj : fderiv ℝ (gp (j : ι) - gm (j : ι)) y = 0 := by
        rw [hd, hzd (hgp _) hjz.1, hzd (hgm _) hjz.2, sub_zero]
      have hins : ∀ T : Finset ι, keepHeights (insert (j : ι) T) z = keepHeights T z ∧
          ∀ w, keepHeights (insert (j : ι) T) (L w) = keepHeights T (L w) := fun T => by
        simp only [keepHeights_apply]
        refine ⟨Prod.ext rfl (funext fun i => ?_), fun w => Prod.ext rfl (funext fun i => ?_)⟩
        · by_cases hi : i = (j : ι)
          · subst hi
            simp [z, hjz.1, hjz.2]
          · simp [hi]
        · by_cases hi : i = (j : ι)
          · subst hi
            simp [hL, hdj]
          · simp [hi]
      refine Finset.sum_involution (fun (T : Finset ι) _ => if (j : ι) ∈ T then T.erase (j : ι) else insert (j : ι) T)
        (fun T hT => ?_) (fun T _ _ => ?_) (fun T hT => ?_) (fun T _ => ?_)
      · have hsub := Finset.mem_powerset.1 hT
        by_cases hjT : (j : ι) ∈ T
        · rw [if_pos hjT]
          have hi := hins (T.erase (j : ι))
          rw [Finset.insert_erase hjT] at hi
          rw [Finset.sdiff_erase (hsub hjT), Finset.card_insert_of_notMem (by simp [hjT]),
            pow_succ, hi.1, show (⇑(keepHeights T) ∘ ⇑L ∘ v) =
              ⇑(keepHeights (T.erase (j : ι))) ∘ ⇑L ∘ v from funext fun s => hi.2 (v s)]
          simp
        · rw [if_neg hjT]
          have hi := hins T
          have hmem : (j : ι) ∈ S \ T := Finset.mem_sdiff.2 ⟨j.2, hjT⟩
          have hcard : (S \ T).card = (S \ insert (j : ι) T).card + 1 := by
            rw [Finset.sdiff_insert, Finset.card_erase_add_one hmem]
          rw [hcard, pow_succ, hi.1, show (⇑(keepHeights (insert (j : ι) T)) ∘ ⇑L ∘ v) =
              ⇑(keepHeights T) ∘ ⇑L ∘ v from funext fun s => hi.2 (v s)]
          simp
      · by_cases hjT : (j : ι) ∈ T
        · rw [if_pos hjT]
          exact fun h => Finset.notMem_erase (j : ι) T (h.symm ▸ hjT)
        · rw [if_neg hjT]
          exact fun h => hjT (h ▸ Finset.mem_insert_self _ _)
      · have hsub := Finset.mem_powerset.1 hT
        by_cases hjT : (j : ι) ∈ T
        · rw [if_pos hjT]
          exact Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hsub)
        · rw [if_neg hjT]
          exact Finset.mem_powerset.2 (Finset.insert_subset j.2 hsub)
      · by_cases hjT : (j : ι) ∈ T <;> simp [hjT]
    · rw [flatPullback, if_neg fun h => ?_]
      have hh := h j
      rcases hzero j y hy with h0 | h0 <;> by_cases hc : c j <;> simp [g, hc, h0] at hh <;>
        linarith

end QuantisationTheory.BVBFV.SeamRegularisation
