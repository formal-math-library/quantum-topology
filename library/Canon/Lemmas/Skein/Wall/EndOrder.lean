/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.TangleStates
import Canon.Lemmas.Skein.Wall.Steps
import Canon.Lemmas.Skein.Wall.ThinEnds

/-!
# The ends of a tangle along a family of germs

The bands with ends of a boundary tangle (`Skein.IsTangleParam`) meet the boundary in their
ends, vertical segments whose heights are pairwise disjoint over each connected component of the
end locus.  Two parametrisations of one tangle have the same ends.  Along a family of germs of
tangles the end points of the cores stay over one component of the end locus with pairwise
distinct heights, so their order by height is constant.  Hence, if a family of germs starts at a
parametrisation of a tangle and ends at another parametrisation of the same tangle with other
parameters, every end point of a core comes back to its own end of the tangle.

The ends themselves (`Skein.endSegment`) and their first properties are those of
`Canon/Lemmas/Skein/TangleEnds.lean` and `Canon/Lemmas/Skein/TangleStates.lean`.

## Main results

* `Skein.IsTangleParam.exists_endSegment_subset`: every end of a parametrisation of a tangle is
  contained in an end of any other parametrisation of the same tangle.
* `Skein.IsTangleParam.snd_lt_snd_of_mem_endSegment`: two different ends over one component of
  the end locus are ordered by height.
* `Skein.KRel.IsTangleGermFamily.snd_end_lt_of_lt`: along a family of germs of tangles the order
  by height of two ends over one component of the end locus is constant.
* `Skein.KRel.IsTangleGermFamily.exists_end_eq_of_isReparam`: every end comes back to its own
  end of the tangle.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-! ### Two general facts -/

/-- A preconnected set covered by finitely many pairwise disjoint closed sets lies in the one
which contains a given point of it. -/
theorem subset_of_isPreconnected_of_subset_iUnion {α ι : Type*} [TopologicalSpace α] [Finite ι]
    {F : ι → Set α} (hF : ∀ i, IsClosed (F i)) (hdisj : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    {C : Set α} (hC : IsPreconnected C) (hsub : C ⊆ ⋃ i, F i) {i : ι} {x : α} (hx : x ∈ C)
    (hxi : x ∈ F i) : C ⊆ F i := by
  have hv : IsClosed (⋃ j : {j : ι // j ≠ i}, F j) := isClosed_iUnion_of_finite fun j => hF j
  have hcov : C ⊆ F i ∪ ⋃ j : {j : ι // j ≠ i}, F j := by
    intro y hy
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hsub hy)
    by_cases hki : k = i
    · exact Or.inl (hki ▸ hk)
    · exact Or.inr (mem_iUnion.2 ⟨⟨k, hki⟩, hk⟩)
  have hempty : C ∩ (F i ∩ ⋃ j : {j : ι // j ≠ i}, F j) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro y ⟨-, hyi, hyj⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hyj
    exact disjoint_left.1 (hdisj i j j.2.symm) hyi hj
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hC _ _ (hF i) hv hcov hempty with h | h
  · exact h
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (h hx)
    exact (disjoint_left.1 (hdisj i j j.2.symm) hxi hj).elim

/-- A smooth change of the parameter of `[0, 1]` with nowhere vanishing derivative which maps
`[0, 1]` onto itself fixes the two end points or exchanges them. -/
theorem eq_zero_one_or_of_image_Icc_eq {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hd : ∀ t, deriv κ t ≠ 0) (himg : κ '' Icc 0 1 = Icc 0 1) :
    (κ 0 = 0 ∧ κ 1 = 1) ∨ (κ 0 = 1 ∧ κ 1 = 0) := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hinj : InjOn κ (Icc 0 1) := by
    intro x _ y _ hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨z, -, hz⟩ := exists_deriv_eq_zero hlt hκ.continuous.continuousOn hxy
      exact hd z hz
    · obtain ⟨z, -, hz⟩ := exists_deriv_eq_zero hlt hκ.continuous.continuousOn hxy.symm
      exact hd z hz
  have h0 : κ 0 ∈ Icc (0 : ℝ) 1 := by
    rw [← himg]
    exact mem_image_of_mem κ hz
  have h1 : κ 1 ∈ Icc (0 : ℝ) 1 := by
    rw [← himg]
    exact mem_image_of_mem κ ho
  obtain ⟨t₀, ht₀, e₀⟩ : (0 : ℝ) ∈ κ '' Icc 0 1 := by
    rw [himg]
    exact hz
  obtain ⟨t₁, ht₁, e₁⟩ : (1 : ℝ) ∈ κ '' Icc 0 1 := by
    rw [himg]
    exact ho
  rcases hκ.continuous.continuousOn.strictMonoOn_of_injOn_Icc' zero_le_one hinj with hm | hm
  · exact Or.inl ⟨le_antisymm ((hm.monotoneOn hz ht₀ ht₀.1).trans_eq e₀) h0.1,
      le_antisymm h1.2 (e₁.symm.le.trans (hm.monotoneOn ht₁ ho ht₁.2))⟩
  · exact Or.inr ⟨le_antisymm h0.2 (e₁.symm.le.trans (hm.antitoneOn hz ht₁ ht₁.1)),
      le_antisymm ((hm.antitoneOn ht₀ ho ht₀.2).trans_eq e₀) h1.1⟩

end Skein.KRel

namespace Skein

open KRel

/-! ### The ends of bands with ends -/

/-- The first end has the parameter `0`. -/
@[simp]
theorem endParam_false : endParam false = 0 :=
  rfl

/-- The second end has the parameter `1`. -/
@[simp]
theorem endParam_true : endParam true = 1 :=
  rfl

/-- The parameter of an end lies in `[0, 1]`. -/
theorem endParam_mem_Icc (b : Bool) : endParam b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

/-- A band with ends is continuous along each of its ends. -/
theorem IsTangleParam.continuousOn_end (h : IsTangleParam I X c a) (e : Fin m × Bool) :
    ContinuousOn (fun s => a e.1 (endParam e.2, s)) (Icc (-1 : ℝ) 1) :=
  (h.1.2.1 e.1).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hs => endParam_mem_bandRect e.2 hs

/-- The ends of a boundary tangle are closed sets. -/
theorem IsTangleParam.isClosed_endSegment [T2Space S] (h : IsTangleParam I X c a)
    (e : Fin m × Bool) : IsClosed (endSegment a e) :=
  (isCompact_Icc.image_of_continuousOn (h.continuousOn_end e)).isClosed

omit [TopologicalSpace S] in
/-- The middle of an end lies on the end. -/
theorem mem_endSegment_zero (a : Fin m → ℝ × ℝ → S × ℝ) (e : Fin m × Bool) :
    a e.1 (endParam e.2, 0) ∈ endSegment a e :=
  ⟨0, ⟨by norm_num, zero_le_one⟩, rfl⟩

/-- **Two parametrisations of one tangle have the same ends.**  Every end of a parametrisation
of a boundary tangle is contained in an end of any other parametrisation of the same tangle. -/
theorem IsTangleParam.exists_endSegment_subset [T2Space S] (h : IsTangleParam I X c a)
    (h' : IsTangleParam I X c' a') (hset : bandSystemSet c a = bandSystemSet c' a')
    (e' : Fin m' × Bool) : ∃ e, endSegment a' e' ⊆ endSegment a e := by
  have hsub : endSegment a' e' ⊆ ⋃ e, endSegment a e := fun p hp =>
    mem_iUnion.2 (h.exists_mem_endSegment (hset ▸ (h'.endSegment_subset e' hp).1)
      (h'.endSegment_subset e' hp).2)
  obtain ⟨e, he⟩ := mem_iUnion.1 (hsub (mem_endSegment_zero a' e'))
  exact ⟨e, subset_of_isPreconnected_of_subset_iUnion h.isClosed_endSegment
    (fun e₁ e₂ hne => disjoint_left.2 fun p hp hp' => hne (h.eq_of_mem_endSegment hp hp'))
    (h'.isPreconnected_endSegment e') hsub (mem_endSegment_zero a' e') he⟩

/-- Two ends of a parametrisation of a boundary tangle which are contained in one end of another
parametrisation of the same tangle are the same end. -/
theorem IsTangleParam.eq_of_endSegment_subset [T2Space S] (h : IsTangleParam I X c a)
    (h' : IsTangleParam I X c' a') (hset : bandSystemSet c a = bandSystemSet c' a')
    {e : Fin m × Bool} {e₁ e₂ : Fin m' × Bool} (h₁ : endSegment a' e₁ ⊆ endSegment a e)
    (h₂ : endSegment a' e₂ ⊆ endSegment a e) : e₁ = e₂ := by
  obtain ⟨e₃, h₃⟩ := h'.exists_endSegment_subset h hset.symm e
  have key : ∀ e₀, endSegment a' e₀ ⊆ endSegment a e → e₀ = e₃ := fun e₀ h₀ =>
    h'.eq_of_mem_endSegment (mem_endSegment_zero a' e₀) (h₃ (h₀ (mem_endSegment_zero a' e₀)))
  rw [key e₁ h₁, key e₂ h₂]

/-- **Ends over one component are ordered by height.**  If a point of an end of a boundary
tangle is lower than a point of another end over the same connected component of the end locus,
every point of the first end is lower than every point of the second. -/
theorem IsTangleParam.snd_lt_snd_of_mem_endSegment (h : IsTangleParam I X c a)
    {e e' : Fin m × Bool} (hne : e ≠ e') {p q p' q' : S × ℝ} (hp : p ∈ endSegment a e)
    (hq : q ∈ endSegment a e) (hp' : p' ∈ endSegment a e') (hq' : q' ∈ endSegment a e')
    (hcomp : connectedComponentIn X p.1 = connectedComponentIn X p'.1) (hlt : p.2 < p'.2) :
    q.2 < q'.2 := by
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨s₁, hs₁, rfl⟩ := hp
  obtain ⟨s₂, hs₂, rfl⟩ := hq
  obtain ⟨s₁', hs₁', rfl⟩ := hp'
  obtain ⟨s₂', hs₂', rfl⟩ := hq'
  -- the difference of the heights along the segments from the first pair to the second
  set γ : ℝ → ℝ := fun l => s₁ + l * (s₂ - s₁) with hγ
  set γ' : ℝ → ℝ := fun l => s₁' + l * (s₂' - s₁') with hγ'
  have hmem : ∀ {x y : ℝ}, x ∈ Icc (-1 : ℝ) 1 → y ∈ Icc (-1 : ℝ) 1 → ∀ l ∈ Icc (0 : ℝ) 1,
      x + l * (y - x) ∈ Icc (-1 : ℝ) 1 := by
    intro x y hx hy l hl
    constructor
    · nlinarith [hx.1, hy.1, hl.1, hl.2]
    · nlinarith [hx.2, hy.2, hl.1, hl.2]
  set g : ℝ → ℝ := fun l => (a e.1 (endParam e.2, γ l)).2 - (a e'.1 (endParam e'.2, γ' l)).2
    with hg
  have hgc : ContinuousOn g (Icc 0 1) := by
    refine ContinuousOn.sub ?_ ?_
    · exact continuous_snd.comp_continuousOn ((h.continuousOn_end e).comp
        (by fun_prop : Continuous γ).continuousOn fun l hl => hmem hs₁ hs₂ l hl)
    · exact continuous_snd.comp_continuousOn ((h.continuousOn_end e').comp
        (by fun_prop : Continuous γ').continuousOn fun l hl => hmem hs₁' hs₂' l hl)
  have hg0 : g 0 < 0 := by
    simp only [hg, hγ, hγ', zero_mul, add_zero]
    linarith
  have hg1 : 0 ≤ g 1 := by
    simp only [hg, hγ, hγ', one_mul, add_sub_cancel]
    linarith
  obtain ⟨l, hl, hl0⟩ := intermediate_value_Icc zero_le_one hgc ⟨hg0.le, hg1⟩
  have hP : a e.1 (endParam e.2, γ l) ∈ endSegment a e := ⟨γ l, hmem hs₁ hs₂ l hl, rfl⟩
  have hP' : a e'.1 (endParam e'.2, γ' l) ∈ endSegment a e' := ⟨γ' l, hmem hs₁' hs₂' l hl, rfl⟩
  have hfst : ∀ {e₀ : Fin m × Bool} {x y : S × ℝ}, x ∈ endSegment a e₀ → y ∈ endSegment a e₀ →
      x.1 = y.1 := fun hx hy =>
    (h.fst_eq_of_mem_endSegment hx).trans (h.fst_eq_of_mem_endSegment hy).symm
  have heq : a e.1 (endParam e.2, γ l) = a e'.1 (endParam e'.2, γ' l) := by
    refine h.2.2.2 _ (h.endSegment_subset e hP).1 _ (h.endSegment_subset e' hP').1
      (h.endSegment_subset e hP).2 (h.endSegment_subset e' hP').2 ?_ (sub_eq_zero.1 hl0)
    rw [hfst hP ⟨s₁, hs₁, rfl⟩, hfst hP' ⟨s₁', hs₁', rfl⟩]
    exact hcomp
  exact hne (h.eq_of_mem_endSegment hP (heq ▸ hP'))

namespace KRel

/-! ### The ends along a family of germs -/

/-- The height of an end point of the core of an arc depends continuously on the time. -/
theorem IsTangleGermFamily.continuous_snd_end {C : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → S × ℝ} (hG : IsTangleGermFamily I X C A) (e : Fin m × Bool) :
    Continuous fun u : ℝ => (A u e.1 (endParam e.2, 0)).2 :=
  (hG.contDiff_height e.1 (endParam_mem_Icc e.2)).continuous.comp
    (continuous_id.prodMk continuous_const)

/-- **The order of the ends is constant.**  Along a family of germs of tangles, if an end point
of the cores is lower than another one over the same connected component of the end locus at the
time `0`, it is lower at the time `1`. -/
theorem IsTangleGermFamily.snd_end_lt_of_lt {C : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → S × ℝ} (hG : IsTangleGermFamily I X C A) {e e' : Fin m × Bool}
    (hcomp : connectedComponentIn X (A 0 e.1 (endParam e.2, 0)).1 =
      connectedComponentIn X (A 0 e'.1 (endParam e'.2, 0)).1)
    (hlt : (A 0 e.1 (endParam e.2, 0)).2 < (A 0 e'.1 (endParam e'.2, 0)).2) :
    (A 1 e.1 (endParam e.2, 0)).2 < (A 1 e'.1 (endParam e'.2, 0)).2 := by
  by_contra hle
  rw [not_lt] at hle
  set g : ℝ → ℝ := fun u => (A u e.1 (endParam e.2, 0)).2 - (A u e'.1 (endParam e'.2, 0)).2
    with hg
  have hgc : Continuous g := (hG.continuous_snd_end e).sub (hG.continuous_snd_end e')
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc zero_le_one hgc.continuousOn
    (show (0 : ℝ) ∈ Icc (g 0) (g 1) from ⟨by simp only [hg]; linarith, by simp only [hg]; linarith⟩)
  have hcu : connectedComponentIn X (A u e.1 (endParam e.2, 0)).1 =
      connectedComponentIn X (A u e'.1 (endParam e'.2, 0)).1 := by
    rw [hG.connectedComponentIn_end hu e.1 (endParam_mem e.2),
      hG.connectedComponentIn_end hu e'.1 (endParam_mem e'.2), hcomp]
  obtain ⟨h1, h2⟩ := (hG.isTangleGerm hu).end_height e.1 e'.1 _ (endParam_mem e.2) _
    (endParam_mem e'.2) hcu (sub_eq_zero.1 hu0)
  have hee : e = e' := Prod.ext h1 (endParam_injective h2)
  subst hee
  exact lt_irrefl _ hlt

/-- **Every end comes back to its own end of the tangle.**  Let a family of germs of tangles
start with the end points of the cores of a parametrisation `(c, a)` of a boundary tangle and
end at a parametrisation `(c', a')` of the same tangle with other parameters.  Then the end
points of the cores of the last germ lie on the ends of `(c, a)` with the same indices: the
family does not permute the ends. -/
theorem IsTangleGermFamily.exists_end_eq_of_isReparam [T2Space S]
    (h : IsTangleParam I X c a) (h' : IsTangleParam I X c' a')
    (hset : bandSystemSet c a = bandSystemSet c' a')
    {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}
    (hG : IsTangleGermFamily I X C A)
    (hA : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), A 0 j (t, 0) = a j (t, 0))
    (hre : IsReparam I (C 1) (A 1) c' a') (j : Fin m) :
    (∃ s ∈ Icc (-1 : ℝ) 1, a j (0, s) = A 1 j (0, 0)) ∧
      ∃ s ∈ Icc (-1 : ℝ) 1, a j (1, s) = A 1 j (1, 0) := by
  obtain ⟨-, τ, -, κ, -, hκ⟩ := hre
  -- the end points of the cores at the time `0`
  have hP0 : ∀ e : Fin m × Bool, A 0 e.1 (endParam e.2, 0) = a e.1 (endParam e.2, 0) := fun e =>
    hA e.1 _ (endParam_mem e.2)
  -- the end of `(c', a')` on which the end point of a core lies at the time `1`
  have hκ' : ∀ j, ∃ fl : Bool, ∀ b : Bool,
      A 1 j (endParam b, 0) = a' (τ j) (endParam (xor b fl), 0) := by
    intro j
    obtain ⟨hκc, hκd, hκi, hκe⟩ := hκ j
    have e0 := (hκe 0 (left_mem_Icc.2 zero_le_one)).1
    have e1 := (hκe 1 (right_mem_Icc.2 zero_le_one)).1
    rcases eq_zero_one_or_of_image_Icc_eq hκc hκd hκi with ⟨k0, k1⟩ | ⟨k0, k1⟩
    · rw [k0] at e0
      rw [k1] at e1
      exact ⟨false, fun b => by cases b <;> simp [e0, e1]⟩
    · rw [k0] at e0
      rw [k1] at e1
      exact ⟨true, fun b => by cases b <;> simp [e0, e1]⟩
  choose fl hfl using hκ'
  -- the end of `(c, a)` on which it lies
  have hπ : ∀ e : Fin m × Bool, ∃ f : Fin m × Bool,
      endSegment a' (τ e.1, xor e.2 (fl e.1)) ⊆ endSegment a f := fun e =>
    h.exists_endSegment_subset h' hset _
  choose π hπsub using hπ
  have hP1 : ∀ e : Fin m × Bool, A 1 e.1 (endParam e.2, 0) ∈ endSegment a (π e) := fun e =>
    hπsub e (hfl e.1 e.2 ▸ mem_endSegment_zero a' (τ e.1, xor e.2 (fl e.1)))
  have hπinj : Injective π := by
    intro e₁ e₂ he
    have h12 := h.eq_of_endSegment_subset h' hset (hπsub e₁) (he ▸ hπsub e₂)
    obtain ⟨j₁, b₁⟩ := e₁
    obtain ⟨j₂, b₂⟩ := e₂
    obtain rfl : j₁ = j₂ := τ.injective (congrArg Prod.fst h12)
    have hb : xor b₁ (fl j₁) = xor b₂ (fl j₁) := congrArg Prod.snd h12
    refine Prod.ext rfl ?_
    revert hb
    cases b₁ <;> cases b₂ <;> cases fl j₁ <;> simp
  -- components and heights
  set key : Fin m × Bool → ℝ := fun e => (a e.1 (endParam e.2, 0)).2 with hkey
  set cmp : Fin m × Bool → Set S := fun e =>
    connectedComponentIn X (a e.1 (endParam e.2, 0)).1 with hcmp
  have hcmpπ : ∀ e, cmp (π e) = cmp e := by
    intro e
    simp only [hcmp]
    rw [← h.fst_eq_of_mem_endSegment (hP1 e),
      hG.connectedComponentIn_end (right_mem_Icc.2 zero_le_one) e.1 (endParam_mem e.2),
      hP0 e]
  have hkeyne : ∀ e e', cmp e = cmp e' → key e = key e' → e = e' := by
    intro e e' hc hk
    have := h.2.2.2 _ (h.endSegment_subset e (mem_endSegment_zero a e)).1 _
      (h.endSegment_subset e' (mem_endSegment_zero a e')).1
      (h.endSegment_subset e (mem_endSegment_zero a e)).2
      (h.endSegment_subset e' (mem_endSegment_zero a e')).2 hc hk
    exact h.eq_of_mem_endSegment (mem_endSegment_zero a e) (this ▸ mem_endSegment_zero a e')
  -- the family preserves the order of the ends over one component
  have hmono : ∀ e e', cmp e = cmp e' → key e < key e' → key (π e) < key (π e') := by
    intro e e' hc hk
    have hne : e ≠ e' := fun hee => by
      subst hee
      exact lt_irrefl _ hk
    have h1 : (A 1 e.1 (endParam e.2, 0)).2 < (A 1 e'.1 (endParam e'.2, 0)).2 :=
      hG.snd_end_lt_of_lt (by rw [hP0 e, hP0 e']; exact hc) (by rw [hP0 e, hP0 e']; exact hk)
    refine h.snd_lt_snd_of_mem_endSegment (fun hee => hne (hπinj hee)) (hP1 e)
      (mem_endSegment_zero a (π e)) (hP1 e') (mem_endSegment_zero a (π e')) ?_ h1
    rw [h.fst_eq_of_mem_endSegment (hP1 e), h.fst_eq_of_mem_endSegment (hP1 e')]
    exact (hcmpπ e).trans (hc.trans (hcmpπ e').symm)
  -- an order preserving map of a finite ordered set into itself does not move anything
  have hfix : ∀ e, π e = e := by
    have hle : ∀ e, key e ≤ key (π e) := by
      by_contra hcon
      obtain ⟨e₁, he₁⟩ := not_forall.1 hcon
      obtain ⟨e₀, he₀, hmin⟩ := Set.exists_min_image {e | key (π e) < key e} key
        (Set.toFinite _) ⟨e₁, not_le.1 he₁⟩
      have h2 := hmono (π e₀) e₀ (hcmpπ e₀) he₀
      exact absurd (hmin (π e₀) h2) (not_le.2 he₀)
    have hge : ∀ e, key (π e) ≤ key e := by
      by_contra hcon
      obtain ⟨e₁, he₁⟩ := not_forall.1 hcon
      obtain ⟨e₀, he₀, hmax⟩ := Set.exists_max_image {e | key e < key (π e)} key
        (Set.toFinite _) ⟨e₁, not_le.1 he₁⟩
      have h2 := hmono e₀ (π e₀) (hcmpπ e₀).symm he₀
      exact absurd (hmax (π e₀) h2) (not_le.2 he₀)
    exact fun e => hkeyne _ _ (hcmpπ e) (le_antisymm (hge e) (hle e))
  have hfin : ∀ e : Fin m × Bool, ∃ s ∈ Icc (-1 : ℝ) 1,
      a e.1 (endParam e.2, s) = A 1 e.1 (endParam e.2, 0) := fun e => by
    have := hP1 e
    rw [hfix e] at this
    exact this
  exact ⟨by simpa using hfin (j, false), by simpa using hfin (j, true)⟩

end KRel

end Skein
