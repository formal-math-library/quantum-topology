/-
The number of arcs of a link and the parity of its ends at each puncture.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.Reparam
import Canon.Lemmas.Skein.RogerYang.Quantum.Setup
import Canon.Lemmas.Skein.RogerYang.Span.StraightEnd
import Canon.Lemmas.Topology.FinitePieces

/-!
# Ends of arcs over punctures

The ends of the arcs of a link over a set of punctures are the connected components of the part of
the link over that set.  So their number is a function of the link alone: the number of arcs is
half of it for all punctures, and at one puncture it gives a parity.  Both are unchanged by
isotopies and add up in stacks.  The relations at a crossing and of small loops change neither,
and the resolutions of two ends at a puncture have two ends less there, so one arc less and the
same parity.

## Main definitions

* `Skein.RogerYang.Quantum.endsIn L A`: the number of ends over `A`.
* `Skein.RogerYang.Quantum.arcCount L`, `parity L`: the number of arcs and the parities.

## Main statements

* `Skein.RogerYang.Quantum.endsIn_eq`, `arcCount_eq`: the values in any parametrisation.
* `Skein.RogerYang.Quantum.parity_stack`: stacks.
* `Skein.RogerYang.Quantum.parity_eq_of_isPunctureLoopUnion` and its companions: the relations.
* `Skein.RogerYang.Quantum.exists_two_ends`: an even link with arcs has two ends at one puncture.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein.RogerYang.Straighten

noncomputable section

namespace Skein.RogerYang.Quantum

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V A : Set Sbar}

/-- The number of ends of arcs of `L` over `A`, meant for `A ⊆ V`: the number of connected
components of the part of `L` over `A`. -/
def endsIn (L : Link V) (A : Set Sbar) : ℕ :=
  Nat.card (ConnectedComponents (L.1 ∩ Prod.fst ⁻¹' A : Set (Sbar × ℝ)))

/-- The number of arcs of a link. -/
def arcCount (L : Link V) : ℕ :=
  endsIn L V / 2

/-- The parities of the numbers of ends of a link at the punctures. -/
def parity (L : Link V) : V → ZMod 2 :=
  fun v => (endsIn L {v.1} : ZMod 2)

/-- Links with one part over `A` have the same number of ends there. -/
theorem endsIn_congr {L L' : Link V}
    (h : L.1 ∩ Prod.fst ⁻¹' A = L'.1 ∩ Prod.fst ⁻¹' A) : endsIn L A = endsIn L' A := by
  unfold endsIn
  rw [h]

/-! ### Parametrisations -/

section Param

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- The end `k` of an arc stands over one point of `V`. -/
theorem fst_end (h : IsLinkParam V c a) (k : Fin m × Bool) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    (a k.1 (endFlip k.2 (0, s))).1 = endPoint (a k.1) k.2 ∧ endPoint (a k.1) k.2 ∈ V := by
  obtain ⟨-, -, -, -, -, hiff, hvert, -⟩ := h
  obtain ⟨j, η⟩ := k
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  cases η
  · exact ⟨by simpa [endPoint, endFlip] using hvert j 0 (Or.inl rfl) s hs,
      by simpa [endPoint, endFlip] using
        (hiff j (0, 0) ⟨left_mem_Icc.2 zero_le_one, h0⟩).2 (Or.inl rfl)⟩
  · exact ⟨by simpa [endPoint, endFlip] using hvert j 1 (Or.inr rfl) s hs,
      by simpa [endPoint, endFlip] using
        (hiff j (1, 0) ⟨right_mem_Icc.2 zero_le_one, h0⟩).2 (Or.inr rfl)⟩

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The ends over `A` are pieces of the part of the link over `A`. -/
theorem exists_endPieces (h : IsLinkParam V c a) (hA : A ⊆ V) :
    ∃ C : {k : Fin m × Bool // endPoint (a k.1) k.2 ∈ A} → Set (Sbar × ℝ),
      (∀ k, IsConnected (C k)) ∧ (∀ k, IsClosed (C k)) ∧ Pairwise (Disjoint on C) ∧
        ⋃ k, C k = bandSystemSet c a ∩ Prod.fst ⁻¹' A := by
  have hfst := fun k {s} hs => fst_end h k (s := s) hs
  obtain ⟨-, hcV, hs, -, hinj, hiff, -⟩ := h
  have hmem : ∀ (η : Bool) {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → endFlip η (0, s) ∈ bandRect :=
    fun η s hs => mapsTo_endFlip η ⟨left_mem_Icc.2 zero_le_one, hs⟩
  have hcont : ∀ k : Fin m × Bool,
      ContinuousOn (fun s => a k.1 (endFlip k.2 (0, s))) (Icc (-1 : ℝ) 1) := fun k =>
    (hs k.1).continuousOn.comp
      ((contDiff_endFlip k.2).continuous.comp (by fun_prop : Continuous fun s : ℝ => ((0 : ℝ), s))
        ).continuousOn fun s hs => hmem k.2 hs
  refine ⟨fun k => (fun s => a k.1.1 (endFlip k.1.2 (0, s))) '' Icc (-1 : ℝ) 1,
    fun k => (isConnected_Icc (by norm_num)).image _ (hcont k.1),
    fun k => (isCompact_Icc.image_of_continuousOn (hcont k.1)).isClosed,
    fun k k' hne => disjoint_left.2 ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', e⟩
    obtain ⟨hj, hp⟩ := hinj _ _ _ (hmem _ hs') _ (hmem _ hs) e
    refine hne (Subtype.ext (Prod.ext hj.symm ?_))
    have hp1 := congrArg Prod.fst hp
    revert hp1
    cases k.1.2 <;> cases k'.1.2 <;> simp [endFlip]
  · ext y
    simp only [mem_iUnion, mem_image, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨k, s, hs, rfl⟩
      exact ⟨Or.inr (mem_iUnion.2 ⟨k.1.1, _, hmem _ hs, rfl⟩), (hfst k.1 hs).1 ▸ k.2⟩
    · rintro ⟨hy, hyA⟩
      rcases hy with hy | hy
      · exact absurd (hA hyA) (hcV y hy)
      obtain ⟨j, ⟨t, s⟩, hp, rfl⟩ := mem_iUnion.1 hy
      rcases (hiff j _ hp).1 (hA hyA) with ht | ht <;> simp only at ht <;> subst ht
      · refine ⟨⟨(j, false), (hfst (j, false) hp.2).1 ▸ ?_⟩, s, hp.2, rfl⟩
        exact hyA
      · refine ⟨⟨(j, true), (hfst (j, true) hp.2).1 ▸ ?_⟩, s, hp.2, ?_⟩ <;>
          simp [endFlip, hyA]

/-- **The ends over `A` in a parametrisation.** -/
theorem endsIn_eq (h : IsLinkParam V c a) {L : Link V} (hL : L.1 = bandSystemSet c a)
    (hA : A ⊆ V) :
    endsIn L A = Nat.card {k : Fin m × Bool // endPoint (a k.1) k.2 ∈ A} := by
  obtain ⟨C, h1, h2, h3, h4⟩ := exists_endPieces h hA
  rw [endsIn, hL, ← h4]
  exact FinitePieces.card_connectedComponents h1 h2 h3

/-- All the ends are twice the arcs. -/
theorem endsIn_self (h : IsLinkParam V c a) {L : Link V} (hL : L.1 = bandSystemSet c a) :
    endsIn L V = 2 * m := by
  rw [endsIn_eq h hL subset_rfl, Nat.card_congr (Equiv.subtypeUnivEquiv fun k => by
    exact (fst_end h k (s := 0) ⟨by norm_num, zero_le_one⟩).2), Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_bool,
    mul_comm]

/-- **The number of arcs in any parametrisation.** -/
theorem arcCount_eq (h : IsLinkParam V c a) {L : Link V} (hL : L.1 = bandSystemSet c a) :
    arcCount L = m := by
  rw [arcCount, endsIn_self h hL, Nat.mul_div_cancel_left _ two_pos]

end Param

/-- A link has a parametrisation with fewer than `N` arcs exactly when it has fewer arcs. -/
theorem hasArcsBelow_iff {N : ℕ} {L : Link V} : HasArcsBelow N L ↔ arcCount L < N := by
  refine ⟨fun ⟨n, m, c, a, hm, h, hL⟩ => by rwa [arcCount_eq h hL], fun hlt => ?_⟩
  obtain ⟨n, m, c, a, h, hL⟩ := L.2
  exact ⟨n, m, c, a, arcCount_eq h hL ▸ hlt, h, hL⟩

/-! ### Isotopies -/

/-- An isotopy keeps the number of arcs. -/
theorem arcCount_eq_of_mk_eq {L L' : Link V} (h : LinkClass.mk L = LinkClass.mk L') :
    arcCount L = arcCount L' := by
  refine congrArg (Quot.lift (arcCount (V := V)) ?_) h
  rintro L₁ L₂ ⟨n, m, c, a, -, hp, h0, h1⟩
  rw [arcCount_eq (hp 0 (left_mem_Icc.2 zero_le_one)) h0,
    arcCount_eq (hp 1 (right_mem_Icc.2 zero_le_one)) h1]

/-- An isotopy keeps the ends over every set of punctures. -/
theorem endsIn_eq_of_mk_eq (hV : V.Finite) (hA : A ⊆ V) {L L' : Link V}
    (h : LinkClass.mk L = LinkClass.mk L') : endsIn L A = endsIn L' A := by
  refine congrArg (Quot.lift (fun L => endsIn L A) ?_) h
  rintro L₁ L₂ ⟨n, m, c, a, hd, hp, h0, h1⟩
  show endsIn L₁ A = endsIn L₂ A
  rw [endsIn_eq (hp 0 (left_mem_Icc.2 zero_le_one)) h0 hA,
    endsIn_eq (hp 1 (right_mem_Icc.2 zero_le_one)) h1 hA]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun k => ?_)
  suffices endPoint (a 0 k.1) k.2 = endPoint (a 1 k.1) k.2 by rw [this]
  -- the end moves continuously among finitely many points
  have hq : endFlip k.2 (0, 0) ∈ bandRect :=
    mapsTo_endFlip k.2 ⟨left_mem_Icc.2 zero_le_one, by norm_num, zero_le_one⟩
  have hc : ContinuousOn (fun r : ℝ => endPoint (a r k.1) k.2) (Icc (0 : ℝ) 1) :=
    continuous_fst.comp_continuousOn ((hd.2 k.1).continuousOn.comp
      (by fun_prop : Continuous fun r : ℝ => (r, endFlip k.2 (0, 0))).continuousOn
      fun r _ => ⟨trivial, hq⟩)
  exact (isPreconnected_Icc.image _ hc).constant_of_mapsTo hV.isDiscrete
    (f := id) continuousOn_id
    (fun x hx => by
      obtain ⟨r, hr, rfl⟩ := hx
      exact (fst_end (hp r hr) k (s := 0) ⟨by norm_num, zero_le_one⟩).2)
    (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
    (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one))

/-- An isotopy keeps the parities. -/
theorem parity_eq_of_mk_eq (hV : V.Finite) {L L' : Link V}
    (h : LinkClass.mk L = LinkClass.mk L') : parity L = parity L' :=
  funext fun v => congrArg _ (endsIn_eq_of_mk_eq hV (singleton_subset_iff.2 v.2) h)

/-! ### Stacks -/

/-- **Ends add up in stacks.** -/
theorem endsIn_stack (hA : A ⊆ V) (α β : Link V) :
    endsIn (α.stack β) A = endsIn α A + endsIn β A := by
  classical
  obtain ⟨n, m, c, a, h, hα⟩ := α.2
  obtain ⟨n', m', c', a', h', hβ⟩ := β.2
  have hset : (α.stack β).1 = bandSystemSet
      (Fin.append (fun i => Prod.map id Height.up ∘ c i)
        (fun i => Prod.map id Height.down ∘ c' i))
      (Fin.append (fun j => Prod.map id Height.up ∘ a j)
        (fun j => Prod.map id Height.down ∘ a' j)) := by
    rw [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp,
      TangleStack.bandSystemSet_comp, ← hα, ← hβ]
    rfl
  rw [endsIn_eq (h.stack h') hset hA, endsIn_eq h hα hA, endsIn_eq h' hβ hA]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_prod_type]
  rw [Fin.sum_univ_add]
  simp only [endPoint, comp_apply, Fin.append_left, Fin.append_right, Prod.map_fst, id_eq]
  congr! 1

/-- **Parities add up in stacks.** -/
theorem parity_stack (α β : Link V) : parity (α.stack β) = parity α + parity β :=
  funext fun v => by
    simp [parity, endsIn_stack (singleton_subset_iff.2 v.2) α β]

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- Parities have exponent two. -/
theorem parity_add_self (d : V → ZMod 2) : d + d = 0 :=
  funext fun v => CharTwo.add_self_eq_zero (d v)

/-! ### The relations -/

variable {o : Manifold.Orientation (𝓡 2) Sbar} {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}

/-- Links that agree outside a set without points over `A` have the same ends over `A`. -/
theorem endsIn_eq_of_diff_eq {L L' : Link V} {B : Set (Sbar × ℝ)} (hB : ∀ y ∈ B, y.1 ∉ A)
    (h : L.1 \ B = L'.1 \ B) : endsIn L A = endsIn L' A := by
  refine endsIn_congr (Subset.antisymm ?_ ?_) <;> rintro y ⟨hy, hyA⟩ <;> refine ⟨?_, hyA⟩
  · exact (h ▸ ⟨hy, fun hb => hB y hb hyA⟩ : y ∈ L'.1 \ B).1
  · exact (h.symm ▸ ⟨hy, fun hb => hB y hb hyA⟩ : y ∈ L.1 \ B).1

/-- A crossing and its smoothings have the same ends. -/
theorem endsIn_eq_of_isCrossingTriple (hA : A ⊆ V) {Lp LA LB : Link V}
    (h : IsCrossingTriple o Lp LA LB) :
    endsIn LA A = endsIn Lp A ∧ endsIn LB A = endsIn Lp A := by
  obtain ⟨φ, -, hb, -, -, -, -, hdA, hdB⟩ := h
  have hB : ∀ y ∈ φ '' standardBall, y.1 ∉ A := by
    rintro _ ⟨p, hp, rfl⟩ hp'
    exact hb p hp (hA hp')
  exact ⟨(endsIn_eq_of_diff_eq hB hdA).symm, (endsIn_eq_of_diff_eq hB hdB).symm⟩

/-- Links that differ by a set without points over `A` have the same ends over `A`. -/
theorem endsIn_eq_of_union {L L' : Link V} {B : Set (Sbar × ℝ)} (hB : ∀ y ∈ B, y.1 ∉ A)
    (h : L'.1 = L.1 ∪ B) : endsIn L' A = endsIn L A :=
  endsIn_eq_of_diff_eq hB (by rw [h, union_sdiff_right])

/-- A trivial loop has no ends. -/
theorem endsIn_eq_of_isTrivialLoopUnion (hA : A ⊆ V) {L L' : Link V}
    (h : IsTrivialLoopUnion o L L') : endsIn L' A = endsIn L A := by
  obtain ⟨φ, -, hb, -, hset⟩ := h
  refine endsIn_eq_of_union ?_ hset
  rintro _ ⟨p, ⟨hp2, -, hp4⟩, rfl⟩ hp'
  refine hb p (fun k => ?_) (hA hp')
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact abs_le.2 ⟨by nlinarith [mul_self_nonneg (p 1)], by nlinarith [mul_self_nonneg (p 1)]⟩
  · exact abs_le.2 ⟨by nlinarith [mul_self_nonneg (p 0)], by nlinarith [mul_self_nonneg (p 0)]⟩
  · simp [hp2]

/-- A small loop around a puncture has no ends. -/
theorem endsIn_eq_of_isPunctureLoopUnion (hA : A ⊆ V) {v : Sbar} {L L' : Link V}
    (h : IsPunctureLoopUnion o v L L') : endsIn L' A = endsIn L A := by
  obtain ⟨φ, ⟨-, ψ, g, -, -, -, hiff⟩, -, hset⟩ := h
  refine endsIn_eq_of_union ?_ hset
  rintro _ ⟨p, ⟨hp2, hp3, hp4⟩, rfl⟩ hp'
  obtain ⟨h0, h1⟩ := (hiff p fun k => by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact abs_le.2 ⟨by nlinarith [mul_self_nonneg (p 1)], by nlinarith [mul_self_nonneg (p 1)]⟩
    · exact abs_le.2 ⟨by nlinarith [mul_self_nonneg (p 0)], by nlinarith [mul_self_nonneg (p 0)]⟩
    · simp [hp2]).1 (hA hp')
  rw [h0, h1] at hp3
  norm_num at hp3

/-- **Two strands and a resolution.**  In a ball around the line over `v` that meets no other line
over a puncture, two strands have two ends more over `v` than a resolution, and no others. -/
theorem endsIn_eq_of_strands (hφ : ContinuousOn φ standardBall) (hinj : InjOn φ standardBall)
    (hiff : ∀ p ∈ standardBall, (φ p).1 ∈ V ↔ p 0 = 0 ∧ p 1 = 0) {v : Sbar}
    (hfst : ∀ z : ℝ, |z| ≤ 3 → (φ !₂[0, 0, z]).1 = v) (hA : A ⊆ V) {e : ℝ} (he : |e| = 1)
    {Lp L : Link V} (hp : Lp.1 ∩ φ '' standardBall = φ '' (punctureStrands ∩ standardBall))
    (hr : L.1 ∩ φ '' standardBall = φ '' (punctureResolution e ∩ standardBall))
    (hd : Lp.1 \ φ '' standardBall = L.1 \ φ '' standardBall) [Decidable (v ∈ A)] :
    endsIn Lp A = endsIn L A + if v ∈ A then 2 else 0 := by
  have hres : ∀ q ∈ standardBall, q ∈ punctureResolution e → (φ q).1 ∉ V := by
    rintro q hq ⟨hq1, -⟩ hV
    obtain ⟨h0, h1⟩ := (hiff q hq).1 hV
    rw [h1, h0, show hill 0 = 1 by simp [hill, Real.smoothTransition.one], mul_one] at hq1
    rw [← hq1, abs_zero] at he
    exact zero_ne_one he
  have hball : ∀ z : ℝ, |z| ≤ 3 → (!₂[0, 0, z] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall :=
    fun z hz k => by fin_cases k <;> simp [hz]
  have haxis : ∀ q : EuclideanSpace ℝ (Fin 3), q 0 = 0 → q 1 = 0 → q = !₂[0, 0, q 2] :=
    fun q h0 h1 => by ext k; fin_cases k <;> simp [h0, h1]
  set S : ℝ → Set (Sbar × ℝ) := fun d => (fun z => φ !₂[0, 0, z]) '' Icc (d - 1 / 4) (d + 1 / 4)
    with hSdef
  -- the part over `A` of the strands
  have hkey : Lp.1 ∩ Prod.fst ⁻¹' A =
      L.1 ∩ Prod.fst ⁻¹' A ∪ (if v ∈ A then S 1 ∪ S (-1) else ∅) := by
    ext y
    constructor
    · rintro ⟨hy, hyA⟩
      by_cases hyB : y ∈ φ '' standardBall
      · obtain ⟨q, ⟨hq, hqb⟩, rfl⟩ := hp.subset ⟨hy, hyB⟩
        obtain ⟨h0, h1⟩ := (hiff q hqb).1 (hA hyA)
        have h2 : |q 2| ≤ 3 := hqb 2
        rw [haxis q h0 h1] at hyA ⊢
        rw [if_pos (hfst _ h2 ▸ hyA)]
        rcases hq with ⟨-, -, hq⟩ | ⟨-, -, hq⟩
        · exact Or.inr (Or.inl ⟨q 2, by
            constructor <;> linarith [(abs_le.1 hq).1, (abs_le.1 hq).2], rfl⟩)
        · exact Or.inr (Or.inr ⟨q 2, by
            constructor <;> linarith [(abs_le.1 hq).1, (abs_le.1 hq).2], rfl⟩)
      · exact Or.inl ⟨(hd.subset ⟨hy, hyB⟩).1, hyA⟩
    · rintro (⟨hy, hyA⟩ | hy)
      · refine ⟨?_, hyA⟩
        by_cases hyB : y ∈ φ '' standardBall
        · obtain ⟨q, ⟨hq, hqb⟩, rfl⟩ := hr.subset ⟨hy, hyB⟩
          exact absurd (hA hyA) (hres q hqb hq)
        · exact (hd.symm.subset ⟨hy, hyB⟩).1
      · split_ifs at hy with hv
        · obtain ⟨d, hd', z, hz, rfl⟩ : ∃ d, (d = 1 ∨ d = -1) ∧ y ∈ S d :=
            hy.elim (fun h => ⟨1, Or.inl rfl, h⟩) fun h => ⟨-1, Or.inr rfl, h⟩
          have hz3 : |z| ≤ 3 := by
            rcases hd' with rfl | rfl <;> exact abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
          refine ⟨(hp.symm.subset ⟨_, ⟨?_, hball z hz3⟩, rfl⟩).1, show _ ∈ A by rwa [hfst z hz3]⟩
          rcases hd' with rfl | rfl
          · exact Or.inl ⟨by simp, by simp, abs_le.2 ⟨by simp; linarith [hz.1],
              by simp; linarith [hz.2]⟩⟩
          · exact Or.inr ⟨by simp, by simp, abs_le.2 ⟨by simp; linarith [hz.1],
              by simp; linarith [hz.2]⟩⟩
        · exact hy.elim
  by_cases hv : v ∈ A
  · rw [if_pos hv] at hkey ⊢
    obtain ⟨n, m, c, a, h, hL⟩ := L.2
    obtain ⟨C, h1, h2, h3, h4⟩ := exists_endPieces h hA
    rw [endsIn_eq h hL hA, endsIn, hkey, hL, ← h4, ← union_assoc]
    have hsub : ∀ d : ℝ, (d = 1 ∨ d = -1) → ∀ z ∈ Icc (d - 1 / 4) (d + 1 / 4), |z| ≤ 3 := by
      rintro d (rfl | rfl) z hz <;>
        exact abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hconn : ∀ d : ℝ, (d = 1 ∨ d = -1) → IsConnected (S d) ∧ IsClosed (S d) := fun d hd' => by
      have hc : ContinuousOn (fun z : ℝ => φ !₂[0, 0, z]) (Icc (d - 1 / 4) (d + 1 / 4)) :=
        hφ.comp (by fun_prop : Continuous fun z : ℝ =>
          (!₂[0, 0, z] : EuclideanSpace ℝ (Fin 3))).continuousOn
          fun z hz => hball z (hsub d hd' z hz)
      exact ⟨(isConnected_Icc (by linarith)).image _ hc,
        (isCompact_Icc.image_of_continuousOn hc).isClosed⟩
    have hout : ∀ d : ℝ, (d = 1 ∨ d = -1) → ∀ k, Disjoint (C k) (S d) := fun d hd' k => by
      refine disjoint_left.2 fun y hy hyS => ?_
      obtain ⟨z, hz, rfl⟩ := hyS
      obtain ⟨hyL, hyA⟩ := h4.subset (mem_iUnion.2 ⟨k, hy⟩)
      rw [← hL] at hyL
      obtain ⟨q, ⟨hq, hqb⟩, hq'⟩ := hr.subset ⟨hyL, mem_image_of_mem φ (hball z (hsub d hd' z hz))⟩
      exact hres q hqb hq (hq' ▸ hA hyA)
    refine FinitePieces.card_connectedComponents_union_union h1 h2 h3 (hconn 1 (Or.inl rfl)).1
      (hconn 1 (Or.inl rfl)).2 (hout 1 (Or.inl rfl)) (hconn (-1) (Or.inr rfl)).1
      (hconn (-1) (Or.inr rfl)).2 (hout (-1) (Or.inr rfl)) (disjoint_left.2 ?_)
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e'⟩
    have := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2)
      (hinj (hball z' (hsub (-1) (Or.inr rfl) z' hz')) (hball z (hsub 1 (Or.inl rfl) z hz)) e')
    simp at this
    linarith [hz.1, hz'.2]
  · rw [if_neg hv, union_empty] at hkey
    rw [if_neg hv, add_zero, endsIn_congr hkey]

/-- What a resolution of two ends at `v` keeps and loses. -/
theorem resolution_counts_of_strands (hφ : ContinuousOn φ standardBall)
    (hinj : InjOn φ standardBall)
    (hiff : ∀ p ∈ standardBall, (φ p).1 ∈ V ↔ p 0 = 0 ∧ p 1 = 0) {v : Sbar}
    (hfst : ∀ z : ℝ, |z| ≤ 3 → (φ !₂[0, 0, z]).1 = v) {e : ℝ} (he : |e| = 1)
    {Lp L : Link V} (hp : Lp.1 ∩ φ '' standardBall = φ '' (punctureStrands ∩ standardBall))
    (hr : L.1 ∩ φ '' standardBall = φ '' (punctureResolution e ∩ standardBall))
    (hd : Lp.1 \ φ '' standardBall = L.1 \ φ '' standardBall) :
    arcCount Lp = arcCount L + 1 ∧ parity L = parity Lp := by
  classical
  have hv : v ∈ V := hfst 0 (by norm_num) ▸
    (hiff _ fun k => by fin_cases k <;> simp).2 ⟨by simp, by simp⟩
  refine ⟨?_, funext fun w => ?_⟩
  · rw [arcCount, arcCount, endsIn_eq_of_strands hφ hinj hiff hfst subset_rfl he hp hr hd,
      if_pos hv]
    omega
  · simp only [parity, endsIn_eq_of_strands hφ hinj hiff hfst (singleton_subset_iff.2 w.2) he hp
      hr hd]
    split_ifs <;> simp [show (2 : ZMod 2) = 0 from rfl]

/-- **A puncture triple:** the resolutions have one arc less and the same parities. -/
theorem resolution_counts_of_isPunctureTriple {v : Sbar} {Lp Ll Lr : Link V}
    (h : IsPunctureTriple o v Lp Ll Lr) :
    (arcCount Lp = arcCount Ll + 1 ∧ parity Ll = parity Lp) ∧
      arcCount Lp = arcCount Lr + 1 ∧ parity Lr = parity Lp := by
  obtain ⟨φ, ⟨hb, ψ, g, -, hψ, hφe, hiff⟩, hp, hl, hr, hdl, hdr⟩ := h
  have hfst : ∀ z : ℝ, |z| ≤ 3 → (φ !₂[0, 0, z]).1 = v := fun z _ => by
    rw [hφe]
    simpa using hψ
  exact ⟨resolution_counts_of_strands hb.1.continuous.continuousOn hb.2.2 hiff hfst abs_one hp hl
    hdl, resolution_counts_of_strands hb.1.continuous.continuousOn hb.2.2 hiff hfst
      (by norm_num) hp hr hdr⟩

/-- **An axis triple:** the resolutions have one arc less and the same parities. -/
theorem resolution_counts_of_isAxisTriple {v : Sbar} {Lp Ll Lr : Link V}
    (h : IsAxisTriple o v φ Lp Ll Lr) :
    (arcCount Lp = arcCount Ll + 1 ∧ parity Ll = parity Lp) ∧
      arcCount Lp = arcCount Lr + 1 ∧ parity Lr = parity Lp := by
  obtain ⟨⟨hb, hinj, hiff, hfst, -, -⟩, hp, hl, hr, hdl, hdr⟩ := h
  exact ⟨resolution_counts_of_strands hb.1.continuous.continuousOn hinj.injOn (fun p _ => hiff p)
    (fun z _ => hfst z) abs_one hp hl hdl, resolution_counts_of_strands
      hb.1.continuous.continuousOn hinj.injOn (fun p _ => hiff p) (fun z _ => hfst z)
      (by norm_num) hp hr hdr⟩

/-- Equal ends over all sets of punctures give equal arcs and parities. -/
theorem arcCount_and_parity_eq {L L' : Link V}
    (h : ∀ {A : Set Sbar}, A ⊆ V → endsIn L' A = endsIn L A) :
    arcCount L' = arcCount L ∧ parity L' = parity L := by
  refine ⟨?_, funext fun v => ?_⟩
  · rw [arcCount, arcCount, h subset_rfl]
  · rw [parity, parity, h (singleton_subset_iff.2 v.2)]

/-- **The relation at a crossing** keeps the arcs and the parities. -/
theorem parity_eq_of_isCrossingTriple {Lp LA LB : Link V} (h : IsCrossingTriple o Lp LA LB) :
    (arcCount LA = arcCount Lp ∧ parity LA = parity Lp) ∧
      arcCount LB = arcCount Lp ∧ parity LB = parity Lp :=
  ⟨arcCount_and_parity_eq fun hA => (endsIn_eq_of_isCrossingTriple hA h).1,
    arcCount_and_parity_eq fun hA => (endsIn_eq_of_isCrossingTriple hA h).2⟩

/-- **A trivial loop** keeps the arcs and the parities. -/
theorem parity_eq_of_isTrivialLoopUnion {L L' : Link V} (h : IsTrivialLoopUnion o L L') :
    arcCount L' = arcCount L ∧ parity L' = parity L :=
  arcCount_and_parity_eq fun hA => endsIn_eq_of_isTrivialLoopUnion hA h

/-- **A loop around a puncture** keeps the arcs and the parities. -/
theorem parity_eq_of_isPunctureLoopUnion {v : Sbar} {L L' : Link V}
    (h : IsPunctureLoopUnion o v L L') : arcCount L' = arcCount L ∧ parity L' = parity L :=
  arcCount_and_parity_eq fun hA => endsIn_eq_of_isPunctureLoopUnion hA h

/-- **An even link with arcs has two ends at one puncture.** -/
theorem exists_two_ends {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
    (h : IsLinkParam V c a) {L : Link V} (hL : L.1 = bandSystemSet c a) (hm : 0 < m)
    (hpar : parity L = 0) :
    ∃ k k' : Fin m × Bool, k ≠ k' ∧ endPoint (a k.1) k.2 = endPoint (a k'.1) k'.2 := by
  set k₀ : Fin m × Bool := (⟨0, hm⟩, false)
  set v := endPoint (a k₀.1) k₀.2
  have hv : v ∈ V := (fst_end h k₀ (s := 0) ⟨by norm_num, zero_le_one⟩).2
  have h2 : 2 ∣ endsIn L {v} :=
    (ZMod.natCast_eq_zero_iff _ _).1 (congrFun hpar ⟨v, hv⟩)
  rw [endsIn_eq h hL (singleton_subset_iff.2 hv)] at h2
  set K := {k : Fin m × Bool // endPoint (a k.1) k.2 ∈ ({v} : Set Sbar)}
  have : Nonempty K := ⟨⟨k₀, rfl⟩⟩
  have hlt : 1 < Nat.card K := by
    have := Nat.card_pos (α := K)
    omega
  obtain ⟨k, k', hne⟩ := (Finite.one_lt_card_iff_nontrivial.1 hlt).exists_pair_ne
  exact ⟨k.1, k'.1, fun e => hne (Subtype.ext e), k.2.trans k'.2.symm⟩

end Skein.RogerYang.Quantum
