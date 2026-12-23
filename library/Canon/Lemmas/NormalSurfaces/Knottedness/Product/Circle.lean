/-
The boundary circles of a useful product part are long.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Product.Base
import Canon.Lemmas.NormalSurfaces.Knottedness.Product.Potential
import Canon.Lemmas.NormalSurfaces.Knottedness.Product.Trivial

/-!
# Circles round useful product parts

A product part over a base that is neither a sphere nor a disc with fewer than four marked
verticals has long boundary circles. When the surface of the ends has a second circle, or has one
and its base is no disc, potentials at the corners of the ends give a cochain in which no power of
the circle is trivial; over a disc the marks are four on each circle.

## Main results

* `IsProductPart.isLongCircle`: each boundary circle is long.
* `IsProductPart.isTrivialWalk_of_isUsefulBase`: a null walk with few crossings in the part is
  trivial.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex} {A : Type*} [Group A]

/-- A homomorphism carries potentials along the integers. -/
theorem map_linePotential {H : Type*} [Group H] (f : H →* A) (g : ℤ → H) (j : ℤ) :
    f (linePotential g j) = linePotential (fun i => f (g i)) j := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih => rw [linePotential_succ, linePotential_succ, map_mul, ih]
  | pred i ih =>
    have e := linePotential_succ g (-i - 1)
    have e' := linePotential_succ (fun x => f (g x)) (-i - 1)
    rw [sub_add_cancel] at e e'
    rw [e, map_mul, e', mul_left_inj] at ih
    exact ih

namespace IsProductPart

variable {vert : Finset (Fin C.size)} {top : Fin C.size → Bool}
  (h : C.IsProductPart vert top) {w : Fin C.size}

omit h in
/-- The fans round the boundary when the steps at the other sides are trivial: a power of the step
at the first side, one for each time round. -/
theorem exists_stripEnd_eq (c : Fin C.size → A)
    (hc : ∀ j : ℤ, (C.boundaryNext ^ j) w ≠ w →
      c ((C.boundaryNext ^ j) w) * (c (C.endNext ((C.boundaryNext ^ j) w)))⁻¹ = 1) (r : ℤ) :
    ∃ N : ℤ, C.stripEnd c w r = (c (C.endNext w) * (c w)⁻¹) ^ N * c w *
        (c ((C.boundaryNext ^ r) w))⁻¹ ∧
      (0 < r → 0 < N) ∧ (r = 0 → N = 0) ∧
      (r < 0 → N ≤ 0 ∧ ((C.boundaryNext ^ r) w = w → N < 0)) := by
  induction r using Int.induction_on with
  | zero => exact ⟨0, by simp [stripEnd], by omega, fun _ => rfl, by omega⟩
  | succ i ih =>
    obtain ⟨N, e, hpos, hzero, -⟩ := ih
    have hN : 0 ≤ N := by rcases Nat.eq_zero_or_pos i with rfl | hi <;> [omega; omega]
    have hs : C.stripEnd c w (i + 1) = C.stripEnd c w i *
        C.fanStep c ((C.boundaryNext ^ (i : ℤ)) w) := linePotential_succ _ _
    rw [boundaryNext_zpow_succ, hs, e, fanStep]
    by_cases hw : (C.boundaryNext ^ (i : ℤ)) w = w
    · refine ⟨N + 1, ?_, fun _ => by omega, by omega, by omega⟩
      simp only [hw, zpow_add_one, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
    · refine ⟨N, ?_, fun _ => hpos ?_, by omega, by omega⟩
      · rw [← mul_inv_eq_one.1 (hc _ hw)]
        group
      · rcases Nat.eq_zero_or_pos i with rfl | hi
        · exact absurd rfl hw
        · omega
  | pred i ih =>
    obtain ⟨N, e, -, hzero, hneg⟩ := ih
    have hN : N ≤ 0 := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact (hzero (by simp)).le
      · exact (hneg (by omega)).1
    have hs : C.stripEnd c w (-(i : ℤ) - 1 + 1) = C.stripEnd c w (-i - 1) *
        C.fanStep c ((C.boundaryNext ^ (-(i : ℤ) - 1)) w) := linePotential_succ _ _
    rw [sub_add_cancel, e, fanStep, ← boundaryNext_zpow_succ, sub_add_cancel] at hs
    rw [eq_mul_inv_of_mul_eq hs.symm]
    by_cases hw : (C.boundaryNext ^ (-(i : ℤ) - 1)) w = w
    · refine ⟨N - 1, ?_, by omega, by omega, fun _ => ⟨by omega, fun _ => by omega⟩⟩
      rw [hw]
      simp only [zpow_sub_one, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left,
        mul_inv_cancel, mul_one]
    · refine ⟨N, ?_, by omega, by omega, fun _ => ⟨hN, fun e => absurd e hw⟩⟩
      rw [← mul_inv_eq_one.1 (hc _ hw)]
      group

include h

/-- **A circle seen by potentials at the corners of the ends is long**: the steps across glued rims
invert, those at the other sides of the circle are trivial and the one at the first has no
finite order. -/
theorem isLongCircle_of_potential (hw : w ∈ vert) (hk : C.kind w = .lake) (c : Fin C.size → A)
    (hglued : ∀ v ∈ vert, C.kind v = .glued →
      C.endCrossing c (C.endPartner v) * C.endCrossing c v = 1)
    (hc : ∀ j : ℤ, (C.boundaryNext ^ j) w ≠ w →
      c ((C.boundaryNext ^ j) w) * (c (C.endNext ((C.boundaryNext ^ j) w)))⁻¹ = 1)
    (hord : ∀ N : ℤ, (c w * (c (C.endNext w))⁻¹) ^ N = 1 → N = 0) : C.IsLongCircle w := by
  refine .inr fun r hr hpi => ?_
  have e := congrArg (h.endCochain c hglued).hom hpi
  rw [map_linePotential, map_one] at e
  simp only [map_crossing, Cochain.hom_corner] at e
  have key := h.linePotential_crossing_apply hglued hw hk r 1
  rw [e, Perm.one_apply, mul_one, Prod.mk.injEq] at key
  obtain ⟨N, hN, hpos, -, hneg⟩ := exists_stripEnd_eq c hc r
  rw [← key.2, hr, mul_assoc, mul_inv_cancel, mul_one] at hN
  have := hord N (by
    rw [← inv_inv (c w * (c (C.endNext w))⁻¹), mul_inv_rev, inv_inv, inv_zpow, ← hN, inv_one])
  rcases lt_trichotomy r 0 with h' | h' | h'
  · have := (hneg h').2 hr
    omega
  · exact h'
  · have := hpos h'
    omega

open scoped Classical in
/-- A circle seen by potentials on the surface of its ends is long. -/
theorem isLongCircle_of_component (hw : w ∈ vert) (hk : C.kind w = .lake)
    (c : {v // C.EndLinked vert w v} → A)
    (hglued : ∀ x, h.componentPartner hw x ≠ x →
      c (h.componentPartner hw x) *
          (c ((h.componentTurn hw * h.componentPartner hw) (h.componentPartner hw x)))⁻¹ *
        (c x * (c ((h.componentTurn hw * h.componentPartner hw) x))⁻¹) = 1)
    (hc : ∀ x, h.componentPartner hw x = x → C.boundaryNext.SameCycle w x.1 → x.1 ≠ w →
      c x * (c ((h.componentTurn hw * h.componentPartner hw) x))⁻¹ = 1)
    (hord : ∀ N : ℤ, (c ⟨w, endLinked_self w⟩ *
      (c ((h.componentTurn hw * h.componentPartner hw) ⟨w, endLinked_self w⟩))⁻¹) ^ N = 1 →
        N = 0) :
    C.IsLongCircle w := by
  let q : Fin C.size → A := fun v => if hv : C.EndLinked vert w v then c ⟨v, hv⟩ else 1
  have hq : ∀ x : {v // C.EndLinked vert w v}, q x.1 = c x := fun x => dif_pos x.2
  have hstep : ∀ x : {v // C.EndLinked vert w v}, q (C.endNext (C.endPartner x.1)) =
      c ((h.componentTurn hw * h.componentPartner hw) x) := fun x =>
    hq ((h.componentTurn hw * h.componentPartner hw) x)
  have hfree : ∀ x : {v // C.EndLinked vert w v}, C.kind x.1 = .lake →
      q x.1 * (q (C.endNext x.1))⁻¹ =
        c x * (c ((h.componentTurn hw * h.componentPartner hw) x))⁻¹ := by
    intro x hx
    rw [hq, ← hstep, (h.endPartner_eq_self_iff (h.mem_of_endLinked hw x.2)).2 hx]
  refine h.isLongCircle_of_potential hw hk q (fun v hv hg => ?_) (fun j hj => ?_) fun N hN => ?_
  · by_cases hl : C.EndLinked vert w v
    · have hx : h.componentPartner hw ⟨v, hl⟩ ≠ ⟨v, hl⟩ := fun e => by
        rw [componentPartner_eq_self_iff] at e
        simp [hg] at e
      have := hglued _ hx
      rwa [← hq, ← hq ⟨v, hl⟩, ← hstep, ← hstep] at this
    · have hp := h.endPartner_mem hv
      have hn : ∀ u, u ∈ vert → ¬ C.EndLinked vert w u →
          C.endCrossing q u = 1 := fun u hu hu' => by
        have h₁ : ¬ C.EndLinked vert w (C.endNext (C.endPartner u)) := by
          rwa [endLinked_endNext_iff (h.endPartner_mem hu), endLinked_endPartner_iff hu]
        simp [endCrossing, q, hu', h₁]
      rw [hn v hv hl, hn _ hp (by rwa [endLinked_endPartner_iff hv]), one_mul]
  · obtain ⟨hv, hvk⟩ := h.zpow_lake hw hk j
    by_cases hl : C.EndLinked vert w ((C.boundaryNext ^ j) w)
    · rw [hfree ⟨_, hl⟩ hvk]
      exact hc _ ((h.componentPartner_eq_self_iff hw _).2 hvk) ⟨j, rfl⟩ hj
    · have hn : ¬ C.EndLinked vert w (C.endNext ((C.boundaryNext ^ j) w)) := by
        rwa [endLinked_endNext_iff hv]
      simp [q, hl, hn]
  · exact hord N (hfree ⟨w, endLinked_self w⟩ hk ▸ hN)

/-- The sides round the boundary are in the surface of the first and go round one vertex. -/
theorem exists_sameCycle_zpow (hw : w ∈ vert) (hk : C.kind w = .lake) (j : ℤ) :
    ∃ x : {v // C.EndLinked vert w v}, x.1 = (C.boundaryNext ^ j) w ∧
      (h.componentTurn hw * h.componentPartner hw).SameCycle ⟨w, endLinked_self w⟩ x := by
  obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq (f := C.boundaryNext) (x := w)
    (y := (C.boundaryNext ^ j) w) ⟨j, rfl⟩
  rw [← hn]
  clear hn
  induction n with
  | zero => exact ⟨⟨w, endLinked_self w⟩, rfl, Perm.SameCycle.refl _ _⟩
  | succ n ih =>
    obtain ⟨x, hx, hsame⟩ := ih
    have hxk : C.kind x.1 = .lake := by
      rw [hx]
      simpa using (h.zpow_lake hw hk n).2
    obtain ⟨m, hm⟩ := h.exists_pow_eq_boundaryNext hw x hxk
    refine ⟨_, ?_, hsame.trans ⟨(m : ℤ), by rw [zpow_natCast]⟩⟩
    rw [hm, hx, pow_succ', Perm.mul_apply]

/-- A second circle in the surface of a circle makes it long. -/
theorem isLongCircle_of_endLinked (hw : w ∈ vert) (hk : C.kind w = .lake) {u : Fin C.size}
    (hu : C.EndLinked vert w u) (huk : C.kind u = .lake)
    (hus : ¬ C.boundaryNext.SameCycle w u) : C.IsLongCircle w := by
  classical
  set g := h.componentPartner hw
  set t := h.componentTurn hw * g
  obtain ⟨c, hglued, hfree⟩ := exists_potential_of_eqvGen g t
    (h.componentPartner_componentPartner hw) ((h.componentPartner_eq_self_iff hw _).2 hk)
    ((h.componentPartner_eq_self_iff hw ⟨u, hu⟩).2 huk) (h.eqvGen_component hw ⟨u, hu⟩)
  have hne : ∀ x : {v // C.EndLinked vert w v}, C.boundaryNext.SameCycle w x.1 → x ≠ ⟨u, hu⟩ :=
    fun x hx e => hus (by rw [e] at hx; exact hx)
  refine h.isLongCircle_of_component hw hk (fun x => Multiplicative.ofAdd (c x))
    (fun x hx => ?_) (fun x hx hs hxw => ?_) fun N hN => ?_
  · rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← ofAdd_sub, ← ofAdd_sub, ← ofAdd_add, hglued x hx,
      ofAdd_zero]
  · rw [← div_eq_mul_inv, ← ofAdd_sub, hfree x hx, if_neg fun e => hxw (congrArg Subtype.val e),
      if_neg (hne x hs), sub_self, ofAdd_zero]
  · rw [← div_eq_mul_inv, ← ofAdd_sub, hfree _ ((h.componentPartner_eq_self_iff hw _).2 hk),
      if_pos rfl, if_neg (hne _ (Perm.SameCycle.refl _ _)), sub_zero, ← ofAdd_zsmul, ← ofAdd_zero,
      EmbeddingLike.apply_eq_iff_eq] at hN
    simpa using hN

/-- **Each boundary circle of a useful product part is long.** -/
theorem isLongCircle (hU : C.IsUsefulBase vert h.toIsProductSet) (hw : w ∈ vert)
    (hk : C.kind w = .lake) : C.IsLongCircle w := by
  classical
  by_cases hcase : ∃ u, C.EndLinked vert w u ∧ C.kind u = .lake ∧ ¬ C.boundaryNext.SameCycle w u
  · obtain ⟨u, hu, huk, hus⟩ := hcase
    exact h.isLongCircle_of_endLinked hw hk hu huk hus
  push Not at hcase
  have hdis : ¬ C.EndLinked vert w (C.opposite w) := fun e => by
    obtain ⟨j, hj⟩ := hcase _ e ((C.kind_opposite w).trans hk)
    exact h.zpow_ne_opposite hw hk j hj
  rcases hU.disc with hχ | ⟨-, h8⟩
  · have hone : ∀ x, C.kind x.1 = .lake → (h.componentTurn hw * h.componentPartner hw).SameCycle
        ⟨w, endLinked_self w⟩ x := fun x hx => by
      obtain ⟨j, hj⟩ := hcase _ x.2 hx
      obtain ⟨y, hy, hs⟩ := h.exists_sameCycle_zpow hw hk j
      rwa [show x = y from Subtype.ext (hj.symm.trans hy.symm)]
    set g := h.componentPartner hw
    set t := h.componentTurn hw * g with ht
    have hτ : ∀ x, h.componentTurn hw (g x) = t x := fun x => rfl
    obtain ⟨ω, hsym, hzero, hsum, hω⟩ := exists_noncoboundary g t (h.componentTurn hw)
      (h.componentPartner_componentPartner hw) (w := ⟨w, endLinked_self w⟩)
      (h.card_le_of_baseEuler_nonpos hw hU.connected hdis hone hχ)
    obtain ⟨c, hglued, hfree, hord⟩ := exists_cover_potential g t (h.componentTurn hw) hτ
      (h.componentPartner_componentPartner hw) ((h.componentPartner_eq_self_iff hw _).2 hk)
      (h.eqvGen_component hw) ω hsym hzero hsum hω
    exact h.isLongCircle_of_component hw hk c hglued
      (fun x hx _ hxw => hfree x hx fun e => hxw (congrArg Subtype.val e)) hord
  · refine .inl ?_
    let S := {u | C.mark u = true ∧ C.boundaryNext.SameCycle w u}.toFinset
    refine ⟨S, ?_, fun u hu => by simpa [S] using hu⟩
    have hsub : {d ∈ vert | C.kind d = .lake ∧ C.mark d = true} ⊆ S ∪ S.image C.boundaryMate := by
      intro d hd
      obtain ⟨hdv, hdk, hdm⟩ := Finset.mem_filter.1 hd
      rcases h.endLinked_or_opposite hU.connected hw hdv with e | e
      · exact Finset.mem_union_left _ (by simp [S, hdm, hcase _ e hdk])
      · obtain ⟨j, hj⟩ := hcase _ e ((C.kind_opposite d).trans hdk)
        refine Finset.mem_union_right _ (Finset.mem_image.2
          ⟨(C.boundaryNext ^ (j - 1)) w, ?_, ?_⟩)
        · have hm : C.boundaryMate ((C.boundaryNext ^ (j - 1)) w) = d := by
            rw [← h.opposite_zpow hw hk, hj, h.opposite_opposite d hdv]
          simp only [S, Set.mem_toFinset, Set.mem_ofPred_eq]
          exact ⟨by rw [← mark_boundaryMate, hm, hdm], ⟨j - 1, rfl⟩⟩
        · rw [← h.opposite_zpow hw hk, hj, h.opposite_opposite d hdv]
    have := Finset.card_le_card hsub
    have := Finset.card_union_le S (S.image C.boundaryMate)
    have := S.card_image_le (f := C.boundaryMate)
    rw [verticalMarks] at h8
    omega

/-- **A null walk with at most three crossings in a useful product part is trivial.** -/
theorem isTrivialWalk_of_isUsefulBase (hU : C.IsUsefulBase vert h.toIsProductSet)
    {l : List (Fin C.size)} (hl : C.IsWalk l) (hmem : ∀ d ∈ l, h.dartSet d)
    (hc : l.countP C.mark ≤ 3) (hpi : C.piValue l = 1) : C.IsTrivialWalk l :=
  h.isTrivialWalk (fun _ hw hk => h.isLongCircle hU hw hk) hl hmem hc hpi

end IsProductPart

end NormalSurfaces.Knottedness.PatternedComplex
