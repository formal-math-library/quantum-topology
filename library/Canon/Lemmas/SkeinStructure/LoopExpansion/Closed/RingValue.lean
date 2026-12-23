/-
The pairing over the rings of a marked diagram as a closed value.
-/
import Canon.Lemmas.Jacobi.SymmetrizationAll
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.Pairing
import Canon.Lemmas.SkeinStructure.LoopExpansion.PairingMatchings

/-!
# The pairing over the rings of a marked diagram

A diagram with marks on its edges and legs at `m` rings stands for a series of diagrams with legs
at the rings and at one colour more. Its pairing over the rings with the weights `a` has, as
part with a given number of loops, the closed value of the marked graph with the diagonal
covariance `2 a`.

## Main definitions

* `SkeinStructure.LoopExpansion.ringExpand`: the series of a marked diagram at the rings.

## Main results

* `SkeinStructure.LoopExpansion.loopComponent_pairRings_ringExpand`: for given numbers of struts.
* `SkeinStructure.LoopExpansion.loopComponent_ringPairing_ringExpand`: the whole pairing.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.GaussianParts

namespace SkeinStructure.LoopExpansion

variable {k : Type*} [Field k] {m : ℕ}

/-- The series of a marked diagram with legs at the rings, in the space of the sites of a
presentation. -/
def ringExpand (T : TangleDiagram (Fin m)) (f : HalfEdge T.V T.L → PowerSeries k) (d : ℕ) :
    TangleSpace k (ringKinds m SiteKind.asterisk SiteKind.asterisk) :=
  TangleSpace.castKinds k (ringKinds_asterisk (m := m) SiteKind.asterisk).symm
    (Beads.expand k (fun _ => SiteKind.asterisk) T f d)

/-- The value of the series of a marked diagram. -/
theorem ringExpand_eq_sum (T : TangleDiagram (Fin m)) (f : HalfEdge T.V T.L → PowerSeries k)
    (d : ℕ) :
    ringExpand T f d = ∑ n ∈ Beads.degreeSet T d, (∏ h, PowerSeries.coeff (n h) (f h)) •
      TangleSpace.of k (ringKinds m SiteKind.asterisk SiteKind.asterisk) (Beads.attach T n) := by
  rw [ringExpand, Beads.expand, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, Beads.term, TangleSpace.castKinds_of]

/-- The number of legs at a site. -/
theorem numLegs_eq_card_filter {S : Type} [DecidableEq S] (T : TangleDiagram S) (s : S) :
    T.numLegs s = (Finset.univ.filter fun x => T.site x = s).card := by
  rw [TangleDiagram.numLegs, ← List.toFinset_card_of_nodup (T.legs_nodup s)]
  refine congrArg Finset.card (Finset.ext fun x => ?_)
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => T.site_eq_of_mem h, fun h => h ▸ T.mem_legs_site x⟩

variable {T : TangleDiagram (Fin m)}

/-- The site of an old leg of a diagram with legs attached. -/
theorem site_attach_inl (n : HalfEdge T.V T.L → ℕ) (l : T.L) :
    (Beads.attach T n).site (Sum.inl l) = some (T.site l) :=
  TangleDiagram.site_eq_of_mem _ (List.mem_map_of_mem (T.mem_legs_site l))

/-- The site of a new leg. -/
theorem site_attach_inr (n : HalfEdge T.V T.L → ℕ) (β : Beads.Bead n) :
    (Beads.attach T n).site (Sum.inr β) = none :=
  TangleDiagram.site_eq_of_mem _ (List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ β)))

variable [CharZero k]

/-- **For given numbers of struts** the pairing over the rings is, in each number of loops, the
sum of the closed values over the pairings of the legs inside the rings. -/
theorem loopComponent_pairRings_ringExpand (ℓ : ℕ) (T : TangleDiagram (Fin m))
    (f : HalfEdge T.V T.L → PowerSeries k) (r : Fin m → ℕ) (d : ℕ) :
    loopComponent k ℓ (pairRings SiteKind.asterisk (Or.inl rfl) r (ringExpand T f d)) =
      if (∀ i, T.numLegs i = 2 * r i) ∧ T.degree ≤ d then
        (∏ i, ((2 : k) ^ r i * ((r i).factorial : k))) •
          ∑ q : LegPairs T.L with (∀ l, q.1 l ≠ l) ∧ ∀ l, T.site (q.1 l) = T.site l,
            closedValue k ℓ T.graph q f (d - T.degree)
      else 0 := by
  classical
  rw [ringExpand_eq_sum, map_sum, map_sum]
  by_cases hd : T.degree ≤ d
  swap
  · rw [if_neg fun h => hd h.2]
    exact Finset.sum_eq_zero fun n hn => absurd (Beads.mem_degreeSet.1 hn) (by omega)
  by_cases hr : ∀ i, T.numLegs i = 2 * r i
  swap
  · rw [if_neg fun h => hr h.1]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [map_smul, pairRings_of_eq_zero r (Beads.attach T n) (fun h => hr fun i =>
      (Beads.numLegs_attach_some T n i).symm.trans (h i)), smul_zero, map_zero]
  rw [if_pos ⟨hr, hd⟩]
  simp only [closedValue]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr ?_ fun n _ => ?_
  · ext n
    simp only [Beads.mem_degreeSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun h => ⟨fun x => ?_, by omega⟩, fun h => by omega⟩
    have := Finset.single_le_sum (fun i _ => Nat.zero_le (n i)) (Finset.mem_univ x)
    omega
  rw [map_smul, pairRings_of_eq_sum r (Beads.attach T n) (fun i =>
    (Beads.numLegs_attach_some T n i).trans (hr i)), map_smul, map_smul, map_sum,
    ← Finset.smul_sum, smul_comm]
  refine congrArg (fun x : OpenSpace k => _ • _ • x) ?_
  let lift : LegPairs T.L → LegPairs (Beads.attach T n).L := fun q =>
    ⟨Sum.map q.1 id, Sum.rec (fun l => congrArg Sum.inl (q.2 l)) fun _ => rfl⟩
  symm
  refine Finset.sum_bij (fun q _ => lift q) (fun q hq => ?_) (fun q _ q' _ h => ?_)
    (fun p hp => ?_) fun q _ => rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    refine ⟨?_, ?_⟩ <;> rintro (l | β)
    · refine iff_of_false (fun e => hq.1 l (Sum.inl_injective e)) ?_
      rw [site_attach_inl]
      exact Option.some_ne_none _
    · exact iff_of_true rfl (site_attach_inr n β)
    · change (Beads.attach T n).site (Sum.inl (q.1 l)) = _
      rw [site_attach_inl, site_attach_inl, hq.2]
    · rfl
  · refine Subtype.ext (funext fun l => Sum.inl_injective (β := Beads.Bead n) ?_)
    exact congrFun (congrArg Subtype.val h) (Sum.inl l)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hleg : ∀ l, ∃ l', p.1 (Sum.inl l) = Sum.inl l' ∧ T.site l' = T.site l := fun l => by
      have h := hp.2 (Sum.inl l)
      rcases hx : p.1 (Sum.inl l) with l' | β
      · rw [hx, site_attach_inl, site_attach_inl] at h
        exact ⟨l', rfl, Option.some_injective _ h⟩
      · rw [hx, site_attach_inl, site_attach_inr] at h
        exact absurd h.symm (Option.some_ne_none _)
    choose σ hσ hsite using hleg
    refine ⟨⟨σ, fun l => Sum.inl_injective (β := Beads.Bead n)
      ((hσ (σ l)).symm.trans ((congrArg p.1 (hσ l).symm).trans (p.2 (Sum.inl l))))⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun l e => ?_, hsite⟩
      have h := (hp.1 (Sum.inl l)).1 (by rw [hσ, e])
      rw [site_attach_inl] at h
      exact Option.some_ne_none _ h
    · refine Subtype.ext (funext ?_)
      rintro (l | β)
      · exact (hσ l).symm
      · exact ((hp.1 (Sum.inr β)).2 (site_attach_inr n β)).symm

/-- A colour that a pairing without free legs keeps is that of twice as many legs as pairs. -/
theorem card_filter_eq_two_mul {L : Type*} [Fintype L] [DecidableEq L] {ι : Type*} [DecidableEq ι]
    (c : L → ι) {q : LegPairs L} (hq : ∀ l, q.1 l ≠ l) (hc : ∀ l, c (q.1 l) = c l) (i : ι) :
    (Finset.univ.filter fun l => c l = i).card =
      2 * (Finset.univ.filter fun z : movedPairs q.1 => c z.1.out.1 = i).card := by
  have hends : ∀ x, c (pairEnds q x).1 = c x.1.1.out.1 := fun x => by
    rcases x with ⟨z, _ | _⟩
    · rfl
    · exact hc _
  rw [mul_comm, ← Fintype.card_bool, ← Finset.card_univ (α := Bool), ← Finset.card_product]
  refine (Finset.card_bij (fun x _ => (pairEnds q x).1) (fun x hx => ?_) (fun x _ y _ e =>
    (pairEnds q).injective (Subtype.ext e)) fun l hl =>
    ⟨(pairEnds q).symm ⟨l, hq l⟩, ?_, ?_⟩).symm
  · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true, true_and] at hx ⊢
    rw [hends, hx]
  · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true, true_and] at hl ⊢
    rw [← hends, Equiv.apply_symm_apply, hl]
  · rw [Equiv.apply_symm_apply]

/-- A pairing inside the colours has, for a diagonal matrix, the product of the entries to the
numbers of pairs as weight. -/
theorem pairWeight_diagonal {L : Type*} [Fintype L] [DecidableEq L] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : ι → k) (c : L → ι) {q : LegPairs L} (hq : ∀ l, q.1 l ≠ l)
    (hc : ∀ l, c (q.1 l) = c l) {r : ι → ℕ}
    (hr : ∀ i, (Finset.univ.filter fun l => c l = i).card = 2 * r i) :
    Jacobi.GaussianParts.pairWeight (symEntry (Matrix.diagonal b) c) q.1 = ∏ i, b i ^ r i := by
  classical
  set rep : movedPairs q.1 → ι := fun z => c z.1.out.1 with hrep
  have hcard : ∀ i, (Finset.univ.filter fun z => rep z = i).card = r i := fun i =>
    Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
      ((card_filter_eq_two_mul c hq hc i).symm.trans (hr i))
  rw [Jacobi.GaussianParts.pairWeight, ← Finset.prod_coe_sort]
  calc ∏ z : movedPairs q.1, symEntry (Matrix.diagonal b) c z.1
      = ∏ z : movedPairs q.1, b (rep z) := Finset.prod_congr rfl fun z _ => by
        obtain ⟨hz, -⟩ := eq_mk_out_of_mem q z.2
        conv_lhs => rw [← hz]
        rw [symEntry_mk (Matrix.isSymm_diagonal b), hc, Matrix.diagonal_apply_eq]
    _ = _ := by
      rw [← Finset.prod_fiberwise (g := rep)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_congr rfl (fun z hz => by rw [(Finset.mem_filter.1 hz).2]),
        Finset.prod_const, hcard]

/-- A pairing that leaves the colours has, for a diagonal matrix, no weight. -/
theorem pairWeight_diagonal_eq_zero {L : Type*} [Fintype L] [DecidableEq L] {ι : Type*}
    [DecidableEq ι] (b : ι → k) (c : L → ι) {q : LegPairs L} {l : L} (hl : q.1 l ≠ l)
    (hc : c (q.1 l) ≠ c l) :
    Jacobi.GaussianParts.pairWeight (symEntry (Matrix.diagonal b) c) q.1 = 0 := by
  refine Finset.prod_eq_zero (mk_mem_movedPairs hl) ?_
  rw [symEntry_mk (Matrix.isSymm_diagonal b), Matrix.diagonal_apply_ne' _ hc]

/-- **The pairing over the rings of a marked diagram** is, in each number of loops, the closed
value of its graph with the covariance `2 a`; the degree of the diagram drops to that of its
trivalent vertices. -/
theorem loopComponent_ringPairing_ringExpand (ℓ : ℕ) (T : TangleDiagram (Fin m))
    (f : HalfEdge T.V T.L → PowerSeries k) (a : Fin m → k) {N : ℕ}
    (hN : ∀ i, T.numLegs i ≤ 2 * N + 1) (d : ℕ) :
    loopComponent k ℓ (ringPairing SiteKind.asterisk (Or.inl rfl) a N d (ringExpand T f)) =
      if Fintype.card T.V / 2 ≤ d then
        pairValue ℓ (Matrix.diagonal fun i => 2 * a i) T.graph T.site f
          (d - Fintype.card T.V / 2)
      else 0 := by
  classical
  simp only [ringPairing_apply, map_sum, map_smul, loopComponent_pairRings_ringExpand]
  by_cases heven : ∀ i, Even (T.numLegs i)
  swap
  · obtain ⟨i, hi⟩ := not_forall.1 heven
    rw [Finset.sum_eq_zero fun r _ => by
      rw [if_neg fun h => hi ⟨r i, (h.1 i).trans (two_mul _)⟩, smul_zero]]
    split_ifs
    · refine (Finset.sum_eq_zero fun q hq => ?_).symm
      obtain ⟨l, hl⟩ : ∃ l, T.site (q.1 l) ≠ T.site l := by
        by_contra hc
        refine hi ?_
        rw [numLegs_eq_card_filter]
        have hq' := (Finset.mem_filter.1 hq).2
        push Not at hc
        rw [card_filter_eq_two_mul _ hq' hc]
        exact even_two_mul _
      rw [pairWeight_diagonal_eq_zero _ _ ((Finset.mem_filter.1 hq).2 l) hl, zero_smul]
    · rfl
  set r : Fin m → ℕ := fun i => T.numLegs i / 2 with hrdef
  have hr : ∀ i, T.numLegs i = 2 * r i := fun i => (Nat.two_mul_div_two_of_even (heven i)).symm
  have hmem : r ∈ Fintype.piFinset fun _ : Fin m => Finset.range (N + 1) :=
    Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (by have := hr i; have := hN i; omega)
  rw [Finset.sum_eq_single r (fun s _ hs => by
    rw [if_neg fun h => hs (funext fun i => by have := h.1 i; have := hr i; omega),
      smul_zero]) fun h => absurd hmem h]
  have hdeg : T.degree = Fintype.card T.V / 2 + ∑ i, r i := by
    have hL : Fintype.card T.L = 2 * ∑ i, r i := by
      rw [Finset.mul_sum, ← Finset.card_univ,
        Finset.card_eq_sum_card_fiberwise (f := T.site) (t := Finset.univ) (fun _ _ =>
          Finset.mem_coe.2 (Finset.mem_univ _))]
      exact Finset.sum_congr rfl fun i _ => (numLegs_eq_card_filter T i).symm.trans (hr i)
    rw [TangleDiagram.degree, hL]
    omega
  by_cases hd : Fintype.card T.V / 2 ≤ d
  swap
  · rw [if_neg hd, if_neg fun h => hd (by omega), smul_zero]
  rw [if_pos hd, if_pos ⟨hr, by omega⟩, show d + ∑ i, r i - T.degree = d - Fintype.card T.V / 2 by
    omega, smul_smul, pairValue, Finset.smul_sum]
  have hw : pairWeight a r * ∏ i, ((2 : k) ^ r i * ((r i).factorial : k)) =
      ∏ i, (2 * a i) ^ r i := by
    rw [pairWeight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : ((r i).factorial : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [mul_pow]
    field_simp
  refine Finset.sum_subset_zero_on_sdiff (fun q hq => ?_) (fun q hq => ?_) fun q hq => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact hq.1
  · simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
      not_forall] at hq
    obtain ⟨l, hl⟩ := hq.2 hq.1
    rw [pairWeight_diagonal_eq_zero _ _ (hq.1 l) hl, zero_smul]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [hw, pairWeight_diagonal _ _ hq.1 hq.2 fun i =>
      (numLegs_eq_card_filter T i).symm.trans (hr i)]

end SkeinStructure.LoopExpansion

end
