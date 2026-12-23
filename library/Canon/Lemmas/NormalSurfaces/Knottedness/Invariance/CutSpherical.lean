/-
The cells of the complex cut along a pattern are balls.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CellSurface
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CutCell
import Canon.Lemmas.NormalSurfaces.Knottedness.RunPattern
import Canon.Lemmas.NormalSurfaces.Knottedness.TruncateCells
import Canon.Lemmas.NormalSurfaces.Pattern.FlagStep
import Canon.Lemmas.Perm.CycleCount
import Canon.Lemmas.StateCircles.TwoCycles

/-!
# Cutting keeps spherical cells

The arcs of a region do not cross, so each of them splits the cycle of places on which it lies,
and each closed curve of a pattern gives two new lakes and at most one new cell. With the trivalent
corners this makes the Euler characteristic of the cut cells at least twice their number; it is
never more.

## Main results

* `NormalSurfaces.Knottedness.two_mul_card_cycles_add_card_le`: transpositions that do not cross
  split cycles.
* `PatternedComplex.IsSpherical.cut`: cutting keeps spherical cells.
-/

open Equiv Equiv.Perm

namespace NormalSurfaces.Knottedness

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Transpositions that do not cross split cycles.** Let an involution `τ` exchange the ends of
chords, such that from each end `σ` leads only into a set free of the two ends and kept by `τ`, or
to the other end. Then every chord adds a cycle. -/
theorem two_mul_card_cycles_add_card_le (σ τ : Perm X) (hτ : ∀ x, τ (τ x) = x)
    (h : ∀ x, τ x ≠ x → ∃ I : Set X, x ∉ I ∧ τ x ∉ I ∧
      (∀ y, y = x ∨ y ∈ I → σ y ∈ I ∨ σ y = τ x) ∧ ∀ y ∈ I, τ y ∈ I) :
    2 * Nat.card (Quotient (SameCycle.setoid σ)) + {x | τ x ≠ x}.toFinset.card ≤
      2 * Nat.card (Quotient (SameCycle.setoid (τ * σ))) := by
  induction hn : {x | τ x ≠ x}.toFinset.card using Nat.strong_induction_on generalizing τ with
  | _ n ih =>
    by_cases hex : ∃ x, τ x ≠ x
    · obtain ⟨x, hx⟩ := hex
      obtain ⟨I, hxI, hτI, hσI, hkeep⟩ := h x hx
      set τ' := swap x (τ x) * τ with hτ'
      have h0 : τ' x = x := by simp [hτ']
      have h1 : τ' (τ x) = τ x := by simp [hτ', hτ]
      have h2 : ∀ y, y ≠ x → y ≠ τ x → τ' y = τ y := fun y hy hy' => by
        rw [hτ', mul_apply, swap_apply_of_ne_of_ne]
        · exact fun e => hy' (by rw [← e, hτ])
        · exact fun e => hy (τ.injective e)
      have hinv : ∀ y, τ' (τ' y) = y := fun y => by
        by_cases hy : y = x
        · rw [hy, h0, h0]
        by_cases hy' : y = τ x
        · rw [hy', h1, h1]
        rw [h2 y hy hy', h2 (τ y) (fun e => hy' (by rw [← e, hτ])) fun e => hy (τ.injective e),
          hτ]
      have hset :
          {y | τ' y ≠ y}.toFinset = ({y | τ y ≠ y}.toFinset.erase x).erase (τ x) := by
        ext y
        by_cases hy : y = x
        · simp [hy, h0]
        by_cases hy' : y = τ x
        · simp [hy', h1]
        simp [hy, hy', h2 y hy hy']
      have hcard : {y | τ' y ≠ y}.toFinset.card + 2 = n := by
        have hx1 : x ∈ {y | τ y ≠ y}.toFinset := by simpa using hx
        have hx2 : τ x ∈ {y | τ y ≠ y}.toFinset.erase x := by simp [hx, hτ, Ne.symm hx]
        have e1 := Finset.card_erase_add_one hx1
        have e2 := Finset.card_erase_add_one hx2
        rw [hset, ← hn]
        omega
      have ih' := ih _ (by omega) τ' hinv (fun z hz => ?_) rfl
      · have hcyc : (τ' * σ).SameCycle x (τ x) := by
          by_contra hno
          have key : ∀ m : ℕ, ((τ' * σ) ^ (m + 1)) x ∈ I := by
            intro m
            have step : ∀ y, y = x ∨ y ∈ I → (τ' * σ).SameCycle x y →
                (τ' * σ) y ∈ I := fun y hy hc => by
              rcases hσI y hy with e | e
              · rw [mul_apply, h2 _ (fun e' => hxI (e' ▸ e)) fun e' => hτI (e' ▸ e)]
                exact hkeep _ e
              · exact absurd (by simpa [mul_apply, e, h1] using hc.apply_right) hno
            induction m with
            | zero =>
              rw [zero_add, pow_one]
              exact step x (Or.inl rfl) (SameCycle.refl _ _)
            | succ m ihm =>
              rw [pow_succ', mul_apply]
              exact step _ (Or.inr ihm) ⟨(m + 1 : ℕ), by rw [zpow_natCast]⟩
          have hpos := orderOf_pos (τ' * σ)
          apply hxI
          have := key (orderOf (τ' * σ) - 1)
          rwa [Nat.sub_add_cancel hpos, pow_orderOf_eq_one, one_apply] at this
        have e : τ * σ = swap x (τ x) * (τ' * σ) := by
          rw [hτ', ← mul_assoc, ← mul_assoc, swap_mul_self, one_mul]
        rw [e, card_cycles_swap_mul_of_sameCycle _ hcyc (Ne.symm hx)]
        omega
      · have hz0 : z ≠ x := fun e => hz (by rw [e, h0])
        have hz1 : z ≠ τ x := fun e => hz (by rw [e, h1])
        have e := h2 z hz0 hz1
        rw [e] at hz ⊢
        obtain ⟨J, hJ₁, hJ₂, hJ₃, hJ₄⟩ := h z hz
        refine ⟨J, hJ₁, hJ₂, hJ₃, fun y hy => ?_⟩
        by_cases hy0 : y = x
        · rwa [hy0, h0, ← hy0]
        by_cases hy1 : y = τ x
        · rwa [hy1, h1, ← hy1]
        rw [h2 y hy0 hy1]
        exact hJ₄ y hy
    · simp only [ne_eq, not_exists, not_not] at hex
      obtain rfl : n = 0 := by rw [← hn, Finset.card_eq_zero]; ext y; simp [hex y]
      rw [show τ = 1 from Equiv.ext hex, one_mul, add_zero]

namespace PatternedComplex

open Function StateCircles

variable {C : PatternedComplex}

variable (P : C.Pattern)

namespace Pattern

/-- The arcs as a permutation of the places. -/
noncomputable def arcPlace : Perm (Place P.count) :=
  P.arc.viaFintypeEmbedding ⟨Point.place, Pattern.place_injective⟩

/-- The arcs at a point. -/
theorem arcPlace_place (p : Point P.count) : P.arcPlace p.place = (P.arc p).place :=
  Perm.viaFintypeEmbedding_apply_image P.arc ⟨Point.place, Pattern.place_injective⟩ p

/-- Tails of darts are no ends of arcs. -/
theorem arcPlace_of_eq_zero {x : Place P.count} (h : x.2.1 = 0) : P.arcPlace x = x := by
  refine Perm.viaFintypeEmbedding_apply_notMem_range P.arc
    ⟨Point.place, Pattern.place_injective⟩ ?_
  rintro ⟨p, rfl⟩
  exact Nat.succ_ne_zero p.2.1 h

/-- **The regions divided by the arcs**: at least one more for each arc. -/
theorem two_mul_card_regions_add_le {σ : Perm (Place P.count)}
    (hσ : ∀ x, σ x = succPlace P.count x) :
    2 * Nat.card (Quotient (Perm.SameCycle.setoid C.next)) + Nat.card (Point P.count) ≤
      2 * Nat.card (Quotient (Perm.SameCycle.setoid (P.arcPlace * σ))) := by
  classical
  have hreg : ∀ x y, σ.SameCycle x y → C.next.SameCycle x.1 y.1 := fun x y h => by
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    rw [Perm.coe_pow,
      show (σ : Place P.count → Place P.count) = succPlace P.count from funext hσ]
    exact sameRegion_iterate_succPlace x n
  have hF : Nat.card (Quotient (Perm.SameCycle.setoid C.next)) ≤
      Nat.card (Quotient (Perm.SameCycle.setoid σ)) := by
    refine Nat.card_le_card_of_surjective (Quotient.map' Sigma.fst hreg) fun q => ?_
    induction q using Quotient.inductionOn' with
    | h d => exact ⟨Quotient.mk'' ⟨d, 0⟩, rfl⟩
  have hinv : ∀ x, P.arcPlace (P.arcPlace x) = x := fun x => by
    rcases eq_zero_or_exists_place x with h | ⟨p, rfl⟩
    · rw [P.arcPlace_of_eq_zero h, P.arcPlace_of_eq_zero h]
    · rw [P.arcPlace_place, P.arcPlace_place, P.arc_arc]
  have hmoved : ({x | P.arcPlace x ≠ x}.toFinset).card = Nat.card (Point P.count) := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
      ← Finset.card_image_of_injective _ (Pattern.place_injective (count := P.count))]
    congr 1
    ext x
    rcases eq_zero_or_exists_place x with h | ⟨p, rfl⟩
    · simp only [Set.mem_toFinset, Set.mem_ofPred_eq, P.arcPlace_of_eq_zero h, ne_eq,
        not_true, Finset.mem_image, Finset.mem_univ, true_and, false_iff, not_exists]
      rintro p rfl
      simp [Point.place] at h
    · simp only [Set.mem_toFinset, Set.mem_ofPred_eq, P.arcPlace_place, Finset.mem_image,
        Finset.mem_univ, true_and, exists_apply_eq_apply, iff_true]
      exact fun e => P.arc_ne p (Pattern.place_injective e)
  have key := two_mul_card_cycles_add_card_le σ P.arcPlace hinv fun x hx => by
    obtain h | ⟨p, rfl⟩ := eq_zero_or_exists_place x
    · exact absurd (P.arcPlace_of_eq_zero h) hx
    rw [P.arcPlace_place]
    have hne : p.place ≠ (P.arc p).place := fun e =>
      P.arc_ne p (Pattern.place_injective e).symm
    refine ⟨{y | Between p.place (P.arc p).place y}, ?_, ?_, ?_, ?_⟩
    · rintro ⟨k, hk, hkp, hkq⟩
      obtain ⟨n, hn⟩ := exists_iterate_succPlace_eq (x := p.place) (y := (P.arc p).place)
        (P.sameRegion_arc p)
      refine hkq (n % k) (Nat.mod_lt n hk).le ?_
      rw [IsPeriodicPt.iterate_mod_apply (hkp : IsPeriodicPt _ k p.place), hn]
    · rintro ⟨k, hk, hkq, h⟩
      exact h k le_rfl hkq
    · intro y hy
      rw [hσ]
      refine or_iff_not_imp_right.2 fun hne' => ?_
      rcases hy with rfl | ⟨k, hk, rfl, hkq⟩
      · refine ⟨1, one_pos, rfl, fun j hj => ?_⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
        exacts [hne, hne']
      · refine ⟨k + 1, by omega, iterate_succ_apply' _ _ _, fun j hj => ?_⟩
        rcases Nat.lt_or_ge j (k + 1) with h | h
        · exact hkq j (by omega)
        · rw [show j = k + 1 by omega, iterate_succ_apply']
          exact hne'
    · intro y hy
      obtain h | ⟨q, rfl⟩ := eq_zero_or_exists_place y
      · rwa [P.arcPlace_of_eq_zero h]
      · rw [P.arcPlace_place]
        exact P.between_arc p q hy
  rw [hmoved] at key
  omega

/-- **The regions of the cut complex**: the divided old regions and two lakes for each curve. -/
theorem card_regions_cut_ge {σ : Perm (Place P.count)}
    (hσ : ∀ x, σ x = succPlace P.count x) :
    Nat.card (Quotient (Perm.SameCycle.setoid (P.arcPlace * σ))) +
        2 * numCircles P.flipPoint P.arc ≤
      Nat.card (Quotient (Perm.SameCycle.setoid (C.cut P).next)) := by
  classical
  rw [← card_sameCycle_quotient P.flipPoint_flipPoint
    (fun p e => C.flip_ne p.1 (by simpa using congrArg Sigma.fst e)) P.arc_arc P.arc_ne,
    ← Nat.card_sum]
  let φ : P.CutDart → Quotient (Perm.SameCycle.setoid (P.arcPlace * σ)) ⊕
      Quotient (Perm.SameCycle.setoid (P.arc * P.flipPoint))
    | .seg x => .inl (Quotient.mk _ x)
    | .along p => .inl (Quotient.mk _ (P.arc p).place)
    | .beside p => .inr (Quotient.mk _ p)
  have hφ : ∀ u, φ (P.cutNext u) = φ u := by
    rintro (x | p | p)
    · by_cases h : x.2.1 < P.count x.1
      · rw [P.cutNext_seg_eq_along (q := ⟨x.1, ⟨x.2.1, h⟩⟩) rfl rfl]
        refine congrArg Sum.inl (Quotient.sound (Perm.SameCycle.symm ⟨1, ?_⟩))
        rw [zpow_one, Perm.mul_apply, hσ, succPlace, dif_pos h, ← P.arcPlace_place]
        exact congrArg P.arcPlace (Place.ext_val rfl rfl)
      · have := x.2.2
        rw [P.cutNext_seg_eq_seg (y := ⟨C.next x.1, 0⟩) (by omega) rfl rfl]
        refine congrArg Sum.inl (Quotient.sound (Perm.SameCycle.symm ⟨1, ?_⟩))
        rw [zpow_one, Perm.mul_apply, hσ, succPlace, dif_neg h, P.arcPlace_of_eq_zero rfl]
    · rfl
    · exact congrArg Sum.inr (Quotient.sound (Perm.SameCycle.symm ⟨1, rfl⟩))
  have hcyc : ∀ d e, (C.cut P).next.SameCycle d e →
      φ ((cutEquiv P).symm d) = φ ((cutEquiv P).symm e) := fun d e h => by
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, ih]
      obtain ⟨w, hw⟩ := (cutEquiv P).surjective (((C.cut P).next ^ n) d)
      rw [← hw, cut_next, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hφ]
  refine Nat.card_le_card_of_surjective (Quotient.lift _ hcyc) ?_
  rintro (q | q) <;> induction q using Quotient.inductionOn with | _ x => ?_
  · exact ⟨Quotient.mk _ (cutEquiv P (.seg x)), by simp [φ]⟩
  · exact ⟨Quotient.mk _ (cutEquiv P (.beside x)), by simp [φ]⟩

/-- **The cells of the cut complex**: at most one more for each curve. -/
theorem card_cells_cut_le :
    numCircles (C.cut P).rot (C.cut P).flip ≤
      numCircles C.rot C.flip + numCircles P.flipPoint P.arc := by
  let s : Quotient (circleSetoid P.flipPoint P.arc) → Quotient (C.cut P).cellSetoid :=
    fun e => Quotient.mk _ (cutEquiv P (.beside e.out))
  let t : Quotient (circleSetoid P.flipPoint P.arc) → Quotient (C.cut P).cellSetoid :=
    fun e => Quotient.mk _ (cutEquiv P (.beside (P.flipPoint e.out)))
  refine (Setoid.card_le_card_quotient_add_card_edges s t).trans (Nat.add_le_add_right ?_ _)
  set T := Relation.EqvGen.setoid fun a b => ∃ e, a = s e ∧ b = t e
  let F : P.CutDart → Quotient T := fun u => Quotient.mk _ (Quotient.mk _ (cutEquiv P u))
  have hF : ∀ {u v}, P.SameCutCell u v → F u = F v := fun h =>
    congrArg (Quotient.mk T) (Quotient.sound h)
  have hnext : ∀ r, F (.beside (P.flipPoint r)) = F (.beside (P.arc r)) := fun r => by
    have := hF (sameCutCell_cutNext (CutDart.beside (P.flipPoint r)))
    rwa [Pattern.cutNext, flipPoint_flipPoint] at this
  have hcurve : ∀ r, F (.beside r) = F (.beside (P.flipPoint r)) := by
    intro r
    let G : Point P.count → Prop := fun r => F (.beside r) = F (.beside (P.flipPoint r))
    have hle : circleSetoid P.flipPoint P.arc ≤ Setoid.ker G := by
      refine circleSetoid_le (fun r => propext ?_) fun r => propext ?_
      · simp only [G, flipPoint_flipPoint]
        exact eq_comm
      · have h₂ := hnext (P.arc r)
        rw [P.arc_arc] at h₂
        simp only [G, hnext r, h₂]
        exact eq_comm
    refine (iff_of_eq (hle (Quotient.exact (Quotient.out_eq (Quotient.mk _ r))))).1 ?_
    exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨_, rfl, rfl⟩)
  have hedge : ∀ d (i : ℕ) (hi : i ≤ P.count d),
      F (.seg ⟨d, ⟨i, by omega⟩⟩) = F (.seg ⟨d, 0⟩) := by
    intro d i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← ih (by omega)]
      exact ((hF (sameCutCell_seg_place ⟨d, ⟨i, hi⟩⟩)).trans (hcurve _).symm).trans
        (hF (sameCutCell_seg_beforePlace ⟨d, ⟨i, hi⟩⟩)).symm
  have hseg : ∀ x : Place P.count, F (.seg x) = F (.seg ⟨x.1, 0⟩) := fun x =>
    hedge x.1 x.2.1 (Nat.le_of_lt_succ x.2.2)
  have hle : C.cellSetoid ≤ Setoid.ker fun d => F (.seg ⟨d, 0⟩) := by
    refine circleSetoid_le (fun d => ?_) fun d => ?_
    · have hrot : P.cutNext (P.cutFlip (.seg ⟨d, 0⟩)) = .seg ⟨C.rot d, 0⟩ :=
        P.cutNext_seg_eq_seg (by simp [P.count_flip]) (C.next_flip d).symm rfl
      have := hF ((sameCutCell_cutFlip _).trans
        (sameCutCell_cutNext (P.cutFlip (.seg ⟨d, 0⟩))))
      rwa [hrot] at this
    · exact (hF (sameCutCell_cutFlip (CutDart.seg (⟨d, 0⟩ : Place P.count)))).trans (hseg _)
  refine Nat.card_le_card_of_surjective (Quotient.lift _ hle) fun q => ?_
  induction q using Quotient.inductionOn with
  | _ q =>
    induction q using Quotient.inductionOn with
    | _ e =>
      obtain ⟨u, rfl⟩ := (cutEquiv P).surjective e
      rcases u with x | p | p
      · exact ⟨Quotient.mk _ x.1, (hseg x).symm⟩
      · exact ⟨Quotient.mk _ p.1, ((hseg (P.gapBefore p)).symm.trans
          (hF (sameCutCell_seg_beforePlace p))).trans (hF (sameCutCell_along_beside p)).symm⟩
      · exact ⟨Quotient.mk _ p.1,
          (hseg (P.gapBefore p)).symm.trans (hF (sameCutCell_seg_beforePlace p))⟩

/-- The number of darts of the cut complex. -/
theorem size_cut : (C.cut P).size = C.size + 3 * Nat.card (Point P.count) := by
  have h : Nat.card (Place P.count) = C.size + Nat.card (Point P.count) := by
    simp [Nat.card_eq_fintype_card, Finset.sum_add_distrib, add_comm]
  calc (C.cut P).size = Nat.card P.CutDart := by
        rw [Nat.card_congr (cutEquiv P), Nat.card_fin]
    _ = _ := by rw [Nat.card_congr P.cutDartEquiv, Nat.card_sum, Nat.card_sum, h]; omega

end Pattern

/-- **Cutting keeps spherical cells.** -/
theorem IsSpherical.cut (hC : C.IsSpherical) : (C.cut P).IsSpherical := by
  have hd := FlagMove.defect_nonneg (C.cut P).isFlagSurface_cell
  simp only [FlagMove.defect, card_flagSetoid_cell, FlagSurface.eulerChar, numCircles_corner,
    numCircles_edge, numCircles_region] at hd
  let σ : Perm (Place P.count) :=
    Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (succPlace_injective P.count))
  have h₁ := P.two_mul_card_regions_add_le (σ := σ) fun _ => rfl
  have h₂ := P.card_regions_cut_ge (σ := σ) fun _ => rfl
  have h₃ := P.card_cells_cut_le
  have := P.size_cut
  have := size_eq_three_mul_corners (C := C)
  have := size_eq_two_mul_edges (C := C)
  have := size_eq_three_mul_corners (C := C.cut P)
  have := size_eq_two_mul_edges (C := C.cut P)
  unfold IsSpherical at hC ⊢
  omega

end PatternedComplex

end NormalSurfaces.Knottedness
