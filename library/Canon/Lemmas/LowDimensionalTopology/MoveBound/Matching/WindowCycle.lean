/-
A combination of tiles without boundary from a large window of squares.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.EuclideanWindow
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.WindowSides

/-!
# A cycle from a large window of squares

A window of good flags is mapped to the kinds of its tiles, with the heights as places in the
stacks.  There are at most `24 n ^ 2` kinds and `64 n ^ 2` breaks, so in a window of radius
`17600 n ^ 2 + 1` some integral combination of tiles of one sign has a coefficient sum that is not
zero while every function invariant along ladders and bigons sums to zero round it.  This is the
combinatorial part of Lackenby's Theorem 7.3.

## Main definitions

* `LowDimensionalTopology.Matching.Sheet.breakKinds`: the breaks, by kind and height.

## Main results

* `LowDimensionalTopology.Matching.Sheet.exists_tileSum_eq_zero`: **the combination of tiles**.
-/

namespace LowDimensionalTopology.Matching

open Equiv EuclideanWindow Finset

variable {n : ℕ} {R : Rim n}

namespace Sheet

variable (S : Sheet R) [NeZero n]

open Classical in
/-- The breaks in front of the turn after `β`, by kind and height. -/
noncomputable def breakKinds (β : S.Saddle → S.Saddle) (δ : ℤ) :
    Finset ({K // K ∈ S.tileKinds} × ℤ) :=
  letI := Fintype.ofFinite S.Saddle
  (univ.filter fun w : S.Saddle => β w ∈ S.turnBreaks δ ∧ S.IsTile w.1).attach.image
    fun w => (⟨S.tileKind w.1.1, S.tileKind_mem (mem_filter.1 w.2).2.2⟩, S.height w.1.1)

variable {S}

/-- The breaks of each direction are few. -/
theorem card_breakKinds_le (hS : S.NoGapChord) {δ : ℤ} (hδ : δ = 1 ∨ δ = -1)
    {β : S.Saddle → S.Saddle} (hβ : Function.Injective β) :
    (S.breakKinds β δ).card ≤ 16 * n ^ 2 := by
  classical
  let := Fintype.ofFinite S.Saddle
  rw [breakKinds]
  refine card_image_le.trans ?_
  rw [card_attach]
  calc _ ≤ (univ.filter fun w : S.Saddle => w ∈ S.turnBreaks δ).card := by
        refine card_le_card_of_injOn β (fun w hw => ?_) hβ.injOn
        rw [mem_coe, mem_filter] at hw ⊢
        exact ⟨mem_univ _, hw.2.1⟩
    _ ≤ _ := by
        have := card_turnBreaks_le (S := S) hS hδ
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
        exact this

/-- **From a window of radius `17600 n ^ 2 + 1`, a combination of tiles without boundary** whose
coefficients do not sum to zero. -/
theorem exists_tileSum_eq_zero (hS : S.NoGapChord) {ε : R.Flag S.pts → Bool}
    (hε₀ : ∀ u, ε (S.changeEnd u) = !ε u) (hε₁ : ∀ u, ε (R.changeSide S.pts u) = !ε u)
    (hε₂ : ∀ u, R.changePolygon S.pts u ≠ u → ε (R.changePolygon S.pts u) = !ε u)
    {r : ℕ} (hr : 17600 * n ^ 2 + 1 ≤ r) {x : S.Saddle}
    (hx : IsWindow S.pointTurn S.polyTurn S.IsGood r x) :
    ∃ (T : Finset S.Saddle) (c : S.Saddle → ℤ), (∀ u ∈ T, S.IsGood u ∧ ε u.1 = ε x.1) ∧
      ∑ u ∈ T, c u ≠ 0 ∧
      ∀ f, S.IsLadderInvariant ε f → ∑ u ∈ T, c u * S.tileSum f u = 0 := by
  classical
  set y := windowAt S.pointTurn S.polyTurn x with hy
  have hgood : ∀ w ∈ box (r : ℤ), S.IsGood (y w) := fun w hw =>
    hx w (mem_box.1 hw).1 (mem_box.1 hw).2
  have hup : ∀ w, y (w + (0, 1)) = stepUp S.pointTurn S.polyTurn (y w) := fun w => by
    rw [up_windowAt]; simp [y, Prod.add_def]
  have hright : ∀ w ∈ box (r : ℤ), y (w + (1, 0)) = stepRight S.pointTurn S.polyTurn (y w) :=
    fun w hw => by
      rw [IsGood.right_windowAt hx (mem_box.1 hw).1 (mem_box.1 hw).2]; simp [y, Prod.add_def]
  have hzero : ((0 : ℤ × ℤ)) ∈ box (r : ℤ) := mem_box.2 ⟨by simp, by simp⟩
  have hsign : ∀ w ∈ box (r : ℤ), ε (y w).1 = ε x.1 := fun w hw =>
    orientation_windowAt hε₀ hε₁ hε₂ hx hw
  -- the kinds of the window
  let P := {K // K ∈ S.tileKinds}
  let p : ℤ × ℤ → P := fun w => if h : S.IsTile (y w).1 then ⟨_, S.tileKind_mem h⟩
    else ⟨_, S.tileKind_mem (hgood 0 hzero).isTile⟩
  let i : ℤ × ℤ → ℤ := fun w => S.height (y w).1
  have hp : ∀ w ∈ box (r : ℤ), (p w).1 = S.tileKind (y w).1 := fun w hw => by
    simp [p, (hgood w hw).isTile]
  let Br : Finset (P × ℤ) := S.breakKinds S.polyTurn 1 ∪ S.breakKinds S.saddleSide (-1) ∪
    S.breakKinds S.endTurn (-1) ∪ S.breakKinds id 1
  have hBr : Br.card ≤ 64 * n ^ 2 := by
    have h₁ := card_breakKinds_le hS (Or.inl rfl) S.polyTurn.injective
    have h₂ := card_breakKinds_le hS (Or.inr rfl) S.saddleSide.injective
    have h₃ := card_breakKinds_le hS (Or.inr rfl) S.endTurn.injective
    have h₄ := card_breakKinds_le (S := S) hS (Or.inl rfl) (Function.injective_id)
    refine (card_union_le _ _).trans ?_
    refine (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) _).trans ?_
    omega
  have hPcard : Fintype.card P ≤ 24 * n ^ 2 := by
    rw [Fintype.card_coe]
    exact card_tileKinds_le hS
  -- a break seen from the window
  have hbreak : ∀ {z z'} {β : S.Saddle → S.Saddle} {δ : ℤ},
      S.breakKinds β δ ⊆ Br → z ∈ box (r : ℤ) → Clean p i Br z (i z' - i z) →
      ∀ w, β w ∈ S.turnBreaks δ → S.tileKind w.1 = S.tileKind (y z).1 →
        i z ≤ S.height w.1 → S.height w.1 < i z' → False := by
    intro z z' β δ hsub hz hc w hw hk h₁ h₂
    have hwt : S.IsTile w.1 := (hgood z hz).isTile.of_tileKind hk
    refine hc _ h₁ (by omega) (hsub ?_)
    rw [breakKinds]
    refine mem_image.2 ⟨⟨w, mem_filter.2 ⟨@mem_univ _ (Fintype.ofFinite _) _, hw, hwt⟩⟩,
      mem_attach _ _, ?_⟩
    exact Prod.ext (Subtype.ext ((hp z hz).trans hk.symm).symm) rfl
  -- the tiles next to two parallel ones are parallel
  have hFinv : ∀ u, S.pointTurn.symm u = S.saddleSide (S.pointTurn (S.saddleSide u)) := fun u =>
    S.pointTurn.symm_apply_eq.2 (pointTurn_saddleSide u).symm
  have hside : ∀ u, S.saddleSide (S.saddleSide u) = u := fun u =>
    Subtype.ext (S.isBorderedSurface.invol₁ u.1)
  have hend : ∀ u, S.endTurn (S.endTurn u) = u := fun u =>
    Subtype.ext (S.isBorderedSurface.invol₀ u.1)
  have hshift : ∀ z z' e, Adj z (z + e) → z ∈ box (r : ℤ) → z' ∈ box (r : ℤ) →
      z + e ∈ box (r : ℤ) → z' + e ∈ box (r : ℤ) → p z = p z' → i z ≤ i z' →
      Clean p i Br z (i z' - i z) →
      p (z + e) = p (z' + e) ∧ i (z' + e) - i (z + e) = i z' - i z := by
    intro z z' e hadj hz hz' hze hze' hpz hle hc
    have hk : S.tileKind (y z').1 = S.tileKind (y z).1 := by
      rw [← hp z hz, ← hp z' hz', hpz]
    suffices key : S.tileKind (y (z' + e)).1 = S.tileKind (y (z + e)).1 ∧
        i (z' + e) - i (z + e) = i z' - i z from
      ⟨Subtype.ext ((hp _ hze).trans (key.1.symm.trans (hp _ hze').symm)), key.2⟩
    have gen : ∀ {β β' α α' : S.Saddle → S.Saddle} {δ : ℤ}, (δ = 1 ∨ δ = -1) →
        S.Transports β δ → S.Transports β' δ → (∀ u, β' (β u) = u) → (∀ u, β (β' u) = u) →
        S.Transports α δ → (∀ u, S.IsGood u → S.IsGood (α' u)) → (∀ u, α' (α u) = u) →
        S.breakKinds β δ ⊆ Br →
        (∀ w ∈ box (r : ℤ), w + e ∈ box (r : ℤ) → y (w + e) = α (S.pointTurn (β (y w)))) →
        S.tileKind (y (z' + e)).1 = S.tileKind (y (z + e)).1 ∧
          i (z' + e) - i (z + e) = i z' - i z := by
      intro β β' α α' δ hδ hβ hβ' h₁ h₂ hα hα' h₃ hsub hstep
      have hF : ∀ w ∈ box (r : ℤ), w + e ∈ box (r : ℤ) → S.IsGood (S.pointTurn (β (y w))) :=
        fun w hw hwe => by
          have := hα' _ (hgood _ hwe)
          rwa [hstep w hw hwe, h₃] at this
      rcases shift_or_exists_mem_turnBreaks hS hδ hβ hβ' h₁ h₂ hα (hgood z hz) (hgood z' hz') hk
        hle (hF z hz hze) (hF z' hz' hze') with h | ⟨w, hw, hwk, ha, hb⟩
      · simp only [i, hstep z hz hze, hstep z' hz' hze']
        exact h
      · exact (hbreak hsub hz hc w hw hwk ha hb).elim
    rcases hadj with h | h | h | h
    · -- to the right
      obtain rfl : e = (1, 0) := add_left_cancel h
      refine gen (β := S.endTurn) (β' := S.endTurn) (α := S.saddleSide) (α' := S.saddleSide)
        (Or.inr rfl) (transports_endTurn hS) (transports_endTurn hS) hend hend
        (transports_saddleSide hS) (fun u hu => hu.saddleSide) hside ?_ ?_
      · exact fun a ha => mem_union_left _ (mem_union_right _ ha)
      · intro w hw _
        rw [hright w hw, stepRight, Perm.mul_apply, Perm.inv_def, Perm.inv_def, hFinv,
          coe_polyTurn_symm, Function.comp_apply, hside]
    · -- to the left
      obtain rfl : e = (-1, 0) := by
        obtain ⟨a, b⟩ := e
        simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h ⊢
        omega
      refine gen (β := id) (β' := id) (α := S.polyTurn) (α' := S.polyTurn.symm)
        (Or.inl rfl) transports_id transports_id (fun _ => rfl) (fun _ => rfl)
        (transports_polyTurn hS) (transports_polyTurn_symm hS).1 S.polyTurn.symm_apply_apply
        subset_union_right ?_
      intro w _ hwe
      have e' : w + (-1, 0) + (1, 0) = w := by
        rw [add_assoc]; simp
      have := hright _ hwe
      rw [e', stepRight, Perm.mul_apply, Perm.inv_def, Perm.inv_def] at this
      rw [id, this, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · -- upwards
      obtain rfl : e = (0, 1) := add_left_cancel h
      refine gen (β := S.polyTurn) (β' := S.polyTurn.symm) (α := id) (α' := id) (Or.inl rfl)
        (transports_polyTurn hS) (transports_polyTurn_symm hS) S.polyTurn.symm_apply_apply
        S.polyTurn.apply_symm_apply transports_id (fun _ h => h) (fun _ => rfl) ?_ ?_
      · exact fun a ha => mem_union_left _ (mem_union_left _ (mem_union_left _ ha))
      · intro w _ _
        rw [hup, stepUp, Perm.mul_apply, id]
    · -- downwards
      obtain rfl : e = (0, -1) := by
        obtain ⟨a, b⟩ := e
        simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h ⊢
        omega
      refine gen (β := S.saddleSide) (β' := S.saddleSide)
        (α := S.polyTurn.symm ∘ S.saddleSide) (α' := S.saddleSide ∘ S.polyTurn)
        (Or.inr rfl) (transports_saddleSide hS) (transports_saddleSide hS) hside hside
        ?_ (fun u hu => hu.polyTurn.saddleSide) ?_ ?_ ?_
      · simpa using (transports_polyTurn_symm hS).comp (Or.inr rfl) (transports_saddleSide hS)
      · intro u
        rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply, hside]
      · exact fun a ha => mem_union_left _ (mem_union_left _ (mem_union_right _ ha))
      · intro w _ _
        have := hup (w + (0, -1))
        rw [show w + (0, -1) + (0, 1) = w by rw [add_assoc]; simp, stepUp, Perm.mul_apply] at this
        rw [Function.comp_apply, ← hFinv, this, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  -- the representatives
  let rep : P → S.Saddle := fun K =>
    if h : ∃ z ∈ box (r : ℤ), p z = K then y h.choose else x
  have hrep : ∀ z ∈ box (r : ℤ), S.IsGood (rep (p z)) ∧ ε (rep (p z)).1 = ε x.1 ∧
      S.tileKind (rep (p z)).1 = S.tileKind (y z).1 := fun z hz => by
    have h : ∃ z' ∈ box (r : ℤ), p z' = p z := ⟨z, hz, rfl⟩
    obtain ⟨hz', he⟩ := h.choose_spec
    simp only [rep, dif_pos h]
    exact ⟨hgood _ hz', hsign _ hz', by rw [← hp _ hz', he, hp z hz]⟩
  let F := {f : R.Flag S.pts → ℤ // S.IsLadderInvariant ε f}
  let side : ℕ → P → F → ℤ := fun j K f => f.1 (S.polyTurn^[j] (rep K)).1
  have hsame : ∀ (f : F) z, z ∈ box (r : ℤ) → ∀ j,
      side j (p z) f = f.1 (S.polyTurn^[j] (y z)).1 := fun f z hz j =>
    f.2.eq_of_tileKind hS hε₀ hε₁ (hgood z hz) (hrep z hz).1 (hrep z hz).2.2
      ((hrep z hz).2.1.trans (hsign z hz).symm) j
  have hn : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (NeZero.pos n)
  obtain ⟨c, hsupp, hsum, hcv, hch⟩ := exists_cycle_of_window (Eh := F → ℤ) (Ev := F → ℤ)
    (fun K f => -side 2 K f) (side 0) (fun K f => -side 1 K f) (side 3) p i Br
    (h := 4400 * n ^ 2) (by omega) (R := (r : ℤ)) (by
      have : ((17600 * n ^ 2 + 1 : ℕ) : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
      push_cast at this ⊢
      omega)
    (fun z hz hz' => funext fun f => by
      rw [hsame f z hz, hsame f _ hz', hup z]
      exact (f.2.up (y z)).symm)
    (fun z hz hz' => funext fun f => by
      rw [hsame f z hz, hsame f _ hz', hright z hz]
      exact (f.2.right (hgood z hz)).symm)
    hshift
  -- push the coefficients to the tiles
  set supp := univ.filter fun K => c K ≠ 0
  have hz : ∀ K ∈ supp, S.IsGood (rep K) ∧ ε (rep K).1 = ε x.1 ∧
      S.tileKind (rep K).1 = K.1 := fun K hK => by
    obtain ⟨z, hz, rfl⟩ := hsupp K (mem_filter.1 hK).2
    exact ⟨(hrep z hz).1, (hrep z hz).2.1, by rw [(hrep z hz).2.2, hp z hz]⟩
  have hinj : Set.InjOn rep supp := fun K hK L hL h =>
    Subtype.ext (by rw [← (hz K hK).2.2, ← (hz L hL).2.2, h])
  let c' : S.Saddle → ℤ := fun u => if h : S.IsTile u.1 then c ⟨_, S.tileKind_mem h⟩ else 0
  have hc' : ∀ K ∈ supp, c' (rep K) = c K := fun K hK => by
    simp only [c', dif_pos (hz K hK).1.isTile]
    exact congrArg c (Subtype.ext (hz K hK).2.2)
  have hoff : ∀ g : P → ℤ, ∑ K ∈ supp, c K * g K = ∑ K, c K * g K := fun g =>
    sum_subset (filter_subset _ _) fun K _ hK => by
      rw [show c K = 0 by simpa [supp] using hK, zero_mul]
  refine ⟨supp.image rep, c', fun u hu => ?_, ?_, fun f hf => ?_⟩
  · obtain ⟨K, hK, rfl⟩ := mem_image.1 hu
    exact ⟨(hz K hK).1, (hz K hK).2.1⟩
  · rw [sum_image hinj, sum_congr rfl hc']
    have := hoff fun _ => 1
    simp only [mul_one] at this
    rwa [this]
  · rw [sum_image hinj, sum_congr rfl fun K hK => by rw [hc' K hK],
      hoff fun K => S.tileSum f (rep K)]
    have h₁ := hcv fun a => a ⟨f, hf⟩
    have h₂ := hch fun a => a ⟨f, hf⟩
    calc ∑ K, c K * S.tileSum f (rep K) =
          ∑ K, c K * (side 3 K ⟨f, hf⟩ - -side 1 K ⟨f, hf⟩) -
            ∑ K, c K * (-side 2 K ⟨f, hf⟩ - side 0 K ⟨f, hf⟩) := by
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun K _ => ?_
          simp only [side, tileSum, Function.iterate_succ_apply', Function.iterate_zero_apply]
          ring
      _ = 0 := by rw [h₁, h₂, sub_zero]

end Sheet

end LowDimensionalTopology.Matching
