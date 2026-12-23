import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Ascending
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Minors
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Rotation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Existence

/-!
# The cut determinant is the skein function up to a power of `u`

All states that are smoothings of one knot state with one component have the same ascending
writhe, since a set of smoothed crossings that leaves one component contains two that interlace.
So on all smoothings of the state the cut determinant is one power of `u` times the skein
function of the Conway polynomial.
-/

noncomputable section

namespace Canon

namespace SkeinState

variable {X : Type*} [DecidableEq X]

/-- Goes to the other visit at the crossings in `T`. -/
def otherVisit (T : Finset X) : Equiv.Perm (X × Bool) :=
  Function.Involutive.toPerm (fun v => (v.1, if v.1 ∈ T then !v.2 else v.2)) fun v => by
    by_cases h : v.1 ∈ T <;> simp [h]

/-- The successor after smoothing all crossings in `T`. -/
def smoothAll (σ : Equiv.Perm (X × Bool)) (T : Finset X) : Equiv.Perm (X × Bool) :=
  σ * otherVisit T

variable {σ : Equiv.Perm (X × Bool)} {S T : Finset X}

lemma smoothAll_apply (v : X × Bool) :
    smoothAll σ T v = σ (v.1, if v.1 ∈ T then !v.2 else v.2) := rfl

@[simp] lemma smoothAll_empty : smoothAll σ ∅ = σ := by ext v <;> simp [smoothAll_apply]

lemma smoothPerm_smoothAll {x : X} (hx : x ∉ T) :
    smoothPerm (smoothAll σ T) x = smoothAll σ (insert x T) := by
  refine Equiv.ext fun ⟨y, b⟩ => ?_
  rcases eq_or_ne y x with rfl | h
  · simp [smoothPerm_apply_visit, smoothAll_apply, hx]
  · simp [smoothPerm_apply_of_ne (v := (y, b)) h, smoothAll_apply, h]

lemma smoothAll_erase {x : X} (hx : x ∈ T) :
    smoothAll (smoothPerm σ x) (T.erase x) = smoothAll σ T := by
  refine Equiv.ext fun ⟨y, b⟩ => ?_
  rcases eq_or_ne y x with rfl | h
  · simp [smoothPerm_apply_visit, smoothAll_apply, hx]
  · simp [smoothPerm_apply_of_ne, smoothAll_apply, h]

lemma IsFlat.smoothAll (h : IsFlat σ S) (hT : T ⊆ S) :
    IsFlat (SkeinState.smoothAll σ T) (S \ T) := by
  induction T using Finset.induction_on with
  | empty => simpa using h
  | @insert x T hx ih =>
    rw [Finset.insert_subset_iff] at hT
    rw [← smoothPerm_smoothAll hx, Finset.sdiff_insert]
    exact (ih hT.2).smooth (Finset.mem_sdiff.2 ⟨hT.1, hx⟩)

variable [Fintype X]

/-- If smoothing some crossings of a knot leaves one component, two of them interlace. -/
lemma exists_interlaced {l : List (X × Bool)} (hts : IsTraversal σ [l]) (hT : T.Nonempty)
    (h₁ : numCycles (smoothAll σ T) = 1) :
    ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ∃ b c P Q R M N,
      l = P ++ (x, b) :: (Q ++ (y, c) :: (R ++ (x, !b) :: (M ++ (y, !c) :: N))) := by
  classical
  have hall : ∀ v, v ∈ l := by simpa using hts.complete
  have hnd : l.Nodup := by simpa using hts.nodup
  let gap : X → ℕ := fun x =>
    max (l.idxOf (x, false)) (l.idxOf (x, true)) - min (l.idxOf (x, false)) (l.idxOf (x, true))
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image T gap hT
  obtain ⟨b, hb⟩ : ∃ b, l.idxOf (x, b) < l.idxOf (x, !b) := by
    rcases lt_trichotomy (l.idxOf (x, false)) (l.idxOf (x, true)) with h | h | h
    · exact ⟨false, h⟩
    · simpa using (List.idxOf_inj (hall _)).1 h
    · exact ⟨true, h⟩
  obtain ⟨P, s, hl⟩ := List.append_of_mem (hall (x, b))
  have hs : (x, !b) ∈ s := by
    have h := hall (x, !b)
    rw [hl, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · rw [hl, List.idxOf_append_of_mem h] at hb
      have := List.idxOf_lt_length_of_mem h
      rw [List.idxOf_append_of_notMem fun h' =>
        (List.nodup_append.1 (hl ▸ hnd)).2.2 _ h' _ (List.mem_cons_self ..) rfl] at hb
      omega
    · simp at h
    · exact h
  obtain ⟨Q, r, rfl⟩ := List.append_of_mem hs
  obtain ⟨v, hvQ, hvT⟩ : ∃ v ∈ Q, v.1 ∈ T := by
    by_contra hc
    push Not at hc
    obtain ⟨-, v₀, hpath⟩ := hts.isBlock l (by simp)
    rw [hl] at hpath
    obtain ⟨_, -, rfl, h⟩ := (isPath_append (l := P)).1 hpath
    obtain ⟨_, hQ, rfl, -⟩ := (isPath_append (l := Q)).1 h
    set τ := SkeinState.smoothAll σ T
    have hb' : IsBlock τ (Q ++ [(x, !b)]) := by
      refine ⟨by simp, σ (x, b), (hQ.congr fun a ha => ?_).append ⟨rfl, ?_⟩⟩
      · simp [τ, smoothAll_apply, hc a ha]
      · show τ (x, !b) = σ (x, b)
        simp [τ, smoothAll_apply, hx]
    have hmem := (mem_iff_of_sameCycle (fun _ => hb'.apply_mem_iff)
      (sameCycle_of_numCycles_eq_one h₁ (x, b) (x, !b))).2 (by simp)
    simp only [List.mem_append, List.mem_singleton] at hmem
    refine hmem.elim (fun h => ?_) (by simp)
    have hnd' := (List.nodup_cons.1 (List.nodup_append.1 (hl ▸ hnd)).2.1).1
    exact hnd' (by simp [h])
  obtain ⟨y, d⟩ := v
  obtain ⟨Q₁, Q₂, rfl⟩ := List.append_of_mem hvQ
  have hne : x ≠ y := by
    rintro rfl
    have hnd' : ∀ a ∈ [(x, b), (x, !b)], a ∉ Q₁ ++ (x, d) :: Q₂ := by
      intro a ha hmem
      have := List.nodup_iff_count_le_one.1 (hl ▸ hnd) a
      have hpos := List.count_pos_iff.2 hmem
      simp only [List.count_append, List.count_cons] at this hpos
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simp only [beq_self_eq_true, if_true] at this <;> omega
    cases b <;> cases d <;> simp at hnd'
  rcases List.mem_append.1 (hl ▸ hall (y, !d)) with h | h
  · obtain ⟨P₁, P₂, rfl⟩ := List.append_of_mem h
    exact ⟨y, hvT, x, hx, hne.symm, !d, b, P₁, P₂, Q₁, Q₂, r, by simp [hl]⟩
  simp only [List.mem_cons, List.mem_append, Prod.mk.injEq, hne.symm, false_and, false_or,
    Bool.not_eq_eq_eq_not, Bool.eq_not_self, and_false] at h
  rcases h with (h | h) | h
  rotate_left 2
  · obtain ⟨M, N, rfl⟩ := List.append_of_mem h
    exact ⟨x, hx, y, hvT, hne, b, d, P, Q₁, Q₂, M, N, by simp [hl]⟩
  all_goals
    exfalso
    have hin : ∀ a ∈ Q₁ ++ (y, d) :: Q₂, l.idxOf (x, b) < l.idxOf a ∧
        l.idxOf a < l.idxOf (x, !b) := by
      intro a ha
      obtain ⟨-, hs', hPd⟩ := List.nodup_append.1 (hl ▸ hnd)
      obtain ⟨hxs, hs''⟩ := List.nodup_cons.1 hs'
      have hna : a ∉ P := fun h' =>
        hPd a h' a (List.mem_cons_of_mem _ (List.mem_append_left _ ha)) rfl
      have hnb : (x, b) ∉ P := fun h' => hPd _ h' _ (by simp) rfl
      have hnc : (x, !b) ∉ P := fun h' => hPd _ h' _ (by simp) rfl
      have hne' : (x, b) ≠ a := fun e => hxs (List.mem_append_left _ (e ▸ ha))
      have hnQ : (x, !b) ∉ Q₁ ++ (y, d) :: Q₂ := fun h' =>
        (List.nodup_append.1 hs'').2.2 _ h' _ (by simp) rfl
      have := List.idxOf_lt_length_of_mem ha
      rw [hl]
      simp only [List.idxOf_append_of_notMem hna, List.idxOf_append_of_notMem hnb,
        List.idxOf_append_of_notMem hnc, List.idxOf_cons_self, List.idxOf_cons_ne _ hne',
        List.idxOf_cons_ne _ (show (x, b) ≠ (x, !b) by simp), List.idxOf_append_of_mem ha,
        List.idxOf_append_of_notMem hnQ]
      omega
    have hy₁ := hin (y, d) (by simp)
    have hy₂ := hin (y, !d) (by simp [h])
    have := hmin y hvT
    simp only [gap] at this
    cases b <;> cases d <;> simp only [Bool.not_false, Bool.not_true] at * <;> omega

/-- All smoothings with one component have the same ascending writhe. -/
theorem ascendingWrithe_smoothAll (hflat : IsFlat σ S) (hT : T ⊆ S) {v₀ : X × Bool}
    {r r' : List (X × Bool)} (hts : IsTraversal σ [v₀ :: r])
    (hts' : IsTraversal (smoothAll σ T) [v₀ :: r']) :
    ascendingWrithe (S \ T) (v₀ :: r') = ascendingWrithe S (v₀ :: r) := by
  induction hk : T.card using Nat.strong_induction_on generalizing σ S T r with
  | _ k ih =>
    rcases T.eq_empty_or_nonempty with rfl | hne
    · rw [smoothAll_empty] at hts'
      have he : v₀ :: r' = v₀ :: r := IsBlock.eq_of_head (hts'.isBlock _ (by simp))
        (hts.isBlock _ (by simp)) (by simpa using hts'.nodup) (by simpa using hts.nodup) rfl rfl
      rw [Finset.sdiff_empty, he]
    obtain ⟨x, hx, y, hy, hxy, b, c, P, Q, R, M, N, hl⟩ :=
      exists_interlaced hts hne (by rw [← hts'.length_eq]; rfl)
    obtain ⟨hts₂, hw⟩ :=
      ascendingWrithe_smooth_pair hflat (hT hx) (hT hy) hxy (P := P) (Q := Q) (R := R) (M := M)
        (N := N) (b := b) (c := c) (hl ▸ hts)
    obtain ⟨r₂, hr₂⟩ : ∃ r₂,
        P ++ (x, b) :: (M ++ (y, !c) :: (R ++ (x, !b) :: (Q ++ (y, c) :: N))) = v₀ :: r₂ := by
      cases P <;> simp_all
    rw [hr₂] at hts₂ hw
    have hy' : y ∈ T.erase x := Finset.mem_erase.2 ⟨hxy.symm, hy⟩
    have e : SkeinState.smoothAll σ T =
        SkeinState.smoothAll (smoothPerm (smoothPerm σ x) y) ((T.erase x).erase y) := by
      rw [smoothAll_erase hy', smoothAll_erase hx]
    rw [hl, ← hw, ← ih _ (hk ▸ (Finset.card_erase_lt_of_mem hy').trans_le Finset.card_erase_le)
      ((hflat.smooth (hT hx)).smooth (Finset.mem_erase.2 ⟨hxy.symm, hT hy⟩))
      (Finset.erase_subset_erase y (Finset.erase_subset_erase x hT)) hts₂ (e ▸ hts') rfl]
    congr 1
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_erase]
    refine ⟨fun h => ⟨⟨fun e => h.2 (e ▸ hy), fun e => h.2 (e ▸ hx), h.1⟩, fun h' => h.2 h'.2.2⟩,
      fun h => ⟨h.1.2.2, fun h' => h.2 ⟨h.1.1, h.1.2.1, h'⟩⟩⟩

variable {R : Type*} [CommRing R] (u : Rˣ)

/-- The cut determinant depends on the pattern only at the live crossings. -/
lemma dependsOn_cutDet (v₀ : X × Bool) :
    DependsOn (cutDet u v₀ σ S) (S : Set X) := by
  intro o o' h
  have hrow : cutMatrix (u ^ 2) v₀ σ S o = cutMatrix (u ^ 2) v₀ σ S o' := by
    funext v
    by_cases hv : v.1 ∈ S <;> simp [cutMatrix_row, colourMix, crossingSign, hv, h]
  have hw : stateWrithe S o = stateWrithe S o' :=
    Finset.sum_congr rfl fun x hx => by simp [crossingSign, h x hx]
  simp only [cutDet, hrow, hw]

/-- If all one-component smoothings of a state have the ascending writhe `w`, its cut determinant
is `u ^ w` times the Conway skein function. -/
theorem cutDet_eq_mul_of_writhe {z : R} (hz : z = (u : R) - ↑u⁻¹) {g : ℕ → R} (hg₁ : g 1 = 1)
    (hg₂ : ∀ c, 2 ≤ c → g c = 0) {n : ℕ}
    {F : Equiv.Perm (X × Bool) → Finset X → (X → Bool) → R}
    (hF : IsSkeinFunction (1 : Rˣ) z g n F) (hflat : IsFlat σ S) (hn : S.card ≤ n)
    {v₀ : X × Bool} {w : ℤ}
    (hw : ∀ T ⊆ S, ∀ r, IsTraversal (smoothAll σ T) [v₀ :: r] →
      ascendingWrithe (S \ T) (v₀ :: r) = w) (o : X → Bool) :
    cutDet u v₀ σ S o = ↑(u ^ w) * F σ S o := by
  set c : R := ↑(u ^ w)
  suffices H : ∀ k T, T ⊆ S → (S \ T).card = k → ∀ o,
      cutDet u v₀ (smoothAll σ T) (S \ T) o = c * F (smoothAll σ T) (S \ T) o by
    simpa using H _ ∅ (Finset.empty_subset S) rfl o
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro T hT hk o
    set τ := SkeinState.smoothAll σ T
    set U := S \ T
    have hU : IsFlat τ U := hflat.smoothAll hT
    have hUn : U.card ≤ n := (Finset.card_le_card Finset.sdiff_subset).trans hn
    obtain ⟨r', ts', hts'⟩ := exists_isTraversal_cons τ v₀
    set a := ascendingPattern ((v₀ :: r') :: ts').flatten
    have hasc : IsAscending U a ((v₀ :: r') :: ts').flatten :=
      isAscending_ascendingPattern U hts'.nodup
    have hsolve : SolvesSkein (1 : Rˣ) (-1) U
        (fun x p => c * smoothTerm z F τ U x p) (fun p => c * F τ U p) := fun x hx p hp => by
      have := hF.skein τ U hU hUn x hx p hp
      simp only [inv_one, Units.val_one, Units.val_neg] at this ⊢
      linear_combination c * this
    refine eq_of_solvesSkein (U := U) (Finset.Subset.refl U) (solvesSkein_cutDet u v₀ hz) hsolve
      (dependsOn_cutDet u v₀) (fun p q h => by simp [hF.dependsOn τ U hU hUn h]) (o := a)
      (fun x hx p _ _ => ?_) ?_ (fun y hy hy' => absurd hy hy')
    · obtain ⟨hxS, hxT⟩ := Finset.mem_sdiff.1 hx
      have e : U.erase x = S \ insert x T := by rw [Finset.sdiff_insert]
      simp only [smoothTerm, τ, smoothPerm_smoothAll hxT, e]
      rw [ih _ ?_ _ (Finset.insert_subset hxS hT) rfl p]
      · ring
      · rw [← hk, ← e]
        exact Finset.card_erase_lt_of_mem hx
    · rw [hF.value τ U _ a hU hUn hts' hasc, ← hts'.length_eq]
      rcases ts'.eq_nil_or_concat with rfl | ⟨ts'', b, rfl⟩
      · simp only [List.length_cons, List.length_nil, zero_add, hg₁, mul_one, cutDet,
          det_cutMatrix_eq_one (u ^ 2) hts' (by simpa using hasc), c]
        have := hw T hT r' hts'
        simp only [ascendingWrithe] at this ⊢
        simp [a, U, ← this]
      · rw [List.concat_eq_append] at hts' hasc ⊢
        rw [hg₂ _ (by simp), mul_zero, cutDet, det_cutMatrix_eq_zero (u ^ 2) hts' hasc, mul_zero]

/-- The cut determinant of a knot state is a power of `u` times the Conway skein function. -/
theorem cutDet_eq_mul {z : R} (hz : z = (u : R) - ↑u⁻¹) {g : ℕ → R} (hg₁ : g 1 = 1)
    (hg₂ : ∀ c, 2 ≤ c → g c = 0) {n : ℕ}
    {F : Equiv.Perm (X × Bool) → Finset X → (X → Bool) → R}
    (hF : IsSkeinFunction (1 : Rˣ) z g n F) (hflat : IsFlat σ S) (hn : S.card ≤ n)
    {v₀ : X × Bool} {r : List (X × Bool)} (hts : IsTraversal σ [v₀ :: r]) (o : X → Bool) :
    cutDet u v₀ σ S o = ↑(u ^ ascendingWrithe S (v₀ :: r)) * F σ S o :=
  cutDet_eq_mul_of_writhe u hz hg₁ hg₂ hF hflat hn
    (fun _ hT _ hts' => ascendingWrithe_smoothAll hflat hT hts hts') o

end SkeinState

end Canon
