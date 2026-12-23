import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.PairCut

/-!
# Removing a pair of marks

The product cut at a pair of marks and filled with turned seams is the cap under the cup. So modulo
the reconnection of seams the cap followed by the cup is a unit times the product.

## Main results

* `ClarkMorrisonWalker.MarkPair.isHomeomorphic_cut_turned`,
  `ClarkMorrisonWalker.MarkPair.ofSurface_capPair_comp_cupPair`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan ComponentData Sum Relation DisorientedSurface LocalPictures

variable {S : DisorientedSmoothing}

namespace MarkPair

variable (p : MarkPair S)

/-- The marks of the pair are at two ends of an interval on its side. -/
def IsInner (x : S.Mark × Bool) : Prop :=
  ∃ w, x = (p.mark w, p.side)

theorem isInner_interval (x : S.Mark × Bool) : p.IsInner (S.interval x) ↔ p.IsInner x := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨!w, by rw [← p.interval_mark w, ← hw, S.interval_interval]⟩
  · rintro ⟨w, rfl⟩
    exact ⟨!w, p.interval_mark w⟩

/-- The seam after turning below a mark, the lower new one being `inr false`. -/
def bottomSeam (x : S.Mark) : p.Rest ⊕ Bool :=
  if h : ∀ w, x ≠ p.mark w then inl ⟨x, h⟩ else inr false

/-- The seam after turning above a mark, the upper new one being `inr true`. -/
def topSeam (x : S.Mark) : p.Rest ⊕ Bool :=
  if h : ∀ w, x ≠ p.mark w then inl ⟨x, h⟩ else inr true

theorem bottomSeam_rest {x : S.Mark} (h : ∀ w, x ≠ p.mark w) : p.bottomSeam x = inl ⟨x, h⟩ :=
  dif_pos h

theorem bottomSeam_mark (w : Bool) : p.bottomSeam (p.mark w) = inr false :=
  dif_neg fun h => h w rfl

theorem topSeam_rest {x : S.Mark} (h : ∀ w, x ≠ p.mark w) : p.topSeam x = inl ⟨x, h⟩ :=
  dif_pos h

theorem topSeam_mark (w : Bool) : p.topSeam (p.mark w) = inr true :=
  dif_neg fun h => h w rfl

theorem turn_pairs (z : p.Rest ⊕ Bool) : ∃ a c, isEntry S S a = true ∧ isEntry S S c = false ∧
    ∀ i, Sum.elim p.bottomSeam p.topSeam i = z ↔ i = a ∨ i = c := by
  rcases z with x | e
  · obtain ⟨a, c, ha, hc, hi⟩ := product_pairs S x.1
    refine ⟨a, c, ha, hc, fun i => Iff.trans ?_ (hi i)⟩
    rcases i with y | y <;>
    · by_cases h : ∀ w, y ≠ p.mark w
      · simp [p.bottomSeam_rest h, p.topSeam_rest h, Subtype.ext_iff]
      · have : y ≠ x.1 := fun e => h (e ▸ x.2)
        obtain ⟨w, rfl⟩ := not_forall_not.1 h
        simp [p.bottomSeam_mark, p.topSeam_mark, this]
  · cases e
    · refine ⟨inl (p.mark false), inl (p.mark true), by simp [isEntry, p.isSink_mark],
        by simp [isEntry, p.isSink_mark], ?_⟩
      rintro (y | y) <;> by_cases h : ∀ w, y ≠ p.mark w
      · simp [p.bottomSeam_rest h, h true, h false]
      · obtain ⟨w, rfl⟩ := not_forall_not.1 h
        cases w <;> simp [p.bottomSeam_mark]
      · simp [p.topSeam_rest h]
      · obtain ⟨w, rfl⟩ := not_forall_not.1 h
        simp [p.topSeam_mark]
    · refine ⟨inr (p.mark true), inr (p.mark false), by simp [isEntry, p.isSink_mark],
        by simp [isEntry, p.isSink_mark], ?_⟩
      rintro (y | y) <;> by_cases h : ∀ w, y ≠ p.mark w
      · simp [p.bottomSeam_rest h]
      · obtain ⟨w, rfl⟩ := not_forall_not.1 h
        simp [p.bottomSeam_mark]
      · simp [p.topSeam_rest h, h true, h false]
      · obtain ⟨w, rfl⟩ := not_forall_not.1 h
        cases w <;> simp [p.topSeam_mark]

/-- The piece of an atom after turning: the discs between the pair and the new seams, the joined
strips in one, and the other strips. -/
def turnPiece : SurfaceAtom S S (p.Rest ⊕ Bool) → S.Circle ⊕ (Bool ⊕ Finset (S.Mark × Bool)) :=
  Sum.elim inl (Sum.elim inl fun z => inr (match z with
    | (inl x, s) => inr (p.strip (x.1, s))
    | (inr e, s) => if s = p.side then inl e else inr p.joined))

open scoped Classical in
theorem turnPiece_bottom (x : S.Mark × Bool) :
    p.turnPiece (inr (inr (p.bottomSeam x.1, x.2))) =
      inr (if p.IsInner x then inl false else inr (p.strip x)) := by
  by_cases h : ∀ w, x.1 ≠ p.mark w
  · rw [if_neg fun ⟨w, hw⟩ => h w (congrArg Prod.fst hw)]
    simp [p.bottomSeam_rest h, turnPiece]
  · obtain ⟨w, hw⟩ := not_forall_not.1 h
    rcases Bool.eq_or_eq_not x.2 p.side with hs | hs
    · rw [if_pos ⟨w, Prod.ext hw hs⟩]
      simp [hw, p.bottomSeam_mark, turnPiece, hs]
    · rw [if_neg fun ⟨v, hv⟩ => by simp [hv] at hs,
        show x = (p.mark w, !p.side) from Prod.ext hw hs, strip_of_mem (outer_mem_joined w)]
      simp [p.bottomSeam_mark, turnPiece]

open scoped Classical in
theorem turnPiece_top (x : S.Mark × Bool) :
    p.turnPiece (inr (inr (p.topSeam x.1, x.2))) =
      inr (if p.IsInner x then inl true else inr (p.strip x)) := by
  by_cases h : ∀ w, x.1 ≠ p.mark w
  · rw [if_neg fun ⟨w, hw⟩ => h w (congrArg Prod.fst hw)]
    simp [p.topSeam_rest h, turnPiece]
  · obtain ⟨w, hw⟩ := not_forall_not.1 h
    rcases Bool.eq_or_eq_not x.2 p.side with hs | hs
    · rw [if_pos ⟨w, Prod.ext hw hs⟩]
      simp [hw, p.topSeam_mark, turnPiece, hs]
    · rw [if_neg fun ⟨v, hv⟩ => by simp [hv] at hs,
        show x = (p.mark w, !p.side) from Prod.ext hw hs, strip_of_mem (outer_mem_joined w)]
      simp [p.topSeam_mark, turnPiece]

theorem turnPiece_interval (x : BoundarySide S S) :
    p.turnPiece (sideAtom (Sum.elim p.bottomSeam p.topSeam) (boundaryInterval S S x)) =
      p.turnPiece (sideAtom (Sum.elim p.bottomSeam p.topSeam) x) := by
  classical
  rcases x with ⟨m | m, b⟩
  · show p.turnPiece (inr (inr (p.bottomSeam (S.interval (m, b)).1, (S.interval (m, b)).2))) =
      p.turnPiece (inr (inr (p.bottomSeam m, b)))
    rw [p.turnPiece_bottom, p.turnPiece_bottom (m, b)]
    simp only [isInner_interval, strip_interval]
  · show p.turnPiece (inr (inr (p.topSeam (S.interval (m, b)).1, (S.interval (m, b)).2))) =
      p.turnPiece (inr (inr (p.topSeam m, b)))
    rw [p.turnPiece_top, p.turnPiece_top (m, b)]
    simp only [isInner_interval, strip_interval]

/-- The product with the seams over the pair turned. -/
def turned : DisorientedSurface S S :=
  ofPieces (Sum.elim p.bottomSeam p.topSeam) (card_ends_of_pairs p.turn_pairs).1
    (card_ends_of_pairs p.turn_pairs).2 p.turnPiece p.turnPiece_interval

set_option synthInstance.maxSize 512 in
-- the atoms are a nested sum of subtypes
/-- The pieces after turning have Euler characteristic at most zero together. -/
theorem eulerChar_turned_le : p.turned.eulerChar ≤ 0 := by
  have h := four_mul_eulerChar_ofPieces_add_card (card_ends_of_pairs p.turn_pairs).1
    (card_ends_of_pairs p.turn_pairs).2 (piece := p.turnPiece) p.turnPiece_interval
  change 4 * p.turned.eulerChar + _ = _ at h
  set o : S.Mark ⊕ S.Mark → p.Rest ⊕ Bool := Sum.elim p.bottomSeam p.topSeam
  let n : S.Circle ⊕ (Bool ⊕ Finset (S.Mark × Bool)) → ℤ := fun q =>
    (((Finset.univ.filter fun a => p.turnPiece a = q).image (boundaryCurve o)).card : ℤ)
  let bound : S.Circle ⊕ (Bool ⊕ Finset (S.Mark × Bool)) → ℤ := Sum.elim (fun _ => 0)
    fun q => 1 - if q = inr p.joined then (Fintype.card {_u : Unit // p.IsLoop} : ℤ) else 0
  have hcircle : ∀ c, boundaryCurve o (inl c) = {inl c} ∧
      boundaryCurve o (inr (inl c)) = {inr (inl c)} := fun c =>
    ⟨boundaryCurve_eq_singleton_of_forall fun x e => by simp [sideAtom] at e,
      boundaryCurve_eq_singleton_of_forall fun x e => by simp [sideAtom] at e⟩
  have hloop : p.IsLoop → ∀ e, boundaryCurve o (inr (inr (inr e, !p.side))) =
      {inr (inr (inr e, !p.side))} := fun hl e => by
    refine boundaryCurve_eq_singleton_of_forall ?_
    rintro ⟨m | m, s⟩ hm <;>
      obtain ⟨hm, rfl⟩ := Prod.ext_iff.1 (inr_injective (inr_injective hm)) <;>
      by_cases h : ∀ w, m ≠ p.mark w
    · simp [o, p.bottomSeam_rest h] at hm
    · obtain ⟨w, rfl⟩ := not_forall_not.1 h
      show inr (inr (p.bottomSeam (S.interval (p.mark w, !p.side)).1,
        (S.interval (p.mark w, !p.side)).2)) = _
      change p.bottomSeam (p.mark w) = inr e at hm
      rw [interval_outer_of_isLoop hl w, ← hm, p.bottomSeam_mark]
      simp [p.bottomSeam_mark]
    · simp [o, p.topSeam_rest h] at hm
    · obtain ⟨w, rfl⟩ := not_forall_not.1 h
      show inr (inr (p.topSeam (S.interval (p.mark w, !p.side)).1,
        (S.interval (p.mark w, !p.side)).2)) = _
      change p.topSeam (p.mark w) = inr e at hm
      rw [interval_outer_of_isLoop hl w, ← hm, p.topSeam_mark]
      simp [p.topSeam_mark]
  have hle : ∀ q ∈ Finset.univ.image p.turnPiece, 2 - n q ≤ bound q := by
    intro q hq
    have hpos : 1 ≤ n q := by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hq
      exact Nat.one_le_cast.2 (Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨Finset.mem_univ a, rfl⟩)⟩)
    have htwo : ∀ a c, p.turnPiece a = q → p.turnPiece c = q → boundaryCurve o a = {a} →
        boundaryCurve o c = {c} → a ≠ c → 2 ≤ n q := fun a c ha hc ha' hc' hne =>
      Nat.ofNat_le_cast.2 (Finset.one_lt_card.2
        ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩),
          _, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ c, hc⟩),
          by rw [ha', hc']; simpa using hne⟩)
    rcases q with c | q
    · have := htwo (inl c) (inr (inl c)) rfl rfl (hcircle c).1 (hcircle c).2 (by simp)
      show _ ≤ (0 : ℤ)
      omega
    · show _ ≤ 1 - (if q = inr p.joined then (_ : ℤ) else 0)
      split_ifs with hq'
      · have hU : Fintype.card {_u : Unit // p.IsLoop} ≤ 1 :=
          (Fintype.card_subtype_le _).trans Fintype.card_unit.le
        by_cases hl : p.IsLoop
        · have := htwo (inr (inr (inr false, !p.side))) (inr (inr (inr true, !p.side)))
            (by simp [turnPiece, hq']) (by simp [turnPiece, hq']) (hloop hl _) (hloop hl _)
            (by simp)
          omega
        · rw [Fintype.card_subtype, Finset.filter_false_of_mem fun _ _ => hl]
          simp only [Finset.card_empty, Nat.cast_zero]
          omega
      · omega
  let inner : Finset (S.Mark × Bool) := p.strip (p.mark true, p.side)
  let P : Finset (Bool ⊕ Finset (S.Mark × Bool)) :=
    (Finset.univ : Finset Bool).disjSum ((Finset.univ.image p.strip).erase inner)
  have hne : inner ≠ p.joined := fun h => by
    have : (p.mark true, p.side) ∈ inner := by
      simp only [inner, strip, if_neg (inner_notMem_joined (p := p) true)]
      exact Finset.mem_insert_self _ _
    exact inner_notMem_joined true (h ▸ this)
  have hsub : ∀ a, p.turnPiece a ∈ (Finset.univ : Finset S.Circle).disjSum P := by
    rintro (c | c | ⟨x | e, s⟩)
    · simp [turnPiece]
    · simp [turnPiece]
    · refine Finset.inr_mem_disjSum.2 (Finset.inr_mem_disjSum.2 (Finset.mem_erase.2
        ⟨fun h => ?_, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩))
      have h' : (x.1, s) ∈ inner := by
        rw [← h]; unfold strip; split_ifs with hx
        · exact hx
        · exact Finset.mem_insert_self _ _
      simp [inner, strip, inner_notMem_joined, p.interval_mark] at h'
      rcases h' with ⟨h', -⟩ | ⟨h', -⟩ <;> exact x.2 _ h'
    · refine Finset.inr_mem_disjSum.2 ?_
      show (if s = p.side then inl e else inr p.joined) ∈ P
      split_ifs
      · simp [P]
      · exact Finset.inr_mem_disjSum.2 (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_image.2
          ⟨_, Finset.mem_univ _, strip_of_mem (outer_mem_joined true)⟩⟩)
  have hsum : ∑ q ∈ Finset.univ.image p.turnPiece, (2 - n q) ≤
      (P.card : ℤ) - (Fintype.card {_u : Unit // p.IsLoop} : ℤ) := by
    refine (Finset.sum_le_sum hle).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.2 fun a _ => hsub a) fun q _ _ => ?_).trans (le_of_eq ?_))
    · rcases q with c | q
      · exact le_rfl
      · have hU : Fintype.card {_u : Unit // p.IsLoop} ≤ 1 :=
          (Fintype.card_subtype_le _).trans Fintype.card_unit.le
        simp only [bound, Sum.elim_inr]
        split_ifs <;> omega
    · have hJ : inr p.joined ∈ P := Finset.inr_mem_disjSum.2 (Finset.mem_erase.2
        ⟨hne.symm, Finset.mem_image.2
          ⟨_, Finset.mem_univ _, strip_of_mem (outer_mem_joined true)⟩⟩)
      simp [bound, Finset.sum_disjSum, Finset.sum_sub_distrib, hJ]
  have h₁ := p.two_mul_card_strips
  have h₂ := p.card_joined
  have hcard : P.card + 1 = 2 + (Finset.univ.image p.strip).card := by
    have hi : inner ∈ Finset.univ.image p.strip := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [Finset.card_disjSum, Finset.card_erase_of_mem hi, Finset.card_univ, Fintype.card_bool]
    have := Finset.card_pos.2 ⟨_, hi⟩
    omega
  simp only [n] at hsum
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat] at h h₁ h₂
  omega

/-- A relation that holds along the strips and over the turned seams holds in each piece after
turning. -/
theorem rel_of_turnPiece_eq (G : SurfaceAtom S S (p.Rest ⊕ Bool) → SurfaceAtom S S (p.Rest ⊕ Bool) →
    Prop) (hG : Equivalence G) (hcircle : ∀ c, G (inl c) (inr (inl c)))
    (hstrip : ∀ x x', p.strip x = p.strip x' →
      G (inr (inr (p.bottomSeam x.1, x.2))) (inr (inr (p.bottomSeam x'.1, x'.2))))
    (hjoin : G (inr (inr (inr true, !p.side))) (inr (inr (inr false, !p.side))))
    {a b : SurfaceAtom S S (p.Rest ⊕ Bool)} (h : p.turnPiece a = p.turnPiece b) : G a b := by
  classical
  -- every atom is related to one below, or is the disc over the upper seam
  have key : ∀ z : (p.Rest ⊕ Bool) × Bool, z = (inr true, p.side) ∨ ∃ x : S.Mark × Bool,
      G (inr (inr z)) (inr (inr (p.bottomSeam x.1, x.2))) ∧
        p.turnPiece (inr (inr z)) = p.turnPiece (inr (inr (p.bottomSeam x.1, x.2))) := by
    rintro ⟨x | ⟨⟨⟩⟩, s⟩
    · exact .inr ⟨(x.1, s), by rw [p.bottomSeam_rest x.2]; exact ⟨hG.refl _, rfl⟩⟩
    · exact .inr ⟨(p.mark true, s), by rw [p.bottomSeam_mark]; exact ⟨hG.refl _, rfl⟩⟩
    · rcases Bool.eq_or_eq_not s p.side with rfl | rfl
      · exact .inl rfl
      · refine .inr ⟨(p.mark true, !p.side), ?_⟩
        rw [p.bottomSeam_mark]
        exact ⟨hjoin, by simp [turnPiece]⟩
  rcases a with c | c | z <;> rcases b with d | d | z'
  case inr.inr.inr.inr =>
    rcases key z with rfl | ⟨x, hx, hx'⟩ <;> rcases key z' with rfl | ⟨x', hy, hy'⟩
    · exact hG.refl _
    · rw [hy', p.turnPiece_bottom] at h
      exfalso
      by_cases hi : p.IsInner x' <;> simp [turnPiece, hi] at h
    · rw [hx', p.turnPiece_bottom] at h
      exfalso
      by_cases hi : p.IsInner x <;> simp [turnPiece, hi] at h
    · rw [hx', hy', p.turnPiece_bottom, p.turnPiece_bottom] at h
      refine hG.trans hx (hG.trans (hstrip x x' ?_) (hG.symm hy))
      by_cases hi : p.IsInner x <;> by_cases hi' : p.IsInner x'
      · obtain ⟨w, rfl⟩ := hi
        obtain ⟨w', rfl⟩ := hi'
        exact strip_mark _ _ _
      all_goals simp [hi, hi'] at h
      exact h
  all_goals simp [turnPiece] at h
  all_goals subst h
  exacts [hG.refl _, hcircle _, hG.symm (hcircle _), hG.refl _]

/-- The seams of the cut product filled with turned seams. -/
def turnedSeam : p.cut.Seam ⊕ (FourMarks.picture p.side).Seam → p.Rest ⊕ Bool :=
  Sum.elim (Sum.elim p.bottomSeam fun _ => inr true) inr

theorem turnedSeam_joined (a b : p.cut.Seam ⊕ (FourMarks.picture p.side).Seam)
    (h : PictureJoined p.cut (FourMarks.picture p.side) a b) :
    p.turnedSeam a = p.turnedSeam b := by
  obtain ⟨m, rfl, rfl⟩ := h
  show Sum.elim p.bottomSeam (fun _ => inr true) (p.cutSeamOf (inr (inr m))) =
    inr (FourMarks.seamIndex p.side m)
  conv_lhs => rw [← p.fourMark_seamIndex m, p.cutSeamOf_fourMark]
  cases FourMarks.seamIndex p.side m
  · exact p.bottomSeam_mark _
  · rfl

theorem turnedSeam_conn (a : p.cut.Seam ⊕ (FourMarks.picture p.side).Seam) :
    EqvGen (PictureJoined p.cut (FourMarks.picture p.side)) a
      (Sum.elim (fun x => inl (inl x.1)) inr (p.turnedSeam a)) := by
  rcases a with (x | w) | e
  · by_cases h : ∀ w, x ≠ p.mark w
    · rw [show p.turnedSeam (inl (inl x)) = inl ⟨x, h⟩ from p.bottomSeam_rest h]
      exact .refl _
    · obtain ⟨w, rfl⟩ := not_forall_not.1 h
      rw [show p.turnedSeam (inl (inl (p.mark w))) = inr false from p.bottomSeam_mark w]
      exact .rel _ _ ⟨p.fourMark w false, congrArg inl (p.cutSeamOf_fourMark w false).symm,
        congrArg inr (p.seamIndex_fourMark w false).2.symm⟩
  · exact .rel _ _ ⟨p.fourMark w true, congrArg inl (p.cutSeamOf_fourMark w true).symm,
      congrArg inr (p.seamIndex_fourMark w true).2.symm⟩
  · exact .refl _

theorem turnedSeam_top (x : S.Mark) :
    p.turnedSeam (inl (p.cutSeamOf (inr (inl x)))) = p.topSeam x := by
  by_cases h : ∀ w, x ≠ p.mark w
  · rw [p.cutSeamOf_rest h, p.topSeam_rest h]
    exact p.bottomSeam_rest h
  · obtain ⟨w, rfl⟩ := not_forall_not.1 h
    rw [p.cutSeamOf_mark, p.topSeam_mark]
    rfl

set_option synthInstance.maxSize 512 in
-- the atoms are nested sums of subtypes
/-- Filled with turned seams, the cut product is the product with the seams turned. -/
theorem isHomeomorphic_cut_turned :
    (p.cut.stack (insertPicture S (FourMarks.picture p.side))).IsHomeomorphic p.turned := by
  refine isHomeomorphic_stack_insertPicture_ofPieces (S := S) (T := S) (Z := p.Rest ⊕ Bool)
    (o := Sum.elim p.bottomSeam p.topSeam) (piece := p.turnPiece) (W := p.cut)
    (P := FourMarks.picture p.side) _ _ _ (isUndotted_of_pieces _ _ _) (isUndotted_of_pieces _ _ _)
    (nonempty_boundary_ofPieces _ _ _) (nonempty_boundary_ofPieces _ _ _) p.turnedSeam
    p.turnedSeam_joined (fun z => ?_) (fun a b hab => (p.turnedSeam_conn a).trans _ _ _
      (EqvGen.symm _ _ (hab ▸ p.turnedSeam_conn b))) (fun m => rfl) p.turnedSeam_top
    (fun a b hab => ?_) ?_
  · rcases z with x | e
    · exact ⟨inl (inl x.1), p.bottomSeam_rest x.2⟩
    · exact ⟨inr e, rfl⟩
  · set X := p.cut.regions.map (ComponentData.map (lowerPiece p.turnedSeam)) +
      (FourMarks.picture p.side).regions.map (ComponentData.map (upperPiece p.turnedSeam))
    have hstep : ∀ u v, p.cutPiece u = p.cutPiece v →
        GluedTogether X (lowerPiece p.turnedSeam u) (lowerPiece p.turnedSeam v) := fun u v h => by
      obtain ⟨r, hr, hu, hv⟩ := exists_mem_regions_ofPieces (card_ends_of_pairs p.cut_pairs).1
        (card_ends_of_pairs p.cut_pairs).2 p.cutPiece_interval h
      exact .of_mem (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hr)))
        (Finset.mem_image_of_mem _ hu) (Finset.mem_image_of_mem _ hv)
    refine p.rel_of_turnPiece_eq (fun u v => GluedTogether X (inl u) (inl v))
      ⟨fun _ _ _ => Iff.rfl, fun h Q hQ => (h Q hQ).symm,
        fun h h' Q hQ => (h Q hQ).trans (h' Q hQ)⟩
      (fun c => hstep (inl c) (inr (inl (inl c))) rfl) (fun x x' hx => ?_) ?_ hab
    · have hI : ∀ x : S.Mark × Bool, GluedTogether X
          (inl (inr (inr (p.bottomSeam x.1, x.2))))
          (inl (inr (inr (p.bottomSeam (S.interval x).1, (S.interval x).2)))) := fun x =>
        hstep (inr (inr (inl x.1, x.2))) (inr (inr (inl (S.interval x).1, (S.interval x).2)))
          (p.cutPiece_interval (inl x.1, x.2)).symm
      have hJ : ∀ x ∈ p.joined, GluedTogether X (inl (inr (inr (p.bottomSeam x.1, x.2))))
          (inl (inr (inr (inr false, !p.side)))) := by
        intro x hx
        have hw : ∀ w, inr (inr (p.bottomSeam (p.mark w), !p.side)) =
            (inr (inr (inr false, !p.side)) : SurfaceAtom S S (p.Rest ⊕ Bool)) := fun w => by
          rw [p.bottomSeam_mark]
        simp only [joined, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
        · rw [hw]; exact fun _ _ => Iff.rfl
        · exact fun Q hQ => (hI (p.mark w, !p.side) Q hQ).symm.trans (by rw [hw])
      unfold strip at hx
      split_ifs at hx with h h' h'
      · exact fun Q hQ => (hJ x h Q hQ).trans (hJ x' h' Q hQ).symm
      · exact absurd (hx ▸ Finset.mem_insert_self _ _ : x' ∈ p.joined) h'
      · exact absurd (hx ▸ Finset.mem_insert_self _ _ : x ∈ p.joined) h
      · rcases Finset.mem_insert.1 (hx ▸ Finset.mem_insert_self x' _ :
          x' ∈ ({x, S.interval x} : Finset _)) with rfl | hx''
        · exact fun _ _ => Iff.rfl
        · rw [Finset.mem_singleton.1 hx'']
          exact hI x
    · obtain ⟨r, hr, hu, hv⟩ := exists_mem_regions_ofPieces (S := fourMarks)
        (T := DisorientedSmoothing.empty) (o := Sum.elim (FourMarks.seamIndex p.side) Empty.elim)
        (piece := FourMarks.pictureSide p.side) (by cases p.side <;> decide)
        (by cases p.side <;> decide) (by cases p.side <;> decide)
        (a := inr (inr (true, !p.side))) (c := inr (inr (false, !p.side)))
        (by cases p.side <;> rfl)
      exact .of_mem (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hr)))
        (Finset.mem_image_of_mem (upperPiece p.turnedSeam) hu)
        (Finset.mem_image_of_mem (upperPiece p.turnedSeam) hv)
  · have h₁ := p.neg_one_le_eulerChar_cut
    have h₂ := eulerChar_picture p.side
    have h₃ : p.turned.eulerChar ≤ 0 := p.eulerChar_turned_le
    exact le_trans h₃ (by omega)

set_option synthInstance.maxSize 512 in
-- the atoms are nested sums of subtypes
/-- The cap under the cup is the product with the seams turned. -/
theorem isHomeomorphic_capPair_cupPair :
    (p.capPair.stack p.cupPair).IsHomeomorphic p.turned := by
  let g : Bool → Option p.Rest → p.Rest ⊕ Bool := fun e z => z.elim (inr e) inl
  obtain ⟨e, he⟩ := FourMarks.exists_seamEquiv p.capPair p.cupPair (Sum.elim (g false) (g true))
    (Sum.elim (fun x => inl (some x)) fun e => cond e (inr none) (inl none))
    (fun m => rfl)
    (fun z => by rcases z with x | ⟨⟨⟩⟩ <;> rfl)
    (fun a => by
      rcases a with (_ | x) | (_ | x)
      exacts [rfl, rfl, rfl, (Quot.sound ⟨x, rfl, rfl⟩).symm])
  have hbottom : ∀ x, g false (p.capSeamOf (inl x)) = p.bottomSeam x := fun x => by
    by_cases h : ∀ w, x ≠ p.mark w
    · rw [show p.capSeamOf (inl x) = some ⟨x, h⟩ from dif_pos h, p.bottomSeam_rest h]; rfl
    · obtain ⟨w, rfl⟩ := not_forall_not.1 h
      rw [p.capSeamOf_mark, p.bottomSeam_mark]; rfl
  have htop : ∀ x, g true (p.capSeamOf (inl x)) = p.topSeam x := fun x => by
    by_cases h : ∀ w, x ≠ p.mark w
    · rw [show p.capSeamOf (inl x) = some ⟨x, h⟩ from dif_pos h, p.topSeam_rest h]; rfl
    · obtain ⟨w, rfl⟩ := not_forall_not.1 h
      rw [p.capSeamOf_mark, p.topSeam_mark]; rfl
  have hne : ∀ r ∈ p.cupPair.regions, r.boundary.Nonempty := fun r hr => by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hr
    exact (nonempty_boundary_ofPieces _ _ _ q hq).image _
  set X := stackPieces p.capPair p.cupPair
  have hlow : ∀ u v, p.capPiece u = p.capPiece v → GluedTogether X
      (lowerAtom p.capPair p.cupPair u) (lowerAtom p.capPair p.cupPair v) := fun u v h => by
    obtain ⟨r, hr, hu, hv⟩ := exists_mem_regions_ofPieces (card_ends_of_pairs p.cap_pairs).1
      (card_ends_of_pairs p.cap_pairs).2 p.capPiece_interval h
    exact .of_mem (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hr)))
      (Finset.mem_image_of_mem _ hu) (Finset.mem_image_of_mem _ hv)
  have hup : ∀ u v, p.capPiece u = p.capPiece v → GluedTogether X
      (upperAtom p.capPair p.cupPair (swapAtom u)) (upperAtom p.capPair p.cupPair (swapAtom v)) :=
    fun u v h => by
      obtain ⟨r, hr, hu, hv⟩ := exists_mem_regions_ofPieces (card_ends_of_pairs p.cap_pairs).1
        (card_ends_of_pairs p.cap_pairs).2 p.capPiece_interval h
      exact .of_mem
        (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ hr))))
        (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hu))
        (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hv))
  refine isHomeomorphic_stack_ofPieces (S := S) (T := p.removed) (U := S) (Z := p.Rest ⊕ Bool)
    (o := Sum.elim p.bottomSeam p.topSeam) (piece := p.turnPiece) _ _ _ p.isUndotted_capPair
    p.isUndotted_cupPair (nonempty_boundary_ofPieces _ _ _) hne e (fun m => ?_) (fun c => ?_)
    (fun a b hab => ?_) ?_
  · rcases m with m | m
    exacts [(he _).trans (hbottom m), (he _).trans (htop m)]
  · rcases c with c | u
    · exact ⟨inl c, hlow (inr (inl (inl c))) (inl c) rfl⟩
    · exact ⟨inr (inr (Quot.mk _ (inl none), !p.side)), hlow (inr (inl (inr u)))
        (inr (inr (none, !p.side)))
          (congrArg inr (strip_of_mem (outer_mem_joined true)).symm)⟩
  · let back : SurfaceAtom S S (p.Rest ⊕ Bool) → p.capPair.StackAtom p.cupPair :=
      fun u => outerAtom p.capPair p.cupPair (renameSeams e.symm u)
    have hback : ∀ a, back (renameSeams e a) = outerAtom p.capPair p.cupPair a := by
      rintro (a | a | ⟨z, s⟩)
      · rfl
      · rfl
      · exact congrArg (fun z => outerAtom p.capPair p.cupPair (inr (inr (z, s))))
          (e.symm_apply_apply z)
    rw [← hback a, ← hback b]
    have hlo : ∀ z s, back (inr (inr (g false z, s))) =
        lowerAtom p.capPair p.cupPair (inr (inr (z, s))) := fun z s => by
      show inr (inr (inr (e.symm (g false z), s))) = inr (inr (inr (_, s)))
      rw [show e.symm (g false z) = Quot.mk _ (inl z) from (e.symm_apply_eq).2 (he (inl z)).symm]
      rfl
    have hhi : ∀ z s, back (inr (inr (g true z, s))) =
        upperAtom p.capPair p.cupPair (swapAtom (inr (inr (z, s)))) := fun z s => by
      show inr (inr (inr (e.symm (g true z), s))) = inr (inr (inr (_, s)))
      rw [show e.symm (g true z) = Quot.mk _ (inr z) from (e.symm_apply_eq).2 (he (inr z)).symm]
      rfl
    have hstrip : ∀ x x', p.strip x = p.strip x' → GluedTogether X
        (back (inr (inr (p.bottomSeam x.1, x.2)))) (back (inr (inr (p.bottomSeam x'.1, x'.2)))) :=
      fun x x' h => by
        rw [← hbottom, ← hbottom, hlo, hlo]
        exact hlow _ _ ((p.capPiece_eq_iff x x').2 h)
    refine p.rel_of_turnPiece_eq (fun u v => GluedTogether X (back u) (back v))
      ⟨fun _ _ _ => Iff.rfl, fun h Q hQ => (h Q hQ).symm,
        fun h h' Q hQ => (h Q hQ).trans (h' Q hQ)⟩
      (fun c Q hQ => ?_) hstrip ?_ hab
    · exact (hlow (inl c) (inr (inl (inl c))) rfl Q hQ).trans
        (hup (inr (inl (inl c))) (inl c) rfl Q hQ)
    · intro Q hQ
      show back (inr (inr (g true none, !p.side))) ∈ _ ↔
        back (inr (inr (g false none, !p.side))) ∈ _
      rw [hhi, hlo]
      have hJ : p.capPiece (inr (inr (none, !p.side))) = inr p.joined :=
        congrArg inr (strip_of_mem (outer_mem_joined true))
      by_cases hl : p.IsLoop
      · exact (hup _ (inr (inl (inr ⟨(), hl⟩))) hJ Q hQ).trans
          (hlow (inr (inl (inr ⟨(), hl⟩))) _ hJ.symm Q hQ)
      · set y := S.interval (p.mark true, !p.side) with hy'
        have hy : ∀ w, y.1 ≠ p.mark w := fun w h => hl (isLoop_of_interval_outer h).1
        have hy₂ : p.capPiece (inr (inr (some ⟨y.1, hy⟩, y.2))) = inr p.joined :=
          congrArg inr (((congrArg p.strip hy').trans (strip_interval _)).trans
            (strip_of_mem (outer_mem_joined true)))
        refine (hup _ (inr (inr (some ⟨y.1, hy⟩, y.2))) (hJ.trans hy₂.symm) Q hQ).trans
          (Iff.trans (iff_of_eq (congrArg (· ∈ Q.boundary) ?_))
            (hlow (inr (inr (some ⟨y.1, hy⟩, y.2))) _ (hy₂.trans hJ.symm) Q hQ))
        exact congrArg (fun z => inr (inr (inr (z, y.2))))
          (Quot.sound (⟨⟨y.1, hy⟩, rfl, rfl⟩ : SeamsJoined p.capPair p.cupPair
            (inl (some ⟨y.1, hy⟩)) (inr (some ⟨y.1, hy⟩)))).symm
  · have h₁ := p.eulerChar_capPair
    have h₂ := p.eulerChar_cupPair
    have h₃ : p.turned.eulerChar ≤ 0 := p.eulerChar_turned_le
    exact le_trans h₃ (by omega)

variable {R : Type} [CommRing R] {ω : Rˣ} {rels : Set (DisorientedPicture R)}

/-- The cap of a pair followed by its cup is `ω` or `ω⁻¹` times the product, as the interval
between the marks is on their fringed side or on the other. -/
theorem ofSurface_capPair_comp_cupPair (hrels : dottedNeckRelations R ω ⊆ rels) :
    (DisorientedLocalCob.ofSurface p.capPair : (DisorientedLocalCob.of S :
        DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of p.removed) ≫
      DisorientedLocalCob.ofSurface p.cupPair =
      ((cond p.side ω ω⁻¹ : Rˣ) : R) • 𝟙 (DisorientedLocalCob.of S : DisorientedLocalCob rels) := by
  have hrec : (DisorientedLocalCob.ofSurface (insertPicture S (FourMarks.picture false)) :
      (DisorientedLocalCob.of _ : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of S) =
      ((ω⁻¹ : Rˣ) : R) • DisorientedLocalCob.ofSurface (insertPicture S (FourMarks.picture true)) :=
    ofSurface_insertPicture_eq_smul S (hrels (by simp [dottedNeckRelations, FourMarks.picture_eq]))
  have hturn : (DisorientedLocalCob.ofSurface (insertPicture S (FourMarks.picture p.side)) :
      (DisorientedLocalCob.of _ : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of S) =
      ((cond p.side ω ω⁻¹ : Rˣ) : R) •
        DisorientedLocalCob.ofSurface (insertPicture S (FourMarks.picture (!p.side))) := by
    cases p.side
    · exact hrec
    · rw [Bool.not_true, hrec, smul_smul, cond_true, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, one_smul]
  have hone : (DisorientedLocalCob.ofSurface (DisorientedSurface.refl S) :
      (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of S) = 𝟙 _ :=
    (CategoryTheory.Quotient.functor _).map_id _
  rw [DisorientedLocalCob.ofSurface_comp,
    ofSurface_congr (p.isHomeomorphic_capPair_cupPair.trans p.isHomeomorphic_cut_turned.symm),
    ← DisorientedLocalCob.ofSurface_comp, hturn, Linear.comp_smul,
    DisorientedLocalCob.ofSurface_comp, ofSurface_congr p.isHomeomorphic_cut_upright, hone]

end MarkPair

end Canon.ClarkMorrisonWalker

end
