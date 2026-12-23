import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.CollarPictures
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.PairSurfaces

/-!
# The product cut at a pair of marks

A product cut along a circle that meets the two seams over a pair of marks has Euler
characteristic minus one; filled with two upright seams it is the product again.

## Main definitions

* `ClarkMorrisonWalker.MarkPair.cut`: the product with the four marks cut out.

## Main results

* `ClarkMorrisonWalker.MarkPair.neg_one_le_eulerChar_cut`,
  `ClarkMorrisonWalker.MarkPair.isHomeomorphic_cut_upright`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan ComponentData Sum Relation DisorientedSurface LocalPictures

namespace DisorientedSurface

variable {S T : DisorientedSmoothing} {Z Q : Type} [Fintype Z] [DecidableEq Z] [DecidableEq Q]
  {o : S.Mark ⊕ T.Mark → Z} {piece : SurfaceAtom S T Z → Q}

/-- Atoms of one piece are on a region of the surface made of the pieces. -/
theorem exists_mem_regions_ofPieces (h₁ h₂ h₃) {a c : SurfaceAtom S T Z}
    (h : piece a = piece c) :
    ∃ r ∈ (ofPieces o h₁ h₂ piece h₃).regions, a ∈ r.boundary ∧ c ∈ r.boundary :=
  ⟨_, Multiset.mem_map.2 ⟨piece a, Finset.mem_image_of_mem piece (Finset.mem_univ a), rfl⟩,
    (@Finset.mem_filter _ _ (_) _ _).2 ⟨Finset.mem_univ a, rfl⟩,
    (@Finset.mem_filter _ _ (_) _ _).2 ⟨Finset.mem_univ c, h.symm⟩⟩

/-- No region of a surface made of pieces is closed. -/
theorem nonempty_boundary_ofPieces (h₁ h₂ h₃) :
    ∀ r ∈ (ofPieces o h₁ h₂ piece h₃).regions, r.boundary.Nonempty := fun r hr => by
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hr
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hq
  exact ⟨a, (@Finset.mem_filter _ _ (_) _ _).2 ⟨Finset.mem_univ a, rfl⟩⟩

/-- A surface made of pieces has no dots. -/
theorem isUndotted_of_pieces (h₁ h₂ h₃) : (ofPieces o h₁ h₂ piece h₃).IsUndotted := fun r hr => by
  obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hr
  rfl

/-- Four times the Euler characteristic of a surface made of pieces, with the sides of marks, is
four times the sum of the Euler characteristics of the pieces. -/
theorem four_mul_eulerChar_ofPieces_add_card (h₁ h₂ h₃) :
    4 * (ofPieces o h₁ h₂ piece h₃).eulerChar + Fintype.card (BoundarySide S T) =
      4 * ∑ q ∈ Finset.univ.image piece,
        (2 - (((Finset.univ.filter fun a => piece a = q).image (boundaryCurve o)).card : ℤ)) := by
  have hsum : ∑ q ∈ Finset.univ.image piece,
      ((Finset.univ.filter fun x => piece (sideAtom o x) = q).card : ℤ) =
        Fintype.card (BoundarySide S T) := by
    rw [← Nat.cast_sum, ← Finset.card_univ]
    exact congrArg Nat.cast (Finset.card_eq_sum_card_fiberwise fun x _ =>
      Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))).symm
  rw [four_mul_eulerChar_ofPieces h₁ h₂ h₃, Finset.mul_sum]
  simp only [pieceDegree, Finset.sum_sub_distrib, hsum, sub_add_cancel]

omit [DecidableEq Z] [DecidableEq Q] in
/-- An atom from which the intervals lead back to it is a boundary curve of its own. -/
theorem boundaryCurve_eq_singleton_of_forall {a : SurfaceAtom S T Z}
    (h : ∀ x, sideAtom o x = a → sideAtom o (boundaryInterval S T x) = a) :
    boundaryCurve o a = {a} := by
  have key : ∀ u v, EqvGen (IntervalStep o) u v → (u = a ↔ v = a) := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      obtain ⟨x, rfl, rfl⟩ := huv
      refine ⟨h x, fun e => ?_⟩
      rw [← h _ e, boundaryInterval_boundaryInterval]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  ext b
  simp only [boundaryCurve, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hb => (key _ _ hb).1 rfl, fun hb => hb ▸ .refl _⟩

end DisorientedSurface

variable {S : DisorientedSmoothing}

/-- The pieces of the product, read on the atoms of a surface from a diagram to itself. -/
def straightPiece : SurfaceAtom S S S.Mark → S.Circle ⊕ Finset (S.Mark × Bool) :=
  Sum.elim inl (Sum.elim inl fun x => inr {x, S.interval x})

theorem straightPiece_interval (x : BoundarySide S S) :
    straightPiece (sideAtom (Sum.elim id id) (boundaryInterval S S x)) =
      straightPiece (sideAtom (Sum.elim id id) x) := by
  rcases x with ⟨m | m, b⟩ <;>
  · show inr {S.interval (m, b), S.interval (S.interval (m, b))} = inr {(m, b), S.interval (m, b)}
    rw [S.interval_interval, Finset.pair_comm]

variable (S) in
/-- Twice the number of intervals is the number of sides. -/
theorem two_mul_card_intervals :
    2 * (Finset.univ.image fun x : S.Mark × Bool => ({x, S.interval x} : Finset _)).card =
      2 * Fintype.card S.Mark := by
  have h : (Finset.univ : Finset (S.Mark × Bool)).card =
      ∑ q ∈ Finset.univ.image fun x : S.Mark × Bool => ({x, S.interval x} : Finset _), 2 := by
    rw [Finset.card_eq_sum_card_image (fun x : S.Mark × Bool => ({x, S.interval x} : Finset _))
      Finset.univ]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hq
    rw [show (Finset.univ.filter fun y => ({y, S.interval y} : Finset _) = {x, S.interval x}) =
      {x, S.interval x} by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h => h ▸ Finset.mem_insert_self _ _, fun h => ?_⟩
        rcases Finset.mem_insert.1 h with rfl | h
        · rfl
        · rw [Finset.mem_singleton.1 h, S.interval_interval, Finset.pair_comm],
      Finset.card_pair (S.interval_ne x).symm]
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Finset.sum_const, smul_eq_mul] at h
  omega

variable (S) in
theorem product_pairs (z : S.Mark) : ∃ a c, isEntry S S a = true ∧ isEntry S S c = false ∧
    ∀ i, Sum.elim id id i = z ↔ i = a ∨ i = c := by
  cases hz : S.isSink z
  · exact ⟨inr z, inl z, by simp [isEntry, hz], by simp [isEntry, hz],
      fun i => by rcases i with i | i <;> simp⟩
  · exact ⟨inl z, inr z, by simp [isEntry, hz], by simp [isEntry, hz],
      fun i => by rcases i with i | i <;> simp⟩

variable (S) in
/-- The product, given by its pieces. -/
def straightSurface : DisorientedSurface S S :=
  ofPieces (Sum.elim id id) (card_ends_of_pairs (product_pairs S)).1
    (card_ends_of_pairs (product_pairs S)).2 straightPiece straightPiece_interval

variable (S) in
/-- The pieces of the product have Euler characteristic at most zero together. -/
theorem eulerChar_straightSurface_le : (straightSurface S).eulerChar ≤ 0 := by
  have h := four_mul_eulerChar_ofPieces_add_card (card_ends_of_pairs (product_pairs S)).1
    (card_ends_of_pairs (product_pairs S)).2 (piece := straightPiece) straightPiece_interval
  have himg : Finset.univ.image (straightPiece (S := S)) = (Finset.univ : Finset S.Circle).disjSum
      (Finset.univ.image fun x : S.Mark × Bool => ({x, S.interval x} : Finset _)) := by
    ext (c | q)
    · simp only [Finset.inl_mem_disjSum, Finset.mem_univ, iff_true]
      exact Finset.mem_image.2 ⟨inl c, Finset.mem_univ _, rfl⟩
    · simp [straightPiece]
  have hcircle : ∀ c, 2 ≤ ((Finset.univ.filter fun a => straightPiece (S := S) a = inl c).image
      (boundaryCurve (Sum.elim id id : S.Mark ⊕ S.Mark → S.Mark))).card := fun c => by
    refine Finset.one_lt_card.2 ⟨_, Finset.mem_image_of_mem _ (a := inl c)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩),
      _, Finset.mem_image_of_mem _ (a := inr (inl c))
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩), ?_⟩
    rw [boundaryCurve_eq_singleton_of_forall fun x e => by simp [sideAtom] at e,
      boundaryCurve_eq_singleton_of_forall fun x e => by simp [sideAtom] at e]
    simp
  have hstrip : ∀ q ∈ Finset.univ.image fun x : S.Mark × Bool => ({x, S.interval x} : Finset _),
      1 ≤ ((Finset.univ.filter fun a => straightPiece (S := S) a = inr q).image
        (boundaryCurve (Sum.elim id id : S.Mark ⊕ S.Mark → S.Mark))).card := fun q hq => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hq
    exact Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (a := inr (inr x))
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)⟩
  rw [himg, Finset.sum_disjSum] at h
  have h₁ := Finset.sum_le_sum (s := (Finset.univ : Finset S.Circle)) fun c _ =>
    show 2 - (((Finset.univ.filter fun a => straightPiece (S := S) a = inl c).image
      (boundaryCurve (Sum.elim id id : S.Mark ⊕ S.Mark → S.Mark))).card : ℤ) ≤ 0 by
        have := hcircle c; omega
  have h₂ := Finset.sum_le_sum fun q hq =>
    show 2 - (((Finset.univ.filter fun a => straightPiece (S := S) a = inr q).image
      (boundaryCurve (Sum.elim id id : S.Mark ⊕ S.Mark → S.Mark))).card : ℤ) ≤ 1 by
        have := hstrip q hq; omega
  rw [Finset.sum_const, nsmul_eq_mul] at h₁ h₂
  have h₃ := two_mul_card_intervals S
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat] at h h₃
  change 4 * (straightSurface S).eulerChar + _ = _ at h
  simp only [mul_zero, mul_one] at h₁ h₂
  omega

variable (S) in
/-- The product is made of its pieces. -/
theorem isHomeomorphic_straightSurface :
    (DisorientedSurface.refl S).IsHomeomorphic (straightSurface S) := by
  refine isHomeomorphic_ofPieces _ _ _ _ (isUndotted_refl S) (fun r hr => ?_) (Equiv.refl S.Mark)
    (fun _ => rfl) (fun a b hab r hr ha => ?_)
    ((eulerChar_straightSurface_le S).trans_eq (eulerChar_refl S).symm)
  · obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.1 hr
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hB
    rcases z with z | z <;> exact Finset.insert_nonempty _ _
  · have hid : renameSeams (S := S) (T := S) (Equiv.refl S.Mark) = id := by
      funext a; rcases a with a | a | a <;> rfl
    change straightPiece (renameSeams (S := S) (T := S) (Equiv.refl S.Mark) a) =
      straightPiece (renameSeams (S := S) (T := S) (Equiv.refl S.Mark) b) at hab
    erw [hid] at hab
    obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.1 hr
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hB
    rcases z with c | x
    · have hc : ∀ d, straightPiece d = inl c → d ∈ ({inl c, inr (inl c)} : Finset _) := by
        rintro (d | d | d) hd <;> simp [straightPiece] at hd <;> simp [hd]
      refine hc b (hab.symm.trans ?_)
      rcases Finset.mem_insert.1 ha with rfl | ha
      · rfl
      · rw [Finset.mem_singleton.1 ha]; rfl
    · have hx : ∀ d : SurfaceAtom S S S.Mark, straightPiece d = inr {x, S.interval x} →
          d ∈ ({inr (inr x), inr (inr (S.interval x))} : Finset _) := by
        rintro (d | d | d) hd <;> simp [straightPiece] at hd
        have := hd ▸ Finset.mem_insert_self d {S.interval d}
        simpa using this
      refine hx b (hab.symm.trans ?_)
      rcases Finset.mem_insert.1 ha with rfl | ha
      · rfl
      · rw [Finset.mem_singleton.1 ha]
        show inr {S.interval x, S.interval (S.interval x)} = _
        rw [S.interval_interval, Finset.pair_comm]

namespace MarkPair

variable (p : MarkPair S)

/-- The mark of the picture at the lower (`e = false`) or upper end of the cut seam at a mark. -/
def fourMark (w e : Bool) : Bool × Bool :=
  cond p.side (e, w) (w, e)

theorem seamIndex_fourMark (w e : Bool) :
    FourMarks.seamIndex (!p.side) (p.fourMark w e) = w ∧
      FourMarks.seamIndex p.side (p.fourMark w e) = e := by
  cases h : p.side <;> simp [fourMark, FourMarks.seamIndex, h]

theorem fourMark_seamIndex (m : Bool × Bool) :
    p.fourMark (FourMarks.seamIndex (!p.side) m) (FourMarks.seamIndex p.side m) = m := by
  cases h : p.side <;> simp [fourMark, FourMarks.seamIndex, h]

/-- The seam of the cut product at a mark: the upper halves of the two are `inr`. -/
def cutSeamOf : S.Mark ⊕ (S.Mark ⊕ (Bool × Bool)) → S.Mark ⊕ Bool :=
  Sum.elim inl (Sum.elim
    (fun x => if x = p.mark true then inr true else if x = p.mark false then inr false else inl x)
    fun m => cond (FourMarks.seamIndex p.side m) (inr (FourMarks.seamIndex (!p.side) m))
      (inl (p.mark (FourMarks.seamIndex (!p.side) m))))

theorem cutSeamOf_mark (w : Bool) : p.cutSeamOf (inr (inl (p.mark w))) = inr w := by
  cases w <;> simp [cutSeamOf, p.mark_injective.eq_iff]

theorem cutSeamOf_rest {x : S.Mark} (h : ∀ w, x ≠ p.mark w) :
    p.cutSeamOf (inr (inl x)) = inl x := by
  simp [cutSeamOf, h true, h false]

theorem cutSeamOf_fourMark (w e : Bool) :
    p.cutSeamOf (inr (inr (p.fourMark w e))) = cond e (inr w) (inl (p.mark w)) := by
  simp [cutSeamOf, p.seamIndex_fourMark w e]

theorem cut_pairs (z : S.Mark ⊕ Bool) :
    ∃ a c, isEntry S (DisorientedSmoothing.disjointUnion S fourMarks) a = true ∧
      isEntry S (DisorientedSmoothing.disjointUnion S fourMarks) c = false ∧
      ∀ i, p.cutSeamOf i = z ↔ i = a ∨ i = c := by
  have orient : ∀ a c, isEntry S (DisorientedSmoothing.disjointUnion S fourMarks) c =
      (!isEntry S (DisorientedSmoothing.disjointUnion S fourMarks) a) →
      (∀ i, p.cutSeamOf i = z ↔ i = a ∨ i = c) →
      ∃ a c, isEntry S (DisorientedSmoothing.disjointUnion S fourMarks) a = true ∧
        isEntry S (DisorientedSmoothing.disjointUnion S fourMarks) c = false ∧
        ∀ i, p.cutSeamOf i = z ↔ i = a ∨ i = c := fun a c hne hi => by
    cases ha : isEntry S (DisorientedSmoothing.disjointUnion S fourMarks) a <;> rw [ha] at hne
    · exact ⟨c, a, hne, ha, fun i => (hi i).trans or_comm⟩
    · exact ⟨a, c, ha, hne, hi⟩
  have hfour : ∀ (m : Bool × Bool) (w e : Bool), (cond (FourMarks.seamIndex p.side m)
      (inr (FourMarks.seamIndex (!p.side) m) : S.Mark ⊕ Bool)
      (inl (p.mark (FourMarks.seamIndex (!p.side) m))) = cond e (inr w) (inl (p.mark w))) ↔
      m = p.fourMark w e := fun m w e => by
    constructor
    · intro h
      have he : FourMarks.seamIndex p.side m = e := by
        revert h; cases FourMarks.seamIndex p.side m <;> cases e <;> simp
      subst he
      conv_lhs => rw [← p.fourMark_seamIndex m]
      congr 1
      cases hm : FourMarks.seamIndex p.side m <;> simpa [hm, p.mark_injective.eq_iff] using h
    · rintro rfl
      rw [(p.seamIndex_fourMark w e).1, (p.seamIndex_fourMark w e).2]
  have hsink : ∀ w e, ((p.fourMark w e).1 == (p.fourMark w e).2) = (w == e) := by
    intro w e; cases h : p.side <;> cases w <;> cases e <;> simp [fourMark, h]
  rcases z with x | w
  · by_cases h : ∀ w, x ≠ p.mark w
    · refine orient (inl x) (inr (inl x)) (by simp [isEntry]) ?_
      rintro (y | y | m)
      · simp [cutSeamOf]
      · by_cases hy : ∀ w, y ≠ p.mark w
        · simp [p.cutSeamOf_rest hy]
        · obtain ⟨v, rfl⟩ := not_forall_not.1 hy
          simp [p.cutSeamOf_mark, (h v).symm]
      · cases hm : FourMarks.seamIndex p.side m <;> simp [cutSeamOf, hm, (h _).symm]
    · obtain ⟨w, rfl⟩ := not_forall_not.1 h
      refine orient (inl (p.mark w)) (inr (inr (p.fourMark w false))) ?_ ?_
      · simp only [isEntry, Sum.elim_inl, Sum.elim_inr, hsink, p.isSink_mark]
        cases w <;> rfl
      rintro (y | y | m)
      · simp [cutSeamOf]
      · by_cases hy : ∀ w, y ≠ p.mark w
        · simp [p.cutSeamOf_rest hy, hy w]
        · obtain ⟨v, rfl⟩ := not_forall_not.1 hy
          simp [p.cutSeamOf_mark]
      · simpa [cutSeamOf] using hfour m w false
  · refine orient (inr (inl (p.mark w))) (inr (inr (p.fourMark w true))) ?_ ?_
    · simp only [isEntry, Sum.elim_inl, Sum.elim_inr, hsink, p.isSink_mark]
      cases w <;> rfl
    rintro (y | y | m)
    · simp [cutSeamOf]
    · by_cases hy : ∀ w, y ≠ p.mark w
      · simp [p.cutSeamOf_rest hy, hy w]
      · obtain ⟨v, rfl⟩ := not_forall_not.1 hy
        simp [p.cutSeamOf_mark, p.mark_injective.eq_iff]
    · simpa [cutSeamOf] using hfour m w true

/-- The region of an atom of the cut product: an annulus on each circle, and a disc on each
boundary curve through a seam. -/
def cutPiece : SurfaceAtom S (DisorientedSmoothing.disjointUnion S fourMarks) (S.Mark ⊕ Bool) →
    S.Circle ⊕
      Finset (SurfaceAtom S (DisorientedSmoothing.disjointUnion S fourMarks) (S.Mark ⊕ Bool)) :=
  Sum.elim inl (Sum.elim (fun c => inl (Sum.elim id Empty.elim c))
    fun z => inr (boundaryCurve p.cutSeamOf (inr (inr z))))

theorem cutPiece_interval
    (x : BoundarySide S (DisorientedSmoothing.disjointUnion S fourMarks)) :
    p.cutPiece (sideAtom p.cutSeamOf
        (boundaryInterval S (DisorientedSmoothing.disjointUnion S fourMarks) x)) =
      p.cutPiece (sideAtom p.cutSeamOf x) :=
  congrArg inr (boundaryCurve_eq_iff.2 (EqvGen.symm _ _ (.rel _ _ ⟨x, rfl, rfl⟩)))

set_option synthInstance.maxSize 512 in
-- the atoms of the cut product are a nested sum
/-- The product with the four marks cut out. -/
def cut : DisorientedSurface S (DisorientedSmoothing.disjointUnion S fourMarks) :=
  ofPieces p.cutSeamOf (card_ends_of_pairs p.cut_pairs).1 (card_ends_of_pairs p.cut_pairs).2
    p.cutPiece p.cutPiece_interval

/-- The mark of a seam of the cut product. -/
def cutMark : S.Mark ⊕ Bool → S.Mark :=
  Sum.elim id p.mark

theorem cutMark_bottom (x : S.Mark) : p.cutMark (p.cutSeamOf (inl x)) = x :=
  rfl

theorem cutMark_top (x : S.Mark) : p.cutMark (p.cutSeamOf (inr (inl x))) = x := by
  by_cases h : ∀ w, x ≠ p.mark w
  · rw [p.cutSeamOf_rest h]; rfl
  · obtain ⟨w, rfl⟩ := not_forall_not.1 h
    rw [p.cutSeamOf_mark]; rfl

/-- The interval of an atom of the cut product, and whether it is the upper half of the interval
between the pair. -/
def cutLabel : (S.Mark ⊕ Bool) × Bool → Finset (S.Mark × Bool) × Bool := fun z =>
  ({(p.cutMark z.1, z.2), S.interval (p.cutMark z.1, z.2)}, z.1.isRight && (z.2 == p.side))

/-- One step along the intervals keeps the label. -/
theorem cutLabel_interval (y : BoundarySide S (DisorientedSmoothing.disjointUnion S fourMarks)) :
    p.cutLabel (p.cutSeamOf y.1, y.2) = p.cutLabel
      (p.cutSeamOf (boundaryInterval S (DisorientedSmoothing.disjointUnion S fourMarks) y).1,
        (boundaryInterval S (DisorientedSmoothing.disjointUnion S fourMarks) y).2) := by
  rcases y with ⟨x | x | m, s⟩
  · show _ = p.cutLabel (p.cutSeamOf (inl (S.interval (x, s)).1), (S.interval (x, s)).2)
    refine Prod.ext ?_ rfl
    simp [cutLabel, cutMark_bottom, S.interval_interval, Finset.pair_comm]
  · show _ = p.cutLabel (p.cutSeamOf (inr (inl (S.interval (x, s)).1)), (S.interval (x, s)).2)
    refine Prod.ext ?_ ?_
    · simp [cutLabel, cutMark_top, S.interval_interval, Finset.pair_comm]
    · have key : ∀ z : S.Mark × Bool,
          ((p.cutSeamOf (inr (inl z.1))).isRight && (z.2 == p.side)) = true →
            ((p.cutSeamOf (inr (inl (S.interval z).1))).isRight &&
              ((S.interval z).2 == p.side)) = true := by
        intro z hz
        by_cases h : ∀ w, z.1 ≠ p.mark w
        · rw [p.cutSeamOf_rest h] at hz; simp at hz
        · obtain ⟨w, hw⟩ := not_forall_not.1 h
          have hs : z.2 = p.side := by simpa [hw, p.cutSeamOf_mark] using hz
          rw [show z = (p.mark w, p.side) from Prod.ext hw hs, p.interval_mark]
          simp [p.cutSeamOf_mark]
      refine Bool.eq_iff_iff.2 ⟨key (x, s), fun h => ?_⟩
      simpa [cutLabel, S.interval_interval] using key (S.interval (x, s)) h
  · obtain ⟨w, e, rfl⟩ : ∃ w e, m = p.fourMark w e := ⟨_, _, (p.fourMark_seamIndex m).symm⟩
    rcases Bool.eq_or_eq_not s p.side with rfl | rfl
    · have hi : (boundaryInterval S (DisorientedSmoothing.disjointUnion S fourMarks)
          (inr (inr (p.fourMark w e)), p.side)) = (inr (inr (p.fourMark (!w) e)), p.side) := by
        cases h : p.side <;> simp [boundaryInterval, fourMark, h]
      rw [hi]
      refine Prod.ext ?_ ?_
      · cases e <;>
          simp [cutLabel, cutSeamOf_fourMark, cutMark, p.interval_mark, Finset.pair_comm]
      · cases e <;> simp [cutLabel, cutSeamOf_fourMark]
    · have hi : (boundaryInterval S (DisorientedSmoothing.disjointUnion S fourMarks)
          (inr (inr (p.fourMark w e)), !p.side)) = (inr (inr (p.fourMark w (!e))), !p.side) := by
        cases h : p.side <;> simp [boundaryInterval, fourMark, h]
      rw [hi]
      refine Prod.ext ?_ ?_
      · cases e <;> simp [cutLabel, cutSeamOf_fourMark, cutMark]
      · simp [cutLabel]

set_option synthInstance.maxSize 512 in
-- the atoms of the cut product are a nested sum
/-- The cut product has Euler characteristic at least minus one. -/
theorem neg_one_le_eulerChar_cut : -1 ≤ p.cut.eulerChar := by
  classical
  have h := four_mul_eulerChar_ofPieces_add_card (card_ends_of_pairs p.cut_pairs).1
    (card_ends_of_pairs p.cut_pairs).2 (piece := p.cutPiece) p.cutPiece_interval
  let curve : (S.Mark ⊕ Bool) × Bool →
      Finset (SurfaceAtom S (DisorientedSmoothing.disjointUnion S fourMarks) (S.Mark ⊕ Bool)) :=
    fun z => boundaryCurve p.cutSeamOf (inr (inr z))
  have himg : Finset.univ.image p.cutPiece =
      (Finset.univ : Finset S.Circle).disjSum (Finset.univ.image curve) := by
    ext (c | q)
    · simp only [Finset.inl_mem_disjSum, Finset.mem_univ, iff_true]
      exact Finset.mem_image.2 ⟨inl c, Finset.mem_univ _, rfl⟩
    · simp [cutPiece, curve]
  rw [himg, Finset.sum_disjSum] at h
  have h₁ := Finset.sum_le_sum (s := (Finset.univ : Finset S.Circle)) fun c _ =>
    show (0 : ℤ) ≤ 2 - (((Finset.univ.filter fun a => p.cutPiece a = inl c).image
      (boundaryCurve p.cutSeamOf)).card : ℤ) by
        have hs : ((Finset.univ.filter fun a => p.cutPiece a = inl c).image
            (boundaryCurve p.cutSeamOf)).card ≤ 2 := by
          refine Finset.card_image_le.trans ((Finset.card_le_card (t := {inl c, inr (inl (inl c))})
            fun a ha => ?_).trans Finset.card_le_two)
          replace ha := (Finset.mem_filter.1 ha).2
          rcases a with a | (a | a) | a
          · simpa [cutPiece] using ha
          · simpa [cutPiece] using ha
          · exact a.elim
          · simp [cutPiece] at ha
        omega
  have h₂ := Finset.sum_le_sum (s := Finset.univ.image curve) fun q _ =>
    show (1 : ℤ) ≤ 2 - (((Finset.univ.filter fun a => p.cutPiece a = inr q).image
      (boundaryCurve p.cutSeamOf)).card : ℤ) by
        have hs : ((Finset.univ.filter fun a => p.cutPiece a = inr q).image
            (boundaryCurve p.cutSeamOf)).card ≤ 1 := by
          refine (Finset.card_le_card (t := {q}) fun C hC => ?_).trans
            (Finset.card_singleton q).le
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hC
          replace ha := (Finset.mem_filter.1 ha).2
          rcases a with a | a | a <;> simp [cutPiece] at ha ⊢
          exact ha
        omega
  rw [Finset.sum_const, nsmul_eq_mul] at h₁ h₂
  -- there are at least as many curves as intervals, and one more
  let L : Finset (Finset (S.Mark × Bool) × Bool) := Finset.univ.image p.cutLabel
  have hL : L.card ≤ (Finset.univ.image curve).card := by
    refine (Finset.card_le_card fun l hl => ?_).trans
      (Finset.card_image_le (f := fun C => if hC : ∃ z, curve z = C then p.cutLabel hC.choose
        else (∅, false)))
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hl
    refine Finset.mem_image.2 ⟨curve z, Finset.mem_image_of_mem _ (Finset.mem_univ z), ?_⟩
    rw [dif_pos ⟨z, rfl⟩]
    have hC : ∃ z', curve z' = curve z := ⟨z, rfl⟩
    have key : ∀ u v : SurfaceAtom S (DisorientedSmoothing.disjointUnion S fourMarks)
        (S.Mark ⊕ Bool), EqvGen (IntervalStep p.cutSeamOf) u v →
        Sum.elim (fun _ => none) (Sum.elim (fun _ => none) fun z => some (p.cutLabel z)) u =
          Sum.elim (fun _ => none) (Sum.elim (fun _ => none) fun z => some (p.cutLabel z)) v := by
      intro u v huv
      induction huv with
      | rel u v huv => obtain ⟨y, rfl, rfl⟩ := huv; exact congrArg some (p.cutLabel_interval y)
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact Option.some.inj (key _ _ (boundaryCurve_eq_iff.1 hC.choose_spec))
  have hcard : (Finset.univ.image fun x : S.Mark × Bool => ({x, S.interval x} : Finset _)).card +
      1 ≤ L.card := by
    refine (le_of_eq ?_).trans (Finset.card_le_card (s := ((Finset.univ.image
      fun x : S.Mark × Bool => ({x, S.interval x} : Finset _)).map
        ⟨fun q => (q, false), fun _ _ e => congrArg Prod.fst e⟩) ∪
          {({(p.mark true, p.side), (p.mark false, p.side)}, true)}) fun l hl => ?_)
    · rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_singleton]
      refine Finset.disjoint_singleton_right.2 fun hm => ?_
      obtain ⟨q, -, hq⟩ := Finset.mem_map.1 hm
      exact Bool.false_ne_true (congrArg Prod.snd hq)
    · rcases Finset.mem_union.1 hl with hl | hl
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hl
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hq
        exact Finset.mem_image.2
          ⟨(inl x.1, x.2), Finset.mem_univ _, by simp [cutLabel, cutMark]; rfl⟩
      · rw [Finset.mem_singleton.1 hl]
        exact Finset.mem_image.2 ⟨(inr true, p.side), Finset.mem_univ _,
          by simp [cutLabel, cutMark, p.interval_mark]⟩
  have h₃ := two_mul_card_intervals S
  change 4 * p.cut.eulerChar + _ = _ at h
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat] at h h₃
  simp only [mul_zero, mul_one] at h₁ h₂
  omega

/-- A picture on the four marks has Euler characteristic one. -/
theorem eulerChar_picture (q : Bool) : (FourMarks.picture q).eulerChar = 1 := by
  have h := (FourMarks.picture q).four_mul_eulerChar
  rw [FourMarks.regions_picture] at h
  erw [Multiset.map_map] at h
  have hd : ((Finset.univ : Finset (Option Bool)).val.map fun v : Option Bool =>
      if v = none then (0 : ℤ) else 2).sum = 4 := by decide
  erw [hd] at h
  omega

/-- The seams of the cut product filled with upright seams. -/
def uprightSeam : p.cut.Seam ⊕ (FourMarks.picture (!p.side)).Seam → S.Mark :=
  Sum.elim p.cutMark p.mark

theorem uprightSeam_joined (a b : p.cut.Seam ⊕ (FourMarks.picture (!p.side)).Seam)
    (h : PictureJoined p.cut (FourMarks.picture (!p.side)) a b) :
    p.uprightSeam a = p.uprightSeam b := by
  obtain ⟨m, rfl, rfl⟩ := h
  show p.cutMark (p.cutSeamOf (inr (inr m))) = p.mark (FourMarks.seamIndex (!p.side) m)
  conv_lhs => rw [← p.fourMark_seamIndex m, p.cutSeamOf_fourMark]
  cases FourMarks.seamIndex p.side m <;> rfl

theorem uprightSeam_conn (a : p.cut.Seam ⊕ (FourMarks.picture (!p.side)).Seam) :
    EqvGen (PictureJoined p.cut (FourMarks.picture (!p.side))) a
      (inl (inl (p.uprightSeam a))) := by
  have low : ∀ w, EqvGen (PictureJoined p.cut (FourMarks.picture (!p.side)))
      (inr w) (inl (inl (p.mark w))) := fun w => by
    refine EqvGen.symm _ _ (.rel _ _ ⟨p.fourMark w false, ?_, ?_⟩)
    · exact congrArg inl (p.cutSeamOf_fourMark w false).symm
    · exact congrArg inr (p.seamIndex_fourMark w false).1.symm
  rcases a with (x | w) | w
  · exact .refl _
  · refine (EqvGen.rel _ _ ⟨p.fourMark w true, ?_, ?_⟩).trans _ (inr w) _ (low w)
    · exact congrArg inl (p.cutSeamOf_fourMark w true).symm
    · exact congrArg inr (p.seamIndex_fourMark w true).1.symm
  · exact low w

set_option synthInstance.maxSize 512 in
-- the atoms of the cut product are a nested sum
/-- Filled with upright seams, the cut product is the product. -/
theorem isHomeomorphic_cut_upright :
    (p.cut.stack (insertPicture S (FourMarks.picture (!p.side)))).IsHomeomorphic
      (DisorientedSurface.refl S) := by
  classical
  refine (isHomeomorphic_stack_insertPicture_ofPieces (S := S) (T := S) (Z := S.Mark)
    (o := Sum.elim id id) (piece := straightPiece) (W := p.cut)
    (P := FourMarks.picture (!p.side)) _ _ _ (isUndotted_of_pieces _ _ _)
    (isUndotted_of_pieces _ _ _) (nonempty_boundary_ofPieces _ _ _)
    (nonempty_boundary_ofPieces _ _ _) p.uprightSeam p.uprightSeam_joined
    (fun z => ⟨inl (inl z), rfl⟩) (fun a b hab => (p.uprightSeam_conn a).trans _ _ _
      (EqvGen.symm _ _ (hab ▸ p.uprightSeam_conn b))) (fun m => rfl) p.cutMark_top
    (fun a b hab => ?_) ?_).trans (isHomeomorphic_straightSurface S).symm
  · -- atoms of one piece of the product
    set X := p.cut.regions.map (ComponentData.map (lowerPiece p.uprightSeam)) +
      (FourMarks.picture (!p.side)).regions.map (ComponentData.map (upperPiece p.uprightSeam))
    have hstep : ∀ u v, p.cutPiece u = p.cutPiece v →
        GluedTogether X (lowerPiece p.uprightSeam u) (lowerPiece p.uprightSeam v) := fun u v h => by
      obtain ⟨r, hr, hu, hv⟩ := exists_mem_regions_ofPieces (card_ends_of_pairs p.cut_pairs).1
        (card_ends_of_pairs p.cut_pairs).2 p.cutPiece_interval h
      exact .of_mem (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hr)))
        (Finset.mem_image_of_mem _ hu) (Finset.mem_image_of_mem _ hv)
    rcases a with c | c | x <;> rcases b with d | d | y <;>
      simp [straightPiece] at hab
    · exact hab ▸ fun _ _ => Iff.rfl
    · exact hab ▸ hstep (inl c) (inr (inl (inl c))) rfl
    · exact hab ▸ hstep (inr (inl (inl c))) (inl c) rfl
    · exact hab ▸ fun _ _ => Iff.rfl
    · have hy : y = x ∨ y = S.interval x := by
        simpa using (hab.symm ▸ Finset.mem_insert_self y _ : y ∈ ({x, S.interval x} : Finset _))
      rcases hy with rfl | rfl
      · exact fun _ _ => Iff.rfl
      · exact hstep (inr (inr (inl x.1, x.2))) (inr (inr (inl (S.interval x).1, (S.interval x).2)))
          (p.cutPiece_interval (inl x.1, x.2)).symm
  · have h₁ := p.neg_one_le_eulerChar_cut
    have h₂ := eulerChar_picture (!p.side)
    have h₃ := eulerChar_straightSurface_le S
    exact le_trans h₃ (by omega)

end MarkPair

end Canon.ClarkMorrisonWalker

end
