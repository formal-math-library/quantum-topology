/-
A dot crosses every seam of every surface.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CurlPictures
import Canon.Lemmas.ClarkMorrisonWalker.Halves
import Canon.Models.FurtherTheory.ClarkMorrisonWalker.SeamReversal

/-!
# A dot crosses a seam

The local relations say what a dot costs that crosses a small closed seam.  Reconnecting this with
another seam shows that a dot on a disc crossed by a seam pays the same.  Every seam that ends at
the boundary of a surface crosses such a disc.

## Main results

* `FurtherTheory.SeamArc.cut_comp_upper`: a surface without a disc across a seam, and with it.
* `FurtherTheory.ofSurface_addDot_eq`: a dot crosses a seam.
-/

noncomputable section

open scoped Classical

open CategoryTheory Sum Relation ClarkMorrisonWalker LocalPicture DisorientedSurface SplitSlide
  CurlPictures

namespace FurtherTheory

variable {S T : DisorientedSmoothing}

namespace SeamArc

variable (Y : DisorientedSurface S T) (b : EndMark S T)

/-- The seam at a mark after a disc across the seam that ends at `b` is cut out: `none` is the piece
from the disc to `b`. -/
def seamAt (m : EndMark S T) : Option Y.Seam :=
  if m = b then none else some (Y.seamOf m)

/-- The seams at the marks around the disc as well. -/
def cutSeamOf : EndMark S (T.disjointUnion Halves.marks) → Option Y.Seam
  | inl m => seamAt Y b (inl m)
  | inr (inl (inl s)) => seamAt Y b (inr (inl s))
  | inr (inl (inr _)) => none
  | inr (inr (inl t)) => seamAt Y b (inr (inr t))
  | inr (inr (inr _)) => some (Y.seamOf b)

/-- A piece of boundary before the disc is cut out. -/
def oldPiece : BoundaryPiece S (T.disjointUnion Halves.marks) (Option Y.Seam) →
    BoundaryPiece S T Y.Seam
  | inl c => inl c
  | inr (inl (inl c)) => inr (inl c)
  | inr (inl (inr c)) => c.elim
  | inr (inr (w, i)) => inr (inr (w.getD (Y.seamOf b), i))

/-- At an old mark the seam is the old one, or its last piece. -/
theorem getD_seamAt (m : EndMark S T) : (seamAt Y b m).getD (Y.seamOf b) = Y.seamOf m := by
  rw [seamAt]
  split_ifs with h
  exacts [congrArg Y.seamOf h.symm, rfl]

/-- So the sides at an old mark are the old ones. -/
theorem oldPiece_seamAt (m : EndMark S T) (i : Bool) :
    oldPiece Y b (inr (inr (seamAt Y b m, i))) = sidePiece Y.seamOf m i :=
  congrArg (fun w => inr (inr (w, i))) (getD_seamAt Y b m)

/-- The intervals around the disc join the two pieces of the seam. -/
theorem intervalStep_cut {p q} (h : IntervalStep (cutSeamOf Y b) p q) :
    IntervalStep Y.seamOf (oldPiece Y b p) (oldPiece Y b q) ∨ oldPiece Y b p = oldPiece Y b q := by
  rcases h with ⟨x, rfl, rfl⟩ | ⟨⟨s | s, i⟩, rfl, rfl⟩
  · exact .inl (.inl ⟨x, oldPiece_seamAt .., oldPiece_seamAt ..⟩)
  · exact .inl (.inr ⟨(s, i), oldPiece_seamAt .., oldPiece_seamAt ..⟩)
  · exact .inr rfl

/-- The intervals around the disc keep regions. -/
theorem regionOf_cut {p q} (h : IntervalStep (cutSeamOf Y b) p q) :
    Y.regionOf (oldPiece Y b p) = Y.regionOf (oldPiece Y b q) :=
  (intervalStep_cut Y b h).elim (Y.regionOf_step _ _) (congrArg Y.regionOf)

/-- A piece of boundary after the disc is cut out. -/
def newPiece : BoundaryPiece S T Y.Seam → BoundaryPiece S (T.disjointUnion Halves.marks)
    (Option Y.Seam) :=
  Sum.map id (Sum.map inl (Prod.map some id))

omit b in
/-- Cutting the disc out keeps the boundary curves. -/
theorem natCard_cut (b : EndMark S T) (r : Y.Region) :
    Nat.card (BoundaryCurveOf (cutSeamOf Y b) (fun p => Y.regionOf (oldPiece Y b p)) r) =
      Nat.card (Y.BoundaryCurve r) := by
  have hon : ∀ p, oldPiece Y b (newPiece Y p) = p := by
    rintro (c | c | x)
    exacts [rfl, rfl, rfl]
  let mk (p) (h : Y.regionOf (oldPiece Y b p) = r) :
      BoundaryCurveOf (cutSeamOf Y b) (fun p => Y.regionOf (oldPiece Y b p)) r := Quot.mk _ ⟨p, h⟩
  have hno : ∀ p h h', mk (newPiece Y (oldPiece Y b p)) h = mk p h' := by
    rintro (c | (c | c) | ⟨_ | w, i⟩) h h'
    exacts [rfl, rfl, c.elim, (Quot.sound (.inr ⟨(inr (), i), rfl, rfl⟩)).symm, rfl]
  have hs : ∀ m i h h', mk (newPiece Y (sidePiece Y.seamOf m i)) h =
      mk (inr (inr (seamAt Y b m, i))) h' := fun m i => by
    rw [← oldPiece_seamAt]
    exact hno _
  refine Nat.card_congr ⟨Quot.lift (fun p => Quot.mk _ ⟨oldPiece Y b p.1, p.2⟩) ?_,
    Quot.lift (fun p => mk (newPiece Y p.1) ((congrArg Y.regionOf (hon p.1)).trans p.2)) ?_, ?_, ?_⟩
  · intro p q h
    rcases intervalStep_cut Y b h with h | h
    exacts [Quot.sound h, congrArg (Quot.mk _) (Subtype.ext h)]
  · rintro ⟨_, hp⟩ ⟨_, hq⟩ (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
    · refine (hs _ _ _ ?_).trans ((Quot.sound (.inl ⟨x, rfl, rfl⟩)).trans (hs _ _ _ ?_).symm)
      all_goals rwa [oldPiece_seamAt]
    · refine (hs _ _ _ ?_).trans ((Quot.sound (.inr ⟨(inl x.1, x.2), rfl, rfl⟩)).trans
        (hs _ _ _ ?_).symm)
      all_goals rwa [oldPiece_seamAt]
  · rintro ⟨p, hp⟩
    exact hno p _ hp
  · rintro ⟨p, hp⟩
    exact congrArg (Quot.mk _) (Subtype.ext (hon p))

/-- A mark after the disc is cut out. -/
def newMark : EndMark S T → EndMark S (T.disjointUnion Halves.marks) :=
  Sum.map id (Sum.map inl inl)

/-- The seam at a mark is one of the old ones if it is not the last mark of the seam cut. -/
theorem seamAt_eq_some_iff (m : EndMark S T) (w : Y.Seam) :
    seamAt Y b m = some w ↔ m ≠ b ∧ Y.seamOf m = w := by
  rw [seamAt]
  split_ifs with h <;> simp [h]

/-- The surface with a disc cut out that the seam ending at `b` crosses. -/
def cut (hb : b.isEntry = false) : DisorientedSurface S (T.disjointUnion Halves.marks) where
  Seam := Option Y.Seam
  Region := Y.Region
  seamOf := cutSeamOf Y b
  regionOf p := Y.regionOf (oldPiece Y b p)
  regionOf_step _ _ h := regionOf_cut Y b h
  euler := Y.euler
  dots := Y.dots
  seam_ends w := by
    have hnew : ∀ m : EndMark S T, cutSeamOf Y b (newMark m) = seamAt Y b m := by
      rintro (m | m | m) <;> rfl
    have hinj : Function.Injective (newMark : EndMark S T → _) := by
      rintro (m | m | m) (m' | m' | m') h <;> cases h <;> rfl
    have hentry : ∀ m : EndMark S T, (newMark m).isEntry = m.isEntry := by
      rintro ((m | m) | m | m) <;> rfl
    have hcases : ∀ {P : EndMark S (T.disjointUnion Halves.marks) → Prop}, (∀ m, P (newMark m)) →
        P (inr (inl (inr ()))) → P (inr (inr (inr ()))) → ∀ m, P m := fun h h₁ h₂ m => by
      rcases m with m | (m | m) | (m | m)
      exacts [h (inl m), h (inr (inl m)), h₁, h (inr (inr m)), h₂]
    have hn₁ : ∀ m : EndMark S T, (inr (inl (inr ())) : EndMark S (T.disjointUnion Halves.marks)) ≠
      newMark m := by rintro (m | m | m) h <;> cases h
    have hn₂ : ∀ m : EndMark S T, (inr (inr (inr ())) : EndMark S (T.disjointUnion Halves.marks)) ≠
      newMark m := by rintro (m | m | m) h <;> cases h
    rcases w with _ | w
    · refine .inr ⟨inr (inl (inr ())), newMark b, rfl, (hentry b).trans hb, hcases (fun m => ?_)
        (iff_of_true rfl (.inl rfl)) (iff_of_false (by simp [cutSeamOf]) ?_)⟩
      · rw [hnew, hinj.eq_iff, seamAt]
        simp [(hn₁ m).symm]
      · rintro (h | h)
        exacts [(by cases h), hn₂ b h]
    rcases Y.seam_ends w with h | ⟨a, c, ha, hc, h⟩
    · refine .inl (hcases (fun m => ?_) (by simp [cutSeamOf]) fun e => h b (Option.some.inj e))
      rw [hnew]
      exact fun e => h m ((seamAt_eq_some_iff Y b m w).1 e).2
    by_cases hw : Y.seamOf b = w
    · have hab : a ≠ b := fun e => by rw [e, hb] at ha; cases ha
      have hbc : b = c := ((h b).1 hw).resolve_left hab.symm
      refine .inr ⟨newMark a, inr (inr (inr ())), (hentry a).trans ha, rfl, hcases (fun m => ?_)
        (iff_of_false (by simp [cutSeamOf]) ?_) (iff_of_true (congrArg some hw) (.inr rfl))⟩
      · rw [hnew, seamAt_eq_some_iff, h, hinj.eq_iff, ← hbc]
        exact ⟨fun e => .inl (e.2.resolve_right e.1), fun e =>
          e.elim (fun e => ⟨e ▸ hab, .inl e⟩) fun e => (hn₂ m e.symm).elim⟩
      · rintro (e | e)
        exacts [hn₁ a e, by cases e]
    · refine .inr ⟨newMark a, newMark c, (hentry a).trans ha, (hentry c).trans hc, hcases
        (fun m => ?_) (iff_of_false (by simp [cutSeamOf]) ?_)
          (iff_of_false (fun e => hw (Option.some.inj e)) ?_)⟩
      · rw [hnew, seamAt_eq_some_iff, hinj.eq_iff, hinj.eq_iff, h]
        exact and_iff_right_of_imp fun e hm => hw ((h b).2 (hm ▸ e))
      · exact fun e => e.elim (hn₁ a) (hn₁ c)
      · exact fun e => e.elim (hn₂ a) (hn₂ c)
  exists_genus r := by
    rw [natCard_cut]
    exact Y.exists_genus r

/-- **The disc put back**, with a dot on one side of the seam. -/
theorem cut_comp_upper (hb : b.isEntry = false) (side : Bool) :
    ((cut Y b hb).comp ((Halves.upper.withDots fun i : Bool =>
      if i = side then 1 else 0).insertPicture T)).IsHomeomorphic
        (Y.addDot (Y.regionOf (inr (inr (Y.seamOf b, side))))) := by
  let _ : Fintype T.Circle := Fintype.ofFinite _
  let _ : Fintype T.Source := Fintype.ofFinite _
  let _ : Fintype Y.Region := Fintype.ofFinite _
  let f := cut Y b hb
  let P := Halves.upper.withDots fun i : Bool => if i = side then 1 else 0
  let g := P.insertPicture T
  let M := Y.addDot (Y.regionOf (inr (inr (Y.seamOf b, side))))
  let _ : Fintype f.Region := (inferInstance : Fintype Y.Region)
  let _ : Fintype g.Region :=
    (inferInstance : Fintype ((T.Circle ⊕ T.Source × Bool) ⊕ Bool))
  let _ : Fintype ((T.disjointUnion Halves.marks).Source × Bool) :=
    (inferInstance : Fintype ((T.Source ⊕ Unit) × Bool))
  let φ : f.Seam ⊕ g.Seam → M.Seam :=
    Sum.elim (fun w => w.getD (Y.seamOf b))
      (Sum.elim (fun m => Y.seamOf (inr m)) fun _ => Y.seamOf b)
  let up : T.Circle ⊕ T.Source × Bool → Y.Region :=
    Sum.elim (fun c => Y.regionOf (inr (inl c)))
      fun x => Y.regionOf (sidePiece Y.seamOf (inr (inl x.1)) x.2)
  let half : Bool → Y.Region := fun i => Y.regionOf (inr (inr (Y.seamOf b, i)))
  let ψ : f.Region ⊕ g.Region → M.Region := Sum.elim id (Sum.elim up half)
  have hstrip : ∀ (t : T.Sink) i,
      Y.regionOf (sidePiece Y.seamOf (inr (inr t)) i) = up (inr (T.interval.symm (t, i))) :=
    fun t i => (Y.regionOf_step _ _ (.inr ⟨T.interval.symm (t, i), rfl, by simp⟩)).symm
  refine comp_isHomeomorphic_of (f := f) (g := g) (M := M) φ (fun w => inl (some w)) ψ inl ?_ ?_ ?_
    (fun _ => rfl) (fun _ => rfl) ?_ ?_ (fun m => getD_seamAt Y b (inl m)) ?_ (fun _ => rfl)
      (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ ?_
  · rintro ((s | s) | (t | t))
    exacts [getD_seamAt Y b (inr (inl s)), rfl, getD_seamAt Y b (inr (inr t)), rfl]
  · rintro (c | c)
    exacts [rfl, c.elim]
  · rintro ((s | s) | (t | t)) i
    exacts [congrArg Y.regionOf (oldPiece_seamAt Y b (inr (inl s)) i), rfl,
      (congrArg Y.regionOf (oldPiece_seamAt Y b (inr (inr t)) i)).trans (hstrip t i), rfl]
  · have hz : ∀ u : Unit, Quot.mk (f.SeamJoined g) (inr (inr u)) =
        Quot.mk _ (inl (some (Y.seamOf b))) :=
      fun u => (Quot.sound ⟨inr (inr ()), rfl, rfl⟩).symm
    have hw : ∀ w : Option Y.Seam, Quot.mk (f.SeamJoined g) (inl w) =
        Quot.mk _ (inl (some (w.getD (Y.seamOf b)))) := by
      rintro (_ | w)
      exacts [(Quot.sound ⟨inl (inr ()), rfl, rfl⟩).trans (hz ()), rfl]
    rintro (w | (s | t) | u)
    · exact hw w
    · refine (Quot.sound ⟨inl (inl s), rfl, rfl⟩).symm.trans ((hw _).trans ?_)
      exact congrArg (fun w => Quot.mk _ (inl (some w))) (getD_seamAt Y b (inr (inl s)))
    · refine (Quot.sound ⟨inr (inl t), rfl, rfl⟩).symm.trans ((hw _).trans ?_)
      exact congrArg (fun w => Quot.mk _ (inl (some w))) (getD_seamAt Y b (inr (inr t)))
    · exact hz u
  · rintro (r | (c | ⟨s, i⟩) | i)
    · rfl
    · exact (Quot.sound (.inl ⟨inl c, rfl, rfl⟩)).symm
    · exact (Quot.sound (.inr ⟨inl (inl s), i, congrArg (fun p => inl (Y.regionOf p))
        (oldPiece_seamAt Y b (inr (inl s)) i).symm, rfl⟩)).symm
    · exact (Quot.sound (.inr ⟨inl (inr ()), i, rfl, rfl⟩)).symm
  · rintro (s | t) <;> rfl
  · rintro ((s | t) | u) i
    exacts [rfl, (hstrip t i).symm, rfl]
  · intro r
    let strip : T.Source × Bool → ℤ := fun x => if up (inr x) = r then 1 else 0
    have hg : (∑ a : (T.Circle ⊕ T.Source × Bool) ⊕ Bool, if ψ (inr a) = r then
        Sum.elim (Sum.elim (fun _ => (0 : ℤ)) fun _ => 1) (fun _ => 1) a else 0) =
        (∑ x, strip x) + ∑ i, if half i = r then 1 else 0 := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, ite_self, Finset.sum_const_zero, zero_add]
      rfl
    have hs : (∑ x : (T.Source ⊕ Unit) × Bool, if ψ (inl (f.regionOf
        (sidePiece f.seamOf (inr (inl x.1)) x.2))) = r then (1 : ℤ) else 0) =
        (∑ x, strip x) + ∑ i, if half i = r then 1 else 0 := by
      rw [← (Equiv.sumProdDistrib T.Source Unit Bool).symm.sum_comp, Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => ?_)
        (Fintype.sum_equiv (Equiv.punitProd Bool) _ _ fun _ => rfl)
      exact congrArg (fun q => if q = r then (1 : ℤ) else 0)
        (congrArg Y.regionOf (oldPiece_seamAt Y b (inr (inl x.1)) x.2))
    erw [hg, hs]
    refine (sum_ite_id (K := Y.Region) Y.euler r).symm.trans (add_sub_cancel_right _ _).symm
  · intro r
    refine congrArg₂ (· + ·) (sum_ite_id (K := Y.Region) Y.dots r).symm (Eq.symm ?_)
    show (∑ a : (T.Circle ⊕ T.Source × Bool) ⊕ Bool, if ψ (inr a) = r then
      Sum.elim (fun _ => 0) (fun i => if i = side then 1 else 0) a else 0) = _
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ite_self, Finset.sum_const_zero, zero_add]
    refine (Finset.sum_eq_single side (fun i _ hi => ?_) (by simp)).trans ?_
    · rw [if_neg hi, ite_self]
    · rw [if_pos rfl]
      exact if_congr eq_comm rfl rfl

end SeamArc

variable {R : Type} [CommRing R] {ω : Rˣ}

/-! ### A disc crossed by a seam -/

/-- A marked circle drawn to a circle without marks that bounds a disc is a disc crossed by a
seam. -/
theorem ofMarked_comp_disc (d : Bool → ℕ) (e : ℕ) :
    ((ofMarked.withDots d).comp (disc.withDots fun _ => e)).IsHomeomorphic
      (Halves.upper.withDots fun b => d b + if b then e else 0) := by
  let _ : Fintype one.Source := inferInstanceAs (Fintype PEmpty)
  have : IsEmpty (one.Source × Bool) := ⟨fun x => x.1.elim⟩
  let f := ofMarked.withDots d
  let g := disc.withDots fun _ => e
  let M := Halves.upper.withDots fun b => d b + if b then e else 0
  let _ : Fintype f.Region := (inferInstance : Fintype Bool)
  let _ : Fintype g.Region := (inferInstance : Fintype Unit)
  let _ : DecidableEq M.Region := (inferInstance : DecidableEq Bool)
  refine comp_isHomeomorphic_of_check (f := f) (g := g) (M := M) (φ := Sum.elim id PEmpty.elim)
    (φ' := inl) (ψ := Sum.elim id fun _ => true) (ψ' := inl)
    ⟨⟨fun m => m.elim PEmpty.elim PEmpty.elim, fun _ => rfl, fun m => m.elim PEmpty.elim
      PEmpty.elim⟩, ⟨fun _ => rfl, fun _ => rfl, ?_, ?_⟩, ⟨?_, fun m => m.elim PEmpty.elim
        PEmpty.elim, fun c => c.elim, fun c => c.elim, fun _ _ => rfl, fun z => z.elim⟩,
          fun r => ?_, fun r => ?_⟩
  · rintro (z | z)
    exacts [.inl rfl, z.elim]
  · rintro (b | b)
    exacts [.inl rfl, .inr (.inr (.inl (.inl ⟨(), rfl, rfl⟩)))]
  · rintro (m | m) <;> rfl
  · refine Eq.trans ?_ (congrArg₂ (· - ·) rfl (Fintype.sum_empty _).symm)
    revert r
    show ∀ r : Bool, (1 : ℤ) = (∑ a : Bool, if a = r then (if a then 0 else 1) else 0) +
      (∑ _a : Unit, if true = r then 1 else 0) - 0
    decide
  · revert r
    show ∀ r : Bool, (d r + if r then e else 0) = (∑ a : Bool, if a = r then d a else 0) +
      ∑ _a : Unit, if true = r then e else 0
    rintro (_ | _) <;> simp

/-- A dot on the annulus around a disc is a dot on the disc. -/
theorem annulus_comp_disc : ((annulus.withDots fun _ => 1).comp
    (disc.withDots fun _ => 0)).IsHomeomorphic (disc.withDots fun _ => 1) := by
  let _ : Fintype one.Source := inferInstanceAs (Fintype PEmpty)
  have : IsEmpty (one.Source × Bool) := ⟨fun x => x.1.elim⟩
  let f := annulus.withDots fun _ => 1
  let g := disc.withDots fun _ => 0
  let M := disc.withDots fun _ => 1
  let _ : Fintype f.Region := (inferInstance : Fintype Unit)
  let _ : Fintype g.Region := (inferInstance : Fintype Unit)
  let _ : DecidableEq M.Region := (inferInstance : DecidableEq Unit)
  have hm : ∀ (m : one.Mark) {p : Prop}, p := fun m => m.elim PEmpty.elim PEmpty.elim
  refine comp_isHomeomorphic_of_check (f := f) (g := g) (M := M) (φ := Sum.elim id id)
    (φ' := inl) (ψ := fun _ => ()) (ψ' := fun _ => inl ())
    ⟨⟨fun m => hm m, fun _ => rfl, fun m => hm m⟩, ⟨fun z => z.elim, fun _ => rfl,
      fun z => z.elim PEmpty.elim PEmpty.elim, ?_⟩, ⟨fun m => hm m, fun m => m.elim PEmpty.elim
        PEmpty.elim, fun c => rfl, fun c => c.elim, fun z => z.elim, fun z => z.elim⟩,
          fun r => ?_, fun r => rfl⟩
  · rintro (b | b)
    exacts [.inl rfl, .inr (.inr (.inl (.inl ⟨(), rfl, rfl⟩)))]
  · refine Eq.trans ?_ (congrArg₂ (· - ·) rfl (Fintype.sum_empty _).symm)
    rfl

/-- **A dot crosses an open seam** from the side of the fringe at the cost of `ω⁻²`. -/
theorem ofSurface_upper_dot :
    (DisCob.ofSurface (Halves.upper.withDots fun b => if b then 1 else 0) :
        (DisCob.of Halves.marks : DisCob R ω) ⟶ DisCob.of DisorientedSmoothing.empty) =
      ((ω⁻¹ : Rˣ) : R) ^ 2 •
        DisCob.ofSurface (Halves.upper.withDots fun b => if b then 0 else 1) := by
  have hω : ((ω⁻¹ : Rˣ) : R) ^ 2 * (ω : R) ^ 2 = 1 := by rw [← mul_pow, ω.inv_mul, one_pow]
  have h := congrArg (· ≫ (DisCob.ofSurface (disc.withDots fun _ => 0) :
    (DisCob.of one : DisCob R ω) ⟶ DisCob.of DisorientedSmoothing.empty))
      (ofMarked_dot (R := R) (ω := ω))
  simp only [Linear.smul_comp, Category.assoc] at h
  rw [ofSurface_comp (ofMarked_comp_disc _ _), ofSurface_comp annulus_comp_disc] at h
  have h' := ofSurface_comp (R := R) (ω := ω) (ofMarked_comp_disc (fun _ => 0) 1)
  simp only [zero_add] at h'
  have e : (fun b : Bool => (if b then 0 else 1) + if b then 0 else 0) =
      fun b => if b then 0 else 1 := funext fun b => by cases b <;> rfl
  rw [← h', ← e, h, smul_smul, hω, one_smul]
  rfl

/-! ### Any seam -/

/-- **A dot crosses a seam** of any surface, from the side of the fringe at the cost of `ω⁻²`. -/
theorem ofSurface_addDot_eq (Y : DisorientedSurface S T) (z : Y.Seam) :
    (DisCob.ofSurface (Y.addDot (Y.regionOf (inr (inr (z, true))))) :
        (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      ((ω⁻¹ : Rˣ) : R) ^ 2 • DisCob.ofSurface (Y.addDot (Y.regionOf (inr (inr (z, false))))) := by
  rcases Y.seam_ends z with hz | ⟨a, b, -, hb, h⟩
  · let F := fillSeam Y z hz
    let a := Y.regionOf (inr (inr (z, true)))
    let b := Y.regionOf (inr (inr (z, false)))
    have h (r : Y.Region) : (DisCob.ofSurface (Y.addDot r) :
        (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
          ((ω⁻¹ : Rˣ) : R) • DisCob.ofSurface ((F.addDot r).addDot b) +
            (ω : R) • DisCob.ofSurface ((F.addDot r).addDot a) :=
      ofSurface_fillSeam (Y.addDot r) z hz
    have h0 (r : Y.Region) : (DisCob.ofSurface ((F.addDot r).addDot r) :
        (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) = 0 :=
      ofSurface_eq_zero_of_two_le_dots _ r (by
        show 2 ≤ Y.dots r + (if r = r then 1 else 0) + if r = r then 1 else 0
        simp)
    have hc : (F.addDot b).addDot a = (F.addDot a).addDot b :=
      congrArg F.withDots (funext fun _ => add_right_comm _ _ _)
    rw [h, h, h0, h0, hc, smul_zero, smul_zero, add_zero, zero_add, smul_smul, sq, mul_assoc,
      Units.inv_mul, mul_one]
  · obtain rfl : Y.seamOf b = z := (h b).2 (.inr rfl)
    have e : (fun i : Bool => if i = false then 1 else 0) = fun i => if i then 0 else 1 :=
      funext fun i => by cases i <;> rfl
    rw [← ofSurface_comp (SeamArc.cut_comp_upper Y b hb true),
      ← ofSurface_comp (SeamArc.cut_comp_upper Y b hb false), ← Linear.comp_smul]
    refine congrArg (DisCob.ofSurface (SeamArc.cut Y b hb) ≫ ·) ?_
    let Q := Halves.upper.withDots fun i : Bool => if i then 0 else 1
    have h := ofSurface_insertPicture_eq_add (Q := Q) (Q' := Q) (a := ((ω⁻¹ : Rˣ) : R) ^ 2)
      (a' := 0) (ofSurface_upper_dot.trans (by rw [zero_smul, add_zero])) T
    rw [zero_smul, add_zero] at h
    exact h.trans (by rw [e])

end FurtherTheory
