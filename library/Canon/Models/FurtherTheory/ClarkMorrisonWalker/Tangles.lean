/-
Disoriented tangles without crossings and the surfaces between them.
-/
import Canon.ClarkMorrisonWalker.Composition

/-!
# Disoriented tangles without crossings

A disoriented one-manifold in a disc may end at signed points of the circle around it, and surfaces
between two of them that end at the same points have a vertical strip over each of these points.
Disoriented smoothings and surfaces are the case without such points.  Doubled along its strips, a
surface between tangles is a disoriented surface between the doubled tangles.

## Main definitions

* `FurtherTheory.DisorientedTangle`, `DisorientedTangle.double`.
* `FurtherTheory.TangleSurface`, `TangleSurface.double`.
-/

noncomputable section

namespace FurtherTheory

open ClarkMorrisonWalker Sum

variable (I O : Type)

/-- A **disoriented tangle without crossings**: a compact disoriented one-manifold, of which an
interval starts at each boundary point of `I` and ends at each of `O`.  Marks, their sides and the
other intervals are as in `ClarkMorrisonWalker.DisorientedSmoothing`. -/
structure DisorientedTangle where
  /-- The circles without marks. -/
  Circle : Type
  /-- The marks at which both adjacent intervals start. -/
  Source : Type
  /-- The marks at which both adjacent intervals end. -/
  Sink : Type
  [finite_circle : Finite Circle]
  [finite_source : Finite Source]
  [finite_sink : Finite Sink]
  /-- From where an interval starts, a side of a source or a boundary point, to where it ends. -/
  interval : Source × Bool ⊕ I ≃ Sink × Bool ⊕ O

variable {I O}

/-- The exchange of a copy and a side; of what lies between the copies the side is the copy. -/
def copySide (A B : Type) : (A × Bool ⊕ B) × Bool ≃ (A × Bool ⊕ B) × Bool where
  toFun x := x.1.elim (fun a => (inl (a.1, x.2), a.2)) fun b => (inr b, x.2)
  invFun x := x.1.elim (fun a => (inl (a.1, x.2), a.2)) fun b => (inr b, x.2)
  left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
  right_inv := by rintro ⟨_ | _, _⟩ <;> rfl

namespace DisorientedTangle

variable (T : DisorientedTangle I O)

instance : Finite T.Circle := T.finite_circle

instance : Finite T.Source := T.finite_source

instance : Finite T.Sink := T.finite_sink

/-- The marks of a tangle. -/
abbrev Mark : Type := T.Source ⊕ T.Sink

/-- The side of a seam, or the strip, over the start of an interval. -/
def startOn {Z : Type} (seamOf : T.Mark → Z) : T.Source × Bool ⊕ I → Z × Bool ⊕ I ⊕ O :=
  Sum.map (Prod.map (seamOf ∘ inl) id) inl

/-- The side of a seam, or the strip, over the end of an interval. -/
def endOn {Z : Type} (seamOf : T.Mark → Z) : T.Sink × Bool ⊕ O → Z × Bool ⊕ I ⊕ O :=
  Sum.map (Prod.map (seamOf ∘ inr) id) inr

variable [Finite I] [Finite O]

/-- Two copies of a tangle, glued at marks over their common boundary points. -/
@[reducible]
def double : DisorientedSmoothing where
  Circle := T.Circle × Bool
  Source := T.Source × Bool ⊕ I
  Sink := T.Sink × Bool ⊕ O
  interval := (copySide T.Source I).trans
    ((T.interval.prodCongr (Equiv.refl Bool)).trans (copySide T.Sink O))

end DisorientedTangle

variable {S T : DisorientedTangle I O}

variable (S T) in
/-- What a region of a surface from `S` to `T` with seams `Z` can have on its boundary: circles
without marks of either end, sides of seams and the strips over the boundary points. -/
abbrev TanglePiece (Z : Type) : Type := S.Circle ⊕ T.Circle ⊕ Z × Bool ⊕ I ⊕ O

/-- An interval of either end leads from the first side of a seam, or strip, to the second. -/
def TangleStep {Z : Type} (seamOf : S.Mark ⊕ T.Mark → Z) (p q : TanglePiece S T Z) : Prop :=
  (∃ x, p = inr (inr (S.startOn (seamOf ∘ inl) x)) ∧
      q = inr (inr (S.endOn (seamOf ∘ inl) (S.interval x)))) ∨
    ∃ x, p = inr (inr (T.startOn (seamOf ∘ inr) x)) ∧
      q = inr (inr (T.endOn (seamOf ∘ inr) (T.interval x)))

/-- The boundary curves of the region `r`. -/
abbrev TangleCurve {Z R : Type} (seamOf : S.Mark ⊕ T.Mark → Z) (regionOf : TanglePiece S T Z → R)
    (r : R) : Type :=
  Quot fun p q : {p // regionOf p = r} => TangleStep seamOf p.1 q.1

section double

variable [Finite I] [Finite O] {Z R : Type} (seamOf : S.Mark ⊕ T.Mark → Z)
  (regionOf : TanglePiece S T Z → R)

/-- The seams of the double: two copies of each seam, and one over each boundary point. -/
def doubleSeamOf : EndMark S.double T.double → Z × Bool ⊕ I ⊕ O :=
  Sum.elim (Sum.elim (S.startOn (seamOf ∘ inl)) (S.endOn (seamOf ∘ inl)))
    (Sum.elim (T.startOn (seamOf ∘ inr)) (T.endOn (seamOf ∘ inr)))

/-- A mark in a copy. -/
def copyMark (c : Bool) : S.Mark ⊕ T.Mark → EndMark S.double T.double :=
  Sum.map (Sum.map (fun s => inl (s, c)) fun t => inl (t, c))
    (Sum.map (fun s => inl (s, c)) fun t => inl (t, c))

/-- The marks on a copy of a seam are those of the copy on the seam. -/
theorem doubleSeamOf_eq_inl (m : EndMark S.double T.double) (z : Z) (c : Bool) :
    doubleSeamOf seamOf m = inl (z, c) ↔ ∃ m₀, m = copyMark c m₀ ∧ seamOf m₀ = z := by
  constructor
  · intro h
    rcases m with ((⟨s, d⟩ | j) | (⟨s, d⟩ | j)) | ((⟨s, d⟩ | j) | (⟨s, d⟩ | j)) <;>
      simp [doubleSeamOf, DisorientedTangle.startOn, DisorientedTangle.endOn] at h <;>
      obtain ⟨h, rfl⟩ := h
    exacts [⟨inl (inl s), rfl, h⟩, ⟨inl (inr s), rfl, h⟩, ⟨inr (inl s), rfl, h⟩,
      ⟨inr (inr s), rfl, h⟩]
  · rintro ⟨(s | s) | (s | s), rfl, rfl⟩ <;> rfl

variable (S T Z) in
/-- A piece of boundary of the double is one of a copy. -/
def doublePiece :
    BoundaryPiece S.double T.double (Z × Bool ⊕ I ⊕ O) ≃ TanglePiece S T Z × Bool where
  toFun := Sum.elim (Prod.map inl id) (Sum.elim (Prod.map (inr ∘ inl) id)
    (Prod.map (inr ∘ inr) id ∘ copySide Z (I ⊕ O)))
  invFun p := p.1.elim (fun c => inl (c, p.2)) (Sum.elim (fun c => inr (inl (c, p.2)))
    fun y => inr (inr (copySide Z (I ⊕ O) (y, p.2))))
  left_inv := by rintro (_ | _ | ⟨_ | _, _⟩) <;> rfl
  right_inv := by rintro ⟨_ | _ | _ | _, _⟩ <;> rfl

/-- The intervals of the double are two copies of those of the tangles. -/
theorem intervalStep_double (p q : BoundaryPiece S.double T.double (Z × Bool ⊕ I ⊕ O)) :
    IntervalStep (doubleSeamOf seamOf) p q ↔
      TangleStep seamOf (doublePiece S T Z p).1 (doublePiece S T Z q).1 ∧
        (doublePiece S T Z p).2 = (doublePiece S T Z q).2 := by
  have h₁ : ∀ x, doublePiece S T Z (sidePiece (doubleSeamOf seamOf)
      (inl (inl (copySide S.Source I x).1)) (copySide S.Source I x).2) =
        (inr (inr (S.startOn (seamOf ∘ inl) x.1)), x.2) := by rintro ⟨_ | _, _⟩ <;> rfl
  have h₂ : ∀ x, doublePiece S T Z (sidePiece (doubleSeamOf seamOf)
      (inl (inr (copySide S.Sink O x).1)) (copySide S.Sink O x).2) =
        (inr (inr (S.endOn (seamOf ∘ inl) x.1)), x.2) := by rintro ⟨_ | _, _⟩ <;> rfl
  have h₃ : ∀ x, doublePiece S T Z (sidePiece (doubleSeamOf seamOf)
      (inr (inl (copySide T.Source I x).1)) (copySide T.Source I x).2) =
        (inr (inr (T.startOn (seamOf ∘ inr) x.1)), x.2) := by rintro ⟨_ | _, _⟩ <;> rfl
  have h₄ : ∀ x, doublePiece S T Z (sidePiece (doubleSeamOf seamOf)
      (inr (inr (copySide T.Sink O x).1)) (copySide T.Sink O x).2) =
        (inr (inr (T.endOn (seamOf ∘ inr) x.1)), x.2) := by rintro ⟨_ | _, _⟩ <;> rfl
  have hS : ∀ x c, S.double.interval (copySide S.Source I (x, c)) =
      copySide S.Sink O (S.interval x, c) := by rintro (_ | _) _ <;> rfl
  have hT : ∀ x c, T.double.interval (copySide T.Source I (x, c)) =
      copySide T.Sink O (T.interval x, c) := by rintro (_ | _) _ <;> rfl
  constructor
  · rintro (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
    · obtain ⟨⟨x, c⟩, rfl⟩ := (copySide S.Source I).surjective x
      rw [hS, h₁, h₂]
      exact ⟨.inl ⟨x, rfl, rfl⟩, rfl⟩
    · obtain ⟨⟨x, c⟩, rfl⟩ := (copySide T.Source I).surjective x
      rw [hT, h₃, h₄]
      exact ⟨.inr ⟨x, rfl, rfl⟩, rfl⟩
  · obtain ⟨⟨p, c⟩, rfl⟩ := (doublePiece S T Z).symm.surjective p
    obtain ⟨⟨q, d⟩, rfl⟩ := (doublePiece S T Z).symm.surjective q
    simp only [Equiv.apply_symm_apply]
    rintro ⟨⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩, rfl⟩
    · exact .inl ⟨copySide S.Source I (x, c), by rw [Equiv.symm_apply_eq, h₁],
        by rw [Equiv.symm_apply_eq, hS, h₂]⟩
    · exact .inr ⟨copySide T.Source I (x, c), by rw [Equiv.symm_apply_eq, h₃],
        by rw [Equiv.symm_apply_eq, hT, h₄]⟩

/-- The region of a copy has the boundary curves of the region. -/
theorem natCard_double (r : R) (c : Bool) :
    Nat.card (BoundaryCurveOf (doubleSeamOf seamOf)
      (Prod.map regionOf id ∘ doublePiece S T Z) (r, c)) =
      Nat.card (TangleCurve seamOf regionOf r) := by
  let e : {p // (Prod.map regionOf id ∘ doublePiece S T Z) p = (r, c)} ≃
      {p // regionOf p = r} :=
    { toFun := fun p => ⟨(doublePiece S T Z p.1).1, congrArg Prod.fst p.2⟩
      invFun := fun p => ⟨(doublePiece S T Z).symm (p.1, c), by simp [p.2]⟩
      left_inv := fun p => Subtype.ext (by
        rw [Equiv.symm_apply_eq]
        exact Prod.ext rfl (congrArg Prod.snd p.2).symm)
      right_inv := fun p => Subtype.ext (by simp) }
  refine Nat.card_congr (Quot.congr e fun p q => (intervalStep_double seamOf p.1 q.1).trans ?_)
  exact and_iff_left ((congrArg Prod.snd p.2).trans (congrArg Prod.snd q.2).symm)

/-- Whether the boundary of the regions goes from the seam at a mark into an interval of an end, as
in `ClarkMorrisonWalker.EndMark.isEntry`. -/
def isEntry : S.Mark ⊕ T.Mark → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun _ => true) (Sum.elim (fun _ => true) fun _ => false)

variable (S T) in
/-- A piece of boundary of a surface whose seams are those of a double. -/
def halfPiece {Z' : Type} (eZ : Z' ≃ Z × Bool ⊕ I ⊕ O) :
    BoundaryPiece S.double T.double Z' ≃ TanglePiece S T Z × Bool :=
  ((Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr (eZ.prodCongr (Equiv.refl Bool)))).trans
    (doublePiece S T Z)

/-- The seams and regions of a disoriented surface are two copies of some, glued over the boundary
points. -/
structure IsDouble (X : DisorientedSurface S.double T.double) (eZ : X.Seam ≃ Z × Bool ⊕ I ⊕ O)
    (eR : X.Region ≃ R × Bool) : Prop where
  seam : ∀ m, eZ (X.seamOf m) = doubleSeamOf seamOf m
  region : ∀ p, eR (X.regionOf p) = Prod.map regionOf id (halfPiece S T eZ p)

namespace IsDouble

variable {X : DisorientedSurface S.double T.double} {seamOf} {regionOf}
  {eZ : X.Seam ≃ Z × Bool ⊕ I ⊕ O} {eR : X.Region ≃ R × Bool} (h : IsDouble seamOf regionOf X eZ eR)

include h

theorem intervalStep (p q : BoundaryPiece S.double T.double X.Seam) :
    IntervalStep X.seamOf p q ↔ TangleStep seamOf (halfPiece S T eZ p).1 (halfPiece S T eZ q).1 ∧
      (halfPiece S T eZ p).2 = (halfPiece S T eZ q).2 := by
  let E := (Equiv.refl S.double.Circle).sumCongr
    ((Equiv.refl T.double.Circle).sumCongr (eZ.prodCongr (Equiv.refl Bool)))
  have hs : ∀ m b, E (sidePiece X.seamOf m b) = sidePiece (doubleSeamOf seamOf) m b :=
    fun m b => congrArg (fun z => inr (inr (z, b))) (h.seam m)
  refine Iff.trans ?_ (intervalStep_double seamOf (E p) (E q))
  refine or_congr (exists_congr fun x => ?_) (exists_congr fun x => ?_) <;>
    rw [← hs, ← hs] <;>
    exact and_congr E.apply_eq_iff_eq.symm E.apply_eq_iff_eq.symm

theorem regionOf_step (p q : TanglePiece S T Z) (hs : TangleStep seamOf p q) :
    regionOf p = regionOf q := by
  have := congrArg eR (X.regionOf_step _ _ ((h.intervalStep ((halfPiece S T eZ).symm (p, true))
    ((halfPiece S T eZ).symm (q, true))).2 (by simpa using hs)))
  simpa [h.region] using this

theorem seam_ends (z : Z) : (∀ m, seamOf m ≠ z) ∨ ∃ a b,
    isEntry a = true ∧ isEntry b = false ∧ ∀ m, seamOf m = z ↔ m = a ∨ m = b := by
  have key : ∀ m, X.seamOf m = eZ.symm (inl (z, true)) ↔
      ∃ m₀, m = copyMark true m₀ ∧ seamOf m₀ = z := fun m => by
    rw [← doubleSeamOf_eq_inl, ← h.seam, Equiv.eq_symm_apply]
  have inj : ∀ m m' : S.Mark ⊕ T.Mark, copyMark true m = copyMark true m' → m = m' := by
    rintro ((s | s) | (s | s)) ((s' | s') | (s' | s')) h <;> simp [copyMark] at h <;> simp [h]
  have entry : ∀ m : S.Mark ⊕ T.Mark, EndMark.isEntry (copyMark true m) = isEntry m := by
    rintro ((s | s) | (s | s)) <;> rfl
  rcases X.seam_ends (eZ.symm (inl (z, true))) with h | ⟨a, b, ha, hb, h⟩
  · exact .inl fun m hm => h (copyMark true m) ((key _).2 ⟨m, rfl, hm⟩)
  · obtain ⟨a, rfl, -⟩ := (key a).1 ((h a).2 (.inl rfl))
    obtain ⟨b, rfl, -⟩ := (key b).1 ((h b).2 (.inr rfl))
    refine .inr ⟨a, b, (entry a).symm.trans ha, (entry b).symm.trans hb, fun m => ⟨fun hm =>
      ((h _).1 ((key _).2 ⟨m, rfl, hm⟩)).imp (inj _ _) (inj _ _), fun hm => ?_⟩⟩
    obtain ⟨m', e, hm'⟩ := (key (copyMark true m)).1 ((h _).2 (hm.imp (congrArg _) (congrArg _)))
    rwa [inj _ _ e]

theorem exists_genus (r : R) : ∃ g : ℕ, X.euler (eR.symm (r, true)) =
    2 - 2 * (g : ℤ) - Nat.card (TangleCurve seamOf regionOf r) := by
  obtain ⟨g, hg⟩ := X.exists_genus (eR.symm (r, true))
  refine ⟨g, hg.trans (congrArg (fun n : ℕ => 2 - 2 * (g : ℤ) - n) ?_)⟩
  let e : {p // X.regionOf p = eR.symm (r, true)} ≃ {p // regionOf p = r} :=
    { toFun := fun p => ⟨(halfPiece S T eZ p.1).1, by
        have := h.region p.1
        rw [p.2, Equiv.apply_symm_apply] at this
        exact (congrArg Prod.fst this).symm⟩
      invFun := fun p => ⟨(halfPiece S T eZ).symm (p, true), by
        rw [Equiv.eq_symm_apply, h.region]
        simp [p.2]⟩
      left_inv := fun p => Subtype.ext (by
        have := h.region p.1
        rw [p.2, Equiv.apply_symm_apply] at this
        rw [Equiv.symm_apply_eq]
        exact Prod.ext rfl (show true = (halfPiece S T eZ p.1).2 from congrArg Prod.snd this))
      right_inv := fun p => Subtype.ext (by simp) }
  refine Nat.card_congr (Quot.congr e fun p q => (h.intervalStep p.1 q.1).trans ?_)
  have hp := h.region p.1
  have hq := h.region q.1
  rw [p.2, Equiv.apply_symm_apply] at hp
  rw [q.2, Equiv.apply_symm_apply] at hq
  exact and_iff_left ((congrArg Prod.snd hp).symm.trans (congrArg Prod.snd hq))

end IsDouble

end double

variable (S T) in
/-- A **disoriented surface between tangles** with the same boundary points, which has a vertical
strip over each of these points.  The rest is as in `ClarkMorrisonWalker.DisorientedSurface`. -/
structure TangleSurface where
  /-- The seams. -/
  Seam : Type
  /-- The regions. -/
  Region : Type
  [finite_seam : Finite Seam]
  [finite_region : Finite Region]
  /-- The seam that ends at a mark. -/
  seamOf : S.Mark ⊕ T.Mark → Seam
  /-- The region on whose boundary a circle, a side of a seam or a strip lies. -/
  regionOf : TanglePiece S T Seam → Region
  /-- The two ends of an interval of an end lie in one region. -/
  regionOf_step : ∀ p q, TangleStep seamOf p q → regionOf p = regionOf q
  /-- The Euler characteristic of a region, cut open along the seams. -/
  euler : Region → ℤ
  /-- The number of dots on a region. -/
  dots : Region → ℕ
  /-- A seam has no ends, or one entry and one exit. -/
  seam_ends : ∀ z, (∀ m, seamOf m ≠ z) ∨ ∃ a b,
    isEntry a = true ∧ isEntry b = false ∧ ∀ m, seamOf m = z ↔ m = a ∨ m = b
  /-- A region is a connected oriented surface of some genus. -/
  exists_genus : ∀ r, ∃ g : ℕ,
    euler r = 2 - 2 * (g : ℤ) - Nat.card (TangleCurve seamOf regionOf r)

namespace TangleSurface

variable (Y : TangleSurface S T)

instance : Finite Y.Seam := Y.finite_seam

instance : Finite Y.Region := Y.finite_region

variable [Finite I] [Finite O]

/-- Two copies of a surface, glued at seams over their common strips. -/
def double : DisorientedSurface S.double T.double where
  Seam := Y.Seam × Bool ⊕ I ⊕ O
  Region := Y.Region × Bool
  seamOf := doubleSeamOf Y.seamOf
  regionOf := Prod.map Y.regionOf id ∘ doublePiece S T Y.Seam
  regionOf_step p q h := by
    have h := (intervalStep_double Y.seamOf p q).1 h
    exact Prod.ext (Y.regionOf_step _ _ h.1) h.2
  euler r := Y.euler r.1
  dots r := Y.dots r.1
  seam_ends := by
    rintro (⟨z, c⟩ | i | o)
    · rcases Y.seam_ends z with h | ⟨a, b, ha, hb, h⟩
      · refine .inl fun m hm => ?_
        obtain ⟨m₀, -, h₀⟩ := (doubleSeamOf_eq_inl _ _ _ _).1 hm
        exact h m₀ h₀
      · refine .inr ⟨copyMark c a, copyMark c b, ?_, ?_, fun m => ?_⟩
        · rw [← ha]; rcases a with (_ | _) | (_ | _) <;> rfl
        · rw [← hb]; rcases b with (_ | _) | (_ | _) <;> rfl
        · simp only [doubleSeamOf_eq_inl, h, and_or_left, exists_or, exists_eq_right]
    · refine .inr ⟨inr (inl (inr i)), inl (inl (inr i)), rfl, rfl, fun m => ?_⟩
      rcases m with ((s | j) | (t | j)) | ((s | j) | (t | j)) <;>
        simp [doubleSeamOf, DisorientedTangle.startOn, DisorientedTangle.endOn]
    · refine .inr ⟨inl (inr (inr o)), inr (inr (inr o)), rfl, rfl, fun m => ?_⟩
      rcases m with ((s | j) | (t | j)) | ((s | j) | (t | j)) <;>
        simp [doubleSeamOf, DisorientedTangle.startOn, DisorientedTangle.endOn]
  exists_genus r := by
    rw [natCard_double]
    exact Y.exists_genus r.1

omit [Finite I] [Finite O] in
variable (S) in
/-- The strip of a product at a side of a seam or over a boundary point, named by the start of its
interval. -/
def stripOf : S.Mark × Bool ⊕ I ⊕ O → S.Source × Bool ⊕ I
  | inl (inl s, b) => inl (s, b)
  | inl (inr t, b) => S.interval.symm (inl (t, b))
  | inr (inl i) => inr i
  | inr (inr o) => S.interval.symm (inr o)

variable (S) in
/-- The seams of the product of a double are those of two copies, and one over each boundary
point. -/
def productSeam : S.double.Mark ≃ S.Mark × Bool ⊕ I ⊕ O :=
  (Equiv.sumSumSumComm _ _ _ _).trans
    ((Equiv.sumProdDistrib _ _ _).symm.sumCongr (Equiv.refl _))

variable (S) in
/-- The regions of the product of a double are those of two copies. -/
def productRegion : S.double.Circle ⊕ S.double.Source × Bool ≃
    (S.Circle ⊕ (S.Source × Bool ⊕ I)) × Bool :=
  ((Equiv.refl _).sumCongr (copySide S.Source I)).trans (Equiv.sumProdDistrib _ _ _).symm

variable (S) in
theorem isDouble_product : IsDouble (S := S) (T := S) (Sum.elim id id)
    (Sum.elim inl (Sum.elim inl fun x => inr (stripOf S x))) (DisorientedSurface.product S.double)
    (productSeam S) (productRegion S) where
  seam := by
    rintro (((⟨s, c⟩ | i) | (⟨t, c⟩ | o)) | ((⟨s, c⟩ | i) | (⟨t, c⟩ | o))) <;> rfl
  region := by
    rintro (⟨k, c⟩ | ⟨k, c⟩ | ⟨(⟨s, c⟩ | i) | (⟨t, c⟩ | o), b⟩)
    · rfl
    · rfl
    · rfl
    · rfl
    · exact congrArg (fun y => (inr y.1, y.2)) ((copySide S.Source I).apply_symm_apply
        (S.interval.symm (inl (t, b)), c))
    · exact congrArg (fun y => (inr y.1, y.2)) ((copySide S.Source I).apply_symm_apply
        (S.interval.symm (inr o), b))

variable (S) in
/-- The product of a tangle with an interval: a seam over each mark, an annulus over each circle, a
strip over each interval. -/
def product : TangleSurface S S where
  Seam := S.Mark
  Region := S.Circle ⊕ (S.Source × Bool ⊕ I)
  seamOf := Sum.elim id id
  regionOf := Sum.elim inl (Sum.elim inl fun x => inr (stripOf S x))
  regionOf_step := (isDouble_product S).regionOf_step
  euler := Sum.elim (fun _ => 0) fun _ => 1
  dots _ := 0
  seam_ends := (isDouble_product S).seam_ends
  exists_genus r := by
    obtain ⟨g, hg⟩ := (isDouble_product S).exists_genus r
    refine ⟨g, Eq.trans ?_ hg⟩
    rcases r with c | (x | i) <;> rfl

/-! ### Homeomorphism -/

/-- Two surfaces are homeomorphic as dotted disoriented surfaces, relative to the boundary. -/
def IsHomeomorphic (Y Y' : TangleSurface S T) : Prop :=
  ∃ (eZ : Y.Seam ≃ Y'.Seam) (eR : Y.Region ≃ Y'.Region), (∀ m, eZ (Y.seamOf m) = Y'.seamOf m) ∧
    (∀ p, eR (Y.regionOf p) =
      Y'.regionOf (Sum.map id (Sum.map id (Sum.map (Prod.map eZ id) id)) p)) ∧
    (∀ r, Y'.euler (eR r) = Y.euler r) ∧ ∀ r, Y'.dots (eR r) = Y.dots r

omit [Finite I] [Finite O]

variable {Y' Y'' : TangleSurface S T}

theorem IsHomeomorphic.rfl' (Y : TangleSurface S T) : Y.IsHomeomorphic Y :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl,
    fun p => by rcases p with c | c | ⟨z, b⟩ | p <;> rfl, fun _ => rfl, fun _ => rfl⟩

variable {Y}

theorem IsHomeomorphic.symm (h : Y.IsHomeomorphic Y') : Y'.IsHomeomorphic Y := by
  obtain ⟨eZ, eR, hz, hp, he, hd⟩ := h
  refine ⟨eZ.symm, eR.symm, fun m => by rw [← hz, Equiv.symm_apply_apply], fun p => ?_,
    fun r => by rw [← he (eR.symm r), Equiv.apply_symm_apply],
    fun r => by rw [← hd (eR.symm r), Equiv.apply_symm_apply]⟩
  rw [Equiv.symm_apply_eq, hp]
  rcases p with c | c | ⟨z, b⟩ | p <;> simp

theorem IsHomeomorphic.trans (h : Y.IsHomeomorphic Y') (h' : Y'.IsHomeomorphic Y'') :
    Y.IsHomeomorphic Y'' := by
  obtain ⟨eZ, eR, hz, hp, he, hd⟩ := h
  obtain ⟨eZ', eR', hz', hp', he', hd'⟩ := h'
  refine ⟨eZ.trans eZ', eR.trans eR', fun m => by simp [hz, hz'], fun p => ?_,
    fun r => by simp [he, he'], fun r => by simp [hd, hd']⟩
  rw [Equiv.trans_apply, hp, hp']
  rcases p with c | c | ⟨z, b⟩ | p <;> rfl

/-- Homeomorphic surfaces have homeomorphic doubles. -/
theorem IsHomeomorphic.double [Finite I] [Finite O] (h : Y.IsHomeomorphic Y') :
    Y.double.IsHomeomorphic Y'.double := by
  obtain ⟨eZ, eR, hz, hp, he, hd⟩ := h
  refine ⟨(eZ.prodCongr (Equiv.refl _)).sumCongr (Equiv.refl _), eR.prodCongr (Equiv.refl _),
    ?_, ?_, fun r => he r.1, fun r => hd r.1⟩
  · rintro (((⟨s, c⟩ | i) | (⟨t, c⟩ | o)) | ((⟨s, c⟩ | i) | (⟨t, c⟩ | o)))
    all_goals first | rfl | exact congrArg (fun z => inl (z, c)) (hz _)
  · rintro (⟨k, c⟩ | ⟨k, c⟩ | ⟨⟨z, c⟩ | p, b⟩)
    · exact congrArg (·, c) (hp _)
    · exact congrArg (·, c) (hp _)
    · exact congrArg (·, c) (hp _)
    · exact congrArg (·, b) (hp _)

end TangleSurface

end FurtherTheory

end
