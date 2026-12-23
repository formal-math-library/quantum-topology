/-
Reversing the fringe of a closed seam.
-/
import Canon.Lemmas.ClarkMorrisonWalker.BesideSurface
import Canon.Lemmas.ClarkMorrisonWalker.LabelledSurface
import Canon.Lemmas.ClarkMorrisonWalker.RegionCutting
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Reversing the fringe of a closed seam

A closed seam of any disoriented surface is the middle of an annulus, and cutting a neck beside it
leaves the surface without the seam, with a dot on either side of it and the coefficients `ω⁻¹` and
`ω`.  Reversing the fringe exchanges the two, which are opposite if `ω ^ 2 = -1`, so it changes the
sign: Lemma 4.2 of Clark, Morrison and Walker.

## Main definitions and results

* `FurtherTheory.reverseSeam`, `fillSeam`;
* `FurtherTheory.ofSurface_fillSeam`: a closed seam removed from any surface;
* `FurtherTheory.ofSurface_reverseSeam`.
-/

noncomputable section

open scoped Classical

namespace FurtherTheory

open CategoryTheory Sum Function ClarkMorrisonWalker DisorientedSurface LocalPicture

variable {S T : DisorientedSmoothing} (M : DisorientedSurface S T) (z : M.Seam)

/-- The two sides of the seam `z` exchanged. -/
def swapSides : Equiv.Perm (BoundaryPiece S T M.Seam) :=
  Equiv.swap (inr (inr (z, true))) (inr (inr (z, false)))

variable {M z}

/-- Intervals do not meet a closed seam. -/
theorem swapSides_of_intervalStep (hz : ∀ m, M.seamOf m ≠ z) {p q : BoundaryPiece S T M.Seam}
    (h : IntervalStep M.seamOf p q) : swapSides M z p = p ∧ swapSides M z q = q := by
  have hp : ∀ m b, swapSides M z (sidePiece M.seamOf m b) = sidePiece M.seamOf m b := fun m b =>
    Equiv.swap_apply_of_ne_of_ne (fun e => hz m (congrArg Prod.fst (inr.inj (inr.inj e))))
      fun e => hz m (congrArg Prod.fst (inr.inj (inr.inj e)))
  rcases h with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ <;> exact ⟨hp _ _, hp _ _⟩

variable (M z)

/-- The surface with the fringe of the closed seam `z` reversed. -/
def reverseSeam (hz : ∀ m, M.seamOf m ≠ z) : DisorientedSurface S T :=
  { M with
    regionOf := fun p => M.regionOf (swapSides M z p)
    regionOf_step := fun p q h => by
      obtain ⟨hp, hq⟩ := swapSides_of_intervalStep hz h
      rw [hp, hq]
      exact M.regionOf_step p q h
    exists_genus := fun r => by
      obtain ⟨g, hg⟩ := M.exists_genus r
      refine ⟨g, hg.trans (congrArg (fun n : ℕ => 2 - 2 * (g : ℤ) - n) (Nat.card_congr ?_).symm)⟩
      refine Quot.congr ((swapSides M z).subtypeEquiv fun p => Iff.rfl) fun p q => ⟨fun h => ?_,
        fun h => ?_⟩
      · obtain ⟨hp, hq⟩ := swapSides_of_intervalStep hz h
        exact (congrArg₂ (IntervalStep M.seamOf) hp hq).mpr h
      · obtain ⟨hp, hq⟩ := swapSides_of_intervalStep hz h
        have e : ∀ p, swapSides M z (swapSides M z p) = swapSides M z p → swapSides M z p = p :=
          fun p h => (swapSides M z).injective h
        exact (congrArg₂ (IntervalStep M.seamOf) (e _ hp) (e _ hq)).mp h }

/-- A piece of boundary of the surface without the seam `z`, in the surface. -/
def oldSide : BoundaryPiece S T {w // w ≠ z} → BoundaryPiece S T M.Seam :=
  Sum.map id (Sum.map id (Prod.map Subtype.val id))

variable {M z}

/-- Away from a closed seam the intervals are those of the surface. -/
theorem intervalStep_oldSide (hz : ∀ m, M.seamOf m ≠ z) {p q : BoundaryPiece S T {w // w ≠ z}}
    (h : IntervalStep (fun m => (⟨M.seamOf m, hz m⟩ : {w // w ≠ z})) p q) :
    IntervalStep M.seamOf (oldSide M z p) (oldSide M z q) := by
  rcases h with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  exacts [.inl ⟨x, rfl, rfl⟩, .inr ⟨x, rfl, rfl⟩]

/-- A region has the boundary curves that remain without a closed seam and its sides on it. -/
theorem natCard_boundaryCurve_fillSeam (hz : ∀ m, M.seamOf m ≠ z) (r : M.Region) :
    Nat.card (M.BoundaryCurve r) =
      Nat.card (BoundaryCurveOf (fun m => (⟨M.seamOf m, hz m⟩ : {w // w ≠ z}))
        (M.regionOf ∘ oldSide M z) r) + Nat.card {b // M.regionOf (inr (inr (z, b))) = r} := by
  have : Finite (BoundaryCurveOf (fun m => (⟨M.seamOf m, hz m⟩ : {w // w ≠ z}))
    (M.regionOf ∘ oldSide M z) r) := Finite.of_surjective (Quot.mk _) Quot.mk_surjective
  rw [← Nat.card_sum]
  let f : {p // M.regionOf p = r} → BoundaryCurveOf (fun m => (⟨M.seamOf m, hz m⟩ : {w // w ≠ z}))
      (M.regionOf ∘ oldSide M z) r ⊕ {b // M.regionOf (inr (inr (z, b))) = r} := fun p =>
    match p with
    | ⟨inl c, h⟩ => inl (Quot.mk _ ⟨inl c, h⟩)
    | ⟨inr (inl c), h⟩ => inl (Quot.mk _ ⟨inr (inl c), h⟩)
    | ⟨inr (inr (w, b)), h⟩ =>
      if hw : w = z then inr ⟨b, by rw [← hw]; exact h⟩
      else inl (Quot.mk _ ⟨inr (inr (⟨w, hw⟩, b)), h⟩)
  have hf : ∀ p (h : M.regionOf (oldSide M z p) = r), f ⟨oldSide M z p, h⟩ =
      inl (Quot.mk _ ⟨p, h⟩) := by
    rintro (c | c | ⟨⟨w, hw⟩, b⟩) h
    exacts [rfl, rfl, dif_neg hw]
  have hstep : ∀ p q : {p // M.regionOf p = r}, IntervalStep M.seamOf p.1 q.1 → f p = f q := by
    rintro ⟨_, hp⟩ ⟨_, hq⟩ (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
    · refine (hf (sidePiece (fun m => (⟨M.seamOf m, hz m⟩ : {w // w ≠ z})) _ _) hp).trans
        (Eq.trans (congrArg inl (Quot.sound (.inl ⟨x, rfl, rfl⟩))) (hf (sidePiece
          (fun m => (⟨M.seamOf m, hz m⟩ : {w // w ≠ z})) _ _) hq).symm)
    · refine (hf (sidePiece (fun m => (⟨M.seamOf m, hz m⟩ : {w // w ≠ z})) _ _) hp).trans
        (Eq.trans (congrArg inl (Quot.sound (.inr ⟨x, rfl, rfl⟩))) (hf (sidePiece
          (fun m => (⟨M.seamOf m, hz m⟩ : {w // w ≠ z})) _ _) hq).symm)
  let g : BoundaryCurveOf (fun m => (⟨M.seamOf m, hz m⟩ : {w // w ≠ z}))
      (M.regionOf ∘ oldSide M z) r ⊕ {b // M.regionOf (inr (inr (z, b))) = r} →
        M.BoundaryCurve r :=
    Sum.elim (Quot.lift (fun p => Quot.mk _ ⟨oldSide M z p.1, p.2⟩)
      fun p q h => Quot.sound (intervalStep_oldSide hz h))
      fun b => Quot.mk _ ⟨inr (inr (z, b.1)), b.2⟩
  refine Nat.card_congr ⟨Quot.lift f hstep, g, ?_, ?_⟩
  · rintro ⟨⟨c | c | ⟨w, b⟩, h⟩⟩
    · rfl
    · rfl
    · show g (if hw : w = z then _ else _) = _
      split_ifs with hw
      · subst hw; rfl
      · rfl
  · rintro (⟨p, hp⟩ | ⟨b, hb⟩)
    · exact hf p hp
    · exact dif_pos rfl

variable (M z)

/-- The surface without the closed seam `z`, each of its two sides filled by a disc. -/
def fillSeam (hz : ∀ m, M.seamOf m ≠ z) : DisorientedSurface S T where
  Seam := {w // w ≠ z}
  Region := M.Region
  seamOf m := ⟨M.seamOf m, hz m⟩
  regionOf := M.regionOf ∘ oldSide M z
  regionOf_step _ _ h := M.regionOf_step _ _ (intervalStep_oldSide hz h)
  euler r := M.euler r + Nat.card {b // M.regionOf (inr (inr (z, b))) = r}
  dots := M.dots
  seam_ends w := (M.seam_ends w.1).imp (fun h m e => h m (congrArg Subtype.val e))
    fun ⟨a, b, ha, hb, h⟩ => ⟨a, b, ha, hb, fun m => Subtype.ext_iff.trans (h m)⟩
  exists_genus r := by
    obtain ⟨g, hg⟩ := M.exists_genus r
    refine ⟨g, ?_⟩
    rw [hg, natCard_boundaryCurve_fillSeam hz]
    push_cast
    ring

variable {R : Type} [CommRing R] {ω : Rˣ}

/-! ### Relations between pictures in any ball -/

/-- The curves of a picture and the rest, in the other order. -/
def unionComm (S T : DisorientedSmoothing) :
    SmoothingIso (S.disjointUnion T) (T.disjointUnion S) where
  circle := Equiv.sumComm _ _
  source := Equiv.sumComm _ _
  sink := Equiv.sumComm _ _
  interval_source := by rintro (s | s) b <;> rfl

/-- Nothing beside a smoothing. -/
def besideEmpty (T : DisorientedSmoothing) :
    SmoothingIso (DisorientedSmoothing.empty.disjointUnion T) T where
  circle := Equiv.emptySum PEmpty T.Circle
  source := Equiv.emptySum PEmpty T.Source
  sink := Equiv.emptySum PEmpty T.Sink
  interval_source := by
    rintro (s | s) b
    exacts [s.elim, rfl]

/-- **A picture in a ball** is the picture beside the product on the rest. -/
theorem isHomeomorphic_carry_beside {N : DisorientedSmoothing}
    (P : DisorientedSurface N DisorientedSmoothing.empty) (T : DisorientedSmoothing) :
    ((P.beside T).carry (unionComm N T) (besideEmpty T)).IsHomeomorphic (P.insertPicture T) := by
  refine ⟨Equiv.sumComm _ _, Equiv.sumComm _ _, ?_, ?_, ?_, ?_⟩
  · rintro (((s | s) | (s | s)) | (s | s)) <;> rfl
  · rintro ((c | c) | c | ⟨z | z, b⟩) <;> rfl
  · rintro (r | c | x) <;> rfl
  · rintro (r | c | x) <;> rfl

/-- **A relation between pictures holds in any ball.** -/
theorem ofSurface_insertPicture_eq_add {N : DisorientedSmoothing}
    {P Q Q' : DisorientedSurface N DisorientedSmoothing.empty} {a a' : R}
    (h : (DisCob.ofSurface P : (DisCob.of N : DisCob R ω) ⟶ DisCob.of DisorientedSmoothing.empty) =
      a • DisCob.ofSurface Q + a' • DisCob.ofSurface Q') (T : DisorientedSmoothing) :
    (DisCob.ofSurface (P.insertPicture T) : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of T) =
      a • DisCob.ofSurface (Q.insertPicture T) + a' • DisCob.ofSurface (Q'.insertPicture T) := by
  let x : DisorientedSurface N DisorientedSmoothing.empty →
      (Free.of R N ⟶ Free.of R DisorientedSmoothing.empty) :=
    fun Y => Finsupp.single (DisorientedCobordism.mk Y) 1
  have hm := besideMap_mem_relationSpan T ((CategoryTheory.Quotient.functor_map_eq_iff
    (relationRel ω) (x P) (a • x Q + a' • x Q')).1 h)
  rw [map_sub, map_add, map_smul, map_smul] at hm
  have hb : ∀ Y, besideMap T (x Y) =
      Finsupp.single (DisorientedCobordism.mk (Y.beside T)) (1 : R) := fun Y =>
    Finsupp.mapDomain_single
  rw [hb, hb, hb] at hm
  have h' : (DisCob.ofSurface (P.beside T) : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) =
      a • DisCob.ofSurface (Q.beside T) + a' • DisCob.ofSurface (Q'.beside T) :=
    (CategoryTheory.Quotient.functor_map_eq_iff (relationRel ω) _ _).2 hm
  have hc : ∀ Y : DisorientedSurface N DisorientedSmoothing.empty,
      (DisCob.ofSurface (Y.insertPicture T) : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of T) =
        (DisCob.smoothingIso (unionComm N T)).inv ≫ DisCob.ofSurface (Y.beside T) ≫
          (DisCob.smoothingIso (besideEmpty T)).hom := fun Y =>
    (congrArg DisCob.ofCobordism (Quotient.sound (isHomeomorphic_carry_beside Y T).symm)).trans
      (DisCob.ofSurface_carry _ _ _)
  rw [hc, hc, hc, h']
  simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul]

/-! ### Closed seams -/

/-- An annulus with a closed seam along its middle, its fringe towards the circle `true`. -/
def seamedAnnulus :
    DisorientedSurface (DisorientedSmoothing.ofCircles Bool) DisorientedSmoothing.empty :=
  ofClosedSeams (Z := Unit) (K := Bool) (Sum.elim id (Sum.elim PEmpty.elim Prod.snd)) (fun _ => 0)
    (fun _ => 0) fun r => by
    refine ⟨0, ?_⟩
    rw [Nat.card_congr (β := Bool)
      { toFun := fun p => p.1.isLeft
        invFun := fun b => bif b then ⟨inl r, rfl⟩ else ⟨inr (inr ((), r)), rfl⟩
        left_inv := by
          rintro ⟨c | c | ⟨z, b⟩, h⟩
          exacts [Subtype.ext (congrArg inl h.symm), c.elim,
            Subtype.ext (congrArg (fun b => inr (inr ((), b))) h.symm)]
        right_inv := by rintro (b | b) <;> rfl }]
    simp

/-- Without its seam the annulus is a pair of discs. -/
theorem isHomeomorphic_removeSeam_annulus (b : Bool) :
    ((removeSeam seamedAnnulus ()).addDot b).IsHomeomorphic
      (discPair.withDots fun r : Bool => if r = b then 1 else 0) := by
  refine ⟨⟨fun w => absurd rfl w.2, PEmpty.elim, fun w => absurd rfl w.2, fun w => w.elim⟩,
    Equiv.refl _, fun m => isEmptyElim m, ?_, fun r => ?_, fun r => ?_⟩
  · rintro (c | c | ⟨⟨w, hw⟩, i⟩)
    exacts [rfl, c.elim, absurd rfl hw]
  · show (1 : ℤ) = 0 + (if r = true then 1 else 0) + if r = false then 1 else 0
    cases r <;> simp <;> rfl
  · refine Eq.trans ?_ (zero_add _).symm
    by_cases h : r = b
    exacts [(if_pos h).trans (if_pos h).symm, (if_neg h).trans (if_neg h).symm]

/-- The annulus with a seam in any ball is two discs, with `ω` and a dot on the side of the fringe
or with `ω⁻¹` and a dot on the other. -/
theorem ofSurface_seamedAnnulus (T : DisorientedSmoothing) :
    (DisCob.ofSurface (seamedAnnulus.insertPicture T) : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of T) =
      ((ω⁻¹ : Rˣ) : R) • DisCob.ofSurface
          ((discPair.withDots fun r : Bool => if r = false then 1 else 0).insertPicture T) +
        (ω : R) • DisCob.ofSurface
          ((discPair.withDots fun r : Bool => if r = true then 1 else 0).insertPicture T) := by
  refine ofSurface_insertPicture_eq_add ((ofSurface_removeSeam seamedAnnulus ()).trans ?_) T
  exact congrArg₂ (fun f g => ((ω⁻¹ : Rˣ) : R) • DisCob.ofCobordism f + (ω : R) •
    DisCob.ofCobordism g) (Quotient.sound (isHomeomorphic_removeSeam_annulus false))
      (Quotient.sound (isHomeomorphic_removeSeam_annulus true))

variable (M : DisorientedSurface S T) (z : M.Seam) (hz : ∀ m, M.seamOf m ≠ z)

/-- A surface is the one without a closed seam, with the annulus around the seam put back. -/
theorem isHomeomorphic_fillSeam_annulus :
    (((fillSeam M z hz).puncture fun b : Bool => M.regionOf (inr (inr (z, b)))).comp
      (seamedAnnulus.insertPicture T)).IsHomeomorphic M := by
  let X := fillSeam M z hz
  let ρ : Bool → X.Region := fun b => M.regionOf (inr (inr (z, b)))
  let _ : Fintype X.Region := Fintype.ofFinite _
  let _ : Fintype seamedAnnulus.Region := (inferInstance : Fintype Bool)
  let φ' : M.Seam → X.Seam ⊕ seamedAnnulus.Seam := fun w =>
    if h : w = z then inr () else inl ⟨w, h⟩
  refine X.puncture_comp_picture ρ seamedAnnulus Subtype.val (fun _ => z) φ' id ρ inl ?_ ?_
    (fun m => rfl) (fun _ => rfl) (fun p => rfl) (fun _ => rfl) (fun _ _ => rfl) ?_ (fun r => ?_)
    fun r => ?_
  · intro w
    simp only [φ']
    split_ifs with h
    exacts [h.symm, rfl]
  · rintro (⟨w, hw⟩ | u)
    exacts [dif_neg hw, dif_pos rfl]
  · rintro (x | b)
    exacts [rfl, (Quot.sound (.inl ⟨inr b, rfl, rfl⟩)).symm]
  · refine Eq.trans ?_ (congrArg₂ (· + ·) (sum_ite_id (K := X.Region)
      (fun x => X.euler x - (Nat.card {k // ρ k = x} : ℤ)) r)
      (Finset.sum_eq_zero fun b _ => ite_self 0)).symm
    exact ((add_zero _).trans (add_sub_cancel_right _ _)).symm
  · exact ((congrArg₂ (· + ·) (sum_ite_id (K := X.Region) X.dots r)
      (Finset.sum_eq_zero fun b _ => ite_self 0)).trans (add_zero _)).symm

/-- Dotted discs put in the place of the annulus fill the two sides of the seam. -/
theorem isHomeomorphic_fillSeam_discs (c : Bool) :
    (((fillSeam M z hz).puncture fun b : Bool => M.regionOf (inr (inr (z, b)))).comp
      ((discPair.withDots fun r : Bool => if r = c then 1 else 0).insertPicture T)).IsHomeomorphic
        ((fillSeam M z hz).addDot (M.regionOf (inr (inr (z, c))))) := by
  let X := fillSeam M z hz
  let ρ : Bool → X.Region := fun b => M.regionOf (inr (inr (z, b)))
  let P := discPair.withDots fun r : Bool => if r = c then 1 else 0
  let _ : Fintype X.Region := Fintype.ofFinite _
  let _ : Fintype P.Region := (inferInstance : Fintype Bool)
  let _ : IsEmpty P.Seam := inferInstanceAs (IsEmpty PEmpty)
  refine X.puncture_comp_isHomeomorphic ρ P (Equiv.refl _) (fun _ => rfl) id id ρ (fun _ => rfl)
    (fun p => by rcases p with c | c | w <;> rfl) (fun _ => rfl) (fun k => ⟨k, rfl⟩)
    (fun _ => rfl) (fun x => ?_) fun x => ?_
  · refine Eq.trans ?_ (congrArg (· + _) (sum_ite_id (K := X.Region)
      (fun y => X.euler y - (Nat.card {k // ρ k = y} : ℤ)) x)).symm
    have h : (Nat.card {k // ρ k = x} : ℤ) = ∑ k : Bool, if ρ k = x then (1 : ℤ) else 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
      push_cast
      rfl
    exact ((congrArg (X.euler x - · + _) h).trans (sub_add_cancel _ _)).symm
  · refine Eq.trans ?_ (congrArg (· + _) (sum_ite_id (K := X.Region) X.dots x)).symm
    refine congrArg (X.dots x + ·) (Eq.symm ?_)
    refine (Finset.sum_eq_single c (fun k _ hk => ?_)
      fun h => (h (Finset.mem_univ c)).elim).trans ?_
    · exact (if_congr Iff.rfl (if_neg hk) rfl).trans (ite_self 0)
    · exact if_congr eq_comm (if_pos rfl) rfl

/-- **A closed seam removed** from any surface: what remains is the surface with the two sides of
the seam filled, with `ω⁻¹` and a dot behind the seam and with `ω` and a dot on the side of the
fringe. -/
theorem ofSurface_fillSeam :
    (DisCob.ofSurface M : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      ((ω⁻¹ : Rˣ) : R) • DisCob.ofSurface
          ((fillSeam M z hz).addDot (M.regionOf (inr (inr (z, false))))) +
        (ω : R) • DisCob.ofSurface
          ((fillSeam M z hz).addDot (M.regionOf (inr (inr (z, true))))) := by
  rw [← SplitSlide.ofSurface_comp (isHomeomorphic_fillSeam_annulus M z hz),
    ← SplitSlide.ofSurface_comp (isHomeomorphic_fillSeam_discs M z hz false),
    ← SplitSlide.ofSurface_comp (isHomeomorphic_fillSeam_discs M z hz true),
    ofSurface_seamedAnnulus, Preadditive.comp_add, Linear.comp_smul, Linear.comp_smul]

/-- The sides of the seam are exchanged. -/
theorem regionOf_reverseSeam (b : Bool) : (reverseSeam M z hz).regionOf (inr (inr (z, b))) =
    M.regionOf (inr (inr (z, !b))) := by
  refine congrArg M.regionOf ?_
  cases b
  exacts [Equiv.swap_apply_right _ _, Equiv.swap_apply_left _ _]

/-- With the fringe reversed the surface without the seam is the same. -/
theorem isHomeomorphic_fillSeam_reverseSeam (a : M.Region) :
    ((fillSeam (reverseSeam M z hz) z hz).addDot a).IsHomeomorphic
      ((fillSeam M z hz).addDot a) := by
  refine ⟨Equiv.refl _, Equiv.refl _, fun m => rfl, fun p => congrArg M.regionOf ?_, fun r => ?_,
    fun _ => rfl⟩
  · have hp : ∀ b, oldSide M z p ≠ inr (inr (z, b)) := fun b e => by
      rcases p with c | c | w
      · cases e
      · cases e
      · exact w.1.2 (congrArg Prod.fst (inr.inj (inr.inj e)))
    refine (Equiv.swap_apply_of_ne_of_ne (hp true) (hp false)).trans ?_
    rcases p with c | c | w <;> rfl
  · exact congrArg (fun n : ℕ => M.euler r + (n : ℤ)) (Nat.card_congr
      (Equiv.subtypeEquiv ⟨not, not, Bool.not_not, Bool.not_not⟩ fun b => by
        rw [regionOf_reverseSeam]
        cases b <;> rfl))

/-- **Reversing the fringe of a closed seam gives a sign** if `ω ^ 2 = -1`. -/
theorem ofSurface_reverseSeam (hω : (ω : R) ^ 2 = -1) :
    (DisCob.ofSurface (reverseSeam M z hz) : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      -DisCob.ofSurface M := by
  have hi : ((ω⁻¹ : Rˣ) : R) = -ω := by
    have h1 : ((ω⁻¹ : Rˣ) : R) * ω = 1 := ω.inv_mul
    linear_combination ((ω⁻¹ : Rˣ) : R) * hω - (ω : R) * h1
  have h : ∀ a : M.Region, (DisCob.ofSurface ((fillSeam (reverseSeam M z hz) z hz).addDot a) :
      (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) = DisCob.ofSurface ((fillSeam M z hz).addDot a) :=
    fun a => congrArg DisCob.ofCobordism
      (Quotient.sound (isHomeomorphic_fillSeam_reverseSeam M z hz a))
  rw [ofSurface_fillSeam M z hz, ofSurface_fillSeam (reverseSeam M z hz) z hz,
    regionOf_reverseSeam, regionOf_reverseSeam, h, h, hi, Bool.not_false, Bool.not_true]
  module

end FurtherTheory

end
