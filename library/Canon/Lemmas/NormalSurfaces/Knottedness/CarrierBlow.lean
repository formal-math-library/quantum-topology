/-
Carriers and the patterns that they blow up to.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeClasses
import Canon.Lemmas.NormalSurfaces.Knottedness.Noncrossing
import Canon.Lemmas.NormalSurfaces.Knottedness.Normal
import Canon.Lemmas.StateCircles.ThreeTransitions
import Mathlib.Algebra.BigOperators.Fin

/-!
# Carriers and the patterns that they blow up to

A carrier has points and arcs as a pattern does, with no arc returning to its dart, but nothing is
asked across the gluing: it has one curve for each type of disc in use.  A weight is a number of
parallel copies for each of its curves, and it solves the matching equations when glued regions
get as many arcs between corresponding darts.  The copies then make a pattern, as disjoint arcs
without returns are determined by their numbers.  A carrier with a weight is how a certificate
writes a surface.

## Main definitions

* `PatternedComplex.Carrier`, `Carrier.IsWeight`, `Carrier.SolvesMatching`.
* `Carrier.blownCount`, `Carrier.copyStart`, `Carrier.copyPoint`: the copies.
* `Carrier.blow`: the pattern of the copies.

## Main results

* `Carrier.blow_arc_copyPoint`: an arc reverses a run of copies onto another.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

/-- Points and arcs of one curve for each type of disc, with nothing asked across the gluing. -/
structure Carrier (C : PatternedComplex) where
  /-- The number of points on the edge of a dart. -/
  count : Fin C.size → ℕ
  /-- An edge has one number seen from both its ends. -/
  count_flip : ∀ d, count (C.flip d) = count d
  /-- Caps are avoided. -/
  count_eq_zero_of_cap : ∀ d, C.kind d = .cap → count d = 0
  /-- The other end of the arc at a point in its region. -/
  arc : Perm (Point count)
  /-- The arcs are disjoint, stay in their regions and join different darts. -/
  isArcSystem : IsArcSystem arc

variable {C : PatternedComplex}

/-- The regions glued to those of two darts of one region are one region. -/
theorem sameRegion_glue {d e : Fin C.size} (hd : C.kind d = .glued) (h : C.SameRegion d e) :
    C.SameRegion (C.glue d) (C.glue e) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero => exact Perm.SameCycle.refl _ _
  | succ n ih =>
    have hk : C.kind ((C.next ^ n) d) = .glued := by
      rw [C.kind_eq_of_sameRegion (show C.SameRegion d ((C.next ^ n) d) from ⟨n, by simp⟩), hd]
    refine (ih ⟨n, by simp⟩).trans (Perm.SameCycle.symm ?_)
    refine ⟨1, ?_⟩
    rw [zpow_one, pow_succ', Perm.mul_apply, next_apply, next_apply, C.next_glue_next _ hk]

namespace Carrier

variable (R : C.Carrier)

/-- A point seen from the other region of its cell at the edge. -/
def flipPoint : Perm (Point R.count) :=
  reversePoint C.flip C.flip_flip R.count_flip

/-- The two sides of a point are on the two darts of its edge. -/
theorem flipPoint_fst (p : Point R.count) : (R.flipPoint p).1 = C.flip p.1 :=
  fst_reversePoint _ _ _ p

/-- The two sides of a point are counted from the two ends of its edge. -/
theorem flipPoint_val (p : Point R.count) :
    (R.flipPoint p).2.1 = R.count p.1 - 1 - p.2.1 :=
  val_reversePoint _ _ (C.flip_ne _)

/-- Changing the side twice does nothing. -/
theorem flipPoint_flipPoint_self (p : Point R.count) : R.flipPoint (R.flipPoint p) = p := by
  refine Point.ext_val (by rw [flipPoint_fst, flipPoint_fst, C.flip_flip]) ?_
  have := p.2.2
  rw [flipPoint_val, flipPoint_val, flipPoint_fst, R.count_flip]
  omega

/-- The two sides of a point are different. -/
theorem flipPoint_ne_self (p : Point R.count) : R.flipPoint p ≠ p := fun e =>
  C.flip_ne p.1 (by rw [← flipPoint_fst, e])

/-- The ends of an arc are different. -/
theorem arc_ne (p : Point R.count) : R.arc p ≠ p := fun e =>
  R.isArcSystem.dart_ne p (congrArg Sigma.fst e)

/-- A number of copies for every curve. -/
structure IsWeight (w : Point R.count → ℕ) : Prop where
  /-- The ends of an arc have one number. -/
  arc : ∀ p, w (R.arc p) = w p
  /-- The sides of a point have one number. -/
  flip : ∀ p, w (R.flipPoint p) = w p

/-- The number of copies of the arcs from one dart to another. -/
def pairWeight (w : Point R.count → ℕ) (d e : Fin C.size) : ℕ :=
  ∑ i with (R.arc ⟨d, i⟩).1 = e, w ⟨d, i⟩

/-- The matching equations: a weight giving glued regions as many arcs between corresponding
darts. -/
structure SolvesMatching (w : Point R.count → ℕ) : Prop extends R.IsWeight w where
  /-- Glued regions get as many arcs between corresponding darts. -/
  matching : ∀ d, C.kind d = .glued → ∀ e,
    R.pairWeight w d e = R.pairWeight w (C.glue d) (C.glue e)

variable (w : Point R.count → ℕ)

/-- The number of copies on a dart. -/
def blownCount (d : Fin C.size) : ℕ :=
  ∑ i : Fin (R.count d), w ⟨d, i⟩

/-- The number of copies before those of a point on its dart. -/
def copyStart (p : Point R.count) : ℕ :=
  ∑ j with j < p.2, w ⟨p.1, j⟩

/-- The copies of all points are the points of the blown-up numbers. -/
def copyPoint : (Σ p : Point R.count, Fin (w p)) ≃ Point (R.blownCount w) :=
  (Equiv.sigmaAssoc fun d i => Fin (w ⟨d, i⟩)).trans
    (Equiv.sigmaCongrRight fun _ => finSigmaFinEquiv)

/-- A copy is on the dart of its point. -/
@[simp]
theorem copyPoint_fst (p : Point R.count) (c : Fin (w p)) : (R.copyPoint w ⟨p, c⟩).1 = p.1 :=
  rfl

/-- A copy is numbered after the copies of the earlier points. -/
theorem copyPoint_val (p : Point R.count) (c : Fin (w p)) :
    (R.copyPoint w ⟨p, c⟩).2.1 = R.copyStart w p + c := by
  obtain ⟨d, i⟩ := p
  show (finSigmaFinEquiv (⟨i, c⟩ : Σ j, Fin (w ⟨d, j⟩))).1 = _
  rw [finSigmaFinEquiv_apply]
  refine congrArg (· + c.1) ?_
  have hset : (Finset.univ.filter fun j => j < i) =
      Finset.univ.map (Fin.castLEEmb i.2.le) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun h => ⟨⟨j.1, h⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
  rw [copyStart, hset, Finset.sum_map]
  rfl

/-- The copies of an earlier point come first. -/
theorem copyPoint_lt {p q : Point R.count} (h₁ : p.1 = q.1) (h₂ : p.2.1 < q.2.1) (a : Fin (w p))
    (b : Fin (w q)) : (R.copyPoint w ⟨p, a⟩).2.1 < (R.copyPoint w ⟨q, b⟩).2.1 := by
  obtain ⟨d, i⟩ := p
  obtain ⟨e, j⟩ := q
  subst h₁
  rw [copyPoint_val, copyPoint_val]
  have hsub : insert i (Finset.univ.filter fun k => k < i) ⊆
      Finset.univ.filter fun k => k < j := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with rfl | hk
    · exact h₂
    · exact lt_trans hk h₂
  have hle := Finset.sum_le_sum_of_subset (f := fun k => w ⟨d, k⟩) hsub
  rw [Finset.sum_insert (by simp)] at hle
  have := a.2
  simp only [copyStart] at hle ⊢
  omega

/-- The positions of copies along a rim follow those of their points, then the numbers. -/
theorem rimPos_copyPoint_lt {d : Fin C.size} {p q : Point R.count} (hp : C.SameRegion d p.1)
    (hq : C.SameRegion d q.1) (a : Fin (w p)) (b : Fin (w q))
    (h : rimPos d p < rimPos d q ∨ p = q ∧ a.1 < b.1) :
    rimPos d (R.copyPoint w ⟨p, a⟩) < rimPos d (R.copyPoint w ⟨q, b⟩) := by
  rcases h with h | ⟨rfl, h⟩
  · rcases lt_trichotomy (dartDist d p.1) (dartDist d q.1) with hd | hd | hd
    · exact rimPos_lt_rimPos_of_dartDist_lt (count := R.blownCount w)
        (p := R.copyPoint w ⟨p, a⟩) (q := R.copyPoint w ⟨q, b⟩) hp hd
    · have he : p.1 = q.1 := by
        rw [← (dartDist_spec hp).2, ← (dartDist_spec hq).2, hd]
      have := R.copyPoint_lt w he (by simp only [rimPos, hd] at h; omega) a b
      simp only [rimPos, copyPoint_fst, hd]
      omega
    · have := rimPos_lt_rimPos_of_dartDist_lt (count := R.count) (p := q) (q := p) hq hd
      omega
  · simp only [rimPos, copyPoint_fst, copyPoint_val]
    omega

/-- Points of one region with one position are one point. -/
theorem rimPos_inj {d : Fin C.size} {p q : Point R.count} (hp : C.SameRegion d p.1)
    (hq : C.SameRegion d q.1) (h : rimPos d p = rimPos d q) : p = q := by
  rcases lt_trichotomy (dartDist d p.1) (dartDist d q.1) with hd | hd | hd
  · exact absurd h (rimPos_lt_rimPos_of_dartDist_lt (count := R.count) hp hd).ne
  · refine Point.ext_val (by rw [← (dartDist_spec hp).2, hd, (dartDist_spec hq).2]) ?_
    simp only [rimPos, hd] at h
    omega
  · exact absurd h (rimPos_lt_rimPos_of_dartDist_lt (count := R.count) hq hd).ne'

/-- Copies are ordered along a rim by their points, then by their numbers. -/
theorem rimPos_copyPoint_lt_iff {d : Fin C.size} {p q : Point R.count}
    (hp : C.SameRegion d p.1) (hq : C.SameRegion d q.1) (a : Fin (w p)) (b : Fin (w q)) :
    rimPos d (R.copyPoint w ⟨p, a⟩) < rimPos d (R.copyPoint w ⟨q, b⟩) ↔
      rimPos d p < rimPos d q ∨ rimPos d p = rimPos d q ∧ a.1 < b.1 := by
  refine ⟨fun h => ?_, fun h => R.rimPos_copyPoint_lt w hp hq a b
    (h.imp_right fun e => ⟨R.rimPos_inj hp hq e.1, e.2⟩)⟩
  rcases lt_trichotomy (rimPos d p) (rimPos d q) with hpq | hpq | hpq
  · exact Or.inl hpq
  · refine Or.inr ⟨hpq, ?_⟩
    obtain rfl := R.rimPos_inj hp hq hpq
    by_contra hba
    rcases (not_lt.1 hba).lt_or_eq with hlt | heq
    · exact absurd (R.rimPos_copyPoint_lt w hp hp b a (Or.inr ⟨rfl, hlt⟩)) h.asymm
    · rw [Fin.ext heq] at h
      exact lt_irrefl _ h
  · exact absurd (R.rimPos_copyPoint_lt w hq hp b a (Or.inl hpq)) h.asymm

variable {R w}

/-- The copies at both ends of an arc, paired in reverse. -/
def arcCopy (h : R.IsWeight w) : Perm (Σ p : Point R.count, Fin (w p)) :=
  let g : (Σ p : Point R.count, Fin (w p)) → Σ p : Point R.count, Fin (w p) := fun x =>
    ⟨R.arc x.1, Fin.cast (h.arc x.1).symm x.2.rev⟩
  have hg : Function.Involutive g := fun x => by
    refine Sigma.ext (R.isArcSystem.arc_arc _)
      ((Fin.heq_ext_iff (congrArg w (R.isArcSystem.arc_arc x.1))).2 ?_)
    have := x.2.2
    simp only [g, Fin.val_cast, Fin.val_rev, h.arc]
    omega
  hg.toPerm g

/-- The arcs between the copies. -/
def blownArc (h : R.IsWeight w) : Perm (Point (R.blownCount w)) :=
  (R.copyPoint w).permCongr (arcCopy h)

/-- An arc of the copies. -/
theorem blownArc_copyPoint (h : R.IsWeight w) (p : Point R.count) (c : Fin (w p)) :
    blownArc h (R.copyPoint w ⟨p, c⟩) =
      R.copyPoint w ⟨R.arc p, Fin.cast (h.arc p).symm c.rev⟩ := by
  simp only [blownArc, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

/-- The copies of disjoint arcs are disjoint. -/
theorem isArcSystem_blownArc (h : R.IsWeight w) : IsArcSystem (blownArc h) where
  arc_arc p := by
    obtain ⟨⟨p, c⟩, rfl⟩ := (R.copyPoint w).surjective p
    simp only [blownArc, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact congrArg _ ((arcCopy h).symm_apply_apply _)
  sameRegion p := by
    obtain ⟨⟨p, c⟩, rfl⟩ := (R.copyPoint w).surjective p
    rw [blownArc_copyPoint]
    exact R.isArcSystem.sameRegion p
  dart_ne p := by
    obtain ⟨⟨p, c⟩, rfl⟩ := (R.copyPoint w).surjective p
    rw [blownArc_copyPoint]
    exact R.isArcSystem.dart_ne p
  between P Q := by
    obtain ⟨⟨p, a⟩, rfl⟩ := (R.copyPoint w).surjective P
    obtain ⟨⟨r, b⟩, rfl⟩ := (R.copyPoint w).surjective Q
    intro hB
    have hr : C.SameRegion p.1 r.1 := hB.sameRegion
    rw [blownArc_copyPoint] at hB ⊢
    rw [blownArc_copyPoint]
    set q := R.arc p with hq
    set s := R.arc r with hs
    set a' : Fin (w q) := Fin.cast (h.arc p).symm a.rev with ha'
    set b' : Fin (w s) := Fin.cast (h.arc r).symm b.rev with hb'
    have hp1 : C.SameRegion p.1 p.1 := Perm.SameCycle.refl _ _
    have hq1 : C.SameRegion p.1 q.1 := R.isArcSystem.sameRegion p
    have hs1 : C.SameRegion p.1 s.1 := hr.trans (R.isArcSystem.sameRegion r)
    have hav : a'.1 + a.1 + 1 = w p := by
      have := a.2
      simp only [ha', Fin.val_cast, Fin.val_rev]
      omega
    have hbv : b'.1 + b.1 + 1 = w r := by
      have := b.2
      simp only [hb', Fin.val_cast, Fin.val_rev]
      omega
    have hne : rimPos p.1 p ≠ rimPos p.1 q := fun e =>
      R.arc_ne p (R.rimPos_inj hp1 hq1 e).symm
    rw [between_place_iff (d := p.1) (p := R.copyPoint w ⟨p, a⟩) (q := R.copyPoint w ⟨q, a'⟩)
      (r := R.copyPoint w ⟨r, b⟩) hp1 hq1 hr] at hB
    rw [between_place_iff (d := p.1) (p := R.copyPoint w ⟨p, a⟩) (q := R.copyPoint w ⟨q, a'⟩)
      (r := R.copyPoint w ⟨s, b'⟩) hp1 hq1 hs1]
    simp only [R.rimPos_copyPoint_lt_iff, hp1, hq1, hr, hs1] at hB ⊢
    by_cases hrp : r = p
    · have hw : w r = w p := by rw [hrp]
      have hsq : s = q := by rw [hs, hq, hrp]
      simp only [hrp, hsq, true_and] at hB ⊢
      omega
    by_cases hrq : r = q
    · have hw : w r = w p := by rw [hrq]; exact h.arc p
      have hsp : s = p := by rw [hs, hrq, hq, R.isArcSystem.arc_arc]
      simp only [hrq, hsp, true_and] at hB ⊢
      omega
    have hsp : s ≠ p := fun e => hrq (by rw [hq, ← e, hs, R.isArcSystem.arc_arc])
    have hsq : s ≠ q := fun e => hrp (R.arc.injective e)
    have e1 : rimPos p.1 r ≠ rimPos p.1 p := fun e => hrp (R.rimPos_inj hr hp1 e)
    have e2 : rimPos p.1 r ≠ rimPos p.1 q := fun e => hrq (R.rimPos_inj hr hq1 e)
    have e3 : rimPos p.1 s ≠ rimPos p.1 p := fun e => hsp (R.rimPos_inj hs1 hp1 e)
    have e4 : rimPos p.1 s ≠ rimPos p.1 q := fun e => hsq (R.rimPos_inj hs1 hq1 e)
    have hR : Between p.place q.place r.place := by
      rw [between_place_iff hp1 hq1 hr]
      omega
    have hS := R.isArcSystem.between p r hR
    rw [between_place_iff hp1 hq1 hs1] at hS
    omega

/-- The copies on an edge are counted alike from both ends. -/
theorem blownCount_flip (h : R.IsWeight w) (d : Fin C.size) :
    R.blownCount w (C.flip d) = R.blownCount w d := by
  refine Fintype.sum_equiv (Fin.revPerm.trans (finCongr (R.count_flip d))) _ _ fun i => ?_
  rw [← h.flip ⟨C.flip d, i⟩]
  refine congrArg w (Point.ext_val ?_ ?_)
  · rw [flipPoint_fst, C.flip_flip]
  · rw [flipPoint_val]
    simp only [Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply, Fin.val_cast, Fin.val_rev]
    omega

/-- The numbers of blown-up arcs between darts. -/
theorem arcNumber_blownArc (h : R.IsWeight w) (d e : Fin C.size) :
    arcNumber (blownArc h) d e = R.pairWeight w d e := by
  classical
  rw [pairWeight, arcNumber]
  have hset : (Finset.univ.filter fun m : Fin (R.blownCount w d) => (blownArc h ⟨d, m⟩).1 = e) =
      ((Finset.univ.filter fun i => (R.arc ⟨d, i⟩).1 = e).sigma
        fun i => (Finset.univ : Finset (Fin (w ⟨d, i⟩)))).map finSigmaFinEquiv.toEmbedding := by
    ext m
    obtain ⟨⟨i, c⟩, rfl⟩ := (finSigmaFinEquiv (n := fun i => w ⟨d, i⟩)).surjective m
    refine Iff.trans ?_ (Finset.mem_map' _).symm
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    refine Finset.mem_filter.trans ((and_iff_right (Finset.mem_univ _)).trans ?_)
    rw [show (⟨d, finSigmaFinEquiv ⟨i, c⟩⟩ : Point (R.blownCount w)) =
      R.copyPoint w ⟨⟨d, i⟩, c⟩ from rfl, blownArc_copyPoint, copyPoint_fst]
  rw [hset]
  refine (Finset.card_map _).trans ?_
  rw [Finset.card_sigma]
  simp

/-- Matching weights give glued edges as many copies. -/
theorem blownCount_glue (h : R.SolvesMatching w) (d : Fin C.size) :
    R.blownCount w (C.glue d) = R.blownCount w d := by
  classical
  by_cases hd : C.kind d = .glued
  · have hsum : ∀ d, R.blownCount w d = ∑ e, R.pairWeight w d e := fun d =>
      (Finset.sum_fiberwise _ _ _).symm
    rw [hsum, hsum, Finset.sum_congr rfl fun e _ => h.matching d hd e,
      Equiv.sum_comp C.glue fun e => R.pairWeight w (C.glue d) e]
  · rw [C.glue_eq_self hd]

/-- The arcs of a matching weight correspond across the gluing. -/
theorem blownArc_reversePoint (h : R.SolvesMatching w) (p : Point (R.blownCount w)) :
    blownArc h.toIsWeight (reversePoint C.glue C.glue_glue (blownCount_glue h) p) =
      reversePoint C.glue C.glue_glue (blownCount_glue h) (blownArc h.toIsWeight p) := by
  classical
  set A := blownArc h.toIsWeight with hA
  set G := reversePoint C.glue C.glue_glue (blownCount_glue h) with hG
  have hAs : IsArcSystem A := isArcSystem_blownArc _
  have hGG : ∀ x, G (G x) = x := fun x => Equiv.symm_apply_apply G x
  have hG1 : ∀ x, (G x).1 = C.glue x.1 := fun x => fst_reversePoint _ _ _ x
  have hkA : ∀ x, C.kind (A x).1 = C.kind x.1 := fun x =>
    C.kind_eq_of_sameRegion (hAs.sameRegion x)
  have hB : IsArcSystem (G * A * G) := by
    refine ⟨fun x => ?_, fun x => ?_, fun x y hxy => ?_, fun x e => ?_⟩
    · simp [hGG, hAs.arc_arc]
    · simp only [Perm.mul_apply, hG1]
      have hs := hAs.sameRegion (G x)
      rw [hG1] at hs
      by_cases hx : C.kind x.1 = .glued
      · have := sameRegion_glue (by rw [C.kind_glue, hx]) hs
        rwa [C.glue_glue] at this
      · rw [C.glue_eq_self hx] at hs
        rw [C.glue_eq_self (by rw [C.kind_eq_of_sameRegion hs]; exact hx)]
        exact hs
    · have hy : C.SameRegion x.1 y.1 := hxy.sameRegion
      simp only [Perm.mul_apply] at hxy ⊢
      by_cases hx : C.kind x.1 = .glued
      · have hs := hAs.sameRegion (G x)
        rw [hG1] at hs
        have hz : C.SameRegion x.1 (G (A (G x))).1 := by
          have := sameRegion_glue (by rw [C.kind_glue, hx]) hs
          rw [C.glue_glue] at this
          rwa [hG1]
        have h1 := between_reversePoint (hc := blownCount_glue h) hx hz hxy
        rw [← hG, hGG] at h1
        have h2 := hAs.between (A (G x)) (G y) (by rwa [hAs.arc_arc])
        rw [hAs.arc_arc] at h2
        have h3 := between_reversePoint (hc := blownCount_glue h) (p := A (G x)) (q := G x)
          (by rw [hkA, hG1, C.kind_glue, hx]) (hAs.sameRegion (G x)).symm h2
        rwa [← hG, hGG] at h3
      · have fix : ∀ z : Point (R.blownCount w), C.kind z.1 ≠ .glued → G z = z :=
          fun z hz => reversePoint_apply_of_eq (C.glue_eq_self hz)
        have hyk : C.kind y.1 ≠ .glued := by rw [C.kind_eq_of_sameRegion hy]; exact hx
        rw [fix x hx, fix _ (by rw [hkA]; exact hx)] at hxy ⊢
        rw [fix y hyk, fix _ (by rw [hkA]; exact hyk)]
        exact hAs.between x y hxy
    · simp only [Perm.mul_apply, hG1] at e
      refine hAs.dart_ne (G x) ?_
      rw [hG1, ← C.glue_glue (A (G x)).1, e]
  have hnum : ∀ d e, arcNumber A d e = arcNumber (G * A * G) d e := by
    intro d e
    by_cases hd : C.kind d = .glued
    · rw [hA, arcNumber_blownArc, h.matching d hd e, ← arcNumber_blownArc h.toIsWeight, ← hA]
      unfold arcNumber
      refine Finset.card_equiv ((finCongr (blownCount_glue h d)).trans Fin.revPerm) fun m => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Perm.mul_apply, hG1]
      rw [show G ⟨d, ((finCongr (blownCount_glue h d)).trans Fin.revPerm) m⟩ = ⟨C.glue d, m⟩ by
        rw [hG, reversePoint_apply_of_ne ((C.glue_ne_iff d).2 hd)]
        refine Point.ext_val rfl ?_
        have := m.2
        simp only [Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply, Fin.val_cast, Fin.val_rev,
          blownCount_glue h] at this ⊢
        omega]
      exact ⟨fun hh => by rw [hh, C.glue_glue], fun hh => by rw [← hh, C.glue_glue]⟩
    · unfold arcNumber
      refine congrArg Finset.card (Finset.filter_congr fun m _ => ?_)
      have hk : C.kind (A ⟨d, m⟩).1 ≠ .glued := by rw [hkA]; exact hd
      have fix : G ⟨d, m⟩ = ⟨d, m⟩ := reversePoint_apply_of_eq (C.glue_eq_self hd)
      simp only [Perm.mul_apply, hG1, fix]
      rw [C.glue_eq_self hk]
  have hp := hAs.eq_of_arcNumber hB p fun d _ e => hnum d e
  simp only [Perm.mul_apply] at hp
  rw [hp, hGG]

/-- The pattern of the copies of a matching weight. -/
def blow (h : R.SolvesMatching w) : C.Pattern where
  count := R.blownCount w
  count_flip := blownCount_flip h.toIsWeight
  count_glue := blownCount_glue h
  count_eq_zero_of_cap d hd := by
    refine Finset.sum_eq_zero fun i _ => absurd i.2 ?_
    simp [R.count_eq_zero_of_cap d hd]
  arc := blownArc h.toIsWeight
  arc_arc := (isArcSystem_blownArc h.toIsWeight).arc_arc
  arc_ne p e := (isArcSystem_blownArc h.toIsWeight).dart_ne p (congrArg Sigma.fst e)
  sameRegion_arc := (isArcSystem_blownArc h.toIsWeight).sameRegion
  between_arc := (isArcSystem_blownArc h.toIsWeight).between
  arc_glue := blownArc_reversePoint h

/-- The numbers of the pattern of copies. -/
@[simp]
theorem blow_count (h : R.SolvesMatching w) : (blow h).count = R.blownCount w :=
  rfl

/-- An arc of the pattern reverses a run of copies onto another. -/
theorem blow_arc_copyPoint (h : R.SolvesMatching w) (p : Point R.count) (c : Fin (w p)) :
    (blow h).arc (R.copyPoint w ⟨p, c⟩) =
      R.copyPoint w ⟨R.arc p, Fin.cast (h.arc p).symm c.rev⟩ :=
  blownArc_copyPoint h.toIsWeight p c

/-- The copies before a point and before its other side miss just its own. -/
theorem copyStart_add_copyStart_flipPoint (h : R.IsWeight w) (p : Point R.count) :
    R.copyStart w p + w p + R.copyStart w (R.flipPoint p) = R.blownCount w p.1 := by
  classical
  obtain ⟨d, i⟩ := p
  have hflip : R.copyStart w (R.flipPoint ⟨d, i⟩) = ∑ j with i < j, w ⟨d, j⟩ := by
    have hv : (R.flipPoint ⟨d, i⟩).2.1 = R.count d - 1 - i.1 := R.flipPoint_val _
    have hc : R.count (R.flipPoint ⟨d, i⟩).1 = R.count d := by rw [flipPoint_fst, R.count_flip]
    refine Finset.sum_equiv ((finCongr hc).trans Fin.revPerm) (fun j => ?_) fun j _ => ?_
    · have := i.2
      have := j.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, hv, Equiv.trans_apply,
        Fin.revPerm_apply, finCongr_apply, Fin.val_cast, Fin.val_rev]
      omega
    · rw [← h.flip ⟨d, ((finCongr hc).trans Fin.revPerm) j⟩]
      refine congrArg w (Point.ext_val ((R.flipPoint_fst ⟨d, i⟩).trans
        (R.flipPoint_fst ⟨d, ((finCongr hc).trans Fin.revPerm) j⟩).symm) ?_)
      rw [flipPoint_val]
      have := j.2
      simp only [Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply, Fin.val_cast, Fin.val_rev]
      omega
  rw [hflip, copyStart, blownCount]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j < i) fun j => w ⟨d, j⟩,
    add_assoc]
  congr 1
  have hset : (Finset.univ.filter fun j => ¬j < i) =
      insert i (Finset.univ.filter fun j => i < j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_lt]
    exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
  rw [hset, Finset.sum_insert (by simp)]

/-- The other side of a copy is a copy of the other side, counted backwards. -/
theorem flipPoint_blow_copyPoint (h : R.SolvesMatching w) (p : Point R.count) (c : Fin (w p)) :
    (blow h).flipPoint (R.copyPoint w ⟨p, c⟩) =
      R.copyPoint w ⟨R.flipPoint p, Fin.cast (h.flip p).symm c.rev⟩ := by
  refine Point.ext_val (by
    rw [copyPoint_fst, flipPoint_fst]
    exact fst_reversePoint _ _ _ _) ?_
  have h1 := copyStart_add_copyStart_flipPoint h.toIsWeight p
  have := c.2
  show (reversePoint C.flip C.flip_flip _ (R.copyPoint w ⟨p, c⟩)).2.1 = _
  refine (val_reversePoint _ _ (C.flip_ne _)).trans ?_
  rw [copyPoint_val, copyPoint_val, copyPoint_fst]
  simp only [Fin.val_cast, Fin.val_rev]
  omega

end Carrier

end NormalSurfaces.Knottedness.PatternedComplex
