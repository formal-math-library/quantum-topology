/-
Two closed seams on one region merged by a fringe move.
-/
import Canon.Lemmas.ClarkMorrisonWalker.RegionCutting
import Canon.Models.FurtherTheory.ClarkMorrisonWalker.FringeMoves

/-!
# Merging seams

Between ends without marks all seams are closed.  If two of them have sides of one kind on one
region, a fringe move along an arc of this region makes one seam of them: the region loses one
boundary curve, and the regions beyond the two seams are joined by a band.

The surface with a disc around the arc cut out gives back the first surface or the second, as the
disc is filled in with one picture of the move or the other.

## Main definitions and results

* `FurtherTheory.Fringe.SeamMerge.cut`: the surface with the disc cut out.
* `FurtherTheory.Fringe.SeamMerge.cut_comp_picture`: the disc filled in again.
* `FurtherTheory.Fringe.related_of_merge`: the two surfaces are related by a fringe move.
-/

noncomputable section

open scoped Classical

open CategoryTheory Sum Function Relation ClarkMorrisonWalker LocalPicture DisorientedSurface

namespace FurtherTheory.Fringe

namespace SeamMerge

/-- The seam that ends at a mark in a disc crossed by two seams whose sides `b` face each other. -/
def pictureSeam (b : Bool) : fourMarks.Mark → Bool :=
  Sum.elim id fun t => bif b then !t else t

/-- A disc crossed by two seams whose sides `b` face each other: those of the fringes, or the
others. -/
def picture (b : Bool) : DisorientedSurface fourMarks DisorientedSmoothing.empty :=
  twoSeams (Sum.elim (pictureSeam b) fun m => m.elim PEmpty.elim PEmpty.elim) b
    (by cases b <;> decide) ⟨true, rfl, by cases b <;> rfl⟩ fun z => by
      refine ⟨z, bif b then !z else z, ?_⟩
      rintro ((s | t) | (e | e))
      · simp [pictureSeam]
      · cases b <;> cases z <;> cases t <;> simp [pictureSeam]
      · exact e.elim
      · exact e.elim

variable {S T : DisorientedSmoothing} [IsEmpty (EndMark S T)] (Y : DisorientedSurface S T)
  (b : Bool) (z : Bool → Y.Seam)

/-- The seam at a mark after a disc across the two seams is cut out. -/
def cutSeamOf : EndMark S (T.disjointUnion fourMarks) → Y.Seam
  | inl m => isEmptyElim (α := EndMark S T) (inl m)
  | inr (inl (inl s)) => isEmptyElim (α := EndMark S T) (inr (inl s))
  | inr (inl (inr s)) => z (pictureSeam b (inl s))
  | inr (inr (inl t)) => isEmptyElim (α := EndMark S T) (inr (inr t))
  | inr (inr (inr t)) => z (pictureSeam b (inr t))

/-- A piece of boundary before the disc is cut out. -/
def oldPiece : BoundaryPiece S (T.disjointUnion fourMarks) Y.Seam → BoundaryPiece S T Y.Seam
  | inl c => inl c
  | inr (inl (inl c)) => inr (inl c)
  | inr (inl (inr c)) => c.elim
  | inr (inr x) => inr (inr x)

/-- A piece of boundary after the disc is cut out. -/
def newPiece : BoundaryPiece S T Y.Seam → BoundaryPiece S (T.disjointUnion fourMarks) Y.Seam :=
  Sum.map id (Sum.map inl id)

omit [IsEmpty (EndMark S T)] in
/-- Cutting the disc out keeps the pieces of boundary. -/
theorem oldPiece_newPiece (p) : oldPiece Y (newPiece Y p) = p := by
  rcases p with c | c | x <;> rfl

omit [IsEmpty (EndMark S T)] in
/-- There are no others. -/
theorem newPiece_oldPiece (p) : newPiece Y (oldPiece Y p) = p := by
  rcases p with c | (c | c) | x
  exacts [rfl, rfl, c.elim, rfl]

/-- The intervals of the disc join sides of the two seams. -/
theorem intervalStep_cut {p q} (h : IntervalStep (cutSeamOf Y b z) p q) :
    ∃ s i, oldPiece Y p = inr (inr (z s, i)) ∧
      oldPiece Y q = inr (inr (z (if i = b then !s else s), i)) := by
  rcases h with ⟨x, -, -⟩ | ⟨⟨s | s, i⟩, rfl, rfl⟩
  · exact isEmptyElim (α := EndMark S T) (inl (inl x.1))
  · exact isEmptyElim (α := EndMark S T) (inr (inl s))
  · refine ⟨s, i, rfl, ?_⟩
    show inr (inr (z (pictureSeam b (inr (if i then s else !s))), i)) = _
    cases b <;> cases i <;> cases s <;> rfl

/-- The number of points but one with a given value. -/
theorem natCard_ne {P K : Type} [Finite P] (f : P → K) (p₀ : P) (r : K) :
    (Nat.card {c : {p // p ≠ p₀} // f c.1 = r} : ℤ) =
      Nat.card {p // f p = r} - if r = f p₀ then 1 else 0 := by
  let _ : Fintype P := Fintype.ofFinite _
  have h : Nat.card {c : {p // p ≠ p₀} // f c.1 = r} = Nat.card {p // f p = r ∧ p ≠ p₀} :=
    Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _ fun p => f p = r).trans
      (Equiv.subtypeEquivRight fun _ => and_comm))
  rw [h, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  by_cases hr : r = f p₀
  · rw [if_pos hr, show (Finset.univ.filter fun p => f p = r ∧ p ≠ p₀) =
      (Finset.univ.filter fun p => f p = r).erase p₀ by ext p; simp [and_comm],
      Finset.card_erase_of_mem (by simp [hr])]
    have : 0 < (Finset.univ.filter fun p => f p = r).card :=
      Finset.card_pos.2 ⟨p₀, by simp [hr]⟩
    omega
  · rw [if_neg hr, sub_zero]
    congr 2
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    rintro h' rfl
    exact hr h'.symm

variable (hz : z true ≠ z false)
  (hr : Y.regionOf (inr (inr (z true, b))) = Y.regionOf (inr (inr (z false, b))))

include hr in
/-- The intervals of the disc keep regions. -/
theorem regionOf_cut {p q} (h : IntervalStep (cutSeamOf Y b z) p q) :
    Y.regionOf (oldPiece Y p) = Y.regionOf (oldPiece Y q) := by
  obtain ⟨s, i, hp, hq⟩ := intervalStep_cut Y b z h
  rw [hp, hq]
  split_ifs with hi
  · subst hi
    cases s
    exacts [hr.symm, hr]
  · rfl

/-- The surface with a disc cut out that crosses two seams and the region between them. -/
def cut : DisorientedSurface S (T.disjointUnion fourMarks) where
  Seam := Y.Seam
  Region := Y.Region
  seamOf := cutSeamOf Y b z
  regionOf p := Y.regionOf (oldPiece Y p)
  regionOf_step _ _ h := regionOf_cut Y b z hr h
  euler r := Y.euler r + if r = Y.regionOf (inr (inr (z false, b))) then 1 else 0
  dots := Y.dots
  seam_ends w := by
    by_cases hw : ∃ s, z s = w
    · obtain ⟨s, rfl⟩ := hw
      have hinj : Function.Injective z := by
        rintro (_ | _) (_ | _) h
        exacts [rfl, absurd h.symm hz, absurd h hz, rfl]
      refine .inr ⟨inr (inl (inr s)), inr (inr (inr (bif b then !s else s))), rfl, rfl, ?_⟩
      rintro (m | (m | m) | (m | m))
      · exact isEmptyElim (α := EndMark S T) (inl m)
      · exact isEmptyElim (α := EndMark S T) (inr (inl m))
      · refine hinj.eq_iff.trans ?_
        simp [pictureSeam, DisorientedSmoothing.disjointUnion]
      · exact isEmptyElim (α := EndMark S T) (inr (inr m))
      · refine hinj.eq_iff.trans ?_
        cases b <;> cases s <;> cases m <;>
          simp [pictureSeam, DisorientedSmoothing.disjointUnion]
    · refine .inl ?_
      rintro (m | (m | m) | (m | m)) h
      · exact isEmptyElim (α := EndMark S T) (inl m)
      · exact isEmptyElim (α := EndMark S T) (inr (inl m))
      · exact hw ⟨_, h⟩
      · exact isEmptyElim (α := EndMark S T) (inr (inr m))
      · exact hw ⟨_, h⟩
  exists_genus r := by
    obtain ⟨g, hg⟩ := Y.exists_genus_closedSeams r
    refine ⟨g, ?_⟩
    let p₀ : BoundaryPiece S T Y.Seam := inr (inr (z false, b))
    let p₁ : BoundaryPiece S T Y.Seam := inr (inr (z true, b))
    have h₁ : p₁ ≠ p₀ := fun h => hz (congrArg Prod.fst (inr_injective (inr_injective h)))
    let κ : BoundaryPiece S T Y.Seam → {p // p ≠ p₀} := fun p =>
      if h : p = p₀ then ⟨p₁, h₁⟩ else ⟨p, h⟩
    have hκ₀ : κ p₀ = ⟨p₁, h₁⟩ := dif_pos rfl
    have hκ₁ : κ p₁ = ⟨p₁, h₁⟩ := dif_neg h₁
    rw [natCard_curves (fun _ _ h => regionOf_cut Y b z hr h) (fun p => κ (oldPiece Y p))
      (fun c => newPiece Y c.1) ?_ ?_ ?_ r]
    · simp only [oldPiece_newPiece]
      rw [natCard_ne Y.regionOf p₀ r, hg]
      ring
    · intro p q h
      obtain ⟨s, i, hp, hq⟩ := intervalStep_cut Y b z h
      rw [hp, hq]
      split_ifs with hi
      · subst hi
        cases s
        exacts [hκ₀.trans hκ₁.symm, hκ₁.trans hκ₀.symm]
      · rfl
    · intro c
      rw [oldPiece_newPiece]
      exact dif_neg c.2
    · intro p
      show EqvGen _ p (newPiece Y (κ (oldPiece Y p)).1)
      by_cases h : oldPiece Y p = p₀
      · have hp : p = newPiece Y p₀ := by rw [← h, newPiece_oldPiece]
        rw [h, hκ₀, hp]
        refine .symm _ _ (.rel _ _ (.inr ⟨(inr true, b), rfl, ?_⟩))
        cases b <;> rfl
      · rw [show κ (oldPiece Y p) = ⟨_, h⟩ from dif_neg h, newPiece_oldPiece]
        exact .refl _

/-- The cut ends of the seams meet the seams of a picture. -/
theorem seam_joined (c : Bool) (m : fourMarks.Mark) :
    (Quot.mk _ (inl (z (pictureSeam b m))) :
      Quot ((cut Y b z hz hr).SeamJoined ((picture c).insertPicture T))) =
        Quot.mk _ (inr (inr (pictureSeam c m))) :=
  Quot.sound ⟨Sum.map inr inr m, by rcases m with s | t <;> rfl, by rcases m with s | t <;> rfl⟩

/-- The regions at the cut ends of the seams meet the regions of a picture. -/
theorem region_joined (c : Bool) (m : fourMarks.Mark) (i : Bool) :
    (Quot.mk _ (inl (Y.regionOf (inr (inr (z (pictureSeam b m), i))))) :
      Quot ((cut Y b z hz hr).RegionJoined ((picture c).insertPicture T))) =
        Quot.mk _ (inr (inr (if i = c then none else some (pictureSeam c m)))) :=
  Quot.sound (.inr ⟨Sum.map inr inr m, i, by rcases m with s | t <;> rfl,
    by rcases m with s | t <;> rfl⟩)

/-- **A disc crossed by two seams glued back**: the surface in which the seams and regions that it
joins are one. -/
theorem cut_comp_picture [Fintype Y.Region] (c : Bool) {M : DisorientedSurface S T}
    (φ : Y.Seam → M.Seam) (φ' : M.Seam → Y.Seam) (κ : Y.Region → M.Region)
    (κ' : M.Region → Y.Region) (hφφ' : ∀ w, φ (φ' w) = w) (hκκ' : ∀ q, κ (κ' q) = q)
    (hφ : c = b ∨ φ (z true) = φ (z false))
    (hκ : κ (Y.regionOf (inr (inr (z true, c)))) = κ (Y.regionOf (inr (inr (z false, c)))))
    (hφcl : ∀ w, φ' (φ w) = w ∨ c ≠ b ∧ w = z false ∧ φ' (φ w) = z true)
    (hκcl : ∀ x, κ' (κ x) = x ∨ x = Y.regionOf (inr (inr (z false, c))) ∧
      κ' (κ x) = Y.regionOf (inr (inr (z true, c))))
    (hM : ∀ p, M.regionOf (Sum.map id (Sum.map id (Prod.map φ id)) p) = κ (Y.regionOf p))
    (heuler : ∀ q, M.euler q = (∑ x, if κ x = q then Y.euler x else 0) +
      (if κ (Y.regionOf (inr (inr (z true, b)))) = q then 1 else 0) -
        if κ (Y.regionOf (inr (inr (z true, c)))) = q then 1 else 0)
    (hdots : ∀ q, M.dots q = ∑ x, if κ x = q then Y.dots x else 0) :
    ((cut Y b z hz hr).comp ((picture c).insertPicture T)).IsHomeomorphic M := by
  have hT : IsEmpty T.Mark := ⟨fun m => isEmptyElim (α := EndMark S T) (inr m)⟩
  have hT' : IsEmpty T.Source := ⟨fun m => hT.false (inl m)⟩
  let _ : Fintype T.Circle := Fintype.ofFinite _
  let _ : Fintype T.Source := Fintype.ofFinite _
  let f := cut Y b z hz hr
  let g := (picture c).insertPicture T
  let _ : Fintype f.Region := (inferInstance : Fintype Y.Region)
  let _ : Fintype g.Region :=
    (inferInstance : Fintype ((T.Circle ⊕ T.Source × Bool) ⊕ Option Bool))
  let _ : Fintype ((T.disjointUnion fourMarks).Source × Bool) :=
    (inferInstance : Fintype ((T.Source ⊕ Bool) × Bool))
  let π : Option Bool → M.Region := fun o => κ (o.elim (Y.regionOf (inr (inr (z true, c))))
    fun s => Y.regionOf (inr (inr (z s, !c))))
  have hside : ∀ (m : fourMarks.Mark) i, κ (Y.regionOf (inr (inr (z (pictureSeam b m), i)))) =
      π (if i = c then none else some (pictureSeam c m)) := fun m i => by
    by_cases hi : i = c
    · subst hi
      rw [if_pos rfl]
      rcases pictureSeam b m with _ | _
      exacts [hκ.symm, rfl]
    · rw [if_neg hi, Bool.eq_not.2 hi]
      show _ = κ (Y.regionOf (inr (inr (z (pictureSeam c m), !c))))
      by_cases hb : b = c
      · rw [hb]
      · rw [← Bool.eq_not.2 hb]
        rcases pictureSeam b m with _ | _ <;> rcases pictureSeam c m with _ | _
        exacts [rfl, congrArg κ hr.symm, congrArg κ hr, rfl]
  have hjoin := seam_joined Y b z hz hr c
  have hjoinR := region_joined Y b z hz hr c
  have hφcl' : ∀ w, Quot.mk (f.SeamJoined g) (inl w) = Quot.mk _ (inl (φ' (φ w))) := fun w => by
    rcases hφcl w with h | ⟨hc, h, h'⟩
    · exact congrArg (fun y => Quot.mk _ (inl y)) h.symm
    · rw [h', h]
      have h₁ := hjoin (inl true)
      have h₂ := hjoin (inr (bif c then false else true))
      have e₁ : pictureSeam c (inr (bif c then false else true)) = true := by cases c <;> rfl
      have e₂ : pictureSeam b (inr (bif c then false else true)) = false := by
        rw [Bool.eq_not.2 (Ne.symm hc)]; cases c <;> rfl
      rw [e₁, e₂] at h₂
      exact h₂.trans h₁.symm
  have hκcl' : ∀ x, Quot.mk (f.RegionJoined g) (inl x) = Quot.mk _ (inl (κ' (κ x))) := fun x => by
    rcases hκcl x with h | ⟨h, h'⟩
    · exact congrArg (fun y => Quot.mk _ (inl y)) h.symm
    · have h₁ := hjoinR (inl true) c
      have h₂ := hjoinR (inl false) c
      rw [if_pos rfl] at h₁ h₂
      rw [h', h]
      exact h₂.trans h₁.symm
  refine comp_isHomeomorphic_of (f := f) (g := g) (M := M)
    (Sum.elim φ (Sum.elim isEmptyElim fun s => φ (z s))) (fun w => inl (φ' w))
    (Sum.elim κ (Sum.elim (Sum.elim (fun x => κ (Y.regionOf (inr (inl x)))) fun x =>
      isEmptyElim x.1) π)) (fun q => inl (κ' q)) ?_ ?_ ?_ hφφ' hκκ' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ((m | s) | (m | t))
    · exact isEmptyElim m
    · rfl
    · exact hT.elim (inr m)
    · rcases hφ with rfl | h
      · rfl
      · show φ (z (pictureSeam b (inr t))) = φ (z (pictureSeam c (inr t)))
        rcases pictureSeam b (inr t) with _ | _ <;> rcases pictureSeam c (inr t) with _ | _
        exacts [rfl, h.symm, h, rfl]
  · rintro (x | x)
    exacts [rfl, x.elim]
  · rintro ((m | s) | (m | t)) i
    exacts [isEmptyElim m, hside (inl s) i, hT.elim (inr m), hside (inr t) i]
  · rintro (w | m | s)
    exacts [hφcl' w, hT.elim m, (hjoin (inl s)).symm.trans (hφcl' (z s))]
  · rintro (x | (x | x) | (_ | s))
    · exact hκcl' x
    · exact (Quot.sound (.inl ⟨inl x, rfl, rfl⟩)).symm.trans (hκcl' _)
    · exact isEmptyElim x.1
    · have h := hjoinR (inl true) c
      rw [if_pos rfl] at h
      exact h.symm.trans (hκcl' _)
    · have h := hjoinR (inl s) (!c)
      rw [if_neg (Bool.not_ne_self c)] at h
      exact h.symm.trans (hκcl' _)
  · exact fun m => isEmptyElim (α := EndMark S T) (inl m)
  · exact fun m => isEmptyElim (α := EndMark S T) (inr m)
  · exact fun x => (hM (inl x)).symm
  · exact fun x => (hM (inr (inl x))).symm
  · exact fun w i => (hM (inr (inr (w, i)))).symm
  · rintro (m | s) i
    exacts [hT.elim m, (hside (inl s) i).symm.trans (hM (inr (inr (z s, i)))).symm]
  · intro q
    refine (heuler q).trans ?_
    have e₁ : (∑ a : Y.Region, if κ a = q then
        Y.euler a + (if a = Y.regionOf (inr (inr (z false, b))) then 1 else 0) else 0) =
        (∑ a, if κ a = q then Y.euler a else 0) +
          if κ (Y.regionOf (inr (inr (z true, b)))) = q then 1 else 0 := by
      rw [hr]
      simp only [ite_add_zero, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single (Y.regionOf (inr (inr (z false, b)))) (fun x _ hx => ?_) (by simp),
        if_pos rfl]
      rw [if_neg hx, ite_self]
    have e₂ : (∑ a : (T.Circle ⊕ T.Source × Bool) ⊕ Option Bool, if Sum.elim (Sum.elim
        (fun x => κ (Y.regionOf (inr (inl x)))) fun x => isEmptyElim x.1) π a = q then
          Sum.elim (Sum.elim (fun _ => (0 : ℤ)) fun _ => 1) (fun _ => 1) a else 0) =
        (if π none = q then 1 else 0) + ((if π (some true) = q then 1 else 0) +
          if π (some false) = q then 1 else 0) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_bool]
      refine (congrArg (· + _) (congrArg₂ (· + ·) (Finset.sum_eq_zero fun x _ => ?_)
        (Finset.sum_eq_zero fun x _ => isEmptyElim x.1))).trans (zero_add _)
      exact ite_self (0 : ℤ)
    have e₃ : (∑ x : (T.Source ⊕ Bool) × Bool, if κ (Y.regionOf (oldPiece Y (sidePiece
        (cutSeamOf Y b z) (inr (inl x.1)) x.2))) = q then (1 : ℤ) else 0) =
        2 * (if π none = q then 1 else 0) + ((if π (some true) = q then 1 else 0) +
          if π (some false) = q then 1 else 0) := by
      rw [Fintype.sum_prod_type, Fintype.sum_sum_type, Finset.sum_eq_zero
        (s := (Finset.univ : Finset T.Source)) fun x _ => isEmptyElim x, zero_add,
        Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      have h : ∀ s i, (if κ (Y.regionOf (oldPiece Y (sidePiece (cutSeamOf Y b z)
          (inr (inl (inr s))) i))) = q then (1 : ℤ) else 0) =
            if π (if i = c then none else some s) = q then 1 else 0 := fun s i =>
        congrArg (fun r => if r = q then (1 : ℤ) else 0) (hside (inl s) i)
      rw [h, h, h, h]
      cases c <;>
      · simp only [reduceCtorEq, if_true, if_false]
        ring
    refine Eq.trans ?_ (congrArg₂ (· - ·) (congrArg₂ (· + ·) e₁ e₂) e₃).symm
    show _ - (if π none = q then (1 : ℤ) else 0) = _
    ring
  · intro q
    refine (hdots q).trans (Eq.trans (add_zero _).symm (congrArg (_ + ·) ?_))
    exact (Finset.sum_eq_zero fun x _ => by
      rcases x with (x | x) | x <;> exact ite_self 0).symm

end SeamMerge

open SeamMerge

variable {S T : DisorientedSmoothing} [IsEmpty (EndMark S T)]

/-- **Two closed seams merged**: if a surface has sides of one kind of two seams on one region, a
fringe move along an arc of this region makes one seam of them, and joins the regions beyond. -/
theorem related_of_merge {Y M : DisorientedSurface S T} [Fintype Y.Region] (b : Bool)
    (z : Bool → Y.Seam) (hz : z true ≠ z false)
    (hr : Y.regionOf (inr (inr (z true, b))) = Y.regionOf (inr (inr (z false, b))))
    (φ : Y.Seam → M.Seam) (φ' : M.Seam → Y.Seam) (κ : Y.Region → M.Region)
    (κ' : M.Region → Y.Region) (hφφ' : ∀ w, φ (φ' w) = w) (hκκ' : ∀ q, κ (κ' q) = q)
    (hφ : φ (z true) = φ (z false))
    (hκ : κ (Y.regionOf (inr (inr (z true, !b)))) = κ (Y.regionOf (inr (inr (z false, !b)))))
    (hφcl : ∀ w, φ' (φ w) = w ∨ w = z false ∧ φ' (φ w) = z true)
    (hκcl : ∀ x, κ' (κ x) = x ∨ x = Y.regionOf (inr (inr (z false, !b))) ∧
      κ' (κ x) = Y.regionOf (inr (inr (z true, !b))))
    (hM : ∀ p, M.regionOf (Sum.map id (Sum.map id (Prod.map φ id)) p) = κ (Y.regionOf p))
    (heuler : ∀ q, M.euler q = (∑ x, if κ x = q then Y.euler x else 0) +
      (if κ (Y.regionOf (inr (inr (z true, b)))) = q then 1 else 0) -
        if κ (Y.regionOf (inr (inr (z true, !b)))) = q then 1 else 0)
    (hdots : ∀ q, M.dots q = ∑ x, if κ x = q then Y.dots x else 0) :
    Related (DisorientedCobordism.mk Y) (DisorientedCobordism.mk M) := by
  have h₁ : ((cut Y b z hz hr).comp ((picture b).insertPicture T)).IsHomeomorphic Y :=
    cut_comp_picture Y b z hz hr b (M := Y) id id id id (fun _ => rfl) (fun _ => rfl) (.inl rfl) hr
      (fun _ => .inl rfl) (fun _ => .inl rfl) (fun p => by rcases p with c | c | x <;> rfl)
      (fun q => by rw [sum_ite_id]; exact (add_sub_cancel_right _ _).symm)
      fun q => (sum_ite_id _ _).symm
  have h₂ : ((cut Y b z hz hr).comp ((picture !b).insertPicture T)).IsHomeomorphic M :=
    cut_comp_picture Y b z hz hr (!b) φ φ' κ κ' hφφ' hκκ' (.inr hφ) hκ
      (fun w => (hφcl w).imp_right fun h => ⟨Bool.not_ne_self b, h⟩) hκcl hM heuler hdots
  cases b
  exacts [(Pair.turn.related h₂ h₁).symm, Pair.turn.related h₁ h₂]

end FurtherTheory.Fringe
