/-
Usefulness on a sphere of the boundary.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Components
import Canon.Lemmas.NormalSurfaces.Knottedness.SphereSide
import Canon.Lemmas.NormalSurfaces.Knottedness.SubPattern
import Canon.Lemmas.NormalSurfaces.Knottedness.EndTest
import Canon.Lemmas.NormalSurfaces.Knottedness.GoodStage

/-!
# Usefulness on a sphere of the boundary

A curve on a sphere of the boundary of a good stage bounds a disc pushed into the complex: one of
the two sides pushed in, or the part of it with the boundary. So in a useful complex one of the two
sides of a division of the sphere cutting the pattern at most three times is trivial.

## Main results

* `PatternedComplex.IsGoodStage.exists_trivialSide`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

variable (C : PatternedComplex)

/-- The pattern on the vertices of the colour `true` on a sphere makes no circle and branches at
most once. -/
structure IsTrivialOn (φ₀ : C.BoundaryFlag) (s : Fin C.size → Bool) : Prop where
  /-- Edges of the pattern within the colour make no circle. -/
  no_circle : ∀ A : Set (Fin C.size),
    (∀ d ∈ A, C.OnSphere φ₀ d ∧ C.IsLineDart d ∧ s d = true ∧ s (C.next d) = true ∧
      C.boundaryMate d ∈ A) →
    (∀ d ∈ A, Even (Nat.card {e // e ∈ A ∧ C.vertexSetoid d e})) → A = ∅
  /-- At most one vertex of the colour branches. -/
  branch_unique : ∀ d e, C.OnSphere φ₀ d → C.IsLineDart d → s d = true →
    C.OnSphere φ₀ e → C.IsLineDart e → s e = true →
    3 ≤ Nat.card {x // C.IsLineDart x ∧ C.vertexSetoid d x} →
    3 ≤ Nat.card {x // C.IsLineDart x ∧ C.vertexSetoid e x} → C.vertexSetoid d e

variable {C} {φ₀ : C.BoundaryFlag}

/-- Joining along edges is monotone in the colouring. -/
theorem sideJoin_mono {t t' : Fin C.size → Bool}
    (h : ∀ d, C.OnSphere φ₀ d → t d = t (C.next d) → t' d = t' (C.next d)) :
    C.sideJoin φ₀ t ≤ C.sideJoin φ₀ t' := fun _ _ e =>
  Relation.EqvGen.mono
    (fun a _ hab => Or.imp id (fun hab => ⟨hab.1, h a hab.1 hab.2.1, hab.2.2⟩) hab) _ _ e

open Classical in
/-- The boundary of the pushed side has one point on the edges that leave the side. -/
theorem markCount_side_eq {t t' : Fin C.size → Bool}
    (ht'eq : ∀ d, C.OnSphere φ₀ d → t' d = t d)
    (ht'K : ∀ d, t' d = true → C.kind d ≠ .glued → C.OnSphere φ₀ d) {d : Fin C.size}
    (hd : C.kind d = .lake) :
    markCount (C.SideTail t') (C.SideHead t') d =
      if C.OnSphere φ₀ d ∧ t d ≠ t (C.next d) then 1 else 0 := by
  classical
  have hk : C.kind d ≠ .glued := by rw [hd]; decide
  by_cases hK : C.OnSphere φ₀ d
  · have hon : C.IsOnBoundary d := ⟨d, hk, Setoid.refl' _ _⟩
    simp only [markCount, SideTail, SideHead, SideBand, hon, hK, ht'eq d hK,
      ht'eq _ (onSphere_next_iff.2 hK), true_and, and_true]
    cases t d <;> cases t (C.next d) <;> simp
  · have h1 : t' d = false := Bool.eq_false_iff.2 fun e => hK (ht'K d e hk)
    have h2 : t' (C.next d) = false := Bool.eq_false_iff.2 fun e =>
      hK (onSphere_next_iff.1 (ht'K _ e ((kind_next_ne_iff d).2 hk)))
    rw [if_neg (fun h => hK h.1), markCount_eq_zero]
    · exact fun h => Bool.false_ne_true (h1.symm.trans h.1)
    · exact fun h => Bool.false_ne_true (h2.symm.trans h.1)

/-- A side of a division of a sphere is a side of vertices with a band potential. -/
theorem exists_sphereSide (hC : C.IsGoodStage) (h₀ : C.kind φ₀.1.1 = .lake)
    (hS : C.IsSphereAt φ₀) {t : Fin C.size → Bool}
    (ht : ∀ d e, C.vertexSetoid d e → t d = t e)
    (hjoin : ∀ d e, C.OnSphere φ₀ d → C.OnSphere φ₀ e → t d = t e → C.sideJoin φ₀ t d e) :
    ∃ t' : Fin C.size → Bool, C.IsVertexSide t' ∧ C.HasBandPotential t' ∧
      (∀ d, C.OnSphere φ₀ d → t' d = t d) ∧
      ∀ d, t' d = true → C.kind d ≠ .glued → C.OnSphere φ₀ d := by
  classical
  let t' : Fin C.size → Bool := fun d =>
    t d && decide (∃ e, C.OnSphere φ₀ e ∧ C.vertexSetoid d e)
  have ht'eq : ∀ d, C.OnSphere φ₀ d → t' d = t d := fun d hd => by
    have : ∃ e, C.OnSphere φ₀ e ∧ C.vertexSetoid d e := ⟨d, hd, Setoid.refl' _ _⟩
    simp [t', this]
  have hlake : ∀ d, C.OnSphere φ₀ d → C.kind d = .lake := fun d hd => hd.kind hC.separateCaps h₀
  have ht'K : ∀ d, t' d = true → C.kind d ≠ .glued → C.OnSphere φ₀ d := fun d hd hk => by
    simp only [t', Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨e, he, hde⟩ := hd.2
    exact he.of_vertexSetoid hC.regular hk (Setoid.symm' _ hde)
  have hside : C.IsVertexSide t' := by
    refine ⟨fun d e h => ?_, fun d hd => ?_⟩
    · simp only [t', ht d e h]
      refine congrArg (t e && ·)
        (decide_eq_decide.2 ⟨fun ⟨x, hx, hdx⟩ => ?_, fun ⟨x, hx, hex⟩ => ?_⟩)
      · exact ⟨x, hx, Setoid.trans' _ (Setoid.symm' _ h) hdx⟩
      · exact ⟨x, hx, Setoid.trans' _ h hex⟩
    · refine Bool.eq_false_iff.2 fun e => ?_
      have := hlake d (ht'K d e (by rw [hd]; decide))
      rw [hd] at this
      cases this
  have hband : C.HasBandPotential t' := by
    refine hasBandPotential_of_sphere hside hC.separateCaps hC.regular h₀ hS ht'K
      fun d e hd he htd hte => sideJoin_mono (t := t) ?_
        (hjoin d e hd he (by rw [← ht'eq d hd, ← ht'eq e he, htd, hte]))
    exact fun x hx e => by rw [ht'eq x hx, ht'eq _ (onSphere_next_iff.2 hx), e]
  exact ⟨t', hside, hband, ht'eq, ht'K⟩

namespace Pattern

variable {R : C.Pattern} {col : Place R.count → Bool}

/-- At a corner the first colours of two edges agree. -/
theorem IsColouring.apply_next_zero (h : R.IsColouring col) {d : Fin C.size}
    (hd : C.kind d = .lake) : col ⟨C.next d, 0⟩ = col ⟨C.boundaryMate d, 0⟩ := by
  refine (h.corner d hd).trans (h.segment _ _ ?_)
  refine Setoid.trans' _ (R.gapSetoid_boundaryMate (by rw [hd]; decide) (Fin.last _)) ?_
  rw [show (⟨C.boundaryMate d, ⟨R.count d - (Fin.last (R.count d)).1, _⟩⟩ : Place R.count) =
    ⟨C.boundaryMate d, 0⟩ from Place.ext_val rfl (by simp)]

/-- Along an edge with at most one point the first colour turns at the point. -/
theorem IsColouring.apply_next_zero_of_count_le (h : R.IsColouring col) {d : Fin C.size}
    (hd : C.kind d = .lake) (hle : R.count d ≤ 1) :
    col ⟨C.next d, 0⟩ = (col ⟨d, 0⟩ ^^ decide (R.count d = 1)) := by
  rw [h.corner d hd]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with e | e
  · rw [show (⟨d, Fin.last _⟩ : Place R.count) = ⟨d, 0⟩ from Place.ext_val rfl (by simp [e])]
    simp [e]
  · let p : Point R.count := ⟨d, ⟨0, by omega⟩⟩
    rw [show (⟨d, Fin.last _⟩ : Place R.count) = p.place from
        Place.ext_val rfl (by simp [Point.place, p, e]),
      h.point p hd,
      show R.gapBefore p = ⟨d, 0⟩ from Place.ext_val rfl (by simp [Pattern.gapBefore, p])]
    simp [e]

end Pattern

/-- The parity of the points on a sphere is that of a function of the vertices. -/
theorem exists_sphereParity (hC : C.IsGoodStage) (h₀ : C.kind φ₀.1.1 = .lake)
    (hS : C.IsSphereAt φ₀) (R : C.Pattern) (hleR : ∀ d, C.OnSphere φ₀ d → R.count d ≤ 1) :
    ∃ a : Fin C.size → ZMod 2, (∀ x y, C.vertexSetoid x y → a x = a y) ∧
      ∀ d, C.OnSphere φ₀ d → (R.count d = 1 ↔ a d ≠ a (C.next d)) := by
  classical
  let W : Fin C.size → ZMod 2 := fun d => if C.kind d = .lake then (R.count d : ZMod 2) else 0
  have hWmate : ∀ d, W (C.boundaryMate d) = W d := fun d => by
    simp only [W, R.count_boundaryMate]
    by_cases hd : C.kind d = .lake
    · rw [if_pos hd, if_pos (hC.separateCaps d hd)]
    · refine (if_neg fun e => hd ?_).trans (if_neg hd).symm
      have := hC.separateCaps _ e
      rwa [boundaryMate_boundaryMate] at this
  have hWrim : ∀ d, ∑ e ∈ C.regionDarts d, W e = 0 := fun d => by
    by_cases hd : C.kind d = .lake
    swap
    · exact Finset.sum_eq_zero fun e he => if_neg
        fun h => hd ((C.kind_eq_of_sameRegion (mem_regionDarts.1 he)).symm.trans h)
    have hsum : ∑ e ∈ C.regionDarts d, W e =
        ∑ _p ∈ Finset.univ.filter (fun p : Point R.count => C.SameRegion d p.1), (1 : ZMod 2) := by
      have hset : Finset.univ.filter (fun p : Point R.count => C.SameRegion d p.1) =
          (C.regionDarts d).sigma fun e => (Finset.univ : Finset (Fin (R.count e))) := by
        ext p
        simp
      rw [hset, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
      exact if_pos ((C.kind_eq_of_sameRegion (mem_regionDarts.1 he)).trans hd)
    rw [hsum]
    refine Finset.sum_involution (fun p _ => R.arc p) (fun _ _ => rfl) (fun p _ _ => R.arc_ne p)
      (fun p hp => ?_) fun p _ => R.arc_arc p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.trans (R.sameRegion_arc p)
  obtain ⟨a, ha, haW⟩ := exists_vertexPotential hC.regular hS hWmate hWrim
  refine ⟨a, ha, fun d hd => ?_⟩
  have := haW d hd
  simp only [W, if_pos (hd.kind hC.separateCaps h₀)] at this
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hleR d hd) with h | h <;> rw [h] at this ⊢
  · simp only [zero_ne_one, false_iff, ne_eq, not_not]
    exact CharTwo.add_eq_zero.1 this.symm
  · simp only [Nat.cast_one] at this
    simp only [true_iff]
    intro e
    rw [e, CharTwo.add_self_eq_zero] at this
    exact one_ne_zero this

/-- A function of the vertices that is constant on both sides of a division and turns somewhere
turns exactly where the division does. -/
theorem turns_iff {t : Fin C.size → Bool} {a : Fin C.size → ZMod 2}
    (ha : ∀ x y, C.vertexSetoid x y → a x = a y)
    (hat : ∀ x, C.OnSphere φ₀ x → t x = t (C.next x) → a x = a (C.next x))
    (hjoin : ∀ d e, C.OnSphere φ₀ d → C.OnSphere φ₀ e → t d = t e → C.sideJoin φ₀ t d e)
    {d₀ : Fin C.size} (hd₀ : C.OnSphere φ₀ d₀) (hne : t d₀ ≠ t (C.next d₀))
    (hd₀a : a d₀ ≠ a (C.next d₀)) {d : Fin C.size} (hd : C.OnSphere φ₀ d) :
    a d ≠ a (C.next d) ↔ t d ≠ t (C.next d) := by
  have hajoin : ∀ d e, C.sideJoin φ₀ t d e → a d = a e := by
    intro d e h
    induction h with
    | rel x y hxy =>
      rcases hxy with hv | ⟨hx, htx, rfl⟩
      · exact ha x y hv
      · exact hat x hx htx
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  refine ⟨fun h e => h (hajoin _ _ (hjoin d _ hd (onSphere_next_iff.2 hd) e)), fun h => ?_⟩
  by_cases e : t d = t d₀
  · have e' : t (C.next d) = t (C.next d₀) := by
      revert e h hne
      cases t d <;> cases t (C.next d) <;> cases t d₀ <;> cases t (C.next d₀) <;> simp
    rw [hajoin _ _ (hjoin d d₀ hd hd₀ e),
      hajoin _ _ (hjoin _ _ (onSphere_next_iff.2 hd) (onSphere_next_iff.2 hd₀) e')]
    exact hd₀a
  · have e₁ : t d = t (C.next d₀) := by
      revert e h hne
      cases t d <;> cases t (C.next d) <;> cases t d₀ <;> cases t (C.next d₀) <;> simp
    have e₂ : t (C.next d) = t d₀ := by
      revert e h hne
      cases t d <;> cases t (C.next d) <;> cases t d₀ <;> cases t (C.next d₀) <;> simp
    rw [hajoin _ _ (hjoin d _ hd (onSphere_next_iff.2 hd₀) e₁),
      hajoin _ _ (hjoin _ d₀ (onSphere_next_iff.2 hd) hd₀ e₂)]
    exact hd₀a.symm

/-- A colour of the tails that turns where a division does is the division or its opposite. -/
theorem exists_eq_xor_side (hC : C.IsGoodStage) (h₀ : C.kind φ₀.1.1 = .lake)
    {t v : Fin C.size → Bool} (ht : ∀ d e, C.vertexSetoid d e → t d = t e)
    (hvnext : ∀ d, C.kind d = .lake → v (C.next d) = v (C.boundaryMate d))
    (hvstep : ∀ d, C.OnSphere φ₀ d → v (C.next d) = (v d ^^ (t d ^^ t (C.next d)))) :
    ∃ c, ∀ d, C.OnSphere φ₀ d → v d = (t d ^^ c) := by
  classical
  have hlake : ∀ d, C.OnSphere φ₀ d → C.kind d = .lake := fun d hd => hd.kind hC.separateCaps h₀
  let V : C.BoundaryFlag → Bool := fun φ => v (C.tailDart φ) ^^ t (C.tailDart φ)
  let T : Setoid C.BoundaryFlag := Setoid.ker fun φ =>
    (flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ φ,
      if flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ φ then V φ else false)
  have hflag : flagSetoid C.endPerm C.cornerPerm C.matePerm ≤ T := by
    refine flagSetoid_le (fun φ => ?_) (fun φ => ?_) fun φ => ?_ <;> show (_, _) = (_, _)
    · have h1 : flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ (C.endPerm φ) ↔
          flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ φ :=
        FlagMove.apply_mem_class_iff (flagSetoid_apply₀ _ _ _) φ₀ φ
      simp only [h1]
      split
      · next hφ =>
        have hK := onSphere_of_flag hφ
        have hs := hvstep _ hK
        obtain ⟨⟨d, hd⟩, _ | _⟩ := φ <;>
          simp only [V, tailDart, endPerm_apply, Bool.not_false, Bool.not_true, if_true,
            Bool.false_eq_true, if_false, hs] <;>
          cases v d <;> cases t d <;> cases t (C.next d) <;> rfl
      · rfl
    · have h1 : flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ (C.cornerPerm φ) ↔
          flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ φ :=
        FlagMove.apply_mem_class_iff (flagSetoid_apply₁ _ _ _) φ₀ φ
      simp only [h1, V, tailDart_cornerPerm]
    · have h1 : flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ (C.matePerm φ) ↔
          flagSetoid C.endPerm C.cornerPerm C.matePerm φ₀ φ :=
        FlagMove.apply_mem_class_iff (flagSetoid_apply₂ _ _ _) φ₀ φ
      simp only [h1]
      split
      · next hφ =>
        have hK := onSphere_of_flag hφ
        have htt : t (C.tailDart (C.matePerm φ)) = t (C.tailDart φ) :=
          (ht _ _ (vertexSetoid_tailDart (circleSetoid_right _ _ φ))).symm
        simp only [V, htt]
        suffices hv : v (C.tailDart (C.matePerm φ)) = v (C.tailDart φ) by rw [hv]
        obtain ⟨⟨d, hd⟩, _ | _⟩ := φ
        · have := hvnext (C.boundaryMate d) (hlake _ (onSphere_boundaryMate_iff.2 hK))
          rw [boundaryMate_boundaryMate] at this
          exact this
        · exact (hvnext d (hlake d hK)).symm
      · rfl
  refine ⟨V φ₀, fun d hd => ?_⟩
  have hT := congrArg Prod.snd (hflag hd.2)
  simp only [if_pos (Setoid.refl' (flagSetoid C.endPerm C.cornerPerm C.matePerm) φ₀),
    if_pos hd.2] at hT
  rw [hT]
  show v d = (t d ^^ (v d ^^ t d))
  cases v d <;> cases t d <;> rfl

/-- A trivial side of a pattern with at most one point on each edge of a sphere, marking one side
of a division there, gives a trivial side of the division. -/
theorem isTrivialOn_of_isTrivialSide (hC : C.IsGoodStage) {R : C.Pattern}
    {col : Place R.count → Bool} (hcol : R.IsTrivialSide col) {s : Fin C.size → Bool}
    (hsv : ∀ d e, C.vertexSetoid d e → s d = s e)
    (hs : ∀ d, C.OnSphere φ₀ d → col ⟨d, 0⟩ = s d)
    (hs0 : ∀ d, C.OnSphere φ₀ d → s d = true → s (C.next d) = true → R.count d = 0) :
    C.IsTrivialOn φ₀ s := by
  refine ⟨fun A hA heven => hcol.no_circle A (fun d hd => ?_) heven,
    fun d e hd hdl hsd he hel hse h3d h3e => ?_⟩
  · obtain ⟨hK, hl, hsd, hsn, hm⟩ := hA d hd
    have hzero := hs0
    refine ⟨⟨hl.1, hl.2, (hs d hK).trans hsd⟩, hzero d hK hsd hsn,
      C.boundaryMate d, hm, boundaryMate_ne hK.1, ?_⟩
    refine Setoid.trans' _ (R.gapSetoid_boundaryMate hK.1 (0 : Fin (R.count d + 1))) ?_
    rw [show (⟨C.boundaryMate d, ⟨R.count d - (0 : Fin (R.count d + 1)).1, _⟩⟩ : Place R.count) =
      ⟨C.boundaryMate d, 0⟩ from Place.ext_val rfl (by simp [hzero d hK hsd hsn])]
  · have hbr : ∀ x, C.OnSphere φ₀ x → C.IsLineDart x → s x = true →
        3 ≤ Nat.card {y // C.IsLineDart y ∧ C.vertexSetoid x y} → R.IsBranch col x := by
      intro x hx hxl hsx h3
      refine ⟨⟨hxl.1, hxl.2, (hs x hx).trans hsx⟩, h3.trans_eq (Nat.card_congr
        (Equiv.subtypeEquivRight fun y => ?_))⟩
      refine ⟨fun ⟨hy, hxy⟩ => ⟨⟨hy.1, hy.2, ?_⟩, hxy⟩, fun ⟨hy, hxy⟩ => ⟨⟨hy.1, hy.2.1⟩, hxy⟩⟩
      have hK : C.OnSphere φ₀ y := hx.of_vertexSetoid hC.regular (by rw [hy.2]; decide) hxy
      rw [hs y hK, ← hsv x y hxy, hsx]
    exact hcol.branch_unique d e (hbr d hd hdl hsd h3d) (hbr e he hel hse h3e)

namespace IsGoodStage

variable (hC : C.IsGoodStage)
include hC

/-- **A division of a sphere that cuts the pattern at most three times has a trivial side.** -/
theorem exists_trivialSide (h₀ : C.kind φ₀.1.1 = .lake) (hS : C.IsSphereAt φ₀)
    {t : Fin C.size → Bool} (ht : ∀ d e, C.vertexSetoid d e → t d = t e)
    (hjoin : ∀ d e, C.OnSphere φ₀ d → C.OnSphere φ₀ e → t d = t e → C.sideJoin φ₀ t d e)
    {d₀ : Fin C.size} (hd₀ : C.OnSphere φ₀ d₀) (hne : t d₀ ≠ t (C.next d₀))
    (hcut : Nat.card {d // C.IsLineDart d ∧ C.OnSphere φ₀ d ∧ t d ≠ t (C.next d)} ≤ 6) :
    C.IsTrivialOn φ₀ t ∨ C.IsTrivialOn φ₀ (fun d => !t d) := by
  classical
  obtain ⟨t', hside, hband, ht'eq, ht'K⟩ := exists_sphereSide hC h₀ hS ht hjoin
  have hlake : ∀ d, C.OnSphere φ₀ d → C.kind d = .lake := fun d hd => hd.kind hC.separateCaps h₀
  let Q := sidePattern hside
  have hQ : Q.IsExact := hside.isExact_sidePattern hC.discLinks hband
  have hcountQ : ∀ d, C.kind d = .lake →
      Q.count d = if C.OnSphere φ₀ d ∧ t d ≠ t (C.next d) then 1 else 0 := fun d hd =>
    markCount_side_eq ht'eq ht'K hd
  have hc₀ : 0 < Q.count d₀ := by
    rw [hcountQ d₀ (hlake d₀ hd₀), if_pos ⟨hd₀, hne⟩]
    omega
  let p₀ : Point Q.count := ⟨d₀, ⟨0, hc₀⟩⟩
  let keep : Point Q.count → Prop :=
    Relation.EqvGen (fun x y => y = Q.arc x ∨ y = Q.flipPoint x ∨ y = Q.gluePoint x) p₀
  let hpart := Q.isPartition_component p₀
  let R := Pattern.part hpart
  obtain ⟨q₀, hq₀⟩ := Pattern.exists_oldPoint keep (p := p₀) (.refl _)
  have hq₀d : q₀.1 = d₀ := congrArg (fun p : Point Q.count => p.1) hq₀
  have hdisc : R.IsDisc := (hQ.part hpart).isDisc (Q.isConnected_component p₀)
    ⟨q₀, by rw [hq₀d]; exact hlake d₀ hd₀⟩
  have hcountR : ∀ d, C.kind d = .lake → R.count d ≤ Q.count d := fun d _ => by
    show (Pattern.keptNumbers keep d).card ≤ Q.count d
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hcross : R.crossings ≤ 3 := by
    have h2 := R.two_mul_crossings
    have hle : ∑ d with C.mark d ∧ C.kind d = .lake, R.count d ≤ 6 := by
      refine le_trans (Finset.sum_le_sum fun d hd =>
        (hcountR d (Finset.mem_filter.1 hd).2.2).trans_eq
          (hcountQ d (Finset.mem_filter.1 hd).2.2)) ?_
      rw [Finset.sum_boole, Nat.cast_id, Finset.filter_filter]
      refine le_trans (le_of_eq ?_) hcut
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine congrArg Finset.card (Finset.filter_congr fun d _ => ?_)
      simp only [IsLineDart, and_assoc]
    omega
  obtain ⟨col, hcol⟩ := hC.useful R hdisc hcross
  have hleR : ∀ d, C.OnSphere φ₀ d → R.count d ≤ 1 := fun d hd => by
    refine ((hcountR d (hlake d hd)).trans_eq (hcountQ d (hlake d hd))).trans ?_
    split <;> omega
  obtain ⟨a, ha, hastep⟩ := exists_sphereParity hC h₀ hS R hleR
  have hat : ∀ x, C.OnSphere φ₀ x → t x = t (C.next x) → a x = a (C.next x) := fun x hx htx => by
    by_contra hne'
    have h1 := ((hastep x hx).2 hne').symm.le.trans
      ((hcountR x (hlake x hx)).trans_eq (hcountQ x (hlake x hx)))
    simp [htx] at h1
  have hd₀a : a d₀ ≠ a (C.next d₀) := by
    refine (hastep d₀ hd₀).1 (le_antisymm (hleR d₀ hd₀) ?_)
    have h2 : 0 < R.count q₀.1 := Fin.pos q₀.2
    rw [hq₀d] at h2
    exact h2
  have hiff : ∀ d, C.OnSphere φ₀ d → (R.count d = 1 ↔ t d ≠ t (C.next d)) := fun d hd =>
    (hastep d hd).trans (turns_iff ha hat hjoin hd₀ hne hd₀a hd)
  obtain ⟨c, hc⟩ := exists_eq_xor_side (v := fun d => col ⟨d, 0⟩) hC h₀ ht
    (fun d hd => hcol.isColouring.apply_next_zero hd) fun d hd => by
      show col ⟨C.next d, 0⟩ = _
      rw [hcol.isColouring.apply_next_zero_of_count_le (hlake d hd) (hleR d hd)]
      simp only [hiff d hd]
      cases t d <;> cases t (C.next d) <;> rfl
  have hzero : ∀ d, C.OnSphere φ₀ d → t d = t (C.next d) → R.count d = 0 := fun d hd e => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hleR d hd) with h | h
    exacts [h, absurd e ((hiff d hd).1 h)]
  cases c
  · exact Or.inl (isTrivialOn_of_isTrivialSide hC hcol ht
      (fun d hd => (hc d hd).trans (Bool.xor_false _)) fun d hd h₁ h₂ =>
        hzero d hd (h₁.trans h₂.symm))
  · exact Or.inr (isTrivialOn_of_isTrivialSide hC hcol (fun d e h => congrArg not (ht d e h))
      (fun d hd => (hc d hd).trans (Bool.xor_true _)) fun d hd h₁ h₂ =>
        hzero d hd (Bool.not_inj (h₁.trans h₂.symm)))

end IsGoodStage

end NormalSurfaces.Knottedness.PatternedComplex
