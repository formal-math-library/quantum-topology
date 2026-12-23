import Canon.Other.Proofs.Lemmas.Knot.Flyping.Connected
import Mathlib.GroupTheory.Perm.Finite

/-!
# The space of weights of both spheres with their potentials

Weights of the curves of both spheres together with their potentials form a linear space, as
large at least as the curves and two constants. When the weights agree along the chords in black
faces and the potentials agree on the black gaps, the discrepancy of the two weights at a face
item is passed on along the arcs in the white surface, so it vanishes at every endpoint.

## Main definitions

* `Canon.Flyping.State.potentialSpace`

## Main results

* `Canon.Flyping.State.curves_add_two_le_finrank`
* `Canon.Flyping.State.IsMatched.eq_at_endpoint`
-/

namespace Canon.Flyping

open Module

variable {C : Type*} {F : Frame C}

namespace Marks

variable {S : Marks F}

/-- A link of the upper sphere joins two of its points. -/
theorem TopLink.exists_inl {a b : S.Point} (h : S.TopLink a b) :
    ∃ a' b', a = .inl a' ∧ b = .inl b' := by
  rcases h with ⟨l, hl⟩ | ⟨c, hc⟩
  · refine ⟨_, _, rfl, S.listPoint_eq_endpoint l.1 ⟨l.2 + 1, hl⟩
      ⟨l.2 + 1 - (if S.band l.1.1 then 1 else 0), ?_⟩ ?_⟩
    · simp only [listLength] at hl; split_ifs at hl ⊢ <;> omega
    · simp only; split_ifs <;> omega
  · have hp : ∀ d, ∃ a', S.firstPoint (c, d) = .inl a' := by
      intro d
      by_cases h0 : S.listLength (c, d) = 0
      · exact ⟨_, dif_pos h0⟩
      · refine ⟨_, (dif_neg h0).trans (S.listPoint_eq_endpoint (c, d) _ ⟨0, ?_⟩ (by simp [hc]))⟩
        rw [S.listLength_open (e := (c, d)) hc] at h0
        omega
    obtain ⟨a', ha⟩ := hp false
    obtain ⟨b', hb⟩ := hp true
    exact ⟨a', b', ha, hb⟩

end Marks

namespace State

variable {S : State F}

/-- A step of the upper sphere joins two of its points. -/
theorem exists_inl_of_topStep {a b : S.Point} (h : S.TopStep a b) :
    ∃ a' b', a = .inl a' ∧ b = .inl b' := by
  rcases h with ⟨p, rfl, rfl⟩ | h | ⟨p, rfl, rfl⟩
  exacts [⟨_, _, rfl, rfl⟩, h.exists_inl, ⟨_, _, rfl, rfl⟩]

/-- The first point of an edge lies on or next to the link. -/
theorem isBoundaryPoint_firstPoint (e : C × Bool) : S.IsBoundaryPoint (S.firstPoint e) := by
  by_cases h0 : S.listLength e = 0
  · rw [Marks.firstPoint, dif_pos h0]
    trivial
  · rw [Marks.firstPoint, dif_neg h0]
    simp only [Marks.listPoint]
    split_ifs <;> trivial

variable {R : Type*} [CommRing R] {ε : S.Gap → R}

section Linear

variable {x x' : S.TopPoint → R} {y y' : S.Point → R} {h h' : S.Gap → R}

/-- The black potential is linear. -/
theorem bottomHole_add (g : S.Gap) :
    S.bottomHole (S.bandJump ε (y + y')) (h + h') g =
      S.bottomHole (S.bandJump ε y) h g + S.bottomHole (S.bandJump ε y') h' g := by
  rcases g with ⟨k, i⟩ | ⟨e, i⟩ | ⟨e, i⟩ <;> simp [Marks.bottomHole, bandJump]
  split_ifs <;> ring

/-- The black potential is homogeneous. -/
theorem bottomHole_smul (a : R) (g : S.Gap) :
    S.bottomHole (S.bandJump ε (a • y)) (a • h) g = a * S.bottomHole (S.bandJump ε y) h g := by
  rcases g with ⟨k, i⟩ | ⟨e, i⟩ | ⟨e, i⟩ <;> simp [Marks.bottomHole, bandJump]
  split_ifs <;> ring

/-- Potentials of the upper sphere add. -/
theorem IsTopPotential.add (hh : S.IsTopPotential ε x h) (hh' : S.IsTopPotential ε x' h') :
    S.IsTopPotential ε (x + x') (h + h') where
  step a b hab := by simp only [Pi.add_apply, hh.step a b hab, hh'.step a b hab]
  faceSeam g g' hg := by simp only [Pi.add_apply, hh.faceSeam g g' hg, hh'.faceSeam g g' hg]
  holeSeam g g' hg := by simp only [Pi.add_apply, hh.holeSeam g g' hg, hh'.holeSeam g g' hg]
  glue g g' hg := by simp only [Pi.add_apply, hh.glue g g' hg, hh'.glue g g' hg]
  face p := by simp only [Pi.add_apply, hh.face p, hh'.face p]; ring
  hole p := by simp only [Pi.add_apply, hh.hole p, hh'.hole p]; ring

/-- Potentials of the upper sphere scale. -/
theorem IsTopPotential.smul (a : R) (hh : S.IsTopPotential ε x h) :
    S.IsTopPotential ε (a • x) (a • h) where
  step b c hbc := by simp only [Pi.smul_apply, hh.step b c hbc]
  faceSeam g g' hg := by simp only [Pi.smul_apply, hh.faceSeam g g' hg]
  holeSeam g g' hg := by simp only [Pi.smul_apply, hh.holeSeam g g' hg]
  glue g g' hg := by simp only [Pi.smul_apply, hh.glue g g' hg]
  face p := by simp only [Pi.smul_apply, smul_eq_mul, hh.face p]; ring
  hole p := by simp only [Pi.smul_apply, smul_eq_mul, hh.hole p]; ring

/-- Potentials of the lower sphere add. -/
theorem IsBottomPotential.add (hh : S.IsBottomPotential ε y h)
    (hh' : S.IsBottomPotential ε y' h') : S.IsBottomPotential ε (y + y') (h + h') where
  step a b hab := by simp only [Pi.add_apply, hh.step a b hab, hh'.step a b hab]
  faceSeam g g' hg := by simp only [Pi.add_apply, hh.faceSeam g g' hg, hh'.faceSeam g g' hg]
  holeSeam g g' hg := by rw [bottomHole_add, bottomHole_add, hh.holeSeam g g' hg,
    hh'.holeSeam g g' hg]
  glue e j i hi := by simp only [Pi.add_apply, hh.glue e j i hi, hh'.glue e j i hi]
  face p := by simp only [Pi.add_apply, hh.face p, hh'.face p]; ring
  hole p := by
    rw [bottomHole_add, bottomHole_add, hh.hole p, hh'.hole p, Pi.add_apply]
    ring

/-- Potentials of the lower sphere scale. -/
theorem IsBottomPotential.smul (a : R) (hh : S.IsBottomPotential ε y h) :
    S.IsBottomPotential ε (a • y) (a • h) where
  step b c hbc := by simp only [Pi.smul_apply, hh.step b c hbc]
  faceSeam g g' hg := by simp only [Pi.smul_apply, hh.faceSeam g g' hg]
  holeSeam g g' hg := by rw [bottomHole_smul, bottomHole_smul, hh.holeSeam g g' hg]
  glue e j i hi := by simp only [Pi.smul_apply, hh.glue e j i hi]
  face p := by simp only [Pi.smul_apply, smul_eq_mul, hh.face p]; ring
  hole p := by rw [bottomHole_smul, bottomHole_smul, hh.hole p, Pi.smul_apply, smul_eq_mul]; ring

/-- Constants are potentials of the upper sphere without weights. -/
theorem isTopPotential_const (a : R) : S.IsTopPotential ε 0 (Function.const _ a) where
  step _ _ _ := rfl
  faceSeam _ _ _ := rfl
  holeSeam _ _ _ := rfl
  glue _ _ _ := rfl
  face _ := by simp
  hole _ := by simp

/-- Constants are potentials of the lower sphere without weights. -/
theorem isBottomPotential_const (a : R) : S.IsBottomPotential ε 0 (Function.const _ a) := by
  have h : ∀ g, S.bottomHole (S.bandJump ε 0) (Function.const _ a) g = a := fun g => by
    rcases g with ⟨k, i⟩ | ⟨e, i⟩ | ⟨e, i⟩ <;> simp [Marks.bottomHole, bandJump]
  exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun g g' _ => by rw [h, h], fun _ _ _ _ => rfl,
    fun _ => by simp, fun p => by rw [h, h]; simp⟩

end Linear

variable (S ε) in
/-- The weights of the curves of both spheres with potentials of them. -/
def potentialSpace :
    Submodule R ((S.TopPoint → R) × (S.Point → R) × (S.Gap → R) × (S.Gap → R)) where
  carrier := {q | S.IsTopPotential ε q.1 q.2.2.1 ∧ S.IsBottomPotential ε q.2.1 q.2.2.2}
  zero_mem' := ⟨isTopPotential_const 0, isBottomPotential_const 0⟩
  add_mem' hq hq' := ⟨hq.1.add hq'.1, hq.2.add hq'.2⟩
  smul_mem' a _ hq := ⟨hq.1.smul a, hq.2.smul a⟩

/-- The curves of both spheres and two constants give independent weights with potentials. -/
theorem curves_add_two_le_finrank [Fintype C] {K : Type*} [Field K] {ε : S.Gap → K}
    (hF : F.IsSpherical) (hε : S.IsSign ε) :
    S.numTop + S.numBottom + 2 ≤ finrank K (S.potentialSpace ε) := by
  classical
  let rT : S.TopPoint → S.TopPoint → Prop := fun a b => S.TopStep (.inl a) (.inl b)
  let Q := Quotient (Relation.EqvGen.setoid rT)
  let Q' := Quotient (Relation.EqvGen.setoid S.BottomStep)
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite Q'
  let π : S.potentialSpace ε →ₗ[K] (Q → K) × (Q' → K) :=
    ((LinearMap.funLeft K K (Quotient.out : Q → S.TopPoint)).comp (LinearMap.fst K _ _)).prod
      ((LinearMap.funLeft K K (Quotient.out : Q' → S.Point)).comp
        ((LinearMap.fst K _ _).comp (LinearMap.snd K _ _))) ∘ₗ (S.potentialSpace ε).subtype
  have hsurj : Function.Surjective π := by
    rintro ⟨u, v⟩
    obtain ⟨h, hh⟩ := exists_isTopPotential hF hε (fun a => u (Quotient.mk _ a))
      fun a b hab => congrArg u (Quotient.sound (Relation.EqvGen.rel a b hab))
    obtain ⟨h', hh'⟩ := exists_isBottomPotential hF hε (fun a => v (Quotient.mk _ a))
      fun a b hab => congrArg v (Quotient.sound (Relation.EqvGen.rel a b hab))
    refine ⟨⟨(_, _, h, h'), hh, hh'⟩, Prod.ext (funext fun q => ?_) (funext fun q => ?_)⟩
    exacts [congrArg u q.out_eq, congrArg v q.out_eq]
  let const : K × K →ₗ[K] LinearMap.ker π :=
    { toFun := fun a => ⟨⟨(0, 0, Function.const _ a.1, Function.const _ a.2),
        isTopPotential_const a.1, isBottomPotential_const a.2⟩, rfl⟩
      map_add' := fun a b => by ext <;> simp
      map_smul' := fun c a => by ext <;> simp }
  have hconst : Function.Injective const := fun a b hab => by
    obtain ⟨k⟩ := hF.nonempty
    have h := congrArg (fun q : LinearMap.ker π => q.1.1.2.2) hab
    exact Prod.ext (congrFun (congrArg Prod.fst h) (.corner k 0))
      (congrFun (congrArg Prod.snd h) (.corner k 0))
  have h1 := LinearMap.finrank_range_add_finrank_ker π
  have h2 := LinearMap.finrank_le_finrank_of_injective hconst
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h1
  simp only [finrank_prod, finrank_fintype_fun_eq_card, finrank_self] at h1 h2
  have e1 : S.numTop = Fintype.card Q := Nat.card_eq_fintype_card
  have e2 : S.numBottom = Fintype.card Q' := Nat.card_eq_fintype_card
  omega

variable (S ε) in
/-- Weights and potentials that agree along the chords in black faces and on the black gaps. -/
structure IsMatched (x : S.TopPoint → R) (y : S.Point → R) (h h' : S.Gap → R) : Prop where
  top : S.IsTopPotential ε x h
  bottom : S.IsBottomPotential ε y h'
  weight : ∀ p, x (S.holeTop p) = y (.inl (S.holeBottom p))
  gap : ∀ g, S.IsHoleGap g → h g = S.bottomHole (S.bandJump ε y) h' g

/-- The sign before the other side of an event is opposite. -/
theorem IsSign.eventFlip (hε : S.IsSign ε) (v : S.Event) :
    ε (S.faceBefore (.inr (S.eventFlip v))) = -ε (S.faceBefore (.inr v)) := by
  obtain ⟨k, j⟩ := v
  exact hε.corner_flip_open (S.band_eq_false j) j.castSucc

variable [Fintype C] [IsDomain R] {x : S.TopPoint → R} {y : S.Point → R} {h h' : S.Gap → R}

/-- In matched weights and potentials the two weights are equal at every endpoint: the difference
is passed on along the arcs in the white surface, and vanishes where they start. -/
theorem IsMatched.eq_at_endpoint (hS : S.IsNonCrossing) (hε : S.IsSign ε)
    (hm : S.IsMatched ε x y h h') (p : S.Endpoint) :
    x (.inl (.inl p)) = y (.inl (.inl (.inl p))) := by
  classical
  let P : S.FaceItem → R := fun q =>
    h (S.faceBefore q) - h' (S.faceBefore q) + ε (S.faceBefore q) * y (.inl (.inl q))
  let w : S.FaceItem → R := fun q =>
    ε (S.faceBefore q) * (x (.inl q) - y (.inl (.inl q)))
  have hxmate : ∀ q, x (.inl (S.faceMate q)) = x (.inl q) := fun q =>
    hm.top.step _ _ (.inl ⟨S.faceMate q, rfl, by rw [S.faceMate_mate]⟩)
  have hymate : ∀ q, y (.inl (.inl (S.faceMate q))) = y (.inl (.inl q)) := fun q =>
    hm.bottom.step _ _ (.inl ⟨S.faceMate q, rfl, by rw [S.faceMate_mate]⟩)
  have hmate : ∀ q, P (S.faceMate q) = P q + w q ∧ w (S.faceMate q) = -w q := by
    intro q
    have hst : S.FaceStep (S.faceBefore (S.faceMate q)) (S.faceAfter q) :=
      .inr ⟨S.faceMate q, rfl, by rw [S.faceMate_mate]⟩
    have h1 : h (S.faceBefore (S.faceMate q)) = h (S.faceAfter q) :=
      hm.top.eq_of_topRegionStep hS hε (.inl hst)
    have h2 : h' (S.faceBefore (S.faceMate q)) = h' (S.faceAfter q) :=
      hm.bottom.eq_of_faceStep hS hε hst
    constructor
    · simp only [P, w, h1, h2, hε.faceMate, hymate, hm.top.face, hm.bottom.face]
      ring
    · simp only [w, hε.faceMate, hxmate, hymate]
      ring
  have hend : ∀ e : S.Endpoint, P (.inl e) = 0 := by
    rintro ⟨e, j⟩
    have hi : (j : ℕ) + (if S.band e.1 then 1 else 0) < S.numLetters e + 1 := by
      have := j.isLt
      rw [S.numLetters_of_ne (by simp only [Marks.listLength]; omega)]
      simp only [Marks.listLength]
      omega
    have h1 := hm.top.glue _ _ (.rung e ⟨_, hi⟩ j.succ
      (by have := j.isLt; simp only [Marks.listLength]; omega)
      (by simp only [Fin.val_succ]; omega))
    have h2 := hm.bottom.glue e j ⟨_, hi⟩ rfl
    have h3 := hm.gap (.blackSide e ⟨_, hi⟩) trivial
    have h4 := hm.bottom.face (.inl ⟨e, j⟩)
    simp only [Marks.bottomHole] at h3
    simp only [Marks.faceAfter, Marks.faceBefore] at h4
    simp only [P, Marks.faceBefore]
    linear_combination -h1 - h2 + h3 + h4
  have hevent : ∀ v : S.Event, P (.inr (S.eventFlip v)) = -(P (.inr v) + w (.inr v)) ∧
      w (.inr (S.eventFlip v)) = w (.inr v) := by
    intro v
    have hy : y (.inl (.inl (.inr (S.eventFlip v)))) = x (.inl (.inr v)) :=
      (hm.weight (.inr v)).symm
    have hx : x (.inl (.inr (S.eventFlip v))) = y (.inl (.inl (.inr v))) := by
      have h := hm.weight (.inr (S.eventFlip v))
      simp only [Marks.holeTop, Marks.holeBottom, Sum.elim_inr, S.eventFlip_eventFlip] at h
      exact h
    have hs := hε.eventFlip v
    obtain ⟨k, j⟩ := v
    have h1 := hm.gap (.corner k j.castSucc) trivial
    have h2 := hm.gap (.corner (k.1, !k.2) j.castSucc) trivial
    rw [S.bottomHole_flip] at h2
    simp only [Marks.bottomHole, S.band_eq_false j, Bool.false_eq_true, dif_neg,
      not_false_eq_true, sub_zero] at h1 h2
    simp only [P, w, hs, hy, hx]
    show h (.corner (k.1, !k.2) j.castSucc) - h' (.corner (k.1, !k.2) j.castSucc) + _ =
        -(h (.corner k j.castSucc) - h' (.corner k j.castSucc) + _ + _) ∧ _
    exact ⟨by simp only [Marks.faceBefore]; linear_combination h1 + h2, by ring⟩
  let π : Equiv.Perm S.FaceItem := S.faceMate.trans
    (Equiv.sumCongr (Equiv.refl _) (Function.Involutive.toPerm S.eventFlip S.eventFlip_eventFlip))
  have hπ : ∀ q, P q = 0 → P (π q) = 0 := by
    intro q hq
    obtain ⟨h1, h2⟩ := hmate q
    rcases hr : S.faceMate q with e | v
    · simp [π, hr, hend]
    · have : π q = .inr (S.eventFlip v) := by simp [π, hr]; rfl
      rw [hr] at h1 h2
      rw [this, (hevent v).1, h1, h2, hq]
      ring
  let A : Set S.FaceItem := {q | P q = 0}
  obtain ⟨r, hrA, hr⟩ : ∃ r ∈ A, π r = .inl p :=
    Set.Finite.surjOn_iff_bijOn_of_mapsTo (Set.toFinite A) (fun q hq => hπ q hq) |>.2
      ((Set.toFinite A).injOn_iff_bijOn_of_mapsTo (fun q hq => hπ q hq) |>.1 π.injective.injOn)
      (hend p)
  have hr' : S.faceMate r = .inl p := by
    have : (Equiv.sumCongr (Equiv.refl S.Endpoint)
        (Function.Involutive.toPerm S.eventFlip S.eventFlip_eventFlip)) (S.faceMate r) =
          .inl p := hr
    rcases hm' : S.faceMate r with e | v <;> rw [hm'] at this <;> simp at this ⊢
    exact this
  obtain ⟨h1, h2⟩ := hmate r
  rw [hr', hend p, show P r = 0 from hrA, zero_add] at h1
  rw [hr', ← h1, neg_zero] at h2
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left fun h0 => by
    simpa [h0] using hε.mul_self (S.faceBefore (.inl p)))

end State

end Canon.Flyping
