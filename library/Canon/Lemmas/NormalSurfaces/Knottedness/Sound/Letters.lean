/-
The stable letters of the sheets.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Lift
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.SheetPath
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Tower

/-!
# Letters for the sheets

When the open complex is useful, each component of the surface gives a stable letter over its
group, and crossing the surface gets a value with Britton's property: in a product that comes back
to the group of the open complex, some stay between two crossings has the value of a path in the
surface.

## Main results

* `PatternedComplex.Sheets.IsProper.exists_lift`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Sheets

open Equiv

variable {C : PatternedComplex} {S : C.Sheets}

/-- Regions joined by paths in the surface. -/
noncomputable def IsProper.joinedSetoid (_hS : S.IsProper) : Setoid (Fin C.size) where
  r x y := ∃ l, S.IsSheetPath x l y
  iseqv :=
    ⟨fun _ => ⟨[], isSheetPath_nil (Perm.SameCycle.refl _ _)⟩,
      fun ⟨_, hl⟩ => ⟨_, hl.reverse⟩, fun ⟨_, hl⟩ ⟨_, hm⟩ => ⟨_, hl.append hm⟩⟩

/-- Products of factors with a letter in the middle, regrouped as a word in the letters. -/
theorem exists_word {G H J α : Type*} [Group G] [Group H] (of : G →* H) (t : J → H)
    (idx : α → J) (ε : α → ℤˣ) (pre post : α → G) (g : α → H)
    (hg : ∀ a, g a = of (pre a) * t (idx a) ^ (ε a : ℤ) * of (post a)) :
    ∀ l : List (α × G), ∃ u w, (l.map fun x => g x.1 * of x.2).prod = of u * lettersValue of t w ∧
      (l = [] → u = 1 ∧ w = []) ∧ (l ≠ [] → w ≠ []) ∧
      (∀ a h r, l = (a, h) :: r → u = pre a ∧ ∃ c w', w = (idx a, ε a, c) :: w') ∧
      ∀ p j e h k q, w = p ++ (j, e, h) :: (j, -e, k) :: q → ∃ p' a h' b k' q',
        l = p' ++ (a, h') :: (b, k') :: q' ∧ idx a = j ∧ idx b = j ∧ ε a = e ∧ ε b = -e ∧
          h = post a * h' * pre b := by
  intro l
  induction l with
  | nil =>
    exact ⟨1, [], by simp [lettersValue], fun _ => ⟨rfl, rfl⟩, by simp, by simp,
      fun p j e h k q hw => by simp at hw⟩
  | cons x r ih =>
    obtain ⟨a, h⟩ := x
    obtain ⟨u, w, hv, hnil, hne, hhead, hpair⟩ := ih
    refine ⟨pre a, (idx a, ε a, post a * h * u) :: w, ?_, by simp, by simp,
      fun a' h' r' e => ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, hv]
      simp only [hg, lettersValue, List.map_cons, List.prod_cons, map_mul]
      group
    · simp only [List.cons.injEq, Prod.mk.injEq] at e
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
      exact ⟨rfl, _, _, rfl⟩
    · intro p j e h₁ k q hw
      cases p with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hw
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hw
        cases r with
        | nil => exact absurd (hnil rfl).2 (by simp)
        | cons y r =>
          obtain ⟨b, h₂⟩ := y
          obtain ⟨rfl, c, w', hw'⟩ := hhead b h₂ r rfl
          simp only [List.cons.injEq, Prod.mk.injEq] at hw'
          exact ⟨[], a, h, b, h₂, r, rfl, rfl, hw'.1.1.symm, rfl, hw'.1.2.1.symm, rfl⟩
      | cons z p =>
        simp only [List.cons_append, List.cons.injEq] at hw
        obtain ⟨p', a', h', b', k', q', rfl, h⟩ := hpair p j e h₁ k q hw.2
        exact ⟨(a, _) :: p', a', h', b', k', q', rfl, h⟩

namespace IsProper

variable (hS : S.IsProper)
include hS

/-- Values of a letter of a component carried along paths from its root: they stay in a region
and agree across the edges inside the surface. -/
private theorem pathLetter_spec {H : Type} [Group H] (of : S.unglue.Pi →* H)
    (t : Quotient hS.joinedSetoid → H)
    (hrel : ∀ (j : Quotient hS.joinedSetoid) (a : hS.loopValues j.out),
      t j * of (hS.mirrorHom a) = of (S.unglue.piOfFace a) * t j)
    (path : Fin C.size → List (Fin C.size))
    (hpath : ∀ x, S.IsSheetPath (Quotient.mk hS.joinedSetoid x).out (path x) x) :
    let hh := fun x => of (S.unglue.piOfFace (S.unglue.faceValue (path x))⁻¹) *
      t (Quotient.mk hS.joinedSetoid x) * of (hS.mirrorHom (S.unglue.faceValue (path x)))
    (∀ x, hh (C.next x) = hh x) ∧
      ∀ x, S.mem x = true → S.mem (S.openMate x) = true →
        of (S.unglue.crossing S.unglue.piCochain.corner x) * hh (S.openMate x) =
          hh x * of (S.unglue.crossing S.unglue.piCochain.corner (C.glue x)) := by
  intro hh
  let idx₀ : Fin C.size → Quotient hS.joinedSetoid := Quotient.mk hS.joinedSetoid
  let P : Fin C.size → S.unglue.FacePi := fun x => S.unglue.faceValue (path x)
  have hhdef : ∀ x, hh x = of (S.unglue.piOfFace (P x)⁻¹) * t (idx₀ x) * of (hS.mirrorHom (P x)) :=
    fun _ => rfl
  -- the value does not depend on the path
  have hindep : ∀ x y, ∀ m, S.IsSheetPath ((idx₀ x)).out m y → (idx₀ y) = (idx₀ x) →
      hh y = of (S.unglue.piOfFace (S.unglue.faceValue m)⁻¹) * t ((idx₀ x)) *
        of (hS.mirrorHom (S.unglue.faceValue m)) := by
    intro x y m hm hxy
    have hy : S.IsSheetPath (idx₀ y).out (path y) y := hpath y
    rw [hxy] at hy
    have hk : S.unglue.faceValue m * (P y)⁻¹ ∈ hS.loopValues ((idx₀ x)).out :=
      ⟨m ++ S.unglue.revPath (path y), hm.append hy.reverse, by
        rw [faceValue_append, hS.faceValue_revPath hy]⟩
    have key : t ((idx₀ x)) * of (hS.mirrorHom (S.unglue.faceValue m * (P y)⁻¹)) =
        of (S.unglue.piOfFace (S.unglue.faceValue m * (P y)⁻¹)) * t ((idx₀ x)) :=
      hrel ((idx₀ x)) ⟨_, hk⟩
    simp only [map_mul, map_inv] at key
    simp only [hhdef, hxy, map_inv]
    calc _ = (of (S.unglue.piOfFace (S.unglue.faceValue m)))⁻¹ *
          (of (S.unglue.piOfFace (S.unglue.faceValue m)) *
            (of (S.unglue.piOfFace (P y)))⁻¹ * t ((idx₀ x))) * of (hS.mirrorHom (P y)) := by group
      _ = _ := by rw [← key]; group
  have hnext : ∀ x, hh (C.next x) = hh x := fun x => by
    have hsr : C.SameRegion x (C.next x) := ⟨1, by simp⟩
    exact hindep x _ _ ((hpath x).congr_right hsr)
      (Quotient.sound (s := hS.joinedSetoid) ⟨[], isSheetPath_nil hsr.symm⟩)
  have hstar : ∀ x, S.mem x = true → S.mem (S.openMate x) = true →
      of (S.unglue.crossing S.unglue.piCochain.corner x) * hh (S.openMate x) =
        hh x * of (S.unglue.crossing S.unglue.piCochain.corner (C.glue x)) := by
    intro x hx hx'
    have h₁ := isSheetPath_single hx hx'
    rw [hindep x _ _ ((hpath x).append h₁)
      (Quotient.sound (s := hS.joinedSetoid) ⟨_, h₁.reverse⟩)]
    have e₁ : S.unglue.piOfFace (S.unglue.faceValue [x]) =
        S.unglue.crossing S.unglue.piCochain.corner x := by
      rw [piOfFace_faceValue, piValue, walkValue_cons, walkValue_nil, mul_one]
    have e₂ : hS.mirrorHom (S.unglue.faceValue [x]) =
        S.unglue.crossing S.unglue.piCochain.corner (C.glue x) := by
      rw [hS.mirrorHom_faceValue h₁, piValue, List.map_singleton, walkValue_cons, walkValue_nil,
        mul_one]
    rw [faceValue_append]
    simp only [map_mul, map_inv, e₁, e₂, hhdef, P]
    group
  exact ⟨hnext, hstar⟩

/-- A value of the positive sides, taken inverse on the others, makes a cochain. -/
private theorem exists_signed_cochain {H : Type} [Group H] (of : S.unglue.Pi →* H)
    (hh : Fin C.size → H) (hnext : ∀ x, hh (C.next x) = hh x)
    (hstar : ∀ x, S.mem x = true → S.mem (S.openMate x) = true →
      of (S.unglue.crossing S.unglue.piCochain.corner x) * hh (S.openMate x) =
        hh x * of (S.unglue.crossing S.unglue.piCochain.corner (C.glue x))) :
    let g := fun e => if S.side e then hh e else (hh (C.glue e))⁻¹
    ∃ c : C.Cochain H, ∀ d, C.kind d ≠ .glued → C.crossing c.corner d =
      of (S.unglue.crossing S.unglue.piCochain.corner d) *
        if S.mem (S.openMate d) then g (S.openMate d) *
          of (S.unglue.crossing S.unglue.piCochain.corner (C.glue (S.openMate d)))
        else 1 := by
  intro g
  obtain ⟨c, hc⟩ := hS.exists_cochain of g (fun d hd => by
      have hs := S.side_next d (of_decide_eq_true hd)
      cases hsd : S.side d
      · have hgn : hh (C.glue (C.next d)) = hh (C.glue d) := by
          rw [← hnext (C.glue (C.next d))]
          exact congrArg hh (C.next_glue_next d (S.kind_of_mem d hd))
        simp only [g, hs, hsd, Bool.false_eq_true, ↓reduceIte, hgn]
      · simp only [g, hs, hsd, ↓reduceIte, hnext d])
    (fun d hd => by
      have hs := S.side_glue d (of_decide_eq_true hd)
      cases hsd : S.side d <;>
        simp only [g, hs, hsd, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          C.glue_glue, inv_inv])
    (fun d hd hd' => by
      have hs := hS.side_mate d hd hd'
      cases hsd : S.side d
      · have key := hstar (C.glue d) ((S.mem_glue d).trans hd)
          ((hS.mem_openMate_glue d hd).trans hd')
        rw [C.glue_glue, hS.mate_glue d hd hd'] at key
        simp only [g, hs, hsd, Bool.false_eq_true, ↓reduceIte]
        calc of (S.unglue.crossing S.unglue.piCochain.corner d) * (hh (C.glue (S.openMate d)))⁻¹
            = (hh (C.glue d))⁻¹ * (hh (C.glue d) *
              of (S.unglue.crossing S.unglue.piCochain.corner d)) *
              (hh (C.glue (S.openMate d)))⁻¹ := by group
          _ = _ := by rw [← key]; group
      · simp only [g, hs, hsd, ↓reduceIte]
        exact hstar d hd hd')
  exact ⟨c, hc⟩

/-- **Crossing values**: for a useful open complex there is a group over that of the open complex
with values of crossing the surface that make it a cochain of the complex, in which a product that
comes back has a stay with the value of a path in the surface. -/
theorem exists_lift (hD : S.unglue.IsPiUseful) :
    ∃ (H : Type) (_ : Group H) (of : S.unglue.Pi →* H) (g : Fin C.size → H) (c : C.Cochain H),
      Function.Injective of ∧
      (∀ d, C.kind d ≠ .glued → C.crossing c.corner d =
        of (S.unglue.crossing S.unglue.piCochain.corner d) *
          if S.mem (S.openMate d) then g (S.openMate d) *
            of (S.unglue.crossing S.unglue.piCochain.corner (C.glue (S.openMate d)))
          else 1) ∧
      ∀ u (l : List (Fin C.size × S.unglue.Pi)), l ≠ [] → (∀ x ∈ l, S.mem x.1 = true) →
        of u * (l.map fun x => g x.1 * of x.2).prod ∈ of.range →
        ∃ p a h b k q w, l = p ++ (a, h) :: (b, k) :: q ∧ S.IsSheetPath (C.glue a) w b ∧
          h = S.unglue.piValue w := by
  classical
  let J := Quotient hS.joinedSetoid
  let pos : ∀ j : J, hS.loopValues j.out →* S.unglue.Pi := fun j =>
    S.unglue.piOfFace.comp (hS.loopValues j.out).subtype
  let neg : ∀ j : J, hS.loopValues j.out →* S.unglue.Pi := fun j =>
    hS.mirrorHom.comp (hS.loopValues j.out).subtype
  obtain ⟨H, i, of, t, hof, hrel, hpinch⟩ := exists_tower pos neg
    (fun j => hS.injective_piOfFace hD _) fun j => hS.injective_mirrorHom hD _
  let idx₀ : Fin C.size → J := Quotient.mk hS.joinedSetoid
  have hpath : ∀ x, ∃ l, S.IsSheetPath (idx₀ x).out l x := fun x =>
    Quotient.mk_out (s := hS.joinedSetoid) x
  choose path hpath using hpath
  let P : Fin C.size → S.unglue.FacePi := fun x => S.unglue.faceValue (path x)
  let hh : Fin C.size → H := fun x =>
    of (S.unglue.piOfFace (P x)⁻¹) * t (idx₀ x) * of (hS.mirrorHom (P x))
  obtain ⟨hnext, hstar⟩ := hS.pathLetter_spec of t hrel path hpath
  -- letters
  let base : Fin C.size → Fin C.size := fun e => if S.side e then e else C.glue e
  let ε : Fin C.size → ℤˣ := fun e => if S.side e then 1 else -1
  let pre : Fin C.size → S.unglue.Pi := fun e =>
    if S.side e then S.unglue.piOfFace (P e)⁻¹ else hS.mirrorHom (P (C.glue e))⁻¹
  let post : Fin C.size → S.unglue.Pi := fun e =>
    if S.side e then hS.mirrorHom (P e) else S.unglue.piOfFace (P (C.glue e))
  let g : Fin C.size → H := fun e => if S.side e then hh e else (hh (C.glue e))⁻¹
  have hg : ∀ e, g e = of (pre e) * t (idx₀ (base e)) ^ (ε e : ℤ) * of (post e) := fun e => by
    cases hs : S.side e <;>
      simp only [g, ε, pre, post, base, hh, hs, Bool.false_eq_true, ↓reduceIte, Units.val_one,
        Units.val_neg, zpow_neg, zpow_one, map_inv]
    group
  obtain ⟨c, hc⟩ := hS.exists_signed_cochain of hh hnext hstar
  refine ⟨H, i, of, g, c, hof, hc, fun u l hl hmem hval => ?_⟩
  obtain ⟨u', w, hv, -, hne, -, hpair⟩ :=
    exists_word of t (fun e => idx₀ (base e)) ε pre post g hg l
  rw [hv, ← mul_assoc, ← map_mul] at hval
  obtain ⟨p, q, j, e, h, k, hw, hh'⟩ := hpinch (u * u') w (hne hl) hval
  obtain ⟨p', a, h', b, k', q', rfl, hja, hjb, hea, heb, rfl⟩ := hpair p j e h k q hw
  have hε : ∀ z : Fin C.size, ε z = 1 → S.side z = true := fun z hz => by
    cases hs : S.side z
    · simp [ε, hs] at hz
    · rfl
  have hε' : ∀ z : Fin C.size, ε z = -1 → S.side z = false := fun z hz => by
    cases hs : S.side z
    · rfl
    · simp [ε, hs] at hz
  refine ⟨p', a, h', b, k', q', ?_⟩
  subst hja
  rcases Int.units_eq_one_or e with rfl | rfl
  · have hsa := hε a hea
    have hsb := hε' b heb
    simp only [base, hsa, hsb, Bool.false_eq_true, ↓reduceIte] at hjb
    rw [HNNExtension.toSubgroup_one] at hh'
    obtain ⟨⟨K, lk, hlk, rfl⟩, hK⟩ := hh'
    simp only [neg, post, pre, P, base, hsa, hsb, Bool.false_eq_true, ↓reduceIte,
      MonoidHom.comp_apply, Subgroup.coe_subtype] at hK hlk
    have hq : S.IsSheetPath a
        (S.unglue.revPath (path a) ++ lk ++ path (C.glue b)) (C.glue b) := by
      have hb := hpath (C.glue b)
      rw [hjb] at hb
      exact ((hpath a).reverse.append hlk).append hb
    refine ⟨(S.unglue.revPath (path a) ++ lk ++ path (C.glue b)).map C.glue, rfl,
      by simpa only [C.glue_glue] using hq.glue hS, ?_⟩
    rw [← hS.mirrorHom_faceValue hq, faceValue_append, faceValue_append,
      hS.faceValue_revPath (hpath a), map_mul, map_mul, map_inv, hK, map_inv]
    group
  · rw [neg_neg] at heb
    have hsa := hε' a hea
    have hsb := hε b heb
    simp only [base, hsa, hsb, Bool.false_eq_true, ↓reduceIte] at hjb
    rw [HNNExtension.toSubgroup_neg_one] at hh'
    obtain ⟨⟨K, lk, hlk, rfl⟩, hK⟩ := hh'
    simp only [pos, post, pre, P, base, hsa, hsb, Bool.false_eq_true, ↓reduceIte,
      MonoidHom.comp_apply, Subgroup.coe_subtype] at hK hlk
    have hq : S.IsSheetPath (C.glue a)
        (S.unglue.revPath (path (C.glue a)) ++ lk ++ path b) b := by
      have hb := hpath b
      rw [hjb] at hb
      exact ((hpath (C.glue a)).reverse.append hlk).append hb
    refine ⟨_, rfl, hq, ?_⟩
    rw [← piOfFace_faceValue, faceValue_append, faceValue_append,
      hS.faceValue_revPath (hpath (C.glue a)), map_mul, map_mul, map_inv, hK, map_inv]
    group

end IsProper

end NormalSurfaces.Knottedness.PatternedComplex.Sheets
