/-
A surface drawn into the space of a patterned complex, with its product neighbourhood.
-/
import Canon.Lemmas.Links5.Proofs.ComplexSpace
import Canon.Lemmas.Links5.Proofs.FlagCollar
import Canon.Lemmas.Links5.Proofs.PatternSurface
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Coorientation
import Canon.Lemmas.NormalSurfaces.Knottedness.Strip

/-!
# Surfaces drawn into a patterned complex

The complex cut along the surface of a pattern has two copies of the surface in its boundary. Glued
along them again it is the complex with the surface drawn in. A two-sided surface has a product
neighbourhood there.

## Main definitions

* `Links5.drawnGlue`: the gluing of the cut complex along all its cuts.
* `Links5.DrawnSpace`: the complex with a surface drawn in.
* `Links5.collarFlag`: the flags near the surface.

## Main results

* `Links5.isCollar_collarFlag`: the product neighbourhood.
-/

open Equiv Set Topology
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern

namespace Links5

variable {C : PatternedComplex} (D : C.Pattern)

/-- The dart on the other side of a region of the complex cut along a surface, when the surface is
left in the complex. -/
def across : D.CutDart → D.CutDart
  | .seg x => D.cutGlue (.seg x)
  | .along q => D.cutGlue (.along q)
  | .beside q => .beside (D.arc q)

/-- Going across twice leads back. -/
theorem across_across (u : D.CutDart) : across D (across D u) = u := by
  rcases u with x | q | q
  · have := D.cutGlue_cutGlue (.seg x)
    simp only [across, cutGlue] at this ⊢
    split_ifs at this ⊢ <;> simpa [across, cutGlue] using this
  · have := D.cutGlue_cutGlue (.along q)
    simp only [across, cutGlue] at this ⊢
    split_ifs at this ⊢ <;> simpa [across, cutGlue] using this
  · exact congrArg CutDart.beside (D.arc_arc q)

/-- The gluing of the complex with a surface drawn in. -/
noncomputable def drawnGlue : Perm (Fin (C.cut D).size) :=
  (cutEquiv D).permCongr ⟨across D, across D, across_across D, across_across D⟩

/-- The gluing of the complex with a surface drawn in, on the cut darts. -/
@[simp]
theorem drawnGlue_cutEquiv (u : D.CutDart) : drawnGlue D (cutEquiv D u) = cutEquiv D (across D u) :=
  congrArg (fun v => cutEquiv D (across D v)) ((cutEquiv D).symm_apply_apply u)

/-- The space of a complex with a surface drawn in. -/
abbrev DrawnSpace : Type :=
  FlagSpace (dartChanges (C.cut D) (drawnGlue D))

/-- The flags near a flag of a surface, on both sides of its arc. They all lie at its point `q`, by
`collarFlag_sharesPoint`: the side `beside q` ends there and the side `beside (arc q)` begins
there. -/
noncomputable def collarFlag : Fin 3 → Point D.count → Bool → Fin (C.cut D).size × Bool
  | 0, q, true => (cutEquiv D (.seg (D.gapBefore q)), true)
  | 0, q, false => (cutEquiv D (.seg q.place), false)
  | 1, q, true => (cutEquiv D (.along q), false)
  | 1, q, false => (cutEquiv D (.along (D.arc q)), true)
  | 2, q, true => (cutEquiv D (.beside q), true)
  | 2, q, false => (cutEquiv D (.beside (D.arc q)), false)

variable {D}

/-- Changing the corner to the head of the next dart. -/
theorem dartChanges_one (g : Perm (Fin (C.cut D).size)) {u v : D.CutDart} (h : D.cutNext u = v) :
    dartChanges (C.cut D) g 1 (cutEquiv D u, true) = (cutEquiv D v, false) ∧
      dartChanges (C.cut D) g 1 (cutEquiv D v, false) = (cutEquiv D u, true) := by
  have e : (C.cut D).next (cutEquiv D u) = cutEquiv D v := by rw [cut_next, h]
  exact ⟨congrArg (·, false) e, congrArg (·, true) ((C.cut D).next.symm_apply_eq.2 e.symm)⟩

/-- Changing the cell where a region is glued. -/
theorem dartChanges_three {u : D.CutDart} (e : Bool) (h : across D u ≠ u) :
    dartChanges (C.cut D) (drawnGlue D) 3 (cutEquiv D u, e) = (cutEquiv D (across D u), !e) := by
  show (if drawnGlue D (cutEquiv D u) = _ then _ else _) = _
  rw [drawnGlue_cutEquiv, if_neg fun e => h ((cutEquiv D).injective e)]

/-- Changing the cell in the boundary. -/
theorem dartChanges_three_of_eq {u : D.CutDart} (e : Bool) (h : across D u = u) :
    dartChanges (C.cut D) (drawnGlue D) 3 (cutEquiv D u, e) = (cutEquiv D u, e) := by
  show (if drawnGlue D (cutEquiv D u) = _ then _ else _) = _
  rw [drawnGlue_cutEquiv, if_pos (congrArg _ h)]

/-- The flags near a flag of a surface lie at one point: changes of the face and of the edge, which
keep the point, join them. -/
theorem collarFlag_sharesPoint (g : Perm (Fin (C.cut D).size)) (q : Point D.count) (b : Bool) :
    dartChanges (C.cut D) g 2 (collarFlag D 2 q b) = collarFlag D 1 q b ∧
      dartChanges (C.cut D) g 1 (collarFlag D 1 q b) = collarFlag D 0 q b := by
  cases b
  · exact ⟨congrArg (·, true) (cut_flip D (.beside (D.arc q))),
      (dartChanges_one _ (by rw [cutNext.eq_2, D.arc_arc])).1⟩
  · exact ⟨congrArg (·, false) (cut_flip D (.beside q)),
      (dartChanges_one _ (D.cutNext_seg_eq_along rfl rfl)).2⟩

/-- The flags near a surface are different. -/
theorem collarFlag_injective {i j : Fin 3} {q q' : Point D.count} {b b' : Bool}
    (h : collarFlag D i q b = collarFlag D j q' b') : i = j ∧ q = q' ∧ b = b' := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  match i, j with
  | 0, 0 =>
    cases b <;> cases b'
    · exact ⟨rfl, Pattern.place_injective (CutDart.seg.inj ((cutEquiv D).injective h₁)), rfl⟩
    · exact absurd h₂ Bool.false_ne_true
    · exact absurd h₂.symm Bool.false_ne_true
    · have e := D.gapBefore_eq_iff.1 (CutDart.seg.inj ((cutEquiv D).injective h₁))
      exact ⟨rfl, Point.ext_val e.1 e.2, rfl⟩
  | 1, 1 | 2, 2 =>
    cases b <;> cases b' <;> simp_all [collarFlag]
  | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
    cases b <;> cases b' <;> simp [collarFlag] at h₁

/-- The surface has a product neighbourhood when it is two-sided. -/
theorem isCollar_collarFlag {σ : Point D.count → Bool} (hσ : D.IsCoorientation σ) :
    IsCollar (dartChanges (C.cut D) (drawnGlue D)) (surfaceChanges D)
      fun j q c => collarFlag D j q (c ^^ σ q) where
  injective i j q q' c c' h := by
    obtain ⟨rfl, rfl, e⟩ := collarFlag_injective h
    exact ⟨rfl, rfl, Bool.xor_left_inj.1 e⟩
  invol := dartChanges_dartChanges fun d => by
    obtain ⟨u, rfl⟩ := (cutEquiv D).surjective d
    rw [drawnGlue_cutEquiv, drawnGlue_cutEquiv, across_across]
  end₂ q c := by
    show _ = collarFlag D 2 (D.arc q) (c ^^ σ (D.arc q))
    rw [hσ.arc q, Bool.xor_not]
    generalize (c ^^ σ q) = b
    cases b
    · rfl
    · show _ = (cutEquiv D (.beside (D.arc (D.arc q))), false)
      rw [D.arc_arc]
      rfl
  side₂ q c := by
    show _ = collarFlag D 2 (D.flipPoint q) (c ^^ σ (D.flipPoint q))
    rw [hσ.flip q, Bool.xor_not]
    generalize (c ^^ σ q) = b
    cases b
    · exact (dartChanges_one _ (by rw [cutNext.eq_3, D.flipPoint_flipPoint])).2
    · exact (dartChanges_one _ rfl).1
  face₂ q c := (collarFlag_sharesPoint _ q _).1
  cell₂ q c := by
    show _ = collarFlag D 2 q (!c ^^ σ q)
    rw [Bool.not_xor]
    generalize (c ^^ σ q) = b
    cases b
    · refine (dartChanges_three _ fun e => ?_).trans ?_
      · exact D.arc_ne _ (CutDart.beside.inj e)
      · exact congrArg (fun q => (cutEquiv D (.beside q), true)) (D.arc_arc q)
    · exact dartChanges_three _ fun e => D.arc_ne q (CutDart.beside.inj e)
  end₁ q c := by
    show _ = collarFlag D 1 (D.arc q) (c ^^ σ (D.arc q))
    rw [hσ.arc q, Bool.xor_not]
    generalize (c ^^ σ q) = b
    cases b
    · rfl
    · show _ = (cutEquiv D (.along (D.arc (D.arc q))), true)
      rw [D.arc_arc]
      rfl
  side₁ q c := (collarFlag_sharesPoint _ q _).2
  cell₁ q c := by
    show _ = collarFlag D 1 (D.gluePoint q) (c ^^ σ (D.gluePoint q))
    by_cases hk : C.kind q.1 = .glued
    · have e : ∀ q : Point D.count, C.kind q.1 = .glued →
          across D (.along q) = .along (D.gluePoint (D.arc q)) := fun q hk => if_pos hk
      have hne : ∀ q : Point D.count, C.kind q.1 = .glued → across D (.along q) ≠ .along q :=
        fun q hk => (D.cutGlue_ne_iff (.along q)).2 hk
      have hk' := (D.kind_arc q).trans hk
      rw [hσ.glue q hk, Bool.xor_not]
      generalize (c ^^ σ q) = b
      cases b
      · refine (dartChanges_three _ (hne _ hk')).trans ?_
        rw [e _ hk', D.arc_arc]
        rfl
      · refine (dartChanges_three _ (hne _ hk)).trans ?_
        rw [e _ hk, ← D.arc_gluePoint]
        rfl
    · rw [D.gluePoint_eq_self hk]
      generalize (c ^^ σ q) = b
      have hk' := (D.kind_arc q).trans_ne hk
      cases b
      · exact dartChanges_three_of_eq _ (if_neg hk')
      · exact dartChanges_three_of_eq _ (if_neg hk)
  face₀ q c := by
    show _ = collarFlag D 0 (D.flipPoint q) (c ^^ σ (D.flipPoint q))
    rw [hσ.flip q, Bool.xor_not]
    generalize (c ^^ σ q) = b
    cases b
    · exact congrArg (·, true) ((cut_flip D (.seg q.place)).trans
        (congrArg (fun x => cutEquiv D (.seg x)) D.flipGap_place))
    · exact congrArg (·, false) ((cut_flip D (.seg (D.gapBefore q))).trans
        (congrArg (fun x => cutEquiv D (.seg x)) (D.flipGap_gapBefore q)))
  cell₀ q c := by
    show _ = collarFlag D 0 (D.gluePoint q) (c ^^ σ (D.gluePoint q))
    by_cases hk : C.kind q.1 = .glued
    · have e : ∀ x : Place D.count, C.kind x.1 = .glued →
          across D (.seg x) = .seg (D.glueGap x) := fun x hk => if_pos hk
      have hne : ∀ x : Place D.count, C.kind x.1 = .glued → across D (.seg x) ≠ .seg x :=
        fun x hk => (D.cutGlue_ne_iff (.seg x)).2 hk
      rw [hσ.glue q hk, Bool.xor_not]
      generalize (c ^^ σ q) = b
      cases b
      · refine (dartChanges_three _ (hne _ hk)).trans ?_
        rw [e _ hk, ← D.gluePoint_gluePoint q, ← D.glueGap_gapBefore (by simpa [C.kind_glue]),
          D.glueGap_glueGap, D.gluePoint_gluePoint]
        rfl
      · refine (dartChanges_three _ (hne _ hk)).trans ?_
        rw [e _ hk, D.glueGap_gapBefore hk]
        rfl
    · rw [D.gluePoint_eq_self hk]
      generalize (c ^^ σ q) = b
      cases b
      · exact dartChanges_three_of_eq _ (if_neg hk)
      · exact dartChanges_three_of_eq _ (if_neg hk)

end Links5
