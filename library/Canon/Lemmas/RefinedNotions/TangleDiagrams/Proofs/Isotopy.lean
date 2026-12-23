import Canon.Lemmas.Links.Proofs.Tangle.SlicedTangle
import Canon.Lemmas.Links2.Proofs.SlicedTangle.Insertion
import Canon.Lemmas.Links2.Proofs.SlicedTangle.PlainIsotopy
import Canon.Lemmas.RefinedNotions.TangleDiagrams.Curls
import Canon.Lemmas.RefinedNotions.TangleDiagrams.FreeEnds

/-!
# Reidemeister's theorem for oriented tangles

Two oriented tangle diagrams are related by planar isotopy and the Reidemeister moves exactly when
the tangles that they draw are isotopic in space.

The diagrams are words of layers, each with one cap, cup or crossing among straight strands. A
tangle in a box is drawn on the plane of its first and third coordinates, seen from the side where
the second coordinate is negative.

For framed tangles this is an equivalence between the category of diagrams and the category of
framed tangles. Without framings a diagram changes in addition by curls.

## Main definitions

* `RefinedNotions.TangleDiagrams.IsDrawnBy`: a diagram of a tangle.

## Main results

* `RefinedNotions.TangleDiagrams.exists_isDrawnBy`: every diagram draws a tangle.
* `RefinedNotions.TangleDiagrams.exists_fixedEndIsotopic_isDrawnBy`: every tangle has a diagram after
  an isotopy that fixes its end points.
* `RefinedNotions.TangleDiagrams.isotopic_iff_freeEndIsotopic`: diagrams are isotopic by moves exactly
  when their tangles are isotopic in space.
* `RefinedNotions.TangleDiagrams.isotopic_iff_fixedEndIsotopic`: the same with fixed end points.
-/

open CategoryTheory TangleB
open Autonomous.WordCat (Slab Gen)
open Diagram.Layered (Piece Layer)
open Diagram.Layered.Layer (whisker)
open CautisKamnitzer (TangleLayer TangleDiagram IsTanglePath IsCurl opposite)
open Canon (TangleEnd SlicedTangle)
open Canon.SlicedTangle (NoCoupon Slice)
open Published.Links.SlicedTangle (toSlab signs ribbonHom ribbonHom_eq_of_equivalent
  equivalent_of_ribbonHom_eq)
open Published2.Links.SlicedTangle (noCoupon layerEquiv diagramEquiv equivalent_iff Loose rightCurl
  isPath_replace generated_loose_of_framed generated_leftCurl)
open Published2.Links.LayeredIsotopy (Generated Framed isPath_append generated_turaev_of_framed)

namespace RefinedNotions.TangleDiagrams

variable {a c : ℕ} {u v : List Bool}

/-- The generators of words are the caps, the cups and the crossings. In words the letter `true`
stands for a strand directed downwards. -/
def gen : Piece Bool PEmpty.{1} ≃ Gen RibbonCat.sig where
  toFun
    | .inl f => f.elim
    | .inr (.inl x) => .cap (!x)
    | .inr (.inr (.inl x)) => .cup (!x)
    | .inr (.inr (.inr (x, y, o))) => .box (o, !x, !y)
  invFun
    | .box g => .inr (.inr (.inr (!g.2.1, !g.2.2, g.1)))
    | .cup s => .inr (.inr (.inl !s))
    | .cap s => .inr (.inl !s)
  left_inv := by rintro (⟨⟨⟩⟩ | x | x | ⟨x, y, o⟩) <;> simp
  right_inv := by rintro (g | s | s) <;> simp

/-- The letters of words are the layers. -/
def slab : TangleLayer ≃ Slab RibbonCat.sig where
  toFun l := ⟨l.1.map Bool.not, gen l.2.1, l.2.2.map Bool.not⟩
  invFun x := (x.left.map Bool.not, gen.symm x.gen, x.right.map Bool.not)
  left_inv l := by simp [Bool.involutive_not.comp_self]
  right_inv x := by simp [Bool.involutive_not.comp_self]

/-- The layers of a diagram are the letters of a word. -/
theorem isPath_map_slab {A : List TangleLayer} : Autonomous.WordCat.IsPath (u.map Bool.not)
    (A.map slab) (v.map Bool.not) ↔ IsTanglePath u A v := by
  have hnot : Function.Injective (List.map Bool.not) :=
    Function.Injective.list_map Bool.involutive_not.injective
  induction A generalizing u with
  | nil => exact hnot.eq_iff
  | cons l A ih =>
    have hs : (slab l).src = (l.dom opposite PEmpty.elim).map Bool.not := by
      obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
      · exact f.elim
      all_goals simp [slab, gen, Slab.src, Gen.dom, Layer.dom, Piece.dom]
    have ht : (slab l).tgt = (l.cod opposite PEmpty.elim).map Bool.not := by
      obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
      · exact f.elim
      all_goals simp [slab, gen, Slab.tgt, Gen.cod, Layer.cod, Piece.cod]
    refine and_congr ?_ ?_
    · rw [hs, hnot.eq_iff, eq_comm]
    · rw [ht]
      exact ih

/-- The letter of a slice is that of its layer. -/
theorem slab_layerEquiv (x : Slice Unit (NoCoupon Unit)) :
    slab (layerEquiv (Equiv.punitProd Bool) noCoupon x) = toSlab x := by
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon e => exact e.elim
  | _ => simp [slab, layerEquiv, toSlab, signs, gen, Published2.Links.SlicedTangle.pieceEquiv,
      Published.Links.SlicedTangle.toGen, Piece.cap, Piece.cup, Piece.cross, TangleEnd.flip,
      Function.comp_def]

/-- **Framed isotopy.** Two diagrams give the same morphism of the ribbon category exactly when they
are related by the moves of framed tangles. -/
theorem ofWord_eq_iff {A A' : List TangleLayer} (hA : IsTanglePath u A v)
    (hA' : IsTanglePath u A' v) :
    RibbonCat.ofWord (A.map slab) (isPath_map_slab.2 hA) =
        RibbonCat.ofWord (A'.map slab) (isPath_map_slab.2 hA') ↔
      Generated opposite PEmpty.elim PEmpty.elim (Framed opposite PEmpty.elim PEmpty.elim) u v A
        A' := by
  obtain ⟨s, rfl⟩ := (Equiv.punitProd Bool).surjective.list_map u
  obtain ⟨t, rfl⟩ := (Equiv.punitProd Bool).surjective.list_map v
  let E := diagramEquiv (φ := Equiv.punitProd Bool) (e := noCoupon) (τ := opposite)
    (d := PEmpty.elim) (c := PEmpty.elim) (fun _ => rfl) (fun x => x.2.2.elim)
    (fun x => x.2.2.elim) s t
  obtain ⟨d, hd⟩ := E.surjective ⟨A, hA⟩
  obtain ⟨d', hd'⟩ := E.surjective ⟨A', hA'⟩
  obtain rfl : (E d).1 = A := congrArg Subtype.val hd
  obtain rfl : (E d').1 = A' := congrArg Subtype.val hd'
  have hs : ∀ s : List (TangleEnd Unit), signs s = (s.map (Equiv.punitProd Bool)).map Bool.not :=
    fun s => by simp [signs, Function.comp_def]
  have hE : ∀ d : SlicedTangle Unit (NoCoupon Unit) s t,
      d.slices.map toSlab = (E d).1.map slab := fun d => by
    simp [E, diagramEquiv, Function.comp_def, slab_layerEquiv]
  have key : ∀ {v w : List Bool} {W W' : List (Slab RibbonCat.sig)}
      (hp : Autonomous.WordCat.IsPath v W w) (hp' : Autonomous.WordCat.IsPath v W' w),
      signs s = v → signs t = w → d.slices.map toSlab = W → d'.slices.map toSlab = W' →
      (RibbonCat.ofWord W hp = RibbonCat.ofWord W' hp' ↔ Canon.SlicedTangle.Equivalent d d') := by
    rintro _ _ _ _ hp hp' rfl rfl rfl rfl
    exact ⟨equivalent_of_ribbonHom_eq, ribbonHom_eq_of_equivalent⟩
  exact (key _ _ (hs s) (hs t) (hE d) (hE d')).trans (equivalent_iff _ _ _ d d')

/-- A curl on the right of a strand is the curl of words. -/
theorem map_slab_rightCurl (x o : Bool) (p q : List Bool) :
    ((rightCurl opposite x o).map (whisker p q)).map slab =
      curlSlabs o (!x) (p.map Bool.not) (q.map Bool.not) := by
  simp [rightCurl, whisker, slab, gen, curlSlabs, Piece.cap, Piece.cup, Piece.cross]

/-- A curl leads from a strand to the same strand. -/
theorem isTanglePath_rightCurl (x o : Bool) : IsTanglePath [x] (rightCurl opposite x o) [x] := by
  simp [rightCurl, Diagram.Layered.IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cup,
    Piece.cap, Piece.cross]

/-- Several curls of one strand that follow each other are taken away by first Reidemeister
moves. -/
theorem generated_replicate {B C : List TangleLayer} {x o : Bool} {p q : List Bool} (k : ℕ)
    (h : IsTanglePath u (B ++ ((List.replicate k
      ((rightCurl opposite x o).map (whisker p q))).flatten ++ C)) v) :
    Generated opposite PEmpty.elim PEmpty.elim (Loose opposite) u v (B ++ ((List.replicate k
      ((rightCurl opposite x o).map (whisker p q))).flatten ++ C)) (B ++ C) := by
  induction k with
  | zero => exact .refl h
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, ← List.append_assoc B] at h ⊢
    have h' := isPath_replace (isTanglePath_rightCurl x o) (M' := []) rfl (by simp [rightCurl]) h
    refine .trans (.of_replaces ⟨B, _, _, [], p, q, .inr ⟨x, o, rfl, rfl⟩, rfl, rfl⟩ h h') ?_
    rw [List.map_nil, List.append_nil] at h' ⊢
    exact ih h'

/-- **Curls of words** are taken away by first Reidemeister moves. -/
theorem generated_of_removesCurls {A : List TangleLayer} {W' : List (Slab RibbonCat.sig)}
    (hA : IsTanglePath u A v) (h : RemovesCurls (A.map slab) W') :
    Generated opposite PEmpty.elim PEmpty.elim (Loose opposite) u v A (W'.map slab.symm) := by
  generalize hW : A.map slab = W at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing A with
  | refl =>
    subst hW
    simpa using Generated.refl hA
  | head h _ ih =>
    obtain ⟨B, C, n, s, L, R, rfl, rfl⟩ := h
    have hK : (curlSlabs (decide (0 < n)) s L R).map slab.symm =
        (rightCurl opposite (!s) (decide (0 < n))).map
          (whisker (L.map Bool.not) (R.map Bool.not)) := by
      refine slab.injective.list_map ?_
      rw [map_slab_rightCurl]
      simp [Bool.involutive_not.comp_self]
    have hA' : A = B.map slab.symm ++ ((List.replicate n.natAbs
        ((rightCurl opposite (!s) (decide (0 < n))).map
          (whisker (L.map Bool.not) (R.map Bool.not)))).flatten ++ C.map slab.symm) := by
      rw [← hK, ← List.map_replicate, ← List.map_flatten, ← List.map_append, ← List.map_append]
      exact slab.injective.list_map (hW.trans (by simp [twistSlabs]))
    rw [hA'] at hA ⊢
    have h := generated_replicate _ hA
    exact h.trans (ih h.2.1 (by simp))

/-- **Diagrams related by moves** are diagrams of the same tangles. -/
theorem isWordOf_iff_of_generated {A A' : List TangleLayer} {T : TangleB a c}
    (h : Generated opposite PEmpty.elim PEmpty.elim (Loose opposite) u v A A') :
    IsWordOf (u.map Bool.not) (v.map Bool.not) (A.map slab) T ↔
      IsWordOf (u.map Bool.not) (v.map Bool.not) (A'.map slab) T := by
  obtain ⟨hA, hA', h⟩ := h
  suffices ∀ D D' : TangleDiagram u v, Relation.EqvGen (fun D D' : TangleDiagram u v =>
      Published2.Links.LayeredIsotopy.Replaces (Loose opposite) D.1 D'.1) D D' →
      (IsWordOf (u.map Bool.not) (v.map Bool.not) (D.1.map slab) T ↔
        IsWordOf (u.map Bool.not) (v.map Bool.not) (D'.1.map slab) T) from this _ _ h
  intro D D' h
  induction h with
  | rel D D' h =>
    obtain ⟨B, C, M, M', p, q, h | ⟨x, o, rfl, rfl⟩, hD, hD'⟩ := h
    · have e := (ofWord_eq_iff D.2 D'.2).2 (.of_replaces ⟨B, C, M, M', p, q, .inl h, hD, hD'⟩ D.2
        D'.2)
      exact ⟨fun h => h.of_ofWord_eq _ e, fun h => h.of_ofWord_eq _ e.symm⟩
    · obtain ⟨y, hy, hC⟩ := isPath_append.1 (hD ▸ D.2)
      obtain ⟨z, hB, hz⟩ := isPath_append.1 hy
      obtain rfl : z = p ++ x :: q := hz.1.trans (by
        simp [Layer.dom, whisker, Piece.dom, Piece.cup])
      have hn : twistSlabs (if o then 1 else -1) (!x) (p.map Bool.not) (q.map Bool.not) =
          curlSlabs o (!x) (p.map Bool.not) (q.map Bool.not) := by
        cases o <;> simp [twistSlabs]
      have hB' := isPath_map_slab.2 hB
      rw [List.map_append, List.map_cons] at hB'
      have := isWordOf_twistSlabs_iff (T := T) (w := v.map Bool.not) (W₂ := C.map slab) hB'
        (if o then 1 else -1)
      rw [hn, ← map_slab_rightCurl, ← List.map_append, ← List.map_append, ← List.map_append] at this
      simpa [hD, hD', rightCurl] using this
  | refl D => rfl
  | symm D D' _ ih => exact ih.symm
  | trans D D' D'' _ _ ih ih' => exact ih.trans ih'

/-- Isotopy of diagrams by moves is generated by the moves of regular isotopy and by taking away
curls on the right of a strand. -/
theorem isotopic_iff_generated {D D' : TangleDiagram u v} : D.Isotopic D' ↔
    Generated opposite PEmpty.elim PEmpty.elim (Loose opposite) u v D.1 D'.1 := by
  constructor <;> intro h
  · have h : Generated opposite PEmpty.elim PEmpty.elim (fun M M' =>
        Diagram.Layered.Move opposite PEmpty.elim PEmpty.elim M M' ∨ IsCurl M ∧ M' = []) u v D.1
        D'.1 := by
      refine ⟨D.2, D'.2, Relation.EqvGen.mono (fun D D' h => ?_) _ _ h⟩
      obtain ⟨B, C, M, M', p, q, h, hD, hD'⟩ | ⟨B, C, M, p, q, h, hD, hD'⟩ := h
      · exact ⟨B, C, M, M', p, q, .inl h, hD, hD'⟩
      · exact ⟨B, C, M, [], p, q, .inr ⟨h, rfl⟩, hD, by simpa using hD'⟩
    refine .of_forall (fun M M' h => ?_) h
    obtain h | ⟨⟨x, o, rfl | rfl⟩, rfl⟩ := h
    · obtain ⟨hne, s, t, hM, hM', -⟩ := generated_turaev_of_framed Bool.not_not (.inl h)
      exact ⟨hne, s, t, .of_move (.inl h) hM hM'⟩
    · exact ⟨by simp, [x], [x], .of_move (.inr ⟨x, o, rfl, rfl⟩) (isTanglePath_rightCurl x o) rfl⟩
    · exact ⟨by simp, [x], [x], generated_leftCurl Bool.not_not x o⟩
  · refine Relation.EqvGen.mono (fun D D' h => ?_) _ _ h.2.2
    obtain ⟨B, C, M, M', p, q, h | ⟨x, o, rfl, rfl⟩, hD, hD'⟩ := h
    · exact .inl ⟨B, C, M, M', p, q, h, hD, hD'⟩
    · exact .inr ⟨B, C, _, p, q, ⟨x, o, .inl rfl⟩, hD, by simpa using hD'⟩

/-- `D` is a diagram of the tangle `T`: near its end points `T` is vertical, these points have the
directions of the ends of `D`, and the projection of `T` to the plane of the first and the third
coordinate has, from the bottom of the box to its top, the caps, the cups and the crossings of
`D`. -/
def IsDrawnBy (T : TangleB a c) (D : TangleDiagram u v) : Prop :=
  T.HasVerticalEnds ∧ T.botWord = u.map Bool.not ∧ T.topWord = v.map Bool.not ∧
    T.IsMorseWord (D.1.map slab)

/-- The layers of a diagram of a tangle are a word of the tangle. -/
theorem IsDrawnBy.isWordOf {T : TangleB a c} {D : TangleDiagram u v} (h : IsDrawnBy T D) :
    IsWordOf (u.map Bool.not) (v.map Bool.not) (D.1.map slab) T :=
  ⟨T, .refl T, h⟩

/-- Every diagram draws a tangle. -/
theorem exists_isDrawnBy (D : TangleDiagram u v) :
    ∃ (a c : ℕ) (T : TangleB a c), IsDrawnBy T D := by
  obtain ⟨a, c, T, -, hv, ⟨hb, ht⟩, hW⟩ := exists_isMorseWord_of_isPath _ (isPath_map_slab.2 D.2)
  exact ⟨a, c, T.toTangleB, hv, hb, ht, hW⟩

/-- Every tangle has a diagram after an isotopy that fixes its end points. -/
theorem exists_fixedEndIsotopic_isDrawnBy (T : TangleB a c) :
    ∃ (T' : TangleB a c) (u v : List Bool) (D : TangleDiagram u v),
      T.FixedEndIsotopic T' ∧ IsDrawnBy T' D := by
  obtain ⟨S, hS, -, -, -, hd⟩ := T.exists_fixedEndIsotopic_transversal
  obtain ⟨V, hV, hs, -, hd'⟩ := exists_fixedEndIsotopic_hasStraightEnds S hd
  obtain ⟨T', hT', hm, hv⟩ := exists_fixedEndIsotopic_isMorseAt V (hs.hasVerticalEnds hd')
  obtain ⟨W, hW⟩ := IsMorseAt.exists_isMorseWord (G := fun _ => T') hm hv
  have hW : T'.IsMorseWord W := hW
  have hp := hW.isPath
  obtain ⟨A, rfl⟩ := slab.surjective.list_map W
  have h (w : List Bool) : (w.map Bool.not).map Bool.not = w := by
    rw [List.map_map, Bool.involutive_not.comp_self, List.map_id]
  exact ⟨T', T'.botWord.map Bool.not, T'.topWord.map Bool.not,
    ⟨A, isPath_map_slab.1 (by rwa [h, h])⟩, (hS.trans hV).trans hT', hv, (h _).symm, (h _).symm, hW⟩

section

variable {D D' : TangleDiagram u v} {T : TangleB a c}

/-- Isotopic diagrams draw tangles with equally many arcs and equally many closed components. -/
theorem components_of_isotopic (h : D.Isotopic D') {a' c' : ℕ} {T' : TangleB a' c'}
    (hT : IsDrawnBy T D) (hT' : IsDrawnBy T' D') : a = a' ∧ c = c' :=
  ((isWordOf_iff_of_generated (isotopic_iff_generated.1 h)).1 hT.isWordOf).components hT'.isWordOf

variable {T' : TangleB a c} (hT : IsDrawnBy T D) (hT' : IsDrawnBy T' D')

include hT hT'

/-- **Reidemeister's theorem for oriented tangles.** Two diagrams with the same ends are related by
planar isotopy and the Reidemeister moves exactly when the tangles that they draw are isotopic in
space. -/
theorem isotopic_iff_freeEndIsotopic : D.Isotopic D' ↔ T.FreeEndIsotopic T' := by
  rw [isotopic_iff_generated]
  refine ⟨fun h => ((isWordOf_iff_of_generated h).1 hT.isWordOf).freeEndIsotopic hT'.isWordOf,
    fun h => ?_⟩
  obtain ⟨hv, hb, ht, hW⟩ := hT
  obtain ⟨hv', -, -, hW'⟩ := hT'
  obtain ⟨W, hp, hp', e, hr⟩ := exists_removesCurls h hv hv' hW hW'
  obtain ⟨A, rfl⟩ := slab.surjective.list_map W
  generalize T.botWord = s at *
  generalize T.topWord = t at *
  subst hb ht
  have hA := isPath_map_slab.1 hp'
  have := generated_of_removesCurls hA hr
  rw [List.map_map, slab.symm_comp_self, List.map_id] at this
  exact (generated_loose_of_framed Bool.not_not ((ofWord_eq_iff D.2 hA).1 e)).trans this

/-- **Reidemeister's theorem with fixed ends.** For tangles with the same end points in boxes of the
same size the isotopy in space may be chosen to fix the end points. -/
theorem isotopic_iff_fixedEndIsotopic (hw : T.width = T'.width) (hh : T.height = T'.height)
    (he : Set.range T.endPoint = Set.range T'.endPoint) :
    D.Isotopic D' ↔ T.FixedEndIsotopic T' :=
  (isotopic_iff_freeEndIsotopic hT hT').trans
    ⟨fun h => fixedEndIsotopic_of_endPoints_eq h hw hh he, fun h => h.isotopic.freeEndIsotopic⟩

/-- The same for the isotopy of layered diagrams whose labels are the two directions. -/
theorem isIsotopic_iff_freeEndIsotopic :
    Published2.LayeredTangle.IsIsotopic (τ := opposite) D D' ↔ T.FreeEndIsotopic T' := by
  rw [Published2.Links.SlicedTangle.isIsotopic_iff, ← isotopic_iff_generated,
    isotopic_iff_freeEndIsotopic hT hT']

end

end RefinedNotions.TangleDiagrams
