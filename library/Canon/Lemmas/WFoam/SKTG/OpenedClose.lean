import Canon.Lemmas.WFoam.SKTG.OpenedSwitch
import Canon.Lemmas.WFoam.SKTG.OpenedRotate
import Canon.Lemmas.WFoam.Symbol.Closed
import Canon.Lemmas.WFoam.StrandFamily

/-!
# Closing the components that are cut open

Gluing the pairs of ends at which the closed components are cut open, the last pair first,
gives the closed components back, without their order and starting points. So the slides
across the pairs are lost, and the equality of `α` and of the values after cutting open is
their equality as arrow diagrams.

## Main results

* `WFoamB.ArrowSpace.exists_close`: the closing map.
* `WFoamB.ArrowSpace.close_value_openLoops`, `WFoamB.ArrowSpace.close_openedAlpha`: the closing
  map gives back the values and `α`.
* `WFoamB.ArrowSpace.mk_alphaLin_eq_value`: equalities after cutting open hold before.
-/

namespace WFoamB

open Diagram SKTG ArrowFlow
open IsFoamOf (toFoam)

namespace Diagram

variable {σ : Type}

/-- Closed components cut open, some of them left closed, give a valid diagram. -/
theorem valid_setLoops_openLoops {X : Diagram σ} (hX : X.Valid) {L₁ L₂ : List (List Mark)}
    (h : X.loops = L₁ ++ L₂) : ((openLoops (X.setLoops L₂)).setLoops L₁).Valid := by
  refine ⟨?_, ((List.Perm.filter _ ?_)).trans hX.2⟩
  · simp only [strandEnds, openLoops, setLoops, strands_mk, loops_mk, List.flatMap_append,
      skeletonEnds_eq, ends_mk, vertices_mk, caps_mk]
    refine (hX.1.append_right _).trans ?_
    rw [← List.length_reverse (as := L₂)]
    exact flatMap_pairs_perm X.ends _ _ L₂.reverse
  · simp only [marks, words, openLoops, setLoops, strands_mk, loops_mk, ends_mk, List.map_append,
      List.map_map, List.flatten_append, h]
    rw [show ((fun t : Strand => t.2.1) ∘ fun a : List Mark × ℕ =>
      (End.tangle (X.ends + 2 * a.2 + 1), a.1, End.tangle (X.ends + 2 * a.2))) = Prod.fst from rfl,
      List.zipIdx_map_fst, List.append_assoc]
    exact List.Perm.append_left _
      (((List.reverse_perm _).flatten.append_right _).trans List.perm_append_comm)

/-- A diagram has a skeleton when it has one with its closed components cut open. -/
theorem hasSkeleton_of_openLoops {Z : Diagram σ} (h : (openLoops Z).HasSkeleton) :
    Z.HasSkeleton := by
  simp only [HasSkeleton, strandEnds, openLoops, strands_mk, List.flatMap_append, skeletonEnds_eq,
    ends_mk, vertices_mk, caps_mk] at h ⊢
  rw [← List.length_reverse (as := Z.loops)] at h
  exact (List.perm_append_right_iff _).1 (h.trans (flatMap_pairs_perm _ _ _ _).symm)

/-- A diagram is valid when it is so with its closed components cut open. -/
theorem valid_of_openLoops {Z : Diagram σ} (h : (openLoops Z).Valid) : Z.Valid :=
  ⟨hasSkeleton_of_openLoops h.1, ((marks_openLoops_perm Z).symm.filter _).trans h.2⟩

/-- A diagram on the skeleton of a diagram cut open is one cut open. -/
theorem SameEdges.exists_openLoops {F : Diagram σ} {E : Diagram Unit}
    (h : SameEdges (Diagram.openLoops F) E) :
    ∃ Z : Diagram Unit, SameEdges F Z ∧ Same E (Diagram.openLoops Z) := by
  have hm := h.2.2.2.1
  simp only [Diagram.openLoops, strands_mk, List.map_append, map_pairs,
    List.length_reverse] at hm
  obtain ⟨l, hl, e⟩ := exists_perm_map_eq _ _ _ hm
  obtain ⟨S, P, rfl, hS, hP⟩ := List.map_eq_append_iff.1 e
  have hlen : P.length = F.loops.length := by simpa using congrArg List.length hP
  have hpairs : (P.map fun s : Strand => s.2.1).zipIdx.map (fun a : List Mark × ℕ =>
      ((End.tangle (F.ends + 2 * a.2 + 1), a.1, End.tangle (F.ends + 2 * a.2)) : Strand)) = P := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have := congrArg (fun M : List (End × End) => M[i]?) hP
    simp only [List.getElem?_map, List.getElem?_eq_getElem h2, Option.map_some] at this
    rw [List.getElem?_eq_getElem (by simpa [← hlen] using h2), Option.map_some,
      List.getElem_range, Option.some_inj, Prod.mk.injEq] at this
    rw [List.getElem_map, List.getElem_zipIdx, List.getElem_map, Nat.zero_add]
    exact Prod.ext this.1.symm (Prod.ext rfl this.2.symm)
  refine ⟨Diagram.mk F.ends F.vertices F.caps S (P.map fun s : Strand => s.2.1).reverse E.chords,
    ⟨rfl, rfl, rfl, List.Perm.of_eq hS, by simp [hlen]⟩, ?_, h.2.1.symm, h.2.2.1.symm, rfl,
    ?_, ?_⟩
  · simp [Diagram.openLoops, hlen, show E.ends = F.ends + 2 * F.loops.length from h.1]
  · simp only [Diagram.openLoops, strands_mk, loops_mk, List.reverse_reverse, ends_mk]
    rw [hpairs]
    exact hl.symm
  · have h0 : E.loops.length = 0 := by simpa [Diagram.openLoops] using h.2.2.2.2
    simp [Diagram.openLoops, List.length_eq_zero_iff.1 h0]

/-- A mark next to one of the two ends of a pair is a mark at that side of the starting point of
the component. -/
theorem appendAt_openLoops {Z : Diagram σ} (hZ : Z.HasSkeleton) {L₁ L₂ : List (List Mark)}
    {w : List Mark} (h : Z.loops = L₁ ++ w :: L₂) (m : Mark) :
    appendAt (End.tangle (Z.ends + 2 * L₂.length)) m (openLoops Z) =
        openLoops (Z.setLoops (L₁ ++ (w ++ [m]) :: L₂)) ∧
      prependAt (End.tangle (Z.ends + 2 * L₂.length + 1)) m (openLoops Z) =
        openLoops (Z.setLoops (L₁ ++ (m :: w) :: L₂)) := by
  obtain ⟨n, vs, c, S, L, ch⟩ := Z
  simp only [loops] at h
  subst h
  set k := n + 2 * L₂.length
  set pair : List Mark × ℕ → Strand := fun a =>
    (End.tangle (n + 2 * a.2 + 1), a.1, End.tangle (n + 2 * a.2))
  set P := S ++ L₂.reverse.zipIdx.map pair
  set Q := (L₁.reverse.zipIdx (L₂.length + 1)).map pair
  have shape : ∀ u : List Mark, openLoops (Diagram.mk n vs c S (L₁ ++ u :: L₂) ch) =
      Diagram.mk (n + 2 * (L₁.length + (L₂.length + 1))) vs c
        (P ++ (End.tangle (k + 1), u, End.tangle k) :: Q) [] ch := fun u => by
    simp [openLoops, P, Q, pair, k, List.zipIdx_append, List.zipIdx_cons]
  have hne : ∀ s ∈ P ++ Q, s.1 ≠ End.tangle (k + 1) ∧ s.2.2 ≠ End.tangle k := by
    intro s hs
    simp only [P, Q, List.mem_append, List.mem_map] at hs
    rcases hs with (hs | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩
    · exact ⟨fun e => by
        have : k + 1 < n := hZ.lt_ends_of_mem hs (Or.inl e)
        omega, fun e => by
        have : k < n := hZ.lt_ends_of_mem hs (Or.inr e)
        omega⟩
    · have : a.2 < L₂.length := by simpa using List.snd_lt_of_mem_zipIdx ha
      exact ⟨fun e => by have := ChordRel.tangle_inj.1 e; omega,
        fun e => by have := ChordRel.tangle_inj.1 e; omega⟩
    · have : L₂.length + 1 ≤ a.2 := List.le_snd_of_mem_zipIdx ha
      exact ⟨fun e => by have := ChordRel.tangle_inj.1 e; omega,
        fun e => by have := ChordRel.tangle_inj.1 e; omega⟩
  have hedit : ∀ (f : Strand → Strand), (∀ s ∈ P ++ Q, f s = s) → ∀ x,
      (P ++ x :: Q).map f = P ++ f x :: Q := fun f hf x => by
    rw [List.map_append, List.map_cons,
      List.map_congr_left (g := id) fun s hs => hf s (List.mem_append_left _ hs),
      List.map_congr_left (g := id) fun s hs => hf s (List.mem_append_right _ hs), List.map_id,
      List.map_id]
  change appendAt (End.tangle k) m (openLoops (Diagram.mk n vs c S (L₁ ++ w :: L₂) ch)) =
      openLoops (Diagram.mk n vs c S (L₁ ++ (w ++ [m]) :: L₂) ch) ∧
    prependAt (End.tangle (k + 1)) m (openLoops (Diagram.mk n vs c S (L₁ ++ w :: L₂) ch)) =
      openLoops (Diagram.mk n vs c S (L₁ ++ (m :: w) :: L₂) ch)
  rw [shape, shape, shape]
  constructor
  · simp only [appendAt, setStrands, ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk,
      chords_mk]
    rw [hedit _ (fun s hs => if_neg (hne s hs).2), if_pos rfl]
  · simp only [prependAt, setStrands, ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk,
      chords_mk]
    rw [hedit _ (fun s hs => if_neg (hne s hs).1), if_pos rfl]

end Diagram

namespace ArrowSpace

variable {K : Type*} [Field K]

/-- Gluings of the last two ends close the last components that are cut open. -/
theorem exists_glue_pairs {σ : Type} (D₀ : Diagram σ) : ∀ j,
    ∃ ψ : Raw K true →ₗ[K] Raw K true, ∀ (X : Diagram Unit) (L₁ L₂ : List (List Mark)),
      X.Valid → SameEdges D₀ X → X.loops = L₁ ++ L₂ → L₂.length = j →
      ψ (of K true ((openLoops (X.setLoops L₂)).setLoops L₁)) = of K true X
  | 0 => ⟨LinearMap.id, fun X L₁ L₂ _ _ hl h0 => by
      obtain rfl := List.length_eq_zero_iff.1 h0
      rw [List.append_nil] at hl
      rw [openLoops_of_loops_eq_nil rfl, LinearMap.id_apply, ← hl]
      exact congrArg (of K true) (mk_eta X)⟩
  | j + 1 => by
    obtain ⟨ψ, hψ⟩ := exists_glue_pairs D₀ j
    by_cases hne : ∃ (X : Diagram Unit) (L₁ L : List (List Mark)) (w : List Mark),
        X.Valid ∧ SameEdges D₀ X ∧ X.loops = L₁ ++ w :: L ∧ L.length = j
    swap
    · refine ⟨0, fun X L₁ L₂ hX he hl hj => absurd ?_ hne⟩
      cases L₂ with
      | nil => simp at hj
      | cons w L => exact ⟨X, L₁, L, w, hX, he, hl, by simpa using hj⟩
    obtain ⟨X₀, A₀, B₀, w₀, hX₀, he₀, hl₀, hj₀⟩ := hne
    -- the last pair of a diagram with the components after the first ones cut open
    have split : ∀ (X : Diagram Unit) (w : List Mark) (L₁ L : List (List Mark)),
        ((openLoops (X.setLoops (w :: L))).setLoops L₁).strands =
          (openLoops (X.setLoops L)).strands ++
            [(End.tangle (X.ends + 2 * L.length + 1), w, End.tangle (X.ends + 2 * L.length))] :=
      fun X w L₁ L => by
        simp [openLoops, setLoops, List.zipIdx_append]
    have hR := valid_setLoops_openLoops hX₀ hl₀
    set R := (openLoops (X₀.setLoops (w₀ :: B₀))).setLoops A₀ with hRdef
    obtain ⟨out, hout, hG⟩ := ClosedUnderGluing.exists_glueLast hR (n := X₀.ends + 2 * j)
      (by simp [hRdef, openLoops, setLoops, hj₀]; ring)
      (by
        rw [← hj₀]
        exact List.mem_map.2 ⟨_, (split X₀ w₀ A₀ B₀).symm ▸
          List.mem_append_right _ (List.mem_singleton_self _), rfl⟩)
      (by
        rw [← hj₀]
        exact List.mem_map.2 ⟨_, (split X₀ w₀ A₀ B₀).symm ▸
          List.mem_append_right _ (List.mem_singleton_self _), rfl⟩)
    refine ⟨ψ ∘ₗ rewire K true (glueLastWiring _ _ hG), fun X L₁ L₂ hX he hl hj => ?_⟩
    cases L₂ with
    | nil => simp at hj
    | cons w L =>
    replace hj : L.length = j := by simpa using hj
    have hends : X.ends = X₀.ends := he.1.trans he₀.1.symm
    set Y := (openLoops (X.setLoops (w :: L))).setLoops L₁ with hY
    have hYv : Y.Valid := valid_setLoops_openLoops hX hl
    have hb : Y.boundary = [R.boundary].flatten := by
      rw [List.flatten_singleton]
      have hsl : SameEdges (X₀.setLoops (w₀ :: B₀)) (X.setLoops (w :: L)) :=
        ⟨hends, he.2.1.trans he₀.2.1.symm, he.2.2.1.trans he₀.2.2.1.symm,
          he.2.2.2.1.trans he₀.2.2.2.1.symm, by simp [setLoops, hj, hj₀]⟩
      exact (congrArg (fun N => (List.range N).map _) hsl.openLoops.1).trans
        (List.map_congr_left fun i _ => hsl.openLoops.isOut_eq _)
    have hsp := strandPerm_rewire_glueLastWiring_self hG hYv hb
      (A := (openLoops (X.setLoops L)).strands)
      (U := (End.tangle (X.ends + 2 * L.length + 1), w, End.tangle (X.ends + 2 * L.length)))
      (by rw [hY, split]; exact List.perm_append_singleton _ _)
      (by rw [hout, hj, hends]) (by rw [hout, hj, hends])
    have hMv := hsp.symm.valid (hYv.rewire _)
    have hl' : X.loops = (L₁ ++ [w]) ++ L := by simpa using hl
    rw [LinearMap.comp_apply, rewire_of K true _ hYv,
      ← of_eq_of_same K true hMv (hYv.rewire _) hsp.same,
      ← hψ X _ L hX he hl' hj]
    refine congrArg ψ (of_eq_of_same K true hMv (valid_setLoops_openLoops hX hl')
      ⟨?_, rfl, rfl, rfl, List.Perm.refl _, ?_⟩)
    · simp [openLoops, setLoops, hout, hj, hends]
    · simp only [hY, setLoops, loops_mk]
      exact ((List.perm_append_singleton w L₁).flatMap_right _).map _

/-- **The closed components can be closed again.** For a skeleton with one or two ends, a linear
map of the diagrams with the closed components cut open sends such a diagram on the skeleton to
the diagram. -/
theorem exists_close {σ : Type} {D₀ : Diagram σ} (hn : D₀.ends ≤ 2) :
    ∃ U : Opened K →ₗ[K] Raw K true, ∀ D : Diagram Unit, D.Valid → D.WenFree →
      SameEdges D₀ D →
      U (toOpened K (of K true (openLoops D))) = of K true D := by
  obtain ⟨ψ, hψ⟩ := exists_glue_pairs (K := K) D₀ D₀.loops.length
  have key : ∀ X : Diagram Unit, X.Valid → SameEdges D₀ X →
      ψ (of K true (openLoops X)) = of K true X := fun X hX h =>
    hψ X [] X.loops hX h rfl h.2.2.2.2
  refine (exists_opened_desc (fun D => SameEdges (openLoops D₀) D)
    (fun _ _ e => ⟨fun h => h.trans e.symm, fun h => h.trans e⟩) ψ ?_).imp
      fun U hU D hD hw h => (hU _ (wenFree_openLoops hw) h.openLoops).trans (key D hD h)
  intro D hD hw h k h0 hk he h1 h2 m hm
  obtain ⟨-, ⟨j, hj, rfl⟩, t, ht, htk⟩ := h.exists_pair hn h0 hk he
  obtain ⟨e1, e2⟩ := slide_eq_insertAt hD h1 h2 m
  have hmw : m ≠ Mark.wen := fun e => hw (e ▸ hm)
  have hva := e1.symm ▸ valid_insertAt_rmF hD hmw hm ⟨t, ht, Or.inr htk.2⟩
  have hvb := e2.symm ▸ valid_insertAt_rmF hD hmw hm ⟨t, ht, Or.inl htk.1⟩
  obtain ⟨Z, hZ, hS⟩ := (h.trans (sameEdges_bindMarks (rmF m) D)).exists_openLoops
  set E := D.bindMarks (rmF m) with hE
  have hZs : Z.HasSkeleton := hasSkeleton_of_openLoops <| by
    refine ((hS.2.2.2.2.1.flatMap_right _).trans (?_ : E.strandEnds.Perm _)).trans
      (List.Perm.of_eq (?_ : D.skeletonEnds = _))
    · rw [hE, strandEnds_bindMarks]
      exact hD.1
    · simp only [skeletonEnds, hS.1, hS.2.1, hS.2.2.1]
      rfl
  -- the component of the pair
  obtain ⟨L₁, w, L₂, hl, hj₂⟩ :
      ∃ L₁ w L₂, Z.loops = L₁ ++ w :: L₂ ∧ L₂.length = j := by
    have hlt : Z.loops.length - 1 - j < Z.loops.length := by
      have : Z.loops.length = D₀.loops.length := hZ.2.2.2.2
      omega
    refine ⟨Z.loops.take (Z.loops.length - 1 - j), Z.loops[Z.loops.length - 1 - j],
      Z.loops.drop (Z.loops.length - 1 - j + 1), ?_, ?_⟩
    · rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop]
    · have : Z.loops.length = D₀.loops.length := hZ.2.2.2.2
      rw [List.length_drop]
      omega
  obtain ⟨ea, eb⟩ := appendAt_openLoops hZs hl m
  rw [hj₂, show Z.ends = D₀.ends from hZ.1] at ea eb
  have hSa : Same (appendAt (End.tangle (D₀.ends + 2 * j)) m E)
      (appendAt (End.tangle (D₀.ends + 2 * j)) m (openLoops Z)) :=
    ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1.map _, hS.2.2.2.2.2⟩
  have hSb : Same (prependAt (End.tangle (D₀.ends + 2 * j + 1)) m E)
      (prependAt (End.tangle (D₀.ends + 2 * j + 1)) m (openLoops Z)) :=
    ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1.map _, hS.2.2.2.2.2⟩
  rw [ea] at hSa
  rw [eb] at hSb
  have hza := valid_of_openLoops (hSa.valid hva)
  have hzb := valid_of_openLoops (hSb.valid hvb)
  have hsame : ∀ u : List Mark, SameEdges D₀ (Z.setLoops (L₁ ++ u :: L₂)) := fun u =>
    hZ.trans ⟨rfl, rfl, rfl, List.Perm.refl _, by simp [setLoops, hl]⟩
  rw [of_eq_of_same K true hva (hSa.valid hva) hSa,
    of_eq_of_same K true hvb (hSb.valid hvb) hSb, key _ hza (hsame _), key _ hzb (hsame _)]
  refine of_eq_of_same K true hza hzb ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, List.Perm.of_eq ?_⟩
  refine cycles_eq_iff_forall₂.2 (List.rel_append (List.forall₂_same.2 fun x _ => .refl x)
    (List.Forall₂.cons ⟨w.length, ?_⟩ (List.forall₂_same.2 fun x _ => .refl x)))
  rw [List.rotate_append_length_eq]
  rfl

variable {U : Opened K →ₗ[K] Raw K true}

/-- The closing map gives back the values of foam diagrams. -/
theorem close_value_openLoops {σ : Type} {D₀ : Diagram σ}
    (hU : ∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges D₀ D →
      U (toOpened K (of K true (openLoops D))) = of K true D)
    (X : BoxValues K) {d : Diagram Bool} (hd : d.Valid) (hw : d.WenFree)
    (h : SameEdges D₀ d) (m : ℕ) :
    U (toOpened K (value K true X (openLoops d) m)) = value K true X d m := by
  obtain ⟨n, vs, k, ss, ls, cs⟩ := d
  have hout : ∀ ε, (∀ i, ε ≠ End.tangle i) →
      (openLoops ((n, vs, k, ss, ls, cs) : Diagram Bool)).isOut ε =
      Diagram.isOut ((n, vs, k, ss, ls, cs) : Diagram Bool) ε := fun ε hε => by
    refine Bool.eq_iff_iff.2 (isOut_iff.trans (Iff.trans ?_ isOut_iff.symm))
    simp only [stops, openLoops, strands_mk, List.map_append, List.mem_append]
    refine ⟨fun h => h.resolve_right ?_, Or.inl⟩
    simp only [List.mem_map]
    rintro ⟨s, ⟨a, -, rfl⟩, e⟩
    exact hε _ e.symm
  have h₂ : BoxValues.two X (openLoops ((n, vs, k, ss, ls, cs) : Diagram Bool)) =
      BoxValues.two X (n, vs, k, ss, ls, cs) := by
    funext i
    rcases i with c | v
    · rfl
    · change X.vertex _ _ (!Diagram.isOut _ _) (!Diagram.isOut _ _) = _
      rw [hout _ fun i h => (by cases h), hout _ fun i h => (by cases h)]
      rfl
  have h₁ : BoxValues.one X (openLoops ((n, vs, k, ss, ls, cs) : Diagram Bool)) =
      BoxValues.one X (n, vs, k, ss, ls, cs) :=
    funext fun i => congrArg X.cap (hout _ fun j h => by cases h)
  unfold value boxEval fillSeries
  rw [h₂, h₁]
  set Ψ := fun x : Site => (Diagram.slotAt ((n, vs, k, ss, ls, cs) : Diagram Bool) x).map
      (Fintype.equivFin (BoxSlot (Fin cs.length ⊕ Fin vs.length) (Fin k))) with hΨ
  have hψ : ∀ i, Ψ (Sum.inr (End.tangle i)) = [] := fun i => rfl
  change U (toOpened K (fill K true ((openLoops _).frameWith Ψ) _)) = fill K true _ _
  erw [← openLoops_frameWith hψ]
  have hF : (Diagram.frameWith Ψ ((n, vs, k, ss, ls, cs) : Diagram Bool)).IsFrame
      (Fintype.card (BoxSlot (Fin cs.length ⊕ Fin vs.length) (Fin k))) :=
    (hd.isLabelling_slotAt.map _).isFrame
  refine LinearMap.congr_fun (f := (U.comp (toOpened K)).comp (fill K true _))
    (g := fill K true _) ?_ _
  refine ArrowAlgebra.hom_ext fun D => ?_
  refine (congrArg (fun x => U (toOpened K x)) ((fill_of K true hF.openLoops D).trans
    (congrArg (of K true) (openLoops_reword _ _ _).symm))).trans
    ((hU _ (StrandDiagram.valid_fillIn hF D)
      (StrandDiagram.wenFree_fillIn (wenFree_frameWith hw Ψ) D) (h.trans ?_)).trans
      (fill_of K true hF D).symm)
  exact ⟨rfl, rfl, rfl, List.Perm.of_eq (by
    simp [StrandDiagram.fillIn, Diagram.reword, Diagram.frameWith, Function.comp_def]), by
    simp [StrandDiagram.fillIn, Diagram.reword, Diagram.frameWith]⟩

/-- The closing map gives back `α` of a combination of chord diagrams on the skeleton. -/
theorem close_openedAlpha {σ : Type} {D₀ : Diagram σ}
    (hU : ∀ D : Diagram Unit, D.Valid → D.WenFree → SameEdges D₀ D →
      U (toOpened K (of K true (openLoops D))) = of K true D)
    {c : ChordRel.Diag →₀ K} (hc : ∀ e ∈ c.support, SameEdges D₀ (toFoam e.1)) :
    U (openedAlpha K c) = mk K true (IsCompatible.alphaLin K c) := by
  simp only [openedAlpha, IsCompatible.alphaLin, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_smul]
  refine Finset.sum_congr rfl fun e he => congrArg _ ?_
  rw [Orientation.mk_orientSum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← openLoops_mapMarks]
  refine hU _ (Orientation.valid_flip (show (toFoam e.1).Valid from valid_relabel _ e.2.1) T)
    (fun h => ?_)
    ((hc e he).trans (sameEdges_mapMarks _ _))
  rw [marks_mapMarks] at h
  obtain ⟨z, hz, hzw⟩ := List.mem_map.1 h
  exact Orientation.flipMark_ne_wen T
    (fun e' : z = Mark.wen => wenFree_toFoam e.2.2.2.1 (e' ▸ hz)) hzw

/-- **Equalities with the components cut open hold before cutting.** If `α` of a combination
of chord diagrams on the skeleton of a diagram of a graph is the value of the diagram's foam
after cutting open, it is that value. -/
theorem mk_alphaLin_eq_value {c : ChordRel.Diag →₀ K} {X : BoxValues K} {d : Diagram Bool}
    (hd : d.Valid) (hw : d.WenFree) (hn : d.ends ≤ 2)
    (hc : ∀ e ∈ c.support, SameEdges d e.1) {m : ℕ}
    (h : openedAlpha K c = openedValue K X d m) :
    mk K true (IsCompatible.alphaLin K c) = value K true X (toFoam d) m := by
  obtain ⟨U, hU⟩ := exists_close (K := K) (D₀ := toFoam d) hn
  rw [← close_openedAlpha hU fun e he => (hc e he).toFoam, h]
  exact close_value_openLoops hU X (valid_relabel _ hd) (wenFree_toFoam hw) (SameEdges.refl _) m

end ArrowSpace

end WFoamB
