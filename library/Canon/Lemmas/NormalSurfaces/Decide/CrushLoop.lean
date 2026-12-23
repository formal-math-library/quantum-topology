/-
Repeated crushing computed on lists.
-/
import Canon.Lemmas.NormalSurface.Gluing.NoReversedEdge
import Canon.Lemmas.NormalSurfaces.Crushing.Covering
import Canon.Lemmas.NormalSurfaces.Decide.CocycleSearch
import Canon.Lemmas.NormalSurfaces.Decide.Components
import Canon.Lemmas.NormalSurfaces.Decide.CrushingSearch

/-!
# The crushing loop

The state is a list of connected gluings, or nothing once some cocycle check has failed.  In a
round every gluing is checked, and every one with a normal sphere that is no vertex link is
replaced by the components of what crushing along one leaves.  After one more round than there are
tetrahedra the state is fixed.

## Main definitions and results

* `NormalSurfaces.crushLoop`, with `NormalSurfaces.primrec_crushLoop`.
* `NormalSurfaces.crushLoop_spec`: whatever a single crushing step preserves, the loop ends in
  gluings without normal spheres other than vertex links, all spheres exactly when the start is
  one, or it fails and the start is no sphere.

This file contains lemmas and auxiliary definitions only.
-/

open Metric NormalSurface TetrahedralGluing

namespace NormalSurfaces

/-- The gluings that replace one gluing: itself, or the components after crushing. -/
def splitPiece (c : List ℕ) : List (List ℕ) :=
  ((findNonLinkSphere c).map fun y => componentLists (crushList c y)).getD [c]

/-- One round: fail when a check fails, else split every gluing. -/
def crushRound (o : Option (List (List ℕ))) : Option (List (List ℕ)) :=
  o.bind fun L => bif L.all hasExactSmallCocyclesList then some (L.flatMap splitPiece) else none

/-- One more round than there are tetrahedra, from the gluing alone. -/
def crushLoop (c : List ℕ) : Option (List (List ℕ)) :=
  crushRound^[c.headI + 1] (some [c])

/-- The crushing loop is primitive recursive. -/
theorem primrec_crushLoop : Primrec crushLoop := by
  have hsplit : Primrec splitPiece :=
    Primrec.option_getD.comp
      (Primrec.option_map primrec_findNonLinkSphere
        (primrec_componentLists.comp
          (primrec_crushList.comp Primrec.fst Primrec.snd)).to₂)
      (Primrec.list_cons.comp Primrec.id (Primrec.const []))
  have hround : Primrec crushRound :=
    Primrec.option_bind Primrec.id
      (Primrec.cond
        (primrec_list_all Primrec.snd
          (primrec_hasExactSmallCocyclesList.comp Primrec.snd).to₂)
        (Primrec.option_some.comp (Primrec.list_flatMap Primrec.snd (hsplit.comp Primrec.snd).to₂))
        (Primrec.const none)).to₂
  exact Primrec.nat_iterate (Primrec.succ.comp Primrec.list_headI)
    (Primrec.option_some.comp (Primrec.list_cons.comp Primrec.id (Primrec.const [])))
    (hround.comp Primrec.snd).to₂

/-- What the gluings met by the loop have: at most `t` tetrahedra, a connected closed 3-manifold
as space, and signs. -/
def IsLoopPiece (t : ℕ) (T : Σ k, TetrahedralGluing (Fin k)) : Prop :=
  T.1 ≤ t ∧ ConnectedSpace T.2.space ∧ TopManifold.IsClosedManifold 3 T.2.space ∧ HasSigns T.2

/-- A step of crushing keeps closed manifolds and signs, and the property that all components are
spheres, both ways. -/
def IsSoundStep : Prop :=
  ∀ (k : ℕ) (T : TetrahedralGluing (Fin k)) (x : Fin k × Fin 10 → ℕ),
    TopManifold.IsClosedManifold 3 T.space → HasSigns T → HasExactSmallCocycles T →
    IsCrushingSphere T x →
      TopManifold.IsClosedManifold 3 (crushed T x).space ∧ HasSigns (crushed T x) ∧
        (IsSphereUnion T.space ↔ IsSphereUnion (crushed T x).space)

/-- The result of one piece in a round. -/
theorem exists_splitPiece (hstep : IsSoundStep) {t : ℕ} {T : Σ k, TetrahedralGluing (Fin k)}
    (hT : IsLoopPiece t T) (hc : HasExactSmallCocycles T.2) :
    ∃ L : List (Σ k, TetrahedralGluing (Fin k)),
      L.map (fun U => U.2.numberList) = splitPiece T.2.numberList ∧
      (∀ U ∈ L, IsLoopPiece t U ∧ (U = T ∧ findNonLinkSphere T.2.numberList = none ∨ U.1 < T.1)) ∧
      (Nonempty (T.2.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
        ∀ U ∈ L, Nonempty (U.2.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  rcases hfind : findNonLinkSphere T.2.numberList with _ | l
  · exact ⟨[T], by simp [splitPiece, hfind], by simp [hT], by simp⟩
  obtain ⟨hle, hcon, hM, hs⟩ := hT
  obtain ⟨y, rfl, hy⟩ := exists_crushingSphere_of_find
    (T.2.hasNoReversedEdge_of_isClosedManifold hM) hs hfind
  obtain ⟨hM', hs', hiff⟩ := hstep _ _ y hM hs hc hy
  refine ⟨(List.finRange (survivors y).card).map fun r => ⟨_, componentGluing (crushed T.2 y) r⟩,
    ?_, ?_, ?_⟩
  · simp [splitPiece, hfind, crushList_eq, componentLists_eq, List.map_map, Function.comp_def]
  · intro U hU
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hU
    have hlt : componentCard (crushed T.2 y) r < T.1 :=
      (componentCard_le _ r).trans_lt hy.card_survivors_lt
    exact ⟨⟨hlt.le.trans hle, connectedSpace_componentGluing _ r,
      isClosedManifold_componentGluing _ hM' r, hasSigns_componentGluing _ hs' r⟩, Or.inr hlt⟩
  · rw [← isSphereUnion_iff_of_connectedSpace, hiff, isSphereUnion_iff_componentGluing]
    simp

/-- **The loop ends in pieces without normal spheres other than vertex links, all spheres exactly
when the start is one; or it fails, and then the start is no sphere.** -/
theorem crushLoop_spec (hstep : IsSoundStep) {n : ℕ} {g : TetrahedralGluing (Fin n)}
    (hg : IsLoopPiece n ⟨n, g⟩) :
    (crushLoop g.numberList = none ∧
      ¬ Nonempty (g.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∨
    ∃ L : List (Σ k, TetrahedralGluing (Fin k)),
      crushLoop g.numberList = some (L.map fun U => U.2.numberList) ∧
      (∀ U ∈ L, IsLoopPiece n U ∧ ∀ S : Set U.2.space, U.2.IsNormalSurface S →
        Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, U.2.IsVertexLink v S) ∧
      (Nonempty (g.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
        ∀ U ∈ L, Nonempty (U.2.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  classical
  have key : ∀ m, (crushRound^[m] (some [g.numberList]) = none ∧
        ¬ Nonempty (g.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∨
      ∃ L : List (Σ k, TetrahedralGluing (Fin k)),
        crushRound^[m] (some [g.numberList]) = some (L.map fun U => U.2.numberList) ∧
        (∀ U ∈ L, IsLoopPiece n U ∧
          (findNonLinkSphere U.2.numberList = none ∨ U.1 + m ≤ n)) ∧
        (Nonempty (g.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
          ∀ U ∈ L, Nonempty (U.2.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    intro m
    induction m with
    | zero => exact Or.inr ⟨[⟨n, g⟩], by simp, by simp [hg], by simp⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with ⟨e, h⟩ | ⟨L, e, hL, hiff⟩
      · exact Or.inl ⟨by rw [e]; rfl, h⟩
      rw [e]
      by_cases hc : ∀ U ∈ L, HasExactSmallCocycles U.2
      · right
        choose P h1 h2 h3 using fun U : {U // U ∈ L} =>
          exists_splitPiece hstep (hL U.1 U.2).1 (hc U.1 U.2)
        refine ⟨L.attach.flatMap P, ?_, fun V hV => ?_,
            hiff.trans ⟨fun h V hV => ?_, fun h U hU => ?_⟩⟩
        · have hall : ((L.map fun U => U.2.numberList).all hasExactSmallCocyclesList) = true :=
            List.all_eq_true.2 fun c hc' => by
              obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hc'
              exact (hasExactSmallCocyclesList_iff (g := U.2)).2 (hc U hU)
          simp only [crushRound, Option.bind_some, hall, cond_true, List.map_flatMap,
            List.flatMap_map, h1, Option.some.injEq]
          conv_lhs => rw [← List.attach_map_subtype_val L, List.flatMap_map]
        · obtain ⟨U, -, hU⟩ := List.mem_flatMap.1 hV
          obtain ⟨hp, ⟨rfl, hn⟩ | hlt⟩ := h2 U V hU
          · exact ⟨hp, Or.inl hn⟩
          · refine ⟨hp, ?_⟩
            rcases (hL U.1 U.2).2 with hn | hle
            · have hsplit := h1 U
              simp only [splitPiece, hn, Option.map_none, Option.getD_none] at hsplit
              obtain ⟨W, hW, hWV⟩ := List.map_eq_singleton_iff.1 hsplit
              rw [hW, List.mem_singleton] at hU
              exact Or.inl (by rw [hU, hWV]; exact hn)
            · exact Or.inr (by omega)
        · obtain ⟨U, -, hU⟩ := List.mem_flatMap.1 hV
          exact (h3 U).1 (h U.1 U.2) V hU
        · exact (h3 ⟨U, hU⟩).2 fun V hV =>
            h V (List.mem_flatMap.2 ⟨⟨U, hU⟩, List.mem_attach _ _, hV⟩)
      · left
        push Not at hc
        obtain ⟨U, hU, hU'⟩ := hc
        refine ⟨?_, fun h => hU' ?_⟩
        · have hall : ((L.map fun U => U.2.numberList).all hasExactSmallCocyclesList) = false :=
            Bool.eq_false_iff.2 fun h => hU' ((hasExactSmallCocyclesList_iff (g := U.2)).1
              (List.all_eq_true.1 h _ (List.mem_map.2 ⟨U, hU, rfl⟩)))
          simp [crushRound, hall]
        · obtain ⟨-, hcon, hM, -⟩ := (hL U hU).1
          exact (isSphereUnion_iff_of_connectedSpace.2 (hiff.1 h U hU)).hasExactSmallCocycles
            (U.2.hasNoReversedEdge_of_isClosedManifold hM)
  rw [crushLoop, TetrahedralGluing.headI_numberList]
  rcases key (n + 1) with h | ⟨L, e, hL, hiff⟩
  · exact Or.inl h
  · refine Or.inr ⟨L, e, fun U hU => ⟨(hL U hU).1, ?_⟩, hiff⟩
    obtain ⟨⟨-, -, hM, -⟩, hn | hle⟩ := hL U hU
    · exact forall_normalSphere_isVertexLink_of_find
        (U.2.hasNoReversedEdge_of_isClosedManifold hM) hn
    · omega

end NormalSurfaces
