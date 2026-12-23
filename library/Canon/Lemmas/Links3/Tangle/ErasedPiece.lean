/-
Erasing crossings in a planar part of a tangle diagram.
-/
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Links3.Tangle.ErasedCrossings
import Canon.Lemmas.Links3.Tangle.PlanarPiece

/-!
# Erasing crossings in a planar part of a diagram

If crossings of a tangle diagram are erased that lie in a planar part of the diagram, then both
diagrams arise from planar diagrams by joining the same end points, and one of the planar diagrams
is the other with the crossings erased.

## Main result

* `Published3.Links.TangleMoves.IsPiece.exists_joinsEnds_of_erases`: the two planar diagrams.
-/

open TangleB RawPD Diagram Published3.TangleCode

namespace Published3.Links.TangleMoves

variable {a b k l : ℕ}

/-- After strands have been pulled straight, an arc is still directed away from one of its ends. -/
theorem out_straightened {D : RawPD a b} (o : D.Orientation) (cs : List D.Crossing) (u : D.Dart) :
    o.out (D.straightened cs u) = !o.out u := by
  induction cs generalizing u with
  | nil => exact o.out_edge u
  | cons c cs ih =>
    exact detach_marking o.out (detach_marking o.out ih (o.out_opp (c, 0))) (o.out_opp (c, 1)) u

/-- The directions of the strands of a diagram are directions of the strands after crossings have
been erased. -/
def erasedOrientation {D' D : RawPD a b} {cs : List D'.Crossing} {f : D.Crossing → D'.Crossing}
    {r : D.Crossing → ZMod 4} (h : D'.ErasesVia cs D f r) (o : D'.Orientation) :
    D.Orientation where
  out u := o.out (dartMap f r u)
  out_edge u := by rw [← h.2.2.2.1, out_straightened]
  out_opp x := by
    refine Eq.trans ?_ (o.out_opp (f x.1, x.2 + r x.1))
    exact congrArg (fun i => o.out (Sum.inl (f x.1, i))) (add_right_comm x.2 2 (r x.1))
  loopDir _ := true

/-- **Erasing crossings of the first of two codes side by side.** -/
theorem erasesVia_beside {S S₀ : RawPD k 0} (T : RawPD l 0) {cs : List S.Crossing}
    {f : S₀.Crossing → S.Crossing} {r : S₀.Crossing → ZMod 4} (h : S.ErasesVia cs S₀ f r) :
    (beside S T).ErasesVia (cs.map (Fin.castAdd T.numCrossings)) (beside S₀ T)
      (Fin.append (fun x => Fin.castAdd T.numCrossings (f x)) (Fin.natAdd S.numCrossings))
      (Fin.append r fun _ => 0) := by
  obtain ⟨hl, hf, hmem, he, ho⟩ := h
  set F : (beside S₀ T).Crossing → (beside S T).Crossing :=
    Fin.append (fun x => Fin.castAdd T.numCrossings (f x)) (Fin.natAdd S.numCrossings)
  set R : (beside S₀ T).Crossing → ZMod 4 := Fin.append r fun _ => 0
  have hFl (c : S₀.Crossing) :
      F (Fin.castAdd T.numCrossings c) = Fin.castAdd T.numCrossings (f c) := Fin.append_left _ _ c
  have hFr (c : T.Crossing) : F (Fin.natAdd S₀.numCrossings c) = Fin.natAdd S.numCrossings c :=
    Fin.append_right _ _ c
  have hRl (c : S₀.Crossing) : R (Fin.castAdd T.numCrossings c) = r c := Fin.append_left _ _ c
  have hRr (c : T.Crossing) : R (Fin.natAdd S₀.numCrossings c) = 0 := Fin.append_right _ _ c
  -- the ends of arcs
  have hι (v : S₀.Dart ⊕ T.Dart) : dartMap (D := beside S₀ T) (D' := beside S T) F R
      (besideEquiv S₀ T v) = besideEquiv S T (Sum.map (dartMap f r) id v) := by
    rcases v with (⟨c, i⟩ | p | p) | (⟨c, i⟩ | p | p)
    · exact congrArg₂ (fun x j => Sum.inl (x, i + j)) (hFl c) (hRl c)
    · rfl
    · exact p.elim0
    · exact (congrArg₂ (fun x j => Sum.inl (x, i + j)) (hFr c) (hRr c)).trans
        (congrArg (fun j => Sum.inl (Fin.natAdd S.numCrossings c, j)) (add_zero i))
    · rfl
    · exact p.elim0
  -- pulling the strands straight
  let φ (u : S.Dart) : (beside S T).Dart := besideEquiv S T (Sum.inl u)
  have hp : (strandPairs (cs.map (Fin.castAdd T.numCrossings)).reverse).map
      (Prod.map (Sum.inl : _ → (beside S T).Dart) Sum.inl) =
        ((strandPairs cs.reverse).map (Prod.map Sum.inl Sum.inl)).map (Prod.map φ φ) := by
    rw [← List.map_reverse, List.map_map]
    exact (congrArg _ (strandPairs_map _ _)).trans (List.map_map ..)
  have hs := straightened_eq (beside S T) (cs.map (Fin.castAdd T.numCrossings))
  have hs₀ := straightened_eq S cs
  obtain ⟨k₁, k₂⟩ := cutPairs_semiconj ((besideEquiv S T).injective.comp Sum.inl_injective)
    ((strandPairs cs.reverse).map (Prod.map Sum.inl Sum.inl)) (e := S.edge)
    (e' := (beside S T).edge) (fun u => edge_besideEquiv S T (Sum.inl u))
  have hst (v : S.Dart ⊕ T.Dart) :
      (beside S T).straightened (cs.map (Fin.castAdd T.numCrossings)) (besideEquiv S T v) =
        besideEquiv S T (Sum.map (S.straightened cs) T.edge v) := by
    refine (congrFun hs.1 _).trans
      ((congrArg (fun l => cutPairs (beside S T).edge l (besideEquiv S T v)) hp).trans ?_)
    rcases v with u | u
    · rw [hs₀.1]
      exact k₁ u
    · have hne (u : T.Dart) : besideEquiv S T (Sum.inr u) ∉ pairPoints
          (((strandPairs cs.reverse).map (Prod.map Sum.inl Sum.inl)).map (Prod.map φ φ)) := by
        rw [pairPoints_map]
        simp [φ]
      refine (cutPairs_of_notMem (beside S T).edge_edge (hne u) ?_).trans
        (edge_besideEquiv S T (Sum.inr u))
      rw [edge_besideEquiv]
      exact hne _
  refine ⟨?_, ?_, fun c => ?_, fun u => ?_, ?_⟩
  · refine Eq.trans ?_ (congrArg (S.loops + T.loops + ·)
      (hs.2.trans ((congrArg (cutCount (beside S T).edge) hp).trans (k₂.trans hs₀.2.symm))).symm)
    exact (congrArg (· + T.loops) hl).trans (Nat.add_right_comm _ _ _)
  · exact Fin.append_injective_iff.2 ⟨(Fin.castAdd_injective _ _).comp hf, Fin.natAdd_injective _ _,
      fun x y h => Sum.inl_ne_inr (finSumFinEquiv.injective h)⟩
  · refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · refine (List.mem_map_of_injective (Fin.castAdd_injective _ _)).trans ((hmem c).trans
        ⟨fun h x => Fin.addCases (fun x h' => ?_) (fun x h' => ?_) x,
          fun h x hx => h _ ((hFl x).trans (congrArg _ hx))⟩)
      · exact h x (Fin.castAdd_injective _ _ ((hFl x).symm.trans h'))
      · exact Sum.inr_ne_inl (finSumFinEquiv.injective ((hFr x).symm.trans h'))
    · refine ⟨fun h => ?_, fun h => absurd (hFr c) (h _)⟩
      obtain ⟨y, -, hy⟩ := List.mem_map.1 h
      exact absurd (finSumFinEquiv.injective hy) Sum.inl_ne_inr
  · obtain ⟨v, rfl⟩ := (besideEquiv S₀ T).surjective u
    rw [edge_besideEquiv, hι, hι, hst]
    rcases v with v | v
    · exact congrArg (fun u => besideEquiv S T (Sum.inl u)) (he v)
    · rfl
  · rintro ⟨c, i⟩
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · refine (congrArg₂ (fun x j => (beside S T).isOver (x, i + j)) (hFl c) (hRl c)).trans ?_
      exact (isOver_beside_left S T _ _).trans
        ((ho (c, i)).trans (isOver_beside_left S₀ T c i).symm)
    · refine (congrArg₂ (fun x j => (beside S T).isOver (x, i + j)) (hFr c) (hRr c)).trans ?_
      refine (isOver_beside_right S T _ _).trans (Eq.trans ?_ (isOver_beside_right S₀ T c i).symm)
      exact congrArg (fun j => T.isOver (c, j)) (add_zero i)

/-- **Erasing crossings in a planar part of a diagram.**  Let the planar code `S` be a part of the
diagram `Y`, without closed components and with all end points joined to crossings, let `S₀` be `S`
with some crossings erased, and let `X` be `Y` with the same crossings erased.  Then, for some
planar code `T`, the diagram `X` arises from `S₀` and `T` side by side by joining end points, and
`Y` arises from `S` and `T` in the same way. -/
theorem IsPiece.exists_joinsEnds_of_erases {X Y : Σ D : RawPD a b, D.Orientation} {S S₀ : RawPD k 0}
    {f : S.Crossing → Y.1.Crossing} {r : S.Crossing → ZMod 4} {F : S.Dart → Y.1.Dart}
    (h : IsPiece Y.1 S f r F) (hS : ∀ q, ∃ x, S.edge (Sum.inr q) = Sum.inl x) (hl : S.loops = 0)
    {cs : List S.Crossing} (hcs : cs.Nodup) {f₀ : S₀.Crossing → S.Crossing}
    {s₀ : S₀.Crossing → ZMod 4} (h₀ : S.ErasesVia cs S₀ f₀ s₀)
    (hX : Y.1.ErasesCarrying (cs.map f) X.1 Y.2.out X.2.out) :
    ∃ (m : ℕ) (T : RawPD m 0) (o : (beside S T).Orientation) (o₀ : (beside S₀ T).Orientation)
      (L : List ((Fin (k + m) ⊕ Fin 0) × (Fin (k + m) ⊕ Fin 0)))
      (g : Fin a ⊕ Fin b → Fin (k + m) ⊕ Fin 0), T.IsPlanar ∧
        (beside S T).ErasesCarrying (cs.map (Fin.castAdd T.numCrossings)) (beside S₀ T) o.out
          o₀.out ∧ (∀ i, o₀.loopDir i = true) ∧ (∀ i, o.loopDir i = true) ∧
        JoinsEnds (beside S₀ T) L g X.1 o₀.out X.2.out ∧
        JoinsEnds (beside S T) L g Y.1 o.out Y.2.out := by
  obtain ⟨m, T, o', L, g, e, r', hT, hL, hg, hLg, hj, ho, he⟩ :=
    h.exists_joinsVia_beside hS hl Y.2
  have hv := erasesVia_beside T h₀
  let o : (beside S T).Orientation := { o' with loopDir := fun _ => true }
  have hcs' : (cs.map f).map e = cs.map (Fin.castAdd T.numCrossings) := by
    rw [List.map_map]
    exact List.map_congr_left fun c _ => congrArg Prod.fst (he (c, 0))
  have hE : (beside S T).ErasesCarrying (cs.map (Fin.castAdd T.numCrossings)) (beside S₀ T) o.out
      (erasedOrientation hv o).out := ⟨_, _, hv, fun _ => rfl⟩
  have hE' : (beside S T).ErasesCarrying ((cs.map f).map e) (beside S₀ T) o.out
      (erasedOrientation hv o).out := by
    rw [hcs']
    exact hE
  exact ⟨m, T, o, erasedOrientation hv o, L, g, hT, hE, fun _ => rfl, fun _ => rfl,
    hj.joinsEnds hL hg hLg ho (hcs.map h.injective) hE' hX, ⟨hL, hg, hLg, e, r', hj, ho⟩⟩

end Published3.Links.TangleMoves
