/-
Closed tangles drawn again with another word of the same morphism.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists
import Canon.Lemmas.Kontsevich.Combinatorial.DrawsMarks
import Canon.Lemmas.Kontsevich.Combinatorial.InsertMarks
import Canon.Lemmas.Kontsevich.Combinatorial.WordEq
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.Rotate

/-!
# Drawing a link again

A closed tangle may be replaced by one that reads any other word with the same morphism, keeping
the blackboard numbers and, component by component, the link.  The word of a drawn diagram is the
word of the tangle that it draws, so every framed link has a diagram in which only strands of
opposite directions cross.

## Main results

* `SkeinStructure.LoopExpansion.exists_isMorseWord_of_wordEq`: the closed tangle of the other word.
* `SkeinStructure.LoopExpansion.isMorseWord_slabWord`: the word of a drawn tangle.
* `SkeinStructure.LoopExpansion.exists_presents_hasOppositeCrossings`.
-/

open Set TangleB Autonomous.WordCat
open scoped Manifold

namespace SkeinStructure.LoopExpansion

section Words

open Kontsevich

section Plat

open Kontsevich.Plat

/-- **Another word, the same link.** A closed tangle that reads a word has, for every word with
the same morphism, a closed tangle that reads that word, with the same blackboard numbers and,
component by component, the same link up to isotopy. -/
theorem exists_isMorseWord_of_wordEq {k : ℕ} {T : TangleB 0 k}
    {W W' : List (Slab RibbonCat.sig)} (hW : T.IsMorseWord W) (e : WordEq [] [] W W') :
    ∃ T' : TangleB 0 k, T'.IsMorseWord W' ∧
      (∀ c, boardNumber T' (Sum.inr c) = boardNumber T (Sum.inr c)) ∧
      (circleLink3 T).IsotopicB (circleLink3 T') := by
  obtain ⟨hp, hp', e⟩ := e
  have hnil : ∀ {n : ℕ} (U : TangleB 0 n), U.botWord = [] ∧ U.topWord = [] := fun U =>
    ⟨TangleB.faceWord_of_no_arcs _ false, TangleB.faceWord_of_no_arcs _ true⟩
  have harcs : ∀ {a n : ℕ} {U : FramedTangleB a n}, U.HasEnds [] [] → a = 0 := by
    rintro a n U ⟨hbot, htop⟩
    have h : U.toTangleB.topWord.length + U.toTangleB.botWord.length = 2 * a :=
      U.toTangleB.length_topWord_add_length_botWord
    rw [show U.toTangleB.botWord = [] from hbot, show U.toTangleB.topWord = [] from htop] at h
    simp at h
    omega
  obtain ⟨a, c, S, hSb, hSv, hSe, hSW⟩ := TangleB.exists_isMorseWord_of_isPath W hp
  obtain rfl := harcs hSe
  obtain rfl : k = c := card_eq_of_isWordIn_of_isMorseWord hW List.nodup_nil hW hSb hSv hSW
  obtain ⟨a, c, S', hS'b, hS'v, hS'e, hS'W⟩ := TangleB.exists_isMorseWord_of_isPath W' hp'
  obtain rfl := harcs hS'e
  obtain rfl : k = c := by
    have hcls : FramedHom.stacking.wordClass W hp = FramedHom.stacking.wordClass W' hp' :=
      ((FramedHom.stacking.real_ofWord W hp).symm.trans (congrArg _ e)).trans
        (FramedHom.stacking.real_ofWord W' hp')
    have hcast : ∀ {n : ℕ} {U : FramedTangleB 0 n} {v u : List Bool}
        {V : List (Slab RibbonCat.sig)} (_ : v = []) (_ : u = []) (h : IsPath v V u)
        (h' : IsPath [] V []), (FramedHom.stacking.wordClass V h).IsClassOf U →
        (FramedHom.stacking.wordClass V h').IsClassOf U := by
      rintro n U v u V rfl rfl h h' hc
      exact hc
    have hc := hcast (hnil _).1 (hnil _).2 _ hp
      (FramedHom.Stacking.isClassOf_wordClass_of_isBlackboard FramedHom.stacking hSb hSv hSW)
    have hc' := hcast (hnil _).1 (hnil _).2 _ hp'
      (FramedHom.Stacking.isClassOf_wordClass_of_isBlackboard FramedHom.stacking hS'b hS'v hS'W)
    exact ((hcls ▸ hc).components hc').2
  obtain ⟨τ, hτ, hiso⟩ :=
    Plat.exists_perm_of_ofWord_eq List.nodup_nil List.nodup_nil hW hS'W hp hp' e
  have himm : S'.toTangleB.IsProjImmersed := fun j hj => hS'W.proj_ne_zero hj
  have horiented : S'.toTangleB.orientedCarrier =
      (S'.renumberCircles τ).toTangleB.orientedCarrier := by
    ext q
    simp only [TangleB.orientedCarrier, FramedTangleB.renumberCircles, mem_union, mem_ofPred_eq]
    exact or_congr Iff.rfl
      ⟨fun ⟨j, r⟩ => ⟨τ.symm j, by simpa using r⟩, fun ⟨j, r⟩ => ⟨τ j, r⟩⟩
  have hW'' : (S'.renumberCircles τ).toTangleB.IsMorseWord W' :=
    hS'W.of_orientedCarrier_eq rfl rfl horiented
  refine ⟨_, hW'', fun j => ?_, ?_⟩
  · rw [boardNumber_renumberCircles S' τ himm fun j hj => hW''.proj_ne_zero hj]
    simpa [markSum] using hτ j
  · have h₁ : T.circleLink.IsotopicB (S'.renumberCircles τ).toTangleB.circleLink := by
      have := hiso.reindex τ
      rw [Knot.Link.reindex_reindex,
        show τ.symm * τ = 1 from Equiv.ext fun j => τ.symm_apply_apply j,
        Knot.Link.reindex_one] at this
      exact this.trans (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun j t => rfl))
    exact h₁.map ofBoxSpace ofBoxSpace.contDiff.contMDiff ofBoxSpace_injective fun x => by
      rw [mfderiv_eq_fderiv, ofBoxSpace.fderiv]; exact ofBoxSpace_injective

end Plat

section ParenthesizedDiagram

open Kontsevich.ParenthesizedDiagram

variable {k : ℕ} {D : ParenthesizedDiagram k}

/-- **The word of a drawn tangle** is the word of the slabs of its diagram. -/
theorem isMorseWord_slabWord {T : TangleB 0 k} (hT : D.Draws T) :
    T.IsMorseWord D.slabWord := by
  obtain ⟨z, hz, hout, hlev⟩ := hT
  set n := D.levels.length
  have hjet : ∀ j ∈ T.jets, j.1 ∈ T.carrier := fun j hj => by
    rw [carrier_eq_image_jets]
    exact ⟨j, hj, rfl⟩
  have hanti : ∀ i ≤ n, z n ≤ z i := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih => exact ih.trans (hz j hj).le
  have hlow : ∀ d, d ≤ n → T.IsWordIn 0 T.width (z n - 1) (z (n - d)) []
      (((List.range n).drop (n - d)).map D.window).reverse.flatten := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.sub_zero, List.drop_of_length_le (by simp)]
      refine ⟨[], [], List.Pairwise.nil, by simp, .nil, rfl, fun y hy _ =>
        ⟨T.exists_isLevelWord_of_alone fun j hj hjz => ?_,
          fun _ h => absurd h List.not_mem_nil⟩⟩
      exact absurd (hjz ▸ (hout _ (hjet j hj)).1) (not_lt.2 hy.2)
    | succ d ih =>
      intro hd
      have hj : n - (d + 1) < n := by omega
      have hsucc : n - (d + 1) + 1 = n - d := by omega
      have h := (hlev ⟨n - (d + 1), hj⟩).2.1
      rw [hsucc] at h
      have h1 := hz (n - (d + 1)) hj
      rw [hsucc] at h1
      have hw : D.window (n - (d + 1)) =
          (D.slab (n - (d + 1)) (D.levels[n - (d + 1)]'hj)).toList := by
        simp [ParenthesizedDiagram.window, List.getElem?_eq_getElem hj]
      rw [List.drop_eq_getElem_cons (by simpa using hj), hsucc, List.map_cons, List.reverse_cons,
        List.flatten_append, List.flatten_singleton, List.getElem_range, hw]
      exact (ih (Nat.le_of_succ_le hd)).append
        ((sub_one_lt (z n)).le.trans (hanti _ (by omega))) h1.le h
  have hw := hlow n le_rfl
  rw [Nat.sub_self, List.drop_zero] at hw
  refine hw.rewindow (fun p hp _ _ => ?_) (fun p hp _ _ => ?_) (by simp)
  · rw [carrier_eq_image_jets] at hp
    obtain ⟨j, (⟨i, -⟩ | ⟨i, t, rfl⟩), rfl⟩ := hp
    · exact i.elim0
    · exact ⟨(T.circle_mem_openBox i t).2.2.2.2.1, (T.circle_mem_openBox i t).2.2.2.2.2⟩
  · exact ⟨((sub_one_lt _).trans (hout p hp).1).le, (hout p hp).2.le⟩

/-- The strands at a crossing of a diagram whose word has only opposite crossings have opposite
directions. -/
theorem isUp_ne_of_hasOppositeCrossings
    (hD : SkeinStructure.LoopExpansion.HasOppositeCrossings D.slabWord)
    {j : ℕ} (hj : j < D.levels.length) {pos : Bool} {t : FreeMagma Unit} {i : ℕ} {hi : i < t.length}
    (hl : D.levels[j] = .crossing pos t i (hi := hi)) :
    D.isUp (j + 1, i + 1) = !D.isUp (j + 1, i) := by
  have hmem : (⟨(D.signs j).take i, .box (pos, !D.isUp (j + 1, i), !D.isUp (j + 1, i + 1)),
      (D.signs j).drop (i + 2)⟩ : Slab RibbonCat.sig) ∈ D.slabWord := by
    rw [slabWord, List.mem_flatten]
    refine ⟨D.window j, List.mem_reverse.2 (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩), ?_⟩
    simp [ParenthesizedDiagram.window, List.getElem?_eq_getElem hj, hl, slab]
  have h := hD _ hmem _ _ _ rfl
  cases h1 : D.isUp (j + 1, i) <;> cases h2 : D.isUp (j + 1, i + 1) <;> simp [h1, h2] at h ⊢

end ParenthesizedDiagram

end Words

section Presentations

open Kontsevich

/-- **A diagram with opposite crossings.** Every framed link is presented by a diagram in which
only strands of opposite directions cross. -/
theorem exists_presents_hasOppositeCrossings {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    ∃ D : ParenthesizedDiagram k, D.Presents L ∧ HasOppositeCrossings D.slabWord := by
  obtain ⟨T₀, W, hW, hboard, hiso⟩ := exists_isMorseWord_boardNumber_eq L
  have hp : IsPath (S := RibbonCat.sig) [] W [] := by
    have := hW.isPath
    rwa [show T₀.botWord = [] from TangleB.faceWord_of_no_arcs _ false,
      show T₀.topWord = [] from TangleB.faceWord_of_no_arcs _ true] at this
  obtain ⟨W', e, hW'⟩ := exists_wordEq_hasOppositeCrossings hp
  obtain ⟨T, hT, hboard', hiso'⟩ := exists_isMorseWord_of_wordEq hW e
  obtain ⟨D, hD⟩ := ParenthesizedDiagram.exists_draws hT
  refine ⟨D, ⟨fun c => ?_, T, circleLink3 T, hD, fun c t => ofBoxSpace_apply _,
    hiso.trans hiso'⟩, ?_⟩
  · have h := hD.selfWrithe_eq_boardNumber hT c
    rw [hboard', hboard] at h
    exact_mod_cast h.symm
  · exact (isMorseWord_slabWord hD).unique hT ▸ hW'

end Presentations

end SkeinStructure.LoopExpansion
