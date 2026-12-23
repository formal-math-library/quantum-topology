/-
Diagrams that differ in the kinds of crossings of bundles.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.SwitchedPlat
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowPlaces
import Canon.Lemmas.SkeinStructure.LoopExpansion.Ring.Value

/-!
# Diagrams that differ in the kinds of crossings of bundles

A diagram with other kinds of crossings has the edges and the closed curves of the diagram.  The
edges through a bundle of a run of levels inside bundles are the edges through its places above
the run.

## Main results

* `SkeinStructure.NullType.combinatorialIntegral_withPos`: the integral with other kinds.
* `SkeinStructure.NullType.numMaxima_withPos`: the numbers of maxima are kept.
* `SkeinStructure.NullType.selfWrithe_withPos_eq`: the self-writhes, when only crossings of two
  components change.
* `SkeinStructure.NullType.edge_eq_of_append`: the edges through a run between two others.
-/

open StrandChord StrandChord.SlicedPlat GradedCompletion
open StrandChord.CompletedChordAlgebra
open Kontsevich (Level ParenthesizedDiagram)
open Kontsevich.Level.Shape SkeinStructure.LoopExpansion
open ChordDiagram (Space)

noncomputable section

namespace SkeinStructure.NullType

variable {k : ℕ}

/-- A strand of the diagram with other kinds of crossings is on the component of its point. -/
theorem componentOf_withPosStrand (D : ParenthesizedDiagram k) (b : ℕ → Bool) (s : D.Strand) :
    (withPos D b).componentOf ((withPosStrand D b).symm s) = D.componentOf s :=
  ((withPos D b).componentOf_eq_iff _ _).2 ((D.componentOf_eq_iff s _).1 rfl)

/-- Other kinds of crossings keep the numbers of maxima. -/
theorem numMaxima_withPos (D : ParenthesizedDiagram k) (b : ℕ → Bool) (c : Fin k) :
    (withPos D b).numMaxima c = D.numMaxima c := by
  have hlen : (withPos D b).levels.length = D.levels.length := by
    rw [levels_withPos D b, List.length_mapIdx]
  have hfin : List.finRange (withPos D b).levels.length =
      (List.finRange D.levels.length).map (Fin.cast hlen.symm) :=
    List.ext_getElem (by simp [hlen]) fun i _ _ => by simp
  unfold ParenthesizedDiagram.numMaxima
  rw [hfin, List.countP_map]
  refine List.countP_congr fun j _ => ?_
  simp only [Function.comp_apply, Fin.getElem_fin, Fin.val_cast, levels_withPos D b,
    List.getElem_mapIdx, walk_withPos]
  cases D.levels[(j : ℕ)] <;> rfl

/-- **Self-writhes with other kinds of crossings**, when every changed crossing joins two
components. -/
theorem selfWrithe_withPos_eq (D : ParenthesizedDiagram k) (b : ℕ → Bool)
    (h : ∀ (j : ℕ) (hj : j < D.levels.length) (pos : Bool) (t : FreeMagma Unit) (i : ℕ)
      (hi : i < t.length), D.levels[j] = .crossing pos t i (hi := hi) → b j ≠ pos →
      ∀ c, ¬((j, i) ∈ D.walk c ∧ (j, i + 1) ∈ D.walk c))
    (c : Fin k) : (withPos D b).selfWrithe c = D.selfWrithe c := by
  have hlen : (withPos D b).levels.length = D.levels.length := by
    rw [levels_withPos D b, List.length_mapIdx]
  unfold ParenthesizedDiagram.selfWrithe
  refine congrArg List.sum (List.ext_getElem (by simp [hlen]) fun j h₁ h₂ => ?_)
  have hj : j < D.levels.length := by simpa using h₂
  simp only [List.getElem_ofFn, Fin.getElem_fin, Fin.val_cast, levels_withPos D b,
    List.getElem_mapIdx]
  cases hl : D.levels[j] with
  | crossing pos t i =>
    show (withPos D b).selfSign c j (.crossing (b j) t i) = D.selfSign c j (.crossing pos t i)
    rcases eq_or_ne (b j) pos with e | e
    · rw [e]
      simp [ParenthesizedDiagram.selfSign]
    · simp [ParenthesizedDiagram.selfSign, if_neg (h j hj pos t i _ hl e c)]
  | cap t i => rfl
  | cup t i => rfl
  | move => rfl

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- **The integral with other kinds of crossings** on the edges of the diagram. -/
theorem combinatorialIntegral_withPos (D : ParenthesizedDiagram k) (b : ℕ → Bool)
    (h : IsAssociator R Φ) (p : Fin k → D.Strand) (hp : ∀ c, D.componentOf (p c) = c) (d : ℕ) :
    ((withPos D b).combinatorialIntegral Φ d : Space R k) =
      ChordAlgebra.closures R (D.isBase_pairBelow p hp).comp
        (StrandChord.Plat.order D.platPerm fun c => D.pairBelow (p c))
        (component (ChordAlgebra.degreePart R _) d (glue R (fun a => (a, 0)) StrandChord.Plat.isUp
          (steps h (2 * D.maxima) (withPos D b).levels D.dirs 0).left.val)) := by
  set p' : Fin k → (withPos D b).Strand := fun c => (withPosStrand D b).symm (p c)
  have hp' : ∀ c, (withPos D b).componentOf (p' c) = c := fun c =>
    (componentOf_withPosStrand D b (p c)).trans (hp c)
  rw [combinatorialIntegral_eq_closures_steps _ h p' hp' d]
  have key : ∀ (n : ℕ) (τ : Equiv.Perm (Fin (2 * n))) (f : Fin k → Fin n)
      (hf : StrandChord.Plat.IsBase τ f), n = D.maxima →
      τ = prefixPerm (2 * n) D.levels D.dirs 0 D.levels.length →
      (∀ c, (f c).val = (D.pairBelow (p c)).val) →
      ChordAlgebra.closures R hf.comp (StrandChord.Plat.order τ f)
          (component (ChordAlgebra.degreePart R _) d (glue R (fun a => (a, 0))
            StrandChord.Plat.isUp (steps h (2 * n) (withPos D b).levels D.dirs 0).left.val)) =
        ChordAlgebra.closures R (D.isBase_pairBelow p hp).comp
          (StrandChord.Plat.order D.platPerm fun c => D.pairBelow (p c))
          (component (ChordAlgebra.degreePart R _) d (glue R (fun a => (a, 0))
            StrandChord.Plat.isUp
            (steps h (2 * D.maxima) (withPos D b).levels D.dirs 0).left.val)) := by
    rintro n τ f hf rfl hτ hf₀
    obtain rfl : τ = D.platPerm := hτ
    obtain rfl : f = fun c => D.pairBelow (p c) := funext fun c => Fin.ext (hf₀ c)
    rfl
  have hlen : (withPos D b).levels.length = D.levels.length := by
    rw [levels_withPos D b, List.length_mapIdx]
  have hdead : ∀ j, deadAt (withPos D b).levels 0 j = deadAt D.levels 0 j := fun j => by
    rw [levels_withPos D b, deadAt_mapIdx_withPos]
  have hprefix : ∀ N j, prefixPerm N (withPos D b).levels (withPos D b).dirs 0 j =
      prefixPerm N D.levels D.dirs 0 j := fun N j => by
    rw [dirs_withPos D b, levels_withPos D b, prefixPerm_mapIdx_withPos]
  have hτ : (withPos D b).platPerm =
      prefixPerm (2 * (withPos D b).maxima) D.levels D.dirs 0 D.levels.length := by
    rw [← hlen, ← hprefix]
    rfl
  -- the pair under a point is the same number in both diagrams
  have hpair : ∀ (n : ℕ), n = D.maxima → ∀ (x : Fin (2 * n)) (s : D.Strand),
      x.val = (D.edgePlace s).val →
      (StrandChord.Plat.slot ((prefixPerm (2 * n) D.levels D.dirs 0 D.levels.length).symm
        (prefixPerm (2 * n) D.levels D.dirs 0 s.1.1 x))).val = (D.pairBelow s).val := by
    rintro n rfl x s hx
    obtain rfl : x = D.edgePlace s := Fin.ext hx
    rfl
  rw [dirs_withPos D b]
  refine key _ _ _ _ (maxima_withPos D b) hτ fun c => ?_
  rw [← hpair _ (maxima_withPos D b) ((withPos D b).edgePlace (p' c)) (p c) (by
    change 2 * deadAt _ 0 _ + _ = 2 * deadAt _ 0 _ + _
    rw [hdead]
    rfl)]
  unfold ParenthesizedDiagram.pairBelow ParenthesizedDiagram.edge ParenthesizedDiagram.toTop
  rw [hτ, hprefix]
  rfl

/-- **The edges through a run of levels inside bundles** are those through the places of the
bundles above the run, moved by the run. -/
theorem edge_eq_of_append (D : ParenthesizedDiagram k) {m : ℕ} {a : Fin m → ℕ}
    {pre bl post : List Level.Shape} (hD : D.levels = pre ++ (bl ++ post))
    (hbl : ∀ l ∈ bl, InBundle a l) {r : ℕ} (hr : r ≤ bl.length) {s : D.Strand}
    (hs : s.1.1 = pre.length + r) :
    ∃ x : Fin (2 * D.maxima), x.val = 2 * D.dead pre.length + s.1.2 ∧
      D.edge s = D.toTop pre.length
        (prefixPerm (2 * D.maxima) bl (D.dirs.drop pre.length) (D.dead pre.length) r x) := by
  have hdead : D.dead (pre.length + r) = D.dead pre.length := by
    unfold ParenthesizedDiagram.dead
    rw [hD, deadAt_append_add, deadAt_append pre _ 0 le_rfl, deadAt_append bl post _ hr,
      deadAt_of_inBundle hbl]
  have htop : D.toTop (pre.length + r) = D.toTop pre.length *
      prefixPerm (2 * D.maxima) bl (D.dirs.drop pre.length) (D.dead pre.length) r := by
    unfold ParenthesizedDiagram.toTop ParenthesizedDiagram.dead
    rw [hD, prefixPerm_append_add, prefixPerm_append _ pre _ _ _ le_rfl,
      deadAt_append pre _ 0 le_rfl, prefixPerm_append _ bl post _ _ hr]
  refine ⟨D.edgePlace s, ?_, ?_⟩
  · show 2 * D.dead s.1.1 + s.1.2 = _
    rw [hs, hdead]
  · unfold ParenthesizedDiagram.edge
    rw [hs, htop]
    rfl

end SkeinStructure.NullType

end
