/-
Singular knots as closures of singular braids: their chord diagrams.
-/
import Canon.Lemmas.ChordDiagram.OfSingularBraid
import Canon.Lemmas.StrandChord.ClosureMarked
import Canon.Lemmas.Vassiliev.SingularAlexanderChord

/-!
# The chord diagram of a singular knot and that of a singular braid

Every singular knot is the closure of a singular braid, and its chord diagram is obtained from
the horizontal chord diagram of the singular braid by joining the strands to one closed curve in
the way in which the braid does
(`SharedLemmasB.SingularBraidClosure.exists_closure_chordDiagram_eq`).

## Main definitions

* `SharedLemmasB.SingularBraidClosure.onStrands R n`: horizontal chord diagrams as chord diagrams
  on `n` strands.
* `SharedLemmasB.SingularBraidClosure.singularBraid w`: the singular braid of a marked braid word.
-/

open scoped Manifold ContDiff

namespace SharedLemmasB.SingularBraidClosure

open Braid StrandChord ChordDiagram PolyLink Knot

variable (R : Type*) [CommRing R] {n k : ℕ}

/-- The horizontal chord diagrams on `n` strands as chord diagrams on these strands. -/
noncomputable def onStrands (n : ℕ) : HorizontalAlgebra R n →ₐ[R] ChordAlgebra R (Fin n) :=
  HorizontalAlgebra.liftFamily (fun i j => ChordAlgebra.of R (Fin n) (Diagram.chord i j))
    (fun i j => by
      rcases eq_or_ne i j with rfl | h
      · rfl
      · rw [Diagram.chord_comm h])
    (fun _ _ _ h₁ h₂ h₃ => ChordAlgebra.of_chord_mul_add h₁ h₂ h₃)
    (fun _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ => ChordAlgebra.of_chord_mul_comm h₁ h₂ h₃ h₄ h₅ h₆)

/-- The diagram with one chord between the strands `i` and `j`. -/
theorem onStrands_chord (i j : Fin n) (h : i ≠ j) :
    onStrands R n (HorizontalAlgebra.chord R i j h) =
      ChordAlgebra.of R (Fin n) (Diagram.chord i j) :=
  HorizontalAlgebra.liftFamily_chord _ _ _ _ i j h

/-- A permutation of the strands acts in the same way on both sides. -/
theorem onStrands_permute (π : Equiv.Perm (Fin n)) (a : HorizontalAlgebra R n) :
    onStrands R n (HorizontalAlgebra.permute R π a) =
      ChordAlgebra.pull R (fun c => some (π.symm c)) (onStrands R n a) := by
  have h : (onStrands R n).comp (HorizontalAlgebra.permute R π) =
      (ChordAlgebra.pull R fun c => some (π.symm c)).comp (onStrands R n) := by
    refine HorizontalAlgebra.algHom_ext fun c => ?_
    obtain ⟨i, j, hij, rfl⟩ : ∃ i j, ∃ h : i ≠ j, c = Chord.mk i j h := by
      obtain ⟨c, hc⟩ := c
      induction c with
      | h i j => exact ⟨i, j, fun h => hc h, rfl⟩
    change onStrands R n (HorizontalAlgebra.permute R π (HorizontalAlgebra.chord R i j hij)) =
      ChordAlgebra.pull R _ (onStrands R n (HorizontalAlgebra.chord R i j hij))
    rw [HorizontalAlgebra.permute_chord, onStrands_chord, onStrands_chord,
      ChordAlgebra.pull_perm_of_chord R π hij]
  exact DFunLike.congr_fun h a

/-- The singular braid of a marked braid word: the letters with a mark are double points. -/
def singularBraid (w : MarkedWord n k) : SingularBraidMonoid n :=
  (w.map fun l => Sum.elim
    (fun b => SingularBraidMonoid.ofBraid n (if b then BraidGroup.σ l.1 else (BraidGroup.σ l.1)⁻¹))
    (fun _ => SingularBraidMonoid.τ l.1) l.2).prod

/-- The horizontal chord diagram of the singular braid of a marked word has one chord for each
letter with a mark, between the two strands that meet there. -/
theorem onStrands_chordDiagram (w : MarkedWord n k) :
    onStrands R n ((singularBraid w).chordDiagram R n) =
        ((MarkedWord.contacts w).map fun c =>
          ChordAlgebra.of R (Fin n) (Diagram.chord c.2.1 c.2.2)).prod ∧
      ∀ c ∈ MarkedWord.contacts w, c.2.1 ≠ c.2.2 := by
  induction w with
  | nil =>
    refine ⟨?_, fun c hc => absurd hc List.not_mem_nil⟩
    change onStrands R n (SingularBraidMonoid.chordDiagram R n 1) = 1
    rw [SingularBraidMonoid.chordDiagram_one, map_one]
  | cons l w ih =>
    obtain ⟨i, x⟩ := l
    obtain ⟨ih, hne⟩ := ih
    have hne' : ∀ c ∈ (MarkedWord.contacts w).map
        (MarkedWord.relabelC (BraidGroup.adjSwap n i)), c.2.1 ≠ c.2.2 := by
      intro c hc
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact fun h => hne c' hc' ((BraidGroup.adjSwap n i).injective h)
    have key : onStrands R n (HorizontalAlgebra.permute R (BraidGroup.adjSwap n i)
        ((singularBraid w).chordDiagram R n)) =
        (((MarkedWord.contacts w).map (MarkedWord.relabelC (BraidGroup.adjSwap n i))).map
          fun c => ChordAlgebra.of R (Fin n) (Diagram.chord c.2.1 c.2.2)).prod := by
      rw [onStrands_permute, ih, map_list_prod, List.map_map, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun c hc => ?_)
      exact ChordAlgebra.pull_perm_of_chord R _ (hne c hc)
    cases x with
    | inl b =>
      refine ⟨?_, hne'⟩
      have h : singularBraid ((i, Sum.inl b) :: w) = SingularBraidMonoid.ofBraid n
          (if b then BraidGroup.σ i else (BraidGroup.σ i)⁻¹) * singularBraid w := rfl
      have hp : BraidGroup.toPerm n (if b then BraidGroup.σ i else (BraidGroup.σ i)⁻¹) =
          BraidGroup.adjSwap n i := by
        cases b
        · exact BraidGroup.toPerm_σ_inv i
        · exact BraidGroup.toPerm_σ i
      rw [h, SingularBraidMonoid.chordDiagram_ofBraid_mul, hp, key]
      rfl
    | inr j =>
      refine ⟨?_, fun c hc => ?_⟩
      · have h : singularBraid ((i, Sum.inr j) :: w) =
            SingularBraidMonoid.τ i * singularBraid w := rfl
        rw [h, SingularBraidMonoid.chordDiagram_mul, SingularBraidMonoid.chordDiagram_τ,
          SingularBraidMonoid.toPerm_τ, BraidGroup.toPerm_σ, map_mul, key, onStrands_chord]
        rfl
      · rcases List.mem_cons.mp hc with rfl | hc
        · intro h
          have h' : i.val = i.val + 1 := congrArg Fin.val h
          omega
        · exact hne' c hc

/-- Every singular knot with `k` double points is the closure of a singular braid with `k`
double points, and its chord diagram is the horizontal chord diagram of the singular braid with
the strands joined to one closed curve. The singular braid is given by a word with `k` marked
letters; giving these letters signs resolves the double points of the braid and of the knot
alike. -/
theorem exists_closure_chordDiagram_eq (K : MarkedSingularLink 𝓘(ℝ, R3) R3 1 k) :
    ∃ (n : ℕ) (w : MarkedWord n k) (s : Fin n) (T : (Fin k → Bool) → Link 𝓘(ℝ, R3) R3 1),
      w.IsMarked ∧ K.IsPositiveResolution T ∧
      (∀ ε, IsClosure (BraidGroup.mk n (FreeGroup.mk (w.resolve ε))) (T ε)) ∧
      ChordAlgebra.closure R (List.iterate w.perm s n)
        (onStrands R n ((singularBraid w).chordDiagram R n)) = Space.of R K.chordDiagram := by
  obtain ⟨T, n, w, s, hT, hw, hcyc, hD, hcl⟩ :=
    Vassiliev.exists_markedWord_chordDiagram_of_knot K
  refine ⟨n, w, s, T, hw, hT, hcl, ?_⟩
  rw [← hD, ← MarkedWord.closure_strandDiagram R hw hcyc, hw.strandDiagram_eq,
    (onStrands_chordDiagram R w).1, map_list_prod (ChordAlgebra.of R (Fin n)), List.map_map]
  rfl

end SharedLemmasB.SingularBraidClosure
