/-
A function of braids, invariant under the Markov moves, from an unframed weight system.
-/
import Canon.Lemmas.Braid.MarkedWordSum
import Canon.Lemmas.ChordDiagram.CrossWeight
import Canon.Lemmas.StrandChord.ClosureMarked
import Canon.Lemmas.StrandChord.MarkovMoves

/-!
# A Markov function from an unframed weight system

Let `Φ` be an associator and `ν` an element on one strand whose term of degree `0` is the unit,
and suppose that the local stabilisation identity holds: for every `n`, the image of the last
generator of the braid group on `n + 1` strands times `ν` cabled on all strands, with the last
strand glued below the strand before it, is `R_ii` times `ν` cabled on the `n` strands, and the
same for the inverse of the generator with the inverse of `R_ii`.  Then every unframed weight
system `W` of order `d` gives a function of braids that is invariant under the Markov moves and
whose alternating sums over the marked braid words with one closed strand vanish for more than
`d` marks and are the values of `W` at the chord diagrams of the words for `d` marks
(`BraidRep.exists_markovFunction_of_glue`).  The function sends a braid `β` on `n` strands to
the value of `W` at the closure, along the permutation of `β`, of the term of degree `d` of the
image of `β` under the braid representation of `Φ` times the cabled `ν`.
-/

namespace StrandChord

namespace BraidRep

open CompletedChordAlgebra Braid BraidGroup MarkedWord ChordDiagram

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- **A Markov function from an unframed weight system, given the local stabilisation
identity.**  Let `Φ` be an associator and `ν` an element on one strand whose term of degree `0`
is the unit, such that for every `n` the image of the last generator `σ i` of the braid group on
`n + 1` strands times the cabled `ν`, with the last strand glued below the strand before it, is
`R_ii` times the cabled `ν`, and likewise for `(σ i)⁻¹` and the inverse of `R_ii`.  Then for
every unframed weight system `W` of order `d` there is a function of braids, invariant under the
Markov moves, whose alternating sum over a marked braid word with one closed strand vanishes
when the word has more than `d` marks and is the value of `W` at the chord diagram of the word
when it has `d` marks. -/
theorem exists_markovFunction_of_glue (h : IsAssociator R Φ)
    {ν : CompletedChordAlgebra R (Fin 1)}
    (hν : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) 0 ν = 1)
    (hK : ∀ (n : ℕ) (i : Fin n), i.val + 1 = n →
      glue R (glueLast i) (fun _ => false)
          ((braidRep h (n + 1) (σ (n := n + 1) i)).left.val * pull R (fun _ => some 0) ν) =
        (rMatrix R i i).val * pull R (fun _ => some 0) ν)
    (hK' : ∀ (n : ℕ) (i : Fin n), i.val + 1 = n →
      glue R (glueLast i) (fun _ => false)
          ((braidRep h (n + 1) (σ (n := n + 1) i)⁻¹).left.val * pull R (fun _ => some 0) ν) =
        ((rMatrix R i i)⁻¹).val * pull R (fun _ => some 0) ν)
    (d : ℕ) (W : unframedWeightSystem R d) :
    ∃ f : (Σ n, BraidGroup n) → R, (∀ x y, MarkovEquiv x y → f x = f y) ∧
      ∀ (n k : ℕ) (w : MarkedWord n k) (x₀ : Fin n), w.IsMarked →
        (∀ x, w.perm.SameCycle x₀ x) →
        (d < k → w.altSum (fun u => f ⟨n, BraidGroup.mk n (FreeGroup.mk u)⟩) = 0) ∧
        ∀ hd : (w.chordDiagramFrom x₀).order = d,
          w.altSum (fun u => f ⟨n, BraidGroup.mk n (FreeGroup.mk u)⟩) =
            W.1 ⟨w.chordDiagramFrom x₀, hd⟩ := by
  -- the linear functional of the weight system on the space of unframed chord diagrams
  set L' : ReducedSpace R 1 →ₗ[R] R := (fourTerm R 1 ⊔ oneTerm R 1).liftQ
    (Finsupp.linearCombination R (extendByZero R d W.1)) (fourTerm_sup_oneTerm_le_ker R d W)
  have hL : ∀ D : OnCircles 1, L' (Space.toReduced R 1 (Space.of R D)) =
      extendByZero R d W.1 D := by
    intro D
    show Finsupp.linearCombination R (extendByZero R d W.1) (Finsupp.single D 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
  -- the function of braids
  set f : (Σ n, BraidGroup n) → R := fun x =>
    if hn : 0 < x.1 then
      L' (Space.toReduced R 1 (ChordAlgebra.closurePerm R (toPerm x.1 x.2) ⟨0, hn⟩
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin x.1)) d
          ((braidRep h x.1 x.2).left.val * pull R (fun _ => some 0) ν))))
    else 0 with hf
  have hfval : ∀ (n : ℕ) (hn : 0 < n) (β : BraidGroup n), f ⟨n, β⟩ =
      L' (Space.toReduced R 1 (ChordAlgebra.closurePerm R (toPerm n β) ⟨0, hn⟩
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) d
          ((braidRep h n β).left.val * pull R (fun _ => some 0) ν)))) := by
    intro n hn β
    rw [hf]
    exact dif_pos hn
  have hfzero : ∀ β : BraidGroup 0, f ⟨0, β⟩ = 0 := by
    intro β
    rw [hf]
    exact dif_neg (lt_irrefl 0)
  -- invariance under conjugation
  have hconj : ∀ (n : ℕ) (γ α : BraidGroup n), f ⟨n, α⁻¹ * γ * α⟩ = f ⟨n, γ⟩ := by
    intro n γ α
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hfzero, hfzero]
    · rw [hfval n hn, hfval n hn, closurePerm_component_braidRep_conj h
        (fun x => commute_pull_const R 0 ν x) (fun s => permute_pull_const R 0 s ν) α γ
        ⟨0, hn⟩ ⟨0, hn⟩ d]
  -- invariance under stabilisation
  have hstab : ∀ x y, IsStabilisation x y → f x = f y := by
    rintro ⟨n, β⟩ y ⟨i, hi, rfl | rfl⟩
    · have hn : 0 < n := by
        have := i.isLt
        exact Nat.lt_of_le_of_lt (Nat.zero_le _) this
      rw [hfval n hn, hfval (n + 1) (Nat.succ_pos n),
        toReduced_closurePerm_component_braidRep_stabilise h β i hi (hK n i hi)
          ⟨0, Nat.succ_pos n⟩ ⟨0, hn⟩ d]
    · have hn : 0 < n := by
        have := i.isLt
        exact Nat.lt_of_le_of_lt (Nat.zero_le _) this
      rw [hfval n hn, hfval (n + 1) (Nat.succ_pos n),
        toReduced_closurePerm_component_braidRep_stabilise_inv h β i hi (hK' n i hi)
          ⟨0, Nat.succ_pos n⟩ ⟨0, hn⟩ d]
  refine ⟨f, fun x y hxy => ?_, fun n k w x₀ hw hx => ?_⟩
  · induction hxy with
    | rel x y hm =>
      rcases hm with ⟨α, rfl⟩ | hs | hs
      · obtain ⟨n, γ⟩ := x
        exact (hconj n γ α).symm
      · exact hstab x y hs
      · exact (hstab y x hs).symm
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) x₀.isLt
    set c : CompletedChordAlgebra R (Fin n) := pull R (fun _ => some 0) ν with hc
    have hc0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) 0 c = 1 := by
      rw [hc, component_pull, hν, map_one]
    set Lw : ChordAlgebra R (Fin n) →+ R :=
      ((L'.comp (Space.toReduced R 1)).comp
        (ChordAlgebra.closurePerm R w.perm⁻¹ x₀)).toAddMonoidHom
    have key : ∀ ε, f ⟨n, BraidGroup.mk n (FreeGroup.mk (w.resolve ε))⟩ =
        Lw (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) d
          ((braidRep h n (BraidGroup.mk n (FreeGroup.mk (w.resolve ε)))).left.val * c)) := by
      intro ε
      have hp : toPerm n (BraidGroup.mk n (FreeGroup.mk (w.resolve ε))) = w.perm⁻¹ := by
        rw [← strandPerm_resolve w ε, strandPerm_eq_toPerm_inv, inv_inv]
      rw [hfval n hn, hp, ChordAlgebra.closurePerm_basePoint R w.perm⁻¹ ⟨0, hn⟩ x₀]
      rfl
    have e : w.altSum (fun u => f ⟨n, BraidGroup.mk n (FreeGroup.mk u)⟩) =
        w.altSum (fun u => Lw (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) d
          ((braidRep h n (BraidGroup.mk n (FreeGroup.mk u))).left.val * c))) :=
      altSum_congr key
    refine ⟨fun hdk => ?_, fun hd => ?_⟩
    · rw [e]
      exact altSum_map_component_braidRep_mul_of_lt h Lw hw c hdk
    · have hk : k = d := by
        rw [← hd]
        exact (order_ofEndpoints _).symm
      subst hk
      rw [e, altSum_map_component_braidRep_mul h Lw hw hc0]
      have hcl : ChordAlgebra.closurePerm R w.perm⁻¹ x₀
          (ChordAlgebra.of R (Fin n) w.strandDiagram) = Space.of R (w.chordDiagramFrom x₀) := by
        unfold ChordAlgebra.closurePerm
        rw [inv_inv, Fintype.card_fin]
        exact closure_strandDiagram R hw hx
      show L' (Space.toReduced R 1 (ChordAlgebra.closurePerm R w.perm⁻¹ x₀
        (ChordAlgebra.of R (Fin n) w.strandDiagram))) = _
      rw [hcl, hL, extendByZero, dif_pos hd]

end BraidRep

end StrandChord
