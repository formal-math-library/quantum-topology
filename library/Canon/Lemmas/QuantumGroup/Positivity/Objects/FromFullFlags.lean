/-
The positive canonical basis from the mixed Hodge–Riemann property of full flag configurations.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Hyperplane.FullFlag
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.ArrowChain
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.NestedHyperplane
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.StageNested
import Canon.Lemmas.QuantumGroup.Positivity.Objects.FromMixedHR
import Canon.Lemmas.QuantumGroup.Positivity.Word.ChainEnd

/-!
# Positivity from configurations with full flags

The configurations of words with a fixed point are nested, with nested arrows and without groups,
and these properties and the existence of a fixed point survive appending hyperplanes.  So the
mixed Hodge–Riemann property of nested configurations with nested arrows, no groups, full flags
and a fixed point gives a positive canonical basis for every symmetric datum.

* `HodgeRiemann.Configuration.IsChainEnd.nonempty_flagPoint`: a fixed point stays.
* `HodgeRiemann.Configuration.Arrow.IsNested.hyperArrow`: nested arrows stay nested.
* `QuantumGroup.PositivityRoute.isMixedHR_word_of_fullFlags`: the configurations of words.
* `QuantumGroup.PositivityRoute.exists_positive_basis_of_fullFlags`: the positive basis.
-/

open scoped RatFunc

open Finset

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V} {v : V}
  {o : Option (Fin c.numNodes)}

/-- A configuration with a hyperplane appended keeps a fixed point. -/
theorem IsChainEnd.nonempty_flagPoint (ho : c.IsChainEnd v o) (hc : c.IsValid)
    [IsEmpty (Fin c.numGroups)] (h : Nonempty c.FlagPoint) :
    Nonempty (c.addHyperplane v o).FlagPoint := by
  obtain ⟨⟨⟨g, p⟩, -, hp, -⟩⟩ := h
  obtain ⟨x, hx⟩ : (c.upSet p v o).Nonempty := by
    rw [← card_pos]
    have := ho.card_upSet hc (show c.IsPick p from hp)
    have := ho.codim_lt
    omega
  exact ⟨⟨(g, Fin.snoc p x), fun g' => isEmptyElim g',
    (c.isPick_addHyperplane_iff v o (Fin.snoc p x)).2 ⟨by rwa [Fin.init_snoc],
      by rwa [Fin.init_snoc, Fin.snoc_last]⟩,
    fun g' => isEmptyElim g', fun g' => isEmptyElim g'⟩⟩

/-- An arrow with nested chains keeps nested chains when a hyperplane is appended. -/
theorem Arrow.IsNested.hyperArrow {a : c.Arrow} (ha : a.IsNested) :
    (c.hyperArrow v o a).IsNested := by
  have hspace : ∀ (pick : Fin (c.numNodes + 1) → X) (z : Fin (c.numNodes + 1) → X → ℂ) (w : V)
      (p : Option (Fin c.numNodes)), (c.addHyperplane v o).space pick z w (p.map Fin.castSucc) =
        c.space (Fin.init pick) (Fin.init z) w p := fun pick z w p => by
    rw [space, space, upSet_addHyperplane]
    congr 1
    rcases p with _ | s
    · rfl
    · exact frame_addHyperplane pick z s
  refine ⟨fun pick hp z r => ?_, fun pick hp z r => ?_⟩
  · show _ ≤ (c.addHyperplane v o).space pick z a.srcBlock ((a.src r.succ).map Fin.castSucc)
    rw [hspace pick z a.srcBlock, hspace pick z a.srcBlock]
    exact ha.src _ ((c.isPick_addHyperplane_iff v o pick).1 hp).1 _ r
  · show _ ≤ (c.addHyperplane v o).space pick z a.tgtBlock ((a.tgt r.succ).map Fin.castSucc)
    rw [hspace pick z a.tgtBlock, hspace pick z a.tgtBlock]
    exact ha.tgt _ ((c.isPick_addHyperplane_iff v o pick).1 hp).1 _ r

end HodgeRiemann.Configuration

namespace QuantumGroup.PositivityRoute

open HodgeRiemann

/-- The mixed Hodge–Riemann property of nested configurations with nested arrows, no groups, full
flags and a fixed point gives it for the configurations of the words with a fixed point. -/
theorem isMixedHR_word_of_fullFlags
    (hfull : ∀ {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] (c : Configuration X V)
      (k : ℕ) (arr : Fin k → c.Arrow) (h : c.IsValidWith arr), c.IsNested →
        (∀ a, (arr a).IsNested) → IsEmpty (Fin c.numGroups) → Nonempty c.FlagPoint →
          c.HasFullFlags →
          IsMixedHR h.lefschetz (c.ampleCone arr) 1 h.lefschetz.dim)
    {I : Type} [Fintype I] [LinearOrder I] (C : CartanDatum I) {ν : I → ℕ} {N : ℕ} (w : Word ν)
    (hp : Nonempty ((Stage.tower ν N).config.Point (wordArrows C w N))) :
    IsMixedHR (wordLefschetz C w N)
      ((Stage.tower ν N).config.ampleCone (wordArrows C w N)) 1 (wordLefschetz C w N).dim := by
  have hg : IsEmpty (Fin (Stage.tower ν N).config.numGroups) := inferInstanceAs (IsEmpty (Fin 0))
  obtain ⟨p⟩ := hp
  refine (isValidWith_word C w).isMixedHR_of_fullFlags
    (fun c arr => c.IsNested ∧ (∀ a, (arr a).IsNested) ∧ IsEmpty (Fin c.numGroups) ∧
      Nonempty c.FlagPoint)
    (fun c _ v o h ho hc => ⟨hc.1.addHyperplane, fun a => (hc.2.1 a).hyperArrow, hc.2.2.1,
      haveI := hc.2.2.1; ho.nonempty_flagPoint h.valid hc.2.2.2⟩)
    (fun c arr h hc hf => hfull c _ arr h hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hf)
    ⟨Stage.isNested_tower.config, fun a =>
      ⟨fun pick hq z r => Stage.isNested_tower.first pick hq z _ r,
        fun pick hq z r => Stage.isNested_tower.first pick hq z _ r⟩, hg, ⟨p.1⟩⟩
    (fun i => ⟨(Stage.tower ν N).first i 0, Stage.isChainEnd_tower i⟩)

/-- The mixed Hodge–Riemann property of nested configurations with nested arrows, no groups, full
flags and a fixed point gives a positive canonical basis for every symmetric datum. -/
theorem exists_positive_basis_of_fullFlags
    (hfull : ∀ {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] (c : Configuration X V)
      (k : ℕ) (arr : Fin k → c.Arrow) (h : c.IsValidWith arr), c.IsNested →
        (∀ a, (arr a).IsNested) → IsEmpty (Fin c.numGroups) → Nonempty c.FlagPoint →
          c.HasFullFlags →
          IsMixedHR h.lefschetz (c.ampleCone arr) 1 h.lefschetz.dim)
    {I : Type*} [Finite I] (C : CartanDatum I) (hC : ∀ i, C.pairing i i = 2) :
    ∃ B : Set (LusztigAlgebraB C), LusztigAlgebraB.IsCanonicalBasisUpToSign C B ∧
      ((1 : LusztigAlgebraB C) ∈ B ∧ ∀ (i : I) (n : ℕ),
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) n ∈ B) ∧
      (∀ b ∈ B, ∀ b' ∈ B, ∃ c : B →₀ RatFunc ℚ,
        (b * b' = c.sum (fun b'' a => a • (b'' : LusztigAlgebraB C)) ∧
          ∀ c' : B →₀ RatFunc ℚ,
            b * b' = c'.sum (fun b'' a => a • (b'' : LusztigAlgebraB C)) → c' = c) ∧
        ∀ b'', c b'' ∈ Subsemiring.closure {(RatFunc.X : RatFunc ℚ), RatFunc.X⁻¹}) ∧
      (∀ b ∈ B, ∃ d : B × B →₀ RatFunc ℚ,
        (LusztigAlgebraB.comul C b = d.sum (fun p a =>
            a • TensorProduct.tmul (RatFunc ℚ) (p.1 : LusztigAlgebraB C)
              (p.2 : LusztigAlgebraB C)) ∧
          ∀ d' : B × B →₀ RatFunc ℚ, LusztigAlgebraB.comul C b = d'.sum (fun p a =>
            a • TensorProduct.tmul (RatFunc ℚ) (p.1 : LusztigAlgebraB C)
              (p.2 : LusztigAlgebraB C)) →
            d' = d) ∧
        ∀ p, d p ∈ Subsemiring.closure {(RatFunc.X : RatFunc ℚ), RatFunc.X⁻¹}) :=
  exists_positive_basis_of_isMixedHR
    (fun _ C' _ _ w hp => isMixedHR_word_of_fullFlags hfull C' w hp) C hC

end QuantumGroup.PositivityRoute
