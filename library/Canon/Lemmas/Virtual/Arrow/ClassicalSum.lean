/-
The arrow polynomial of a diagram from its classical signed code.
-/
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Virtual.Arrow.CodeComponents
import Canon.Lemmas.Virtual.Arrow.DiagramLoops
import Canon.Lemmas.Virtual.Arrow.LaurentLoopValue
import Canon.Lemmas.Virtual.Arrow.SumBridge

/-!
# The arrow polynomial from the classical signed code

The classical code of an oriented virtual diagram is the signed code of its picture with the
virtual crossings removed.  On a diagram with a component the arrow polynomial times
`-A ^ 2 - A ^ (-2)` is the state sum of the classical code at `A`, and the writhe is the writhe of
that code.

## Main results

* `Virtual.Arrow.one_le_numCircles`: every state of a diagram with a component has a loop.
* `Virtual.Arrow.componentCount_pos_iff`: the classical code has a component as the diagram does.
* `Virtual.Arrow.C_delta_mul_arrowBracket`: the arrow polynomial as a state sum of the code.
* `Virtual.Arrow.writhe_eq_codeWrithe`: the writhe.
-/

open Diagram Finset Reidemeister LaurentPolynomial

namespace Virtual.Arrow

/-- The value of a loop with loop sum `n`: `d K_(n / 2)`. -/
noncomputable def arrowLoop (n : ℕ) : MvPolynomial ℕ+ ℤ[T;T⁻¹] :=
  MvPolynomial.C delta * Virtual.loopValue (n / 2)

/-- A loop without cusps has the value `d`. -/
theorem arrowLoop_zero : arrowLoop 0 = MvPolynomial.C delta := by
  simp [arrowLoop, Virtual.loopValue]

/-- A loop without cusps has the value `-A ^ 2 - A ^ (-2)` of the state sums. -/
theorem arrowLoop_zero_eq : arrowLoop 0 = Arrow.loopValue (laurentUnit (σ := ℕ+)) := by
  rw [arrowLoop_zero, loopValue_laurentUnit]
  rfl

/-- A loop without cusps is not a zero divisor. -/
theorem isLeftRegular_arrowLoop_zero : IsLeftRegular (arrowLoop 0) := by
  rw [arrowLoop_zero_eq]
  exact isLeftRegular_loopValue

variable (X : OrientedDiagram)

/-- Every state of a diagram with a component has a loop. -/
theorem one_le_numCircles (hX : 0 < X.code.numComponentsB) (s : X.State) :
    1 ≤ X.numCircles s := by
  rcases Nat.eq_zero_or_pos X.code.numCrossings with h0 | hpos
  · have hl : 0 < X.code.loops := by
      rwa [PD.numComponents_of_numCrossings_eq_zero X.code h0] at hX
    unfold LinkDiagram.numCircles
    omega
  · have hne : Nonempty X.code.Dart := ⟨(⟨0, hpos⟩, 0)⟩
    have hm := congrArg Multiset.card (X.loopSums_eq_arrowNumbers s)
    simp only [Multiset.card_add, Multiset.card_map] at hm
    have hcard : numCycles (X.smoothPerm s * X.code.edgePerm) =
        (X.loopBases s).card + (X.loopBases s).card := by
      rw [← card_cycleSums _ fun z =>
        smoothWeight X.code X.orientation (X.smoothPerm s) (X.code.edgePerm z)]
      exact hm
    have hpos' : 0 < numCycles (X.smoothPerm s * X.code.edgePerm) := by
      rw [← card_cycleSums _ fun _ => (0 : ℤ)]
      obtain ⟨d⟩ := hne
      refine Multiset.card_pos_iff_exists_mem.2 ⟨_, Multiset.mem_map.2
        ⟨cycleSet (X.smoothPerm s * X.code.edgePerm) d, ?_, rfl⟩⟩
      exact mem_image_of_mem _ (mem_univ d)
    unfold LinkDiagram.numCircles
    omega

variable {G₀ : GaussCode X.ClassicalCrossing} {cs : List X.code.Crossing}

/-- The classical code has a component exactly when the diagram has one. -/
theorem componentCount_pos_iff (hnd : cs.Nodup) (hcs : ∀ c, c ∈ cs ↔ X.isVirtual c = true)
    (hG : G₀.Embeds ((gaussOfPD X.code X.orientation).killList cs) Subtype.val) :
    0 < componentCount G₀ ↔ 0 < X.code.numComponentsB := by
  rw [← componentCount_of_deletion hG hnd fun c => ?_, componentCount, gaussOfPD_loops,
    Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero, not_iff_not, PD.numComponents_eq_zero_iff,
    Nat.add_eq_zero_iff]
  · refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hne
      rw [← card_cycleSums _ fun _ => (0 : ℤ), Multiset.card_eq_zero] at h
      have hmem : ((∑ z ∈ cycleSet (gaussOfPD X.code X.orientation).nxt
          ((⟨0, Nat.pos_of_ne_zero hne⟩ : X.code.Crossing), true), (0 : ℤ)).natAbs) ∈
            cycleSums (gaussOfPD X.code X.orientation).nxt fun _ => (0 : ℤ) :=
        Multiset.mem_map.2 ⟨_, mem_image_of_mem _ (mem_univ _), rfl⟩
      rw [h] at hmem
      exact Multiset.notMem_zero _ hmem
    · rw [← card_cycleSums _ fun _ => (0 : ℤ), Multiset.card_eq_zero, cycleSums]
      have : IsEmpty X.code.Crossing := ⟨fun c => by
        have := c.isLt
        omega⟩
      simp [Finset.univ_eq_empty]
  · rw [hcs]
    constructor
    · intro hv b hb
      rw [← hb, b.2] at hv
      exact Bool.noConfusion hv
    · intro h
      by_contra hv
      exact h ⟨c, by simpa using hv⟩ rfl

/-- The writhe of a diagram is that of its classical code. -/
theorem writhe_eq_codeWrithe
    (hG : G₀.Embeds ((gaussOfPD X.code X.orientation).killList cs) Subtype.val) :
    X.writhe = codeWrithe G₀ :=
  (codeWrithe_eq_sum_sign X.toLinkDiagram X.orientation hG).symm

/-- **The arrow polynomial of a diagram with a component, times `d`, is the state sum of its
classical code at `A`.** -/
theorem C_delta_mul_arrowBracket (hX : 0 < X.code.numComponentsB) (hnd : cs.Nodup)
    (hcs : ∀ c, c ∈ cs ↔ X.isVirtual c = true)
    (hG : G₀.Embeds ((gaussOfPD X.code X.orientation).killList cs) Subtype.val) :
    MvPolynomial.C delta * X.arrowBracket = codeSum laurentUnit arrowLoop G₀ := by
  rw [← sum_smooth_eq_codeSum X.toLinkDiagram X.orientation hnd hcs hG laurentUnit arrowLoop,
    OrientedDiagram.arrowBracket, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨k, hk⟩ : ∃ k, X.numCircles s = k + 1 :=
    ⟨X.numCircles s - 1, by have := one_le_numCircles X hX s; omega⟩
  have key : MvPolynomial.C (delta ^ X.numCircles s) * X.stateValue s =
      arrowLoop 0 ^ X.code.loops * loopProduct arrowLoop (loopSums X.code.edgePerm
        (X.smoothPerm s) (smoothWeight X.code X.orientation (X.smoothPerm s))) := by
    rw [arrowLoop_zero]
    exact X.C_pow_numCircles_mul_stateValue s
  rw [coe_laurentUnit_zpow, ← key, hk, Nat.add_sub_cancel, pow_succ', map_mul, map_mul,
    LinkDiagram.stateExponent]
  ring

end Virtual.Arrow
