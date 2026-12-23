/-
The balance of the rows of webs of the half-plane.
-/
import Canon.Lemmas.Skein.SLnCounit.Balance
import Canon.Lemmas.Skein.SLnCounit.Evaluation

/-!
# The rows of webs are balanced

At every nonzero entry of the row of a web the signed counts of all letters are equal.

## Main results

* `Skein.SLnCounit.exists_signCount_eq_of_isValue`: the statement.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein SLnTriangle

variable {R : Type u} [CommRing R] {n : ℕ} (v : Rˣ)

/-- A word has a letter for each strand. -/
theorem length_leaves : ∀ w : Word Bool, w.leaves.length = strandCount w
  | .unit => rfl
  | .gen _ => rfl
  | .tensor u w => by
    rw [Word.leaves, List.length_append, length_leaves u, length_leaves w]
    rfl

/-- The signed counts are those of the list of the letters and states. -/
theorem signCount_eq_sum : ∀ (w : Word Bool) (p : ((vectorBraiding (R := R) n v).val w).ι)
    (l : Fin n), signCount v w p l =
      ((w.leaves.zip (stateList v w p)).map fun z => letterCount z.1 z.2 l).sum
  | .unit, _, _ => rfl
  | .gen x, a, l => (add_zero (letterCount x a l)).symm
  | .tensor u w, p, l => by
    have hlen : u.leaves.length = (stateList (R := R) v u p.1).length := by
      rw [length_stateList, length_leaves]
    show signCount v u p.1 l + signCount v w p.2 l = _
    rw [signCount_eq_sum u, signCount_eq_sum w, Word.leaves, stateList, List.zip_append hlen,
      List.map_append, List.sum_append]

variable [NeZero n]

/-- **The rows of webs are balanced.** -/
theorem exists_signCount_eq_of_isValue
    {ε : StatedSLnSkein n halfPlaneOrientation R v →ₗ[R] R}
    (hε : ∀ W, ε (StatedSLnSkein.mk halfPlaneOrientation R v W) = webVal v W)
    {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    {L : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)} (hL : IsEndWord W L)
    {G : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨L.map Prod.snd⟩} (hG : IsValue ε W L G)
    {j : ((vectorBraiding (R := R) n v).val (L.map Prod.snd)).ι}
    (hj : VectorCat.mat G PUnit.unit j ≠ 0) :
    ∃ k : ℤ, ∀ l, signCount v (L.map Prod.snd) j l = k := by
  obtain ⟨N, γ, σ, hγ, h⟩ := exists_presents W
  obtain ⟨hletters, f, -, hrow⟩ := exists_row v h hL
  obtain ⟨⟨W', h₁, h₂, h₃⟩, hval⟩ := hrow j
  obtain ⟨D, C, η, T, hT, hread⟩ := exists_resolved_eq_readingVal v hγ
  rw [← hG W' j h₁ h₂ h₃, hε, hval W' h₁ h₂ h₃, hread] at hj
  obtain ⟨k, hk⟩ := exists_shift_presentedVal_resolved T hT Boundary.isCentred_empty
    (isCentred_topBoundary v N)
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  obtain ⟨⟨-, hlist⟩, hne⟩ := ite_ne_right_iff.1 hq
  have h0 : ∀ (X : VectorCat R n v), X = 𝟙_ (VectorCat R n v) →
      ∀ (p : ((vectorBraiding (R := R) n v).val X.word).ι) (l : Fin n),
        signCount v X.word p l = 0 := by
    rintro X rfl p l
    rfl
  refine ⟨k, fun l => ?_⟩
  rw [signCount_eq_sum, ← hletters, ← hlist, ← signCount_eq_sum, hk p q hne l,
    h0 (∅ : Boundary (VectorCat R n v)).evalObj Boundary.evalObj_empty p l, zero_add]

end Skein.SLnCounit

end
