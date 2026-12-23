import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.VertexClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.Closing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WeightedCohomology

/-!
# The Frobenius automorphism on the cohomology of open webs

The Frobenius automorphism acts on the cohomology of the quotient stack of an open web by a power of
`q` in each degree.

## Main results

* `WebsterWilliamson.QuotientStack.ChernClasses.extRestrict_regularEnd`: the scalar.
-/

open CategoryTheory Abelian StatementNotions.WebsterWilliamson StatementNotions.WebsterWilliamson.Edge
open scoped TensorProduct

noncomputable section

universe w v u

/-- If the restriction along a map is a multiplication, then it stays one over other scalars. -/
theorem StatementNotions.WebsterWilliamson.extRestrict_eq_smul {A : Type u} [Category.{v} A]
    [Abelian A] [HasExt.{w} A] {R : Type} [CommRing R] [Linear R A] {K : Type} [CommRing K]
    [Algebra R K] {X Z : A} {n : ℕ} {f : X ⟶ X} {r : R}
    (h : ∀ x : Ext X Z n, (Ext.mk₀ f).comp x (zero_add n) = r • x) (x : K ⊗[R] Ext X Z n) :
    extRestrict R K f Z n x = algebraMap R K r • x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero]
  | add x y hx hy => rw [map_add, hx, hy, smul_add]
  | tmul a x =>
    refine (congrArg (a ⊗ₜ ·) (h x)).trans ?_
    rw [TensorProduct.tmul_smul, algebraMap_smul]

namespace WebsterWilliamson.QuotientStack.ChernClasses

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {S : QuotientStack k} (hS : S.IsOverOpenWeb)

include c hS

theorem frobeniusPiece_eq_smul {b : ℤ} {n : ℕ} (x : Piece F ℓ S b 0 n) :
    frobeniusPiece x = (twistUnit k ℓ b).1 • x := by
  obtain ⟨M, W, _, _, ι, _, φ, hW, hφ⟩ := hS
  have := Fintype.ofFinite W.Edge
  let T := c.flagTheory b (Nat.zero_le 1)
  let φ := c.frobenius b (Nat.zero_le 1)
  obtain ⟨y, hy⟩ := (T.bijective_pull hφ).2 (DirectSum.lof ℤ_[ℓ] ℕ (Piece F ℓ S b 0) n x)
  have h : φ.app S (T.pull hφ.isSmooth y) = (twistUnit k ℓ b).1 • T.pull hφ.isSmooth y := by
    rw [φ.app_pull, (c.unitClass b).apply_eq_smul φ.app_pull φ.commute (c.frobenius_app_one b) hW,
      map_smul]
  rw [hy] at h
  refine DirectSum.of_injective (β := Piece F ℓ S b 0) n ?_
  exact (DirectSum.lmap_lof _ n x).symm.trans (h.trans (map_smul _ _ _).symm)

theorem eq_zero_of_isOverOpenWeb {b : ℤ} {n : ℕ} (x : Piece F ℓ S b 1 n) : x = 0 := by
  obtain ⟨M, W, _, _, ι, _, φ, hW, hφ⟩ := hS
  have := Fintype.ofFinite W.Edge
  let T := c.flagTheory b le_rfl
  have h₁ : Subsingleton (T.H (W.stack k)) :=
    FlagTheory.subsingleton_of_isOpen (fun V _ _ ↦ c.subsingleton_flagTheory b V) hW
  have h₂ : Subsingleton (T.H S) := (T.bijective_pull hφ).2.subsingleton
  refine DirectSum.of_injective (β := Piece F ℓ S b 1) n ?_
  exact Subsingleton.elim (α := T.H S) _ _

/-- The Frobenius automorphism acts on the cohomology of an open web by scalars. -/
theorem extRestrict_regularEnd (K : Type) [Field K] [Algebra ℤ_[ℓ] K] (b : ℤ) (m : ℕ)
    (x : K ⊗[ℤ_[ℓ]] Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ)
      (constantSheaf F ℓ ∅ b) m) :
    extRestrict (A := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) ℤ_[ℓ] K
      (X := regularSheaf S F ℓ) (Y := regularSheaf S F ℓ) (regularEnd F ℓ S)
        (constantSheaf F ℓ ∅ b) m x = degreeScalar K (Nat.card k) (m - 2 * b) • x := by
  obtain ⟨n, ε, hε, rfl⟩ : ∃ n ε : ℕ, ε ≤ 1 ∧ m = 2 * n + ε := ⟨m / 2, m % 2, by omega, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + n := ⟨b - n, by ring⟩
  obtain rfl | rfl : ε = 0 ∨ ε = 1 := by omega
  · have h : degreeScalar K (Nat.card k) ((2 * n + 0 : ℕ) - 2 * (b + n)) =
        algebraMap ℤ_[ℓ] K (twistUnit k ℓ b) := by
      rw [algebraMap_twistUnit, ← degreeScalar_two_mul]
      congr 1
      push_cast
      ring
    rw [h]
    exact extRestrict_eq_smul (c.frobeniusPiece_eq_smul hS) x
  · have := subsingleton_of_forall_eq (α := Ext (C := Sheaf (etaleTopology S F)
      (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf S F ℓ) (constantSheaf F ℓ ∅ (b + n)) (2 * n + 1)) 0
        (c.eq_zero_of_isOverOpenWeb hS)
    exact Subsingleton.elim _ _

end WebsterWilliamson.QuotientStack.ChernClasses
