import Canon.AlgebraicTopology.Spectrum.Equivariant.RegularLevel
import Mathlib.Topology.Instances.Matrix

/-!
# The sign spectrum

An orthogonal spectrum with levels `{∗, false, true}`, on which `O(n)` acts through the sign of
the determinant.  With a trivial action of the group of order two, the geometric fixed points
lose the two points at level one, because the generator acts on the regular representation with
determinant `-1`.
-/

universe u

open CategoryTheory Matrix

noncomputable section

namespace OrthogonalSpectrum.SignModel

/-- A non-identity element moves the regular representation. -/
theorem regularMatrix_ne_one {G : Type u} [Group G] [Finite G] {g : G}
    (hg : g ≠ 1) : regularMatrix G 1 g ≠ 1 := by
  classical
  intro h
  let v : Fin (1 * Nat.card G) → ℝ := fun j => if ((regularIndex G 1).symm j).2 = 1 then 1 else 0
  have key := congrArg (fun P : Matrix.orthogonalGroup (Fin (1 * Nat.card G)) ℝ =>
    (P.1 *ᵥ v) (regularIndex G 1 (0, 1))) h
  exact absurd key (by simp [regularMatrix, regularPerm, Matrix.permMatrix_mulVec, v, hg])

/-- The discrete topology on `Option Bool`. -/
abbrev optionBoolTop : TopologicalSpace (Option Bool) := ⊥

attribute [local instance] optionBoolTop

/-- `Option Bool` is discrete. -/
theorem discreteTopology_optionBool : DiscreteTopology (Option Bool) := ⟨rfl⟩

attribute [local instance] discreteTopology_optionBool

/-- an orthogonal matrix has determinant `1` or `-1`. -/
theorem det_eq_one_or_neg_one {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    A.1.det = 1 ∨ A.1.det = -1 := by
  have h : star A.1.det * A.1.det = 1 := (Matrix.det_of_mem_unitary A.2).1
  rw [star_trivial] at h
  exact mul_self_eq_one_iff.1 h

/-- the orthogonal matrices of determinant `1` form a clopen set. -/
theorem isClopen_det_eq_one (n : ℕ) :
    IsClopen {A : Matrix.orthogonalGroup (Fin n) ℝ | A.1.det = 1} := by
  have hc : Continuous fun A : Matrix.orthogonalGroup (Fin n) ℝ => A.1.det :=
    (continuous_id.matrix_det).comp continuous_subtype_val
  refine ⟨isClosed_singleton.preimage hc, ?_⟩
  have h : {A : Matrix.orthogonalGroup (Fin n) ℝ | A.1.det = 1} =
      ((fun A : Matrix.orthogonalGroup (Fin n) ℝ => A.1.det) ⁻¹' {-1})ᶜ := by
    ext A
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    rcases det_eq_one_or_neg_one A with h | h <;> rw [h] <;> norm_num
  rw [h]
  exact (isClosed_singleton.preimage hc).isOpen_compl

/-- `A ∈ O(n)` acting on `Option Bool` through the sign of its determinant: `det A = -1`
exchanges `some false` and `some true`. -/
def signAct {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) (x : Option Bool) : Option Bool :=
  if A.1.det = 1 then x else Option.map not x

/-- the sign action fixes the basepoint `none`. -/
theorem signAct_none {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) : signAct A none = none := by
  unfold signAct
  split_ifs <;> rfl

/-- levels `Option Bool` (discrete, basepoint `none`), `O(n)` acting through the sign of
the determinant, `σ` the identity-or-basepoint in degree `0` and the basepoint in degrees
`m ≥ 1`. -/
def signSpectrum : OrthogonalSpectrum.{0} where
  X _ := Option Bool
  top _ := optionBoolTop
  base _ := none
  act _ A x := signAct A x
  σ _ m _ _ x v := if m = 0 then OnePoint.elim v none fun _ => x else none
  act_one _ x := by
    unfold signAct
    rw [if_pos (by rw [OneMemClass.coe_one, Matrix.det_one])]
  act_mul _ A B x := by
    unfold signAct
    rw [Submonoid.coe_mul, Matrix.det_mul]
    rcases det_eq_one_or_neg_one A with ha | ha <;> rcases det_eq_one_or_neg_one B with hb | hb <;>
      rcases x with _ | b <;> simp only [ha, hb] <;> norm_num
  act_base _ A := signAct_none A
  continuous_act n := by
    refine continuous_prod_of_discrete_right.2 fun x => ?_
    have hb := (continuous_boolIndicator_iff_isClopen _).2 (isClopen_det_eq_one n)
    refine ((continuous_of_discreteTopology
      (f := fun b : Bool => if b then x else Option.map not x)).comp hb).congr fun A => ?_
    simp only [Function.comp_apply, Set.boolIndicator, Set.mem_ofPred_eq, signAct]
    split_ifs <;> first | rfl | contradiction
  continuous_σ n m k h := by
    by_cases hm : m = 0
    · subst hm
      have : Finite (OnePoint (Fin 0 → ℝ)) := inferInstanceAs (Finite (Option (Fin 0 → ℝ)))
      exact continuous_of_discreteTopology
    · simp only [hm, if_false]
      exact continuous_const
  σ_base _ m _ _ v := by
    by_cases hm : m = 0
    · simp only [hm, if_true]
      cases v <;> rfl
    · simp only [hm, if_false]
  σ_infty _ m _ _ _ := by
    by_cases hm : m = 0 <;> simp only [hm, if_true, if_false, OnePoint.elim_infty]
  σ_zero _ _ := rfl
  σ_assoc n m p k l h₁ h₂ x a b := by
    by_cases hm : m = 0
    · by_cases hp : p = 0
      · subst hm hp
        simp only [if_true]
        rfl
      · simp only [hp, if_false, Nat.add_eq_zero_iff, and_false]
    · by_cases hp : p = 0
      · simp only [hm, hp, if_true, if_false, Nat.add_eq_zero_iff, false_and]
        rfl
      · simp only [hm, hp, if_false, Nat.add_eq_zero_iff, and_false]
  σ_equivariant _ m _ _ A B C hC x v := by
    by_cases hm : m = 0
    · subst hm
      have hdet : C.1.det = A.1.det := by
        rw [hC, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_zero,
          mul_one]
      simp only [if_true]
      cases v
      · exact (signAct_none C).symm
      · change signAct A x = signAct C x
        unfold signAct
        rw [hdet]
    · simp only [hm, if_false]
      exact (signAct_none C).symm

/-- `signSpectrum` with the trivial action of `G`. -/
def signGSpectrum (G : Type) [Group G] : GSpectrum.{0} G where
  V := signSpectrum
  ρ := 1

/-- a permutation of a two-element index set other than the identity is odd. -/
theorem sign_eq_neg_one_of_ne_one {N : ℕ} (hN : N = 2) (s : Equiv.Perm (Fin N)) (hs : s ≠ 1) :
    Equiv.Perm.sign s = -1 := by
  subst hN
  revert s
  decide

/-- In a group of order two the other element acts on the regular representation with
determinant `-1`. -/
theorem det_regularMatrix_of_card_eq_two {G : Type u} [Group G] [Finite G] (hG : Nat.card G = 2)
    {g : G} (hg : g ≠ 1) : (regularMatrix G 1 g).1.det = -1 := by
  have hp : regularPerm G 1 g ≠ 1 := fun hp =>
    regularMatrix_ne_one hg (Subtype.ext (by simp [regularMatrix, hp]))
  have hN : 1 * Nat.card G = 2 := by rw [one_mul, hG]
  change ((regularPerm _ 1 _).permMatrix ℝ).det = -1
  rw [Matrix.det_permutation, sign_eq_neg_one_of_ne_one hN _ hp]
  norm_num

/-- The generator of `C₂` acts on `ℝ ⊗ ρC₂` with determinant `-1`. -/
theorem det_regularMatrix_C2 :
    (regularMatrix (Multiplicative (ZMod 2)) 1 (Multiplicative.ofAdd 1)).1.det = -1 :=
  det_regularMatrix_of_card_eq_two
    (by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]) (by decide)

/-- A point of the sign spectrum fixed by the diagonal action of a group of order two at level
one is the base point. -/
theorem eq_none_of_fixed {G : Type} [Group G] [Finite G] (hG : Nat.card G = 2) {x : Option Bool}
    (hx : ∀ g : G, signAct (regularMatrix G 1 g) x = x) : x = none := by
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by rw [hG]; omega)
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h := hx g
  unfold signAct at h
  rw [if_neg (by rw [det_regularMatrix_of_card_eq_two hG hg]; norm_num)] at h
  rcases x with _ | b
  · rfl
  · cases b <;> exact absurd h (by decide)

end OrthogonalSpectrum.SignModel
