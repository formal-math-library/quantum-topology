import Canon.Lemmas.StableHomotopy.ShiftCollapse
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The map from the suspension of `MTH` to its shift, by the structure maps

Orthogonal matrices, and so the permutations of the coordinates, act on the spaces of `MTH`.  For a
symmetric spectrum `X` the map `λ : S¹ ∧ X → sh X` consists of the structure maps followed by the
cycle that puts the last coordinate in front of the others.  The map `MTH ∧ S¹ → MTH[1]` is
homotopic to this in every level.

## Main definitions

* `SymmetryType.Stabilization.moveLevel`: the action of an orthogonal matrix.

## Main statements

* `SymmetryType.Stabilization.madsenTillmannShift_homotopicRel`.
-/

open CategoryTheory Matrix
open scoped unitInterval

noncomputable section

namespace StiefelThom

variable {Γ Γ' P P' : Type} [Group Γ] [Group Γ'] {c : Bool} {q n : ℕ}
  {M : Matrix (Fin q) (Fin q) ℝ} (hM : Mᵀ * M = 1)

/-- The first `q` coordinates turned by an orthogonal matrix. -/
def Disc.moveFirst (x : Disc P c q n n) : Disc P c q n n :=
  ⟨(x.1.1, leftBlock n M * x.1.2.1, leftBlock n M *ᵥ x.1.2.2), by
    have h := transpose_leftBlock_mul (n := n) hM
    refine ⟨?_, fun hc => ?_, ?_⟩ <;> dsimp only
    · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (leftBlock n M), h, Matrix.one_mul,
        x.2.1]
    · rw [mulVec_mulVec, transpose_mul, Matrix.mul_assoc, h, Matrix.mul_one, x.2.2.1 hc]
    · rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, one_mulVec]
      exact x.2.2.2⟩

/-- Turning keeps the length of the vector. -/
theorem Disc.moveFirst_dotProduct (x : Disc P c q n n) :
    (Disc.moveFirst hM x).1.2.2 ⬝ᵥ (Disc.moveFirst hM x).1.2.2 = x.1.2.2 ⬝ᵥ x.1.2.2 := by
  change (leftBlock n M *ᵥ x.1.2.2) ⬝ᵥ (leftBlock n M *ᵥ x.1.2.2) = _
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, transpose_leftBlock_mul hM, one_mulVec]

variable [MulAction Γ P] [MulAction Γ' P']

/-- An orthogonal matrix acts on the Thom spaces. -/
def Space.moveFirst (ρ : Γ →* orthogonalGroup (Fin n) ℝ) : Space ρ P c n q → Space ρ P c n q :=
  Quotient.map' (Sum.map (Disc.moveFirst hM) id) (by
    rintro a b (h | ⟨γ, rfl⟩)
    · refine Or.inl ⟨?_, ?_⟩
      · rcases a with x | u
        exacts [(Disc.moveFirst_dotProduct hM x).trans h.1, trivial]
      · rcases b with x | u
        exacts [(Disc.moveFirst_dotProduct hM x).trans h.2, trivial]
    · refine Or.inr ⟨γ, ?_⟩
      rcases a with x | u
      · exact congrArg Sum.inl (Subtype.ext (Prod.ext rfl (Prod.ext (Matrix.mul_assoc _ _ _) rfl)))
      · rfl)

/-- Turning commutes with stabilization. -/
theorem Space.moveFirst_stab {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
    {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ} {φ : Γ →* Γ'}
    (hρ : ∀ γ, (ρ' (φ γ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = succDiag (ρ γ))
    {g : P → P'} (hg : ∀ γ p, g (γ • p) = φ γ • g p) (z : Space ρ P c n q) :
    Space.moveFirst hM ρ' (Space.stab hρ hg z) = Space.stab hρ hg (Space.moveFirst hM ρ z) := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · exact congrArg (Space.mk ρ') (Subtype.ext (Prod.ext rfl (Prod.ext
        (leftBlock_mul_consFrame M x.1.2.1) (leftBlock_mulVec_cons M x.1.2.2 0))))
    · rfl

theorem Space.continuous_moveFirst [TopologicalSpace P] (ρ : Γ →* orthogonalGroup (Fin n) ℝ) :
    Continuous (Space.moveFirst hM ρ : Space ρ P c n q → Space ρ P c n q) := by
  refine continuous_quot_lift _ (continuous_quotient_mk'.comp (Continuous.sumMap ?_ continuous_id))
  have hval : Continuous fun x : Disc P c q n n => x.1 := continuous_subtype_val
  exact Continuous.subtype_mk (hval.fst.prodMk ((continuous_const.matrix_mul hval.snd.fst).prodMk
    (continuous_const.matrix_mulVec hval.snd.snd))) _

/-- The matrix of a permutation is orthogonal. -/
theorem transpose_permMatrix_mul (π : Equiv.Perm (Fin q)) :
    (π.permMatrix ℝ)ᵀ * π.permMatrix ℝ = 1 := by
  rw [transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

/-- The cycle `0 ↦ 1 ↦ ⋯ ↦ q ↦ 0` puts the last coordinate in front of the others. -/
theorem leftBlock_finRotate_mulVec_snoc (f : Fin q ⊕ Fin n → ℝ) (a : ℝ) :
    leftBlock n ((finRotate (q + 1))⁻¹.permMatrix ℝ) *ᵥ snoc f a = consLeft f a := by
  rw [leftBlock_mulVec, permMatrix_mulVec]
  funext i
  rcases i with i | j
  · induction i using Fin.cases with
    | zero =>
      have h : (finRotate (q + 1))⁻¹ 0 = Fin.last q := (Equiv.symm_apply_eq _).2 finRotate_last.symm
      show snoc f a (Sum.inl ((finRotate (q + 1))⁻¹ 0)) = _
      rw [h]
      simp
    | succ i =>
      have h : (finRotate (q + 1))⁻¹ i.succ = i.castSucc := (Equiv.symm_apply_eq _).2 (by simp)
      show snoc f a (Sum.inl ((finRotate (q + 1))⁻¹ i.succ)) = _
      rw [h]
      simp
  · rfl

end StiefelThom

namespace SymmetryType.Stabilization

open SequentialSpectrum StiefelThom

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization) {q : ℕ}

/-- An orthogonal matrix acts on the spaces of `MTH`. -/
def moveLevel {M : Matrix (Fin q) (Fin q) ℝ} (hM : Mᵀ * M = 1) :
    C(T.madsenTillmann.space q, T.madsenTillmann.space q) :=
  ⟨Quot.map (Sigma.map id fun k => Space.moveFirst hM (T.ρ k)) fun a b h => by
      subst h
      exact congrArg (Sigma.mk (a.1 + 1)) (Space.moveFirst_stab hM (φ := T.incl a.1)
        (fun γ => congrArg Subtype.val (T.ρ_incl a.1 γ))
        (fun γ z => MilnorJoin.mapFun_smul (T.incl a.1) γ z) a.2),
    continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun k =>
      continuous_sigmaMk.comp (Space.continuous_moveFirst hM (T.ρ k))))⟩

/-- A permutation of the coordinates acts on the spaces of `MTH`. -/
def permuteLevel (π : Equiv.Perm (Fin q)) : C(T.madsenTillmann.space q, T.madsenTillmann.space q) :=
  T.moveLevel (transpose_permMatrix_mul π⁻¹)

/-- **The map `λ` of a symmetric spectrum**: in every level the map `MTH ∧ S¹ → MTH[1]` is, up to
a homotopy that fixes the base point, the structure map followed by the cycle which puts the last
coordinate in front of the others. -/
theorem madsenTillmannShift_homotopicRel (q : ℕ) :
    (Hom.app T.madsenTillmannShift q :
        C(T.madsenTillmann.suspension.space q, T.madsenTillmann.space (q + 1))).HomotopicRel
      ((T.permuteLevel (finRotate (q + 1))).comp (T.madsenTillmann.suspensionCollapse q))
      {T.madsenTillmann.suspension.base q} := by
  refine T.homotopicRel_of_sweep ⟨fun _ => _, continuous_const⟩
    (fun _ => transpose_permMatrix_mul (finRotate (q + 1))⁻¹) (fun k x t => ?_) fun k x t => ?_
  · refine congrArg (fun y => Quot.mk (T.StageRel (q + 1)) ⟨k, y⟩) ?_
    induction x using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · exact congrArg (Space.mk _)
          (Disc.sweep_zero _ leftBlock_finRotate_mulVec_snoc t x).symm
      · rfl
  · refine congrArg (fun y => Quot.mk (T.StageRel (q + 1)) ⟨k, y⟩) ?_
    induction x using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · refine congrArg (Space.mk _) (Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_)))
        refine congrArg (leftBlock _ _ *ᵥ ·) ?_
        show snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (t : ℝ) - 1) = _
        simp [Pi.smul_def]
      · rfl

end SymmetryType.Stabilization
