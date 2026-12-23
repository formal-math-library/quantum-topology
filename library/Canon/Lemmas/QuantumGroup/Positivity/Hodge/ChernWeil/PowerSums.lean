/-
Power sums of the curvatures of orthogonal lines with the same span.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.ChernWeil.LineConnection
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.ChernWeil.Transgression
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Classes
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Power sums of curvatures

If two finite families of pairwise orthogonal lines in `ℂ^Y` span the same space at every point,
the power sums of positive degree of their curvatures differ by exact forms.

* `HodgeRiemann.ChartAtlas.LineField.curvatureClass`: the class of the curvature.
* `HodgeRiemann.ChartAtlas.LineField.sum_curvatureClass_pow_sub_mem_exactIdeal`: the theorem.
-/

open Matrix
open scoped ContDiff InnerProductSpace

noncomputable section

namespace HodgeRiemann.ChartAtlas.LineField

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d}

section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The curvature of a line field as an element of the algebra of closed forms. -/
def curvatureClass (L : X.LineField F) : X.classForms :=
  ⟨L.curvature, mem_classForms L.isClosedTwoForm_curvature⟩

end

variable {Y : Type*} [Fintype Y]

/-- The curvature less the derivative of the connection defect, in the algebra of closed forms. -/
def connectionClass (L : X.LineField (EuclideanSpace ℂ Y)) : X.classForms :=
  ⟨L.curvature - extD L.connectionDefect, mem_classForms
    (L.isClosedTwoForm_curvature.sub_extD L.isGlobal_connectionDefect L.connectionDefect_mem_gr)⟩

theorem mk_connectionClass (L : X.LineField (EuclideanSpace ℂ Y)) :
    Ideal.Quotient.mk X.exactIdeal L.connectionClass =
      Ideal.Quotient.mk X.exactIdeal L.curvatureClass := by
  rw [eq_comm, Ideal.Quotient.eq, mem_exactIdeal]
  exact ⟨L.connectionDefect, L.isGlobal_connectionDefect, (sub_sub_cancel _ _).symm⟩

theorem mul_projForms_eq_zero [DecidableEq Y] {L M : X.LineField (EuclideanSpace ℂ Y)}
    (h : ∀ σ z, ⟪L.vec σ z, M.vec σ z⟫_ℂ = 0) : L.projForms * M.projForms = 0 := by
  refine (formMatrix_mul (P := fun _ _ => 0) _ _
    (fun _ _ => X.scalarForms_mem_globalForms (fun _ => contDiff_const) fun _ _ _ _ => rfl)
    fun σ z => ?_).trans (formMatrix_eq_zero _ fun _ _ => rfl)
  rw [lineProjector, lineProjector, Matrix.mul_assoc, ← Matrix.mul_assoc (realFrame (L.vec σ z))ᵀ,
    transpose_realFrame_mul_of_inner_eq_zero (h σ z), Matrix.zero_mul, Matrix.mul_zero]

theorem projForms_mul_self [DecidableEq Y] (L : X.LineField (EuclideanSpace ℂ Y)) :
    L.projForms * L.projForms = L.projForms := by
  refine formMatrix_mul _ _ _ fun σ z => ?_
  rw [lineProjector, Matrix.mul_assoc, ← Matrix.mul_assoc (realFrame (L.vec σ z))ᵀ,
    transpose_realFrame_mul_self (L.ne_zero σ z), Matrix.one_mul]

theorem commute_rotationForms_projForms [DecidableEq Y] (L : X.LineField (EuclideanSpace ℂ Y)) :
    Commute (rotationForms Y X) L.projForms := by
  refine Matrix.ext fun i l => Subtype.ext ?_
  rw [rotationForms, projForms, coe_mul_formMatrix, coe_mul_formMatrix]
  simp only [rotation_mul_lineProjector]

theorem isMatHom_projForms [DecidableEq Y] (L : X.LineField (EuclideanSpace ℂ Y)) :
    X.globalDifferential.IsMatHom 0 L.projForms :=
  isMatHom_formMatrix _

theorem coe_sum_projForms [DecidableEq Y] {κ : Type*} [Fintype κ]
    (N : κ → X.LineField (EuclideanSpace ℂ Y)) (i l : Y × Fin 2) :
    (((∑ b, (N b).projForms) i l) : ι → (Fin d → ℂ) → Form d) =
      scalarForms ι d fun σ z => (∑ b, lineProjector ((N b).vec σ z)) i l := by
  simp only [Matrix.sum_apply, AddSubmonoidClass.coe_finsetSum]
  funext σ z
  simp [Finset.sum_apply, scalarForms_apply, projForms, formMatrix, map_sum]

variable {κ μ : Type*} [Fintype κ] [Fintype μ]

/-- The sum of the traces of the powers of the curvatures of a full family is exact. -/
theorem trace_sum_mem_range [DecidableEq Y] (N : κ → X.LineField (EuclideanSpace ℂ Y))
    (hN : ∀ σ z, Pairwise fun b c => ⟪(N b).vec σ z, (N c).vec σ z⟫_ℂ = 0) (e : ℕ) :
    (∑ b, ((rotationForms Y X * ((N b).projForms * (X.globalDifferential.matD (N b).projForms *
        X.globalDifferential.matD (N b).projForms))) ^ (e + 1)).trace) +
      ((rotationForms Y X * ((1 - ∑ b, (N b).projForms) *
        (X.globalDifferential.matD (1 - ∑ b, (N b).projForms) *
          X.globalDifferential.matD (1 - ∑ b, (N b).projForms)))) ^ (e + 1)).trace ∈
      LinearMap.range X.globalDifferential.d := by
  classical
  have hmul : ∀ b, (N b).projForms * ∑ c, (N c).projForms = (N b).projForms := fun b => by
    rw [Finset.mul_sum, Finset.sum_eq_single b (fun c _ hc => mul_projForms_eq_zero
      fun σ z => hN σ z hc.symm) (by simp), projForms_mul_self]
  have hmul' : ∀ b, (∑ c, (N c).projForms) * (N b).projForms = (N b).projForms := fun b => by
    rw [Finset.sum_mul, Finset.sum_eq_single b (fun c _ hc => mul_projForms_eq_zero
      fun σ z => hN σ z hc) (by simp), projForms_mul_self]
  let P : Option κ → Matrix (Y × Fin 2) (Y × Fin 2) X.globalForms :=
    fun o => o.elim (1 - ∑ b, (N b).projForms) fun b => (N b).projForms
  have h := GradedDifferential.sum_trace_pow_mem_range (G := X.globalDifferential) (P := P)
    ?_ ?_ ?_ ?_ (isMatHom_rotationForms X) (matD_rotationForms X) ?_ e
  · rw [Fintype.sum_option, add_comm] at h
    exact h
  · rintro (_ | b)
    · intro i l
      simp only [P, Option.elim_none, Matrix.sub_apply, Matrix.sum_apply]
      exact sub_mem (GradedDifferential.isMatHom_one i l)
        (Submodule.sum_mem _ fun b _ => (N b).isMatHom_projForms i l)
    · exact (N b).isMatHom_projForms
  · rintro (_ | b) (_ | c) hbc <;> simp only [P, Option.elim_none, Option.elim_some]
    · exact absurd rfl hbc
    · rw [Matrix.sub_mul, Matrix.one_mul, hmul', sub_self]
    · rw [Matrix.mul_sub, Matrix.mul_one, hmul, sub_self]
    · exact mul_projForms_eq_zero fun σ z => hN σ z fun h => hbc (congrArg some h)
  · rintro (_ | b) <;> simp only [P, Option.elim_none, Option.elim_some]
    · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Finset.sum_mul]
      simp [hmul]
    · exact projForms_mul_self _
  · simp [P, Fintype.sum_option]
  · rintro (_ | b) <;> simp only [P, Option.elim_none, Option.elim_some]
    · exact (Commute.one_right _).sub_right
        (Commute.sum_right _ _ _ fun b _ => commute_rotationForms_projForms _)
    · exact commute_rotationForms_projForms _

/-- **The power sums of the curvatures of orthogonal families with the same span agree up to
exact forms.** -/
theorem sum_curvatureClass_pow_sub_mem_exactIdeal
    (N : κ → X.LineField (EuclideanSpace ℂ Y)) (M : μ → X.LineField (EuclideanSpace ℂ Y))
    (hN : ∀ σ z, Pairwise fun b c => ⟪(N b).vec σ z, (N c).vec σ z⟫_ℂ = 0)
    (hM : ∀ σ z, Pairwise fun b c => ⟪(M b).vec σ z, (M c).vec σ z⟫_ℂ = 0)
    (hspan : ∀ σ z, Submodule.span ℂ (Set.range fun b => (N b).vec σ z) =
      Submodule.span ℂ (Set.range fun b => (M b).vec σ z)) {k : ℕ} (hk : 0 < k) :
    ∑ b, (N b).curvatureClass ^ k - ∑ b, (M b).curvatureClass ^ k ∈ X.exactIdeal := by
  classical
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hsum : ∑ b, (N b).projForms = ∑ b, (M b).projForms :=
    Matrix.ext fun i l => Subtype.ext <| by
      rw [coe_sum_projForms, coe_sum_projForms]
      congr 1
      funext σ z
      rw [sum_lineProjector_eq (fun b => (N b).ne_zero σ z) (fun b => (M b).ne_zero σ z)
        (hN σ z) (hM σ z) (hspan σ z)]
  have hd := sub_mem (trace_sum_mem_range N hN e) (trace_sum_mem_range M hM e)
  rw [hsum, add_sub_add_right_eq_sub] at hd
  obtain ⟨η, hη⟩ := hd
  have hη' : extD η.1 = _ := congrArg Subtype.val hη
  simp only [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum,
    coe_trace_pow_mul_projForms, ← Finset.smul_sum, ← smul_sub] at hη'
  set r : ℝ := 2 * (-(1 / 2)) ^ (e + 1)
  have hr : r ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero _ (by norm_num))
  have hmem : ∑ b, (N b).connectionClass ^ (e + 1) - ∑ b, (M b).connectionClass ^ (e + 1) ∈
      X.exactIdeal := by
    refine mem_exactIdeal.2 ⟨r⁻¹ • η.1, X.globalForms.smul_mem η.2 _, ?_⟩
    rw [X.extD_smul _ η.2, hη', smul_smul, inv_mul_cancel₀ hr, one_smul]
    simp [connectionClass]
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hmem ⊢
  simpa only [map_sub, map_sum, map_pow, mk_connectionClass] using hmem

end HodgeRiemann.ChartAtlas.LineField
