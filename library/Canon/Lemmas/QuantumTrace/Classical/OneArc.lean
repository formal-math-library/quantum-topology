/-
The triangle trace of one stated arc of the model triangle at the classical parameter.
-/
import Canon.Lemmas.QuantumTrace.Classical.Itinerary
import Canon.Lemmas.QuantumTrace.FaceTraceElementary

/-!
# The triangle trace of one arc at `ω = 1`

A closed curve which is cut by the edges of an ideal triangulation leaves in every face pieces
which are arcs between two sides, or arcs which come back to the side through which they entered
the face.  At the parameter `ω = 1` the triangle trace of such a piece, with any states at its
two ends, is the monomial of its states times the entry of the matrix
`Teichmuller.turnMatrix` of the piece whose row is the state of the entry end and whose column
is the state of the exit end.  This is the value of one factor in the state sum which computes
the classical limit of the quantum trace (Bonahon–Wong, *Quantum traces*, Lemma 3 and §1).

An arc between two different sides is a corner generator, read in its direction or in the
opposite one, and its value is that of the Elementary Cases.  An arc which comes back to its
side is a scalar of the stated skein algebra, by `Skein.StatedSkein.mk_returnArc` when its
higher end comes first along the side and by `Skein.StatedSkein.mk_returnArc_of_lt` when its
lower end comes first; at `ω = 1` the two scalars agree, so that the heights of the ends play
no role.

## Main definitions and statements

* `Skein.stateIndex ε`: the index of the state `ε` in the matrices of an itinerary.
* `Skein.triangleTrace_mk_of_isVerticalArc_one`: the triangle trace at `ω = 1` of a vertical arc
  of the model triangle, for all positions of its two ends and all states.
-/

open scoped Manifold ContDiff
open MulOpposite Surface Set

noncomputable section

universe u

namespace Skein

/-- The index of a state as a row or a column of the matrices of an itinerary: `0` for the state
`+` and `1` for the state `-`. -/
def stateIndex (ε : ℤˣ) : Fin 2 :=
  if ε = 1 then 0 else 1

/-- The index of the state `+` is `0`. -/
@[simp] theorem stateIndex_one : stateIndex 1 = 0 := rfl

/-- The index of the state `-` is `1`. -/
@[simp] theorem stateIndex_neg_one : stateIndex (-1) = 1 := rfl

/-- **The triangle trace of one arc at `ω = 1`.**  Let `K` be a vertical arc of the model
triangle from the end `p₁`, on the side `a` at the parameter `s₁` and with the state `ε₁`, to
the end `p₂`, on the side `b` at the parameter `s₂` and with the state `ε₂`; the two sides may
be the same one, and the heights of the ends are arbitrary.  At the parameter `ω = 1` the
triangle trace of the class of `K` is the Weyl ordered monomial with the exponent `ε₁` on the
side `a` and `ε₂` on the side `b`, times the entry of the matrix `Teichmuller.turnMatrix a b`
in the row of the state `ε₁` and the column of the state `ε₂`, where for `a = b` the entry end
`p₁` comes `first` when `s₁ < s₂`; for `a ≠ b` the matrix does not depend on `first`. -/
theorem triangleTrace_mk_of_isVerticalArc_one
    {ψ : TriangleAlgebra ℂ (1 : ℂˣ)⁻¹ ≃ₐ[ℂ] StatedSkein ModelTriangle.orientation.{u} ℂ (1 : ℂˣ)⁻¹}
    (hψ : IsCornerArcPresentation (1 : ℂˣ)⁻¹ ψ)
    {K : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}} {p₁ p₂ : ModelTriangle.{u} × ℝ}
    {ε₁ ε₂ : ℤˣ} (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂) {a b : Fin 3} {s₁ s₂ : ℝ}
    (h₁ : ModelTriangle.triangulation.{u}.IsSidePoint () a s₁ p₁.1)
    (h₂ : ModelTriangle.triangulation.{u}.IsSidePoint () b s₂ p₂.1)
    {first : Prop} [Decidable first] (hfirst : b = a → (first ↔ s₁ < s₂)) :
    triangleTrace 1 ψ (StatedSkein.mk ModelTriangle.orientation ℂ (1 : ℂˣ)⁻¹ K) =
      ((Teichmuller.turnMatrix a b first (stateIndex ε₁) (stateIndex ε₂) : ℝ) : ℂ) •
        ChekhovFock.monomial 1 ModelTriangle.triangulation.{u}.side
          (Pi.single a (ε₁ : ℤ) + Pi.single b (ε₂ : ℤ)) := by
  have hmem : ∀ {k : Fin 3} {s : ℝ} {p : ModelTriangle.{u}},
      ModelTriangle.triangulation.{u}.IsSidePoint () k s p →
      p ∈ ModelTriangle.triangulation.{u}.edgeSet (ModelTriangle.triangulation.{u}.side () k) := by
    rintro k s p ⟨x, hx, -, rfl⟩
    exact ModelTriangle.triangulation.{u}.faceMap_mem_edgeSet hx
  have hgen : ∀ (k : Fin 3) (ε ε' : ℤˣ),
      triangleTrace 1 ψ (ψ (TriangleAlgebra.gen ℂ (1 : ℂˣ)⁻¹ (k, ε, ε'))) =
        IsQuantumTrace.cornerValue 1 ModelTriangle.triangulation.{u}.side () k ε ε' :=
    fun k ε ε' => by simp [triangleTrace, TriangleAlgebra.cornerHom_op_gen]
  have hcv : ∀ (k : Fin 3) (ε ε' : ℤˣ),
      IsQuantumTrace.cornerValue (1 : ℂˣ) ModelTriangle.triangulation.{u}.side () k ε ε' =
        if ε = -1 ∧ ε' = 1 then 0
        else ChekhovFock.monomial 1 ModelTriangle.triangulation.{u}.side
          (Pi.single (k + 1) (ε : ℤ) + Pi.single k (ε' : ℤ)) := fun k ε ε' => by
    simp only [IsQuantumTrace.cornerValue, ModelTriangle.triangulation_side]
    congr!
  have hcases : ∀ a b : Fin 3, a = b ∨ a = b + 1 ∨ b = a + 1 := by decide
  have hd1 : ∀ b : Fin 3, ¬b = b + 1 + 1 := by decide
  have hd2 : ∀ b : Fin 3, b = b + 1 + 2 := by decide
  rcases hcases a b with rfl | rfl | rfl
  · -- a returning arc: its two ends have different parameters and different heights
    have hne : s₁ ≠ s₂ := by
      rintro rfl
      obtain ⟨c, -, -, -, -, hinj, h0, h1⟩ := hK
      exact zero_ne_one (hinj ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        (show (c (0, 0)).1 = (c (1, 0)).1 by rw [h0, h1]; exact h₁.eq h₂))
    have hht : p₁.2 ≠ p₂.2 := by
      obtain ⟨c, hc, -, -, -, -, rfl, rfl⟩ := hK
      refine hc.end_heights_ne ?_ (s := 0) (s' := 0) (by norm_num) (by norm_num)
      rw [IdealTriangulation.connectedComponentIn_boundary_eq
          (IdealTriangulation.isBoundaryEdge_unit _ _) (hmem h₁),
        IdealTriangulation.connectedComponentIn_boundary_eq
          (IdealTriangulation.isBoundaryEdge_unit _ _) (hmem h₂)]
    -- the class of the arc, read from its end which comes first along the side
    have key : ∀ {q₁ q₂ : ModelTriangle.{u} × ℝ} {δ₁ δ₂ : ℤˣ} {t₁ t₂ : ℝ},
        K.IsVerticalArc q₁ q₂ δ₁ δ₂ → q₁.2 ≠ q₂.2 →
        ModelTriangle.triangulation.{u}.IsSidePoint () a t₁ q₁.1 →
        ModelTriangle.triangulation.{u}.IsSidePoint () a t₂ q₂.1 → t₁ < t₂ →
        triangleTrace 1 ψ (StatedSkein.mk ModelTriangle.orientation ℂ (1 : ℂˣ)⁻¹ K) =
          IsQuantumTrace.returnValue (1 : ℂˣ) δ₁ δ₂ •
            (1 : ChekhovFock ℂ (1 : ℂˣ) ModelTriangle.triangulation.{u}.side) := by
      intro q₁ q₂ δ₁ δ₂ t₁ t₂ hq hqne hq₁ hq₂ ht
      have h1 : triangleTrace 1 ψ (1 : StatedSkein ModelTriangle.orientation.{u} ℂ (1 : ℂˣ)⁻¹) =
          1 := by
        simp [triangleTrace]
      have e : IsQuantumTrace.returnValue (1 : ℂˣ)⁻¹ δ₁ δ₂ =
          IsQuantumTrace.returnValue (1 : ℂˣ) δ₁ δ₂ := by rw [inv_one]
      rcases lt_or_gt_of_ne hqne with hlt | hlt
      · rw [StatedSkein.mk_returnArc_of_lt ModelTriangle.orientation
          ModelTriangle.triangulation.{u} ModelTriangle.isSmooth_triangulation ()
          (IdealTriangulation.side_unit_injective _) (1 : ℂˣ)⁻¹ a δ₁ δ₂ K q₁ q₂ hq hlt
          ⟨t₁, t₂, hq₁, hq₂, ht⟩, e, Algebra.algebraMap_eq_smul_one, map_smul, h1]
      · rw [StatedSkein.mk_returnArc ModelTriangle.orientation
          ModelTriangle.triangulation.{u} ModelTriangle.isSmooth_triangulation ()
          (IdealTriangulation.side_unit_injective _) (1 : ℂˣ) a δ₁ δ₂ K q₁ q₂ hq hlt
          ⟨t₁, t₂, hq₁, hq₂, ht⟩, Algebra.algebraMap_eq_smul_one, map_smul, h1]
    have hd3 : ∀ a : Fin 3, ¬a = a + 1 := by decide
    have hd4 : ∀ a : Fin 3, ¬a = a + 2 := by decide
    have hexp : ∀ n : ℤ, (Pi.single a n + Pi.single a (-n) : Fin 3 → ℤ) = 0 := fun n => by
      rw [← Pi.single_add, add_neg_cancel, Pi.single_zero]
    have hexp' : ∀ n : ℤ, (Pi.single a (-n) + Pi.single a n : Fin 3 → ℤ) = 0 := fun n => by
      rw [add_comm, hexp]
    rw [Teichmuller.turnMatrix, if_neg (hd3 a), if_neg (hd4 a)]
    by_cases hf : first
    · rw [if_pos hf, key hK hht h₁ h₂ ((hfirst rfl).1 hf)]
      rcases Int.units_eq_one_or ε₁ with rfl | rfl <;>
        rcases Int.units_eq_one_or ε₂ with rfl | rfl
      all_goals simp [IsQuantumTrace.returnValue, hexp, hexp', ChekhovFock.monomial_zero]
    · rw [if_neg hf, key hK.symm hht.symm h₂ h₁
        (lt_of_le_of_ne (not_lt.1 fun h => hf ((hfirst rfl).2 h)) hne.symm)]
      rcases Int.units_eq_one_or ε₁ with rfl | rfl <;>
        rcases Int.units_eq_one_or ε₂ with rfl | rfl
      all_goals simp [IsQuantumTrace.returnValue, hexp, hexp', ChekhovFock.monomial_zero]
  · rw [← hψ b ε₁ ε₂ K p₁ p₂ hK (hmem h₁) (hmem h₂), hgen, hcv]
    have hm : Teichmuller.turnMatrix (b + 1) b first = !![1, 1; 0, 1] := by
      rw [Teichmuller.turnMatrix, if_neg (hd1 b), if_pos (hd2 b)]
    rw [hm]
    rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> rcases Int.units_eq_one_or ε₂ with rfl | rfl
    all_goals simp
  · rw [← hψ a ε₂ ε₁ K p₂ p₁ hK.symm (hmem h₂) (hmem h₁), hgen, hcv,
      Teichmuller.turnMatrix, if_pos rfl, add_comm (Pi.single (a + 1) _)]
    rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> rcases Int.units_eq_one_or ε₂ with rfl | rfl
    all_goals simp

end Skein
