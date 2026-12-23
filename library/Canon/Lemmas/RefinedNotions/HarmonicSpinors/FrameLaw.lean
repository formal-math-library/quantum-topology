import Canon.Lemmas.Supergeometry.OddFrameChanges
import Canon.Supergeometry.EuclideanFieldTheory.Bordism.Spinors
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The determinant of spinors in a frame

## Main results

* `RefinedNotions.HarmonicSpinor.det_of_isChange`: a change of the frame multiplies the determinant by
  the factor of the twist `T^1`.
-/

open TopologicalSpace

noncomputable section

universe u

namespace RefinedNotions

open Supermanifold OddFamily SuperCommAlgebra

variable {S T T' : Supermanifold.{u}} {Y : OddFamily S} {U : Opens S.space} {k : ℕ}

namespace HarmonicSpinor

/-- The value of a spinor in a member of another frame. -/
theorem coeff_of_isChange {φ : Y.Frame T k} {φ' : Y.Frame T' k} {r : Hom T' T}
    {σ : Equiv.Perm (Fin k)} {g : Fin k → OddIsometry (T'.functions ⊤)}
    (hg : φ.IsChange φ' r σ g) (h : φ.IsOver U) (h' : φ'.IsOver U) (ψ : HarmonicSpinor Y U)
    (i : Fin k) : ψ.coeff (φ'.map i) h' =
      ⟨(g i).sign, (g i).parity_sign⟩ * onEven r.onGlobal (ψ.coeff (φ.map (σ i)) h) := by
  obtain ⟨⟨b, m⟩, u⟩ := φ'
  obtain rfl : b = φ.base.comp r := hg.1
  have e : m i = (φ.map (σ i)).comp (lineIsometry r (g i)) := Isometry.ext (hg.2 i)
  refine Subtype.ext ?_
  refine (congrArg (fun a : Isometry _ _ _ => (ψ.coeff a h').1) e).trans
    ((ψ.coeff_comp (φ.map (σ i)) (lineIsometry r (g i)) h).trans ?_)
  rw [sign_lineIsometry]
  rfl

/-- A change of the frame multiplies the determinant of `k` spinors by the factor of the twist
`T^1`. -/
theorem det_of_isChange {φ : Y.Frame T k} {φ' : Y.Frame T' k} {r : Hom T' T}
    {σ : Equiv.Perm (Fin k)} {g : Fin k → OddIsometry (T'.functions ⊤)}
    (hg : φ.IsChange φ' r σ g) (h : φ.IsOver U) (h' : φ'.IsOver U)
    (ψ : Fin k → HarmonicSpinor Y U) :
    ((Matrix.of fun i j => (ψ i).coeff (φ'.map j) h').det : T'.functions ⊤) =
      twistFactor 1 σ g * r.onGlobal (Matrix.of fun i j => (ψ i).coeff (φ.map j) h).det.1 := by
  let ε (i : Fin k) : evenElements (T'.functions ⊤) := ⟨(g i).sign, (g i).parity_sign⟩
  let A := Matrix.of fun i j => (ψ i).coeff (φ.map j) h
  have e : Matrix.of (fun i j => (ψ i).coeff (φ'.map j) h') = Matrix.of fun i j => ε j *
      (((onEven r.onGlobal).mapMatrix A).submatrix id σ) i j :=
    Matrix.ext fun i j => coeff_of_isChange hg h h' (ψ i) j
  have hε : ((∏ i, ε i : evenElements (T'.functions ⊤)) : T'.functions ⊤) =
      (List.ofFn fun i => (g i).sign).prod := by
    rw [← List.prod_ofFn]
    exact (map_list_prod (evenElements _).val _).trans (by rw [List.map_ofFn]; rfl)
  have e' : (Matrix.of fun i j => (ψ i).coeff (φ'.map j) h').det =
      ((Equiv.Perm.sign σ : ℤ) : evenElements (T'.functions ⊤)) * (∏ i, ε i) *
        onEven r.onGlobal A.det := by
    rw [e, Matrix.det_mul_row, Matrix.det_permute', ← RingHom.map_det, ← mul_assoc,
      mul_comm (∏ i, ε i)]
  refine (congrArg Subtype.val e').trans (congrArg (· * _) ?_)
  refine (congrArg₂ (· * ·) (map_intCast (evenElements (T'.functions ⊤)).val _) hε).trans ?_
  exact (pow_one _).symm

end HarmonicSpinor

end RefinedNotions

end
