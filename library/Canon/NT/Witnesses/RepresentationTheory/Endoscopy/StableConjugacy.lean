import Canon.RepresentationTheory.Endoscopy.StableConjugacy
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.KrullTopology
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

noncomputable section

namespace NT.Witnesses.RepresentationTheory.Endoscopy.StableConjugacy

open GaloisCohomology

/-- The Galois action of `Gal(ℂ/ℝ)` on `GL₂(ℂ)`, entrywise. -/
def galGL2 : (ℂ ≃ₐ[ℝ] ℂ) →* MulAut (GL (Fin 2) ℂ) where
  toFun σ := Units.mapEquiv (σ.mapMatrix (m := Fin 2)).toMulEquiv
  map_one' := by ext; simp
  map_mul' σ τ := by ext; simp

/-- The Galois action of `Gal(ℂ/ℝ)` on `𝔤𝔩₂(ℂ)`, entrywise. -/
def galGl2 : (ℂ ≃ₐ[ℝ] ℂ) →* Equiv.Perm (Matrix (Fin 2) (Fin 2) ℂ) where
  toFun σ := (σ.mapMatrix (m := Fin 2)).toEquiv
  map_one' := by ext; simp
  map_mul' σ τ := by ext; simp

def gamma0 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

/-- `γ₀` is `Gal(ℂ/ℝ)`-fixed: its entries are real. -/
theorem galGl2_gamma0 (σ : ℂ ≃ₐ[ℝ] ℂ) : galGl2 σ gamma0 = gamma0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [galGl2, gamma0, map_neg]

/-- The pair `(1, !![0, -1; 1, 0])` for `GL₂` over `ℝ`: the trivial `GL₂`-torsor and the
elliptic regular semisimple point of characteristic polynomial `x² + 1`. -/
def twistedPairGL2 : TwistedPair galGL2 (Matrix (Fin 2) (Fin 2) ℂ) := ⟨1, gamma0⟩

/-- The pair `twistedPairGL2` is an object of `[𝔤/G](ℝ)`: it is the base point at `γ₀`. -/
theorem twistedPairGL2_eq_basepoint :
    (basepoint galGL2 galGl2 gamma0 galGl2_gamma0).1 = twistedPairGL2 := rfl

end NT.Witnesses.RepresentationTheory.Endoscopy.StableConjugacy
