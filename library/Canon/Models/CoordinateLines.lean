import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space

open scoped InnerProductSpace

noncomputable section

namespace CoordinateLines

/-- The coordinate line `ℂ eᵢ` of `ℂⁿ` at the label `some i`, zero at the basepoint `none`. -/
def coordSpace (n : ℕ) : Option (Fin n) → Submodule ℂ (EuclideanSpace ℂ (Fin n))
  | none => ⊥
  | some i => ℂ ∙ EuclideanSpace.single i 1

/-- The coordinate line at the basepoint `none` is the zero subspace. -/
theorem coordSpace_none (n : ℕ) : coordSpace n none = ⊥ := rfl

/-- Coordinate lines at different labels are orthogonal. -/
theorem coordSpace_isOrtho (n : ℕ) :
    Pairwise fun a b : Option (Fin n) => coordSpace n a ⟂ coordSpace n b := by
  rintro (_ | i) (_ | j) hij
  · exact absurd rfl hij
  · exact Submodule.isOrtho_bot_left
  · exact Submodule.isOrtho_bot_right
  · have hij' : i ≠ j := fun h => hij (congrArg some h)
    simp only [coordSpace]
    rw [Submodule.isOrtho_span]
    rintro u rfl v rfl
    simp [EuclideanSpace.inner_single_left, hij']

/-- The coordinate line at a label `some i` is not the zero subspace. -/
theorem coordSpace_some_ne_bot (n : ℕ) (i : Fin n) : coordSpace n (some i) ≠ ⊥ := by
  simp [coordSpace]

/-- The coordinate lines at the labels `some i` together span `ℂⁿ`. -/
theorem iSup_coordSpace_some (n : ℕ) : ⨆ i : Fin n, coordSpace n (some i) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  rw [← (EuclideanSpace.basisFun (Fin n) ℂ).sum_repr x]
  refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ?_
  exact Submodule.smul_mem _ _ (by simp [coordSpace, EuclideanSpace.basisFun_apply])

/-- Collapsing every label `some i` of `(Option (Fin n), none)` to the one label `some ()` of
`(Option Unit, none)` sums the coordinate lines to the whole of `ℂⁿ`. -/
theorem iSup_coordSpace_collapse (n : ℕ) :
    ⨆ a : {a : Option (Fin n) // Option.map (fun _ => ()) a = some ()}, coordSpace n a.1 = ⊤ :=
  eq_top_iff.2 <| (iSup_coordSpace_some n).symm.le.trans <|
    iSup_le fun i => le_iSup_of_le ⟨some i, rfl⟩ le_rfl

/-- The line `ℂ eᵢ` of `ℓ²(ℕ, ℂ)` at the label `some i` of `(Option (Fin 2), none)`, zero at the
basepoint `none`. -/
def ell2Space : Option (Fin 2) → Submodule ℂ (lp (fun _ : ℕ => ℂ) 2)
  | none => ⊥
  | some i => ℂ ∙ lp.single 2 (i : ℕ) (1 : ℂ)

/-- The line of `ℓ²(ℕ, ℂ)` at the basepoint `none` is the zero subspace. -/
theorem ell2Space_none : ell2Space none = ⊥ := rfl

/-- Lines of `ℓ²(ℕ, ℂ)` at different labels are orthogonal. -/
theorem ell2Space_isOrtho : Pairwise fun a b : Option (Fin 2) => ell2Space a ⟂ ell2Space b := by
  rintro (_ | i) (_ | j) hij
  · exact absurd rfl hij
  · exact Submodule.isOrtho_bot_left
  · exact Submodule.isOrtho_bot_right
  · have hij' : (i : ℕ) ≠ j := fun h => hij (congrArg some (Fin.ext h))
    simp only [ell2Space]
    rw [Submodule.isOrtho_span]
    rintro u rfl v rfl
    rw [lp.inner_single_left]
    simp [Pi.single_eq_of_ne hij']

/-- The line of `ℓ²(ℕ, ℂ)` at a label `some i` is not the zero subspace. -/
theorem ell2Space_some_ne_bot (i : Fin 2) : ell2Space (some i) ≠ ⊥ := by
  simp only [ell2Space, ne_eq, Submodule.span_singleton_eq_bot]
  intro h
  have := congrArg (fun f : lp (fun _ : ℕ => ℂ) 2 => f (i : ℕ)) h
  simp at this

/-- Each labelled line of `ℓ²(ℕ, ℂ)` is finite-dimensional. -/
theorem finiteDimensional_ell2Space (a : Option (Fin 2)) : FiniteDimensional ℂ (ell2Space a) := by
  cases a with
  | none => exact finiteDimensional_bot ℂ _
  | some i => exact FiniteDimensional.span_singleton ℂ _

/-- The sum of the labelled lines of `ℓ²(ℕ, ℂ)` is finite-dimensional. -/
theorem finiteDimensional_iSup_ell2Space : FiniteDimensional ℂ ↥(⨆ a, ell2Space a) :=
  haveI := finiteDimensional_ell2Space
  Submodule.finiteDimensional_iSup _

end CoordinateLines

end
