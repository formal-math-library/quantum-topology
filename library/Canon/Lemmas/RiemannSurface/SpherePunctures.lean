import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Complex.Basic
import Canon.Lemmas.Brouwer.Sphere

/-!
# The Riemann sphere without one or two points

The one-point compactification `OnePoint ℂ` of the plane without the point `∞` is the plane, which
is contractible; without the two points `0` and `∞` it is the punctured plane, which is connected
and not contractible.
-/

open Set OnePoint

namespace OnePoint

/-- The sphere without the points `0` and `∞` is the image of the punctured plane. -/
theorem compl_zero_infty :
    ({((0 : ℂ) : OnePoint ℂ), ∞}ᶜ : Set (OnePoint ℂ)) = (↑) '' ({0}ᶜ : Set ℂ) := by
  ext z
  induction z using OnePoint.rec with
  | infty => simp
  | coe w => simp

/-- The plane is homeomorphic to the sphere without the point `∞`, by the inclusion. -/
noncomputable def homeomorphComplInfty : ℂ ≃ₜ ({∞}ᶜ : Set (OnePoint ℂ)) :=
  (isOpenEmbedding_coe (X := ℂ)).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr compl_infty.symm)

@[simp]
theorem coe_homeomorphComplInfty (z : ℂ) : (homeomorphComplInfty z : OnePoint ℂ) = z :=
  rfl

/-- The punctured plane is homeomorphic to the sphere without the points `0` and `∞`, by the
inclusion. -/
noncomputable def homeomorphComplZeroInfty :
    ({0}ᶜ : Set ℂ) ≃ₜ ({((0 : ℂ) : OnePoint ℂ), ∞}ᶜ : Set (OnePoint ℂ)) :=
  ((isOpenEmbedding_coe (X := ℂ)).isEmbedding.comp
    Topology.IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr (by rw [compl_zero_infty, range_comp, Subtype.range_coe]))

@[simp]
theorem coe_homeomorphComplZeroInfty (w : ({0}ᶜ : Set ℂ)) :
    (homeomorphComplZeroInfty w : OnePoint ℂ) = (w : ℂ) :=
  rfl

/-- The sphere without the point `∞` is connected. -/
theorem isConnected_compl_infty : IsConnected ({∞}ᶜ : Set (OnePoint ℂ)) := by
  rw [compl_infty]
  exact isConnected_range continuous_coe

/-- The sphere without the point `∞` is contractible: it is the plane. -/
theorem contractibleSpace_compl_infty : ContractibleSpace ({∞}ᶜ : Set (OnePoint ℂ)) :=
  homeomorphComplInfty.symm.contractibleSpace

/-- The sphere without the points `0` and `∞` is connected. -/
theorem isConnected_compl_zero_infty :
    IsConnected ({((0 : ℂ) : OnePoint ℂ), ∞}ᶜ : Set (OnePoint ℂ)) := by
  rw [compl_zero_infty]
  exact (isConnected_compl_singleton_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0).image _
    continuous_coe.continuousOn

/-- The sphere without the points `0` and `∞` is not contractible: it is the punctured plane. -/
theorem not_contractibleSpace_compl_zero_infty :
    ¬ ContractibleSpace ({((0 : ℂ) : OnePoint ℂ), ∞}ᶜ : Set (OnePoint ℂ)) := fun _ =>
  Brouwer.not_contractibleSpace_compl_zero (E := ℂ) homeomorphComplZeroInfty.contractibleSpace

end OnePoint
