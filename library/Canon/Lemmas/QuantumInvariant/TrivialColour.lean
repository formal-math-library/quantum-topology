/-
The trivial colour: its state sum is `1` on every closed braid.
-/
import Canon.Lemmas.QuantumInvariant.ModuleIndependence
import Canon.Lemmas.QuantumInvariant.TrivialBraiding
import Canon.Lemmas.QuantumInvariant.FlipValue

/-!
# The state sum of the trivial colour

The colour `V_0` gives every closed braid the state sum `1`, for every Cartan datum of finite
type and a parameter that is not a root of unity: the state sum does not depend on the module
that contains `V_0`, and in one copy of the trivial module the braiding is the exchange of the
factors.

## Main results

* `QuantumInvariant.braidValue_trivialRep_fin_one`: the state sum in one copy of the trivial
  module is the product of the coefficients of `V_0`.
* `QuantumInvariant.braidValue_single_zero`: the state sum of the trivial colour is `1`.
-/

open QuantumGroup QuantumInvariant.IsLinkValue

namespace QuantumInvariant

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ)

/-- One copy of the trivial module is a sum of highest weight modules with the colour `0`. -/
theorem isHighestWeightSum_trivialRep_fin_one :
    IsHighestWeightSum C s (trivialRep C s 1) (fun _ => (0 : I → ℤ)) := by
  refine ⟨fun u a b h => absurd rfl h, fun a => ⟨⟨fun _ => 1, ?_, fun b h => absurd rfl h,
    fun i => ?_, fun i => ?_⟩, ?_⟩⟩
  · exact fun h => one_ne_zero (congrFun h 0)
  · simp
  · simp
  · intro y hy _ t _
    have hy0 : y 0 ≠ 0 := fun h => hy (funext fun b => by rw [Subsingleton.elim b 0, h]; rfl)
    refine ⟨algebraMap K _ (t 0 / y 0), ?_⟩
    funext b
    rw [Subsingleton.elim b 0, AlgHom.commutes, Matrix.algebraMap_eq_diagonal,
      Matrix.mulVec_diagonal]
    simp [div_mul_cancel₀ _ hy0]

/-- Every vector of the trivial module has the weight `0`. -/
theorem iSup_weightVectors_trivialRep (N : ℕ) :
    ⨆ μ, weightVectors C s (trivialRep C s N) μ = ⊤ := by
  refine eq_top_iff.2 fun x _ => Submodule.mem_iSup_of_mem (0 : I → ℤ) fun i => ?_
  simp

/-- The state sum of a braid word in one copy of the trivial module is the product over the
components of the closure of the coefficients of `V_0` in their colours. -/
theorem braidValue_trivialRep_fin_one (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    {w₀ : List I} (hw₀ : C.IsLongestWord w₀) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (ω : ReshetikhinTuraev.Component w → (I → ℤ) → K) :
    braidValue C s (trivialRep C s 1) (fun _ => 0)
        (braiding C s (trivialRep C s 1) (trivialRep C s 1) w₀) w ω = ∏ k, ω k 0 := by
  classical
  have hc : braiding C s (trivialRep C s 1) (trivialRep C s 1) w₀ = flipMatrix (Fin 1) K :=
    braiding_trivialRep_right hq (iSup_weightVectors_trivialRep C s 1) hw₀ 1
  have hK : (powOp (trivialRep C s 1 (Uq.K K (s ^ C.index) (RootDatum.rootLattice C)
      (-C.twoRho))) : Matrix (Fin n → Fin 1) (Fin n → Fin 1) K) = 1 := by
    rw [trivialRep_K]
    ext f g
    rw [Subsingleton.elim g f]
    simp [powOp]
  unfold braidValue
  rw [hc, hK, one_mul]
  refine (sum_prod_mul_wordOp_flipMatrix (fun _ : Fin 1 => (0 : I → ℤ)) w ω).trans ?_
  simp

/-- **The state sum of the trivial colour is `1`**, for every closed braid, in every sum of
highest weight modules that contains the trivial module. -/
theorem braidValue_single_zero (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K} {col : ι → I → ℤ}
    (hρ : IsHighestWeightSum C s ρ col) {w₀ : List I} (hw₀ : C.IsLongestWord w₀)
    (h0 : (0 : I → ℤ) ∈ Set.range col) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    braidValue C s ρ col (braiding C s ρ ρ w₀) w (fun _ => Pi.single 0 1) = 1 := by
  classical
  rw [braidValue_eq_of_isHighestWeightSum C s ρ (trivialRep C s 1) hq hρ
    (isHighestWeightSum_trivialRep_fin_one C s) hw₀ hw₀ w _ fun k μ h => ?_,
    braidValue_trivialRep_fin_one C s hq hw₀ w]
  · simp
  · obtain rfl : μ = 0 := by
      by_contra hμ
      exact h (Pi.single_eq_of_ne hμ _)
    exact ⟨h0, 0, rfl⟩

end QuantumInvariant
