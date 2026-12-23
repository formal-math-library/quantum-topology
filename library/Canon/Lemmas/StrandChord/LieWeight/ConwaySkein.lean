import Canon.Lemmas.ChordDiagram.Product
import Canon.Lemmas.Jacobi.OfChordSpace
import Canon.Lemmas.Jacobi.SmoothingWeight
import Canon.Lemmas.StrandChord.LieWeight.GeneralLinear
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The skein relation of the Alexander–Conway weights

The weights of a chord diagram for the endomorphisms of spaces of all dimensions `N` are the values
of a power of `N`, and the Alexander–Conway weight is the coefficient of `N`.  So the coefficient of
`N` in the traces of `StrandChord.closedTrace` gives a class function on braids that has their skein
relation, and the Alexander–Conway weights of the closure as its values at the braids that close to
knots.

## Main statements

* `StrandChord.exists_skein_conwayWeight`: this class function.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace StrandChord

open LieModule CompletedChordAlgebra Braid

/-- A linear functional on sequences that gives the coefficient of `N` in every power of `N`. -/
theorem exists_functional_natCast_pow (k : Type*) [Field k] [CharZero k] :
    ∃ L : (ℕ → k) →ₗ[k] k, ∀ c : ℕ, L (fun N => (N : k) ^ c) = if c = 1 then 1 else 0 := by
  let E : Polynomial k →ₗ[k] (ℕ → k) := LinearMap.pi fun N => Polynomial.leval (N : k)
  have hE : LinearMap.ker E = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun p hp => Polynomial.eq_zero_of_infinite_isRoot p
      ((Set.infinite_range_of_injective (Nat.cast_injective (R := k))).mono ?_)
    rintro _ ⟨N, rfl⟩
    exact congrFun hp N
  obtain ⟨g, hg⟩ := E.exists_leftInverse_of_injective hE
  refine ⟨Polynomial.lcoeff k 1 ∘ₗ g, fun c => ?_⟩
  have h : E (Polynomial.X ^ c) = fun N : ℕ => (N : k) ^ c := funext fun N => by
    simp [E]
  rw [← h, LinearMap.comp_apply, ← LinearMap.comp_apply g, hg]
  simp [Polynomial.coeff_X_pow, eq_comm]

/-- **The skein relation of the Alexander–Conway weights.**  There is a class function on the braids
on `n` strands with the skein relation for `e^{h/2} - e^{-h/2}` whose value at a braid that closes
to a knot is the series of the Alexander–Conway weights of the closure. -/
theorem exists_skein_conwayWeight {Φ : CompletedChordAlgebra ℂ (Fin 3)} (h : IsAssociator ℂ Φ)
    (u : (CompletedChordAlgebra ℂ (Fin 1))ˣ) (n : ℕ) :
    ∃ F : BraidGroup n → PowerSeries ℂ, (∀ β γ, F (β * γ) = F (γ * β)) ∧
      (∀ β γ i, F (β * BraidGroup.σ i * γ) - F (β * (BraidGroup.σ i)⁻¹ * γ) =
        PowerSeries.map (algebraMap ℚ ℂ) MelvinMorton.expHalfSub * F (β * γ)) ∧
      ∀ β x₀, (∀ y, (BraidGroup.toPerm n β)⁻¹.SameCycle x₀ y) → ∀ d, PowerSeries.coeff d (F β) =
        Jacobi.conwayWeight ℂ (Jacobi.ofChordSpace ℂ
          (ChordAlgebra.closurePerm ℂ (BraidGroup.toPerm n β) x₀
            (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin n)) d
              ((braidRep h n β).left.val * pull ℂ (fun _ => some 0) u.val)))) := by
  have h2 : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  choose b hb using fun N : ℕ => exists_orthonormal_basis_end ℂ (Fin N → ℂ)
  have hx := fun N => Raw.isInvariantFamily_orthonormal _
    (traceForm_lieInvariant ℂ _ (Fin N → ℂ)) (b N) (hb N) (UniversalEnvelopingAlgebra.ι ℂ)
  obtain ⟨L, hL⟩ := exists_functional_natCast_pow ℂ
  let η := fun N : ℕ => UniversalEnvelopingAlgebra.lift ℂ
    (LieHom.id : Module.End ℂ (Fin N → ℂ) →ₗ⁅ℂ⁆ Module.End ℂ (Fin N → ℂ))
  have hη : ∀ N f, η N (UniversalEnvelopingAlgebra.ι ℂ f) = f := fun N f =>
    UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ f
  let T := fun (N : ℕ) (β : BraidGroup n) => closedTrace (hx N) (η N) h u β
  have key : Jacobi.conwayWeight ℂ ∘ₗ Jacobi.ofChordSpace ℂ = L ∘ₗ LinearMap.pi fun N =>
      ChordDiagram.lieWeightSystem _ (traceForm_lieInvariant ℂ _ (Fin N → ℂ)) (b N) (hb N)
        LieHom.id 1 := by
    refine ChordDiagram.Space.hom_ext fun D => ?_
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    obtain ⟨c, hc, hW⟩ := Jacobi.exists_lieWeightSystem_end_eq_pow (k := ℂ) hw
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Jacobi.ofChordSpace_of,
      Jacobi.conwayWeight_ofChordDiagram ℂ hw, ← if_congr hc rfl rfl, ← hL]
    exact congrArg L (funext fun N => (hW (b N) (hb N)).symm)
  refine ⟨fun β => PowerSeries.mk fun d => L fun N => PowerSeries.coeff d (T N β),
    fun β γ => ?_, fun β γ i => ?_, fun β x₀ hβ d => ?_⟩
  · simp only [T, closedTrace_mul_comm _ h u β γ]
  · ext d
    have hs := fun N => congrArg (PowerSeries.coeff d)
      (closedTrace_skein (hx N) h u (hb N) (hη N) β γ i)
    simp only [map_sub, PowerSeries.coeff_mul] at hs
    rw [map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← map_sub]
    refine (congrArg L ((funext hs).trans (Finset.sum_fn _ _).symm)).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [PowerSeries.coeff_mk]
    exact L.map_smul
      (PowerSeries.coeff p.1 (PowerSeries.map (algebraMap ℚ ℂ) MelvinMorton.expHalfSub))
      fun N => PowerSeries.coeff p.2 (T N (β * γ))
  · rw [PowerSeries.coeff_mk]
    simp only [T, coeff_closedTrace (hx _) h u (hb _) (hη _) hβ]
    exact (LinearMap.congr_fun key _).symm

end StrandChord

end
