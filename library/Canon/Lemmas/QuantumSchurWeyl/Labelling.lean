/-
The Specht modules in Jimbo's normalisation are the specialised Specht modules.
-/
import Canon.Hecke.SpechtSpecialization
import Canon.Lemmas.QuantumSchurWeyl.LabellingGeneric

/-!
# The labelling of the simple modules of the Hecke algebra

For complex `q` with `q * q` generic, `HeckeAlgebraB.spechtRep` is the module that
`HeckeAlgebraB.IsSpechtSpecialization` labels by the diagram
(`HeckeAlgebraB.isSpechtSpecialization_spechtRep`), and it is the only one up to isomorphism
(`HeckeAlgebraB.nonempty_iso_spechtRep`).
-/

namespace HeckeAlgebraB

open Seminormal

variable {n : ℕ}

/-- A Laurent polynomial with integer coefficients is determined by its value at the
indeterminate of `ℚ(X)`. -/
theorem eval₂_ratFuncX_injective :
    Function.Injective (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
      (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨j, f', hf'⟩ := f.exists_T_pow
  have h := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) hf'
  rw [map_mul, hf, zero_mul, LaurentPolynomial.eval₂_toLaurent] at h
  have h' : algebraMap (Polynomial ℚ) (RatFunc ℚ) (f'.map (Int.castRingHom ℚ)) = 0 := by
    rw [← h, Polynomial.map, Polynomial.hom_eval₂]
    refine congrArg₂ (Polynomial.eval₂ · · f') (RingHom.ext_int _ _) ?_
    rw [RatFunc.algebraMap_X]
    rfl
  rw [map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ),
    Polynomial.map_eq_zero_iff (RingHom.injective_int _)] at h'
  rw [h', map_zero] at hf'
  exact (LaurentPolynomial.isUnit_T _).mul_left_eq_zero.1 hf'.symm

/-- Isomorphic representations have the same traces. -/
theorem trace_eq_of_iso {k A : Type*} [Field k] [Ring A] [Algebra k A] {S S' : Hopf.FDRep k A}
    (e : S ≅ S') (a : A) :
    LinearMap.trace k S.V (S.ρ a) = LinearMap.trace k S'.V (S'.ρ a) := by
  have h1 : e.inv.1 ∘ₗ e.hom.1 = LinearMap.id :=
    (Hopf.FDRep.comp_val _ _).symm.trans (congrArg Subtype.val e.hom_inv_id)
  calc LinearMap.trace k S.V (S.ρ a)
      = LinearMap.trace k S.V ((e.inv.1 ∘ₗ e.hom.1) ∘ₗ S.ρ a) := by rw [h1, LinearMap.id_comp]
    _ = LinearMap.trace k S.V (e.inv.1 ∘ₗ (S'.ρ a ∘ₗ e.hom.1)) := by
        rw [LinearMap.comp_assoc, e.hom.2 a]
    _ = LinearMap.trace k S'.V ((S'.ρ a ∘ₗ e.hom.1) ∘ₗ e.inv.1) :=
        LinearMap.trace_comp_comm' _ _
    _ = LinearMap.trace k S'.V (S'.ρ a) := by
        have h2 : e.hom.1 ∘ₗ e.inv.1 = LinearMap.id :=
          (Hopf.FDRep.comp_val _ _).symm.trans (congrArg Subtype.val e.inv_hom_id)
        rw [LinearMap.comp_assoc, h2, LinearMap.comp_id]

/-- **The seminormal Specht modules are the specialised Specht modules.** -/
theorem isSpechtSpecialization_spechtRep (q : ℂˣ) (hq : IsGeneric ((q : ℂ) * q))
    (μ : YoungDiagram) (hμ : μ.card = n) :
    IsSpechtSpecialization q μ hμ (spechtRep q hq μ hμ) := by
  refine ⟨isIrreducibleRep_spechtRep hq μ hμ,
    spechtRep (k := RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) isGeneric_ratFuncX_sq μ hμ,
    isIrreducibleRep_spechtRep isGeneric_ratFuncX_sq μ hμ, fun w => ?_⟩
  obtain ⟨P, hP⟩ := exists_laurent_trace_spechtRep.{0} μ hμ w
  exact ⟨P, hP _ isGeneric_ratFuncX_sq,
    (hP (1 : ℚˣ) isGeneric_one_mul_one).symm.trans (trace_spechtRep_one _ μ hμ w), hP q hq⟩

/-- **The label determines the module.** A module labelled by a diagram is isomorphic to the
seminormal Specht module of that diagram. -/
theorem nonempty_iso_spechtRep (q : ℂˣ) (hq : IsGeneric ((q : ℂ) * q)) {μ : YoungDiagram}
    {hμ : μ.card = n} {S : Hopf.FDRep ℂ (HeckeAlgebraB ℂ ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) 1 n)}
    (h : IsSpechtSpecialization q μ hμ S) : Nonempty (S ≅ spechtRep q hq μ hμ) := by
  obtain ⟨hS, M, hM, hP⟩ := h
  obtain ⟨⟨ξ, hξ⟩, ⟨eM⟩⟩ := exists_iso_spechtRep (k := RatFunc ℚ)
    (v := Units.mk0 RatFunc.X RatFunc.X_ne_zero)
    isGeneric_ratFuncX_sq M hM
  obtain ⟨⟨ν, hν⟩, ⟨eS⟩⟩ := exists_iso_spechtRep hq S hS
  have key : ∀ w : List (Fin (n - 1)), ∃ P : LaurentPolynomial ℤ,
      (∀ {k : Type} [Field k] (v : kˣ) (hv : IsGeneric ((v : k) * v)),
        LinearMap.trace k (spechtRep v hv ξ hξ).V
          ((spechtRep v hv ξ hξ).ρ (w.map (T _ _)).prod) =
            LaurentPolynomial.eval₂ (Int.castRingHom k) v P) ∧
      LaurentPolynomial.eval₂ (Int.castRingHom ℚ) 1 P =
        (μ.spechtSubrep ℚ).toRepresentation.character
          ((finCongr hμ.symm).permCongr (w.map (Braid.BraidGroup.adjSwap n)).prod) ∧
      LinearMap.trace ℂ S.V (S.ρ (w.map (T _ _)).prod) =
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) q P := by
    intro w
    obtain ⟨P, h1, h2, h3⟩ := hP w
    obtain ⟨P', hP'⟩ := exists_laurent_trace_spechtRep.{0} ξ hξ w
    have hPP : P = P' := eval₂_ratFuncX_injective
      (h1.symm.trans ((trace_eq_of_iso eM _).trans (hP' _ isGeneric_ratFuncX_sq)))
    subst hPP
    exact ⟨P, hP', h2, h3⟩
  obtain rfl : ξ = μ := eq_of_trace_spechtRep_eq isGeneric_one_mul_one hξ hμ fun w => by
    obtain ⟨P, h1, h2, -⟩ := key w
    rw [h1 1 isGeneric_one_mul_one, h2, trace_spechtRep_one]
  obtain rfl : ν = ξ := eq_of_trace_spechtRep_eq hq hν hμ fun w => by
    obtain ⟨P, h1, -, h3⟩ := key w
    rw [h1 q hq]
    exact (trace_eq_of_iso eS _).symm.trans h3
  exact ⟨eS⟩

end HeckeAlgebraB
