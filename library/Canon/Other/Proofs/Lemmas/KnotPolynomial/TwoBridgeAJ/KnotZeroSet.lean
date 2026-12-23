import Canon.Other.Proofs.CharacterVariety.KnotAPolynomial
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.DegreeBound
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TwoBridgeAJ.KnotClassicalLimit
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TwoBridgeAJ.ZeroSet

/-!
# The zeros at `t = -1` of the recurrence polynomial of a knot

The skein module of the complement of a knot carries the pairing with the coloured core and the
action of the skein algebra of the torus next to the knot. Where it is finite over the polynomials
in the meridian, the zeros of the recurrence polynomial at `t = -1` are, up to lines of constant
`m`, an algebraic subset of those of the A-polynomial with the factor `L - 1`.

## Main results

* `Canon.Knot.sphereExteriorPairing_meridianAction`
* `Canon.Knot.exists_mEssentiallyEqualSets_reduceAtNegOne`
-/

noncomputable section

open Polynomial LaurentPolynomial Canon.KnotPolynomial Canon.CharacterVariety Canon.QuantumTorus
open Canon.Skein Canon.Skein.Torus
open scoped Manifold ContDiff

-- Needed to find the module structures over a localisation.
set_option maxSynthPendingDepth 3

namespace Canon.Knot

open Skein.SpaceBracket (evalAt)

variable {K : Knot}

/-- The operator that adds a meridian multiplies the pairing with the colours by the eigenvalue. -/
theorem sphereExteriorPairing_meridianAction {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hi : Function.Injective τ)
    (ho : IsOrientationPreserving SolidTorus.orientation (standardOrientation 3) τ)
    (hcore : Set.range (fun z : Circle => τ (z, 0)) = K.1.image) {R : Type*} [CommRing R] (A : Rˣ)
    (s : SkeinModule K.complementOrientation R A) (n : ℤ) :
    sphereExteriorPairing hτ hi ho hcore A (meridianAction hτ hi ho hcore A s) n =
      -(((A ^ (2 * n) : Rˣ) : R) + ((A ^ (-(2 * n)) : Rˣ) : R)) *
        sphereExteriorPairing hτ hi ho hcore A s n := by
  induction s using SkeinModule.induction_on with
  | h0 => simp
  | hadd u v hu hv => simp only [map_add, Pi.add_apply, hu, hv, mul_add]
  | hmk r L =>
    obtain ⟨U, hU⟩ := K.exists_meridianExtension L
    rw [map_smul, map_smul, map_smul, meridianAction_mk hτ hi ho hcore A hU, Pi.smul_apply,
      Pi.smul_apply, sphereExteriorPairing_meridian hτ hi ho hcore A hU n, mul_smul_comm]

variable {X : SkeinModule K.complementOrientation ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit →ₗ[ℂ[T;T⁻¹]]
    SkeinModule K.complementOrientation ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit}
  (hX : ∀ L U, K.IsMeridianExtension L U →
    X (SkeinModule.mk _ _ _ L) = SkeinModule.mk _ _ _ U)
  [Module.Finite (ℂ[T;T⁻¹])[X] (Module.AEval' X)]

include hX in
/-- Where the skein module of the complement of a knot is finite over the polynomials in the
meridian, the zeros of the recurrence polynomial at `t = -1` are up to lines of constant `m` an
algebraic subset of those of the A-polynomial with the factor `L - 1`. -/
theorem exists_mEssentiallyEqualSets_reduceAtNegOne {D : LinkDiagram} (hD : D.Represents K.1)
    {A : ℂ[X][X]} (hA : IsReducedKnotAPolynomial K.1.sphereImage A)
    {α : (ℤ[T;T⁻¹])[X][X]} (hα : IsRecurrencePolynomial laurentComplexification variableSquare
      (fun n => laurentComplexification (D.coloredJones n)) α) :
    ∃ S : Set (ℂ × ℂ), planeZariskiClosure S = S ∧
      S ⊆ {x : ℂ × ℂ | (((Polynomial.X - 1) * A).eval (Polynomial.C x.1)).eval x.2 = 0} ∧
      MEssentiallyEqualSets
        {x : ℂ × ℂ | ((reduceAtNegOne α).eval (Polynomial.C x.1)).eval x.2 = 0} S := by
  obtain ⟨τ', hτ', ho', hS', hK', hA'⟩ := hA
  obtain ⟨τ, hτ, hi, ho, hrange, hlink, hval⟩ := KnotPolynomial.exists_colouredTube tUnit K.2
  have : Subsingleton (Fin K.1.numComponents) := Fin.subsingleton_iff_le_one.2 K.2.le
  let i₀ : Fin K.1.numComponents := ⟨0, Nat.one_pos.trans_eq K.2.symm⟩
  have hcore : Set.range (fun z : Circle => τ (z, 0)) = K.1.image := by
    rw [hrange i₀]
    exact subset_antisymm (Set.subset_iUnion (fun i => Set.range (K.1.curve i)) i₀)
      (Set.iUnion_subset fun i => by rw [Subsingleton.elim i i₀])
  have hXm : meridianAction hτ hi ho hcore tUnit = X := SkeinModule.hom_ext fun L => by
    obtain ⟨U, hU⟩ := K.exists_meridianExtension L
    rw [meridianAction_mk hτ hi ho hcore tUnit hU, hX L U hU]
  set e := Module.AEval'.of X
  let θ : SkeinAlgebra Skein.Torus.orientation ℂ[T;T⁻¹] tUnit →ₗ[ℂ[T;T⁻¹]] Module.AEval' X :=
    e.toLinearMap ∘ₗ shellSkein hτ hi ho hcore tUnit
  let Ψ : Module.AEval' X →ₗ[ℂ[T;T⁻¹]] ℤ → ℂ[T;T⁻¹] :=
    sphereExteriorPairing hτ hi ho hcore tUnit ∘ₗ e.symm.toLinearMap
  let η : SkeinAlgebra Skein.Torus.orientation ℂ[T;T⁻¹] tUnit →ₗ[ℂ[T;T⁻¹]]
      Module.AEval' X →ₗ[ℂ[T;T⁻¹]] Module.AEval' X :=
    LinearMap.mk₂ _ (fun y s => e (torusAction hτ hi ho hcore tUnit y (e.symm s)))
      (fun y y' s => by simp only [map_add, LinearMap.add_apply])
      (fun r y s => by simp only [map_smul, LinearMap.smul_apply])
      (fun y s s' => by simp only [map_add])
      (fun r y s => by simp only [map_smul])
  have hη : ∀ y s, η y (e s) = e (torusAction hτ hi ho hcore tUnit y s) := fun y s => by
    simp [η]
  have hθ : ∀ y, θ y = e (shellSkein hτ hi ho hcore tUnit y) := fun _ => rfl
  have hmul : ∀ y y', θ (y * y') = η y (θ y') := fun y y' =>
    (hθ (y * y')).trans ((congrArg e (torusAction_shellSkein hτ hi ho hcore tUnit y y').symm).trans
      ((hη y (shellSkein hτ hi ho hcore tUnit y')).symm.trans
        (congrArg (η y) (hθ y').symm)))
  have hθX : ∀ y, θ (threaded tUnit 0 1 * y) = (Polynomial.X : ℂ[T;T⁻¹][X]) • θ y := fun y => by
    simp only [θ, LinearMap.comp_apply, LinearEquiv.coe_coe, e, Module.AEval'.X_smul_of]
    rw [← hXm, ← torusAction_threaded_meridian]
    exact congrArg e (torusAction_shellSkein hτ hi ho hcore tUnit (threaded tUnit 0 1) y).symm
  have hΨX : ∀ s n, Ψ ((Polynomial.X : ℂ[T;T⁻¹][X]) • s) n =
      -(((tUnit ^ (2 * n) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) +
        ((tUnit ^ (-(2 * n)) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹])) * Ψ s n := fun s n => by
    obtain ⟨s, rfl⟩ := e.surjective s
    simp only [Ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, e, Module.AEval'.X_smul_of,
      LinearEquiv.symm_apply_apply]
    rw [← hXm]
    exact sphereExteriorPairing_meridianAction hτ hi ho hcore tUnit s n
  have hJ : (fun n => laurentComplexification (D.coloredJones n)) =
      KnotPolynomial.collarPairing (SpaceBracket.spaceBracket tUnit ∘ₗ
        SkeinModule.map _ tUnit (hτ.comp SolidTorus.contMDiff_tube)
          (hi.comp SolidTorus.tube_injective)
          (KnotPolynomial.isOrientationPreserving_comp_tube hτ ho)) 1 := funext fun n => by
    rw [← evalAt_tUnit]
    exact (collarPairing_one_tube hτ hi ho tUnit (hval D hD) n).symm
  have hlim : ∀ c : ℤ × ℤ →₀ ℂ[T;T⁻¹],
      (∀ l m : ℂˣ, ((l : ℂ), (m : ℂ)) ∈ eigenvalueSet hτ'.meridianClass hτ'.longitudeClass →
        classicalValue c l m = 0) →
      ∃ d : ℕ, ∀ s, ∃ s', η (curveCombination c ^ d) s = (T 1 + 1 : ℂ[T;T⁻¹]) • s' := fun c hc =>
    (exists_pow_torusAction_eq_smul hτ hi ho hcore hlink hτ' ho' hS' hK' c hc).imp
      fun d hd s => (hd (e.symm s)).elim fun s' hs' =>
        ⟨e s', (congrArg e hs').trans (map_smul e _ _)⟩
  obtain ⟨Z, hZ, hsub, heq⟩ := exists_mEssentiallyEqualSets (θ := θ) (Ψ := Ψ) (η := η) hA'
    hτ'.commute_meridianClass_longitudeClass
    (isPeripheralPairing_collarPairing _)
    (fun y => by
      simp only [Ψ, θ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      exact sphereExteriorPairing_shellSkein hτ hi ho hcore tUnit y)
    hθX hΨX
    hmul
    hlim
    (hJ ▸ hα)
  exact ⟨Z, hZ, hsub, heq⟩

end Canon.Knot

end
