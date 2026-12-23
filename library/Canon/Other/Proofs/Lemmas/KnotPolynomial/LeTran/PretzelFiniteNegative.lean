import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.BandStackRelation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LeTran.PretzelFinite
import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.GraphBases
import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.MeridianAssembly
import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.NegativeTwist

/-!
# The localised skein modules of the `(-2, 3, 2n + 1)` pretzel knots, `n ≤ -1`

The monomials in the two cores span the localised skein module of the model knot, and on them the
band relations and the meridian relations hold. So the module is finitely generated.

## Main definitions

* `Canon.PretzelTwoThree.localizedReadout`

## Main results

* `Canon.PretzelTwoThree.surjective_coreReadout_localized`
* `Canon.PretzelTwoThree.localizedSkeinModule_modelKnot_finite_of_neg`
* `Canon.Knot.IsPretzel.finite_localizedSkeinModule_of_neg`
-/

noncomputable section

open Polynomial
open Canon.Polynomial Canon.Skein Canon.Skein.TwicePuncturedDisc
open scoped Manifold ContDiff LaurentPolynomial TensorProduct

-- Needed to find the module structures over a localisation.
set_option maxSynthPendingDepth 3

namespace Canon.PretzelTwoThree

open KnotPolynomial (tUnit)

/-- The passage to the localised module, semilinear over the scalars. -/
def localizedReadout (n : ℤ) :
    SkeinModule (modelKnot n).complementOrientation ℂ[T;T⁻¹] tUnit
      →ₛₗ[algebraMap ℂ[T;T⁻¹] LocalizedMeridianRing] (modelKnot n).LocalizedSkeinModule where
  toFun := (modelKnot n).toLocalized
  map_add' := map_add _
  map_smul' := Knot.toLocalized_smul

theorem localizedReadout_meridianExtension {n : ℤ}
    {L U : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (h : (modelKnot n).IsMeridianExtension L U) :
    localizedReadout n (SkeinModule.mk _ _ _ U) =
      Canon.meridianValue • localizedReadout n (SkeinModule.mk _ _ _ L) :=
  Knot.localizedClass_meridianExtension _ h

/-- The monomials in the two cores span the localised module. -/
theorem surjective_coreReadout_localized (n : ℤ) :
    Function.Surjective (coreReadout (localizedReadout n)) := by
  obtain ⟨e, he₀, he₁, he₂⟩ := TwicePuncturedDisc.exists_mvPolynomial_algEquiv ℂ[T;T⁻¹]
    tUnit fun c hc => (isIntervalBundleWithZeroSection_prod _ _).exists_basis (by simp)
      (c := c) hc
  obtain ⟨θ, hθ⟩ := exists_linearMap_loopPolynomial e he₁ (handlebodyClass n)
    (handlebodyClass_loopRight_mul n)
  have hm : ∀ a b, θ (monomialPair LocalizedMeridianRing a b) ∈
      LinearMap.range (coreReadout (localizedReadout n)) := fun a b => by
    have h := hθ (loopMonomial ℂ[T;T⁻¹] tUnit ![a, 0, b])
    have h' := loopPolynomial_monomial (R₀ := ℂ[T;T⁻¹]) Canon.meridianValue ![a, 0, b] 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, mul_one,
      map_one, one_mul] at h'
    rw [symm_loopMonomial e he₀ he₁ he₂] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, mul_one] at h
    rw [h', map_smul] at h
    refine ⟨((-1 : LocalizedMeridianRing) ^ (a + b)) • monomialPair _ a b, ?_⟩
    rw [map_smul, coreReadout_monomialPair]
    show _ • handlebodyClass n _ = _
    rw [← h, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (modelKnot n).span_range_localizedClass,
    Submodule.span_le]
  rintro _ ⟨L, rfl⟩
  obtain ⟨F, hF⟩ := surjective_map_handlebodyEmbedding n ℂ[T;T⁻¹] tUnit
    (SkeinModule.mk _ _ _ L)
  have hcls : handlebodyClass n F = (modelKnot n).localizedClass L :=
    (congrArg (modelKnot n).toLocalized hF).trans (Knot.toLocalized_mk _ _)
  rw [SetLike.mem_coe, ← hcls, ← hθ F, eq_sum_monomialPair (loopPolynomial _ (e.symm F))]
  simp only [map_sum, map_smul]
  exact Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (hm a b)

/-- The powers of the bracket variable are linearly independent over the integers. -/
theorem linearIndependent_tUnit_zpow :
    LinearIndependent ℤ fun k : ℤ => ((tUnit ^ k : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) := by
  have hT : ∀ k : ℤ, ((tUnit ^ k : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) = LaurentPolynomial.T k := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih => rw [zpow_add_one, Units.val_mul, ih, LaurentPolynomial.T_add]; rfl
    | pred k ih =>
      rw [zpow_sub_one, Units.val_mul, ih, sub_eq_add_neg, LaurentPolynomial.T_add]
      congr 1
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [IsUnit.unit_spec, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have h : LinearIndependent ℂ fun k : ℤ => (LaurentPolynomial.T k : ℂ[T;T⁻¹]) :=
    (funext fun k => (AddMonoidAlgebra.basis_apply _ _).trans rfl :
      ⇑(AddMonoidAlgebra.basis ℤ ℂ) = fun k : ℤ => (LaurentPolynomial.T k : ℂ[T;T⁻¹])) ▸
        (AddMonoidAlgebra.basis ℤ ℂ).linearIndependent
  simp only [hT]
  exact h.restrict_scalars (smul_left_injective ℤ one_ne_zero)

/-- No positive power of the bracket variable is one. -/
theorem tUnit_zpow_eq_one {k : ℤ} (h : tUnit ^ k = 1) : k = 0 :=
  linearIndependent_tUnit_zpow.injective (a₁ := k) (a₂ := 0) (by simp [h])

/-- For `n ≤ -1` the model knot of `(-2, 3, 2n + 1)` has a finitely generated localised skein
module. -/
theorem localizedSkeinModule_modelKnot_finite_of_neg {n : ℤ} (hn : n ≤ -1) :
    Module.Finite LocalizedMeridianRing (modelKnot n).LocalizedSkeinModule := by
  have hA : algebraMap LocalizedMeridianRing (IsLocalRing.ResidueField LocalizedMeridianRing)
      (algebraMap ℂ[T;T⁻¹] LocalizedMeridianRing tUnit) = -1 := by
    rw [IsLocalRing.ResidueField.algebraMap_eq]
    have h := RingHom.congr_fun residue_comp_algebraMap (tUnit : ℂ[T;T⁻¹])
    simp only [RingHom.comp_apply, evalNegOne_tUnit, map_neg, map_one] at h
    exact h
  have hB : ∀ k : ℤ, tUnit ^ k = 1 → k = 0 := fun k => tUnit_zpow_eq_one
  have hbase := hasGraphBases (n := n) linearIndependent_tUnit_zpow
  have h₂ := trivialLoop_ne_zero linearIndependent_tUnit_zpow
  have hX : ∀ L U, (modelKnot n).IsMeridianExtension L U →
      localizedReadout n (SkeinModule.mk _ _ _ U) =
        Canon.meridianValue • localizedReadout n (SkeinModule.mk _ _ _ L) :=
    fun L U h => localizedReadout_meridianExtension h
  refine finite_of_lattice_relations IsLocalRing.residue_surjective hA
    (coreReadout (localizedReadout n)) (surjective_coreReadout_localized n)
    (coreReadout_meridianRelation_collar hX hB h₂ hbase) hn
    (coreReadout_bandRelation hn hbase hB h₂ (fun h => ?_) (localizedReadout n) hX)
  have := congrArg evalNegOne h
  simp only [map_sub, map_neg, map_pow, map_zero, evalNegOne_tUnit,
    evalNegOne_inv_tUnit] at this
  norm_num at this

/-- A `(-2, 3, 2n + 1)` pretzel knot with `n ≤ -1` has a finitely generated localised skein
module. -/
theorem _root_.Canon.Knot.IsPretzel.finite_localizedSkeinModule_of_neg {n : ℤ} {K : Knot}
    (h : K.IsPretzel [-2, 3, 2 * n + 1]) (hn : n ≤ -1) :
    Module.Finite LocalizedMeridianRing K.LocalizedSkeinModule :=
  have := localizedSkeinModule_modelKnot_finite_of_neg hn
  h.finite_localizedSkeinModule

end Canon.PretzelTwoThree

end
