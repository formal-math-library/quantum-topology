import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.MainEquivalence.Levi.DegreeFiltration
import Canon.Lemmas.MainEquivalence.Push.BorelContraction
import Canon.Lemmas.SatakeTheory.Parabolic.Levi

/-!
# The contraction of a Borel subgroup to its torus

A cocharacter that is positive on the positive roots contracts a Borel subgroup to its torus. The
limits at `0` are the retraction that is trivial on the unipotent radical.

## Main results

* `MainEquivalence.exists_isContraction_borel`
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic TensorProduct
open Coalgebra

namespace MainEquivalence

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}

/-- Restriction to the unipotent radical preserves the degrees. -/
theorem radicalRestriction_mem_grading {x : Λ} {b : H ⧸ P.borel}
    (hb : b ∈ (innerAction P.torusRestriction).grading x) :
    P.radicalRestriction b ∈ (CharacterAction.conjugation P.isNormalised_radical).grading x := by
  let t := AddMonoidAlgebra.of (H ⧸ P.radical) Λ
  let g : Points k (H ⧸ P.radical) (AddMonoidAlgebra (H ⧸ P.radical) Λ) :=
    CharacterAction.genericPoint
  have h : Points.comap P.radicalRestriction
      ((CharacterAction.conjugation P.isNormalised_radical).act t g) =
        torusPoint (P.torusRestriction : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k Λ) t *
          Points.comap P.radicalRestriction g *
            (torusPoint (P.torusRestriction : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k Λ) t)⁻¹ := by
    refine subgroupPoints_injective _ ?_
    rw [map_mul, map_mul, map_inv]
    exact CharacterAction.subgroupPoints_act _ t g
  rw [CharacterAction.mem_grading]
  refine (congrArg (fun g => pointHom g b) h).trans
    (((innerAction P.torusRestriction).pointHom_act_apply t _ b).trans ?_)
  rw [(innerAction P.torusRestriction).mem_grading.1 hb, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)]
  exact (AddMonoidAlgebra.single_mul_single ..).trans
    (congrArg₂ AddMonoidAlgebra.single (zero_add _) (mul_one _))

/-- **A Borel subgroup is contracted to its torus** by a cocharacter. -/
theorem exists_isContraction_borel [CharZero k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {r : AddMonoidAlgebra k Λ →ₐc[k] _}
    (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) :
    ∃ l : Λ →+ ℤ, IsContraction (innerAction P.torusRestriction) l r P.torusRestriction := by
  classical
  obtain ⟨l, hA, hl, -⟩ := P.exists_isPositiveGrading_radical hH
  have hneg {x : Λ} (hx : l x < 0) {b : H ⧸ P.borel}
      (hb : b ∈ (innerAction P.torusRestriction).grading x) : b = 0 :=
    (attractorIdeal_torusRestriction hH P fun y hy => (hl y hy).le).le
      (Ideal.subset_span ⟨x, hx, hb⟩)
  refine ⟨l, hneg, fun {x} hx b hb => ?_, fun hx b hb =>
    apply_eq_zero_of_mem_fixedIdeal _ l (Ideal.subset_span ⟨_, hx.ne', hb⟩),
    DFunLike.congr_fun (algHomEquivSpec.injective ((algHomEquivSpec_comp _ _).trans
      ((BorelTorus.torusInclusion_borelProjection hr).trans algHomEquivSpec_id.symm)))⟩
  refine P.productHom_injective (P.injective_torus_radical hH) ((hr _).trans ?_)
  -- on the radical, a function whose degree is zero on `l` is constant
  let η : H ⧸ P.borel →ₗ[k] H ⧸ P.radical := Algebra.linearMap k _ ∘ₗ counit
  have hc {z : Λ} (hz : l z = 0) {c : H ⧸ P.borel}
      (hc : c ∈ (innerAction P.torusRestriction).grading z) : P.radicalRestriction c = η c := by
    obtain ⟨t, ht⟩ : ∃ t, algebraMap k _ t = P.radicalRestriction c := by
      have hc' := radicalRestriction_mem_grading hc
      by_cases h0 : z = 0
      · exact Submodule.mem_one.1 (hA.zero_le (h0 ▸ hc'))
      · exact ⟨0, (map_zero _).trans ((Submodule.mem_bot k).1 (hA.eq_bot z h0 hz.le ▸ hc')).symm⟩
    have h : counit (R := k) c = t :=
      (CoalgHomClass.counit_comp_apply P.radicalRestriction c).symm.trans
        (ht ▸ Bialgebra.counit_algebraMap t)
    exact ht.symm.trans (congrArg _ h.symm)
  have key (u) (hu : u ∈ tensorSpan (innerAction P.torusRestriction).grading x) :
      TensorProduct.map P.torusRestriction.toCoalgHom.toLinearMap
        P.radicalRestriction.toCoalgHom.toLinearMap u =
          TensorProduct.map P.torusRestriction.toCoalgHom.toLinearMap η u := by
    refine LinearMap.eqOn_span (fun u hu => ?_) hu
    obtain ⟨y, z, rfl, a, ha, c, hc', rfl⟩ := hu
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
    rcases lt_trichotomy (l z) 0 with hz | hz | hz
    · rw [hneg hz hc', map_zero, map_zero]
    · exact congrArg _ (hc hz hc')
    · rw [hneg (by rw [map_add] at hx; omega) ha, map_zero, zero_tmul, zero_tmul]
  refine Eq.trans ?_ (key _ ((innerAction P.torusRestriction).comul_mem x hb)).symm
  have h := congrArg (TensorProduct.map P.torusRestriction.toCoalgHom.toLinearMap
    (Algebra.linearMap k (H ⧸ P.radical))) (lTensor_counit_comul (R := k) b)
  rw [LinearMap.lTensor, TensorProduct.map_map, LinearMap.comp_id, TensorProduct.map_tmul,
    Algebra.linearMap_apply, map_one] at h
  exact h.symm

end MainEquivalence
