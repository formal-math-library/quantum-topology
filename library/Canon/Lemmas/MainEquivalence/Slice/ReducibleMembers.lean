import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.ExistsPinning
import Canon.Lemmas.MainEquivalence.Separated.CocharacterFiltration
import Canon.Lemmas.MainEquivalence.Separated.HorizontalReduction
import Canon.Lemmas.MainEquivalence.Separated.ProperAttractor
import Canon.Lemmas.MainEquivalence.Slice.GenericField
import Canon.Lemmas.MainEquivalence.Slice.MemberAtPoint
import Canon.MainEquivalence.IrreducibleLocalSystem
import Canon.MainEquivalence.LeviBundle

/-!
# Reducible members of a slice

A member `∇ + a A + b B` of a slice with `a b = 0` has a horizontal reduction to a proper parabolic
subgroup: at the rational point the connection lies in the attractor of the cocharacter of the slice
or in that of its inverse.

## Main result

* `MainEquivalence.SliceBundle.Member.not_isIrreducible`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry ClassicalLanglands ClassicalLanglands.BunG HopfAlgebra
  PositiveGradedBialgebra SatakeTheory.Parabolic TensorProduct TrivSqZeroExt
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

universe u

namespace MainEquivalence.SliceBundle

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {n : ℕ} {F : Type u} [Field F] [Algebra k F]
  {D : Derivation k F F} {V : WeightRep P.torus n} {l : Λ →+ ℤ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {E : C.toTwoChartCurve.CoordinateFields}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} {S : SliceBundle E ψ D V l}
  (hH : IsReductive k H) {α : Λ} (hα : α ∈ P.simpleRoots) (hl : P.IsFundamental α l)
  (hE : E.IsDual) (hψ : TwoChartCurve.IsFunctionField ψ) (hD : ∀ a, D (ψ (1 ⊗ₜ a)) = ψ (1 ⊗ₜ E.D a))
  (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤)
  {ρ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}

include hH hα hl hE hψ hD hV

/-- **The members with `a b = 0` are reducible.** -/
theorem Member.not_isIrreducible (hρ : IsField ρ.toBunPoint.algebra) (x : S.Member ρ)
    (h : x.pos * x.neg = 0) : ¬ ρ.IsIrreducible := by
  intro hirr
  let _ := hρ.toField
  obtain ⟨K, hK⟩ := exists_isConnectionOf E (restriction C ρ.toBunPoint) ρ.connection
  obtain ⟨c, hc, hc'⟩ := (isMember_iff hψ.injective hD).1 (x.isMember K hK)
  let χ : C.toTwoChartCurve.A →ₐ[k] F := ψ.comp Algebra.TensorProduct.includeRight
  have hχ (z : F) : ∃ a b, z = χ a / χ b := by
    obtain ⟨a, b, rfl⟩ := hψ.exists_eq_div z
    have h1 (a : k ⊗[k] C.toTwoChartCurve.A) : ψ a = χ (TensorProduct.lid k _ a) :=
      congrArg ψ ((TensorProduct.lid k _).symm_apply_apply a).symm
    exact ⟨_, _, by rw [h1, h1]⟩
  have hχ' : Function.Injective χ.toLinearMap :=
    hψ.injective.comp (Algebra.TensorProduct.includeRight_injective (algebraMap k k).injective)
  obtain ⟨L, _, _, i, D', hi, hD', hdiv⟩ := exists_genericField ρ.toBunPoint.algebra hχ D
  have hcL := hc.comp_left i hD'
  -- the connection lies in the attractor
  obtain ⟨l', hl', hattr⟩ : ∃ l' : Λ →+ ℤ, l' α ≠ 0 ∧ ∀ f ∈ attractorIdeal (innerAction P.torus) l',
      pointHom (pointsMap k H (DualNumber.mapAlgHom i 1) c) f = 0 := by
    suffices h1 : ∃ l' : Λ →+ ℤ, l' α ≠ 0 ∧ ∀ p q, l' (V.χ p) < l' (V.χ q) →
        (pointHom c (V.c p q)).snd = 0 by
      obtain ⟨l', hl', h1⟩ := h1
      refine ⟨l', hl', (V.forall_attractorIdeal_iff hV l' _).2 fun p q hpq => ?_⟩
      have h2 : pointHom c (V.c p q) = 0 := by
        refine TrivSqZeroExt.ext ?_ (h1 p q hpq)
        rw [hc.fst_eq (restriction C ρ.toBunPoint).family.P.isTorsor, V.isComatrix.2,
          if_neg (by rintro rfl; exact lt_irrefl _ hpq), map_zero, fst_zero]
      exact (congrArg (DualNumber.mapAlgHom i 1) h2).trans (map_zero _)
    have h2 (p q) (hpq : l (V.χ p) ≠ l (V.χ q)) : (pointHom (S.elem 0) (V.c p q)).snd = 0 :=
      congrArg snd (S.isSliceDatum.mem_levi _ (Ideal.subset_span
        ⟨_, by rw [map_sub, sub_ne_zero]; exact hpq, V.c_mem_grading p q⟩))
    rcases mul_eq_zero.1 h with h1 | h1
    · refine ⟨-l, by simp [hl.2.1], fun p q hpq => ?_⟩
      simp only [AddMonoidHom.neg_apply, neg_lt_neg_iff] at hpq
      have h3 : (pointHom (S.elem (-1)) (V.c p q)).snd - (pointHom (S.elem 0) (V.c p q)).snd = 0 :=
        S.isSliceDatum.weight_B p q (by omega)
      rw [hc', h1, h3, h2 p q hpq.ne', tmul_zero, tmul_zero, zero_tmul, add_zero, add_zero]
    · refine ⟨l, by simp [hl.2.1], fun p q hpq => ?_⟩
      have h3 : (pointHom (S.elem 1) (V.c p q)).snd - (pointHom (S.elem 0) (V.c p q)).snd = 0 :=
        S.isSliceDatum.weight_A p q (by omega)
      rw [hc', h1, h3, h2 p q hpq.ne, tmul_zero, tmul_zero, zero_tmul, add_zero, add_zero]
  have hx (s) : (i.comp (S.frame x.hom)) (algebraMap _ _ s) =
      (i.comp (Algebra.TensorProduct.map (AlgHom.id k _) χ)) s :=
    congrArg i (S.frame_algebraMap x.hom s)
  let π := Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction P.torus) l')
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  obtain ⟨Q, c'', w, hw⟩ := exists_isCompatible_of_homAlong hE hρ hK hπ
    (ψ := i.comp (Algebra.TensorProduct.map (AlgHom.id k _) χ))
    (hi.comp (Module.Flat.lTensor_preserves_injective_linearMap χ.toLinearMap hχ')) hdiv
    (reductionOfPoint π (i.comp (S.frame x.hom)) hx) fun a ha =>
      reductionOfPoint_derivation_eq_zero hπ K.isConnection hx hcL
        (fun f hf => hattr f (Ideal.Quotient.eq_zero_iff_mem.1 hf)) ha
  have h1 := hirr ρ hρ (𝟙 ρ) _ _ _ π (isParabolic_attractor hH P l') Q c'' w hw
  -- the attractor is a proper subgroup
  obtain ⟨ι, _, R, -, _, ⟨Φ⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun ξ hξ =>
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus hξ
  obtain ⟨b, -, hb⟩ := Φ.exists_hasBasedRootDatum
  obtain ⟨j, -, rfl⟩ := hb.image_support.ge hα
  exact hl' (apply_root_eq_zero Φ ((Submodule.eq_bot_iff _).2 fun a ha =>
    h1 ((Ideal.Quotient.eq_zero_iff_mem.2 ha).trans (map_zero π).symm)) j)

end MainEquivalence.SliceBundle

end
