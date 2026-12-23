/-
Families of torsors under a semisimple group are restrictions of versal families.
-/
import Canon.Lemmas.MainEquivalence.Chart.ExponentialFamily
import Canon.Lemmas.MainEquivalence.Connected.LiftDifference
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-!
# Versal extensions of a family of torsors

Let the vertical derivations over the overlap of a family of torsors on a curve be sums of locally
nilpotent ones, as they are under a semisimple group when the family is trivial over the overlap.
Finitely many of these derivations and the Kodaira-Spencer map of the family span. So the family is
the restriction of one with more parameters that is submersive, hence versal.

## Main results

* `SatakeTheory.CoarseFunctor.IsSubmersive.isVersalFamily`
* `SatakeTheory.CoarseFunctor.exists_isSubmersive_extension`
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R}

/-- **Submersive families are versal.** -/
theorem IsSubmersive.isVersalFamily [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) [Algebra.FormallySmooth k R] (hT : IsSubmersive T) :
    T.IsVersalFamily := fun _ _ _ _ _ φ _ q ↦
  hT.exists_lift hμ q TrivSqZeroExt.fst_surjective (TrivSqZeroExt.kerIdeal_sq _ _) φ

section Nilpotent

variable [Algebra.FiniteType k H]
  (hT : verticalDerivations T.P ≤ Submodule.span k (nilpotentDerivations T.P))

attribute [local instance] AffineTorsor.rowsModule

include hT in
/-- Finitely many nilpotent vertical derivations over the overlap and the Kodaira-Spencer map span
the vertical derivations over the parameters. -/
theorem exists_nilpotentDerivations_span : ∃ (n : ℕ) (η : Fin n → nilpotentDerivations T.P),
    ∀ δ ∈ verticalDerivations T.P, ∃ D e₀ e₁, ∃ c : Fin n → R, ExtendChartLifts T D e₀ e₁ ∧
      ∀ a, e₀ a - e₁ a + ∑ i, paramHom T.P (c i) * (η i).1 a = δ a := by
  obtain ⟨r, b, d, hd, hc⟩ := exists_adjointMatrix k H
  have := finite_quotient_spencerRows (T := T) hd hc
  let N := spencerRows T hd
  let s : Set ((T.P.rows fun i j ↦ HopfAlgebra.antipode k (d j i)) ⧸ N) :=
    N.mkQ '' {v | (adjointDerivation T.P hd v).1 ∈ nilpotentDerivations T.P}
  have hs : Submodule.span R s = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun q ↦ ?_
    obtain ⟨v, rfl⟩ := N.mkQ_surjective q
    have hv := hT (adjointDerivation T.P hd v).2
    suffices h : ∀ δ ∈ Submodule.span k (nilpotentDerivations T.P), ∃ w,
        (adjointDerivation T.P hd w).1 = δ ∧ N.mkQ w ∈ Submodule.span R s by
      obtain ⟨w, hw, h⟩ := h _ hv
      rwa [(adjointDerivation T.P hd).injective (Subtype.ext hw)] at h
    intro δ hδ
    induction hδ using Submodule.closure_induction with
    | zero => exact ⟨0, by simp⟩
    | add δ δ' _ _ h h' =>
      obtain ⟨w, rfl, hw⟩ := h
      obtain ⟨w', rfl, hw'⟩ := h'
      exact ⟨w + w', by rw [map_add]; rfl, by rw [map_add]; exact add_mem hw hw'⟩
    | smul_mem c δ hδ =>
      obtain ⟨w, hw⟩ := (adjointDerivation T.P hd).surjective ⟨c • δ, Submodule.smul_mem _ c hδ.1⟩
      refine ⟨w, congrArg Subtype.val hw, Submodule.subset_span ⟨w, ?_, rfl⟩⟩
      have h : (scale (algebraMap k _ c) ⟨δ, hδ⟩).1 = (adjointDerivation T.P hd w).1 := by
        rw [hw]
        exact LinearMap.ext fun a ↦ (congrArg (· * δ a)
          (IsScalarTower.algebraMap_apply k _ T.P c).symm).trans (Algebra.smul_def c (δ a)).symm
      show (adjointDerivation T.P hd w).1 ∈ nilpotentDerivations T.P
      exact h ▸ (scale (algebraMap k _ c) ⟨δ, hδ⟩).2
  obtain ⟨t, hts, ht⟩ := (Submodule.fg_span_iff_fg_span_finset_subset s).1
    (hs ▸ Module.Finite.fg_top)
  have hv (i : Fin t.card) : ∃ v, (adjointDerivation T.P hd v).1 ∈ nilpotentDerivations T.P ∧
      N.mkQ v = t.equivFin.symm i := hts (t.equivFin.symm i).2
  choose v hv hvt using hv
  refine ⟨t.card, fun i ↦ ⟨_, hv i⟩, fun δ hδ ↦ ?_⟩
  obtain ⟨w, hw⟩ := (adjointDerivation T.P hd).surjective ⟨δ, hδ⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin t.card → R, ∑ i, c i • N.mkQ (v i) = N.mkQ w := by
    refine (Submodule.mem_span_range_iff_exists_fun R).1 ?_
    have h : (Set.range fun i ↦ N.mkQ (v i)) = t := by
      simp only [hvt]
      exact (t.equivFin.symm.surjective.range_comp _).trans Subtype.range_coe
    rw [h, ← ht, hs]
    trivial
  obtain ⟨D, e₀, e₁, h, he⟩ : w - ∑ i, c i • v i ∈ N := by
    refine (Submodule.Quotient.eq N).1 (Eq.trans hc.symm ?_)
    simp only [← map_smul, ← map_sum]
    rfl
  refine ⟨D, e₀, e₁, c, h, fun a ↦ ?_⟩
  have := T.P.isScalarTower_rows (c := fun i j ↦ HopfAlgebra.antipode k (d j i))
  have hη (i) : paramHom T.P (c i) * (adjointDerivation T.P hd (v i)).1 a =
      (adjointDerivation T.P hd (c i • v i)).1 a := by
    rw [← algebraMap_smul (R ⊗[k] C.A) (c i), adjointDerivation_smul_apply]
    rfl
  simp only [hη]
  rw [← LinearMap.sub_apply, he, map_sub, hw, map_sum]
  simp

include hT in
/-- **Every family is the restriction of a submersive one**, over a smooth domain if its parameters
are one. -/
theorem exists_isSubmersive_extension [CharZero k] [IsDomain R] [Algebra.Smooth k R] :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra k S) (_ : Algebra.Smooth k S)
      (T' : TwoChartTorsor H C S) (π : S →ₐ[k] R), Nonempty (TwoChartTorsor.Hom π T' T) ∧
        IsSubmersive T' := by
  obtain ⟨n, η, hη⟩ := exists_nilpotentDerivations_span hT
  obtain ⟨T₁, ⟨q⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k R (MvPolynomial (Fin n) R))
  obtain ⟨g, hg⟩ := exists_isSubmersiveAt_paramExp Function.surjective_id (.id T) hη q
  let φ : MvPolynomial (Fin n) R →ₐ[k] R :=
    (AlgHom.id k R).comp ((MvPolynomial.aeval (0 : Fin n → R)).restrictScalars k)
  obtain ⟨f, hf, (hf₁ : φ f = 1)⟩ := hg.exists_mem_smoothIdeal fun r ↦ ⟨.C r, by simp⟩
  have hf₀ : f ≠ 0 := fun h ↦ by simp [h] at hf₁
  let S := Localization.Away f
  let j := IsScalarTower.toAlgHom k (MvPolynomial (Fin n) R) S
  have hS : Algebra.Smooth (MvPolynomial (Fin n) R) S := .of_isLocalization_Away f
  obtain ⟨T', ⟨h⟩⟩ := (T₁.twist (paramExp q η .X)).exists_hom j
  let π : S →ₐ[k] R := IsLocalization.Away.liftAlgHom f (f := φ) (hf₁ ▸ isUnit_one)
  obtain ⟨g', -⟩ := h.exists_factor (χ := π) (AlgHom.ext fun x ↦
    (IsLocalization.Away.lift_eq f (hf₁ ▸ isUnit_one) x).symm) g
  have : Algebra.Smooth R (MvPolynomial (Fin n) R) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k (MvPolynomial (Fin n) R) := .comp k R _
  refine ⟨S, inferInstance, IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf₀), inferInstance,
    .comp k (MvPolynomial (Fin n) R) S, T', π, ⟨g'⟩,
    isSubmersive_of_isUnit (RingHom.formallySmooth_algebraMap.2 hS.1) h hf
      (IsLocalization.Away.algebraMap_isUnit f)⟩

end Nilpotent

end SatakeTheory.CoarseFunctor
