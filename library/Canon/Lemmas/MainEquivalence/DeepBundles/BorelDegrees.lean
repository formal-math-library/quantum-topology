import Canon.Lemmas.MainEquivalence.DeepBundles.BorelSections
import Canon.Lemmas.MainEquivalence.Regular.UnipotentRadical
import Canon.Lemmas.MainEquivalence.Torus.Reductive
import Canon.Lemmas.MainEquivalence.Transversality.RationalPoints
import Canon.Lemmas.MainEquivalence.Transversality.RegularPoints
import Canon.MainEquivalence.BundleDegrees

/-!
# Degrees from a reduction to a Borel subgroup

A torsor on a curve with a reduction to a Borel subgroup has a rational point whose translates by
points of this subgroup are regular. Their parts in the torus are those of the torsor of the torus.
So the torsor has the degrees of the latter.

## Main results

* `HopfAlgebra.CellDatum.hasDegrees_of_borel`
-/

noncomputable section

universe u

open AlgebraicSet CurveField LanglandsSpectral PositiveGradedBialgebra SatakeTheory.Parabolic
open TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.BunG.TwoChartTorsor (RationalPoint)
open ClassicalLanglands.Picard (TwoChartCurve)
open Multiplicative (ofAdd)

namespace HopfAlgebra.CellDatum

variable {k H L Λ ι Y F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [AddCommGroup Y] [Finite ι] {D : CellDatum k H ι Λ Y}
  {b : D.P.Base} [CommRing L] [HopfAlgebra k L] [Algebra.FiniteType k L]
  [ConnectedSpace (PrimeSpectrum L)] [Field F] [Algebra k F] [IsCurveField k F]
  {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F}

/-- **Degrees from a reduction to a Borel subgroup**: the torsor of the torus has the degrees of the
torsor. -/
theorem hasDegrees_of_borel (hψ : TwoChartCurve.IsFunctionField ψ) (hH : IsReductive k H)
    (hL : IsReductive k L) {P : BorelTorus k H Λ} (hD : D.torus = P.torus)
    (hb : P.positiveRoots = D.P.root '' {i | b.IsPos i}) {φ : H →ₐc[k] L} {P' : BorelTorus k L Λ}
    (hφ : ∀ a, P'.torus (φ a) = P.torus a) (hN : ∀ a ∈ P.radical, φ a ∈ P'.radical)
    {ρ : AddMonoidAlgebra k Λ →ₐc[k] L ⧸ P'.borel} (hρ : ∀ f, P'.productHom (ρ f) = f ⊗ₜ[k] 1)
    {W : TwoChartTorsor L C k} {U : TwoChartTorsor (L ⧸ P'.borel) C k}
    {V : TwoChartTorsor (AddMonoidAlgebra k Λ) C k}
    (u : FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) P'.borel) W U)
    (v : FamilyAlong ρ V U) {d : Λ →+ ℤ}
    (hd : ∀ (s : V.RationalPoint ψ) (t : Place k F → Multiplicative Λ →* F), {x | t x ≠ 1}.Finite →
      (∀ x, (s.act (torusPoint (AlgHom.id k _) (t x))).IsRegularAt x) →
        ∀ χ, ∑ᶠ x, ord x (t x (ofAdd χ)) = -d χ) :
    D.HasDegrees b φ ψ W d := by
  classical
  obtain ⟨l, hl⟩ := MainEquivalence.exists_isContraction_borel hL hρ
  have : Algebra.FiniteType k (AddMonoidAlgebra k Λ) :=
    .of_surjective (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) P.torus_surjective
  have : Algebra.FiniteType k (L ⧸ P'.borel) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have := HopfAlgebra.smooth_of_charZero (k := k) (H := L ⧸ P'.borel)
  have := HopfAlgebra.connectedSpace_addMonoidAlgebra k Λ
  obtain ⟨s, g, hg⟩ := TwoChartTorsor.exists_rationalPoint_forall_isRegularAt hψ
    (isReductive_addMonoidAlgebra k Λ) V
  obtain ⟨q, p, hp⟩ := hl.exists_rationalPoint v s hg
  let p' (x) : Points k (L ⧸ P'.borel) F := if q.IsRegularAt x then 1 else p x
  have hp' (x) : (q.act (p' x)).IsRegularAt x := by
    by_cases hx : q.IsRegularAt x
    · rwa [show p' x = 1 from if_pos hx, RationalPoint.IsRegularAt,
        show (q.act 1).eval = q.eval from U.P.act_one _]
    · rw [show p' x = p x from if_neg hx]
      exact (hp x).1
  have hfin : {x | p' x ≠ 1}.Finite :=
    q.finite_setOf_not_isRegularAt.subset fun x hx h ↦ hx (if_pos h)
  let t (x) : Multiplicative Λ →* F :=
    ((pointHom (p' x)).comp (ρ : AddMonoidAlgebra k Λ →ₐ[k] L ⧸ P'.borel) :
      AddMonoidAlgebra k Λ →* F).comp (AddMonoidAlgebra.of k Λ)
  have ht (x) : Points.comap ρ (p' x) = torusPoint (AlgHom.id k _) (t x) :=
    Points.toAlgHom_injective (AddMonoidAlgebra.algHom_ext (fun χ ↦ by
      refine Eq.trans ?_ (AddMonoidAlgebra.lift_single _ _ _).symm
      exact (one_smul k _).symm) (Subsingleton.elim _ _))
  have ht' (x) (hx : p' x = 1) : t x = 1 := by
    refine MonoidHom.ext fun χ ↦ ?_
    change pointHom (p' x) (ρ (AddMonoidAlgebra.of k Λ χ)) = 1
    rw [hx, pointHom_one, CoalgHomClass.counit_comp_apply ρ]
    simp
  have ht₁ : {x | t x ≠ 1}.Finite := hfin.subset fun x hx h ↦ hx (ht' x h)
  choose n hn using fun x ↦ P'.exists_subgroupPoints_mul_eq
    (P'.productHom_injective (P'.injective_torus_radical hL))
    (r := (ρ : AddMonoidAlgebra k Λ →ₐ[k] L ⧸ P'.borel)) hρ (p' x)
  let m (x) : Points k L F := subgroupPoints P'.borel (p' x)
  have hm (x) : Points.comap φ (m x) * (D.tor (t x))⁻¹ ∈ D.rootSubgroup {i | b.IsPos i} := by
    have hτ : Points.comap φ (torusPoint (P'.torus : L →ₐ[k] AddMonoidAlgebra k Λ) (t x)) =
        D.tor (t x) := Points.toAlgHom_injective (AlgHom.ext fun a ↦
      congrArg (AddMonoidAlgebra.lift k F Λ (t x)) ((hφ a).trans (DFunLike.congr_fun hD.symm a)))
    let g := subgroupPoints P'.radical
      ((CharacterAction.conjugation P'.isNormalised_radical).act (t x) (n x))
    obtain ⟨g', hg'⟩ := exists_subgroupPoints_eq P.radical (g := Points.comap φ g) fun a ha ↦
      subgroupPoints_vanish P'.radical _ (hN a ha)
    have h : Points.comap φ (m x) * (D.tor (t x))⁻¹ = Points.comap φ g := by
      rw [← hτ, ← map_inv, ← map_mul]
      refine congrArg _ (Eq.trans ?_ (CharacterAction.subgroupPoints_act _ _ _).symm)
      exact congrArg (· * _) (hn x)
    rw [h, ← hg']
    exact D.subgroupPoints_radical_mem hH hD hb g'
  have h₁ : D.tor (1 : Multiplicative Λ →* F) = 1 := torusPoint_one D.torus
  let β : D.BorelForm F b := ⟨fun x ↦ Points.comap φ (m x) * (D.tor (t x))⁻¹, t, hm, hfin.subset
    fun x hx h ↦ hx (by
      simp only [m, h, ht' x h, map_one, h₁, inv_one, mul_one]), ht₁⟩
  refine ⟨q.map u, β, m, AddMonoidHom.ext fun χ ↦ ?_, fun x ↦ ⟨(inv_mul_cancel_right _ _).symm, ?_⟩⟩
  · exact neg_eq_iff_eq_neg.2 (hd (q.map v) t ht₁ (fun x ↦ by
      rw [← ht, ← RationalPoint.map_act]
      exact (hp' x).map) χ)
  · have h : (q.act (p' x)).map u = (q.map u).act (m x) := RationalPoint.map_act _ _ _
    exact h ▸ (hp' x).map

end HopfAlgebra.CellDatum

end
