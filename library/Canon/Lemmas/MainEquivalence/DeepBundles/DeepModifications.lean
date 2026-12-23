import Canon.Lemmas.MainEquivalence.DeepBundles.LeviBorelDegrees
import Canon.Lemmas.MainEquivalence.DeepBundles.SourceDegrees
import Canon.Lemmas.MainEquivalence.DeepBundles.WeightSums
import Canon.Lemmas.MainEquivalence.Parabolic.ExtremalSources

/-!
# Modifications of deep bundles

Let `M` be a Levi subgroup of a reductive group `G` and `Q` a family of deep bundles under `M`. A
family of modifications of the bundle under `G` of `Q` comes from modifications of `Q`, after an
extension of the domain, if its sources do not have smaller degrees than the poles allow.

## Main result

* `HopfAlgebra.CellDatum.exists_forall_isPush_leviInclusion`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor AlgebraicSet CurveField
open BeilinsonDrinfeldGrassmannian ClassicalLanglands ClassicalLanglands.BunG HopfAlgebra.BorelTorus
open LanglandsTheory LanglandsTheory.BunPicard LanglandsSpectral LanglandsStatement MainEquivalence
open PositiveGradedBialgebra SatakeTheory.Parabolic TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace HopfAlgebra.CellDatum

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver isMonHom_algHomEquivSpec

variable {k H Λ ι Y F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced] {b : D.P.Base} {n : b.support → ℕ}
  (V : ∀ i : b.support, D.FundamentalRep b i (n i)) [Field F] [Algebra k F] [IsCurveField k F]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  {r : ℕ} {κ : Fin r → H} {χ : Fin r → Λ}
  (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
  (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1)
  (hH : IsReductive k H) {P : BorelTorus k H Λ} (hD : D.torus = P.torus)
  (hb : P.positiveRoots = D.P.root '' {i | b.IsPos i})

include hψ hδ hH hD hb

/-- Modifications of bundles with nearly dominant Borel degrees come from the Levi subgroup of a
dominant `l`. -/
theorem exists_forall_isPush_of_hasBorelDegree {J : Set b.support} {l : Λ →+ ℤ}
    (hJ : ∀ j ∈ J, 0 < l (D.P.root j)) (hJ' : ∀ j ∉ J, l (D.P.root j) = 0) {K : Ideal H}
    [K.IsHopfIdeal k] (hK : K = fixedIdeal (innerAction D.torus) l) {P' : BorelTorus k (H ⧸ K) Λ}
    (hφ : ∀ a, P'.torus (Ideal.Quotient.mk _ a) = P.torus a)
    (hN : ∀ a ∈ P.radical, Ideal.Quotient.mk _ a ∈ P'.radical)
    {W : FDComod.{u, u} k H} {χ₀ : Λ} {w : W} {ξ : W →ₗ[k] k}
    (hχ₀ : χ₀ = ∑ᶠ j ∈ J, (V j).weight 0) (hw : FDComod.weightSpace D.torus W χ₀ = k ∙ w)
    (hξw : ξ w = 1) (hξ : ∀ ν, ν ≠ χ₀ → ∀ x ∈ FDComod.weightSpace D.torus W ν, ξ x = 0)
    (hlt : ∀ ν, ν ≠ χ₀ → FDComod.weightSpace D.torus W ν ≠ ⊥ → l ν < l χ₀)
    {m : ℕ} (e : Module.Basis (Fin m) k W) :
    ∃ N : ℚ, ∀ θ : b.support → ℤ, (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {I : Type u} [Fintype I] {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]
        [Algebra.FiniteType k A] {x : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)}
        {Q : SchemeTorsor ((Spec (.of (H ⧸ K))).asOver (Spec (.of k)))
          (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
        (g : Modification A x
          (inducedAlong (groupMap (Bialgebra.Quotient.mkBialgHom (R := k) K)) Q))
        {r : ℕ} {χ : Fin r → Λ} {d : Fin r → ℤ},
        (∀ E : BunPoint X ((Spec (.of (H ⧸ K))).asOver (Spec (.of k))),
          Function.Bijective (algebraMap k E.algebra) → Nonempty ((⟨.of k A, Q⟩ :
            BunPoint X ((Spec (.of (H ⧸ K))).asOver (Spec (.of k)))) ⟶ E) →
              ∃ μ ∈ D.degreeSet V χ (genus k F) J θ d, HasBorelDegree P' E μ) →
        ∀ a : b.support → I → ℤ, (∀ j ∈ J, HasPolesLE (a j) (V j).c g.off) →
        HasPolesLE (fun i ↦ ∑ᶠ j ∈ J, a j i) (FDComod.coeff W e) g.off →
        (∀ E : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))),
          Function.Bijective (algebraMap k E.algebra) → Nonempty ((⟨.of k A, g.source⟩ :
            BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ E) → ∀ j ∈ J,
            ¬ (restriction C E).family.LineDegreeLE (V j).c δ (genus k F)
              (θ j + ∑ i, a j i - 1)) →
        ∃ (A' : Type u) (_ : CommRing A') (_ : IsDomain A') (_ : Algebra k A')
          (_ : Algebra.FiniteType k A') (f : A →ₐ[k] A') (_ : Function.Injective f)
          (m : Modification A' x Q), g.IsPush f
            (inducedModification (groupMap (Bialgebra.Quotient.mkBialgHom (R := k) K)) m) ∧
          ∀ {U : FDComod.{u, u} k (H ⧸ K)} (_ : Module.finrank k U = 1)
            (_ : ∀ v : U, U.coact v = v ⊗ₜ[k] Ideal.Quotient.mk _ (FDComod.coeffMap W ξ w)) {q : ℤ},
            HasFibreDegree (Q.associatedBundle U) q →
              HasFibreDegree (m.source.associatedBundle U) (q + ∑ i, ∑ᶠ j ∈ J, a j i) := by
  subst hK
  have hl : P.IsDominant l := fun α hα ↦ by
    obtain ⟨i, hi, rfl⟩ := hb ▸ hα
    have := hi.apply_root_nonpos (l := -l) fun j hj ↦ by
      by_cases h : ⟨j, hj⟩ ∈ J
      · exact neg_nonpos.2 (hJ _ h).le
      · exact neg_nonpos.2 (hJ' _ h).ge
    exact neg_nonpos.1 this
  have hχ := fun α hα c hc ↦ apply_eq_zero_iff_of_isCoroot V hD hb hJ hJ' (α := α) hα (c := c) hc
  rw [← hχ₀] at hχ
  obtain ⟨N, hN₀⟩ := exists_forall_hasBorelDegree_source hψ hδ V hH hD hb hφ hN
  refine ⟨N, fun θ hθ I _ A _ _ _ _ x Q g r χ d hQ a ha hW hE ↦ ?_⟩
  obtain ⟨B₀, t, U, h₁, h₂, h₃, h₄, h₅⟩ := P
  obtain rfl : D.torus = t := hD
  refine exists_isPush_leviInclusion hH ⟨B₀, D.torus, U, h₁, h₂, h₃, h₄, h₅⟩ hl hχ hw hξw hξ hlt e
    hφ g hW fun m₀ hm ⟨v⟩ ↦ ?_
  let u : (⟨.of k A, Q⟩ : BunPoint X (leviGroup (innerAction D.torus) l)) ⟶
      ⟨.of k k, Q.pullback (X ◁ algHomEquivSpec m₀.map)⟩ :=
    { map := CommAlgCat.ofHom m₀.map, torsor := .ofPullback Q _ }
  obtain ⟨μ, hμ, h₆⟩ := hQ _ Function.bijective_id ⟨u⟩
  obtain ⟨μ', hμ', h₇⟩ := hN₀ θ hθ m₀ (v := u) (e := AlgHom.id k k) rfl μ hμ h₆ a
    (fun j hj ↦ hm (V j).isComatrix (ha j hj)) fun j hj ↦ hE _ Function.bijective_id ⟨v⟩ j hj
  refine ⟨μ, μ', ?_, h₆, h₇⟩
  simp only [hχ₀, finsum_eq_sum_of_fintype, map_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ J
  · simp [hj, hμ' j hj, hμ.2.2.1 j hj]
  · simp [hj]

include hκ hκχ

/-- **Modifications of deep bundles come from the Levi subgroup** if their sources are not below the
stratum. -/
theorem exists_forall_isPush_leviInclusion {J : Set b.support} {l : Λ →+ ℤ}
    (hJ : ∀ j ∈ J, l (D.P.root j) < 0) (hJ' : ∀ j ∉ J, l (D.P.root j) = 0)
    {W : FDComod.{u, u} k H} {χ₀ : Λ} {w : W} {ξ : W →ₗ[k] k}
    (hχ₀ : χ₀ = ∑ᶠ j ∈ J, (V j).weight 0) (hw : FDComod.weightSpace D.torus W χ₀ = k ∙ w)
    (hξw : ξ w = 1) (hξ : ∀ ν, ν ≠ χ₀ → ∀ x ∈ FDComod.weightSpace D.torus W ν, ξ x = 0)
    (hlt : ∀ ν, ν ≠ χ₀ → FDComod.weightSpace D.torus W ν ≠ ⊥ → l χ₀ < l ν)
    {m : ℕ} (e : Module.Basis (Fin m) k W) :
    ∃ N : ℚ, ∀ (θ : b.support → ℤ) (d : Fin r → ℤ), (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {I : Type u} [Fintype I] {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]
        [Algebra.FiniteType k A] {x : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)}
        {Q : SchemeTorsor (leviGroup (innerAction D.torus) l)
          (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
        (g : Modification A x (inducedAlong (leviInclusion (innerAction D.torus) l) Q)),
        -- the last bundle is deep of type `θ`
        (∀ E : BunPoint X (leviGroup (innerAction D.torus) l),
          Function.Bijective (algebraMap k E.algebra) →
          Nonempty ((⟨.of k A, Q⟩ : BunPoint X (leviGroup (innerAction D.torus) l)) ⟶ E) →
            HasLeviType V J δ (genus k F) θ (restriction C E).family ∧
            D.HasDegreesLE V κ δ (genus k F) θ d (restriction C (leviBundle E)).family) →
        -- the poles
        ∀ a : b.support → I → ℤ, (∀ j ∈ J, HasPolesLE (a j) (V j).c g.off) →
        HasPolesLE (fun i ↦ ∑ᶠ j ∈ J, a j i) (FDComod.coeff W e) g.off →
        -- the first bundle is not below the stratum
        (∀ E : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))),
          Function.Bijective (algebraMap k E.algebra) → Nonempty ((⟨.of k A, g.source⟩ :
            BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ E) → ∀ j ∈ J,
            ¬ (restriction C E).family.LineDegreeLE (V j).c δ (genus k F)
              (θ j + ∑ i, a j i - 1)) →
        ∃ (A' : Type u) (_ : CommRing A') (_ : IsDomain A') (_ : Algebra k A')
          (_ : Algebra.FiniteType k A') (f : A →ₐ[k] A') (_ : Function.Injective f)
          (m : Modification A' x Q),
          g.IsPush f (inducedModification (leviInclusion (innerAction D.torus) l) m) ∧
          ∀ {U : FDComod.{u, u} k (H ⧸ fixedIdeal (innerAction D.torus) l)}
            (_ : Module.finrank k U = 1)
            (_ : ∀ v : U, U.coact v = v ⊗ₜ[k] Ideal.Quotient.mk _ (FDComod.coeffMap W ξ w)) {q : ℤ},
            HasFibreDegree (Q.associatedBundle U) q →
              HasFibreDegree (m.source.associatedBundle U) (q + ∑ i, ∑ᶠ j ∈ J, a j i) := by
  obtain ⟨B₀, t, U, h₁, h₂, h₃, h₄, h₅⟩ := P
  obtain rfl : D.torus = t := hD
  let P : BorelTorus k H Λ := ⟨B₀, D.torus, U, h₁, h₂, h₃, h₄, h₅⟩
  obtain ⟨N₁, hN₁⟩ := exists_forall_hasBorelDegree_levi (C := C) V hψ hδ hκ hκχ hH (P := P) rfl hb
    hJ hJ' (P' := leviBorelTorus hH P l) (fun _ ↦ rfl) le_rfl
  obtain ⟨N₂, hN₂⟩ := exists_forall_isPush_of_hasBorelDegree (C := C) V hψ hδ hH (P := P) rfl hb
    (l := -l) (fun j hj ↦ neg_pos.2 (hJ j hj)) (fun j hj ↦ neg_eq_zero.2 (hJ' j hj))
    (K := fixedIdeal (innerAction D.torus) l) (by simp [fixedIdeal])
    (P' := leviBorelTorus hH P l) (fun _ ↦ rfl) (fun _ ↦ Ideal.mem_map_of_mem _) hχ₀ hw hξw hξ
    (fun ν hν hν' ↦ neg_lt_neg (hlt ν hν hν')) e
  exact ⟨max N₁ N₂, fun θ d hθ I _ A _ _ _ _ x Q g hQ a ha hW hE ↦
    hN₂ θ (fun i ↦ (le_max_right _ _).trans (hθ i)) g (fun E h₆ h₇ ↦
      hN₁ θ d (fun i ↦ (le_max_left _ _).trans (hθ i)) E h₆ (hQ E h₆ h₇).1 (hQ E h₆ h₇).2)
        a ha hW hE⟩

end HopfAlgebra.CellDatum
