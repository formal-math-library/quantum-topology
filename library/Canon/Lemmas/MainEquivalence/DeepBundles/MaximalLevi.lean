import Canon.Lemmas.MainEquivalence.DeepBundles.DeepModifications

/-!
# Modifications of deep bundles for maximal Levi subgroups

For the Levi subgroup of all simple roots but one, the poles in the representation of this root
decide which modifications of deep bundles come from the Levi subgroup.

## Main results

* `HopfAlgebra.FDComod.coeff_ofMatrix`: the matrix of the comodule of a matrix.
* `HopfAlgebra.CellDatum.FundamentalRep.single_mem_weightSpace_weight`,
  `HopfAlgebra.CellDatum.FundamentalRep.apply_eq_zero`: the weight vectors of the representation.
* `HopfAlgebra.CellDatum.exists_forall_isPush_of_root`: the modifications.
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

/-- The matrix of the comodule of a matrix. -/
theorem HopfAlgebra.FDComod.coeff_ofMatrix {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {d : ℕ} {c : Fin d → Fin d → H} (hc : FDComod.IsComatrix (k := k) c) :
    FDComod.coeff (FDComod.ofMatrix c hc) (Pi.basisFun k (Fin d)) = c := by
  funext p q
  have h (x : Fin d) : FDComod.coordTensor (M := FDComod.ofMatrix c hc) (Pi.basisFun k (Fin d)) H p
      (Pi.single x 1 ⊗ₜ c x q) = if p = x then c x q else 0 := by
    rw [← Pi.basisFun_apply]
    exact FDComod.coordTensor_basis_tmul _ p x _
  rw [FDComod.coeff, Pi.basisFun_apply, FDComod.ofMatrix_coact_single, map_sum,
    Finset.sum_congr rfl fun x _ ↦ h x, Finset.sum_ite_eq, if_pos (Finset.mem_univ p)]

namespace HopfAlgebra.CellDatum

section Weights

namespace FundamentalRep

variable {k H Λ ι Y : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {b : D.P.Base} {i : ι} {m : ℕ}
  (U : D.FundamentalRep b i m)

/-- The vectors of the basis are weight vectors. -/
theorem single_mem_weightSpace_weight (q : Fin (m + 1)) : Pi.single q 1 ∈
    FDComod.weightSpace D.torus (FDComod.ofMatrix U.c U.isComatrix) (U.weight q) := by
  have h (p) : (D.torus : H →ₗ[k] AddMonoidAlgebra k Λ) (U.c p q) =
      if p = q then AddMonoidAlgebra.single (U.weight q) 1 else 0 :=
    (U.torus_c p q).trans (by split_ifs with h <;> simp [h])
  rw [FDComod.mem_weightSpace]
  refine (congrArg _ (FDComod.matrixCoact_single U.c q)).trans ?_
  rw [map_sum, Finset.sum_eq_single q (fun p _ hp ↦ ?_) fun h ↦ absurd (Finset.mem_univ q) h]
  · exact congrArg (Pi.single q 1 ⊗ₜ[k] ·) ((h q).trans (if_pos rfl))
  · exact (congrArg _ ((h p).trans (if_neg hp))).trans (TensorProduct.tmul_zero _ _)

/-- The entries of a weight vector at the other weights. -/
theorem apply_eq_zero {ν : Λ}
    {x : FDComod.ofMatrix U.c U.isComatrix}
    (hx : x ∈ FDComod.weightSpace D.torus (FDComod.ofMatrix U.c U.isComatrix) ν)
    {p : Fin (m + 1)} (hp : U.weight p ≠ ν) : x p = 0 := by
  classical
  let M := FDComod.ofMatrix U.c U.isComatrix
  let A := FDComod.act (FDComod.weightFunctional D.torus (U.weight p)) M
  have h (q) : A (Pi.single q 1) p = if p = q then 1 else 0 := by
    rw [FDComod.act_weightFunctional_eq D.torus M (U.single_mem_weightSpace_weight q)]
    split_ifs with h₁ h₂ h₂
    · rw [h₂, Pi.single_eq_same]
    · exact Pi.single_eq_of_ne h₂ _
    · exact absurd (congrArg U.weight h₂.symm) h₁
    · rfl
  have h₁ : A x p = x p := by
    have h₂ : x = ∑ q, x q • (Pi.single q 1 : Fin (m + 1) → k) := pi_eq_sum_univ' x
    have h₃ : A x = ∑ q, x q • A (Pi.single q 1) :=
      (congrArg A h₂).trans ((map_sum A _ _).trans (Finset.sum_congr rfl fun q _ ↦ map_smul A _ _))
    rw [h₃]
    refine (Finset.sum_apply p _ _).trans ((Finset.sum_congr rfl fun q _ ↦
      congrArg (x q * ·) (h q)).trans ?_)
    simp
  have h₂ : A x = 0 := (FDComod.act_weightFunctional_eq D.torus M hx _).trans (if_neg (Ne.symm hp))
  rw [← h₁, h₂]
  rfl

end FundamentalRep

end Weights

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

include hψ hδ hκ hκχ hH hD hb

/-- **Modifications of deep bundles for a maximal Levi subgroup.** -/
theorem exists_forall_isPush_of_root {j₀ : b.support} {l : Λ →+ ℤ} (hl : l (D.P.root j₀) < 0)
    (hl' : ∀ j : b.support, j ≠ j₀ → l (D.P.root j) = 0) :
    ∃ N : ℚ, ∀ (θ : b.support → ℤ) (d : Fin r → ℤ), (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {I : Type u} [Fintype I] {A : Type u} [CommRing A] [IsDomain A] [Algebra k A]
        [Algebra.FiniteType k A] {x : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)}
        {Q : SchemeTorsor (leviGroup (innerAction D.torus) l)
          (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
        (g : Modification A x (inducedAlong (leviInclusion (innerAction D.torus) l) Q)),
        (∀ E : BunPoint X (leviGroup (innerAction D.torus) l),
          Function.Bijective (algebraMap k E.algebra) →
          Nonempty ((⟨.of k A, Q⟩ : BunPoint X (leviGroup (innerAction D.torus) l)) ⟶ E) →
            HasLeviType V {j₀} δ (genus k F) θ (restriction C E).family ∧
            D.HasDegreesLE V κ δ (genus k F) θ d (restriction C (leviBundle E)).family) →
        ∀ a : I → ℤ, HasPolesLE a (V j₀).c g.off →
        (∀ E : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))),
          Function.Bijective (algebraMap k E.algebra) → Nonempty ((⟨.of k A, g.source⟩ :
            BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ E) →
            ¬ (restriction C E).family.LineDegreeLE (V j₀).c δ (genus k F)
              (θ j₀ + ∑ i, a i - 1)) →
        ∃ (A' : Type u) (_ : CommRing A') (_ : IsDomain A') (_ : Algebra k A')
          (_ : Algebra.FiniteType k A') (f : A →ₐ[k] A') (_ : Function.Injective f)
          (m : Modification A' x Q),
          g.IsPush f (inducedModification (leviInclusion (innerAction D.torus) l) m) ∧
          ∀ {U : FDComod.{u, u} k (H ⧸ fixedIdeal (innerAction D.torus) l)}
            (_ : Module.finrank k U = 1)
            (_ : ∀ v : U, U.coact v = v ⊗ₜ[k] Ideal.Quotient.mk _ ((V j₀).c 0 0)) {q : ℤ},
            HasFibreDegree (Q.associatedBundle U) q →
              HasFibreDegree (m.source.associatedBundle U) (q + ∑ i, a i) := by
  have hlt (p) (hp : p ≠ 0) : l ((V j₀).weight 0) < l ((V j₀).weight p) := by
    obtain ⟨m, hm, h⟩ := (V j₀).exists_eq_add p hp
    rw [h, map_add, map_sum, Finset.sum_eq_single j₀.1 (fun j hj hj' ↦ ?_)
      fun h ↦ absurd j₀.2 h, map_nsmul, nsmul_eq_mul]
    · nlinarith [(by exact_mod_cast hm : (0 : ℤ) < m j₀)]
    · rw [map_nsmul, hl' ⟨j, hj⟩ fun h ↦ hj' (congrArg Subtype.val h), smul_zero]
  let W := FDComod.ofMatrix (V j₀).c (V j₀).isComatrix
  let w : W := Pi.single (M := fun _ : Fin (n j₀ + 1) ↦ k) 0 1
  let ξ : W →ₗ[k] k := LinearMap.proj (R := k) (φ := fun _ : Fin (n j₀ + 1) ↦ k) 0
  have hξ : ξ w = 1 := Pi.single_eq_same (M := fun _ : Fin (n j₀ + 1) ↦ k) 0 1
  have hw : FDComod.weightSpace D.torus W ((V j₀).weight 0) = k ∙ w := by
    refine le_antisymm (fun x hx ↦ Submodule.mem_span_singleton.2 ⟨x 0, funext fun p ↦ ?_⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).2 ((V j₀).single_mem_weightSpace_weight 0))
    by_cases hp : p = 0
    · subst hp
      exact (congrArg (x 0 * ·) hξ).trans (mul_one _)
    · rw [(V j₀).apply_eq_zero hx fun h ↦ (hlt p hp).ne (congrArg l h.symm)]
      exact (congrArg (x 0 * ·) (Pi.single_eq_of_ne hp 1)).trans (mul_zero _)
  have hν (ν : Λ) (hν : ν ≠ (V j₀).weight 0) (hne : FDComod.weightSpace D.torus W ν ≠ ⊥) :
      l ((V j₀).weight 0) < l ν := by
    obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hx₀
    obtain rfl : (V j₀).weight p = ν := by_contra fun h ↦ hp ((V j₀).apply_eq_zero hx h)
    exact hlt p fun h ↦ hν (congrArg _ h)
  obtain ⟨N, hN⟩ := exists_forall_isPush_leviInclusion V hψ hδ hκ hκχ hH hD hb (J := {j₀})
    (l := l) (fun j hj ↦ Set.mem_singleton_iff.1 hj ▸ hl) (fun j hj ↦ hl' j hj) (W := W)
    (χ₀ := (V j₀).weight 0) (w := w) (ξ := ξ) (by rw [finsum_mem_singleton]) hw hξ
    (fun ν hν x hx ↦ (V j₀).apply_eq_zero hx (Ne.symm hν)) hν (Pi.basisFun k (Fin (n j₀ + 1)))
  refine ⟨N, fun θ d hθ I _ A _ _ _ _ x Q g hQ a ha h ↦ ?_⟩
  have hc : FDComod.coeffMap W ξ w = (V j₀).c 0 0 := by
    have h := FDComod.matrixCoact_single (k := k) (V j₀).c 0
    refine (congrArg (fun t ↦ TensorProduct.lid k H (ξ.rTensor H t)) h).trans ?_
    rw [map_sum, map_sum, Finset.sum_eq_single 0 (fun p _ hp ↦ ?_) fun h ↦
      absurd (Finset.mem_univ _) h]
    · exact (congrArg (· • (V j₀).c 0 0) hξ).trans (one_smul k _)
    · exact (congrArg (· • (V j₀).c p 0) (Pi.single_eq_of_ne (M := fun _ : Fin (n j₀ + 1) ↦ k)
        (Ne.symm hp) 1)).trans (zero_smul k _)
  have ha' : HasPolesLE (fun i ↦ ∑ᶠ j ∈ ({j₀} : Set b.support), a i)
      (FDComod.coeff W (Pi.basisFun k (Fin (n j₀ + 1)))) g.off := by
    rw [FDComod.coeff_ofMatrix]
    simpa only [finsum_mem_singleton] using ha
  have := hN θ d hθ g hQ (fun _ ↦ a) (fun j hj ↦ Set.mem_singleton_iff.1 hj ▸ ha) ha'
    fun E hE hE' j hj ↦ Set.mem_singleton_iff.1 hj ▸ h E hE hE'
  simpa only [finsum_mem_singleton, hc] using this

end HopfAlgebra.CellDatum
