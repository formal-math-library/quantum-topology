/-
The Pontryagin number of the double of two bounding manifolds.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Double
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.Manifold.Pontryagin.Capping

/-!
# Two bounding manifolds glued along their boundary

The interiors of two bounding manifolds of a framed three-manifold glue to a closed four-manifold.
Tangent data constant in the coframe of the framing along the neck split its form into two parts,
whose integrals are the Pontryagin integrals over the two bounding manifolds of connections which
make the trivialisation parallel near the boundary.

## Main results

* `Manifold.exists_connections_integral_double_eq_sub`.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function Module
open BordismPresentation.Signature (Filling IsInterior)

noncomputable section

namespace Manifold

variable {Y : BordismB.ClosedOrientedManifold 3} [Nonempty Y.carrier]
  {τ : (p : Y.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  [MeasurableSpace BoundingModel] [BorelSpace BoundingModel]

/-- **The form of glued data.**  The double of the interiors of `W` and `W'` has tangent data
whose form has as integral the difference of the Pontryagin integrals over `W` and `W'` of smooth
connections which make the trivialisation parallel near the boundary. -/
theorem exists_connections_integral_double_eq_sub
    (W W' : BordismB.Bounding (𝓡 3) Y.carrier Y.orientation) {A B : Filling Y}
    {j : A.carrier → W.carrier} {j' : B.carrier → W'.carrier}
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ)
    (hA : IsInterior W univ id A j) (hB : IsInterior W' univ id B j') :
    ∃ (n : ℕ) (D : TangentData (𝓡 4) (A.double B).carrier
        ((ℝ × EuclideanSpace ℝ (Fin 3)) × (Fin n → EuclideanSpace ℝ (Fin 4))))
      (cov : CovariantDerivative boundingCorners BoundingModel
        (fun x : W.carrier => TangentSpace boundingCorners x))
      (cov' : CovariantDerivative boundingCorners BoundingModel
        (fun x : W'.carrier => TangentSpace boundingCorners x)),
      CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧ IsParallelNearBoundary W τ cov ∧
      CovariantDerivative.ContMDiffCovariantDerivative cov' ∞ ∧
      IsParallelNearBoundary W' τ cov' ∧
      integral (𝓡 4) (A.double B).orientation D.form =
        integral boundingCorners W.orientation (pontryaginForm cov) -
          integral boundingCorners W'.orientation (pontryaginForm cov') := by
  classical
  set G := A.doubleGluing B
  have hl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ G.inl := A.isLocalDiffeomorph_inl_double B
  have hr : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ G.inr := A.isLocalDiffeomorph_inr_double B
  let ιA : A.carrier → (A.double B).carrier := G.inl
  let ιB : B.carrier → (A.double B).carrier := G.inr
  set h : ℝ × Y.carrier → (A.double B).carrier := ιA ∘ A.endMap
  have hh : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ h := fun q =>
    (A.isLocalDiffeomorph_endMap q).comp _ _ (hl _)
  have hhi : Injective h := G.inl_injective.comp A.injective_endMap
  have hC : IsClosed (h '' (Icc (-1 : ℝ) 1 ×ˢ univ)) :=
    ((isCompact_Icc.prod isCompact_univ).image hh.contMDiff.continuous).isClosed
  obtain ⟨n, D, U, -, hCU, hD⟩ := exists_tangentData_isConstantIn (J := 𝓘(ℝ, ℝ).prod (𝓡 3))
    hh hhi (isSmoothCoframeAt_neckCoframe hτ) (isInvertible_neckCoframe τ) hC
    (image_subset_range _ _)
  have hDA : D.IsConstantIn (J := 𝓘(ℝ, ℝ).prod (𝓡 3)) (ιA ∘ A.endMap) (neckCoframe τ)
      {q | |q.1| < 1} :=
    hD.mono fun q hq => hCU ⟨q, ⟨⟨(abs_lt.1 hq).1.le, (abs_lt.1 hq).2.le⟩, mem_univ _⟩, rfl⟩
  have hflip : ∀ q : ℝ × Y.carrier,
      HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) Filling.flip q
        ((-ContinuousLinearMap.id ℝ ℝ).prodMap
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) := fun q => by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) q.1
        (-ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id q.1).neg).hasMFDerivAt
    refine HasMFDerivAt.congr_mfderiv (h1.prodMap (hasMFDerivAt_id (I := 𝓡 3) q.2)) ?_
    rw [h1.mfderiv, mfderiv_id]
    rfl
  have hfun : h ∘ Filling.flip = ιB ∘ B.endMap := funext fun q => by
    show G.inl (A.endMap (-q.1, q.2)) = G.inr (B.endMap q)
    rw [← A.inr_endMap B (-q.1) q.2, neg_neg]
  have hDB : D.IsConstantIn (J := 𝓘(ℝ, ℝ).prod (𝓡 3)) (ιB ∘ B.endMap) (neckCoframe τ)
      {q | |q.1| < 1} := by
    rw [← hfun]
    refine TangentData.IsConstantIn.comp hDA
      ((ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ _))
      (fun q hq => by simpa [Filling.flip] using hq)
      (fun q _ => (hh _).mdifferentiableAt (by simp)) (fun q _ => (hflip q).mdifferentiableAt)
      (fun q _ => isInvertible_neckCoframe τ _) (fun q _ => isInvertible_neckCoframe τ _)
      fun q _ => ?_
    rw [show (show ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) from
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) Filling.flip q) = _ from
        (hflip q).mfderiv]
    refine ContinuousLinearMap.ext fun v => Prod.ext ?_ rfl
    simp [neckCoframe, prodCoframe]
  obtain ⟨cov, hcov, hpar, hint⟩ :=
    TangentData.exists_connection_integral_eq (ι := ιA) hτ hA hl G.inl_injective hDA
  obtain ⟨cov', hcov', hpar', hint'⟩ :=
    TangentData.exists_connection_integral_eq (ι := ιB) hτ hB hr G.inr_injective hDB
  refine ⟨n, D, cov, cov', hcov, hpar, hcov', hpar', ?_⟩
  have h₁ := hint A.orientation W.orientation (A.double B).orientation hA.preserves
    (A.preserves_inl_double B)
  have h₂ := hint' (-B.orientation) (-W'.orientation) (A.double B).orientation
    (Orientation.preserves_neg_neg_iff.2 hB.preserves) (A.preserves_inr_double B)
  have hneg : integral boundingCorners (-W'.orientation) (pontryaginForm cov') =
      -integral boundingCorners W'.orientation (pontryaginForm cov') := by
    have h4 : (4 : ℕ) = finrank ℝ BoundingModel := by simp
    unfold integral
    rw [dif_pos h4, dif_pos h4]
    exact chartSum_neg_orientation boundingCorners W'.orientation (pontryaginForm cov') h4
      (finBasis ℝ BoundingModel) (finBasis ℝ BoundingModel).addHaar _ _
  rw [hneg] at h₂
  set a := (ιA '' (A.endMap '' {q | -(1 / 4) < q.1})ᶜ).piecewise D.form 0
  set b := (ιB '' (B.endMap '' {q | -(1 / 4) < q.1})ᶜ).piecewise D.form 0
  have hsplit : D.form = fun x => a x + b x := funext fun x => by
    by_cases hxa : x ∈ ιA '' (A.endMap '' {q | -(1 / 4) < q.1})ᶜ
    · have hxb : x ∉ ιB '' (B.endMap '' {q | -(1 / 4) < q.1})ᶜ := by
        rintro ⟨z', hz', rfl⟩
        obtain ⟨z, hz, hzz⟩ := hxa
        obtain ⟨⟨⟨t, y⟩, rfl⟩, hσ⟩ := G.inl_eq_inr_iff.1 hzz
        obtain rfl : B.endMap (-t, y) = z' := (A.flipMap_endMap B t y).symm.trans hσ
        rcases le_or_gt t (-(1 / 4)) with ht | ht
        · exact hz' ⟨(-t, y), show -(1 / 4) < -t by linarith, rfl⟩
        · exact hz ⟨(t, y), ht, rfl⟩
      simp only [a, b, piecewise_eq_of_mem _ _ _ hxa, piecewise_eq_of_notMem _ _ _ hxb]
      exact (add_zero _).symm
    · simp only [a, piecewise_eq_of_notMem _ _ _ hxa]
      by_cases hxb : x ∈ ιB '' (B.endMap '' {q | -(1 / 4) < q.1})ᶜ
      · simp only [b, piecewise_eq_of_mem _ _ _ hxb]
        exact (zero_add _).symm
      · simp only [b, piecewise_eq_of_notMem _ _ _ hxb]
        refine Eq.trans ?_ (add_zero _).symm
        obtain ⟨z | z, rfl⟩ := G.surjective_proj x
        · obtain ⟨⟨t, y⟩, ht, rfl⟩ : z ∈ A.endMap '' {q | -(1 / 4) < q.1} :=
            not_not.1 fun hz => hxa ⟨z, hz, rfl⟩
          rcases lt_or_ge t 1 with h1 | h1
          · exact hDA.form_eq_zero_on_neck hl (q := (t, y))
              (abs_lt.2 ⟨by linarith [show -(1 / 4) < t from ht], h1⟩)
          · refine absurd ⟨B.endMap (-t, y), ?_, A.inr_endMap B t y⟩ hxb
            rintro ⟨⟨u, w⟩, hu, huw⟩
            have := congrArg Prod.fst (B.injective_endMap huw)
            linarith [show -(1 / 4) < u from hu, show u = -t from this]
        · obtain ⟨⟨t, y⟩, ht, rfl⟩ : z ∈ B.endMap '' {q | -(1 / 4) < q.1} :=
            not_not.1 fun hz => hxb ⟨z, hz, rfl⟩
          rcases lt_or_ge t 1 with h1 | h1
          · exact hDB.form_eq_zero_on_neck hr (q := (t, y))
              (abs_lt.2 ⟨by linarith [show -(1 / 4) < t from ht], h1⟩)
          · refine absurd ⟨A.endMap (-t, y), ?_, ?_⟩ hxa
            · rintro ⟨⟨u, w⟩, hu, huw⟩
              have := congrArg Prod.fst (A.injective_endMap huw)
              linarith [show -(1 / 4) < u from hu, show u = -t from this]
            · exact ((congrArg (fun s => G.inr (B.endMap (s, y))) (neg_neg t)).symm.trans
                (A.inr_endMap B (-t) y)).symm
  rw [hsplit, integral_add_of_continuousInCharts (𝓡 4) _
    (TangentData.isSmoothForm_piecewise hl hDA).continuousInCharts
    (TangentData.isSmoothForm_piecewise hr hDB).continuousInCharts
    finrank_euclideanSpace_fin.symm]
  linarith

end Manifold

end
