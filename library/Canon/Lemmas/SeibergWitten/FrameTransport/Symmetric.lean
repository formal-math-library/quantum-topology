/-
The derivative of the transported equations is symmetric.
-/
import Canon.Lemmas.SeibergWitten.FrameTransport.Jets
import Canon.Lemmas.SeibergWitten.FrameTransport.Operators
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Operator

/-!
# The derivative of the transported equations

The derivative of the weighted equations of a second frame, in the variables of a reference frame,
is the weighted linearised operator of the second frame between transported increments.  Since
the weight turns the Euclidean product of the volume of the reference frame into that of the
second one, it is symmetric.

## Main results

* `SeibergWitten.transportDeriv_eq`: the derivative at a point.
* `SeibergWitten.coeFn_transportDeriv`: the derivative as a square integrable function.
* `SeibergWitten.inner_transportDeriv_symm`: the symmetry.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] in
/-- The transport of jets is additive. -/
theorem transportJet_add (he : IsLocalFrameOn I E ∞ e univ) (x : M)
    (J K : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    transportJet he e' x (J + K) = transportJet he e' x J + transportJet he e' x K := by
  refine Prod.ext (Prod.ext rfl (funext fun m => ?_))
    (funext fun i => Prod.ext ?_ (funext fun j => ?_))
  · simp [transportJet, mul_add, Finset.sum_add_distrib]
  · simp [transportJet, smul_add, Finset.sum_add_distrib]
  · simp [transportJet, mul_add, Finset.sum_add_distrib]
    abel

omit [FiniteDimensional ℝ E] in
/-- The transport of jets commutes with the change of sign. -/
theorem transportJet_neg (he : IsLocalFrameOn I E ∞ e univ) (x : M)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    transportJet he e' x (-J) = -transportJet he e' x J :=
  (AddMonoidHom.mk' (transportJet he e' x) (transportJet_add he x)).map_neg J

/-- A pair contracted with the transpose of a matrix and multiplied by a number. -/
def weightedRow (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ) :
    ℍ[ℝ] × (Fin 3 → ℝ) →ₗ[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) where
  toFun s := (ρ • s.1, fun l => ρ * ∑ k, A k l * s.2 k)
  map_add' s t := by
    ext <;> simp [mul_add, Finset.sum_add_distrib]
  map_smul' c s := by
    refine Prod.ext (smul_comm ρ c s.1) (funext fun l => ?_)
    simp [Finset.mul_sum, mul_left_comm]

/-- **The derivative at a point**: the weighted linearised operator of the second frame. -/
theorem transportDeriv_eq (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    {u u' : (x : M) → TangentSpace I x} (hdir : direction he' u' = direction he u) (x : M)
    (hdet : 0 < (frameMatrix he e' x).det)
    (J K : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    transportLinear he he' u' x K + transportQuadratic he e' (direction he u x) x J.1 K.1
        + transportQuadratic he e' (direction he u x) x K.1 J.1 =
      weightedRow (frameMatrix he e' x) (frameRatio he e' x)
        (tripleToPair (linearizationSymbol he' u' x (transportJet he e' x J).1.1
          (transportJet he e' x J).1.2 (pairJetToTriple (transportJet he e' x K)))) := by
  set w := weightedRow (frameMatrix he e' x) (frameRatio he e' x) with hw
  set J' := transportJet he e' x J
  set K' := transportJet he e' x K
  set D := tripleToPair (linearizationSymbol he' u' x J'.1.1 J'.1.2 (pairJetToTriple K')) with hD
  set q := (1 / 2 : ℝ) •
    tripleToPair (linearizationCross (direction he' u' x) K'.1 (pairToTriple K'.1)) with hq
  have h1 := transported_seibergWittenAt he he' hdir (fun _ => 0) x hdet (J + K)
  have h2 := transported_seibergWittenAt he he' hdir (fun _ => 0) x hdet (J + -K)
  have hneg : tripleToPair (linearizationSymbol he' u' x J'.1.1 J'.1.2 (pairJetToTriple (-K'))) =
      -D := by
    rw [hD, map_neg, ← map_neg tripleToPair]
    exact congrArg tripleToPair ((linearizationAt he' u' x J'.1.1 J'.1.2).map_neg _)
  rw [transportJet_add, seibergWittenAt_add] at h1
  rw [transportJet_add, transportJet_neg, seibergWittenAt_add, hneg] at h2
  simp only [Prod.fst_neg, map_neg, _root_.neg_apply, neg_neg]
    at h2
  have h3 : w (seibergWittenAt he' u' (fun _ => 0) x J' + D + q) -
      w (seibergWittenAt he' u' (fun _ => 0) x J' + -D + q) = (2 : ℝ) • w D := by
    rw [← map_sub, ← map_smul]
    exact congrArg w (by module)
  have h4 := congrArg₂ (· - ·) h1 h2
  have h5 := h4.symm.trans h3
  simp only [map_add, Prod.fst_add, Prod.fst_neg, map_neg, LinearMap.add_apply,
    LinearMap.neg_apply] at h5
  refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
  show (2 : ℝ) • _ = (2 : ℝ) • w D
  rw [← h5]
  module

/-- The weight moves the matrix to the other factor of the Euclidean product. -/
theorem inner_tripleEquiv_weightedRow (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ)
    (X : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) (q : ℍ[ℝ] × (Fin 3 → ℝ)) :
    ⟪tripleEquiv (pairToTriple (weightedRow A ρ (tripleToPair X))),
        tripleEquiv (pairToTriple q)⟫ =
      ρ * ⟪tripleEquiv X, tripleEquiv (pairToTriple (q.1, fun m => ∑ l, A m l * q.2 l))⟫ := by
  simp [inner_tripleEquiv_eq_add, weightedRow, Quaternion.inner_def, dotProduct,
    Fin.sum_univ_three]
  ring

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- Square integrable pairs as Euclidean triples with vanishing function. -/
def pairEmbedding (μ : Measure M) :
    Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 μ →L[ℝ] Lp TripleSpace 2 μ :=
  ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple).compLpL 2 μ

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M] [ChartedSpace H M] [TopologicalSpace M]
  [BorelSpace M] in
/-- The product of embedded pairs is the integral of the Euclidean product. -/
theorem inner_pairEmbedding {μ : Measure M} (f g : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 μ) :
    ⟪pairEmbedding μ f, pairEmbedding μ g⟫ =
      ∫ x, ⟪tripleEquiv (pairToTriple (f x)), tripleEquiv (pairToTriple (g x))⟫ ∂μ := by
  refine (L2.inner_def _ _).trans (integral_congr_ae ?_)
  filter_upwards [ContinuousLinearMap.coeFn_compLp
      ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple) f,
    ContinuousLinearMap.coeFn_compLp
      ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple) g]
    with x h1 h2
  exact congrArg₂ (fun a b : TripleSpace => ⟪a, b⟫) h1 h2

omit [T2Space M] [CompactSpace M] in
/-- **The derivative of the transported equations** as a function on the manifold. -/
theorem coeFn_transportDeriv (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hdet : ∀ x, 0 < (frameMatrix he e' x).det)
    {u u' : (x : M) → TangentSpace I x} (hdir : direction he' u' = direction he u)
    {L : Configuration he →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hL : ∀ c, ⇑(L c) =ᵐ[frameVolume e] fun x => transportLinear he he' u' x (c.1 x))
    {Q : Configuration he →L[ℝ] Configuration he →L[ℝ]
      Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hQ : ∀ c h, ⇑(Q c h) =ᵐ[frameVolume e]
      fun x => transportQuadratic he e' (direction he u x) x (c.1 x).1 (h.1 x).1)
    (c h : Configuration he) :
    ⇑(L h + Q c h + Q h c) =ᵐ[frameVolume e] fun x =>
      weightedRow (frameMatrix he e' x) (frameRatio he e' x)
        (tripleToPair (linearizationSymbol he' u' x (transportJet he e' x (c.1 x)).1.1
          (transportJet he e' x (c.1 x)).1.2
          (pairJetToTriple (transportJet he e' x (h.1 x))))) := by
  filter_upwards [Lp.coeFn_add (L h + Q c h) (Q h c), Lp.coeFn_add (L h) (Q c h), hL h, hQ c h,
    hQ h c] with x h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, Pi.add_apply]
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) h3 h4) h5).trans
    (transportDeriv_eq he he' hdir x (hdet x) (c.1 x) (h.1 x))

/-- The product with a derivative is a product of the linearised operator of the second frame. -/
theorem inner_transportDeriv_eq (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    {u' : (x : M) → TangentSpace I x}
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    {c a b : Configuration he} {c' a' b' : Configuration he'}
    (hc : ∀ᵐ x ∂frameVolume e', c'.1 x = transportJet he e' x (c.1 x))
    (hb : ∀ᵐ x ∂frameVolume e', b'.1 x = transportJet he e' x (b.1 x))
    {Y : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hY : ⇑Y =ᵐ[frameVolume e] fun x =>
      weightedRow (frameMatrix he e' x) (frameRatio he e' x)
        (tripleToPair (linearizationSymbol he' u' x (transportJet he e' x (c.1 x)).1.1
          (transportJet he e' x (c.1 x)).1.2
          (pairJetToTriple (transportJet he e' x (a.1 x))))))
    (ha : ∀ᵐ x ∂frameVolume e', a'.1 x = transportJet he e' x (a.1 x))
    {ia ib : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he')}
    (hia : ∀ᵐ x ∂frameVolume e', ia.1 x = pairJetToTriple (a'.1 x))
    (hib : ∀ᵐ x ∂frameVolume e', ib.1 x = pairJetToTriple (b'.1 x)) :
    ⟪pairEmbedding (frameVolume e) Y, pairEmbedding (frameVolume e) (jetValue he _ b)⟫ =
      ⟪linearizationL hE he' hu' (jetValueFour hE he' _ c') ia, tripleIncl he' ib⟫ := by
  have hac := frameVolume_absolutelyContinuous_of_frames he' he
  refine (inner_pairEmbedding _ _).trans (Eq.trans ?_ (L2.inner_def _ _).symm)
  refine (integral_congr_ae ?_).trans
    (integral_frameVolume_eq_integral_frameRatio_smul he he' _).symm
  filter_upwards [hY, coeFn_jetValue he b,
    hac (coeFn_linearizationL hE he' hu' (jetValueFour hE he' _ c') ia),
    hac (coeFn_tripleIncl he' ib), hac hia, hac hib, hac (coeFn_jetValueFour hE he' c'),
    hac ha, hac hb, hac hc] with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rw [h1, h2, inner_tripleEquiv_weightedRow, h3, h4, h5, h6, h7, h8, h9, h10, smul_eq_mul]
  rfl

/-- **The derivative of the transported equations is symmetric** for the Euclidean `L²` product
of the reference frame. -/
theorem inner_transportDeriv_symm (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hdet : ∀ x, 0 < (frameMatrix he e' x).det)
    {u u' : (x : M) → TangentSpace I x}
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    (hdir : direction he' u' = direction he u)
    {L : Configuration he →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hL : ∀ c, ⇑(L c) =ᵐ[frameVolume e] fun x => transportLinear he he' u' x (c.1 x))
    {Q : Configuration he →L[ℝ] Configuration he →L[ℝ]
      Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hQ : ∀ c h, ⇑(Q c h) =ᵐ[frameVolume e]
      fun x => transportQuadratic he e' (direction he u x) x (c.1 x).1 (h.1 x).1)
    (c h k : Configuration he) :
    ⟪pairEmbedding (frameVolume e) (L h + Q c h + Q h c),
        pairEmbedding (frameVolume e) (jetValue he _ k)⟫ =
      ⟪pairEmbedding (frameVolume e) (jetValue he _ h),
        pairEmbedding (frameVolume e) (L k + Q c k + Q k c)⟫ := by
  obtain ⟨T, hT⟩ := exists_configurationTransport he he'
  obtain ⟨ι, hι⟩ := exists_jetComp he' pairToTriple
  have hι' : ∀ J : Configuration he',
      ∀ᵐ x ∂frameVolume e', (ι J).1 x = pairJetToTriple (J.1 x) := fun J => by
    filter_upwards [hι J] with x hx
    rw [hx, pairJetToTriple_apply]
    rfl
  have key : ∀ a b : Configuration he,
      ⟪pairEmbedding (frameVolume e) (L a + Q c a + Q a c),
          pairEmbedding (frameVolume e) (jetValue he _ b)⟫ =
        ⟪linearizationL hE he' hu' (jetValueFour hE he' _ (T c)) (ι (T a)),
          tripleIncl he' (ι (T b))⟫ := fun a b =>
    inner_transportDeriv_eq hE he he' hu' (hT c) (hT b)
      (coeFn_transportDeriv he he' hdet hdir hL hQ c a) (hT a) (hι' (T a)) (hι' (T b))
  exact (key h k).trans ((inner_linearizationL hE he' hu' _ _ _).trans
    ((real_inner_comm _ _).trans ((key k h).symm.trans (real_inner_comm _ _))))

end SeibergWitten
