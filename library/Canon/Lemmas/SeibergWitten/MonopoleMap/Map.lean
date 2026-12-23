/-
The Seiberg-Witten map between Sobolev spaces and its derivative.
-/
import Canon.Lemmas.SeibergWitten.MonopoleMap.Operator
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The Seiberg-Witten map from `L²_1` to `L²`

On a closed three-manifold with a frame, for a smooth field without zeros and a square integrable
perturbation, the Seiberg-Witten map is a continuous polynomial of degree two from configurations
of class `L²_1` to `L²`.  Its derivative at a configuration is the linearised operator on pairs.

## Main results

* `SeibergWitten.exists_monopoleMap`: the map, its zeros, its expansion and its derivative, the
  linearised operator `T_(ψ,A)` on pairs.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The map at the zero jet is square integrable if the components of the perturbation and the
curvature of the base connection are. -/
theorem seibergWittenAt_zero (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) :
    seibergWittenAt he u η x 0 = (0, fun k => direction he u x ⬝ᵥ
        crossProduct (frameDeriv e (k + 1) (direction he u) x)
          (frameDeriv e (k + 2) (direction he u) x)
      - η x ![e (k + 1) x, e (k + 2) x]) := by
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp [seibergWittenAt, dirac, spinorDeriv, clifford]
  · simp [seibergWittenAt, curvature, quadratic, spinorInner, clifford]
    exact neg_add_eq_sub _ _

/-- The derivative at `(0, A₀)`: the linearised operator on pairs, as a map from `L²_1` to
`L²`. -/
theorem exists_monopoleLinearLp (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) :
    ∃ L : Configuration he →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e),
      ∀ h, ⇑(L h) =ᵐ[frameVolume e] fun x =>
        tripleToPair (linearizationSymbol he u x 0 0 (pairJetToTriple (h.1 x))) := by
  obtain ⟨T₀, -, hT₀, -, -⟩ := exists_linearizationLp hE he hu hu0
  obtain ⟨ι', hι⟩ := exists_jetComp he pairToTriple
  refine ⟨(tripleToPair.compLpL 2 (frameVolume e)).comp (T₀.comp ι'), fun h => ?_⟩
  filter_upwards [tripleToPair.coeFn_compLp (T₀ (ι' h)), hT₀ (ι' h), hι h] with x h2 h3 h4
  refine (Eq.trans h2 ?_)
  rw [h3, h4]
  rfl

/-- The part of degree two as a bounded bilinear map from `L²_1` to `L²`. -/
theorem exists_monopoleQuadraticLp (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) :
    ∃ Q : Configuration he →L[ℝ] Configuration he →L[ℝ]
        Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e),
      ∀ c h, ⇑(Q c h) =ᵐ[frameVolume e]
        fun x => monopoleQuadratic (direction he u x) (c.1 x).1 (h.1 x).1 :=
  exists_bilinLp hE he (continuous_monopoleQuadratic_direction he hu hu0)

omit [T2Space M] [CompactSpace M] in
/-- The sum of the linear part and of the two halves of the part of degree two is the linearised
operator on pairs. -/
theorem coeFn_monopoleDeriv {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x}
    {L : Configuration he →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hL : ∀ h, ⇑(L h) =ᵐ[frameVolume e] fun x =>
      tripleToPair (linearizationSymbol he u x 0 0 (pairJetToTriple (h.1 x))))
    {Q : Configuration he →L[ℝ] Configuration he →L[ℝ]
      Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hQ : ∀ c h, ⇑(Q c h) =ᵐ[frameVolume e]
      fun x => monopoleQuadratic (direction he u x) (c.1 x).1 (h.1 x).1)
    (c h : Configuration he) :
    ⇑(L h + Q c h + Q h c) =ᵐ[frameVolume e] fun x =>
      tripleToPair (linearizationSymbol he u x (c.1 x).1.1 (c.1 x).1.2
        (pairJetToTriple (h.1 x))) := by
  filter_upwards [Lp.coeFn_add (L h + Q c h) (Q h c), Lp.coeFn_add (L h) (Q c h), hL h, hQ c h,
    hQ h c] with x h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, h5, monopoleQuadratic_apply,
    monopoleQuadratic_apply, linearizationSymbol_eq_add_cross he u x (c.1 x).1.1 (c.1 x).1.2,
    map_add, add_assoc, tripleToPair_cross_symm]
  rfl

omit [BoundarylessManifold I M] [T2Space M] in
/-- The value of the map at the zero configuration is square integrable. -/
theorem exists_monopoleConstLp (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (hη : MemLp (fun x => (fun k => η x ![e (k + 1) x, e (k + 2) x] : Fin 3 → ℝ)) 2
      (frameVolume e)) :
    ∃ F₀ : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e),
      ⇑F₀ =ᵐ[frameVolume e] fun x => seibergWittenAt he u η x 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hdir := contMDiff_direction he u hu hu0
  have hd : ∀ i, Continuous (frameDeriv e i (direction he u)) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hdir
      (m := ∞) (by exact_mod_cast le_top)
  have hcurv : Continuous fun x => (fun k : Fin 3 => direction he u x ⬝ᵥ
      crossProduct (frameDeriv e (k + 1) (direction he u) x)
        (frameDeriv e (k + 2) (direction he u) x) : Fin 3 → ℝ) := by
    refine continuous_pi fun k => ?_
    have := hdir.continuous
    simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    fun_prop
  have hm : MemLp (fun x => seibergWittenAt he u η x 0) 2 (frameVolume e) := by
    simp only [seibergWittenAt_zero]
    exact (ContinuousLinearMap.inr ℝ ℍ[ℝ] (Fin 3 → ℝ)).comp_memLp'
      ((hcurv.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).sub hη)
  exact ⟨hm.toLp, hm.coeFn_toLp⟩

omit [T2Space M] [CompactSpace M] in
/-- The map `F₀ + L c + Q (c, c)` is the Seiberg-Witten map, and its zeros are the monopoles. -/
theorem coeFn_monopoleValue {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x} {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {F₀ : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hF₀ : ⇑F₀ =ᵐ[frameVolume e] fun x => seibergWittenAt he u η x 0)
    {L : Configuration he →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hL : ∀ h, ⇑(L h) =ᵐ[frameVolume e] fun x =>
      tripleToPair (linearizationSymbol he u x 0 0 (pairJetToTriple (h.1 x))))
    {Q : Configuration he →L[ℝ] Configuration he →L[ℝ]
      Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hQ : ∀ c h, ⇑(Q c h) =ᵐ[frameVolume e]
      fun x => monopoleQuadratic (direction he u x) (c.1 x).1 (h.1 x).1)
    (c : Configuration he) :
    (⇑(F₀ + L c + Q c c) =ᵐ[frameVolume e] fun x => seibergWittenAt he u η x (c.1 x)) ∧
      (IsMonopole he u η c ↔ F₀ + L c + Q c c = 0) := by
  have hF : ⇑(F₀ + L c + Q c c) =ᵐ[frameVolume e] fun x => seibergWittenAt he u η x (c.1 x) := by
    filter_upwards [Lp.coeFn_add (F₀ + L c) (Q c c), Lp.coeFn_add F₀ (L c), hF₀, hL c,
      hQ c c] with x h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, h5, monopoleQuadratic_apply,
      seibergWittenAt_zero_add]
  refine ⟨hF, ?_⟩
  rw [Lp.eq_zero_iff_ae_eq_zero]
  exact ⟨fun hc => hF.trans hc, fun hc => hF.symm.trans hc⟩

/-- A polynomial of degree two expands around every point. -/
theorem quadraticPolynomial_add {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (F₀ : W) (L : V →L[ℝ] W) (Q : V →L[ℝ] V →L[ℝ] W)
    (c h : V) :
    F₀ + L (c + h) + Q (c + h) (c + h) =
      F₀ + L c + Q c c + (L + Q c + Q.flip c) h + Q h h := by
  simp only [map_add, _root_.add_apply, ContinuousLinearMap.flip_apply]
  abel

/-- A polynomial of degree two is smooth, with the symmetrised linear part as derivative. -/
theorem hasFDerivAt_quadraticPolynomial {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (F₀ : W) (L : V →L[ℝ] W) (Q : V →L[ℝ] V →L[ℝ] W)
    (c : V) :
    HasFDerivAt (fun x => F₀ + L x + Q x x) (L + Q c + Q.flip c) c ∧
      ContDiff ℝ ∞ (fun x => F₀ + L x + Q x x) := by
  refine ⟨?_, (contDiff_const.add L.contDiff).add (Q.contDiff.clm_apply contDiff_id)⟩
  refine ((L.hasFDerivAt.const_add F₀).add
    (Q.hasFDerivAt.clm_apply (hasFDerivAt_id c))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun h => ?_
  simp [add_assoc]

/-- The derivative of a polynomial of degree two is continuous. -/
theorem continuous_quadraticPolynomial_deriv {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W)
    (Q : V →L[ℝ] V →L[ℝ] W) :
    Continuous (fun c => L + Q c + Q.flip c) ∧
      ∀ c h, (L + Q c + Q.flip c) h = (L + Q 0 + Q.flip 0) h + Q c h + Q h c := by
  refine ⟨(continuous_const.add Q.continuous).add Q.flip.continuous, fun c h => ?_⟩
  simp

/-- **The Seiberg-Witten map from `L²_1` to `L²`.**  It is a smooth polynomial of degree two: `D c`
is its derivative, the linearised operator at `c` on pairs, and `Q` its part of degree two. -/
theorem exists_monopoleMap (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) :
    ∃ (Q : Configuration he →L[ℝ] Configuration he →L[ℝ]
        Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e))
      (D : Configuration he → Configuration he →L[ℝ]
        Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)),
      (Continuous D ∧ ∀ c h, D c h = D 0 h + Q c h + Q h c) ∧
      (∀ c h, ⇑(D c h) =ᵐ[frameVolume e] fun x =>
        tripleToPair (linearizationSymbol he u x (c.1 x).1.1 (c.1 x).1.2
          (pairJetToTriple (h.1 x)))) ∧
      ∀ η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
        MemLp (fun x => (fun k => η x ![e (k + 1) x, e (k + 2) x] : Fin 3 → ℝ)) 2
            (frameVolume e) →
        ∃ F : Configuration he → Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e),
          (∀ c, (⇑(F c) =ᵐ[frameVolume e] fun x => seibergWittenAt he u η x (c.1 x)) ∧
            (IsMonopole he u η c ↔ F c = 0)) ∧
          (∀ c, HasFDerivAt F (D c) c ∧ ContDiff ℝ ∞ F) ∧
          ∀ c h, F (c + h) = F c + D c h + Q h h := by
  obtain ⟨L, hL⟩ := exists_monopoleLinearLp hE he hu hu0
  obtain ⟨Q, hQ⟩ := exists_monopoleQuadraticLp hE he hu hu0
  refine ⟨Q, fun c => L + Q c + Q.flip c, continuous_quadraticPolynomial_deriv L Q,
    coeFn_monopoleDeriv hL hQ, fun η hη => ?_⟩
  obtain ⟨F₀, hF₀⟩ := exists_monopoleConstLp he hu hu0 η hη
  exact ⟨fun c => F₀ + L c + Q c c, coeFn_monopoleValue hF₀ hL hQ,
    hasFDerivAt_quadraticPolynomial F₀ L Q, quadraticPolynomial_add F₀ L Q⟩

end SeibergWitten
