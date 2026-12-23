/-
Solutions of class `L²_1` of the Seiberg-Witten equations on the product are smooth.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ProdSymbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.LocalGain
import Canon.Lemmas.SeibergWitten.VortexSurface.HessianSquare
import Canon.Lemmas.SeibergWitten.VortexSurface.Sobolev

/-!
# Regularity of solutions on the product

A variation of class `L²_1` on compact sets that solves the Seiberg-Witten equations with gauge
fixing almost everywhere is smooth. The quadratic part of the equations depends on a direction. The
product of the spinor with the direction solves an equation of the same type, and both together
solve a system of Dirac type with a constant quadratic part.

## Main results

* `SeibergWitten.VortexSurface.exists_contMDiff_of_turn`: systems of Dirac type with a quadratic
  part that becomes constant in this way.
* `SeibergWitten.VortexSurface.exists_contMDiff_of_isLocalJet`: the Seiberg-Witten equations.
-/

open Manifold MeasureTheory FurtherProofs FurtherProofs.MonopoleKnot
open PropertyP (IsLocalJet IsDiracSymbol)
open InstantonKnot (cylinderFrame isLocalFrameOn_cylinderFrame prodSymbol)
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- A continuous field of linear maps on a function that is square integrable on a compact set. -/
private theorem memLp_restrict_clm {M V V' : Type*} [TopologicalSpace M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {μ : Measure M} {K : Set M} (hK : IsCompact K)
    {A : M → V →L[ℝ] V'} (hA : Continuous A) {f : M → V} (hf : MemLp f 2 (μ.restrict K)) :
    MemLp (fun x => A x (f x)) 2 (μ.restrict K) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hA.continuousOn
  refine hf.of_le_mul (c := C) ((ContinuousLinearMap.id ℝ (V →L[ℝ] V')).aestronglyMeasurable_comp₂
    (hA.continuousOn.aestronglyMeasurable_of_isCompact hK hK.measurableSet) hf.1) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))

section System

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {n : ℕ} {e : Fin n → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e Set.univ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Regularity** for systems of Dirac type. -/
theorem exists_contMDiff_of_turn (hE : Module.finrank ℝ E = 4) {γ : Fin n → V →L[ℝ] W}
    (hγ : IsDiracSymbol γ) {Z : M → V →L[ℝ] W} (hZ : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ Z)
    {R : M → V →L[ℝ] V} (hR : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ R) {R' : M → W →L[ℝ] W}
    (hR' : ContMDiff I 𝓘(ℝ, W →L[ℝ] W) ∞ R') (hγR : ∀ x k p, γ k (R x p) = R' x (γ k p))
    {Q : M → V → W} (q q' : V →L[ℝ] V →L[ℝ] W) (hq : ∀ x p, Q x p = q (R x p) p)
    (hq' : ∀ x p, R' x (Q x p) = q' (R x p) p) {κ : M → W} (hκ : ContMDiff I 𝓘(ℝ, W) ∞ κ)
    {v : M → V} {v' : Fin n → M → V} (hv : IsLocalJet he v v')
    (heq : ∀ᵐ x ∂frameVolume e, ∑ k, γ k (v' k x) + Z x (v x) + Q x (v x) = κ x) :
    ∃ w : M → V, ContMDiff I 𝓘(ℝ, V) ∞ w ∧ v =ᵐ[frameVolume e] w := by
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  -- the extended unknown
  set L : M → V →L[ℝ] WithLp 2 (V × V) := fun x =>
    (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm ∘L (ContinuousLinearMap.id ℝ V).prod (R x)
  have hL : ContMDiff I 𝓘(ℝ, V →L[ℝ] WithLp 2 (V × V)) ∞ L := contMDiff_clm_of_apply fun p =>
    (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.contDiff.comp_contMDiff
      (contMDiff_const.prodMk_space (hR.clm_apply contMDiff_const))
  set f : M → WithLp 2 (V × V) := fun x => L x (v x)
  set f' : Fin n → M → WithLp 2 (V × V) := fun k x => L x (v' k x) + frameDeriv e k L x (v x)
  have hf : IsLocalJet he f f' :=
    ⟨fun K hK => memLp_restrict_clm hK hL.continuous (hv.memLp K hK),
      fun k K hK => (memLp_restrict_clm hK hL.continuous (hv.memLp_deriv k K hK)).add
        (memLp_restrict_clm hK (contMDiff_frameDeriv (hei k) hL).continuous (hv.memLp K hK)),
      fun k => (hv.isWeakFrameDeriv k).clm_field hL hv.locallyIntegrable⟩
  -- its equation
  set L' : M → W →L[ℝ] WithLp 2 (W × W) := fun x =>
    (WithLp.prodContinuousLinearEquiv 2 ℝ W W).symm ∘L (ContinuousLinearMap.id ℝ W).prod (R' x)
  have hL' : ContMDiff I 𝓘(ℝ, W →L[ℝ] WithLp 2 (W × W)) ∞ L' := contMDiff_clm_of_apply fun p =>
    (WithLp.prodContinuousLinearEquiv 2 ℝ W W).symm.contDiff.comp_contMDiff
      (contMDiff_const.prodMk_space (hR'.clm_apply contMDiff_const))
  set Z' : M → WithLp 2 (V × V) →L[ℝ] WithLp 2 (W × W) := fun x =>
    (L' x ∘L Z x - ∑ k, prodSymbol γ γ k ∘L frameDeriv e k L x) ∘L WithLp.fstL 2 ℝ V V
  have hZ' : ContMDiff I 𝓘(ℝ, WithLp 2 (V × V) →L[ℝ] WithLp 2 (W × W)) ∞ Z' :=
    ((hL'.clm_comp hZ).sub (contMDiff_finsetSum fun k _ =>
      contMDiff_const.clm_comp (contMDiff_frameDeriv (hei k) hL))).clm_comp contMDiff_const
  set q₁ : WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V) →L[ℝ] WithLp 2 (W × W) :=
    (LinearMap.mk₂ ℝ (fun a b => WithLp.toLp 2 (q a.snd b.fst, q' a.snd b.fst))
      (fun a a' b => by simp [← WithLp.toLp_add])
      (fun c a b => by simp [← WithLp.toLp_smul])
      (fun a b b' => by simp [← WithLp.toLp_add])
      (fun c a b => by simp [← WithLp.toLp_smul])).toContinuousBilinearMap
  have heq' : (fun x => ∑ k, prodSymbol γ γ k (f' k x)) =ᵐ[frameVolume e]
      fun x => L' x (κ x) - (Z' x (f x) + q₁ (f x) (f x)) := by
    filter_upwards [heq] with x hx
    have h1 (k : Fin n) (p : V) : prodSymbol γ γ k (L x p) = L' x (γ k p) :=
      congrArg (fun r => WithLp.toLp 2 (γ k p, r)) (hγR x k p)
    have h2 : q₁ (f x) (f x) = L' x (Q x (v x)) :=
      congrArg (WithLp.toLp 2) (Prod.ext (hq x (v x)).symm (hq' x (v x)).symm)
    have h3 : Z' x (f x) = L' x (Z x (v x)) -
        ∑ k, prodSymbol γ γ k (frameDeriv e k L x (v x)) := by
      change (L' x ∘L Z x - ∑ k, prodSymbol γ γ k ∘L frameDeriv e k L x) (v x) = _
      simp
    rw [h2, h3, ← hx]
    simp only [f', map_add, map_sum, h1, Finset.sum_add_distrib]
    abel
  have key (k : ℕ) : MemLocFrameL2Sobolev he (k + 1) f := by
    induction k with
    | zero =>
      intro θ hθ hθc
      have h1 := hf.cut hθ hθc
      exact ⟨h1.1, _, fun i => ⟨h1.2.2 i, h1.2.1 i⟩⟩
    | succ k ih =>
      exact InstantonKnot.memLocFrameL2Sobolev_succ_of_isLocalJet hE
        (InstantonKnot.isDiracSymbol_prodSymbol hγ hγ) hZ' q₁ hf heq' ih
        (memLocFrameL2Sobolev_of_contMDiff he _ (hL'.clm_apply hκ))
  obtain ⟨w, hw, hfw⟩ := exists_contMDiff_ae_eq_of_forall_memLocFrameL2Sobolev he
    fun k => (key k).of_succ
  refine ⟨fun x => (w x).fst, (WithLp.fstL 2 ℝ V V).contDiff.comp_contMDiff hw, ?_⟩
  filter_upwards [hfw] with x hx
  exact congrArg WithLp.fst hx

end System

/-- The symbol of the linearised equations is of Dirac type. -/
theorem isDiracSymbol_symbolBilin : IsDiracSymbol fun k => symbolBilin 1 (unit k) where
  inner_add_inner i j V W := by
    have h := inner_pathSymbol (.inl rfl) (unit i) (unit j) V W
    rw [inner_unit] at h
    refine h.trans ?_
    split_ifs <;> ring
  surjective k := by
    refine (LinearMap.injective_iff_surjective (f := (symbolBilin 1 (unit k)).toLinearMap)).1
      ((injective_iff_map_eq_zero _).2 fun V hV => ?_)
    have h := norm_pathSymbol (.inl rfl) (unit k) V
    rw [norm_unit, one_mul] at h
    exact norm_eq_zero.1 (h.symm.trans (norm_eq_zero.2 hV))

/-- The quadratic part of the equations is continuous. -/
theorem continuous_pathQuadratic_self :
    Continuous fun p : (Fin 3 → ℝ) × SpinorPair => pathQuadratic p.1 p.2 p.2 := by
  have h1 : Continuous fun p : (Fin 3 → ℝ) × SpinorPair => imQ p.1 :=
    imQCLM.continuous.comp continuous_fst
  have h2 : Continuous fun p : (Fin 3 → ℝ) × SpinorPair => p.2.fst :=
    (WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).continuous.comp continuous_snd
  have h3 : Continuous fun p : (Fin 3 → ℝ) × SpinorPair => p.2.snd :=
    (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).continuous.comp continuous_snd
  unfold pathQuadratic
  fun_prop

/-- The variation in which the spinor is multiplied by `q`. -/
private def turned (q : ℍ[ℝ]) : SpinorPair →L[ℝ] SpinorPair :=
  LinearMap.toContinuousLinearMap
    { toFun V := WithLp.toLp 2 (V.fst, V.snd * q)
      map_add' V W := by simp [add_mul, ← WithLp.toLp_add]
      map_smul' c V := by simp [← WithLp.toLp_smul] }

/-- The quadratic part of the equations, where the first argument is turned. -/
private def turnedQuadratic : SpinorPair →L[ℝ] SpinorPair →L[ℝ] SpinorPair :=
  (LinearMap.mk₂ ℝ (fun V W => WithLp.toLp 2 (-(1 / 2 : ℝ) • (V.snd * star W.snd), W.fst * V.snd))
    (fun V V' W => by simp [add_mul, mul_add, ← WithLp.toLp_add])
    (fun c V W => by simp [← WithLp.toLp_smul, smul_comm c])
    (fun V W W' => by simp [add_mul, mul_add, ← WithLp.toLp_add])
    (fun c V W => by simp [← WithLp.toLp_smul, smul_comm c])).toContinuousBilinearMap

/-- The quadratic part of the equations, where the first argument and the value are turned. -/
private def turnedValue : SpinorPair →L[ℝ] SpinorPair →L[ℝ] SpinorPair :=
  (LinearMap.mk₂ ℝ
    (fun V W => WithLp.toLp 2 (-(1 / 2 : ℝ) • (V.snd * star W.snd), -(V.fst * W.snd)))
    (fun V V' W => by simp [add_mul, ← WithLp.toLp_add, add_comm])
    (fun c V W => by simp [← WithLp.toLp_smul, smul_comm c])
    (fun V W W' => by simp [mul_add, ← WithLp.toLp_add, add_comm])
    (fun c V W => by simp [← WithLp.toLp_smul, smul_comm c])).toContinuousBilinearMap

/-- The quadratic part of the equations, with its direction in the first argument. -/
private theorem pathQuadratic_eq_turnedQuadratic (n : Fin 3 → ℝ) (V : SpinorPair) :
    pathQuadratic n V V = turnedQuadratic (turned (imQ n) V) V := by
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · change -(1 / 4 : ℝ) • (V.snd * imQ n * star V.snd + V.snd * imQ n * star V.snd) =
      -(1 / 2 : ℝ) • (V.snd * imQ n * star V.snd)
    module
  · change (1 / 2 : ℝ) • ((V.fst * V.snd + V.fst * V.snd) * imQ n) = V.fst * (V.snd * imQ n)
    rw [add_mul, mul_assoc]
    module

/-- The quadratic part of the equations, where its value is turned too. -/
private theorem turned_pathQuadratic {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (V : SpinorPair) :
    turned (imQ n) (pathQuadratic n V V) = turnedValue (turned (imQ n) V) V := by
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · change -(1 / 4 : ℝ) • (V.snd * imQ n * star V.snd + V.snd * imQ n * star V.snd) =
      -(1 / 2 : ℝ) • (V.snd * imQ n * star V.snd)
    module
  · change (1 / 2 : ℝ) • ((V.fst * V.snd + V.fst * V.snd) * imQ n) * imQ n = -(V.fst * V.snd)
    rw [smul_mul_assoc, mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one]
    module

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {A φ : ℝ → Y → ℍ[ℝ]}
  (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
  {E : ℝ → Y → SpinorPair}
  (hE : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => E p.1 p.2)

include hu hu0 hA hφ hE

/-- **Regularity.** A variation of class `L²_1` on compact sets that solves the equations almost
everywhere is smooth. -/
theorem exists_contMDiff_of_isLocalJet {V : ℝ × Y → SpinorPair} {V' : Fin 4 → ℝ × Y → SpinorPair}
    (hV : IsLocalJet (isLocalFrameOn_cylinderFrame he) V V')
    (h : ∀ᵐ p ∂(volume.prod (frameVolume e)), E p.1 p.2 + (∑ k, pathSymbol 1 (unit k) (V' k p) +
      sliceTerm u 0 he p.2 (V p) +
        fieldTerm 1 (direction he u p.2) (A p.1 p.2) (φ p.1 p.2) (V p)) +
          pathQuadratic (direction he u p.2) (V p) (V p) = 0) :
    ∃ W : ℝ → Y → SpinorPair,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => W p.1 p.2) ∧
      (∀ᵐ p ∂(volume.prod (frameVolume e)), V p = W p.1 p.2 ∧
        ∀ k, V' k p = pathDeriv e W p.1 p.2 (unit k)) ∧
      ∀ t y, E t y + pathHessian he u 1 A φ W t y +
        pathQuadratic (direction he u y) (W t y) (W t y) = 0 := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hμ : frameVolume (cylinderFrame e) = volume.prod (frameVolume e) :=
    (InstantonKnot.MetricFrame.ofFrame he).volume_cylinder
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) : direction he u y ⬝ᵥ direction he u y = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using direction_sq_add_sq_add_sq he u (hu0 y)
  have hN : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => imQ (direction he u p.2) := imQCLM.contMDiff.comp (hn.comp contMDiff_snd)
  set Z : ℝ × Y → SpinorPair →L[ℝ] SpinorPair := fun p => sliceTerm u 0 he p.2 +
    (fieldMap 1 (direction he u p.2) (A p.1 p.2) (φ p.1 p.2)).toContinuousLinearMap
  have h0 : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ (sliceTerm u 0 he) :=
    contMDiff_sliceTerm hu hu0 ⟨contMDiff_const, contMDiff_const⟩
  have hZ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ Z :=
    contMDiff_clm_of_apply fun W => ((h0.comp contMDiff_snd).clm_apply contMDiff_const).add
      (contMDiff_fieldTerm (he := he) hu hu0 hA hφ (V := fun _ _ => W) contMDiff_const 1)
  have hR : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞
      fun p : ℝ × Y => turned (imQ (direction he u p.2)) := contMDiff_clm_of_apply fun W =>
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp_contMDiff
      (contMDiff_const.prodMk_space
        ((ContinuousLinearMap.mul ℝ ℍ[ℝ] W.snd).contMDiff.comp hN))
  obtain ⟨w, hw, hVw⟩ := exists_contMDiff_of_turn (he := isLocalFrameOn_cylinderFrame he)
    (by simp) isDiracSymbol_symbolBilin hZ hR hR
    (fun p k W => congrArg (WithLp.toLp 2) (Prod.ext rfl (mul_assoc _ _ _).symm))
    (Q := fun p W => pathQuadratic (direction he u p.2) W W) turnedQuadratic turnedValue
    (fun p => pathQuadratic_eq_turnedQuadratic _) (fun p => turned_pathQuadratic (hn1 p.2))
    hE.neg hV (by
      rw [hμ]
      filter_upwards [h] with p hp
      refine eq_neg_of_add_eq_zero_right (Eq.trans ?_ hp)
      rw [add_assoc _ (sliceTerm u 0 he p.2 (V p)), ← add_assoc (E p.1 p.2)]
      rfl)
  have hd (k : Fin 4) : V' k =ᵐ[frameVolume (cylinderFrame e)] frameDeriv (cylinderFrame e) k w :=
    ((hV.isWeakFrameDeriv k).congr hVw (ae_eq_refl _)).ae_eq
      (isWeakFrameDeriv_frameDeriv _ k (hw.of_le (by simp)))
  have h1 : ∀ᵐ p ∂(volume.prod (frameVolume e)), V p = w p ∧
      ∀ k, V' k p = pathDeriv e (fun t y => w (t, y)) p.1 p.2 (unit k) := by
    rw [← hμ]
    filter_upwards [hVw, ae_all_iff.2 hd] with p hp hp'
    exact ⟨hp, fun k => (hp' k).trans (pathDeriv_unit (V := fun t y => w (t, y))
      (hw.mdifferentiableAt (by simp)) k).symm⟩
  refine ⟨fun t y => w (t, y), hw, h1, fun t y => ?_⟩
  have := isOpenPosMeasure_frameVolume (isLocalFrameOn_cylinderFrame he)
  have h2 : Continuous fun p : ℝ × Y => E p.1 p.2 +
      pathHessian he u 1 A φ (fun t y => w (t, y)) p.1 p.2 +
        pathQuadratic (direction he u p.2) (w p) (w p) :=
    (hE.continuous.add (contMDiff_pathHessian hu hu0 hA hφ hw 1).continuous).add
      (continuous_pathQuadratic_self.comp (f := fun p : ℝ × Y => (direction he u p.2, w p))
        ((hn.continuous.comp continuous_snd).prodMk hw.continuous))
  refine congrFun ((Continuous.ae_eq_iff_eq (frameVolume (cylinderFrame e)) h2
    (g := fun _ => 0) continuous_const).1 ?_) (t, y)
  rw [hμ]
  filter_upwards [h, h1] with p hp hp'
  simp only [hp'.1, hp'.2] at hp
  exact hp

end SeibergWitten.VortexSurface
