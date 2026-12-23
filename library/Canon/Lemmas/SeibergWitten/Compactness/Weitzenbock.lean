/-
The integrated Weitzenböck formula for configurations of class `L²_1`.
-/
import Canon.Lemmas.Manifold.FrameSobolevJetsClosed
import Canon.Lemmas.SeibergWitten.Compactness.MeanConvergence
import Canon.Lemmas.SeibergWitten.Compactness.SpinorSquare
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The integrated Weitzenböck formula for configurations of class `L²_1`

On a closed three-manifold with a frame the covariant derivatives of the spinor, the curvature
and the three pairings `β_k` depend continuously in square mean on a configuration, by the
Sobolev embedding in `L⁴`.  Smooth configurations being dense, the integral identity of
`SeibergWitten.integral_weitzenbockDensity_of_contMDiff` holds for every configuration.

## Main results

* `SeibergWitten.convergesInMean_spinorDeriv`, `SeibergWitten.convergesInMean_curvature`,
  `SeibergWitten.convergesInMean_cliffordCLM`: the continuity of the three expressions.
* `SeibergWitten.exists_seq_contMDiff_configuration`: density, with convergence in `L⁴`.
* `SeibergWitten.integral_weitzenbockDensity`: the identity.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Quaternion Manifold MeasureTheory Filter Module

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x}
  {v : ℕ → M → ℍ[ℝ] × (Fin 3 → ℝ)} {w : M → ℍ[ℝ] × (Fin 3 → ℝ)}
  {dv : Fin 3 → ℕ → M → ℍ[ℝ] × (Fin 3 → ℝ)} {dw : Fin 3 → M → ℍ[ℝ] × (Fin 3 → ℝ)}

omit [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M] [FiniteDimensional ℝ E]
  [BorelSpace M] [BorelSpace E] [TopologicalSpace M] in
/-- A finite sum of sequences converging in square mean converges in square mean. -/
theorem convergesInMean_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ν : Measure M} {F : Fin 3 → ℕ → M → V} {f : Fin 3 → M → V}
    (h : ∀ i, ConvergesInMean 2 ν (F i) (f i)) :
    ConvergesInMean 2 ν (fun n x => ∑ i, F i n x) fun x => ∑ i, f i x := by
  refine (((h 0).add (h 1)).add (h 2)).congr (fun n => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => ?_) <;> simp [Fin.sum_univ_three]

/-- The covariant derivatives of the spinor depend continuously on the configuration. -/
theorem convergesInMean_spinorDeriv (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hw2 : ConvergesInMean 2 (frameVolume e) v w) (hw4 : ConvergesInMean 4 (frameVolume e) v w)
    (hd : ∀ i, ConvergesInMean 2 (frameVolume e) (dv i) (dw i)) (i : Fin 3) :
    ConvergesInMean 2 (frameVolume e)
      (fun n x => spinorDeriv he u x (v n x).2 (v n x).1 (fun j => (dv j n x).1) i)
      fun x => spinorDeriv he u x (w x).2 (w x).1 (fun j => (dw j x).1) i := by
  set π₁ := ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)
  set π₂ := (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) i).comp
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  set L : M → (ℍ[ℝ] × (Fin 3 → ℝ)) →L[ℝ] ℍ[ℝ] := fun x =>
    ((1 / 2 : ℝ) • ContinuousLinearMap.mul ℝ ℍ[ℝ] (spinCoeff he i x)
      + (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (baseConnection he u i x)).comp π₁
  have hL : Continuous L := by
    have h1 := (contMDiff_spinCoeff (he := he) i).continuous
    have h2 := (contMDiff_baseConnection hdir i).continuous
    fun_prop
  set R : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun x =>
    (-(1 / 2 : ℝ)) • (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (imQ (direction he u x))
  have hR : Continuous R := by
    have h1 : Continuous fun x => imQ (direction he u x) := continuous_imQ.comp hdir.continuous
    fun_prop
  set B := ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ]).bilinearComp π₂ π₁)
  refine ((((hd i).clm π₁).add (hw2.clm_field hL)).add ((hw4.bilin B hw4).clm_field hR)).congr
    (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_) <;>
  · simp only [spinorDeriv_eq_covariantJet, covariantJet, L, R, B, π₁, π₂, Pi.add_apply,
      ContinuousLinearMap.comp_apply, add_apply, smul_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, mul_sub, mul_smul_comm, smul_mul_assoc, smul_smul]
    module

omit [BoundarylessManifold I M] in
/-- The curvature depends continuously on the configuration. -/
theorem convergesInMean_curvature (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hw2 : ConvergesInMean 2 (frameVolume e) v w)
    (hd : ∀ i, ConvergesInMean 2 (frameVolume e) (dv i) (dw i)) (i j : Fin 3) :
    ConvergesInMean 2 (frameVolume e)
      (fun n x => curvature he u x (v n x).2 (fun m => (dv m n x).2) i j)
      fun x => curvature he u x (w x).2 (fun m => (dw m x).2) i j := by
  set π : Fin 3 → (ℍ[ℝ] × (Fin 3 → ℝ)) →L[ℝ] ℝ := fun k =>
    (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) k).comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  set L : M → (ℍ[ℝ] × (Fin 3 → ℝ)) →L[ℝ] ℝ := fun x =>
    -∑ k, structureFunction he i j k x • π k
  have hc : ∀ k, Continuous (structureFunction he i j k) := fun k =>
    (contMDiff_structureFunction he i j k).continuous
  have hL : Continuous L := by fun_prop
  set g : M → ℝ := fun x => curvature he u x 0 0 i j with hg
  have hgc : Continuous g := by
    have hei : ∀ m, ContMDiff I I.tangent ∞ fun x => (⟨x, e m x⟩ : TangentBundle I M) := fun m =>
      contMDiff_totalSpace_of_isLocalFrameOn he m
    have h1 := (contMDiff_frameDeriv (hei i) hdir).continuous
    have h2 := (contMDiff_frameDeriv (hei j) hdir).continuous
    have h3 := hdir.continuous
    simp only [hg, curvature, dotProduct, cross_apply, Fin.sum_univ_three]
    fun_prop
  have := isLocallyFiniteMeasure_frameVolume he
  have hgm : MemLp g 2 (frameVolume e) :=
    hgc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  refine ((((hd i).clm (π j)).add ((hd j).clm (-π i))).add
    ((hw2.clm_field hL).add (ConvergesInMean.const hgm))).congr
    (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_) <;>
  · simp only [hg, L, π, curvature, Pi.add_apply, neg_apply,
      FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero]
    ring

omit [BoundarylessManifold I M] in
/-- The pairings `⟪ψ, εₖ ψ n⟫` depend continuously on the configuration. -/
theorem convergesInMean_cliffordCLM (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hw4 : ConvergesInMean 4 (frameVolume e) v w) (k : Fin 3) :
    ConvergesInMean 2 (frameVolume e)
      (fun n x => cliffordCLM k (v n x).1 ((v n x).1 * imQ (direction he u x)))
      fun x => cliffordCLM k (w x).1 ((w x).1 * imQ (direction he u x)) := by
  set π₁ := ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)
  have hR : Continuous fun x =>
      (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (imQ (direction he u x)) := by
    have h1 : Continuous fun x => imQ (direction he u x) := continuous_imQ.comp hdir.continuous
    fun_prop
  exact (hw4.clm π₁).bilin (cliffordCLM k) ((hw4.clm π₁).clm_field hR)

/-- The remainder of the Weitzenböck formula depends continuously on the configuration. -/
theorem convergesInMean_spinorRemainder (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hw2 : ConvergesInMean 2 (frameVolume e) v w) (hw4 : ConvergesInMean 4 (frameVolume e) v w)
    (hd : ∀ i, ConvergesInMean 2 (frameVolume e) (dv i) (dw i)) (k : Fin 3) :
    ConvergesInMean 2 (frameVolume e)
      (fun n x => spinorRemainder he u k x
        ((v n x).1, fun i => spinorDeriv he u x (v n x).2 (v n x).1 (fun j => (dv j n x).1) i))
      fun x => spinorRemainder he u k x
        ((w x).1, fun i => spinorDeriv he u x (w x).2 (w x).1 (fun j => (dw j x).1) i) := by
  set ι₁ := ContinuousLinearMap.inl ℝ ℍ[ℝ] (Fin 3 → ℍ[ℝ])
  set ι₂ : Fin 3 → ℍ[ℝ] →L[ℝ] ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) := fun i =>
    (ContinuousLinearMap.inr ℝ ℍ[ℝ] (Fin 3 → ℍ[ℝ])).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℍ[ℝ]) i)
  have hR := continuous_spinorRemainder hdir k
  have h1 : ConvergesInMean 2 (frameVolume e) _ _ :=
    (hw2.clm (ι₁.comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)))).clm_field hR
  have h2 := fun i => ((convergesInMean_spinorDeriv hdir hw2 hw4 hd i).clm (ι₂ i)).clm_field hR
  have key : ∀ (f : ℍ[ℝ]) (W : Fin 3 → ℍ[ℝ]), (f, W) = ι₁ f + ∑ i, ι₂ i (W i) := fun f W => by
    refine Prod.ext ?_ ?_
    · simp [ι₁, ι₂, Prod.fst_sum]
    · funext m
      simp [ι₁, ι₂, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  refine (h1.add (convergesInMean_sum h2)).congr (fun n => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => ?_) <;>
  · simp only [key _ (fun i => spinorDeriv he u x _ _ _ i), map_add, map_sum, Pi.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']

/-- The density of the Weitzenböck formula is integrable and its integral is continuous. -/
theorem tendsto_integral_weitzenbockDensity
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hw2 : ConvergesInMean 2 (frameVolume e) v w) (hw4 : ConvergesInMean 4 (frameVolume e) v w)
    (hd : ∀ i, ConvergesInMean 2 (frameVolume e) (dv i) (dw i)) :
    Integrable (fun x => weitzenbockDensity he u x (w x, fun i => dw i x)) (frameVolume e) ∧
      Tendsto (fun n => ∫ x, weitzenbockDensity he u x (v n x, fun i => dv i n x) ∂frameVolume e)
        atTop (𝓝 (∫ x, weitzenbockDensity he u x (w x, fun i => dw i x) ∂frameVolume e)) := by
  have hV := fun i => convergesInMean_spinorDeriv hdir hw2 hw4 hd i
  have hD := convergesInMean_sum fun i => (hV i).clm
    (ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (Pi.single i 1)))
  have hF := fun k : Fin 3 => convergesInMean_curvature hdir hw2 hd (k + 1) (k + 2)
  have hβ := fun k => convergesInMean_cliffordCLM hdir hw4 k
  have hR := fun k => convergesInMean_spinorRemainder hdir hw2 hw4 hd k
  have hψ := hw2.clm (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
  obtain ⟨iD, iD', tD⟩ := hD.tendsto_integral_inner hD
  choose iV iV' tV using fun i => (hV i).tendsto_integral_inner (hV i)
  choose iF iF' tF using fun k => (hβ k).tendsto_integral_inner (hF k)
  choose iR iR' tR using fun k => hψ.tendsto_integral_inner (hR k)
  have hsum : ∀ (J : M → (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) (x : M),
      weitzenbockDensity he u x (J x) =
      ⟪∑ i, imQ (Pi.single i 1) * spinorDeriv he u x (J x).1.2 (J x).1.1
          (fun j => ((J x).2 j).1) i,
        ∑ i, imQ (Pi.single i 1) * spinorDeriv he u x (J x).1.2 (J x).1.1
          (fun j => ((J x).2 j).1) i⟫
      - (∑ i, ⟪spinorDeriv he u x (J x).1.2 (J x).1.1 (fun j => ((J x).2 j).1) i,
          spinorDeriv he u x (J x).1.2 (J x).1.1 (fun j => ((J x).2 j).1) i⟫)
      + (1 / 2) * (∑ k : Fin 3, ⟪cliffordCLM k (J x).1.1 ((J x).1.1 * imQ (direction he u x)),
          curvature he u x (J x).1.2 (fun j => ((J x).2 j).2) (k + 1) (k + 2)⟫)
      - ∑ k, ⟪(J x).1.1, spinorRemainder he u k x ((J x).1.1,
          fun i => spinorDeriv he u x (J x).1.2 (J x).1.1 (fun j => ((J x).2 j).1) i)⟫ := by
    intro J x
    simp only [weitzenbockDensity, dirac_eq_sum, clifford, real_inner_self_eq_norm_sq,
      RCLike.inner_apply, conj_trivial]
  refine ⟨(((iD.sub (integrable_finsetSum Finset.univ fun i _ => iV i)).add
    ((integrable_finsetSum Finset.univ fun k _ => iF k).const_mul (1 / 2))).sub
      (integrable_finsetSum Finset.univ fun k _ => iR k)).congr (ae_of_all _ fun x => ?_), ?_⟩
  · simp only [hsum (fun x => (w x, fun i => dw i x)), Pi.add_apply, Pi.sub_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.mul_apply']
  have hint : ∀ {D : M → ℝ} {A B C : Fin 3 → M → ℝ}, Integrable D (frameVolume e) →
      (∀ i, Integrable (A i) (frameVolume e)) → (∀ i, Integrable (B i) (frameVolume e)) →
      (∀ i, Integrable (C i) (frameVolume e)) →
      ∫ x, (D x - (∑ i, A i x) + 1 / 2 * (∑ k, B k x) - ∑ k, C k x) ∂frameVolume e =
        (∫ x, D x ∂frameVolume e) - (∑ i, ∫ x, A i x ∂frameVolume e)
          + 1 / 2 * (∑ k, ∫ x, B k x ∂frameVolume e) - ∑ k, ∫ x, C k x ∂frameVolume e := by
    intro D A B C hD hA hB hC
    have sA := integrable_finsetSum Finset.univ fun i _ => hA i
    have sB := (integrable_finsetSum Finset.univ fun i _ => hB i).const_mul (1 / 2 : ℝ)
    have sC := integrable_finsetSum Finset.univ fun i _ => hC i
    have sD : Integrable (fun x => D x - ∑ i, A i x) (frameVolume e) := hD.sub sA
    rw [integral_sub (sD.fun_add sB) sC, integral_add sD sB,
      integral_sub hD sA, integral_const_mul, integral_finsetSum _ fun i _ => hA i,
      integral_finsetSum _ fun i _ => hB i, integral_finsetSum _ fun i _ => hC i]
  have hlim := ((tD.sub (tendsto_finsetSum Finset.univ fun i _ => tV i)).add
    ((tendsto_finsetSum Finset.univ fun k _ => tF k).const_mul (1 / 2 : ℝ))).sub
    (tendsto_finsetSum Finset.univ fun k _ => tR k)
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.mul_apply'] at iD iD' iR iR' hlim
  rw [integral_congr_ae (ae_of_all _ (hsum (fun x => (w x, fun i => dw i x)))),
    hint iD iV iF iR]
  refine hlim.congr fun n => ?_
  rw [integral_congr_ae (ae_of_all _ (hsum (fun x => (v n x, fun i => dv i n x)))),
    hint (iD' n) (fun i => iV' i n) (fun i => iF' i n) fun i => iR' i n]

variable [T2Space M]

/-- Configurations are limits of smooth ones, in `L²` with the derivatives and in `L⁴`. -/
theorem exists_seq_contMDiff_configuration (hE : finrank ℝ E = 3) (c : Configuration he) :
    ∃ v : ℕ → M → ℍ[ℝ] × (Fin 3 → ℝ), (∀ n, ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ (v n)) ∧
      ConvergesInMean 2 (frameVolume e) v (fun x => (c.1 x).1) ∧
      ConvergesInMean 4 (frameVolume e) v (fun x => (c.1 x).1) ∧
      ∀ i, ConvergesInMean 2 (frameVolume e) (fun n => frameDeriv e i (v n))
        fun x => (c.1 x).2 i := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hJ := Lp.memLp c.1
  have hf : MemLp (fun x => (c.1 x).1) 2 (frameVolume e) :=
    (ContinuousLinearMap.fst ℝ (ℍ[ℝ] × (Fin 3 → ℝ))
      (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))).comp_memLp' hJ
  have hg : ∀ i, MemLp (fun x => (c.1 x).2 i) 2 (frameVolume e) := fun i =>
    ((ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℍ[ℝ] × (Fin 3 → ℝ)) i).comp
      (ContinuousLinearMap.snd ℝ (ℍ[ℝ] × (Fin 3 → ℝ))
        (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)))).comp_memLp' hJ
  obtain ⟨v, hv, hv2, hdv⟩ := SobolevEmbedding.exists_seq_contMDiff_tendsto he hf hg c.2
  have hvp : ∀ (p : ENNReal) n, MemLp (v n) p (frameVolume e) := fun p n =>
    (hv n).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdvp : ∀ i n, MemLp (frameDeriv e i (v n)) 2 (frameVolume e) := fun i n =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i)
      (hv n)).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : ConvergesInMean 2 (frameVolume e) v fun x => (c.1 x).1 := ⟨hvp 2, hf, hv2⟩
  have hd : ∀ i, ConvergesInMean 2 (frameVolume e) (fun n => frameDeriv e i (v n))
      fun x => (c.1 x).2 i := fun i => ⟨hdvp i, hg i, hdv i⟩
  obtain ⟨C, hC⟩ := SobolevEmbedding.exists_eLpNorm_le_sobolev (V := ℍ[ℝ] × (Fin 3 → ℝ)) hE he
    (p := 4) (by norm_num)
  refine ⟨v, hv, h2, ⟨hvp 4, (hC _ _ hf hg c.2).1, ?_⟩, hd⟩
  refine SobolevEmbedding.tendsto_zero_of_le_mul (C := C) (fun n => ?_)
    (b := fun n => eLpNorm (v n - fun x => (c.1 x).1) 2 (frameVolume e)
      + ∑ i, eLpNorm (frameDeriv e i (v n) - fun x => (c.1 x).2 i) 2 (frameVolume e))
    (by simpa using hv2.add (tendsto_finsetSum Finset.univ fun i _ => hdv i))
  refine (hC (v n - fun x => (c.1 x).1) (fun i => frameDeriv e i (v n) - fun x => (c.1 x).2 i)
    ((hvp 2 n).sub hf) (fun i => (hdvp i n).sub (hg i)) fun i => ?_).2
  exact ((isWeakFrameDeriv_frameDeriv he i ((hv n).of_le (by simp))).add
    ((c.2 i).const_smul (-1))).congr
    (ae_of_all _ fun x => by simp [sub_eq_add_neg])
    (ae_of_all _ fun x => by simp [sub_eq_add_neg])

/-- **The integrated Weitzenböck formula for a configuration of class `L²_1`.** -/
theorem integral_weitzenbockDensity (hE : finrank ℝ E = 3)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    (c : Configuration he) :
    Integrable (fun x => weitzenbockDensity he u x (c.1 x)) (frameVolume e) ∧
      ∫ x, weitzenbockDensity he u x (c.1 x) ∂frameVolume e = 0 := by
  obtain ⟨v, hv, h2, h4, hd⟩ := exists_seq_contMDiff_configuration hE c
  obtain ⟨hi, ht⟩ := tendsto_integral_weitzenbockDensity hdir h2 h4 hd
  refine ⟨hi, ?_⟩
  simp only [integral_weitzenbockDensity_of_contMDiff hdir hn (hv _)] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end SeibergWitten
