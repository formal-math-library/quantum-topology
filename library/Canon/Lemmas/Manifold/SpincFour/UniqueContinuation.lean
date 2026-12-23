/-
Unique continuation for spinors on a four-manifold with a spin-c structure.
-/
import Canon.Lemmas.Analysis.DiracUniqueContinuation.Manifold
import Canon.Lemmas.Manifold.SpincFour.CliffordInChart
import Canon.Manifold.SpincFour.Dirac

/-!
# Unique continuation for spinors

On a connected four-manifold with a spin-c structure, a smooth spinor whose Clifford contracted
derivative is locally bounded by a multiple of the spinor vanishes identically once it vanishes
near one point.  The hypothesis holds for the solutions of any equation `D_A ψ = B ψ` with locally
bounded connection forms and `B`; for negative spinors the contraction is with the adjoints.

## Main results

* `Manifold.SpincStructureFour.plus_eq_zero_of_eventually_eq_zero`
* `Manifold.SpincStructureFour.minus_eq_zero_of_eventually_eq_zero`
-/

open Bundle Matrix Module Set Filter Metric
open scoped Manifold ContDiff Matrix Topology

noncomputable section

namespace Manifold

open DiracUniqueContinuation

variable {n k : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- **Unique continuation for Clifford contracted derivatives.**  Let a condition `Z` be, around
every point, the vanishing of a field `ψ` which in some frame satisfies
`‖∑ cl (b i) dψ (b i)‖ ≤ C ‖ψ‖`; if `Z` holds near one point of a connected manifold, it holds
everywhere. -/
theorem forall_of_eventually_of_clifford [PreconnectedSpace M] {Z : M → Prop}
    (hloc : ∀ p : M, ∃ (W : Set M)
      (cl : (x : M) → TangentSpace (𝓡 n) x →ₗ[ℝ] Matrix (Fin k) (Fin k) ℂ)
      (ψ : M → Fin k → ℂ) (C : ℝ), IsOpen W ∧ p ∈ W ∧
      (∀ a b, ContMDiffOn (𝓡 n).tangent 𝓘(ℝ, ℂ) ∞
        (fun q : TangentBundle (𝓡 n) M => cl q.proj q.2 a b) (TotalSpace.proj ⁻¹' W)) ∧
      (∀ x ∈ W, ∀ v, (cl x v)ᴴ * cl x v = (g.inner x v v : ℂ) • 1) ∧
      ContMDiffOn (𝓡 n) 𝓘(ℝ, Fin k → ℂ) ∞ ψ W ∧
      (∀ x ∈ W, ∃ b : Basis (Fin n) ℝ (TangentSpace (𝓡 n) x),
        (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) ∧
          ‖∑ i, cl x (b i) *ᵥ
            (show Fin k → ℂ from mfderiv (𝓡 n) 𝓘(ℝ, Fin k → ℂ) ψ x (b i))‖ ≤ C * ‖ψ x‖) ∧
      ∀ x ∈ W, (ψ x = 0 ↔ Z x))
    {x₀ : M} (h0 : ∀ᶠ x in 𝓝 x₀, Z x) : ∀ x, Z x := by
  refine eventually_of_preconnected (V := EuclideanSpace ℂ (Fin k))
    (e := fun m : Fin n => EuclideanSpace.single m (1 : ℝ)) ?_ (fun p => ?_) h0
  · rw [← (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.span_eq]
    congr 2
    funext m
    simp
  obtain ⟨W, cl, ψ, C, hW, hpW, hcl, hsq, hψ, hle, hZ⟩ := hloc p
  set φ := chartAt (EuclideanSpace ℝ (Fin n)) p
  have hφ : φ ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ p
  have hpt : φ p ∈ φ.target := φ.map_source (mem_chart_source _ p)
  have hN : φ.target ∩ φ.symm ⁻¹' W ∈ 𝓝 (φ p) := by
    refine inter_mem (φ.open_target.mem_nhds hpt)
      ((φ.continuousAt_symm hpt).preimage_mem_nhds ?_)
    rw [φ.left_inv (mem_chart_source _ p)]
    exact hW.mem_nhds hpW
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_ball.mem_iff.1 hN
  set u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Fin k) :=
    fun y => WithLp.toLp 2 (ψ (φ.symm y)) with hu
  have hψc : ContDiffOn ℝ ∞ (fun y => ψ (φ.symm y)) (ball (φ p) r) :=
    contMDiffOn_iff_contDiffOn.1 <| hψ.comp
      ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hφ)).mono
        fun y hy => (hsub hy).1) fun y hy => (hsub hy).2
  obtain ⟨L, hL⟩ : ∃ L : (Fin k → ℂ) ≃L[ℝ] EuclideanSpace ℂ (Fin k),
      ∀ z, L z = WithLp.toLp 2 z :=
    ⟨(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℂ)).symm, fun z => rfl⟩
  refine ⟨r, hr, chartClifford g φ cl, u,
    fun _ => ‖(L : (Fin k → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin k))‖ * (|C| *
      ‖(L.symm : EuclideanSpace ℂ (Fin k) →L[ℝ] (Fin k → ℂ))‖), fun y hy => (hsub hy).1,
    (isDiracType_chartClifford hφ hcl hsq).mono hsub, ?_, continuousOn_const, fun y hy => ?_,
    fun y hy => ?_⟩
  · exact (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℂ)).symm.contDiff).comp_contDiffOn
      hψc).of_le (WithTop.coe_le_coe.2 le_top)
  · obtain ⟨b, hb, hbound⟩ := hle _ (hsub hy).2
    rw [hu, sum_chartClifford_dirDeriv hφ (hsub hy).1 cl
      ((hψ.contMDiffAt (hW.mem_nhds (hsub hy).2)).mdifferentiableAt (by simp)) b hb, ← hL]
    refine ((L : (Fin k → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin k)).le_opNorm _).trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hbound.trans ?_) (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    calc ‖ψ (φ.symm y)‖ = ‖L.symm (u y)‖ := by simp only [hu, ← hL, L.symm_apply_apply]
      _ ≤ _ := ContinuousLinearMap.le_opNorm
          (L.symm : EuclideanSpace ℂ (Fin k) →L[ℝ] (Fin k → ℂ)) _
  · simp only [hu, ← hL, EmbeddingLike.map_eq_zero_iff, hZ _ (hsub hy).2]

namespace SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o)

/-- An injective matrix sends only zero to zero. -/
theorem mulVec_eq_zero_iff_of_mem_unitary {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ unitaryGroup (Fin 2) ℂ) {v : Fin 2 → ℂ} : A *ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, mulVec_zero]⟩
  rw [← one_mulVec v, ← mem_unitaryGroup_iff'.1 hA, ← mulVec_mulVec, h, mulVec_zero]

/-- The adjoint of Clifford multiplication scales norms in the same way. -/
theorem clifford_mul_conjTranspose (i : S.Index) {x : M} (hx : x ∈ S.baseSet i)
    (v : TangentSpace (𝓡 4) x) :
    S.clifford i x v * (S.clifford i x v)ᴴ = (g.inner x v v : ℂ) • 1 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hc : (g.inner x v v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (g.pos x v hv).ne'
  have h1 : ((g.inner x v v : ℂ)⁻¹ • (S.clifford i x v)ᴴ) * S.clifford i x v = 1 := by
    rw [smul_mul_assoc, S.conjTranspose_clifford_mul i x hx v, smul_smul, inv_mul_cancel₀ hc,
      one_smul]
  have h2 := mul_eq_one_comm.1 h1
  rw [mul_smul_comm] at h2
  rw [← h2, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- **Unique continuation for positive spinors**: if in the frame chosen at each point the
Clifford contraction of the derivative of a smooth positive spinor is bounded near that point by a
multiple of the spinor, and the spinor vanishes near one point of a connected manifold, then it
vanishes. -/
theorem plus_eq_zero_of_eventually_eq_zero [PreconnectedSpace M] (ψ : S.plusSections)
    (hle : ∀ p : M, ∃ C : ℝ, ∀ᶠ x in 𝓝 p,
      ∃ b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x),
        (∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) ∧
          ‖∑ k, S.clifford (S.indexAt p) x (b k) *ᵥ (show Fin 2 → ℂ from
            mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (S.plusCoord (S.indexAt p) ψ.1) x (b k))‖ ≤
            C * ‖S.plusCoord (S.indexAt p) ψ.1 x‖)
    {x₀ : M} (h0 : ∀ᶠ x in 𝓝 x₀, ψ.1 x = 0) : ψ = 0 := by
  refine Subtype.ext (funext fun x => forall_of_eventually_of_clifford (g := g) (k := 2)
    (Z := fun x => ψ.1 x = 0) (fun p => ?_) h0 x)
  obtain ⟨C, hC⟩ := hle p
  obtain ⟨W, hWC, hW, hpW⟩ := eventually_nhds_iff.1 hC
  refine ⟨W ∩ S.baseSet (S.indexAt p), S.clifford (S.indexAt p),
    S.plusCoord (S.indexAt p) ψ.1, C, hW.inter (S.isOpen_baseSet _),
    ⟨hpW, S.mem_baseSet_at p⟩,
    fun a b => (S.contMDiffOn_clifford _ a b).mono (preimage_mono inter_subset_right),
    fun x hx => S.conjTranspose_clifford_mul _ x hx.2, (ψ.2 _).mono inter_subset_right,
    fun x hx => hWC x hx.1, fun x hx => ?_⟩
  exact mulVec_eq_zero_iff_of_mem_unitary
    (S.coordPlus_mem_unitaryGroup _ _ x ⟨hx.2, S.mem_baseSet_at x⟩)

/-- **Unique continuation for negative spinors**, with the adjoint Clifford contraction. -/
theorem minus_eq_zero_of_eventually_eq_zero [PreconnectedSpace M] (φ : S.minusSections)
    (hle : ∀ p : M, ∃ C : ℝ, ∀ᶠ x in 𝓝 p,
      ∃ b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x),
        (∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) ∧
          ‖∑ k, (S.clifford (S.indexAt p) x (b k))ᴴ *ᵥ (show Fin 2 → ℂ from
            mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (S.minusCoord (S.indexAt p) φ.1) x (b k))‖ ≤
            C * ‖S.minusCoord (S.indexAt p) φ.1 x‖)
    {x₀ : M} (h0 : ∀ᶠ x in 𝓝 x₀, φ.1 x = 0) : φ = 0 := by
  refine Subtype.ext (funext fun x => forall_of_eventually_of_clifford (g := g) (k := 2)
    (Z := fun x => φ.1 x = 0) (fun p => ?_) h0 x)
  obtain ⟨C, hC⟩ := hle p
  obtain ⟨W, hWC, hW, hpW⟩ := eventually_nhds_iff.1 hC
  let cl : (x : M) → TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ := fun x =>
    { toFun := fun v => (S.clifford (S.indexAt p) x v)ᴴ
      map_add' := fun v w => by simp [conjTranspose_add]
      map_smul' := fun c v => by
        ext a b
        simp }
  refine ⟨W ∩ S.baseSet (S.indexAt p), cl, S.minusCoord (S.indexAt p) φ.1, C,
    hW.inter (S.isOpen_baseSet _), ⟨hpW, S.mem_baseSet_at p⟩,
    fun a b => Complex.conjCLE.contDiff.contMDiff.comp_contMDiffOn
      ((S.contMDiffOn_clifford _ b a).mono (preimage_mono inter_subset_right)),
    fun x hx v => ?_, (φ.2 _).mono inter_subset_right, fun x hx => hWC x hx.1, fun x hx => ?_⟩
  · change (S.clifford (S.indexAt p) x v)ᴴᴴ * (S.clifford (S.indexAt p) x v)ᴴ = _
    rw [conjTranspose_conjTranspose, S.clifford_mul_conjTranspose _ hx.2]
  · exact mulVec_eq_zero_iff_of_mem_unitary
      (S.coordMinus_mem_unitaryGroup _ _ x ⟨hx.2, S.mem_baseSet_at x⟩)

/-- **Unique continuation for solutions of Dirac equations**: if near every point, in the frame
chosen there, `‖D_A ψ‖ ≤ C ‖ψ‖` and the matrices of a spin connection are bounded on an
orthonormal basis, a positive spinor `ψ` vanishing near one point of a connected manifold
vanishes. -/
theorem DeterminantConnection.IsDiracOperator.eq_zero_of_eventually_eq_zero
    [PreconnectedSpace M] {A : DeterminantConnection S}
    {D : S.plusSections →ₗ[ℂ] S.minusSections} (hD : A.IsDiracOperator D) (ψ : S.plusSections)
    (hle : ∀ p : M, ∃ C : ℝ, ∀ᶠ x in 𝓝 p,
      ‖S.minusCoord (S.indexAt p) (D ψ).1 x‖ ≤ C * ‖S.plusCoord (S.indexAt p) ψ.1 x‖)
    (hconn : ∀ p : M, ∃ C : ℝ, ∀ᶠ x in 𝓝 p, ∃ ωp ωm,
      ∃ b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x),
        A.IsSpinConnectionAt (S.indexAt p) x ωp ωm ∧
        (∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) ∧
          ∀ (k : Fin 4) (v : Fin 2 → ℂ),
            ‖S.clifford (S.indexAt p) x (b k) *ᵥ (ωp (b k) *ᵥ v)‖ ≤ C * ‖v‖)
    {x₀ : M} (h0 : ∀ᶠ x in 𝓝 x₀, ψ.1 x = 0) : ψ = 0 := by
  refine S.plus_eq_zero_of_eventually_eq_zero ψ (fun p => ?_) h0
  obtain ⟨C₁, h1⟩ := hle p
  obtain ⟨C₂, h2⟩ := hconn p
  refine ⟨C₁ + 4 * C₂, ?_⟩
  filter_upwards [h1, h2, (S.isOpen_baseSet _).mem_nhds (S.mem_baseSet_at p)] with x hx1 hx2 hxi
  obtain ⟨ωp, ωm, b, hω, hb, hbound⟩ := hx2
  refine ⟨b, hb, ?_⟩
  set v := S.plusCoord (S.indexAt p) ψ.1 x
  set d : Fin 4 → Fin 2 → ℂ := fun k => show Fin 2 → ℂ from
    mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (S.plusCoord (S.indexAt p) ψ.1) x (b k)
  have heq : S.minusCoord (S.indexAt p) (D ψ).1 x =
      ∑ k, S.clifford (S.indexAt p) x (b k) *ᵥ (d k + ωp (b k) *ᵥ v) :=
    hD ψ (S.indexAt p) x hxi ωp ωm hω b hb
  simp only [mulVec_add, Finset.sum_add_distrib] at heq
  change ‖∑ k, S.clifford (S.indexAt p) x (b k) *ᵥ d k‖ ≤ _
  rw [eq_sub_of_add_eq heq.symm]
  refine (norm_sub_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add hx1 ((norm_sum_le _ _).trans ?_)
  calc ∑ k, ‖S.clifford (S.indexAt p) x (b k) *ᵥ (ωp (b k) *ᵥ v)‖
      ≤ ∑ _k : Fin 4, C₂ * ‖v‖ := Finset.sum_le_sum fun k _ => hbound k v
    _ = _ := by simp; ring

end SpincStructureFour

end Manifold
