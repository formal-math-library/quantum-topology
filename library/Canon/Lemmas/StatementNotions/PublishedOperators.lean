/-
The published formula for Hitchin's connection in terms of the Chern form of the line bundle.
-/
import Canon.Lemmas.FurtherNotions.HitchinFormula.Exists
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.RicciUnique
import Canon.Lemmas.FurtherNotions.HitchinOperator.FormulaOperator
import Canon.Lemmas.FurtherProofs.HitchinFlatness.SmoothStructure
import Canon.Lemmas.StatementNotions.CovariantConstant
import Canon.Lemmas.StatementNotions.PrequantumOperator

/-!
# The operators of the published formula for Hitchin's connection

The published formula uses the curvature form `ω` of the line bundle, and the library's notions of
Hitchin's tensor and its decompositions use the Chern form `ω / 2π`, contracted in the other slot.
The translation shows that the formula defines operators and determines them on smooth sections.

## Main results

* `StatementNotions.publishedFormulaValue_div`: the value in terms of the formula that gives a
  connection.
* `StatementNotions.exists_hasPublishedFormula`: the operators exist for potentials that are
  differentiable along paths.
* `StatementNotions.eq_of_hasPublishedFormula`: the formula determines them in genus two.
-/

open FurtherTheory.Faithful FlatConnection FurtherNotions.HitchinFormula FurtherNotions.HitchinOperator
open QuantumRep.SUn Disproofs FurtherProofs.HitchinFlatness
open scoped Manifold ContDiff MatrixGroups Real Topology

noncomputable section

namespace StatementNotions

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

/-- The smooth sections of the powers of the line bundle are those of the library. -/
theorem isSmoothSection_iff {k : ℕ+} {s : IrrTotal Q → ℂ} : letI := Q.charted
    (prequantumCircleBundle Q).IsSmoothSection k s ↔ s ∈ Q.smoothSections k := by
  let := Q.charted
  exact and_congr_right fun _ => ⟨fun h c p q hq => (congrArg (fun q => s q * (c : ℂ) ^ (k : ℕ))
    (Subtype.ext hq.symm)).trans (h c p), fun h c p => h c p _ rfl⟩

/-- The covectors of the curvature form in terms of those of the Chern form. -/
theorem complexCovector_prequantumForm (m : irreducibleModuli g n d)
    (Y : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    complexCovector (prequantumForm Q m) Y = (2 * π : ℂ) • Q.formCovector m Y := by
  ext X
  change ((2 * π * Q.form m X Y : ℝ) : ℂ) = (2 * π : ℂ) * (Q.form m X Y : ℂ)
  push_cast
  ring

/-- The curvature form is alternating. -/
theorem prequantumForm_swap (m : irreducibleModuli g n d)
    (v w : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    prequantumForm Q m v w = -prequantumForm Q m w v :=
  (congrArg (2 * π * ·) (form_swap m v w)).trans (mul_neg _ _)

/-- The tensor of the published formula is `-1/2π` times Hitchin's. -/
theorem isContractedBivector_prequantumForm_iff {m : irreducibleModuli g n d}
    {J J' : EuclideanSpace ℝ (Fin (moduliDim g n)) → EuclideanSpace ℝ (Fin (moduliDim g n))}
    {G : LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ)} :
    IsContractedBivector J J' (complexCovector (prequantumForm Q m).flip) G ↔
      IsContractedBivector J J' (Q.formCovector m) (-(2 * π : ℂ) • G) := by
  have hπ : (-(2 * π) : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h1 : ∀ α Y, (-(2 * π : ℂ) • G) α (Q.formCovector m Y) =
      G α (complexCovector (prequantumForm Q m).flip Y) := fun α Y => by
    rw [complexCovector_flip (prequantumForm_swap m), complexCovector_prequantumForm, map_neg,
      map_smul]
    exact neg_mul _ _
  exact ⟨fun h => ⟨fun α β => congrArg (_ * ·) (h.symm α β),
      fun α β hα => (congrArg (_ * ·) (h.vanish α β hα)).trans (mul_zero _),
      fun α Y => (h1 α Y).trans (h.contract α Y)⟩,
    fun h => ⟨fun α β => mul_left_cancel₀ hπ (h.symm α β),
      fun α β hα => (mul_eq_zero.1 (h.vanish α β hα)).resolve_left hπ,
      fun α Y => (h1 α Y).symm.trans (h.contract α Y)⟩⟩

/-- The decompositions of the tensor in the published formula are those of Hitchin's tensor. -/
theorem isHamiltonianDecomposition_iff {p : IrrTotal Q} {N : ℕ}
    {G : irreducibleModuli g n d →
      LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ)}
    {a : Fin N → Fin N → irreducibleModuli g n d → ℂ} {H : Fin N → irreducibleModuli g n d → ℝ}
    {W : Fin N → IrrTotal Q → EuclideanSpace ℝ (Fin (moduliDim g n + 1))} :
    letI := Q.charted
    (prequantumCircleBundle Q).IsHamiltonianDecomposition G p
      (fun i j m => a i j m / -(2 * π)) (fun i m => 2 * π * H i m) W ↔
        IsHamiltonianDecomposition Q (fun m => -(2 * π : ℂ) • G m) p a H W := by
  let := Q.charted
  have hπ : (-(2 * π) : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hπ' := Real.two_pi_pos.ne'
  have hs : ∀ {f : irreducibleModuli g n d → ℝ} {z : ℝ}, z ≠ 0 →
      (Q.IsSmoothFunction (fun m => z * f m) ↔ Q.IsSmoothFunction f) := fun {f z} hz =>
    ⟨fun h => ((contMDiff_const (c := z⁻¹)).mul h).congr fun m =>
      (inv_mul_cancel_left₀ hz _).symm, fun h => contMDiff_const.mul h⟩
  have hd : (∀ i, Q.IsSmoothFunction (H i)) → ∀ i m Y,
      Q.dFunction (fun m => 2 * π * H i m) m Y = 2 * π * Q.dFunction (H i) m Y :=
    fun h i m Y => congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ => L Y)
      (((h i).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul (2 * π)).mfderiv
  have ha : ∀ i j, ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ (fun m => a i j m / -(2 * π)) ↔
      Q.IsSmoothFunction (fun m => (a i j m).re) ∧ Q.IsSmoothFunction fun m => (a i j m).im :=
    fun i j => by
      refine ⟨fun h => ?_, fun h => (contMDiff_complex_mul (contMDiff_of_re_im h)
        contMDiff_const).congr fun m => div_eq_mul_inv _ _⟩
      have h1 : ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ (a i j) :=
        (contMDiff_complex_mul h (contMDiff_const (c := -(2 * π : ℂ)))).congr fun m =>
          (div_mul_cancel₀ _ hπ).symm
      exact ⟨Complex.reCLM.contDiff.comp_contMDiff h1, Complex.imCLM.contDiff.comp_contMDiff h1⟩
  have hG : ∀ m (X : Fin N → EuclideanSpace ℝ (Fin (moduliDim g n))),
      IsBivectorDecomposition (-(2 * π : ℂ) • G m) (Q.formCovector m) (Q.form m)
        (fun i j => a i j m) X ↔
      IsBivectorDecomposition (G m) (complexCovector (prequantumForm Q m))
        (fun X Y => prequantumForm Q m X Y) (fun i j => a i j m / -(2 * π)) X := by
    refine fun m X => forall₂_congr fun α Z => ?_
    have h1 : (-(2 * π : ℂ) • G m) α (Q.formCovector m Z) =
        -G m α (complexCovector (prequantumForm Q m) Z) := by
      rw [complexCovector_prequantumForm, map_smul, ← neg_smul]
      rfl
    have h2 : ∀ i j, a i j m / -(2 * π) * α (X i) * (prequantumForm Q m (X j) Z : ℂ) =
        -(a i j m * α (X i) * (Q.form m (X j) Z : ℂ)) := fun i j => by
      have h3 : prequantumForm Q m (X j) Z = 2 * π * Q.form m (X j) Z := rfl
      rw [h3]
      push_cast
      field_simp
    simp only [h1, h2, Finset.sum_neg_distrib, neg_eq_iff_eq_neg]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h5 := fun i => (hs hπ').1 (h2 i)
    refine ⟨fun i j => (ha i j).1 (h1 i j), h5, h3.mono fun q hq i Y => ?_,
      h4.mono fun q hq => (hG _ _).2 hq⟩
    exact mul_left_cancel₀ hπ' ((DFunLike.congr_fun (hq i) Y).trans (hd h5 i _ Y))
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i j => (ha i j).2 (h1 i j), fun i => (hs hπ').2 (h2 i), h3.mono fun q hq i => ?_,
      h4.mono fun q hq => (hG _ _).1 hq⟩
    exact ContinuousLinearMap.ext fun Y =>
      (congrArg (2 * π * ·) (hq i Y)).trans (hd h2 i _ Y).symm

/-- The published value for the curvature form, in terms of the formula that gives a connection: its
factor is two, the sign of the potential is the opposite one, and the function is `-1/4` times the
other. -/
theorem publishedFormulaValue_div {X V : Type*} {D : (X → ℂ) → X → V → ℂ}
    (hD : ∀ (z : ℂ) f p v, D (fun q => z * f q) p v = z * D f p v) (k l : ℕ) {N : ℕ}
    (a : Fin N → Fin N → X → ℂ) (W : Fin N → X → V) (dF : Fin N → ℂ) (f : ℂ) (s : X → ℂ) (p : X) :
    publishedFormulaValue D k l (fun i j q => a i j q / -(2 * π)) W dF f s p =
      2 * hitchinFormulaValue D k l a W (-dF) (-f / 4) s p := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : ∀ i j, D (fun q => a i j q / -(2 * π) * D s q (W j q)) p (W i p) =
      (-(2 * π) : ℂ)⁻¹ * D (fun q => a i j q * D s q (W j q)) p (W i p) := fun i j => by
    simp only [← hD, div_eq_inv_mul, mul_assoc]
  have h2 : ∀ i j, a i j p / -(2 * π) * dF j * D s p (W i p) =
      (2 * π : ℂ)⁻¹ * (a i j p * (-dF) j * D s p (W i p)) := fun i j => by
    simp only [Pi.neg_apply, div_neg]
    ring
  simp only [publishedFormulaValue, hitchinFormulaValue, hitchinCombination, h1, h2,
    ← Finset.mul_sum]
  by_cases h : (k : ℂ) + l = 0
  · simp [h]
  field_simp
  ring

/-- **The operators of the published formula exist** for Ricci potentials that are differentiable
along paths. -/
theorem exists_hasPublishedFormula {N : ℕ} (C : TeichmullerCoordinates g N) (k : ℕ+)
    {F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ}
    (hF : letI := Q.charted
      letI := Q.isManifold
      letI : MeasurableSpace (irreducibleModuli g n d) := borel _
      haveI : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
      ArePublishedPotentials (I := 𝓡 (moduliDim g n)) (prequantumForm Q) (ricciConstant n d)
        (fun σ : {h // IsTeichmullerPoint h} => Q.J σ.1 σ.2) fun σ => F σ.1)
    {D : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      irreducibleModuli g n d → ℝ}
    (hD : ∀ c, IsSmoothMarkingCurve c → ∀ t m,
      HasDerivAt (fun τ => F (c τ) m) (D (c t) (markingVelocity c t) m) t) :
    ∃ u, HasPublishedFormula Q k u := by
  let := Q.charted
  let := Q.isManifold
  let : MeasurableSpace (irreducibleModuli g n d) := borel _
  have : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
  have hπ : (-(2 * π) : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hu : ∀ h V, ∃ T : (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ),
      ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, c t = h → markingVelocity c t = V →
        ∃ G : irreducibleModuli g n d →
          LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ),
        (∀ m, IsContractedBivector (Q.complexStructure (c t) (hc.1 t) m)
          (Q.complexStructureVariation c hc t m) (complexCovector (prequantumForm Q m).flip)
          (G m)) ∧
        ∀ s ∈ Q.smoothSections k, ∀ (p : IrrTotal Q) (N : ℕ)
          (a : Fin N → Fin N → irreducibleModuli g n d → ℂ)
          (H : Fin N → irreducibleModuli g n d → ℝ)
          (W : Fin N → IrrTotal Q → EuclideanSpace ℝ (Fin (moduliDim g n + 1))),
          IsHamiltonianDecomposition Q (fun m => -(2 * π : ℂ) • G m) p a H W →
            T s p = publishedFormulaValue (Q.cov k) k (ricciConstant n d)
              (fun i j q => a i j (Q.projIrr q) / -(2 * π)) W
              (fun j => (Q.dFunction (F h) (Q.projIrr p) (Q.dproj p (W j p)) : ℂ))
              (D h V (Q.projIrr p) : ℝ) s p := fun h V => by
    by_cases hV : ∃ c, IsSmoothMarkingCurve c ∧ ∃ t : ℝ, c t = h ∧ markingVelocity c t = V
    · obtain ⟨c₀, hc₀, t₀, rfl, rfl⟩ := hV
      obtain ⟨G, hG⟩ := exists_isHitchinTensor Q hc₀ t₀
      obtain ⟨T, hT⟩ := exists_formulaOperator Q G k (ricciConstant n d)
        (fun m => -F (c₀ t₀) m) fun m => -(D (c₀ t₀) (markingVelocity c₀ t₀) m : ℂ) / 4
      have hG' : ∀ m, -(2 * π : ℂ) • (-(2 * π) : ℂ)⁻¹ • G m = G m := fun m =>
        smul_inv_smul₀ hπ _
      refine ⟨(2 : ℂ) • T, fun c hc t hh hv => ⟨fun m => (-(2 * π) : ℂ)⁻¹ • G m, fun m => ?_,
        fun s hs p N a H W hd => ?_⟩⟩
      · have h3 : Q.complexStructure (c t) (hc.1 t) = Q.complexStructure (c₀ t₀) (hc₀.1 t₀) := by
          congr 1
        rw [h3, complexStructureVariation_congr (Q := Q) C hc hc₀ hh hv,
          isContractedBivector_prequantumForm_iff, hG']
        exact hG m
      · simp only [hG'] at hd
        have h1 : ∀ X, Q.dFunction (fun m => -F (c₀ t₀) m) (Q.projIrr p) X =
            -Q.dFunction (F (c₀ t₀)) (Q.projIrr p) X := fun X =>
          congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ => L X) mfderiv_neg
        rw [publishedFormulaValue_div cov_const_mul, LinearMap.smul_apply, Pi.smul_apply,
          hT s hs p N a H W hd, smul_eq_mul]
        simp only [h1, Complex.ofReal_neg]
        rfl
    · exact ⟨0, fun c hc t hh hv => absurd ⟨c, hc, t, hh, hv⟩ hV⟩
  choose u hu using hu
  refine ⟨u, F, fun c hc t => ⟨hF, ?_⟩⟩
  obtain ⟨G, hG, hT⟩ := hu _ _ c hc t rfl rfl
  refine ⟨_, _, G, hasDerivAt_complexStructure hc t, hD c hc t, hG, fun s hs p N a H W h => ?_⟩
  have h1 : ∀ i j m, -(2 * π) * a i j m / -(2 * π) = a i j m := fun i j m =>
    mul_div_cancel_left₀ _ hπ
  have h2 : ∀ i m, 2 * π * ((2 * π)⁻¹ * H i m) = H i m := fun i m =>
    mul_inv_cancel_left₀ Real.two_pi_pos.ne' _
  have h3 := hT s (isSmoothSection_iff.1 hs) p N (fun i j m => -(2 * π) * a i j m)
    (fun i m => (2 * π)⁻¹ * H i m) W
    (isHamiltonianDecomposition_iff.1 (by simpa only [h1, h2] using h))
  simp only [h1] at h3
  exact h3

/-- Hitchin's tensor has a decomposition near every point when there are smooth functions whose
differentials have no common zero vector. -/
theorem exists_isHamiltonianDecomposition {N R : ℕ} (C : TeichmullerCoordinates g N)
    {H : Fin R → irreducibleModuli g n d → ℝ} (hH : ∀ i, Q.IsSmoothFunction (H i))
    (h0 : ∀ m v, (∀ i, Q.dFunction (H i) m v = 0) → v = 0)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) {t : ℝ}
    {G : irreducibleModuli g n d →
      LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ)}
    (hG : Q.IsHitchinTensor c hc t G) : ∃ a H',
      ∃ W : Fin R → IrrTotal Q → EuclideanSpace ℝ (Fin (moduliDim g n + 1)),
        ∀ p, IsHamiltonianDecomposition Q G p a H' W := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨X, Y, W, hfr⟩ := exists_isHamiltonianFrame Q hH h0
  have hC : ∀ h h' (e : SameMarkedStructure h h') (m : irreducibleModuli g n d),
      Q.complexStructure h e.1 m = Q.complexStructure h' e.2.1 m :=
    fun h h' e => complexStructure_congr Q e
  have hJ := contMDiff_complexStructure_dual (C := C) hfr
  have hD := differentiable_complexStructure hfr hJ
  obtain ⟨v, hv⟩ : ∃ v, C.dcoord (c t) (markingVelocity c t) = v := ⟨_, rfl⟩
  have hv' : ∀ m X, Q.complexStructureVariation c hc t m X =
      ∑ a, v a • coordVariation Q C (C.coord (c t)) a m X := fun m X => by
    rw [complexStructureVariation_eq_sum hC hD hc t, hv]
  have hA := contMDiff_frameCoeff hfr hJ (C.coord (c t))
    fun a => (2 * Real.pi * v a : ℂ)
  refine ⟨_, fun i m => (2 * Real.pi)⁻¹ * H i m, W, fun p =>
    ⟨fun i j => ⟨Complex.reCLM.contDiff.comp_contMDiff (hA i j),
      Complex.imCLM.contDiff.comp_contMDiff (hA i j)⟩,
    fun i => contMDiff_const.mul (hfr.contMDiff_function i),
    .of_forall fun q i Z => form_dproj_lift hfr i q Z, .of_forall fun q => ?_⟩⟩
  have h1 := hG (Q.projIrr q)
  rw [complexStructure_eq_lift (C := C) hC (hc.1 t), funext (hv' (Q.projIrr q))] at h1
  have h2 : (fun i => Q.dproj q (W i q)) = fun i => X i (Q.projIrr q) :=
    funext fun i => hfr.proj_lift i q
  rw [h2]
  exact isBivectorDecomposition_frame hD hfr _ v _ h1

/-- **The published formula determines the operators** on smooth sections, in genus two. -/
theorem eq_of_hasPublishedFormula {Q : QuantumModuli 2 2 0} {N : ℕ} (C : TeichmullerCoordinates 2 N)
    {k : ℕ+} {u u' : (SurfaceGroupExtension 2 →* SL(2, ℝ)) →
      (Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}
    (hu : HasPublishedFormula Q k u)
    (hu' : HasPublishedFormula Q k u')
    {c : ℝ → SurfaceGroupExtension 2 →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ)
    {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k) :
    u (c t) (markingVelocity c t) s = u' (c t) (markingVelocity c t) s := by
  let := Q.charted
  let := Q.isManifold
  let : MeasurableSpace (irreducibleModuli 2 2 0) := borel _
  have : BorelSpace (irreducibleModuli 2 2 0) := ⟨rfl⟩
  obtain ⟨F, hF⟩ := hu
  obtain ⟨F', hF'⟩ := hu'
  have hFF : (fun σ : {h // IsTeichmullerPoint h} => F' σ.1) = fun σ => F σ.1 := funext fun σ =>
    eq_of_areRicciPotentials (fun h hh => (hF' c hc t).1 ⟨h, hh⟩)
      (fun h hh => (hF c hc t).1 ⟨h, hh⟩) σ.2
  obtain ⟨R, H, hH, h0, -⟩ := exists_functions_twistModuli Q
  funext p
  refine (hF c hc t).apply_eq (hFF ▸ hF' c hc t) (isSmoothSection_iff.2 hs) fun J' G hJ hG => ?_
  have hJ' : ∀ m, J' m = Q.complexStructureVariation c hc t m := fun m => funext fun Y =>
    (hJ m Y).unique (hasDerivAt_complexStructure hc t m Y)
  obtain ⟨a, H', W, hd⟩ := exists_isHamiltonianDecomposition C hH h0 hc (t := t)
    fun m => isContractedBivector_prequantumForm_iff.1 (hJ' m ▸ hG m)
  exact ⟨_, _, _, _, isHamiltonianDecomposition_iff.2 (hd p)⟩

end StatementNotions

end
