import Canon.Other.Proofs.Lemmas.Skein.Homotopy.NullSets
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Bases

/-!
# Linear perturbations of a function on an immersed piece of manifold

Let `W` be an immersion of an open set of `F` into an inner product space `G` and let `U` be a
`C²` function on that set. For almost every `b` in `G` all critical points of
`y ↦ U y + ⟪b, W y⟫` are non-degenerate, and critical points with different images under the
immersion have different values.
-/

noncomputable section

open Set Filter MeasureTheory Module Function ContinuousLinearMap
open scoped Topology RealInnerProductSpace ContDiff

namespace Canon.GenericHeight

variable {F F' G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- The function `U` with the linear function of `b` added through `W`. -/
def height (U : F → ℝ) (W : F → G) (b : G) (y : F) : ℝ := U y + ⟪b, W y⟫

/-- The pairing of a vector with a linear map into the space. -/
def pairing : G →L[ℝ] (F →L[ℝ] G) →L[ℝ] (F →L[ℝ] ℝ) :=
  (compL ℝ F G ℝ).comp (innerSL ℝ)

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- The pairing, evaluated. -/
lemma pairing_apply (b : G) (T : F →L[ℝ] G) (v : F) : pairing b T v = ⟪b, T v⟫ := by
  simp [pairing]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- The pairing is its own derivative in the vector. -/
lemma hasFDerivAt_pairing (b : G) :
    HasFDerivAt (pairing (F := F) (G := G) : G → _) (pairing (F := F) (G := G)) b :=
  ContinuousLinearMap.hasFDerivAt _

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- The pairing is continuously differentiable. -/
lemma contDiff_pairing : ContDiff ℝ 1 (pairing (F := F) (G := G) : G → _) :=
  ContinuousLinearMap.contDiff _

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- The pairing is continuously differentiable in the linear map. -/
lemma contDiff_pairing_flip :
    ContDiff ℝ 1 fun T : F →L[ℝ] G => (pairing (F := F) (G := G)).flip T :=
  ContinuousLinearMap.contDiff _

/-- The differential of `height U W b`. -/
def diff (U : F → ℝ) (W : F → G) (b : G) (y : F) : F →L[ℝ] ℝ :=
  fderiv ℝ U y + pairing b (fderiv ℝ W y)

variable {U : F → ℝ} {W : F → G} {O : Set F}

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- `diff` is the differential of the perturbed function. -/
lemma hasFDerivAt_height {y : F} (hU : DifferentiableAt ℝ U y) (hW : DifferentiableAt ℝ W y)
    (b : G) : HasFDerivAt (height U W b) (diff U W b y) y :=
  hU.hasFDerivAt.add ((innerSL ℝ b).hasFDerivAt.comp y hW.hasFDerivAt)

/-- The equation of a critical point, restricted to vectors in the image of `J`. -/
def equation (W : F → G) (J : F →L[ℝ] G) (y : F) : F →L[ℝ] (F →L[ℝ] ℝ) :=
  ((pairing (F := F) (G := G)).flip (fderiv ℝ W y)).comp J

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- The equation, evaluated. -/
lemma equation_apply (J : F →L[ℝ] G) (y x : F) :
    equation W J y x = pairing (J x) (fderiv ℝ W y) := rfl

omit [FiniteDimensional ℝ G] in
/-- At an immersed point the equation can be solved. -/
lemma isInvertible_equation {y : F} (hinj : Injective (fderiv ℝ W y)) :
    (equation W (fderiv ℝ W y) y).IsInvertible := by
  have hi : Injective (equation W (fderiv ℝ W y) y).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h : pairing (fderiv ℝ W y x) (fderiv ℝ W y) x = 0 := DFunLike.congr_fun hx x
    rw [pairing_apply, inner_self_eq_zero] at h
    exact hinj (by simpa using h)
  have hd : finrank ℝ F = finrank ℝ (F →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (F →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (F →L[ℝ] ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  exact ⟨(LinearMap.linearEquivOfInjective _ hi hd).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- If a moving vector keeps a moving point critical, the Hessian is read off from its speed. -/
lemma fderiv_diff_apply {β : F → G} {L : F →L[ℝ] G} {y : F} (hβ : HasFDerivAt β L y)
    (hU : DifferentiableAt ℝ (fderiv ℝ U) y) (hW : DifferentiableAt ℝ (fderiv ℝ W) y)
    (h0 : ∀ᶠ y' in 𝓝 y, diff U W (β y') y' = 0) (v : F) :
    fderiv ℝ (diff U W (β y)) y v = -pairing (L v) (fderiv ℝ W y) := by
  have h1 : HasFDerivAt (fun y' => pairing (F := F) (β y'))
      ((pairing (F := F) (G := G)).comp L) y := by
    exact HasFDerivAt.comp (g := (pairing (F := F) (G := G) : G → _)) y (hasFDerivAt_pairing _) hβ
  have h2 := hU.hasFDerivAt.add (h1.clm_apply hW.hasFDerivAt)
  have h3 : HasFDerivAt (fun y' => diff U W (β y') y') (0 : F →L[ℝ] F →L[ℝ] ℝ) y := by
    refine (hasFDerivAt_const (0 : F →L[ℝ] ℝ) y).congr_of_eventuallyEq ?_
    filter_upwards [h0] with y' hy'
    exact hy'
  have h4 := DFunLike.congr_fun (h2.unique h3) v
  have h5 : HasFDerivAt (diff U W (β y))
      (fderiv ℝ (fderiv ℝ U) y + (pairing (β y)).comp (fderiv ℝ (fderiv ℝ W) y)) y :=
    hU.hasFDerivAt.add ((pairing (β y)).hasFDerivAt.comp y hW.hasFDerivAt)
  rw [h5.fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, flip_apply,
    _root_.zero_apply] at h4 ⊢
  rw [← add_eq_zero_iff_eq_neg, add_assoc]
  exact h4

/-- Near a point the pairs of a parameter and a critical point are a graph over the product of
the chart with the orthogonal complement of the tangent space. A critical point is degenerate
exactly where the map so obtained has degenerate differential. -/
theorem exists_parametrisation (hO : IsOpen O) (hU : ContDiffOn ℝ 2 U O)
    (hW : ContDiffOn ℝ 2 W O) {y₀ : F} (hy₀ : y₀ ∈ O) (hinj : Injective (fderiv ℝ W y₀)) :
    ∃ (Ω : Set F) (K : Submodule ℝ G) (Ψ : F × K → G),
      IsOpen Ω ∧ y₀ ∈ Ω ∧ Ω ⊆ O ∧ finrank ℝ F + finrank ℝ K = finrank ℝ G ∧
      ContDiffOn ℝ 1 Ψ (Ω ×ˢ univ) ∧
      (∀ y ∈ Ω, ∀ κ, diff U W (Ψ (y, κ)) y = 0) ∧
      (∀ y ∈ Ω, ∀ b, diff U W b y = 0 → Ψ (y, K.orthogonalProjectionOnto b) = b) ∧
      ∀ y ∈ Ω, ∀ κ, (Injective (fderiv ℝ (diff U W (Ψ (y, κ))) y) ↔
        Injective (fderiv ℝ Ψ (y, κ))) := by
  set J : F →L[ℝ] G := fderiv ℝ W y₀
  set R : Submodule ℝ G := J.toLinearMap.range
  have hdim : finrank ℝ F + finrank ℝ Rᗮ = finrank ℝ G := by
    rw [← R.finrank_add_finrank_orthogonal, LinearMap.finrank_range_of_inj hinj]
  have hU' : ContDiffOn ℝ 1 (fderiv ℝ U) O := hU.fderiv_of_isOpen hO le_rfl
  have hW' : ContDiffOn ℝ 1 (fderiv ℝ W) O := hW.fderiv_of_isOpen hO le_rfl
  let A : F → F →L[ℝ] (F →L[ℝ] ℝ) := equation W J
  have hA : ContDiffOn ℝ 1 A O :=
    (contDiff_pairing_flip.comp_contDiffOn hW').clm_comp contDiffOn_const
  have hA₀ : (A y₀).IsInvertible := isInvertible_equation hinj
  let Ω : Set F := O ∩ A ⁻¹' {f | f.IsInvertible}
  have hΩ : IsOpen Ω :=
    hA.continuousOn.isOpen_inter_preimage hO ContinuousLinearEquiv.isOpen
  let x : F × Rᗮ → F := fun p =>
    (A p.1).inverse (-(fderiv ℝ U p.1 + pairing (p.2 : G) (fderiv ℝ W p.1)))
  let Ψ : F × Rᗮ → G := fun p => J (x p) + p.2
  have hfst : MapsTo (Prod.fst : F × Rᗮ → F) (Ω ×ˢ univ) O := fun p hp => hp.1.1
  have hx : ContDiffOn ℝ 1 x (Ω ×ˢ univ) := by
    refine ContDiffOn.clm_apply (fun p hp => ?_) ?_
    · exact (hp.1.2.contDiffAt_map_inverse).comp_contDiffWithinAt p
        ((hA.comp contDiffOn_fst hfst) p hp)
    · exact ((hU'.comp contDiffOn_fst hfst).add
        ((contDiff_pairing.comp_contDiffOn
          (Rᗮ.subtypeL.contDiff.comp_contDiffOn contDiffOn_snd)).clm_apply
          (hW'.comp contDiffOn_fst hfst))).neg
  have hΨ : ContDiffOn ℝ 1 Ψ (Ω ×ˢ univ) :=
    (J.contDiff.comp_contDiffOn hx).add (Rᗮ.subtypeL.contDiff.comp_contDiffOn contDiffOn_snd)
  have hAx : ∀ p : F × Rᗮ, p.1 ∈ Ω →
      A p.1 (x p) = -(fderiv ℝ U p.1 + pairing (p.2 : G) (fderiv ℝ W p.1)) := fun p hp => by
    simp only [x]
    exact DFunLike.congr_fun hp.2.self_comp_inverse _
  have hcrit : ∀ y ∈ Ω, ∀ κ, diff U W (Ψ (y, κ)) y = 0 := fun y hy κ => by
    have h := hAx (y, κ) hy
    simp only [A, equation_apply] at h
    simp only [diff, Ψ, map_add, _root_.add_apply, h]
    abel
  have hJR : ∀ v, J v ∈ R := fun v => ⟨v, rfl⟩
  have hproj : ∀ p, Rᗮ.orthogonalProjectionOnto (Ψ p) = p.2 := fun p => by
    simp only [Ψ, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff.2, zero_add]
    rw [R.orthogonal_orthogonal]
    exact hJR _
  refine ⟨Ω, Rᗮ, Ψ, hΩ, ⟨hy₀, hA₀⟩, inter_subset_left, hdim, hΨ, hcrit, fun y hy b hb => ?_, ?_⟩
  · set κ : Rᗮ := Rᗮ.orthogonalProjectionOnto b
    have hmem : b - (κ : G) ∈ Rᗮᗮ := Rᗮ.sub_starProjection_mem_orthogonal b
    rw [R.orthogonal_orthogonal] at hmem
    obtain ⟨z, hz⟩ := hmem
    change J z = b - (κ : G) at hz
    have hb' : fderiv ℝ U y + pairing b (fderiv ℝ W y) = 0 := hb
    have : x (y, κ) = z := by
      obtain ⟨e, he⟩ := hy.2
      have h₁ := hAx (y, κ) hy
      have h₂ : A y z = -(fderiv ℝ U y + pairing (κ : G) (fderiv ℝ W y)) := by
        simp only [A, equation_apply, hz, map_sub,
          _root_.sub_apply, eq_neg_of_add_eq_zero_right hb']
        abel
      rw [← h₂, ← he] at h₁
      exact e.injective h₁
    simp only [Ψ, this, hz, sub_add_cancel]
  intro y hy κ
  set b := Ψ (y, κ)
  have hp : ContDiffAt ℝ 1 Ψ (y, κ) :=
    hΨ.contDiffAt ((hΩ.prod isOpen_univ).mem_nhds ⟨hy, mem_univ _⟩)
  set d : F × Rᗮ →L[ℝ] G := fderiv ℝ Ψ (y, κ)
  have hd : HasFDerivAt Ψ d (y, κ) := (hp.differentiableAt (by simp)).hasFDerivAt
  have hdsnd : ∀ q, Rᗮ.orthogonalProjectionOnto (d q) = q.2 := fun q => by
    have h := (Rᗮ.orthogonalProjectionOnto.hasFDerivAt.comp (y, κ) hd).unique
      ((hasFDerivAt_snd (p := (y, κ))).congr_of_eventuallyEq (.of_eq (funext hproj)))
    exact DFunLike.congr_fun h q
  -- differentiate the equation along the chart
  have hH : ∀ v, fderiv ℝ (diff U W b) y v = -pairing (d (v, 0)) (fderiv ℝ W y) := fun v =>
    fderiv_diff_apply (β := fun y' => Ψ (y', κ)) (L := d.comp (.inl ℝ F Rᗮ))
      (HasFDerivAt.comp (g := Ψ) (f := fun y' => (y', κ)) y hd (hasFDerivAt_prodMk_left y κ))
      ((hU'.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds hy.1))
      ((hW'.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds hy.1))
      (eventually_of_mem (hΩ.mem_nhds hy) fun y' hy' => hcrit y' hy' κ) v
  constructor
  · intro hi
    refine (injective_iff_map_eq_zero d).2 fun q hq => ?_
    have hq2 : q.2 = 0 := by rw [← hdsnd, hq, map_zero]
    have hq' : d (q.1, 0) = 0 := by rw [← hq2, Prod.mk.eta, hq]
    have : q.1 = 0 := (injective_iff_map_eq_zero _).1 hi _ (by rw [hH, hq']; simp)
    exact Prod.ext this hq2
  · intro hi
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hmem : d (v, 0) ∈ Rᗮᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.1 (hdsnd _)
    rw [R.orthogonal_orthogonal] at hmem
    obtain ⟨z, hz⟩ := hmem
    obtain ⟨e, he⟩ := hy.2
    have hz0 : z = 0 := e.injective (by
      rw [map_zero]
      change (e : F →L[ℝ] (F →L[ℝ] ℝ)) z = 0
      rw [he]
      change pairing (J z) (fderiv ℝ W y) = 0
      rw [show J z = d (v, 0) from hz, ← neg_eq_zero, ← hH, hv])
    have : (v, (0 : Rᗮ)) = 0 :=
      (injective_iff_map_eq_zero _).1 hi _ (by rw [← hz, hz0, map_zero])
    exact congrArg Prod.fst this

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]

/-- For almost every vector all critical points of the perturbed function are non-degenerate. -/
theorem null_degenerate (hO : IsOpen O) (hU : ContDiffOn ℝ 2 U O) (hW : ContDiffOn ℝ 2 W O)
    (hinj : ∀ y ∈ O, Injective (fderiv ℝ W y)) :
    μ {b | ∃ y ∈ O, diff U W b y = 0 ∧ ¬ Injective (fderiv ℝ (diff U W b) y)} = 0 := by
  choose Ω K Ψ hΩ hmem hsub hdim hC hcrit huniq hiff using
    fun y : O => exists_parametrisation hO hU hW y.2 (hinj y y.2)
  obtain ⟨t, ht, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable Ω hΩ
  refine measure_mono_null (fun b hb => ?_) ((measure_biUnion_null_iff ht).2 fun i _ =>
    Skein.null_image_of_not_surjective μ (by rw [finrank_prod, hdim i]) (Ψ i)
      (s := {p | p.1 ∈ Ω i ∧ ¬ Surjective (fderiv ℝ (Ψ i) p)})
      (fun p hp => ((hC i).contDiffAt (((hΩ i).prod isOpen_univ).mem_nhds
        ⟨hp.1, mem_univ _⟩)).differentiableAt (by simp)) fun p hp => hp.2)
  obtain ⟨y, hy, hc, hdeg⟩ := hb
  have : y ∈ ⋃ i, Ω i := mem_iUnion.2 ⟨⟨y, hy⟩, hmem _⟩
  rw [← hcover] at this
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 this
  have hb := huniq i y hyi b hc
  refine mem_iUnion₂.2 ⟨i, hi, (y, (K i).orthogonalProjectionOnto b), ⟨hyi, fun hs => hdeg ?_⟩, hb⟩
  rw [← hb, hiff i y hyi]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (Ψ i) _).toLinearMap) (by rw [finrank_prod, hdim i])).2 hs

omit [MeasurableSpace G] [BorelSpace G] in
/-- A non-degenerate critical point moves differentiably with the vector, and no other critical
point is near it. -/
theorem exists_branch (hO : IsOpen O) (hU : ContDiffOn ℝ 2 U O) (hW : ContDiffOn ℝ 2 W O)
    {y₀ : F} (hy₀ : y₀ ∈ O) (hinj : Injective (fderiv ℝ W y₀)) {b₀ : G}
    (hc : diff U W b₀ y₀ = 0) (hnd : Injective (fderiv ℝ (diff U W b₀) y₀)) :
    ∃ (Ω : Set F) (V : Set G) (p : G → F), IsOpen Ω ∧ y₀ ∈ Ω ∧ IsOpen V ∧ b₀ ∈ V ∧
      DifferentiableOn ℝ p V ∧ (∀ b ∈ V, p b ∈ O ∧ diff U W b (p b) = 0) ∧
      ∀ b ∈ V, ∀ y ∈ Ω, diff U W b y = 0 → p b = y := by
  obtain ⟨Ω, K, Ψ, hΩ, hyΩ, hsub, hdim, hC, hcrit, huniq, hiff⟩ :=
    exists_parametrisation hO hU hW hy₀ hinj
  set κ₀ := K.orthogonalProjectionOnto b₀
  have hb : Ψ (y₀, κ₀) = b₀ := huniq y₀ hyΩ b₀ hc
  have hi : Injective (fderiv ℝ Ψ (y₀, κ₀)).toLinearMap := by
    have := (hiff y₀ hyΩ κ₀).1 (by rw [hb]; exact hnd)
    exact this
  let e : (F × K) ≃L[ℝ] G :=
    (LinearMap.linearEquivOfInjective _ hi (by rw [finrank_prod, hdim])).toContinuousLinearEquiv
  have hC₀ : ContDiffAt ℝ 1 Ψ (y₀, κ₀) :=
    hC.contDiffAt ((hΩ.prod isOpen_univ).mem_nhds ⟨hyΩ, mem_univ _⟩)
  have hd : HasFDerivAt Ψ (e : F × K →L[ℝ] G) (y₀, κ₀) := by
    have : (e : F × K →L[ℝ] G) = fderiv ℝ Ψ (y₀, κ₀) := ContinuousLinearMap.ext fun _ => rfl
    rw [this]
    exact (hC₀.differentiableAt (by simp)).hasFDerivAt
  let P := hC₀.toOpenPartialHomeomorph Ψ hd one_ne_zero
  have hinv : ContDiffAt ℝ 1 P.symm b₀ := hb ▸ hC₀.to_localInverse hd one_ne_zero
  obtain ⟨V₁, hV₁sub, hV₁, hbV₁⟩ := _root_.mem_nhds_iff.1 (hinv.eventually (by simp))
  obtain ⟨A, B, hA, hB, hyA, hκB, hAB⟩ := isOpen_prod_iff.1 P.open_source y₀ κ₀
    (hC₀.mem_toOpenPartialHomeomorph_source hd one_ne_zero)
  refine ⟨A ∩ Ω, (P.target ∩ P.symm ⁻¹' ((A ∩ Ω) ×ˢ B)) ∩ V₁ ∩ K.orthogonalProjectionOnto ⁻¹' B,
    fun b => (P.symm b).1, hA.inter hΩ, ⟨hyA, hyΩ⟩,
    ((P.continuousOn_symm.isOpen_inter_preimage P.open_target ((hA.inter hΩ).prod hB)).inter
      hV₁).inter (hB.preimage K.orthogonalProjectionOnto.continuous),
    ⟨⟨⟨?_, ?_⟩, hbV₁⟩, hκB⟩, fun b hb => ?_, fun b hb => ?_, fun b hb y hy hcy => ?_⟩
  · rw [← hb]; exact hC₀.image_mem_toOpenPartialHomeomorph_target hd one_ne_zero
  · rw [mem_preimage, ← hb]
    change P.symm (P (y₀, κ₀)) ∈ _
    rw [P.left_inv (hC₀.mem_toOpenPartialHomeomorph_source hd one_ne_zero)]
    exact ⟨⟨hyA, hyΩ⟩, hκB⟩
  · exact ((show ContDiffAt ℝ 1 P.symm b from hV₁sub hb.1.2).differentiableAt
      one_ne_zero).fst.differentiableWithinAt
  · refine ⟨hsub hb.1.1.2.1.2, ?_⟩
    have := hcrit _ hb.1.1.2.1.2 (P.symm b).2
    rwa [Prod.mk.eta, show Ψ (P.symm b) = b from P.right_inv hb.1.1.1] at this
  · have h := huniq y hy.2 b hcy
    have hm : (y, K.orthogonalProjectionOnto b) ∈ P.source := hAB ⟨hy.1, hb.2⟩
    have h' := P.left_inv hm
    rw [show P (y, K.orthogonalProjectionOnto b) = b from h] at h'
    change (P.symm b).1 = y
    rw [h']

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G] in
/-- Along a branch of critical points the value has derivative `W`. -/
lemma hasFDerivAt_height_branch {p : G → F} {b : G} (hp : DifferentiableAt ℝ p b)
    (hU : DifferentiableAt ℝ U (p b)) (hW : DifferentiableAt ℝ W (p b))
    (hc : diff U W b (p b) = 0) :
    HasFDerivAt (fun b => height U W b (p b)) (innerSL ℝ (W (p b))) b := by
  have h := (hU.hasFDerivAt.comp b hp.hasFDerivAt).add
    ((hasFDerivAt_id b).inner ℝ (hW.hasFDerivAt.comp b hp.hasFDerivAt))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
  have hz : fderiv ℝ U (p b) (fderiv ℝ p b u) + ⟪b, fderiv ℝ W (p b) (fderiv ℝ p b u)⟫ = 0 := by
    simpa [diff, pairing_apply] using DFunLike.congr_fun hc (fderiv ℝ p b u)
  simp [fderivInnerCLM_apply, real_inner_comm u]
  linarith

/-- For almost every vector, two non-degenerate critical points with different images have
different values. -/
theorem null_equal_values {U' : F' → ℝ} {W' : F' → G} {O' : Set F'}
    (hO : IsOpen O) (hU : ContDiffOn ℝ 2 U O) (hW : ContDiffOn ℝ 2 W O)
    (hinj : ∀ y ∈ O, Injective (fderiv ℝ W y))
    (hO' : IsOpen O') (hU' : ContDiffOn ℝ 2 U' O') (hW' : ContDiffOn ℝ 2 W' O')
    (hinj' : ∀ y ∈ O', Injective (fderiv ℝ W' y)) :
    μ {b | ∃ y ∈ O, ∃ y' ∈ O', W y ≠ W' y' ∧
      diff U W b y = 0 ∧ Injective (fderiv ℝ (diff U W b) y) ∧
      diff U' W' b y' = 0 ∧ Injective (fderiv ℝ (diff U' W' b) y') ∧
      height U W b y = height U' W' b y'} = 0 := by
  let S : Set (G × F × F') := {q | q.2.1 ∈ O ∧ q.2.2 ∈ O' ∧ W q.2.1 ≠ W' q.2.2 ∧
    diff U W q.1 q.2.1 = 0 ∧ Injective (fderiv ℝ (diff U W q.1) q.2.1) ∧
    diff U' W' q.1 q.2.2 = 0 ∧ Injective (fderiv ℝ (diff U' W' q.1) q.2.2) ∧
    height U W q.1 q.2.1 = height U' W' q.1 q.2.2}
  have key : ∀ q ∈ S, ∃ N ∈ 𝓝 q, μ (Prod.fst '' (S ∩ N)) = 0 := by
    rintro ⟨b₀, y₀, y₁⟩ ⟨hy₀, hy₁, hne, hc₀, hn₀, hc₁, hn₁, -⟩
    obtain ⟨Ω, V, p, hΩ, hyΩ, hV, hbV, hp, hpc, hpu⟩ :=
      exists_branch hO hU hW hy₀ (hinj y₀ hy₀) hc₀ hn₀
    obtain ⟨Ω', V', p', hΩ', hyΩ', hV', hbV', hp', hpc', hpu'⟩ :=
      exists_branch hO' hU' hW' hy₁ (hinj' y₁ hy₁) hc₁ hn₁
    set v := W y₀ - W' y₁
    let D : G → G := fun b => W (p b) - W' (p' b)
    have hD : DifferentiableOn ℝ D (V ∩ V') :=
      ((hW.differentiableOn two_ne_zero).comp (hp.mono inter_subset_left)
        fun b hb => (hpc b hb.1).1).sub
      ((hW'.differentiableOn two_ne_zero).comp (hp'.mono inter_subset_right)
        fun b hb => (hpc' b hb.2).1)
    let Φ : G → ℝ := fun b => height U W b (p b) - height U' W' b (p' b)
    have hV'' : IsOpen ((V ∩ V') ∩ (fun b => ⟪D b, v⟫) ⁻¹' {0}ᶜ) :=
      (hD.continuousOn.inner continuousOn_const).isOpen_inter_preimage (hV.inter hV')
        isOpen_compl_singleton
    set V'' := (V ∩ V') ∩ (fun b => ⟪D b, v⟫) ⁻¹' {0}ᶜ
    have hb'' : b₀ ∈ V'' := by
      refine ⟨⟨hbV, hbV'⟩, ?_⟩
      simp only [mem_preimage, D, hpu b₀ hbV y₀ hyΩ hc₀, hpu' b₀ hbV' y₁ hyΩ' hc₁, v,
        mem_compl_iff, mem_singleton_iff, inner_self_eq_zero, sub_eq_zero]
      exact hne
    let Z : Set G := {b | b ∈ V'' ∧ Φ b = 0}
    have hΦ : ∀ b ∈ V'', HasFDerivAt Φ (innerSL ℝ (D b)) b := fun b hb => by
      change HasFDerivAt ((fun b => height U W b (p b)) - fun b => height U' W' b (p' b)) _ b
      have h₁ := hasFDerivAt_height_branch (hp.differentiableAt (hV.mem_nhds hb.1.1))
        ((hU.differentiableOn two_ne_zero).differentiableAt (hO.mem_nhds (hpc b hb.1.1).1))
        ((hW.differentiableOn two_ne_zero).differentiableAt (hO.mem_nhds (hpc b hb.1.1).1))
        (hpc b hb.1.1).2
      have h₂ := hasFDerivAt_height_branch (hp'.differentiableAt (hV'.mem_nhds hb.1.2))
        ((hU'.differentiableOn two_ne_zero).differentiableAt (hO'.mem_nhds (hpc' b hb.1.2).1))
        ((hW'.differentiableOn two_ne_zero).differentiableAt (hO'.mem_nhds (hpc' b hb.1.2).1))
        (hpc' b hb.1.2).2
      simpa only [D, map_sub] using h₁.sub h₂
    -- a map fixing the zero set, with degenerate differential there
    let f : G → G := fun b => b - (Φ b * (⟪D b, v⟫)⁻¹) • v
    have hZ : μ Z = 0 := by
      refine measure_mono_null (t := f '' Z) (fun b hb => ⟨b, hb, by simp [f, hb.2]⟩) ?_
      have hder : ∀ b ∈ Z, ∃ L : G →L[ℝ] G, HasFDerivAt f L b ∧ L v = 0 := by
        intro b hb
        obtain ⟨q, hq⟩ : DifferentiableAt ℝ (fun b => (⟪D b, v⟫)⁻¹) b :=
          ((hD.differentiableAt ((hV.inter hV').mem_nhds hb.1.1)).inner ℝ
            (differentiableAt_const v)).inv hb.1.2
        refine ⟨_, (hasFDerivAt_id b).sub (((hΦ b hb.1).mul hq).smul_const v), ?_⟩
        have h0 : ⟪D b, v⟫ ≠ 0 := hb.1.2
        simp [hb.2, inv_mul_cancel₀ h0]
      refine Skein.null_image_of_not_surjective μ le_rfl f
        (fun b hb => (hder b hb).choose_spec.1.differentiableAt) fun b hb hs => ?_
      obtain ⟨hL, hv⟩ := (hder b hb).choose_spec
      rw [hL.fderiv] at hs
      refine hne (sub_eq_zero.1 ((LinearMap.injective_iff_surjective
        (f := (hder b hb).choose.toLinearMap)).2 hs ?_))
      simpa [v] using hv
    refine ⟨V'' ×ˢ (Ω ×ˢ Ω'), (hV''.prod (hΩ.prod hΩ')).mem_nhds ⟨hb'', hyΩ, hyΩ'⟩,
      measure_mono_null ?_ hZ⟩
    rintro _ ⟨⟨b, y, y'⟩, ⟨hS, hb, hy, hy'⟩, rfl⟩
    refine ⟨hb, ?_⟩
    simp only [Φ, hpu b hb.1.1 y hy hS.2.2.2.1, hpu' b hb.1.2 y' hy' hS.2.2.2.2.2.1,
      hS.2.2.2.2.2.2.2, sub_self]
  choose! N hN hnull using key
  obtain ⟨t, hts, ht, hcov⟩ :=
    TopologicalSpace.countable_cover_nhdsWithin fun q hq => mem_nhdsWithin_of_mem_nhds (hN q hq)
  refine measure_mono_null ?_ ((measure_biUnion_null_iff ht).2 fun q hq => hnull q (hts hq))
  rintro b ⟨y, hy, y', hy', h⟩
  have hq : (b, y, y') ∈ S := ⟨hy, hy', h⟩
  obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.1 (hcov hq)
  exact mem_iUnion₂.2 ⟨i, hi, _, ⟨hq, hi'⟩, rfl⟩

end Canon.GenericHeight
