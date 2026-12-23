/-
The flow along the lines of an ellipsoid with a Heegaard plug.
-/
import Canon.Lemmas.Manifold.CechDeRham.WedgeDifferential
import Canon.Lemmas.Manifold.FormAlongMap
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.FurtherProofs.TautFoliation.Recurrence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PairPositive
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The flow along the lines

The two-form of an ellipsoid with a Heegaard plug has a kernel, a line at each point that is not a
zero.  A field along these lines, with a speed that depends on the time and vanishes near the times
of the zeros, has a flow for all times.  It preserves the two-form, and in the box of the ellipsoid
its lines are parallel.

## Main definition

* `SeibergWitten.HeegaardPlug.IsLineFlow`: flows along the lines.

## Main results

* `SeibergWitten.HeegaardPlug.exists_kernelField`: fields in the kernel of a two-form on a
  three-manifold.
* `SeibergWitten.HeegaardPlug.IsPlugPair.exists_isLineFlow`: the flow exists.
-/

open Complex Filter Manifold Metric Module Set Topology
open scoped ComplexConjugate ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : Basis (Fin 3) ℝ E)
  (η : E [⋀^Fin 1]→L[ℝ] ℝ) (θ : E [⋀^Fin 2]→L[ℝ] ℝ)

/-- The product of a one-form and a two-form vanishes in all bases or in none. -/
theorem sum_mul_eq_zero (h : ∑ k, η (fun _ => e k) * θ ![e (k + 1), e (k + 2)] = 0)
    (v : Fin 3 → E) : ∑ k, η (fun _ => v k) * θ ![v (k + 1), v (k + 2)] = 0 :=
  (sum_mul_eq_det_mul e ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).symm η) θ v).trans (mul_eq_zero_of_right _ h)

/-- The vector in the kernel of a two-form that belongs to three vectors. -/
theorem apply_kernel {f : Fin 3 → E} (hf : ⊤ ≤ Submodule.span ℝ (range f)) (r : ℝ) :
    let v := ∑ k, (r * θ ![f (k + 1), f (k + 2)]) • f k
    η ![v] = r * ∑ k, η (fun _ => f k) * θ ![f (k + 1), f (k + 2)] ∧ ∀ w, θ ![v, w] = 0 := by
  intro v
  refine ⟨?_, fun w => ?_⟩
  · rw [Matrix.cons_fin_one, Finset.mul_sum]
    exact (oneForm_sum_smul η f fun k => r * θ ![f (k + 1), f (k + 2)]).trans
      (Finset.sum_congr rfl fun k _ => (mul_right_comm _ _ _).trans (mul_assoc _ _ _))
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (hf (Submodule.mem_top (x := w)))
    refine (twoForm_sum_smul θ f (r • fun k => θ ![f (k + 1), f (k + 2)]) c).trans ?_
    rw [LinearMap.map_smul₂, dotProduct_smul, dot_self_cross, smul_zero]

end Linear

/-- A two-form on a three-manifold has a field in its kernel with given values of a one-form, if the
product of the forms has no zeros where these values are not zero. -/
theorem exists_kernelField {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [SigmaCompactSpace M] {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {θ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 3) η)
    (hθ : IsSmoothForm (𝓡 3) θ) {χ : M → ℝ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ)
    (h : ∀ x ∈ tsupport χ, ∃ b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x),
      ∑ k, η x (fun _ => b k) * θ x ![b (k + 1), b (k + 2)] ≠ 0) :
    ∃ v : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)) ∧
        ∀ x, η x ![v x] = χ x ∧ ∀ w, θ x ![v x, w] = 0 := by
  let t (x : M) : Set (TangentSpace (𝓡 3) x) := {v | η x ![v] = χ x ∧ ∀ w, θ x ![v, w] = 0}
  have ht (x : M) : Convex ℝ (t x) := by
    intro u hu v hv r s hr hs hrs
    refine ⟨?_, fun w => ?_⟩
    · rw [(η x).vecCons_add, (η x).vecCons_smul, (η x).vecCons_smul, hu.1, hv.1, ← add_smul, hrs,
        one_smul]
    · rw [(θ x).vecCons_add, (θ x).vecCons_smul, (θ x).vecCons_smul, hu.2, hv.2, smul_zero,
        smul_zero, add_zero]
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 3) (TangentSpace (𝓡 3))
    (n := ⊤) t ht fun x₀ => by
    by_cases hx₀ : x₀ ∈ tsupport χ
    · let τ := trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) x₀
      let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      have he := τ.isLocalFrameOn_localFrame_baseSet (𝓡 3) ∞ B
      let e := τ.localFrame B
      have hx₀τ : x₀ ∈ τ.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
      have hes (k : Fin 3) (x : M) (hx : x ∈ τ.baseSet) := he.contMDiffAt τ.open_baseSet hx k
      let p (k : Fin 3) (x : M) : ℝ := η x fun _ => e k x
      let q (k : Fin 3) (x : M) : ℝ := θ x ![e (k + 1) x, e (k + 2) x]
      have hp (k : Fin 3) : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ (p k) τ.baseSet := fun x hx =>
        (hη.contMDiffAt_along (f := id) contMDiffAt_id fun _ => hes k x hx).contMDiffWithinAt
      have hq (k : Fin 3) : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ (q k) τ.baseSet := fun x hx =>
        (hθ.contMDiffAt_along (f := id) (v := fun x => ![e (k + 1) x, e (k + 2) x]) contMDiffAt_id
          fun j => by
            fin_cases j
            exacts [hes _ x hx, hes _ x hx]).contMDiffWithinAt
      let D (x : M) : ℝ := ∑ k, p k x * q k x
      have hD : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ D τ.baseSet :=
        contMDiffOn_finsetSum fun k _ => (hp k).mul (hq k)
      have hD₀ : D x₀ ≠ 0 := by
        obtain ⟨b, hb⟩ := h x₀ hx₀
        intro h0
        have h1 : ∑ k, η x₀ (fun _ => he.toBasisAt hx₀τ k) *
            θ x₀ ![he.toBasisAt hx₀τ (k + 1), he.toBasisAt hx₀τ (k + 2)] = 0 := by
          simp only [IsLocalFrameOn.toBasisAt_coe]
          exact h0
        exact hb (sum_mul_eq_zero (E := EuclideanSpace ℝ (Fin 3)) _ _ _ h1 b)
      let a (k : Fin 3) (x : M) : ℝ := χ x * (D x)⁻¹ * q k x
      refine ⟨τ.baseSet ∩ D ⁻¹' {0}ᶜ, ?_, fun x => ∑ k, a k x • e k x, ?_, fun y hy => ?_⟩
      · exact inter_mem (τ.open_baseSet.mem_nhds hx₀τ)
          ((hD.continuousOn.continuousAt (τ.open_baseSet.mem_nhds hx₀τ)).eventually_ne hD₀)
      · have hU : τ.baseSet ∩ D ⁻¹' {0}ᶜ ⊆ τ.baseSet := inter_subset_left
        exact ContMDiffOn.sum_section fun k _ => ContMDiffOn.smul_section
          ((hχ.contMDiffOn.mul ((hD.mono hU).inv₀ fun x hx => hx.2)).mul ((hq k).mono hU))
          ((he.contMDiffOn k).mono hU)
      · have h1 := apply_kernel (E := EuclideanSpace ℝ (Fin 3)) (η y) (θ y) (he.generating hy.1)
          (χ y * (D y)⁻¹)
        exact ⟨h1.1.trans (inv_mul_cancel_right₀ hy.2 _), h1.2⟩
    · refine ⟨(tsupport χ)ᶜ, (isClosed_tsupport χ).isOpen_compl.mem_nhds hx₀, fun _ => 0,
        (Bundle.contMDiff_zeroSection (F := EuclideanSpace ℝ (Fin 3)) ℝ
          (TangentSpace (𝓡 3) : M → Type _)).contMDiffOn, fun y hy => ⟨?_, fun w => ?_⟩⟩
      · rw [image_eq_zero_of_notMem_tsupport hy]
        exact (η y).map_coord_zero 0 rfl
      · exact (θ y).map_coord_zero 0 rfl
  exact ⟨s, s.contMDiff, hs⟩

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) X} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
  {T s : ℝ} {E : Ellipsoid o' T} {P : Plug o ι a b c μ β}
  {α η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The two-form of the ellipsoid in a box is a multiple of the area of the plane. -/
theorem Ellipsoid.IsBox.extDeriv_apply (hs : 0 < s) (hβ : E.IsBox s β) {p : ℂ × ℝ}
    (hp : p ∈ β.source) (u v : ℂ × ℝ) :
    pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β (extDeriv (𝓡 3) E.form) p ![u, v] =
      s ^ 2 / (4 * π) * (conj u.1 * v.1).im := by
  set ξ : ℂ × ℝ → (ℂ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ := pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β E.form
  have h1 (v : ℂ × ℝ) : (fun q => ξ q ![v]) =ᶠ[𝓝 p] fun q =>
      v.2 + s ^ 2 / (8 * π) * (conj q.1 * v.1).im := by
    filter_upwards [β.open_source.mem_nhds hp] with q hq using
      (pullback_apply_one β q E.form v).trans (hβ.form_apply hs hq v)
  have h2 (u v : ℂ × ℝ) : fderiv ℝ (fun q => ξ q ![v]) p u =
      s ^ 2 / (8 * π) * (conj u.1 * v.1).im := by
    rw [(h1 v).fderiv_eq]
    let L : ℂ × ℝ →L[ℝ] ℝ := (s ^ 2 / (8 * π)) •
      (imCLM ∘L (ContinuousLinearMap.mul ℝ ℂ).flip v.1 ∘L (conjCLE : ℂ →L[ℝ] ℂ) ∘L .fst ℝ ℂ ℝ)
    exact congrArg (fun A => A u) (L.hasFDerivAt.const_add v.2).fderiv
  have h3 : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ β q := by
    filter_upwards [β.open_source.mem_nhds hp] with q hq using
      hβ.isSmoothChart.contMDiffOn.contMDiffAt (β.open_source.mem_nhds hq)
  have h4 : DifferentiableAt ℝ ξ p := by
    have h := contDiffWithinAt_formInChart_pullback h3 (E.isSmoothForm.contDiffWithinAt (β p))
    rw [formInChart_modelSpace, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ,
      extChartAt_model_space_eq_id] at h
    exact h.differentiableAt (by simp)
  have h5 := extDeriv_pullback_apply h3 (E.isSmoothForm.differentiableWithinAt (β p))
  refine (congrArg (fun A : (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ => A ![u, v]) h5).symm.trans
    ((extDeriv_oneForm_apply h4 u v).trans ?_)
  rw [h2, h2]
  simp
  ring

omit [IsManifold (𝓡 3) ∞ X] in
/-- The shell of the box lies in the domain of the embedding. -/
theorem Plug.outer_mem_source (hβs : cylinder 1 0 3 ⊆ β.source) (P : Plug o ι a b c μ β) {p : ℂ × ℝ}
    (hp : p ∈ cylinder 1 0 3 \ cylinder (1 / 2) (1 / 2) (5 / 2)) : β p ∈ P.outer.source := by
  rw [P.outer_source]
  rintro ⟨q, hq, hqp⟩
  refine hp.2 (β.injOn (hβs ?_) (hβs hp.1) hqp ▸ hq)
  exact prod_mono (closedBall_subset_closedBall (by norm_num)) (Icc_subset_Icc (by norm_num)
    (by norm_num)) hq

omit [IsManifold (𝓡 3) ∞ X] in
/-- The shell of the box lies in the plug. -/
theorem Plug.outer_mem_core (hβs : cylinder 1 0 3 ⊆ β.source) (P : Plug o ι a b c μ β) {p : ℂ × ℝ}
    (hp : p ∈ cylinder 1 0 3 \ cylinder (1 / 2) (1 / 2) (5 / 2)) :
    P.outer (β p) ∈ core β P.outer := by
  rintro ⟨y, hy, hyp⟩
  have hys : y ∈ P.outer.source := by
    rw [P.outer_source]
    exact fun h => hy (image_mono (prod_mono (closedBall_subset_closedBall (by norm_num))
      (Icc_subset_Icc (by norm_num) (by norm_num))) h)
  exact hy (P.outer.injOn hys (P.outer_mem_source hβs hp) hyp ▸ mem_image_of_mem β hp.1)

/-- The two-form in the shell of the box is a multiple of the area of the plane. -/
theorem IsPlugPair.extDeriv_shell (h : IsPlugPair E P (s ^ 2 / (4 * π)) α η) (hs : 0 < s)
    (hβ : E.IsBox s β) (hβs : cylinder 1 0 3 ⊆ β.source) {p : ℂ × ℝ}
    (hp : p ∈ cylinder 1 0 3 \ cylinder (1 / 2) (1 / 2) (5 / 2)) (u v : ℂ × ℝ) :
    pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (P.outer ∘ β) (extDeriv (𝓡 3) α) p ![u, v] =
      s ^ 2 / (4 * π) * (conj u.1 * v.1).im := by
  have hy := P.outer_mem_source hβs hp
  have hp' := hβs hp.1
  refine Eq.trans (congrArg (fun A : (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ => A ![u, v]) ?_)
    (hβ.extDeriv_apply hs hp' u v)
  rw [← pullback_pullback_apply (hβ.isSmoothChart.mdifferentiable.mdifferentiableAt hp')
    (P.isSmoothChart_outer.mdifferentiable.mdifferentiableAt hy)]
  ext v
  rw [pullback_apply β (pullback (𝓡 3) (𝓡 3) P.outer (extDeriv (𝓡 3) α)), h.extDeriv_outer hy]
  rfl

/-- The kernel of the two-form in the shell of the box. -/
theorem IsPlugPair.eq_mfderiv (h : IsPlugPair E P (s ^ 2 / (4 * π)) α η) (hs : 0 < s)
    (hβ : E.IsBox s β) (hβs : cylinder 1 0 3 ⊆ β.source) {p : ℂ × ℝ}
    (hp : p ∈ cylinder 1 0 3 \ cylinder (1 / 2) (1 / 2) (5 / 2)) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : η (P.outer (β p)) ![v] = 1) (hv' : ∀ w, extDeriv (𝓡 3) α (P.outer (β p)) ![v, w] = 0) :
    mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (P.outer ∘ β) p ((0, 1) : ℂ × ℝ) = v := by
  have hy := P.outer_mem_source hβs hp
  have hp' := hβs hp.1
  have h1 := hβ.isSmoothChart.mdifferentiable.mdifferentiableAt hp'
  have h2 := P.isSmoothChart_outer.mdifferentiable.mdifferentiableAt hy
  let D : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (P.outer ∘ β) p
  obtain ⟨u, rfl⟩ : ∃ u, D u = v := by
    obtain ⟨v', rfl⟩ := P.isSmoothChart_outer.mdifferentiable.mfderiv_surjective hy v
    obtain ⟨u, rfl⟩ := hβ.isSmoothChart.mdifferentiable.mfderiv_surjective hp' v'
    exact ⟨u, congrArg (fun A => A u) (mfderiv_comp p h2 h1)⟩
  have h3 : u.2 = 1 := by
    rw [← P.mfderiv_time_shell hβ.isSmoothChart hβs hp u, ← hv,
      h.coform_core _ (P.outer_mem_core hβs hp)]
    exact (differential_apply (P.contMDiff_time.mdifferentiableAt (by simp)) (D u)).symm
  have h4 (w : ℂ × ℝ) : s ^ 2 / (4 * π) * (conj u.1 * w.1).im = 0 := by
    rw [← h.extDeriv_shell hs hβ hβs hp u w, ← hv' (D w), pullback_apply]
    refine congrArg (extDeriv (𝓡 3) α (P.outer (β p))) (funext fun i => ?_)
    fin_cases i <;> rfl
  have h5 : u.1 = 0 := by
    have h6 := (mul_eq_zero_iff_left (by positivity)).1 (h4 (I * u.1, 0))
    rwa [mul_left_comm, ← normSq_eq_conj_mul_self, mul_comm, im_ofReal_mul, I_im, mul_one,
      normSq_eq_zero] at h6
  exact congrArg D (Prod.ext h5.symm h3.symm)

/-- The flow `Φ` runs along the kernel of the two-form, and in the plug the time grows with the
speed `χ`. -/
structure IsLineFlow (P : Plug o ι a b c μ β)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (χ : ℝ → ℝ) (Φ : ℝ → M → M) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Φ p.1 p.2
  map_zero (x : M) : Φ 0 x = x
  map_add (t t' : ℝ) (x : M) : Φ (t + t') x = Φ t (Φ t' x)
  pullback_extDeriv (t : ℝ) :
    pullback (𝓡 3) (𝓡 3) (Φ t) (extDeriv (𝓡 3) α) = extDeriv (𝓡 3) α
  hasDerivAt_time (t : ℝ) (x : M) (hx : Φ t x ∈ core β P.outer) :
    HasDerivAt (fun t => P.time (Φ t x)) (χ (P.time (Φ t x))) t
  apply_outer (z : ℂ) (r r' : ℝ) (h : ∀ t ∈ Ioo r r',
      (z, t) ∈ cylinder 1 0 3 \ cylinder (1 / 2) (1 / 2) (5 / 2) ∧ χ t = 1)
    (t t' : ℝ) (ht : t ∈ Ioo r r') (ht' : t' ∈ Ioo r r') :
    Φ (t' - t) (P.outer (β (z, t))) = P.outer (β (z, t'))

/-- **The flow along the lines** exists for speeds that vanish near the times of the zeros. -/
theorem IsPlugPair.exists_isLineFlow [T2Space M] [CompactSpace M] [CompactSpace X]
    [ConnectedSpace X] (h : IsPlugPair E P (s ^ 2 / (4 * π)) α η) (hs : 0 < s) (hβ : E.IsBox s β)
    (hβs : cylinder 1 0 3 ⊆ β.source) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (h1 : 1 ∉ tsupport χ)
    (h2 : 2 ∉ tsupport χ) : ∃ Φ, IsLineFlow P α χ Φ := by
  obtain ⟨v, hv, hvη⟩ := exists_kernelField h.isSmoothForm_coform h.isSmoothForm.extDeriv
    (hχ.contMDiff.comp P.contMDiff_time) fun x hx => by
      obtain ⟨w, hw⟩ := exists_basis_orientation_eq (o.toFun x)
      have hx' := tsupport_comp_subset_preimage χ P.contMDiff_time.continuous hx
      refine ⟨w, (h.sum_pos (by positivity) hβ.isSmoothChart hβs ?_ ?_ w hw).ne'⟩
      · rintro i rfl
        refine h1 ?_
        have h3 := P.time_lower i 0 (P.lower_source i)
        simp only [Prod.fst_zero, Prod.snd_zero, norm_zero] at h3
        rwa [mem_preimage, h3, zero_pow two_ne_zero, add_zero, sub_zero] at hx'
      · rintro i rfl
        refine h2 ?_
        have h3 := P.time_upper i 0 (P.upper_source i)
        simp only [Prod.fst_zero, Prod.snd_zero, norm_zero] at h3
        rwa [mem_preimage, h3, zero_pow two_ne_zero, add_zero, sub_zero] at hx'
  obtain ⟨Φ, hΦ, h0, hΦv, hadd, -, -, huniq⟩ := exists_contMDiff_flow hv isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => (hx (mem_univ x)).elim
  refine ⟨Φ, hΦ, h0, hadd, fun t => ?_, fun t x hx => ?_, fun z r r' hz t t' ht ht' => ?_⟩
  · have h3 := FurtherProofs.TautFoliation.pullback_eq_of_contraction (I := 𝓡 3)
      (Ψ := fun p : M × ℝ => Φ p.2 p.1) (hΦ.comp (contMDiff_snd.prodMk contMDiff_fst))
      h.isSmoothForm.extDeriv (extDeriv_extDeriv h.isSmoothForm) (isSmoothForm_zero (k := 1))
      CechDeRham.extDeriv_zero (fun x t w => ?_) t
    · simp only [h0] at h3
      exact h3.trans (pullback_id _)
    · refine Eq.trans (congrArg (extDeriv (𝓡 3) α (Φ t x)) (funext fun i => ?_))
        ((hvη (Φ t x)).2 (w 0))
      fin_cases i
      · exact (congrArg (fun A => A (1 : ℝ)) (hΦv x t).mfderiv).trans (one_smul ℝ _)
      · rfl
  · let A : ℝ →L[ℝ] ℝ := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time (Φ t x)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v (Φ t x)))
    have h3 : HasFDerivAt (fun t => P.time (Φ t x)) A t :=
      ((P.contMDiff_time.mdifferentiableAt (by simp)).hasMFDerivAt.comp t (hΦv x t)).hasFDerivAt
    refine h3.hasDerivAt.congr_deriv ?_
    rw [← Function.comp_apply (f := χ), ← (hvη (Φ t x)).1, h.coform_core _ hx]
    exact (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time (Φ t x)) (one_smul ℝ _)).trans
      (differential_apply (P.contMDiff_time.mdifferentiableAt (by simp)) _).symm
  · have h3 : IsMIntegralCurveOn (fun q => P.outer (β (z, q + t))) v (Ioo (r - t) (r' - t)) := by
      intro q hq
      have hp := hz (q + t) ⟨by linarith [hq.1], by linarith [hq.2]⟩
      have h4 : HasFDerivAt (fun q : ℝ => (z, q + t))
          ((1 : ℝ →L[ℝ] ℝ).smulRight ((0, 1) : ℂ × ℝ)) q :=
        ((hasDerivAt_const q z).prodMk ((hasDerivAt_id q).add_const t)).hasFDerivAt
      have h5 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (P.outer ∘ β) (z, q + t) _ :=
        ((P.isSmoothChart_outer.mdifferentiable.mdifferentiableAt
          (P.outer_mem_source hβs hp.1)).comp _
            (hβ.isSmoothChart.mdifferentiable.mdifferentiableAt (hβs hp.1.1))).hasMFDerivAt
      refine (h5.comp q h4.hasMFDerivAt).hasMFDerivWithinAt.congr_mfderiv ?_
      have h6 := h.eq_mfderiv hs hβ hβs hp.1 (v := v (P.outer (β (z, q + t))))
        (((hvη _).1.trans (congrArg χ (P.time_outer _ hp.1))).trans hp.2) (hvη _).2
      refine ContinuousLinearMap.ext fun (r : ℝ) => ?_
      exact (map_smul (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (P.outer ∘ β) (z, q + t)) r ((0, 1) : ℂ × ℝ)).trans
        (congrArg (fun v => r • v) h6)
    have h4 := huniq _ _ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩ h3 (t' - t)
      ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    rw [sub_add_cancel, zero_add] at h4
    exact h4.symm

end SeibergWitten.HeegaardPlug
