/-
Four-pointed spheres with nearly equal cross ratios are nearly conformally equivalent.
-/
import Canon.Lemmas.RiemannSurface.SphereGenus
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Boundary.Deformation
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Boundary.DegreeOne
import Canon.Lemmas.StableMappingClass.Moduli.Compact.PointMove
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Dimension
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The moduli of four-pointed spheres

A smooth four-pointed curve of genus zero is the sphere with the marks `0, 1, λ, ∞`.  A map of
the plane which moves `λ` a little and fixes `0`, `1` and a neighbourhood of infinity extends to
an almost conformal map of the sphere.  So these curves form a path connected set.

## Main results

* `contMDiff_onePointCongr`: such maps of the sphere.
* `isPathConnected_smooth_zero_four`.
-/

open Function Set Topology Filter RiemannSurface Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- **Maps of the sphere from maps of the plane.**  A smooth almost conformal homeomorphism of the
plane which is the identity off a compact set extends to one of the sphere fixing infinity. -/
theorem contMDiff_onePointCongr (τ : ℂ ≃ₜ ℂ) (hτ : ContDiff ℝ 1 τ) {ε : ℝ} (hε : 0 ≤ ε)
    (hd : HasDilatationLE τ univ ε) {K : Set ℂ} (hK : IsCompact K) (hfix : ∀ w ∉ K, τ w = w) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 τ.onePointCongr ∧
      HasDilatationLE τ.onePointCongr (univ : Set (OnePoint ℂ)) ε := by
  have hz : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) chartZero chartZero.source := fun x hx =>
    (mdifferentiableAt_atlas chartZero_mem_atlas hx).mdifferentiableWithinAt
  have hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((↑) : ℂ → OnePoint ℂ) := fun w => by
    have := mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) chartZero_mem_atlas
      (show w ∈ chartZero.target by simp [chartZero_target])
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun v => (chartZero_symm_apply v).symm)
  have hcR := contMDiff_real_of_mdifferentiable hc
  have hτR : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 τ := contMDiff_iff_contDiff.2 hτ
  have key : ∀ x, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 τ.onePointCongr x ∧
      HasDilatationLE τ.onePointCongr ({x} : Set (OnePoint ℂ)) ε := fun x => by
    induction x using OnePoint.rec with
    | infty =>
      have hev : ⇑τ.onePointCongr =ᶠ[𝓝 (OnePoint.infty : OnePoint ℂ)] id := by
        filter_upwards [(hK.image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds
          (show (OnePoint.infty : OnePoint ℂ) ∈ (((↑) : ℂ → OnePoint ℂ) '' K)ᶜ by simp)] with y hy
        induction y using OnePoint.rec with
        | infty => rfl
        | coe w => exact congrArg OnePoint.some (hfix w fun h => hy ⟨w, h, rfl⟩)
      refine ⟨contMDiffAt_id.congr_of_eventuallyEq hev, fun y hy L hL => ?_⟩
      obtain rfl := mem_singleton_iff.1 hy
      exact (hasDilatationLE_of_isOpenEmbedding (X := OnePoint ℂ) mdifferentiable_id
        IsOpenEmbedding.id {OnePoint.infty} hε) _ rfl L (hL.trans hev.mfderiv_eq)
    | coe w =>
      have hw : (w : OnePoint ℂ) ∈ chartZero.source := by simp [chartZero_source]
      have hev : ⇑τ.onePointCongr =ᶠ[𝓝 (w : OnePoint ℂ)]
          ((↑) : ℂ → OnePoint ℂ) ∘ τ ∘ chartZero := by
        filter_upwards [chartZero.open_source.mem_nhds hw] with y hy
        obtain ⟨v, rfl⟩ := chartZero_source ▸ hy
        rw [comp_apply, comp_apply, chartZero_coe]
        rfl
      have hzR : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 chartZero (w : OnePoint ℂ) :=
        (((contMDiffOn_real_of_mdifferentiableOn chartZero.open_source hz).of_le
          (by exact_mod_cast le_top)).contMDiffAt (chartZero.open_source.mem_nhds hw))
      refine ⟨((hcR _).comp _ ((hτR _).comp _ hzR)).congr_of_eventuallyEq hev, fun y hy L hL => ?_⟩
      obtain rfl := mem_singleton_iff.1 hy
      have d1 : HasDilatationLE chartZero {(w : OnePoint ℂ)} 0 :=
        hasDilatationLE_of_leftInverse le_rfl (g := ((↑) : ℂ → OnePoint ℂ))
          (fun y hy => (hz y (mem_singleton_iff.1 hy ▸ hw)).mdifferentiableAt
            (chartZero.open_source.mem_nhds (mem_singleton_iff.1 hy ▸ hw)))
          (fun y _ => hc _) fun y hy => by
            filter_upwards [chartZero.open_source.mem_nhds
              (mem_singleton_iff.1 hy ▸ hw : y ∈ chartZero.source)] with v hv
            exact chartZero.left_inv hv
      have dz : ∀ y ∈ ({(w : OnePoint ℂ)} : Set (OnePoint ℂ)),
          MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) chartZero y := fun y hy =>
        mem_singleton_iff.1 hy ▸ hzR.mdifferentiableAt one_ne_zero
      have d12 : HasDilatationLE (τ ∘ chartZero) {(w : OnePoint ℂ)} ε := by
        simpa using HasDilatationLE.comp (hd.mono (subset_univ _) le_rfl) d1 dz
          (fun y _ => (hτR _).mdifferentiableAt one_ne_zero) (by simp)
      have d123 : HasDilatationLE (((↑) : ℂ → OnePoint ℂ) ∘ τ ∘ chartZero)
          {(w : OnePoint ℂ)} ε := by
        simpa using HasDilatationLE.comp (δ := 0) (hasDilatationLE_of_isOpenEmbedding hc
          OnePoint.isOpenEmbedding_coe _ le_rfl) d12
          (fun y hy => ((hτR _).mdifferentiableAt one_ne_zero).comp y (dz y hy))
          (fun y _ => (hcR _).mdifferentiableAt one_ne_zero) (by simp)
      exact d123 _ rfl L (hL.trans hev.mfderiv_eq)
  exact ⟨fun x => (key x).1, fun x _ => (key x).2 x rfl⟩

/-- The marks of the model sphere with parameter `t`. -/
def sphereMarks (t : ℂ) : Fin 4 → OnePoint ℂ :=
  ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (t : OnePoint ℂ), OnePoint.infty]

/-- A four-pointed curve of genus zero is the sphere with the marks `0, 1, t, ∞`. -/
def IsSphereCurve (C : StableNodalCurve 0 4) (t : ℂ) : Prop :=
  C.nodes = 0 ∧ ∃ e : Biholomorph C.carrier (OnePoint ℂ),
    ∀ i, e.toEquiv (C.mark i) = sphereMarks t i

/-- An affine change of a function with one simple pole has one. -/
theorem order_affine {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    {f : X → ℂ} {p : X} (hf : RiemannSurface.MeromorphicOn f univ)
    (hp : RiemannSurface.order f p = ((-1 : ℤ) : WithTop ℤ)) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    RiemannSurface.MeromorphicOn (fun x => a * (f x + b)) univ ∧
      RiemannSurface.order (fun x => a * (f x + b)) p = ((-1 : ℤ) : WithTop ℤ) := by
  classical
  have hp' : meromorphicOrderAt (f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) = ((-1 : ℤ) : WithTop ℤ) :=
    hp
  refine ⟨fun x hx => (MeromorphicAt.const a _).mul ((hf x hx).add (MeromorphicAt.const b _)), ?_⟩
  show meromorphicOrderAt ((fun _ => a) * ((f ∘ (chartAt ℂ p).symm) + fun _ => b)) _ = _
  rw [meromorphicOrderAt_mul (MeromorphicAt.const a _)
    ((hf p trivial).add (MeromorphicAt.const b _)), meromorphicOrderAt_const, if_neg ha, zero_add,
    meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const _ _), hp']
  refine lt_of_lt_of_le ?_ analyticAt_const.meromorphicOrderAt_nonneg
  rw [hp']
  exact WithTop.coe_lt_coe.2 (by norm_num)

/-- **Every smooth four-pointed curve of genus zero is a sphere curve.** -/
theorem exists_isSphereCurve (C : StableNodalCurve 0 4) (hC : C.nodes = 0) :
    ∃ t ∈ ({0, 1} : Set ℂ)ᶜ, IsSphereCurve C t := by
  have := C.compactSpace
  have := connectedSpace_carrier_of_nodes_eq_zero C hC
  have h0 : Module.finrank ℂ (holomorphicOneForms C.carrier) = 0 := by
    rw [finrank_holomorphicOneForms, genus_carrier_of_nodes_eq_zero hC]
  have hvan : ∀ θ ∈ holomorphicOneForms C.carrier,
      θ ⟨chartAt ℂ (C.mark 3), chart_mem_atlas ℂ _⟩ (chartAt ℂ (C.mark 3) (C.mark 3)) = 0 :=
    fun θ hθ => by
      have := Module.finrank_zero_iff.1 h0
      have h : θ = 0 :=
        congrArg Subtype.val (Subsingleton.elim (⟨θ, hθ⟩ : holomorphicOneForms C.carrier) 0)
      simp [h]
  obtain ⟨f, hf, hfd, hfp⟩ := exists_order_eq_neg_one hvan
  have hne : ∀ i : Fin 4, i ≠ 3 → C.mark i ≠ C.mark 3 := fun i hi h => hi (C.injective_mark h)
  have hinj : ∀ i j : Fin 4, i ≠ 3 → j ≠ 3 → f (C.mark i) = f (C.mark j) → i = j :=
    fun i j hi hj h => C.injective_mark ((existsUnique_eq_of_order_eq_neg_one hf hfd hfp _).unique
      ⟨hne i hi, h⟩ ⟨hne j hj, rfl⟩)
  set a := (f (C.mark 1) - f (C.mark 0))⁻¹
  have hd : f (C.mark 1) - f (C.mark 0) ≠ 0 := sub_ne_zero.2 fun h =>
    absurd (hinj 1 0 (by decide) (by decide) h) (by decide)
  obtain ⟨hm, ho⟩ := order_affine hf hfp (inv_ne_zero hd) (-f (C.mark 0))
  obtain ⟨e, he, hef⟩ := exists_biholomorph_sphere hm
    (fun x hx => mdifferentiableAt_const.mul ((hfd x hx).add mdifferentiableAt_const)) ho
  refine ⟨a * (f (C.mark 2) + -f (C.mark 0)), ?_, hC, e, fun i => ?_⟩
  · simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨mul_ne_zero (inv_ne_zero hd) fun h => ?_, fun h => ?_⟩
    · exact absurd (hinj 2 0 (by decide) (by decide) (by linear_combination h)) (by decide)
    · refine absurd (hinj 2 1 (by decide) (by decide) ?_) (by decide)
      rw [show a = (f (C.mark 1) - f (C.mark 0))⁻¹ from rfl, inv_mul_eq_iff_eq_mul₀ hd] at h
      linear_combination h
  · fin_cases i
    · simp [sphereMarks, hef _ (hne 0 (by decide))]
    · simp only [sphereMarks, hef _ (hne 1 (by decide)), Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_zero, OnePoint.coe_eq_coe]
      rw [← sub_eq_add_neg, inv_mul_cancel₀ hd]
    · simp [sphereMarks, hef _ (hne 2 (by decide)), a]
    · simpa [sphereMarks] using he

/-- Every parameter has a sphere curve. -/
theorem exists_sphereCurve {t : ℂ} (ht : t ∈ ({0, 1} : Set ℂ)ᶜ) :
    ∃ C : StableNodalCurve 0 4, IsSphereCurve C t := by
  obtain ⟨ht0, ht1⟩ : t ≠ 0 ∧ t ≠ 1 := by simpa using ht
  have hinj : Injective (sphereMarks t) := fun i j h => by
    fin_cases i <;> fin_cases j <;>
      simp [sphereMarks, ht0, ht1, Ne.symm ht0, Ne.symm ht1] at h ⊢
  obtain ⟨C, e, hC, hm⟩ := exists_smooth_of_connected (g := 0)
    (genus_eq_zero_of_homeomorph (Homeomorph.refl _)) (by norm_num) (sphereMarks t) hinj
  refine ⟨C, hC, biholSymm e, fun i => ?_⟩
  rw [hm]
  exact e.toEquiv.symm_apply_apply _

/-- **The smooth four-pointed curves of genus zero form a path connected set.** -/
theorem isPathConnected_smooth_zero_four :
    IsPathConnected {x : StableNodalCurve.Moduli 0 4 |
      ∃ C : StableNodalCurve 0 4, C.nodes = 0 ∧ StableNodalCurve.Moduli.mk C = x} := by
  refine isPathConnected_smooth_of_parameter (S := ({0, 1} : Set ℂ)ᶜ) (R := IsSphereCurve)
    ((Set.toFinite _).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)) (fun _ _ h => h.1)
    exists_isSphereCurve (fun t ht => exists_sphereCurve ht) fun C t ht ⟨hC, eC, heC⟩ ε hε => ?_
  obtain ⟨ht0, ht1⟩ : t ≠ 0 ∧ t ≠ 1 := by simpa using ht
  let p : Fin 3 → ℂ := ![0, 1, t]
  set m := min 1 (min ‖t‖ ‖t - 1‖)
  have hm : 0 < m :=
    lt_min one_pos (lt_min (norm_pos_iff.2 ht0) (norm_pos_iff.2 (sub_ne_zero.2 ht1)))
  have hη : 0 < m / 5 := by positivity
  have hsep : ∀ i j, i ≠ j → m ≤ dist (p i) (p j) := fun i j hij => by
    have h1 : m ≤ 1 := min_le_left _ _
    have h2 : m ≤ ‖t‖ := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : m ≤ ‖t - 1‖ := (min_le_right _ _).trans (min_le_right _ _)
    fin_cases i <;> fin_cases j <;> simp [p, dist_eq_norm, norm_sub_rev (1 : ℂ) t] at hij ⊢ <;>
      assumption
  obtain ⟨T, hT⟩ := exists_pointMove p hη fun i j hij =>
    Metric.closedBall_disjoint_closedBall (by linarith [hsep i j hij])
  obtain ⟨δ, hδ, hTδ⟩ := hT ε hε
  filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds t hδ), self_mem_nhdsWithin]
    with t' ht' _ D ⟨hD, eD, heD⟩
  obtain ⟨τ, -, hτs, hτd, hτp, hτK, -⟩ := hTδ ![0, 1, t'] fun i => by
    fin_cases i <;> simp [p, hδ.le]
    rw [← dist_eq_norm]
    exact ht'
  obtain ⟨hS, hSd⟩ := contMDiff_onePointCongr τ (hτs.of_le (by simp)) hε.le hτd
    (K := ⋃ i, Metric.closedBall (p i) (2 * (m / 5)))
    (isCompact_iUnion fun i => isCompact_closedBall _ _)
    fun w hw => hτK w fun i => by
      simp only [mem_iUnion, Metric.mem_closedBall, not_exists, not_le, dist_eq_norm] at hw
      exact (hw i).le
  let hC' := biholHomeomorph eC
  let hD' := (biholHomeomorph eD).symm
  refine isDeformationWithin_of_homeomorph hC hD ((hC'.trans τ.onePointCongr).trans hD') ?_ ?_
    (fun i => ?_) _
  · exact (contMDiff_real_of_mdifferentiable eD.mdifferentiable_invFun).comp
      (hS.comp (contMDiff_real_of_mdifferentiable eC.mdifferentiable_toFun))
  · have dC : ∀ x, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) eC.toEquiv x := fun x =>
      (contMDiff_real_of_mdifferentiable eC.mdifferentiable_toFun x).mdifferentiableAt one_ne_zero
    have dS : ∀ x, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) τ.onePointCongr x := fun x =>
      (hS x).mdifferentiableAt one_ne_zero
    have h1 : HasDilatationLE (τ.onePointCongr ∘ eC.toEquiv) univ ε := by
      simpa using HasDilatationLE.comp (ε := 0) (hSd.mono (subset_univ _) le_rfl)
        (hasDilatationLE_of_isOpenEmbedding eC.mdifferentiable_toFun
          (biholHomeomorph eC).isOpenEmbedding univ le_rfl) (fun x _ => dC x) (fun x _ => dS _)
        (by simp)
    have h2 : HasDilatationLE (eD.toEquiv.symm ∘ τ.onePointCongr ∘ eC.toEquiv) univ ε := by
      simpa using HasDilatationLE.comp (δ := 0) (hasDilatationLE_of_isOpenEmbedding
        eD.mdifferentiable_invFun (biholHomeomorph eD).symm.isOpenEmbedding _ le_rfl) h1
        (fun x _ => (dS _).comp x (dC x))
        (fun x _ => (contMDiff_real_of_mdifferentiable eD.mdifferentiable_invFun _
          ).mdifferentiableAt one_ne_zero) (by simp)
    exact h2
  · show eD.toEquiv.symm (τ.onePointCongr (eC.toEquiv (C.mark i))) = D.mark i
    rw [heC, Equiv.symm_apply_eq, heD]
    have hfix : ∀ j, τ (p j) = ![0, 1, t'] j := fun j => by
      rw [hτp j _ (Metric.mem_closedBall_self hη.le)]
      ring
    have h0 := hfix 0
    have h1 := hfix 1
    have h2 := hfix 2
    simp [p] at h0 h1 h2
    have hcoe : ∀ v : ℂ, τ.onePointCongr v = (τ v : OnePoint ℂ) := fun _ => rfl
    fin_cases i <;> simp [sphereMarks, hcoe, h0, h1, h2]

end StableMappingClass.Moduli
