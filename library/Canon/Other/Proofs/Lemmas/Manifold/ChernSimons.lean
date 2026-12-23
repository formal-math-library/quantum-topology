import Canon.Other.Proofs.Manifold.ChernSimons
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Algebra.Support

/-!
# Independence of choices in the Chern–Simons functional

The density of the Chern–Simons form is multiplied by the Jacobian determinant under a change of
coordinates, so the integral defined with positive parametrisations and a partition of unity does
not depend on them.
-/

noncomputable section

open Module Set Filter
open scoped Topology ContDiff

namespace Canon.ChernSimonsForm

variable {n : ℕ}

theorem perm_univ : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
    {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
      Equiv.swap 1 2 * Equiv.swap 0 1} := by
  decide

theorem alternation_apply (R : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℝ) * R (π 0) (π 1) (π 2) =
      R 0 1 2 + R 1 2 0 + R 2 0 1 - R 1 0 2 - R 2 1 0 - R 0 2 1 := by
  rw [perm_univ, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp [Equiv.swap_apply_def]
  ring

theorem alternation_pullback (T : Fin 3 → Fin 3 → Fin 3 → ℝ) (c : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℝ) *
        ∑ j, ∑ k, ∑ l, c j (π 0) * c k (π 1) * c l (π 2) * T j k l =
      c.det * ∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℝ) * T (π 0) (π 1) (π 2) := by
  rw [alternation_apply fun a b d ↦ ∑ j, ∑ k, ∑ l, c j a * c k b * c l d * T j k l,
    alternation_apply T, Matrix.det_fin_three]
  simp only [Fin.sum_univ_three]
  ring

theorem alternation_symm (R : Fin 3 → Fin 3 → Fin 3 → ℝ) (h : ∀ i j k, R i j k = R i k j) :
    ∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℝ) * R (π 0) (π 1) (π 2) = 0 := by
  rw [alternation_apply, h 0 2 1, h 1 2 0, h 2 1 0]
  ring

theorem expand {M : Type*} [AddCommGroup M] [Module ℝ M] (B : (Fin 3 → ℝ) →ₗ[ℝ] M)
    (v : Fin 3 → ℝ) : B v = ∑ j, v j • B (coordinateVector j) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  rw [map_sum]
  simp [map_smul]

/-- The transformation of the density under a change of coordinates. -/
theorem density_comp (b : (Fin 3 → ℝ) → (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (φ : (Fin 3 → ℝ) → Fin 3 → ℝ) (t : Fin 3 → ℝ) (hφ : ContDiffAt ℝ 2 φ t)
    (hb : ∀ v i j, DifferentiableAt ℝ (fun z ↦ b z v i j) (φ t))
    (a : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (ha : ∀ᶠ z in 𝓝 t, ∀ v, a z v = b (φ z) (fderiv ℝ φ z v)) :
    chernSimonsDensity a t =
      (fderiv ℝ φ t).det * chernSimonsDensity (fun z v ↦ b z v) (φ t) := by
  set c : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun j k ↦
    fderiv ℝ φ t (coordinateVector k) j with hc
  set H : Fin 3 → Fin 3 → Fin 3 → ℝ :=
    fun j p q ↦ fderiv ℝ (fderiv ℝ φ) t (coordinateVector p) (coordinateVector q) j with hH
  have hdet : (fderiv ℝ φ t).det = c.det := by
    show LinearMap.det _ = _
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3))]
    rfl
  have hval : ∀ p, a t (coordinateVector p) = ∑ j, c j p • b (φ t) (coordinateVector j) :=
    fun p ↦ by
    rw [ha.self_of_nhds, expand (b (φ t))]
    rfl
  have hφ1 : ∀ᶠ z in 𝓝 t, DifferentiableAt ℝ φ z :=
    (hφ.eventually (by decide)).mono fun z hz ↦ hz.differentiableAt (by decide)
  have hsec : DifferentiableAt ℝ (fderiv ℝ φ) t :=
    (hφ.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hder : ∀ p q, directionalDerivative a t (coordinateVector p) (coordinateVector q) =
      ∑ j, H j p q • b (φ t) (coordinateVector j) +
        ∑ j, ∑ l, (c l p * c j q) • directionalDerivative (fun z v ↦ b z v) (φ t)
          (coordinateVector l) (coordinateVector j) := by
    intro p q
    ext i k
    have e : (fun z ↦ a z (coordinateVector q) i k) =ᶠ[𝓝 t] fun z ↦
        ∑ j, fderiv ℝ φ z (coordinateVector q) j • b (φ z) (coordinateVector j) i k := by
      filter_upwards [ha] with z hz
      rw [hz, expand (b (φ z))]
      simp [Matrix.sum_apply]
    have h1 : ∀ j, HasFDerivAt (fun z ↦ fderiv ℝ φ z (coordinateVector q) j)
        (((ContinuousLinearMap.proj j).comp
          (ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) (coordinateVector q))).comp
            (fderiv ℝ (fderiv ℝ φ) t)) t := fun j ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
          (ContinuousLinearMap.apply ℝ (Fin 3 → ℝ)
            (coordinateVector q))).hasFDerivAt.comp t hsec.hasFDerivAt
    have h2 : ∀ j, HasFDerivAt (fun z ↦ b (φ z) (coordinateVector j) i k)
        ((fderiv ℝ (fun z ↦ b z (coordinateVector j) i k) (φ t)).comp (fderiv ℝ φ t)) t := fun j ↦
      (hb _ i k).hasFDerivAt.comp t hφ1.self_of_nhds.hasFDerivAt
    have h3 := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (h1 j).fun_smul (h2 j)
    have h4 : ∀ L : (Fin 3 → ℝ) →L[ℝ] ℂ, L (fderiv ℝ φ t (coordinateVector p)) =
        ∑ l, c l p • L (coordinateVector l) := fun L ↦ by
      simpa [hc] using expand L.toLinearMap (fderiv ℝ φ t (coordinateVector p))
    simp only [directionalDerivative, Matrix.of_apply, e.fderiv_eq, h3.fderiv, Matrix.add_apply,
      Matrix.sum_apply, Matrix.smul_apply]
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply]
    simp [h4, hH, hc, Finset.sum_add_distrib, Finset.smul_sum, Complex.real_smul]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have hsym : ∀ j p q, H j p q = H j q p := fun j p q ↦
    congrFun ((hφ.isSymmSndFDerivAt (by simp)).eq _ _) j
  set T : Fin 3 → Fin 3 → Fin 3 → ℝ := fun j k l ↦
    (Matrix.trace (b (φ t) (coordinateVector j) * directionalDerivative (fun z v ↦ b z v) (φ t)
      (coordinateVector k) (coordinateVector l))).re +
    2 / 3 * (Matrix.trace (b (φ t) (coordinateVector j) * b (φ t) (coordinateVector k) *
      b (φ t) (coordinateVector l))).re with hT
  set R : Fin 3 → Fin 3 → Fin 3 → ℝ := fun p q r ↦
    ∑ j, ∑ k, c j p * H k q r *
      (Matrix.trace (b (φ t) (coordinateVector j) * b (φ t) (coordinateVector k))).re with hR
  have hterm : ∀ π : Equiv.Perm (Fin 3),
      (Matrix.trace (a t (coordinateVector (π 0)) *
          directionalDerivative a t (coordinateVector (π 1)) (coordinateVector (π 2)) +
        (2 / 3 : ℂ) • (a t (coordinateVector (π 0)) * a t (coordinateVector (π 1)) *
          a t (coordinateVector (π 2))))).re =
        R (π 0) (π 1) (π 2) + ∑ j, ∑ k, ∑ l, c j (π 0) * c k (π 1) * c l (π 2) * T j k l := by
    intro π
    simp only [hval, hder, Fin.sum_univ_three, hR, hT]
    simp [mul_add, add_mul, Matrix.trace_add, Matrix.trace_smul, smul_smul, Complex.add_re]
    ring
  have h0 := alternation_symm R fun p q r ↦ by simp only [hR, hsym _ q r]
  rw [chernSimonsDensity, hdet]
  simp only [hterm, mul_add, Finset.sum_add_distrib, h0, zero_add, alternation_pullback]
  congr 1
  unfold chernSimonsDensity
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp [hT, Matrix.trace_add, Matrix.trace_smul, Complex.mul_re]

end Canon.ChernSimonsForm

open MeasureTheory
open scoped Manifold

namespace Canon

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

namespace IsPositiveParametrisation

variable {o : ManifoldOrientation I M} {U U' : Set (Fin 3 → ℝ)} {g g' : (Fin 3 → ℝ) → M}

theorem injective_mfderiv (hg : IsPositiveParametrisation o U g) {t : Fin 3 → ℝ} (ht : t ∈ U) :
    Function.Injective (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I g t) := by
  obtain ⟨h, f, hf, -, hpos⟩ := hg.isPositiveFrame t ht
  have hli : LinearIndependent ℝ fun k ↦
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I g t (coordinateVector (Fin.cast h k)) : E) := by
    by_contra hdep
    exact hpos.ne' (f.map_linearDependent _ hdep)
  have hb := linearIndependent_equiv (finCongr h) |>.mp
    (show LinearIndependent ℝ ((fun j ↦ (mfderiv 𝓘(ℝ, Fin 3 →
      ℝ) I g t (coordinateVector j) : E)) ∘ finCongr h) from hli)
  refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
  have := Fintype.linearIndependent_iff.mp hb v ?_
  · exact funext this
  · exact (ChernSimonsForm.expand (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I g t : (Fin 3 →
      ℝ) →L[ℝ] E).toLinearMap v).symm.trans hv

theorem contMDiffAt (hg : IsPositiveParametrisation o U g) {t : Fin 3 → ℝ} (ht : t ∈ U) :
    ContMDiffAt 𝓘(ℝ, Fin 3 → ℝ) I ∞ g t :=
  hg.contMDiffOn.contMDiffAt (hg.isOpen.mem_nhds ht)

theorem contDiffAt_chart (hg : IsPositiveParametrisation o U g) {t : Fin 3 → ℝ} (ht : t ∈ U) :
    ContDiffAt ℝ ∞ (extChartAt I (g t) ∘ g) t := by
  have := (contMDiffAt_iff.mp (hg.contMDiffAt ht)).2
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id,
    modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ, id_eq] at this
  exact this

theorem fderiv_chart (hg : IsPositiveParametrisation o U g) {t : Fin 3 → ℝ} (ht : t ∈ U) :
    fderiv ℝ (extChartAt I (g t) ∘ g) t = (mfderiv 𝓘(ℝ,
      Fin 3 → ℝ) I g t : (Fin 3 → ℝ) →L[ℝ] E) := by
  rw [((hg.contMDiffAt ht).mdifferentiableAt (by simp)).mfderiv]
  simp [writtenInExtChartAt, fderivWithin_univ]
  rfl

/-- In the preferred chart the parametrisation has an invertible strict derivative. -/
theorem exists_strict_chart (hg : IsPositiveParametrisation o U g) {t : Fin 3 → ℝ} (ht : t ∈ U) :
    ∃ L : (Fin 3 → ℝ) ≃L[ℝ] E,
      HasStrictFDerivAt (extChartAt I (g t) ∘ g) (L : (Fin 3 → ℝ) →L[ℝ] E) t ∧
        ∀ v, L v = mfderiv 𝓘(ℝ, Fin 3 → ℝ) I g t v := by
  obtain ⟨h, -⟩ := hg.isPositiveFrame t ht
  set D : (Fin 3 → ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, Fin 3 → ℝ) I g t
  let e := (LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap (hg.injective_mfderiv ht)
    (by simp [h])).toContinuousLinearEquiv
  refine ⟨e, ?_, fun v ↦ rfl⟩
  have := (hg.contDiffAt_chart ht).hasStrictFDerivAt (by simp)
  rw [hg.fderiv_chart ht] at this
  exact this

theorem isOpen_image (hg : IsPositiveParametrisation o U g) : IsOpen (g '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨L, hL, -⟩ := hg.exists_strict_chart ht
  have hs : U ∩ g ⁻¹' (extChartAt I (g t)).source ∈ 𝓝 t :=
    inter_mem (hg.isOpen.mem_nhds ht) ((hg.contMDiffAt ht).continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds _))
  have h1 := image_mem_map (m := extChartAt I (g t) ∘ g) hs
  rw [hL.map_nhds_eq_of_equiv] at h1
  have h1' : _ ∈ 𝓝[range I] ((extChartAt I (g t) ∘ g) t) := mem_nhdsWithin_of_mem_nhds h1
  have h2 := image_mem_map (m := (extChartAt I (g t)).symm) h1'
  rw [Function.comp_apply, map_extChartAt_symm_nhdsWithin_range] at h2
  refine mem_of_superset h2 ?_
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact ⟨z, hz.1, ((extChartAt I (g t)).left_inv hz.2).symm⟩

/-- The change of parameters from `g` to `g'`. -/
def change (g : (Fin 3 → ℝ) → M) (g' : (Fin 3 → ℝ) → M) (U' : Set (Fin 3 → ℝ)) :
    (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  Function.invFunOn g' U' ∘ g

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
theorem change_mem {t : Fin 3 → ℝ} (ht : t ∈ U ∩ g ⁻¹' (g' '' U')) :
    change g g' U' t ∈ U' ∧ g' (change g g' U' t) = g t :=
  ⟨Function.invFunOn_mem ht.2, Function.invFunOn_eq ht.2⟩

variable (hg : IsPositiveParametrisation o U g) (hg' : IsPositiveParametrisation o U' g')
include hg hg'

theorem isOpen_overlap : IsOpen (U ∩ g ⁻¹' (g' '' U')) :=
  hg.contMDiffOn.continuousOn.isOpen_inter_preimage hg.isOpen hg'.isOpen_image

theorem change_eventuallyEq {t : Fin 3 → ℝ} (ht : t ∈ U ∩ g ⁻¹' (g' '' U')) :
    ∀ᶠ z in 𝓝 t, g' (change g g' U' z) = g z :=
  mem_of_superset ((isOpen_overlap hg hg').mem_nhds ht) fun _ hz ↦ (change_mem hz).2

theorem contDiffAt_change {t : Fin 3 → ℝ} (ht : t ∈ U ∩ g ⁻¹' (g' '' U')) :
    ContDiffAt ℝ ∞ (change g g' U') t := by
  obtain ⟨hu, hgu⟩ := change_mem ht
  set u := change g g' U' t
  obtain ⟨L, hL, -⟩ := hg'.exists_strict_chart hu
  set F := extChartAt I (g' u) ∘ g'
  have hF : ContDiffAt ℝ ∞ F u := hg'.contDiffAt_chart hu
  let ψ := hF.localInverse hL.hasFDerivAt (by simp)
  have hGt : extChartAt I (g' u) (g t) = F u := by simp [F, hgu]
  have hG : ContDiffAt ℝ ∞ (extChartAt I (g' u) ∘ g) t := by
    rw [hgu]; exact hg.contDiffAt_chart ht.1
  have hψ : ContDiffAt ℝ ∞ ψ (F u) := hF.to_localInverse hL.hasFDerivAt (by simp)
  refine ((hGt ▸ hψ).comp t hG).congr_of_eventuallyEq ?_
  have hψu : ψ (F u) = u := hF.localInverse_apply_image hL.hasFDerivAt (by simp)
  have hcont : Tendsto (ψ ∘ (extChartAt I (g' u) ∘ g)) (𝓝 t) (𝓝 u) := by
    have := ((hGt ▸ hψ).comp t hG).continuousAt
    rw [ContinuousAt, Function.comp_apply, Function.comp_apply, hGt, hψu] at this
    exact this
  have h1 : ∀ᶠ z in 𝓝 t, ψ (extChartAt I (g' u) (g z)) ∈ U' ∩ g' ⁻¹' (extChartAt I (g' u)).source :=
    hcont (inter_mem (hg'.isOpen.mem_nhds hu) ((hg'.contMDiffAt hu).continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds _)))
  have h2 : ∀ᶠ z in 𝓝 t, g z ∈ (extChartAt I (g' u)).source :=
    (hg.contMDiffAt ht.1).continuousAt.preimage_mem_nhds (hgu ▸ extChartAt_source_mem_nhds _)
  have h3 : ∀ᶠ z in 𝓝 t, F (ψ (extChartAt I (g' u) (g z))) = extChartAt I (g' u) (g z) :=
    (show Tendsto (extChartAt I (g' u) ∘ g) (𝓝 t) (𝓝 (F u)) from hGt ▸ hG.continuousAt.tendsto)
      hL.eventually_right_inverse
  filter_upwards [h1, h2, h3, (isOpen_overlap hg hg').mem_nhds ht] with z hz1 hz2 hz3 hz
  obtain ⟨hm, he⟩ := change_mem hz
  refine hg'.injOn hm hz1.1 (he.trans ?_)
  exact (extChartAt I (g' u)).injOn hz2 hz1.2 hz3.symm

theorem mfderiv_change {t : Fin 3 → ℝ} (ht : t ∈ U ∩ g ⁻¹' (g' '' U')) (v : Fin 3 → ℝ) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) I g t v =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) I g' (change g g' U' t) (fderiv ℝ (change g g' U') t v) := by
  obtain ⟨hu, -⟩ := change_mem ht
  have hφ := ((contDiffAt_change hg hg' ht).differentiableAt (by simp)).mdifferentiableAt
  have := (((hg'.contMDiffAt hu).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    hφ.hasMFDerivAt).congr_of_eventuallyEq ((change_eventuallyEq hg hg' ht).mono fun z hz ↦ hz.symm)
  rw [this.mfderiv, mfderiv_eq_fderiv]
  rfl

theorem det_change_pos {t : Fin 3 → ℝ} (ht : t ∈ U ∩ g ⁻¹' (g' '' U')) :
    0 < (fderiv ℝ (change g g' U') t).det := by
  obtain ⟨hu, hgu⟩ := change_mem ht
  obtain ⟨h, hp⟩ := hg.isPositiveFrame t ht.1
  obtain ⟨h', hp'⟩ := hg'.isPositiveFrame _ hu
  obtain ⟨f, hf, hor, hpos⟩ := hp'
  rw [hgu] at hor
  rw [← hor] at hp
  replace hp := (isPositiveFrame_rayOfNeZero hf).mp hp
  set D : (Fin 3 → ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, Fin 3 → ℝ) I g' (change g g' U' t)
  set P := fderiv ℝ (change g g' U') t
  let b := (Pi.basisFun ℝ (Fin 3)).reindex (finCongr h).symm
  have e : f (fun k ↦ D (P (b k))) = P.det * f (fun k ↦ D (b k)) := by
    have hh := AlternatingMap.eq_smul_basis_det b (f.compLinearMap D.toLinearMap)
    have h2 := DFunLike.congr_fun hh (fun k ↦ P (b k))
    simp only [AlternatingMap.smul_apply, smul_eq_mul, AlternatingMap.compLinearMap_apply,
      ContinuousLinearMap.coe_coe] at h2
    rw [show (fun k ↦ P (b k)) = P.toLinearMap ∘ b from rfl, b.det_comp, b.det_self, mul_one] at h2
    simpa [mul_comm, Function.comp_def] using h2
  have hb : ∀ k, b k = coordinateVector (Fin.cast h k) := fun k ↦ by simp [b]
  have hp2 : 0 < f (fun k ↦ D (P (b k))) := by
    simp only [hb, mfderiv_change hg hg' ht] at hp ⊢
    exact hp
  have hpos' : 0 < f (fun k ↦ D (b k)) := by
    simp only [hb]
    exact hpos
  rw [e] at hp2
  exact (pos_iff_pos_of_mul_pos hp2).mpr hpos'

end IsPositiveParametrisation

open IsPositiveParametrisation

variable {A : MatrixOneForm I M n} {o : ManifoldOrientation I M}
  {U U' : Set (Fin 3 → ℝ)} {g g' : (Fin 3 → ℝ) → M}

/-- The pullback as linear maps in the vector. -/
def pullbackLinear (A : MatrixOneForm I M n) (g : (Fin 3 → ℝ) → M) (z : Fin 3 → ℝ) :
    (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  (A (g z)).comp (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I g z).toLinearMap

theorem pullback_eq_chart (hg : IsPositiveParametrisation o U g) {t : Fin 3 → ℝ} (ht : t ∈ U) :
    ∀ᶠ z in 𝓝 t, (extChartAt I (g t)).target ∈ 𝓝 (extChartAt I (g t) (g z)) ∧
      ∀ v, A.pullback g z v = A.pullback (extChartAt I (g t)).symm (extChartAt I (g t) (g z))
        (fderiv ℝ (extChartAt I (g t) ∘ g) z v) := by
  obtain ⟨L, hL, -⟩ := hg.exists_strict_chart ht
  set F := extChartAt I (g t) ∘ g
  have hs : U ∩ g ⁻¹' (extChartAt I (g t)).source ∈ 𝓝 t :=
    inter_mem (hg.isOpen.mem_nhds ht) ((hg.contMDiffAt ht).continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds _))
  have h1 : (extChartAt I (g t)).target ∈ 𝓝 (F t) := by
    rw [← hL.map_nhds_eq_of_equiv]
    exact mem_of_superset (image_mem_map hs) (image_subset_iff.2 fun z hz ↦
      (extChartAt I (g t)).map_source hz.2)
  filter_upwards [hL.hasFDerivAt.continuousAt (eventually_mem_nhds_iff.2 h1),
    eventually_mem_nhds_iff.2 hs,
    ((hg.contDiffAt_chart ht).of_le (m := 1) (WithTop.coe_le_coe.mpr le_top)).eventually
      (by simp)] with z hz hzs hF
  refine ⟨hz, fun v ↦ ?_⟩
  have hzs' := mem_of_mem_nhds hzs
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I (g t)).symm (F z) :=
    (mdifferentiableWithinAt_extChartAt_symm (mem_of_mem_nhds hz)).mdifferentiableAt
      (mem_of_superset hz (extChartAt_target_subset_range _))
  have hFd : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, E) F z :=
    (hF.differentiableAt (by simp)).mdifferentiableAt
  have hcomp := (hsymm.hasMFDerivAt.comp z hFd.hasMFDerivAt).congr_of_eventuallyEq
    (mem_of_superset hzs fun w hw ↦ ((extChartAt I (g t)).left_inv hw.2).symm)
  show A (g z) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I g z v) =
    A ((extChartAt I (g t)).symm (F z)) (mfderiv 𝓘(ℝ, E) I (extChartAt I (g t)).symm (F z)
      (fderiv ℝ F z v))
  rw [hcomp.mfderiv, ← mfderiv_eq_fderiv, show (extChartAt I (g t)).symm (F z) = g z from
    (extChartAt I (g t)).left_inv hzs'.2]
  rfl

variable [BoundarylessManifold I M]

theorem contDiffOn_pullback (hA : IsSUConnection A) (hg : IsPositiveParametrisation o U g)
    (v : Fin 3 → ℝ) (i j : Fin n) : ContDiffOn ℝ ∞ (fun z ↦ A.pullback g z v i j) U := by
  intro t ht
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨L, hL, -⟩ := hg.exists_strict_chart ht
  set F := extChartAt I (g t) ∘ g
  have hF : ContDiffAt ℝ ∞ F t := hg.contDiffAt_chart ht
  have hev := pullback_eq_chart (A := A) hg ht
  let b := Module.finBasis ℝ E
  have e : (fun z ↦ A.pullback g z v i j) =ᶠ[𝓝 t] fun z ↦ ∑ k,
      b.coord k (fderiv ℝ F z v) • A.pullback (extChartAt I (g t)).symm (F z) (b k) i j := by
    filter_upwards [hev] with z hz
    rw [hz.2 v]
    let Φ : E →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ := (A ((extChartAt I (g t)).symm (F z))).comp
      (mfderiv 𝓘(ℝ, E) I (extChartAt I (g t)).symm (F z)).toLinearMap
    show Φ (fderiv ℝ F z v) i j = ∑ k, b.coord k (fderiv ℝ F z v) • Φ (b k) i j
    conv_lhs => rw [← b.sum_repr (fderiv ℝ F z v)]
    rw [map_sum, Matrix.sum_apply]
    simp [Basis.coord_apply]
  refine (ContDiffAt.sum fun k _ ↦ ?_).congr_of_eventuallyEq e
  have h2 : ContDiffAt ℝ ∞ (fun y ↦ A.pullback (extChartAt I (g t)).symm y (b k) i j) (F t) :=
    (hA.contDiffOn (g t) (b k) i j).contDiffAt hev.self_of_nhds.1
  refine ContDiffAt.fun_smul ?_ (h2.comp t hF)
  exact ((LinearMap.toContinuousLinearMap (b.coord k)).contDiff.contDiffAt).comp t
    ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)

theorem continuousOn_density (hA : IsSUConnection A) (hg : IsPositiveParametrisation o U g) :
    ContinuousOn (chernSimonsDensity (A.pullback g)) U := by
  have h0 : ∀ v, ContinuousOn (fun z ↦ A.pullback g z v) U := fun v ↦
    continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
      (contDiffOn_pullback hA hg v i j).continuousOn
  have h1 : ∀ u v, ContinuousOn (fun z ↦ directionalDerivative (A.pullback g) z u v) U := fun u v ↦
    continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
      ((contDiffOn_pullback hA hg v i j).continuousOn_fderiv_of_isOpen hg.isOpen
        (by simp)).clm_apply
        continuousOn_const
  refine continuousOn_finsetSum _ fun π _ ↦ continuousOn_const.mul
    (Complex.continuous_re.comp_continuousOn ((continuous_id.matrix_trace).comp_continuousOn ?_))
  exact ((h0 _).mul (h1 _ _)).add ((((h0 _).mul (h0 _)).mul (h0 _)).const_smul (2 / 3 : ℂ))

theorem density_change (hA : IsSUConnection A) (hg : IsPositiveParametrisation o U g)
    (hg' : IsPositiveParametrisation o U' g') {t : Fin 3 → ℝ} (ht : t ∈ U ∩ g ⁻¹' (g' '' U')) :
    chernSimonsDensity (A.pullback g) t = (fderiv ℝ (change g g' U') t).det *
      chernSimonsDensity (A.pullback g') (change g g' U' t) := by
  refine ChernSimonsForm.density_comp (pullbackLinear A g') _ t
    ((contDiffAt_change hg hg' ht).of_le (WithTop.coe_le_coe.mpr le_top)) (fun v i j ↦ ?_) _ ?_
  · exact ((contDiffOn_pullback hA hg' v i j).contDiffAt
      (hg'.isOpen.mem_nhds (change_mem ht).1)).differentiableAt (by simp)
  · filter_upwards [(isOpen_overlap hg hg').mem_nhds ht] with z hz v
    show A (g z) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I g z v) = A (g' (change g g' U' z)) _
    rw [mfderiv_change hg hg' hz v, (change_mem hz).2]
    rfl

theorem setIntegral_change (hA : IsSUConnection A) (hg : IsPositiveParametrisation o U g)
    (hg' : IsPositiveParametrisation o U' g') (r : M → ℝ) :
    ∫ t in U ∩ g ⁻¹' (g' '' U'), r (g t) * chernSimonsDensity (A.pullback g) t =
      ∫ u in U' ∩ g' ⁻¹' (g '' U), r (g' u) * chernSimonsDensity (A.pullback g') u := by
  have him : change g g' U' '' (U ∩ g ⁻¹' (g' '' U')) = U' ∩ g' ⁻¹' (g '' U) := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(change_mem ht).1, t, ht.1, (change_mem ht).2.symm⟩
    · rintro ⟨hu, t, ht, e⟩
      refine ⟨t, ⟨ht, u, hu, e.symm⟩, ?_⟩
      exact hg'.injOn (change_mem ⟨ht, u, hu, e.symm⟩).1 hu
        ((change_mem ⟨ht, u, hu, e.symm⟩).2.trans e)
  rw [← him, integral_image_eq_integral_abs_det_fderiv_smul volume
    (isOpen_overlap hg hg').measurableSet (f' := fderiv ℝ (change g g' U'))
    (fun t ht ↦ ((contDiffAt_change hg hg' ht).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
    (fun t ht t' ht' e ↦ hg.injOn ht.1 ht'.1
      ((change_mem ht).2.symm.trans ((congrArg g' e).trans (change_mem ht').2)))]
  refine setIntegral_congr_fun (isOpen_overlap hg hg').measurableSet fun t ht ↦ ?_
  simp only [smul_eq_mul, abs_of_pos (det_change_pos hg hg' ht), (change_mem ht).2,
    density_change hA hg hg' ht]
  ring

theorem integrableOn_density [T2Space M] (hA : IsSUConnection A)
    (hg : IsPositiveParametrisation o U g) {r : M → ℝ} (hr : Continuous r)
    (hc : HasCompactSupport r) (hs : tsupport r ⊆ g '' U) :
    IntegrableOn (fun t ↦ r (g t) * chernSimonsDensity (A.pullback g) t) U := by
  obtain ⟨K, hKU, hK, hKs⟩ : ∃ K ⊆ U, IsCompact K ∧ ∀ t ∈ U, g t ∈ tsupport r → t ∈ K := by
    refine ⟨U ∩ g ⁻¹' tsupport r, inter_subset_left, ?_, fun t ht h ↦ ⟨ht, h⟩⟩
    have heq : U ∩ g ⁻¹' tsupport r = Function.invFunOn g U '' tsupport r := by
      ext t
      refine ⟨fun h ↦ ⟨g t, h.2, hg.injOn.leftInvOn_invFunOn h.1⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hs hx
      rw [hg.injOn.leftInvOn_invFunOn hu]
      exact ⟨hu, hx⟩
    rw [heq]
    refine hc.isCompact.image_of_continuousOn (ContinuousOn.mono ?_ hs)
    refine continuousOn_of_locally_continuousOn fun x hx ↦ ⟨g '' U, hg.isOpen_image, hx, ?_⟩
    rw [inter_self, continuousOn_open_iff hg.isOpen_image]
    intro V hV
    have hg2 : IsPositiveParametrisation o (U ∩ V) g :=
      ⟨hg.isOpen.inter hV, hg.injOn.mono inter_subset_left, hg.contMDiffOn.mono inter_subset_left,
        fun t ht ↦ hg.isPositiveFrame t ht.1⟩
    convert hg2.isOpen_image using 1
    ext y
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hyV⟩
      exact ⟨t, ⟨ht, by rwa [mem_preimage, hg.injOn.leftInvOn_invFunOn ht] at hyV⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht.1, rfl⟩, by rw [mem_preimage, hg.injOn.leftInvOn_invFunOn ht.1]; exact ht.2⟩
  have hKi : IntegrableOn (fun t ↦ r (g t) * chernSimonsDensity (A.pullback g) t) K :=
    (((hr.comp_continuousOn hg.contMDiffOn.continuousOn).mul (continuousOn_density hA hg)).mono
      hKU).integrableOn_compact hK
  refine hKi.of_forall_sdiff_eq_zero hg.isOpen.measurableSet fun t ht ↦ ?_
  simp [image_eq_zero_of_notMem_tsupport fun h ↦ ht.2 (hKs t ht.1 h)]

theorem IsChernSimonsInvariant.unique [T2Space M] {S S' : ℝ}
    (h : IsChernSimonsInvariant o A S) (h' : IsChernSimonsInvariant o A S') : S = S' := by
  obtain ⟨-, hA, m, U, g, ρ, hU, hρ, h1, rfl⟩ := h
  obtain ⟨-, -, m', U', g', ρ', hU', hρ', h1', rfl⟩ := h'
  have key : ∀ (m m' : ℕ) (U : Fin m → Set (Fin 3 → ℝ)) (g : Fin m → (Fin 3 → ℝ) → M)
      (ρ : Fin m → M → ℝ) (U' : Fin m' → Set (Fin 3 → ℝ)) (g' : Fin m' → (Fin 3 → ℝ) → M)
      (ρ' : Fin m' → M → ℝ), (∀ k, IsPositiveParametrisation o (U k) (g k)) →
      (∀ k, IsPositiveParametrisation o (U' k) (g' k)) →
      (∀ k, Continuous (ρ k) ∧ HasCompactSupport (ρ k) ∧ tsupport (ρ k) ⊆ g k '' U k) →
      (∀ k, Continuous (ρ' k) ∧ HasCompactSupport (ρ' k) ∧ tsupport (ρ' k) ⊆ g' k '' U' k) →
      (∀ x, ∑ k, ρ' k x = 1) →
      ∑ k, ∫ t in U k, ρ k (g k t) * chernSimonsDensity (A.pullback (g k)) t =
        ∑ k, ∑ l, ∫ t in U k ∩ g k ⁻¹' (g' l '' U' l),
          ρ k (g k t) * ρ' l (g k t) * chernSimonsDensity (A.pullback (g k)) t := by
    intro m m' U g ρ U' g' ρ' hU hU' hρ hρ' h1'
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hi : ∀ l, IntegrableOn
        (fun t ↦ ρ k (g k t) * ρ' l (g k t) * chernSimonsDensity (A.pullback (g k)) t) (U k) :=
      fun l ↦ integrableOn_density hA (hU k) ((hρ k).1.mul (hρ' l).1) (hρ k).2.1.mul_right
        ((tsupport_mul_subset_left).trans (hρ k).2.2)
    calc ∫ t in U k, ρ k (g k t) * chernSimonsDensity (A.pullback (g k)) t
        = ∫ t in U k, ∑ l,
          ρ k (g k t) * ρ' l (g k t) * chernSimonsDensity (A.pullback (g k)) t := by
          refine setIntegral_congr_fun (hU k).isOpen.measurableSet fun t _ ↦ ?_
          simp [← Finset.sum_mul, ← Finset.mul_sum, h1']
      _ = ∑ l, ∫ t in U k, ρ k (g k t) * ρ' l (g k t) * chernSimonsDensity (A.pullback (g k)) t :=
          integral_finsetSum _ fun l _ ↦ hi l
      _ = _ := Finset.sum_congr rfl fun l _ ↦ (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (hU k).isOpen.measurableSet inter_subset_left fun t ht ↦ by
            have : ρ' l (g k t) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
              ht.2 ⟨ht.1, (hρ' l).2.2 hm⟩
            simp [this])
  simp only [chernSimonsIntegral, ← Finset.mul_sum]
  rw [key _ _ U g (fun k ↦ ρ k) U' g' (fun k ↦ ρ' k) hU hU' (fun k ↦ ⟨(ρ k).continuous, hρ k⟩)
      (fun k ↦ ⟨(ρ' k).continuous, hρ' k⟩) h1',
    key _ _ U' g' (fun k ↦ ρ' k) U g (fun k ↦ ρ k) hU' hU (fun k ↦ ⟨(ρ' k).continuous, hρ' k⟩)
      (fun k ↦ ⟨(ρ k).continuous, hρ k⟩) h1,
    Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [setIntegral_change hA (hU k) (hU' l) fun x ↦ ρ k x * ρ' l x]
  simp only [mul_comm (ρ k _) (ρ' l _)]

end Canon

end
