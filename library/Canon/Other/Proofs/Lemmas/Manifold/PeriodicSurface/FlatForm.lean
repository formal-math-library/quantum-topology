import Canon.Other.Proofs.Lemmas.Manifold.GaugeTransformation
import Canon.Other.Proofs.Manifold.Torsion.FlatConnection
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# One-forms which are locally pure gauges in `SU(n)`

A flat `SU(n)`-form on a part of a manifold has, about every point of the part, a gauge with values
in `SU(n)`. Such forms are skew-Hermitian of trace zero, may be gauge transformed, pulled back, and
descend along local diffeomorphisms of the plane, extended by zero.

## Main results

* `Canon.IsFlatFormOn`, `Canon.IsFlatFormOn.gaugeTransform`, `Canon.IsFlatFormOn.exists_descended`
-/

noncomputable section

open Matrix Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type} [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ}
  {A A' : MatrixOneForm I M n} {U V B : Set M} {h g : M → Matrix (Fin n) (Fin n) ℂ}

/-- The equation of a gauge, as an identity of matrices. -/
theorem IsLocalGauge.differential_eq (hh : IsLocalGauge A U h) {x : M} (hx : x ∈ U)
    (v : TangentSpace I x) : matrixDifferential I h x v = h x * A x v :=
  Matrix.ext fun i j ↦ hh.2.2.2 x hx v i j

/-- A gauge composed with a smooth map is a gauge of the pulled back form. -/
theorem IsLocalGauge.comp (hh : IsLocalGauge A U h) {B : MatrixOneForm J N n} {f : N → M}
    {V : Set N} (hV : IsOpen V) (hf : ContMDiffOn J I ∞ f V)
    (hB : ∀ y ∈ V, ∀ v, B y v = A (f y) (mfderiv J I f y v)) :
    IsLocalGauge B (V ∩ f ⁻¹' U) fun y ↦ h (f y) := by
  obtain ⟨hU, hunit, hs, hd⟩ := hh
  refine ⟨hf.continuousOn.isOpen_inter_preimage hV hU, fun y hy ↦ hunit _ hy.2,
    fun i j ↦ (hs i j).comp (hf.mono inter_subset_left) fun y hy ↦ hy.2, fun y hy v i j ↦ ?_⟩
  have hcomp := mfderiv_comp y (((hs i j).contMDiffAt (hU.mem_nhds hy.2)).mdifferentiableAt
    (by simp)) ((hf.contMDiffAt (hV.mem_nhds hy.1)).mdifferentiableAt (by simp))
  rw [hB y hy.1]
  refine Eq.trans ?_ (hd _ hy.2 (mfderiv J I f y v) i j)
  exact (congrArg (fun L ↦ L v) hcomp :)

/-- A gauge of a form times a special unitary map is a gauge of the transformed form. -/
theorem IsLocalGauge.mul_gaugeTransform (hh : IsLocalGauge A U h) (hV : IsOpen V)
    (hg : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun x ↦ g x i j) V)
    (hm : ∀ x ∈ V, g x ∈ specialUnitaryGroup (Fin n) ℂ) :
    IsLocalGauge (gaugeTransform g A) (U ∩ V) fun x ↦ h x * g x := by
  have hhU := hh
  obtain ⟨hU, hunit, hs, -⟩ := hh
  have hgg : ∀ x ∈ V, g x * (g x)ᴴ = 1 := fun x hx ↦
    mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 (hm x hx)).1
  refine ⟨hU.inter hV, fun x hx ↦ (hunit x hx.1).mul (IsUnit.of_mul_eq_one _ (hgg x hx.2)),
    fun i j ↦ ?_, fun x hx v i j ↦ ?_⟩
  · simp only [Matrix.mul_apply]
    exact contMDiffOn_finsetSum fun k _ ↦ (contDiff_mul
      (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp_contMDiffOn
      (((hs i k).mono inter_subset_left).prodMk_space ((hg k j).mono inter_subset_right))
  · have hmd := matrixDifferential_mul (f := h) (g := g)
      (fun a b ↦ ((hs a b).contMDiffAt (hU.mem_nhds hx.1)).mdifferentiableAt (by simp))
      (fun a b ↦ ((hg a b).contMDiffAt (hV.mem_nhds hx.2)).mdifferentiableAt (by simp)) v
    rw [hhU.differential_eq hx.1] at hmd
    refine (congrFun (congrFun hmd i) j).trans ?_
    rw [gaugeTransform_apply, ← mul_assoc (h x * g x), mul_assoc (h x) (g x), hgg x hx.2, mul_one,
      mul_add, mul_assoc]

/-- Near every point of the set `B` the form is a pure gauge `h⁻¹ dh` with `h` special unitary. -/
def IsFlatFormOn (A : MatrixOneForm I M n) (B : Set M) : Prop :=
  ∀ x ∈ B, ∃ (U : Set M) (h : M → Matrix (Fin n) (Fin n) ℂ), IsLocalGauge A U h ∧ x ∈ U ∧
    ∀ y ∈ U, h y ∈ specialUnitaryGroup (Fin n) ℂ

theorem IsFlatFormOn.mono {B' : Set M} (hA : IsFlatFormOn A B) (hB : B' ⊆ B) :
    IsFlatFormOn A B' :=
  fun x hx ↦ hA x (hB hx)

/-- The zero form is flat on any set near which it is the form. -/
theorem isFlatFormOn_of_eventually_eq_zero (hA : ∀ x ∈ B, ∀ᶠ y in 𝓝 x, A y = 0) :
    IsFlatFormOn A B := by
  intro x hx
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (hA x hx)
  refine ⟨U, fun _ ↦ 1, ⟨hUo, fun _ _ ↦ isUnit_one, fun _ _ ↦ contMDiffOn_const,
    fun y hy v i j ↦ ?_⟩, hxU, fun _ _ ↦ one_mem _⟩
  simp [hU y hy]
  rfl

/-- A form flat near a point, pulled back by a smooth map. -/
theorem IsFlatFormOn.comap (hA : IsFlatFormOn A B) {A₀ : MatrixOneForm J N n} {f : N → M}
    {V S : Set N} (hV : IsOpen V) (hS : S ⊆ V ∩ f ⁻¹' B) (hf : ContMDiffOn J I ∞ f V)
    (hA₀ : ∀ y ∈ V, ∀ v, A₀ y v = A (f y) (mfderiv J I f y v)) : IsFlatFormOn A₀ S := by
  intro y hy
  obtain ⟨U, h, hh, hyU, hm⟩ := hA _ (hS hy).2
  exact ⟨_, _, hh.comp hV hf hA₀, ⟨(hS hy).1, hyU⟩, fun z hz ↦ hm _ hz.2⟩

/-- Gauge transformations keep forms flat. -/
theorem IsFlatFormOn.gaugeTransform (hA : IsFlatFormOn A B) (hV : IsOpen V) (hBV : B ⊆ V)
    (hg : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun x ↦ g x i j) V)
    (hm : ∀ x ∈ V, g x ∈ specialUnitaryGroup (Fin n) ℂ) :
    IsFlatFormOn (Canon.gaugeTransform g A) B := by
  intro x hx
  obtain ⟨U, h, hh, hxU, hhm⟩ := hA x hx
  exact ⟨_, _, hh.mul_gaugeTransform hV hg hm, ⟨hxU, hBV hx⟩,
    fun y hy ↦ mul_mem (hhm y hy.1) (hm y hy.2)⟩

/-- A flat `SU(n)`-form is skew-Hermitian with trace zero. -/
theorem IsFlatFormOn.conjTranspose_eq_neg_and_trace_eq_zero (hA : IsFlatFormOn A B) {x : M}
    (hx : x ∈ B) (v : TangentSpace I x) : (A x v)ᴴ = -A x v ∧ Matrix.trace (A x v) = 0 := by
  obtain ⟨U, h, hh, hxU, hm⟩ := hA x hx
  have hU := hh.1
  have hs : ∀ i j, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y ↦ h y i j) x := fun i j ↦
    (hh.2.2.1 i j).contMDiffAt (hU.mem_nhds hxU)
  have hd : ∀ i j, MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ h y i j) x := fun i j ↦
    (hs i j).mdifferentiableAt (by simp)
  have hev : ∀ᶠ y in 𝓝 x, h y ∈ specialUnitaryGroup (Fin n) ℂ :=
    eventually_of_mem (hU.mem_nhds hxU) hm
  have hone : ∀ y ∈ U, (h y)ᴴ * h y = 1 := fun y hy ↦
    mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 (hm y hy)).1
  have hA' : A x v = (h x)ᴴ * matrixDifferential I h x v := by
    rw [hh.differential_eq hxU, ← mul_assoc, hone x hxU, one_mul]
  refine ⟨eq_neg_of_add_eq_zero_left ?_, ?_⟩
  · have hzero : matrixDifferential I (fun y ↦ (h y)ᴴ * h y) x v = 0 := by
      ext i j
      have he : (fun y ↦ ((h y)ᴴ * h y) i j) =ᶠ[𝓝 x]
          fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℂ) i j :=
        eventually_of_mem (hU.mem_nhds hxU) fun y hy ↦ congrFun (congrFun (hone y hy) i) j
      rw [matrixDifferential_apply, he.mfderiv_eq, mfderiv_const]
      rfl
    have hc : ∀ i j, MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ (h y)ᴴ i j) x := fun i j ↦
      (Complex.conjCLE.toContinuousLinearMap.hasMFDerivAt.mdifferentiableAt).comp x (hd j i)
    rw [matrixDifferential_mul hc hd, matrixDifferential_conjTranspose hd] at hzero
    rw [hA', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    exact hzero
  · rw [hA']
    exact trace_conjTranspose_mul_matrixDifferential hs hev v

section descend

variable [T2Space M] {ψ : ℂ → M} {O K P : Set ℂ} {F : MatrixOneForm 𝓘(ℝ, ℂ) ℂ n}

/-- A flat form of the plane with compact support modulo the translations identifying the points
of the fibres of a local diffeomorphism descends to the target, extended by zero. -/
theorem IsFlatFormOn.exists_descended (hF : IsFlatFormOn F (O ∩ P)) (hO : IsOpen O)
    (hψ : ∀ z ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) I ∞ ψ z)
    (hper : ∀ z ∈ O, ∀ z' ∈ O, ψ z = ψ z' →
      ∃ c, z' = z + c ∧ (∀ w, ψ (w + c) = ψ w) ∧ F (z + c) = F z)
    (hK : IsCompact K) (hKO : K ⊆ O) (hsupp : ∀ z ∈ O, F z ≠ 0 → ψ z ∈ ψ '' K) :
    ∃ A : MatrixOneForm I M n, (∀ z ∈ O, ∀ v, A (ψ z) (mfderiv 𝓘(ℝ, ℂ) I ψ z v) = F z v) ∧
      (∀ p v, A p v = 0 ∨ ∃ z ∈ O, ∃ w, A p v = F z w) ∧
      IsFlatFormOn A (ψ '' (O ∩ P) ∪ (ψ '' K)ᶜ) := by
  classical
  let A : MatrixOneForm I M n := fun p ↦ if hp : ∃ z ∈ O, ψ z = p then
    (F hp.choose).comp
      ((hψ _ hp.choose_spec.1).mfderivToContinuousLinearEquiv (by simp)).symm.toLinearMap
    else 0
  have key : ∀ z ∈ O, ∀ v, A (ψ z) (mfderiv 𝓘(ℝ, ℂ) I ψ z v) = F z v := by
    intro z hz v
    have hp : ∃ w ∈ O, ψ w = ψ z := ⟨z, hz, rfl⟩
    obtain ⟨c, hc, hψc, hFc⟩ := hper _ hp.choose_spec.1 z hz hp.choose_spec.2
    have hD : ∀ w, w = hp.choose + c → MDifferentiableAt 𝓘(ℝ, ℂ) I ψ w → ∀ u : ℂ,
        @Eq E (mfderiv 𝓘(ℝ, ℂ) I ψ w u) (mfderiv 𝓘(ℝ, ℂ) I ψ hp.choose u) := by
      rintro w rfl hw u
      have ht := ((hasFDerivAt_id (𝕜 := ℝ) hp.choose).add_const c).hasMFDerivAt
      have he := (hw.hasMFDerivAt.comp hp.choose ht).mfderiv
      rw [show (ψ ∘ fun w ↦ id w + c) = ψ from funext hψc] at he
      exact (congrArg (fun L ↦ L u) he :).symm
    have hF' : ∀ w, w = hp.choose + c → F w = F hp.choose := fun w hw ↦ by subst hw; exact hFc
    simp only [A, dif_pos hp]
    refine Eq.trans ?_ (congrArg (fun L ↦ L v) (hF' z hc).symm :)
    refine congrArg _ ((congrArg _ (hD z hc ((hψ z hz).mdifferentiableAt (by simp)) v)).trans ?_)
    exact ((hψ _ hp.choose_spec.1).mfderivToContinuousLinearEquiv
      (by simp)).symm_apply_apply v
  have hzero : ∀ p v, A p v = 0 ∨ ∃ z ∈ O, ∃ w, A p v = F z w := by
    intro p v
    by_cases hp : ∃ z ∈ O, ψ z = p
    · exact .inr ⟨hp.choose, hp.choose_spec.1, _, by simp only [A, dif_pos hp]; rfl⟩
    · exact .inl (by simp [A, dif_neg hp])
  refine ⟨A, key, hzero, ?_⟩
  rintro p (⟨z, ⟨hzO, hzP⟩, rfl⟩ | hp)
  · set σ := (hψ z hzO).localInverse
    have hσz : σ (ψ z) = z :=
      (hψ z hzO).localInverse_left_inv (hψ z hzO).localInverse_mem_target
    have hV : IsOpen (σ.source ∩ σ ⁻¹' O) :=
      σ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage σ.open_source hO
    obtain ⟨U, h, hh, hzU, hm⟩ := hF z ⟨hzO, hzP⟩
    refine ⟨_, _, hh.comp (B := A) hV (σ.contMDiffOn_toFun.mono inter_subset_left)
      fun y hy v ↦ ?_, ⟨⟨(hψ z hzO).localInverse_mem_source, by simpa [hσz] using hzO⟩,
        by simpa [hσz] using hzU⟩, fun y hy ↦ hm _ hy.2⟩
    have hy' : ψ (σ y) = y := (hψ z hzO).localInverse_right_inv hy.1
    have hid : mfderiv 𝓘(ℝ, ℂ) I ψ (σ y) (mfderiv I 𝓘(ℝ, ℂ) σ y v) = v := by
      have hc := mfderiv_comp y ((hψ _ hy.2).mdifferentiableAt (by simp))
        ((σ.contMDiffOn_toFun.contMDiffAt (σ.open_source.mem_nhds hy.1)).mdifferentiableAt
          (by simp))
      have he : ψ ∘ σ =ᶠ[𝓝 y] id :=
        eventually_of_mem (σ.open_source.mem_nhds hy.1) (hψ z hzO).localInverse_eqOn_right
      rw [he.mfderiv_eq, mfderiv_id] at hc
      exact (congrArg (fun L ↦ L v) hc :).symm
    have h1 := key (σ y) hy.2 (mfderiv I 𝓘(ℝ, ℂ) σ y v)
    rw [hid] at h1
    rw [hy'] at h1
    exact h1
  · refine isFlatFormOn_of_eventually_eq_zero (B := (ψ '' K)ᶜ) (fun q hq ↦ ?_) p hp
    have hcont : ContinuousOn ψ K := fun w hw ↦
      ((hψ w (hKO hw)).contMDiffAt.continuousAt).continuousWithinAt
    refine eventually_of_mem ((hK.image_of_continuousOn hcont).isClosed.isOpen_compl.mem_nhds hq)
      fun r hr ↦ ?_
    by_cases hp' : ∃ w ∈ O, ψ w = r
    · have hF0 : F hp'.choose = 0 := by
        by_contra hne
        exact hr (hp'.choose_spec.2 ▸ hsupp _ hp'.choose_spec.1 hne)
      simp only [A, dif_pos hp', hF0]
      exact LinearMap.zero_comp _
    · simp [A, dif_neg hp']

end descend

end Canon

end
