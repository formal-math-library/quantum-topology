/-
Integrals over the zeros of a normal section, in terms of a surface that parametrises them.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphSmooth
import Canon.Lemmas.EmbeddedContact.Nearby.NormalCoordinates
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveArea
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphBounds

/-!
# The integral over a surface

The integral over the zeros of a normal section is a limit of means over small normal discs. When
the zeros are the values of an injective immersion of a surface, it is the integral over the surface
for the area that the immersion gives it.

## Main results

* `SeibergWitten.VortexSurface.curveIntegral_eq_integral_surface`: the formula for an immersion.
* `SeibergWitten.VortexSurface.curveIntegral_le_of_immersion`: the comparison with the integral for
  another area.
* `SeibergWitten.VortexSurface.exists_forall_curveIntegral_le`: the comparison for a surface in the
  normal discs of a curve.
-/

universe u

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The area of two vectors whose combinations are not shorter than complex numbers. -/
theorem sq_le_sqrt_sub_inner_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {h h' : V} {c : ℝ} (hc : 0 ≤ c) (H : ∀ s t : ℝ, c * ‖(s + t * I : ℂ)‖ ≤ ‖s • h + t • h'‖) :
    c ^ 2 ≤ √(‖h‖ ^ 2 * ‖h'‖ ^ 2 - ⟪h, h'⟫ ^ 2) := by
  rcases eq_or_ne h 0 with rfl | h0
  · have h1 := H 1 0
    simp at h1
    simp [le_antisymm h1 hc]
  have h1 : 0 < ‖h‖ ^ 2 := by positivity
  have h2 : ‖h‖ ^ 2 * ‖h'‖ ^ 2 - ⟪h, h'⟫ ^ 2 =
      (‖h‖ * ‖(-(⟪h, h'⟫ / ‖h‖ ^ 2)) • h + (1 : ℝ) • h'‖) ^ 2 := by
    rw [mul_pow, @norm_add_sq_real, one_smul, norm_smul, mul_pow, real_inner_smul_left,
      Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  rw [h2, Real.sqrt_sq (by positivity), sq]
  refine mul_le_mul ?_ ?_ hc (norm_nonneg h)
  · simpa using H 1 0
  · refine le_trans ?_ (H _ 1)
    refine le_mul_of_one_le_right hc ?_
    refine le_trans ?_ (abs_im_le_norm _)
    rw [add_im, ofReal_im, ofReal_one, one_mul, I_im, zero_add, abs_one]

/-- The area of two vectors after a complex linear change. -/
theorem sqrt_sub_inner_sq_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (h h' : V) (c : ℂ) :
    √(‖c.re • h + c.im • h'‖ ^ 2 * ‖c.re • h' - c.im • h‖ ^ 2 -
      ⟪c.re • h + c.im • h', c.re • h' - c.im • h⟫ ^ 2) =
        ‖c‖ ^ 2 * √(‖h‖ ^ 2 * ‖h'‖ ^ 2 - ⟪h, h'⟫ ^ 2) := by
  have h1 : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  rw [← Real.sqrt_sq (sq_nonneg ‖c‖), ← Real.sqrt_mul (sq_nonneg _), h1, @norm_add_sq_real,
    @norm_sub_sq_real]
  congr 1
  simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_self_eq_norm_sq,
    real_inner_comm h h']
  ring

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  [MeasurableSpace Y] [BorelSpace Y]

include hu hu0 hv hv1

section Immersion

variable {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} (hσ : IsNormalSection he u (fun _ => v) Ω σ P B)
  {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hd : IsRetraction e σ d foot R)
  {M : Type u} {C : Parametrisation M} [T2Space C.Domain] [IsManifold 𝓘(ℂ) ω C.Domain]
  {ς : C.Domain → ℤˣ} {q : C.Domain → ℤ} {X : C.Domain → ℂ} (hX : IsSurfaceField C ς q X)
  {W : C.Domain → ℝ × Y} (hW : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ W C.interior)
  (hWi : InjOn W C.interior)

section Components

variable {h h' : C.Domain → ℍ[ℝ]} (hh : ∀ z ∈ C.interior,
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z (X z) = tangentVector e (W z) (h z) ∧
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z (I * X z : ℂ) = tangentVector e (W z) (h' z) ∧
    LinearIndependent ℝ ![h z, h' z])

include hW hh

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  hu hu0 hv hv1 [IsManifold 𝓘(ℂ) ω C.Domain] in
/-- The components of the derivative of the surface in a coordinate. -/
theorem mfderiv_comp_coordinate {Ψ : ℂ → C.Domain} {b : ℂ → ℂ} {U : Set ℂ}
    (hΨ : IsCoordinate C X Ψ b U) {ζ : ℂ} (hζ : ζ ∈ U) (c : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun ζ => W (Ψ ζ)) ζ c = tangentVector e (W (Ψ ζ))
      ((c * conj (b ζ)).re • h (Ψ ζ) + (c * conj (b ζ)).im • h' (Ψ ζ)) := by
  obtain ⟨h1, h2, -⟩ := hh (Ψ ζ) (hΨ.mem_interior hζ)
  have k1 := mfderiv_comp ζ ((hW.contMDiffAt (isOpen_punctured.mem_nhds
    (hΨ.mem_interior hζ))).mdifferentiableAt (by simp)) ((hΨ.contMDiffOn.contMDiffAt
      (hΨ.isOpen.mem_nhds hζ)).mdifferentiableAt (by simp))
  set D : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W (Ψ ζ)
  set γ := c * conj (b ζ) with hγ
  have k2 : c * (conj (b ζ) * X (Ψ ζ)) = γ.re • X (Ψ ζ) + γ.im • (I * X (Ψ ζ)) := by
    rw [← mul_assoc, ← hγ]
    conv_lhs => rw [← re_add_im γ]
    simp only [real_smul]
    ring
  have k3 : D (c * (conj (b ζ) * X (Ψ ζ))) = γ.re • D (X (Ψ ζ)) + γ.im • D (I * X (Ψ ζ)) := by
    rw [k2, map_add, map_smul, map_smul]
  refine ((DFunLike.congr_fun k1 c).trans ((congrArg D (hΨ.mfderiv_apply hζ c)).trans k3)).trans ?_
  exact ((tangentVector_smul_add_smul _ _ _ _ _).trans
    (congrArg₂ (fun a b : ℝ × EuclideanSpace ℝ (Fin 3) => γ.re • a + γ.im • b) h1.symm
      h2.symm)).symm

include he hX

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] hu hu0 hv hv1 in
/-- The components of the derivative of the surface are continuous. -/
theorem continuousOn_components : ContinuousOn h C.interior ∧ ContinuousOn h' C.interior := by
  have key (z : C.Domain) (hz : z ∈ C.interior) : ContinuousAt h z ∧ ContinuousAt h' z := by
    obtain ⟨Ψ, b, U, hΨ, ζ, hζ, rfl⟩ := exists_isCoordinate hX hz
    have h1 (c : ℂ) : ContinuousAt (fun ζ => (c * conj (b ζ)).re • h (Ψ ζ) +
        (c * conj (b ζ)).im • h' (Ψ ζ)) ζ :=
      (continuousOn_of_mfderiv_eq he hΨ.isOpen (hW.comp hΨ.contMDiffOn fun ζ hζ =>
        hΨ.mem_interior hζ) fun ζ hζ => mfderiv_comp_coordinate hW hh hΨ hζ c).continuousAt
          (hΨ.isOpen.mem_nhds hζ)
    have h2 : ContinuousAt b ζ := hΨ.contDiffOn.continuousOn.continuousAt (hΨ.isOpen.mem_nhds hζ)
    have h3 : ∀ᶠ ζ in 𝓝 ζ, normSq (b ζ) ≠ 0 := eventually_of_mem (hΨ.isOpen.mem_nhds hζ)
      fun ζ hζ => (normSq_pos.2 (hΨ.ne_zero hζ)).ne'
    obtain ⟨Φ, hΦ, hΦc, hΦi⟩ := hΨ.exists_inverse hζ
    have h4 (f : C.Domain → ℍ[ℝ]) (hf : ContinuousAt (fun ζ => f (Ψ ζ)) ζ) :
        ContinuousAt f (Ψ ζ) :=
      (ContinuousAt.comp (g := fun ζ => f (Ψ ζ)) (by rwa [hΦ]) hΦc.continuousAt).congr
        (hΦi.mono fun z hz => congrArg f hz)
    have h5 : ContinuousAt (fun ζ => (normSq (b ζ))⁻¹) ζ :=
      (continuous_normSq.continuousAt.comp h2).inv₀ h3.self_of_nhds
    refine ⟨h4 h ?_, h4 h' ?_⟩
    · refine (h5.smul (((continuous_re.continuousAt.comp h2).smul (h1 1)).add
        ((continuous_im.continuousAt.comp h2).smul (h1 I)))).congr (h3.mono fun ζ hζ => ?_)
      refine (inv_smul_eq_iff₀ hζ).2 ?_
      simp [normSq_apply]
      module
    · refine (h5.smul (((continuous_re.continuousAt.comp h2).smul (h1 I)).sub
        ((continuous_im.continuousAt.comp h2).smul (h1 1)))).congr (h3.mono fun ζ hζ => ?_)
      refine (inv_smul_eq_iff₀ hζ).2 ?_
      simp [normSq_apply]
      module
  exact ⟨fun z hz => (key z hz).1.continuousWithinAt, fun z hz => (key z hz).2.continuousWithinAt⟩

include hu hu0 hv hv1 hσ hd hWi

/-- The integral over a piece of the surface in the domain of a coordinate. -/
theorem tendsto_curveIntegral_of_isCoordinate {Ψ : ℂ → C.Domain} {b : ℂ → ℂ} {U N : Set ℂ}
    (hΨ : IsCoordinate C X Ψ b U) (hΨi : InjOn Ψ U)
    (hσU : ∀ ζ ∈ U, W (Ψ ζ) ∈ interior Ω ∧ σ (W (Ψ ζ)).1 (W (Ψ ζ)).2 = 0) (hN : IsCompact N)
    (hNU : N ⊆ U) {φ : ℝ → Y → ℝ} (hφ : Continuous fun p : ℝ × Y => φ p.1 p.2)
    (hφN : ∀ t y, σ t y = 0 → φ t y ≠ 0 → (t, y) ∈ W '' (Ψ '' N)) :
    (∀ᶠ r : ℝ in 𝓝[>] 0, IntegrableOn (fun p : ℝ × Y => φ (foot p).1 (foot p).2)
      {p | ‖σ p.1 p.2‖ < r} (volume.prod (frameVolume e))) ∧
    Tendsto (fun r : ℝ => (Real.pi * r ^ 2)⁻¹ * ∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < r},
      φ (foot p).1 (foot p).2 ∂(volume.prod (frameVolume e))) (𝓝[>] 0)
      (𝓝 (∫ z : surface C in {z | ↑z ∈ Ψ '' N}, √(‖h z‖ ^ 2 * ‖h' z‖ ^ 2 - ⟪h z, h' z⟫ ^ 2) *
        φ (W z).1 (W z).2 ∂(surfaceMetric hX).volume)) := by
  set F : ℂ → ℝ × Y := fun ζ => W (Ψ ζ)
  have hF : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F U :=
    hW.comp hΨ.contMDiffOn fun ζ hζ => hΨ.mem_interior hζ
  have hFi : InjOn F U := fun ζ hζ ζ' hζ' h =>
    hΨi hζ hζ' (hWi (hΨ.mem_interior hζ) (hΨ.mem_interior hζ') h)
  have hφF : ∀ t y, σ t y = 0 → φ t y ≠ 0 → (t, y) ∈ F '' N := fun t y h1 h2 =>
    image_comp W Ψ N ▸ hφN t y h1 h2
  let H (c : ℂ) (ζ : ℂ) : ℍ[ℝ] :=
    (c * conj (b ζ)).re • h (Ψ ζ) + (c * conj (b ζ)).im • h' (Ψ ζ)
  have hT (ζ : ℂ) (hζ : ζ ∈ U) :
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F ζ (1 : ℂ) = tangentVector e (F ζ) (H 1 ζ) ∧
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F ζ I = tangentVector e (F ζ) (H I ζ) ∧
      LinearIndependent ℝ ![H 1 ζ, H I ζ] := by
    refine ⟨mfderiv_comp_coordinate hW hh hΨ hζ 1, mfderiv_comp_coordinate hW hh hΨ hζ I,
      LinearIndependent.pair_iff.2 fun s t h0 => ?_⟩
    have h1 := LinearIndependent.pair_iff.1 (hh (Ψ ζ) (hΨ.mem_interior hζ)).2.2
      (((s : ℂ) + t * I) * conj (b ζ)).re (((s : ℂ) + t * I) * conj (b ζ)).im <| by
        refine Eq.trans ?_ h0
        simp [H]
        module
    have h2 := (mul_eq_zero.1 (Complex.ext h1.1 h1.2)).resolve_right
      ((map_ne_zero conj).2 (hΨ.ne_zero hζ))
    simpa [Complex.ext_iff] using h2
  have hA (ζ : ℂ) : √(‖H 1 ζ‖ ^ 2 * ‖H I ζ‖ ^ 2 - ⟪H 1 ζ, H I ζ⟫ ^ 2) =
      ‖b ζ‖ ^ 2 * √(‖h (Ψ ζ)‖ ^ 2 * ‖h' (Ψ ζ)‖ ^ 2 - ⟪h (Ψ ζ), h' (Ψ ζ)⟫ ^ 2) := by
    have h1 : H 1 ζ = (conj (b ζ)).re • h (Ψ ζ) + (conj (b ζ)).im • h' (Ψ ζ) := by simp [H]
    have h2 : H I ζ = (conj (b ζ)).re • h' (Ψ ζ) - (conj (b ζ)).im • h (Ψ ζ) := by
      simp [H, add_comm]
    rw [h1, h2, sqrt_sub_inner_sq_smul, RCLike.norm_conj]
  obtain ⟨d', hd', hc⟩ := hσ.exists_coordinate_const hu hu0 hv hv1 hd
  refine ⟨eventually_integrableOn_foot hu hu0 (hv.comp contMDiff_snd) (fun _ => hv1) hσ hd' hc
    hΨ.isOpen hN hNU hF hFi hσU hT hφ hφF, ?_⟩
  convert tendsto_curveIntegral hu hu0 (hv.comp contMDiff_snd) (fun _ => hv1) hσ hd' hc hΨ.isOpen
    hN hNU hF hFi hσU hT hφ hφF using 2
  refine (hΨ.setIntegral_image hX hN.measurableSet hNU (hΨi.mono hNU) fun z =>
    √(‖h z‖ ^ 2 * ‖h' z‖ ^ 2 - ⟪h z, h' z⟫ ^ 2) * φ (W z).1 (W z).2).trans ?_
  refine setIntegral_congr_fun hN.measurableSet fun ζ _ => ?_
  rw [hA, mul_comm (φ _ _), mul_assoc]

/-- **The integral over the zeros** in terms of a surface that parametrises them. -/
theorem curveIntegral_eq_integral_surface {Q : Set C.Domain} (hQ : IsCompact Q)
    (hQC : Q ⊆ C.interior)
    (hQσ : ∀ z ∈ Q, W z ∈ interior Ω ∧ ∀ᶠ z' in 𝓝 z, σ (W z').1 (W z').2 = 0) {φ : ℝ → Y → ℝ}
    (hφ : Continuous fun p : ℝ × Y => φ p.1 p.2)
    (hφQ : ∀ t y, σ t y = 0 → φ t y ≠ 0 → (t, y) ∈ W '' Q) :
    curveIntegral e σ foot φ = ∫ z : surface C in {z | ↑z ∈ Q},
      √(‖h z‖ ^ 2 * ‖h' z‖ ^ 2 - ⟪h z, h' z⟫ ^ 2) * φ (W z).1 (W z).2
        ∂(surfaceMetric hX).volume := by
  set μ := (surfaceMetric hX).volume
  set a : C.Domain → ℝ := fun z => √(‖h z‖ ^ 2 * ‖h' z‖ ^ 2 - ⟪h z, h' z⟫ ^ 2) with ha
  have hac : ContinuousOn a C.interior := by
    obtain ⟨h1, h2⟩ := continuousOn_components (he := he) hX hW hh
    exact (((h1.norm.pow 2).mul (h2.norm.pow 2)).sub ((h1.inner h2).pow 2)).sqrt
  set Z : Set C.Domain := {z | σ (W z).1 (W z).2 = 0}
  set S : Set C.Domain := (C.interior ∩ W ⁻¹' interior Ω) ∩ interior Z
  have hS : IsOpen S := (hW.continuousOn.isOpen_inter_preimage isOpen_punctured
    isOpen_interior).inter isOpen_interior
  have hQS : Q ⊆ S := fun z hz =>
    ⟨⟨hQC hz, (hQσ z hz).1⟩, mem_interior_iff_mem_nhds.2 (hQσ z hz).2⟩
  have hWQ : IsCompact (W '' Q) := hQ.image_of_continuousOn (hW.continuousOn.mono hQC)
  have hQm : IsCompact {z : surface C | (z : C.Domain) ∈ Q} :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      (hQC.trans_eq Subtype.range_coe.symm)).2 hQ
  -- parts of the product in which the curve is in the domain of one chart
  let O (z : Q) : Set (ℝ × Y) := (W '' (Q \ (chartAt ℂ (z : C.Domain)).source))ᶜ
  have hO (z : Q) : IsOpen (O z) :=
    ((hQ.diff (chartAt ℂ (z : C.Domain)).open_source).image_of_continuousOn
      (hW.continuousOn.mono (sdiff_subset.trans hQC))).isClosed.isOpen_compl
  obtain ⟨t, ht⟩ := hWQ.elim_finite_subcover O hO fun p hp => by
    obtain ⟨z, hz, rfl⟩ := hp
    refine mem_iUnion.2 ⟨⟨z, hz⟩, fun ⟨z', hz', h⟩ => hz'.2 ?_⟩
    rw [hWi (hQC hz'.1) (hQC hz) h]
    exact mem_chart_source ℂ z
  obtain ⟨ρ, hρ, -⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space hWQ
    (fun z : t => O z) (fun z => hO z) (locallyFinite_of_finite _)
      (ht.trans_eq (biUnion_eq_iUnion (t : Set Q) fun z _ => O z))
  let L (z : t) : Set C.Domain := Q ∩ W ⁻¹' tsupport (ρ z)
  have hL (z : t) : IsCompact (L z) := hQ.of_isClosed_subset
    ((hW.continuousOn.mono hQC).preimage_isClosed_of_isClosed hQ.isClosed (isClosed_tsupport _))
    inter_subset_left
  have hLs (z : t) : L z ⊆ (chartAt ℂ (z : C.Domain)).source := fun z' hz' => by
    by_contra h
    exact hρ z hz'.2 ⟨z', ⟨hz'.1, h⟩, rfl⟩
  let ψ (z : t) (t' : ℝ) (y : Y) : ℝ := φ t' y * ρ z (t', y)
  have key (z : t) : (∀ᶠ r : ℝ in 𝓝[>] 0, IntegrableOn (fun p : ℝ × Y =>
        ψ z (foot p).1 (foot p).2) {p | ‖σ p.1 p.2‖ < r} (volume.prod (frameVolume e))) ∧
      Tendsto (fun r : ℝ => (Real.pi * r ^ 2)⁻¹ * ∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < r},
        ψ z (foot p).1 (foot p).2 ∂(volume.prod (frameVolume e))) (𝓝[>] 0)
        (𝓝 (∫ z' : surface C in {z' | ↑z' ∈ Q}, a z' * ψ z (W z').1 (W z').2 ∂μ)) := by
    set c := chartAt ℂ (z : C.Domain)
    have h1 : c.symm '' (c '' L z) = L z := by
      rw [image_image, image_congr fun z' hz' => c.left_inv (hLs z hz'), image_id']
    have h2 := (isCoordinate_chart hX (z : C.Domain)).mono (c.symm.isOpen_inter_preimage hS)
      (inter_subset_inter_right _ fun z' hz' => hz'.1.1)
    have h3 : c '' L z ⊆ c.target ∩ c.symm ⁻¹' S := by
      rintro _ ⟨z', hz', rfl⟩
      refine ⟨c.map_source (hLs z hz'), ?_⟩
      rw [mem_preimage, c.left_inv (hLs z hz')]
      exact hQS hz'.1
    have h4 (t' : ℝ) (y : Y) (h5 : σ t' y = 0) (h6 : ψ z t' y ≠ 0) :
        (t', y) ∈ W '' (c.symm '' (c '' L z)) := by
      obtain ⟨z', hz', h7⟩ := hφQ t' y h5 (left_ne_zero_of_mul h6)
      rw [h1]
      refine ⟨z', ⟨hz', ?_⟩, h7⟩
      rw [mem_preimage, h7]
      exact subset_tsupport _ (right_ne_zero_of_mul h6)
    have h5 := tendsto_curveIntegral_of_isCoordinate hu hu0 hv hv1 hσ hd hX hW hWi hh h2
      (c.symm.injOn.mono inter_subset_left) (fun ζ hζ => ⟨hζ.2.1.2, interior_subset (s := Z)
        hζ.2.2⟩) ((hL z).image_of_continuousOn (c.continuousOn.mono (hLs z))) h3
      (hφ.mul (ρ z).continuous) h4
    have h6 : ∫ z' : surface C in {z' | ↑z' ∈ Q}, a z' * ψ z (W z').1 (W z').2 ∂μ =
        ∫ z' : surface C in {z' | ↑z' ∈ L z}, a z' * ψ z (W z').1 (W z').2 ∂μ := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hQm.measurableSet)
        (fun z' hz' => hz'.1) fun z' hz' => ?_
      by_contra h7
      exact hz'.2 ⟨hz'.1, subset_tsupport _ (right_ne_zero_of_mul (right_ne_zero_of_mul h7))⟩
    rw [h1] at h5
    rw [h6]
    exact h5
  have hsum (t' : ℝ) (y : Y) (h1 : σ t' y = 0) : φ t' y = ∑ z, ψ z t' y := by
    by_cases h2 : φ t' y = 0
    · simp [ψ, h2]
    · rw [← Finset.mul_sum, ← finsum_eq_sum_of_fintype, ρ.sum_eq_one (hφQ t' y h1 h2), mul_one]
  have hI : Tendsto (fun r : ℝ => (Real.pi * r ^ 2)⁻¹ * ∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < r},
      φ (foot p).1 (foot p).2 ∂(volume.prod (frameVolume e))) (𝓝[>] 0)
      (𝓝 (∑ z, ∫ z' : surface C in {z' | ↑z' ∈ Q}, a z' * ψ z (W z').1 (W z').2 ∂μ)) := by
    refine (tendsto_finsetSum _ fun z _ => (key z).2).congr' ?_
    filter_upwards [eventually_all.2 fun z => (key z).1, Ioo_mem_nhdsGT hd.pos] with r h1 h2
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun z _ => h1 z]
    refine congrArg _ (setIntegral_congr_fun ?_ fun p hp => ?_)
    · exact (isOpen_lt hσ.contMDiff.continuous.norm continuous_const).measurableSet
    · exact (hsum _ _ (hd.eq_zero p (hp.trans h2.2))).symm
  refine hI.limUnder_eq.trans ?_
  rw [← integral_finsetSum]
  · refine setIntegral_congr_fun hQm.measurableSet fun z hz => ?_
    rw [← Finset.mul_sum, ← hsum _ _ (hQσ _ hz).2.self_of_nhds]
  · exact fun z _ => ((hac.comp continuous_subtype_val.continuousOn fun z' _ => z'.2).mul
      ((hφ.mul (ρ z).continuous).comp_continuousOn (hW.continuousOn.comp
        continuous_subtype_val.continuousOn fun z' _ => z'.2))).integrableOn_compact hQm

end Components

variable {K : ℝ} (hK : ∀ z ∈ C.interior, ∀ (c : ℂ) (h : ℍ[ℝ]),
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z (X z * c : ℂ) = tangentVector e (W z) h →
      ‖h‖ ≤ K * ‖c‖ ∧ ‖c‖ ≤ K * ‖h‖)

include hσ hd hW hWi hK

/-- A comparison of the integral over the zeros with that over a surface that parametrises them. -/
theorem curveIntegral_le_of_immersion {φ : ℝ → Y → ℝ} {Q : Set C.Domain} (hQ : IsCompact Q)
    (hQC : Q ⊆ C.interior)
    (hQσ : ∀ z ∈ Q, W z ∈ interior Ω ∧ ∀ᶠ z' in 𝓝 z, σ (W z').1 (W z').2 = 0)
    (hφ : Continuous fun p : ℝ × Y => φ p.1 p.2) (hφ0 : ∀ t y, 0 ≤ φ t y)
    (hφQ : ∀ t y, σ t y = 0 → φ t y ≠ 0 → (t, y) ∈ W '' Q) :
    let A := ∫ z : surface C in {z | ↑z ∈ Q}, φ (W z).1 (W z).2 ∂(surfaceMetric hX).volume
    A ≤ K ^ 2 * curveIntegral e σ foot φ ∧ curveIntegral e σ foot φ ≤ K ^ 2 * A := by
  choose H hH using fun (c : ℂ) (z : C.Domain) => surjective_tangentVector (he := he) (p := W z)
    (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z (c * X z : ℂ))
  have hHb (z : C.Domain) (hz : z ∈ C.interior) (s t : ℝ) :
      ‖s • H 1 z + t • H I z‖ ≤ K * ‖(s + t * I : ℂ)‖ ∧
        ‖(s + t * I : ℂ)‖ ≤ K * ‖s • H 1 z + t • H I z‖ := by
    refine hK z hz _ _ ?_
    set D : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z
    have k1 : D (X z * (s + t * I)) = s • D (1 * X z) + t • D (I * X z) := by
      rw [← map_smul, ← map_smul, ← map_add]
      refine congrArg D ?_
      simp only [real_smul]
      ring
    exact k1.trans ((tangentVector_smul_add_smul _ _ _ _ _).trans
      (congrArg₂ (fun a b : ℝ × EuclideanSpace ℝ (Fin 3) => s • a + t • b) (hH 1 z) (hH I z))).symm
  have hH1 (z : C.Domain) (hz : z ∈ C.interior) : ‖H 1 z‖ ≤ K ∧ 1 ≤ K * ‖H 1 z‖ ∧ ‖H I z‖ ≤ K := by
    have h1 := hHb z hz 1 0
    have h2 := hHb z hz 0 1
    simp only [one_smul, zero_smul, add_zero, zero_add, ofReal_one, ofReal_zero, zero_mul, one_mul,
      norm_one, norm_I, mul_one] at h1 h2
    exact ⟨h1.1, h1.2, h2.1⟩
  have hK0 (z : C.Domain) (hz : z ∈ C.interior) : 0 < K := by
    by_contra! h
    linarith [(hH1 z hz).2.1, mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg (H 1 z))]
  have hh (z : C.Domain) (hz : z ∈ C.interior) :
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z (X z) = tangentVector e (W z) (H 1 z) ∧
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) W z (I * X z : ℂ) = tangentVector e (W z) (H I z) ∧
      LinearIndependent ℝ ![H 1 z, H I z] := by
    refine ⟨?_, (hH I z).symm, LinearIndependent.pair_iff.2 fun s t h => ?_⟩
    · simpa only [one_mul] using (hH 1 z).symm
    · have h1 := (hHb z hz s t).2
      rw [h, norm_zero, mul_zero] at h1
      simpa [Complex.ext_iff] using norm_le_zero_iff.1 h1
  set a : C.Domain → ℝ := fun z => √(‖H 1 z‖ ^ 2 * ‖H I z‖ ^ 2 - ⟪H 1 z, H I z⟫ ^ 2)
  have hlow (z : C.Domain) (hz : z ∈ C.interior) : 1 ≤ K ^ 2 * a z := by
    have h1 := sq_le_sqrt_sub_inner_sq (h := H 1 z) (h' := H I z) (c := K⁻¹)
      (inv_nonneg.2 (hK0 z hz).le) fun s t => by
        rw [inv_mul_le_iff₀ (hK0 z hz)]
        exact (hHb z hz s t).2
    rwa [inv_pow, inv_le_iff_one_le_mul₀' (pow_pos (hK0 z hz) 2)] at h1
  have hup (z : C.Domain) (hz : z ∈ C.interior) : a z ≤ K ^ 2 := by
    obtain ⟨h1, -, h2⟩ := hH1 z hz
    refine (Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))).trans ?_
    rw [← mul_pow, Real.sqrt_sq (by positivity), sq]
    exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  have hQm : IsCompact {z : surface C | (z : C.Domain) ∈ Q} :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      (hQC.trans_eq Subtype.range_coe.symm)).2 hQ
  have hac : ContinuousOn a C.interior := by
    obtain ⟨h1, h2⟩ := continuousOn_components (he := he) hX hW hh
    exact (((h1.norm.pow 2).mul (h2.norm.pow 2)).sub ((h1.inner h2).pow 2)).sqrt
  have c1 : ContinuousOn (fun z : surface C => φ (W z).1 (W z).2) {z | (z : C.Domain) ∈ Q} :=
    hφ.comp_continuousOn (hW.continuousOn.comp continuous_subtype_val.continuousOn fun z _ => z.2)
  have i1 := c1.integrableOn_compact (μ := (surfaceMetric hX).volume) hQm
  have i2 := ((hac.comp continuous_subtype_val.continuousOn fun z _ => z.2).mul
    c1).integrableOn_compact (μ := (surfaceMetric hX).volume) hQm
  intro A
  rw [curveIntegral_eq_integral_surface hu hu0 hv hv1 hσ hd hX hW hWi hh hQ hQC hQσ hφ hφQ,
    ← integral_const_mul, ← integral_const_mul]
  refine ⟨setIntegral_mono_on i1 (i2.const_mul _) hQm.measurableSet fun z hz => ?_,
    setIntegral_mono_on i2 (i1.const_mul _) hQm.measurableSet fun z hz => ?_⟩
  · rw [← mul_assoc]
    exact le_mul_of_one_le_left (hφ0 _ _) (hlow z (hQC hz))
  · exact mul_le_mul_of_nonneg_right (hup z (hQC hz)) (hφ0 _ _)

end Immersion

section Graph

variable {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {C : Parametrisation Y}
  [T2Space C.Domain] [IsManifold 𝓘(ℂ) ω C.Domain]
  {ς : C.Domain → ℤˣ} {q : C.Domain → ℤ} {b : C.Domain → ℝ × FarFloer.Taubes.Space}
  {X : C.Domain → ℂ} {T₀ : C.Domain → ℂ →L[ℝ] ℂ} {A₀ : C.Domain → ℝ → ℂ →L[ℝ] ℂ}
  {E : TangentBundle (𝓡 3) Y → Y}
  (hC : IsFramedCurve α J C ς q b X T₀ A₀) {r₁ : ℝ} {n : ℕ} {x₀ : Fin n → Y}
  {κ : Fin n → ℂ → C.Domain} {U : Fin n → Set ℂ}
  (hbox : ∀ j, IsNormalBox α J E C b X r₁ (x₀ j) (κ j) (U j))
  (hcover : C.interior ⊆ ⋃ j, κ j '' U j) {f : C.Domain → ℂ}
  (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f C.interior)
  (hfr : ∃ r' < r₁, ∀ z ∈ C.interior, ‖fieldJet X f z‖ ≤ r')
  {W : C.Domain → ℝ × Y} (hW : W = (moved E C (frameSection α J C b f ())).map)

include hC hbox hcover hf hfr hW

/-- **The integral over the zeros** in terms of a surface in the normal discs of a curve. -/
theorem exists_forall_curveIntegral_le (hWi : InjOn W C.interior) : ∃ K > 0,
    ∀ (Ω : Set (ℝ × Y)) (σ P B : ℝ → Y → ℍ[ℝ]) (d : ℝ) (foot : ℝ × Y → ℝ × Y)
      (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (φ : ℝ → Y → ℝ) (Q : Set C.Domain),
      IsNormalSection he u (fun _ => v) Ω σ P B → IsRetraction e σ d foot R → IsCompact Q →
      Q ⊆ C.interior →
      (∀ z ∈ Q, W z ∈ interior Ω ∧ ∀ᶠ z' in 𝓝 z, σ (W z').1 (W z').2 = 0) →
      Continuous (fun p : ℝ × Y => φ p.1 p.2) → (∀ t y, 0 ≤ φ t y) →
      (∀ t y, σ t y = 0 → φ t y ≠ 0 → (t, y) ∈ W '' Q) →
        let A := ∫ z : surface C in {z | ↑z ∈ Q}, φ (W z).1 (W z).2
          ∂(surfaceMetric hC.isSurfaceField).volume
        A ≤ K * curveIntegral e σ foot φ ∧ curveIntegral e σ foot φ ≤ K * A := by
  obtain ⟨-, -, -, -, hCs, -⟩ := hC.isCurve
  obtain ⟨-, K, hK⟩ := exists_norm_graphTerm_le (he := he) hv hC.isSurfaceField hbox hcover hf hfr
  obtain ⟨r', hr', hfr'⟩ := hfr
  have hfn (z : C.Domain) (hz : z ∈ C.interior) : ‖f z‖ < r₁ :=
    (norm_fst_le (fieldJet X f z)).trans_lt ((hfr' z hz).trans_lt hr')
  have hWs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ W C.interior :=
    hW ▸ contMDiffOn_moved hbox hcover hCs hf hfn
  set K' := (|K| + 1) * (1 + 2 * |r'|)
  refine ⟨K' ^ 2, by positivity, fun Ω σ P B d foot R φ Q hσ hd hQ hQC hQσ hφ hφ0 hφQ =>
    curveIntegral_le_of_immersion hu hu0 hv hv1 hσ hd hC.isSurfaceField hWs hWi
      (fun z hz c h hh => ?_) hQ hQC hQσ hφ hφ0 hφQ⟩
  subst hW
  set df : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z
  have h1 : ‖df (X z * c)‖ ≤ 2 * |r'| * ‖c‖ := by
    have k1 : X z * c = c.re • X z + c.im • (I * X z) := by
      apply Complex.ext <;> simp <;> ring
    have k2 : ‖df (X z)‖ ≤ |r'| ∧ ‖df (I * X z)‖ ≤ |r'| := by
      have k3 := ((norm_snd_le (fieldJet X f z)).trans (hfr' z hz)).trans (le_abs_self r')
      exact ⟨(norm_fst_le _).trans k3, (norm_snd_le _).trans k3⟩
    rw [k1, map_add, map_smul, map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [mul_le_mul (abs_re_le_norm c) k2.1 (norm_nonneg _) (norm_nonneg c),
      mul_le_mul (abs_im_le_norm c) k2.2 (norm_nonneg _) (norm_nonneg c)]
  have h2 : ‖(c, df (X z * c))‖ ≤ (1 + 2 * |r'|) * ‖c‖ := by
    refine max_le ?_ ?_ <;> nlinarith [mul_nonneg (abs_nonneg r') (norm_nonneg c), norm_nonneg c]
  obtain ⟨h3, h4⟩ := (hK z hz).2 (c, df (X z * c)) h <| Eq.trans ((mfderiv_map
    ((hWs.contMDiffAt (isOpen_punctured.mem_nhds hz)).mdifferentiableAt (by simp)) _).trans
      (curveDeriv_moved_mul hbox hcover hCs hf hfn hz c)).symm hh
  constructor
  · refine h3.trans ((mul_le_mul (le_abs_self K) h2 (norm_nonneg _) (abs_nonneg K)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (norm_nonneg c)
  · refine (norm_fst_le (c, df (X z * c))).trans (h4.trans ?_)
    gcongr
    refine (le_abs_self K).trans ?_
    nlinarith [abs_nonneg K, abs_nonneg r', mul_nonneg (abs_nonneg K) (abs_nonneg r')]

end Graph

end SeibergWitten.VortexSurface
