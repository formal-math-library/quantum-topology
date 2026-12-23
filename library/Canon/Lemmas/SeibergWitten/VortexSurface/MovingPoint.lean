/-
The change in time of a section at the points of its curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentSection
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscDerivative

/-!
# Sections at moving points of a curve

A section of a line bundle vanishes on a curve, and its derivative there is complex linear.  If the
curve is not tangent to the time direction at a point, the section changes in time there.

## Main result

* `SeibergWitten.VortexSurface.deriv_ne_zero_of_isSectionAt`
-/

open EmbeddedContact FarFloer.Taubes Filter Manifold Module SeibergWitten.VortexLine Topology
open scoped ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The kernel of a complex linear map of rank one is a plane. -/
private theorem exists_eq_of_apply_eq_zero {D : ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {a : ℍ[ℝ]} (ha : a * a = -1)
    (hD : ∀ h, D (a * h) + a * D h = 0) (h0 : ∃ h, D h ≠ 0) {P : ℂ →ₗ[ℝ] ℍ[ℝ]}
    (hP : Function.Injective P) (hDP : ∀ c, D (P c) = 0) {x : ℍ[ℝ]} (hx : D x = 0) :
    ∃ c, P c = x := by
  obtain ⟨h, hh⟩ := h0
  have h1 : LinearIndependent ℝ ![D h, a * D h] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have h1 : (s + t * a : ℍ[ℝ]) * D h = 0 := by
      rw [← hst, add_mul, mul_assoc, Quaternion.coe_mul_eq_smul, Quaternion.coe_mul_eq_smul]
    have h2 := eq_neg_of_add_eq_zero_right ((mul_eq_zero.1 h1).resolve_right hh)
    have h3 : (t * a * (t * a) : ℍ[ℝ]) = (t * t : ℝ) * (a * a) := by
      rw [Quaternion.coe_mul, ← mul_assoc, mul_assoc (t : ℍ[ℝ]) a, ← Quaternion.coe_commutes t a,
        ← mul_assoc, mul_assoc]
    have h4 : -(t * t) = s * s := by
      rw [h2, ha] at h3
      have h4 := congrArg (fun q : ℍ[ℝ] => q.re) h3
      simpa using h4.symm
    constructor <;> nlinarith [mul_self_nonneg s, mul_self_nonneg t]
  have h2 : 2 ≤ finrank ℝ (LinearMap.range (D : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])) := by
    refine (finrank_span_eq_card h1).ge.trans (Submodule.finrank_mono (Submodule.span_le.2 ?_))
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨h, rfl⟩
    · exact ⟨-(a * h), (map_neg D _).trans (neg_eq_of_add_eq_zero_right (hD h))⟩
  have h3 := LinearMap.finrank_range_add_finrank_ker (D : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])
  have h4 : LinearMap.range P ≤ LinearMap.ker (D : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) := by
    rintro _ ⟨c, rfl⟩
    exact hDP c
  have h5 := (LinearMap.finrank_range_of_inj hP).trans Complex.finrank_real_complex
  have h6 := Submodule.eq_of_le_of_finrank_le h4 (by
    rw [h5]
    rw [Quaternion.finrank_eq_four] at h3
    omega)
  exact h6.ge hx

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- A section changes in time at the points of its curve where the curve is not tangent to the time
direction. -/
theorem deriv_ne_zero_of_isSectionAt {v : Y → Fin 3 → ℝ} {ι : Type*} {T : ι → LinearTube e}
    {k : ι → ℕ} {C : Parametrisation Y} {σ : ℝ → Y → ℍ[ℝ]} (hv : ∀ y, v y ⬝ᵥ v y = 1)
    (hσ : ∀ p, IsSectionAt he u v T k C.image σ p) {z : C.Domain} (hz : z ∈ C.interior)
    (hC : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ C.map C.interior)
    (hi : Function.Injective (curveDeriv C z)) (hz1 : ∀ a, curveDeriv C z a ≠ (1, 0)) :
    deriv (fun s => σ s (C.map z).2) (C.map z).1 ≠ 0 := by
  have : T1Space C.Domain := ChartedSpace.t1Space ℂ C.Domain
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2 :=
    fun p => (hσ p).eventually_contMDiffAt.self_of_nhds
  have h2 : C.interior ∈ 𝓝 z := C.punctures.finite_toSet.isClosed.isOpen_compl.mem_nhds hz
  have h3 := (hC.contMDiffAt h2).mdifferentiableAt (by simp)
  have h4 : ∀ᶠ z' in 𝓝 z, σ (C.map z').1 (C.map z').2 = 0 := by
    filter_upwards [h2] with z' hz'
    exact (hσ (C.map z')).eventually_eq_zero_iff.self_of_nhds.2 (.inl ⟨z', hz', rfl⟩)
  have hz' : C.map z ∈ C.image := ⟨z, hz, rfl⟩
  obtain ⟨L, hL⟩ := exists_linearEquiv_tangentVector he (C.map z)
  intro h5
  obtain ⟨a, ha⟩ := exists_eq_of_apply_eq_zero (D := derivMap e σ (C.map z))
    (imQ_mul_self_of_dotProduct_self (hv (C.map z).2)) (fun h => by
      rw [derivMap_apply, derivMap_apply]
      exact (hσ _).eventually_defect.self_of_nhds hz' h)
    (((hσ _).exists_ne_zero hz').imp fun h hh => by rwa [derivMap_apply])
    (P := L.symm.toLinearMap ∘ₗ (curveDeriv C z).toLinearMap) (L.symm.injective.comp hi)
    (fun c => derivMap_eq_zero_of_mfderiv_eq h3 h1 h4 (c := c)
      ((mfderiv_map h3 c).trans ((L.apply_symm_apply _).symm.trans (hL _)))) (x := 1)
    ((derivMap_apply _ _ _).trans ((pathDeriv_unit_zero σ _ _).trans h5))
  refine hz1 a ?_
  have h6 : curveDeriv C z a = L 1 := (L.apply_symm_apply _).symm.trans (congrArg L ha)
  rw [h6, hL]
  refine Prod.ext Quaternion.re_one ?_
  simp [tangentVector]
  rfl

end SeibergWitten.VortexSurface
