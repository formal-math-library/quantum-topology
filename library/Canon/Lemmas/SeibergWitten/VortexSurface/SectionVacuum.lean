/-
Vacua with the phases of powers along closed orbits.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.VortexSet
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitTurn
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitVacuum

/-!
# The vacuum of an orbit set

A section with zeros along closed orbits gives a vacuum off the orbits. For a field of the same
spin-c structure its phases along the orbits are those of powers.

## Main results

* `SeibergWitten.VortexSurface.IsOrbitSection.mul`: sections for conjugate fields.
* `SeibergWitten.VortexSurface.IsOrbitSection.exists_vacuum`: the vacuum.
-/

open Manifold MonopoleFloer Set SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u X : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {ι : Type*} {T : ι → LinearTube e}
  {m : ι → ℕ} {σ k : Y → ℍ[ℝ]}

/-- A section for a conjugate field, with the phases of powers. -/
theorem IsOrbitSection.mul (h : IsOrbitSection he u v T m σ)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ k) (hk1 : ∀ y, Quaternion.normSq (k y) = 1)
    (hX : ∀ y, imQ (direction he X y) = star (k y) * imQ (direction he u y) * k y)
    (hT : ∀ i, ∃ d > 0, ∀ p : ℝ × ℂ, ‖p.2‖ < d → σ (T i p) * k (T i p) = orbitSpinor (p.2 ^ m i)) :
    IsOrbitSection he X v T m fun y => σ y * k y where
  contMDiff := contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) h.contMDiff hk
  imQ_mul y := by
    rw [direction_eq_conjVec hX, mul_imQ_conjVec (hk1 y), ← h.imQ_mul, mul_assoc]
  exists_eq y hy := by
    refine h.exists_eq y (norm_eq_zero.1 ?_)
    have h1 : ‖k y‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self, hk1,
        one_pow]
    rw [← mul_one ‖σ y‖, ← h1, ← norm_mul, hy, norm_zero]
  eventually_eq i := by
    obtain ⟨d, hd, h1⟩ := hT i
    exact ⟨d, 0, hd, fun p hp => by simpa using h1 p hp⟩

variable [T2Space Y] [CompactSpace Y] [Finite ι]

/-- **The vacuum of an orbit set** in the class of a spin-c structure: for a conjugate field its
phases along the orbits are those of powers. -/
theorem IsOrbitSection.exists_vacuum (hσ : IsOrbitSection he u v T m σ)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hu0 : ∀ y, u y ≠ 0)
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (hT : ∀ i, (T i).IsAdapted he u v b)
    (hv : ∀ y, FrameHodge.codifferential he (fun k x => v x k) y = 0) :
    ∃ (k : Y → ℍ[ℝ]) (X : (y : Y) → TangentSpace (𝓡 3) y) (x : MonopoleFloer.Field Y) (r : ℝ),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ k ∧ (∀ y, Quaternion.normSq (k y) = 1) ∧ (∀ y, X y ≠ 0) ∧
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, X y⟩ : TangentBundle (𝓡 3) Y)) ∧
      (∀ y, imQ (direction he X y) = star (k y) * imQ (direction he u y) * k y) ∧ 0 < r ∧
      (∀ i (p : ℝ × ℂ), ‖p.2‖ < r → direction he X (T i p) = ![-1, 0, 0]) ∧
      LargeField.IsVacuum he X v (⋃ i, (T i).orbit) x ∧
      ∀ i (p : ℝ × ℂ), p.2 ≠ 0 → ‖p.2‖ < r → x.2 (T i p) = orbitSpinor ((p.2 / ‖p.2‖) ^ m i) := by
  obtain ⟨k, X, hk, hk1, hX0, hX, hkX, hr⟩ := hσ.exists_turn hd hu0 hu fun i =>
    ⟨_, (T i).radius_pos, (hT i).direction_eq⟩
  choose r hr0 hr using hr
  obtain ⟨r₀, hr₀, hrr⟩ := Pi.exists_forall_pos_add_lt hr0
  simp only [zero_add] at hrr
  have hσ' := hσ.mul hk hk1 hkX fun i => ⟨r i, hr0 i, fun p hp => (hr i p hp).2⟩
  obtain ⟨x, hx, hxσ⟩ := hσ'.exists_isVacuum hX0 hX hv
  have hsub : (⋃ i, (T i).orbit)ᶜ ⊆ {y | σ y * k y = 0}ᶜ := compl_subset_compl.2 fun y hy => by
    obtain ⟨i, t, -, rfl⟩ := hσ'.exists_eq y hy
    exact mem_iUnion.2 ⟨i, (t, 0), rfl, rfl⟩
  refine ⟨k, X, x, r₀, hk, hk1, hX0, hX, hkX, hr₀, fun i p hp => (hr i p (hp.trans (hrr i))).1,
    ⟨hx.contMDiffOn_form.mono hsub, hx.contMDiffOn_spinor.mono hsub,
      fun y hy => hx.norm_eq_one y (hsub hy), fun y hy => hx.imQ_mul y (hsub hy),
      fun y hy => hx.dirac_eq_zero y (hsub hy)⟩, fun i p hp0 hp => ?_⟩
  have h1 := (hr i p (hp.trans (hrr i))).2
  have h2 : σ (T i p) * k (T i p) ≠ 0 := by
    rw [h1, ← norm_ne_zero_iff, norm_orbitSpinor]
    exact norm_ne_zero_iff.2 (pow_ne_zero _ hp0)
  rw [hxσ _ h2, h1, norm_orbitSpinor, smul_orbitSpinor, norm_pow, div_pow, Complex.ofReal_inv,
    Complex.ofReal_pow, div_eq_inv_mul]

end SeibergWitten.VortexSurface
