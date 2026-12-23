/-
The closed orbits of a section determine the class of the spin-c structure.
-/
import Canon.Lemmas.GaugeAnalysis.Proofs.ContactClauses
import Canon.Lemmas.Manifold.FrameHodge.SupBound
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionClass

/-!
# The orbits of a section and the class of the spin-c structure

A spin-c structure has a section that vanishes at given closed orbits with given multiplicities if
and only if it is the translate of the structure of the flow by the class of the orbits.

## Main results

* `SeibergWitten.VortexSurface.exists_isOrbitSection_iff`: this statement.
-/

open AlgebraicTopology Complex Manifold Set SmoothEulerStructure
open scoped ContDiff Manifold Quaternion Matrix

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} [T2Space Y] [CompactSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}
  {ι : Type*} [Finite ι] {T : ι → LinearTube e}
  (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hvT : ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius → v (T i p) = ![1, 0, 0])
  {w : (y : Y) → TangentSpace (𝓡 3) y} (hw : IsRelativeVectorField (𝓡 3) w)
  (hwv : ∀ y, direction he w y = v y)
include hd hv hv1 hvT hwv

/-- A section without zeros. -/
private theorem exists_isOrbitSection_zero :
    ∃ (u : (y : Y) → TangentSpace (𝓡 3) y) (hu : IsRelativeVectorField (𝓡 3) u) (σ : Y → ℍ[ℝ]),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y)) ∧
      (∀ i, ∃ d > 0, ∀ p : ℝ × ℂ, ‖p.2‖ < d → direction he u (T i p) = ![-1, 0, 0]) ∧
      SmoothEulerStructure.mk u hu = SmoothEulerStructure.mk w hw ∧
      IsOrbitSection he u v T 0 σ := by
  obtain ⟨w', hws, hw0, hwv'⟩ := Cylinder.exists_field_direction hv hv1 he
  have h1 : Quaternion.normSq (orbitSpinor 1) = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, norm_orbitSpinor, norm_one, one_mul]
  obtain ⟨G, d, hd0, hG, hG1, hGT, -⟩ := exists_unit_eq_tube he hd
    (fun i => ⟨(T i).radius_pos, le_rfl⟩)
    (g := fun _ _ => orbitSpinor 1) (fun _ => contDiffOn_const) (fun _ _ _ => rfl) fun _ _ _ => h1
  obtain ⟨u, hu0, hus, hu⟩ := exists_conjugate_field (he := he) hw0 hws hG hG1
  have hur := isRelativeVectorField_of_contMDiff hus hu0
  refine ⟨u, hur, G, hus,
    fun i => ⟨min d (T i).radius, lt_min hd0 (T i).radius_pos, fun p hp => ?_⟩, ?_,
    hG, fun y => ?_, fun y hy => ?_, fun i => ⟨d, 0, hd0, fun p hp => ?_⟩⟩
  · obtain ⟨h2, h3⟩ := lt_min_iff.1 hp
    have h4 := hu (T i p)
    rw [hwv', hvT i p h3, hGT i p h2, mul_assoc, imQ_mul_orbitSpinor, ← mul_assoc,
      Quaternion.star_mul_self, h1, Quaternion.coe_one, one_mul] at h4
    simpa only [imVec_imQ] using congrArg imVec h4
  · have h2 : SmoothEulerStructure.mk u hur =
        SmoothEulerStructure.mk w' (isRelativeVectorField_of_contMDiff hws hw0) :=
      Quotient.sound (homologous_of_conjugation he hws hw0 hus hu0 hG.continuous hG1 hu)
    exact h2.trans (mk_eq_of_direction_eq he _ hw fun y => by rw [hwv', hwv])
  · rw [hu, hwv', ← mul_assoc, ← mul_assoc, Quaternion.self_mul_star, hG1, Quaternion.coe_one,
      one_mul]
  · simpa [hy] using hG1 y
  · rw [hGT i p hp]
    simp

variable [ConnectedSpace Y]
  {h : ι → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} (hh : ∀ i, HasCoreClass (T i) (h i))
include hh

/-- Sections with given closed orbits exist for the translate by the class of the orbits. -/
private theorem exists_isOrbitSection_of_class (m : ι → ℕ) :
    ∃ (u : (y : Y) → TangentSpace (𝓡 3) y) (hu : IsRelativeVectorField (𝓡 3) u) (σ : Y → ℍ[ℝ]),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y)) ∧
      (∀ i, ∃ d > 0, ∀ p : ℝ × ℂ, ‖p.2‖ < d → direction he u (T i p) = ![-1, 0, 0]) ∧
      IsTranslate (∑ᶠ i, m i • h i) (SmoothEulerStructure.mk w hw) (SmoothEulerStructure.mk u hu) ∧
      IsOrbitSection he u v T m σ := by
  classical
  obtain ⟨o, -, -⟩ := FrameHodge.exists_orientedFrame he
  obtain ⟨δ, hδ⟩ := GaugeAnalysis.exists_equiv_isTranslate o
  cases nonempty_fintype ι
  simp only [hδ, finsum_eq_sum_of_fintype]
  obtain ⟨N, hN⟩ : ∃ N, ∑ i, m i = N := ⟨_, rfl⟩
  induction N generalizing m with
  | zero =>
    obtain ⟨u, hu, σ, h1, h2, h3, h4⟩ := exists_isOrbitSection_zero hd hv hv1 hvT hw hwv
    have h5 : m = 0 := funext fun i => Finset.sum_eq_zero_iff.1 hN i (Finset.mem_univ i)
    exact ⟨u, hu, σ, h1, h2, by simp [h3, h5], h5 ▸ h4⟩
  | succ N ih =>
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra! h1
      simp [h1] at hN
    obtain ⟨n, rfl⟩ : ∃ n, m = n + Pi.single i 1 := ⟨m - Pi.single i 1, by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp
        omega
      · simp [hj]⟩
    obtain ⟨u, hu, σ, h1, h2, h3, h4⟩ := ih n (by simpa [Finset.sum_add_distrib] using hN)
    obtain ⟨u', hu', σ', h5, h6, h7, h8⟩ := exists_isOrbitSection_add hd hu h1 h2 h4 i (hh i)
    refine ⟨u', hu', σ', h5, h6, ?_, h8⟩
    rw [(hδ _ _ _).1 h7, h3, add_assoc]
    simp [add_smul, Finset.sum_add_distrib, Pi.single_apply]

/-- **The closed orbits of a section** determine the class of the spin-c structure. -/
theorem exists_isOrbitSection_iff {u : (y : Y) → TangentSpace (𝓡 3) y}
    (hu : IsRelativeVectorField (𝓡 3) u)
    (hus : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (huT : ∀ i, ∃ d > 0, ∀ p : ℝ × ℂ, ‖p.2‖ < d → direction he u (T i p) = ![-1, 0, 0])
    (m : ι → ℕ) : (∃ σ, IsOrbitSection he u v T m σ) ↔ IsTranslate (∑ᶠ i, m i • h i)
      (SmoothEulerStructure.mk w hw) (SmoothEulerStructure.mk u hu) := by
  obtain ⟨u', hu', σ', hus', huT', h1, h2⟩ :=
    exists_isOrbitSection_of_class hd hv hv1 hvT hw hwv hh m
  obtain ⟨o, -, -⟩ := FrameHodge.exists_orientedFrame he
  refine ⟨fun ⟨σ, hσ⟩ => hσ.mk_eq hd hu hu' hus hus' huT huT' h2 ▸ h1, fun h3 => ?_⟩
  exact h2.exists_of_mk_eq hd hu' hu hus' hus huT' huT
    ((GaugeAnalysis.existsUnique_isTranslate o _ _).unique h1 h3) hvT

end SeibergWitten.VortexSurface
