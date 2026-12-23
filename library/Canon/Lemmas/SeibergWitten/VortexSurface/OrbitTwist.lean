/-
Sections with one more closed orbit.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSection
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeTurn
import Canon.Lemmas.SeibergWitten.VortexSurface.TwistClass

/-!
# One more orbit

Twisting the field of a spin-c structure along a closed orbit adds the class of the orbit to the
spin-c structure. A section with zeros along closed orbits is changed in the tube of the orbit to a
section with one zero more there.

## Main results

* `SeibergWitten.VortexSurface.exists_isOrbitSection_add`: the section.
-/

open Complex Manifold Set
open scoped ContDiff Manifold Quaternion Matrix

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  [T2Space Y]

/-- A map that is constant in a tube is changed near the core of the tube. -/
private theorem exists_replace (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {T : LinearTube e} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ T.radius) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : ℂ → W} (hf : ContDiff ℝ ∞ f) {c : W}
    (hc : ∀ z, 3 / 5 * δ ≤ ‖z‖ → f z = c) {g : Y → W} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ g)
    (hgT : ∀ p : ℝ × ℂ, ‖p.2‖ < δ → g (T p) = c) :
    ∃ G : Y → W, ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ G ∧ (∀ p : ℝ × ℂ, ‖p.2‖ < δ → G (T p) = f p.2) ∧
      ∀ y ∉ T.image δ, G y = g y := by
  have h0 (p : ℝ × ℂ) (hp : 3 / 5 * δ ≤ ‖p.2‖) : f p.2 - c = 0 := by rw [hc _ hp, sub_self]
  have hδ1 : 3 / 5 * δ < δ := by linarith
  refine ⟨fun y => g y + T.extend (fun p => f p.2 - c) y, hg.add (T.contMDiff_extend he
    ((hf.comp contDiff_snd).sub contDiff_const) (fun _ _ => rfl) (hδ1.trans_le hδ') h0),
    fun p hp => ?_, fun y hy => ?_⟩
  · dsimp only
    rw [hgT p hp, T.extend_apply (fun _ _ => rfl) (hp.trans_le hδ'), add_sub_cancel]
  · dsimp only
    by_cases h1 : y ∈ T.image T.radius
    · obtain ⟨p, hp, rfl⟩ := h1
      rw [T.extend_apply (fun _ _ => rfl) hp,
        h0 p (hδ1.le.trans (not_lt.1 fun h => hy ⟨p, h, rfl⟩)), add_zero]
    · rw [T.extend_eq_zero h1, add_zero]

variable [CompactSpace Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {v : Y → Fin 3 → ℝ} {ι : Type*} {T : ι → LinearTube e}

/-- **Sections with one more orbit.** -/
theorem exists_isOrbitSection_add
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {u : (y : Y) → TangentSpace (𝓡 3) y} (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hus : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (huT : ∀ i, ∃ d > 0, ∀ p : ℝ × ℂ, ‖p.2‖ < d → direction he u (T i p) = ![-1, 0, 0])
    {m : ι → ℕ} {σ : Y → ℍ[ℝ]} (hσ : IsOrbitSection he u v T m σ) [DecidableEq ι] (i : ι) {h}
    (hi : HasCoreClass (T i) h) :
    ∃ (u' : (y : Y) → TangentSpace (𝓡 3) y)
      (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u') (σ' : Y → ℍ[ℝ]),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, u' y⟩ : TangentBundle (𝓡 3) Y)) ∧
      (∀ i, ∃ d > 0, ∀ p : ℝ × ℂ, ‖p.2‖ < d → direction he u' (T i p) = ![-1, 0, 0]) ∧
      SmoothEulerStructure.IsTranslate h (SmoothEulerStructure.mk u hu)
        (SmoothEulerStructure.mk u' hu') ∧ IsOrbitSection he u' v T (m + Pi.single i 1) σ' := by
  choose d k hd0 hdk using hσ.eventually_eq
  choose d' hd' hdT using huT
  obtain ⟨δ, hδ, hδd, hδd', hδT⟩ : ∃ δ > 0, δ ≤ d i ∧ δ ≤ d' i ∧ δ ≤ (T i).radius :=
    ⟨min (d i) (min (d' i) (T i).radius), lt_min (hd0 i) (lt_min (hd' i) (T i).radius_pos),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have huT (p : ℝ × ℂ) (hp : ‖p.2‖ < δ) := hdT i p (hp.trans_le hδd')
  obtain ⟨n, hn, hnT, hn'⟩ := exists_replace he hδ hδT (contDiff_twistDirection hδ)
    (fun z => twistDirection_of_ge hδ) (contMDiff_direction he u hus hu.2.1) huT
  obtain ⟨g, hg, hgT, hg'⟩ := exists_replace he hδ hδT contDiff_twistTurn
    (fun z => twistTurn_of_ge hδ) contMDiff_const fun _ _ => rfl
  obtain ⟨q, hq, hqT, hq'⟩ := exists_replace he hδ hδT (contDiff_twistSection hδ)
    (fun z => twistSection_of_ge hδ) contMDiff_const fun _ _ => rfl
  have hn1 (y : Y) : n y ⬝ᵥ n y = 1 := by
    by_cases hy : y ∈ (T i).image δ
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [hnT p hp, twistDirection_dotProduct_self]
    · rw [hn' y hy, dotProduct_direction_self he u (hu.2.1 y)]
  have hg1 (y : Y) : Quaternion.normSq (g y) = 1 := by
    by_cases hy : y ∈ (T i).image δ
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [hgT p hp, normSq_twistTurn]
    · rw [hg' y hy, map_one]
  obtain ⟨w, hws, hw0, hwn⟩ := Cylinder.exists_field_direction hn hn1 he
  obtain ⟨u', hu0', hus', hu'⟩ := exists_conjugate_field (he := he) hw0 hws hg hg1
  have hu1 := isRelativeVectorField_of_contMDiff hus' hu0'
  have hw := isRelativeVectorField_of_contMDiff hws hw0
  have hout {j : ι} (hj : j ≠ i) (p : ℝ × ℂ) (hp : ‖p.2‖ < (T j).radius) : T j p ∉ (T i).image δ :=
    fun ⟨p', hp', h⟩ => disjoint_left.1 (hd hj) ⟨p, hp, rfl⟩ ⟨p', lt_of_lt_of_le hp' hδT, h⟩
  refine ⟨u', hu1, fun y => σ y * q y, hus', fun j => ?_, ?_, 
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hσ.contMDiff hq, fun y => ?_, fun y hy => ?_,
    fun j => ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · refine ⟨δ / 4, by positivity, fun p hp => ?_⟩
      have hp' : ‖p.2‖ < δ := by linarith
      have h1 := hu' (T j p)
      rw [hwn, hnT p hp', hgT p hp', twistDirection_of_le hδ hp.le, twistTurn_of_le hδ hp.le] at h1
      have h2 : star (-imQ ![0, 0, 1]) * imQ ![1, 0, 0] * -imQ ![0, 0, 1] = imQ ![-1, 0, 0] := by
        ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      simpa only [imVec_imQ] using congrArg imVec (h1.trans h2)
    · refine ⟨min (d' j) (T j).radius, lt_min (hd' j) (T j).radius_pos, fun p hp => ?_⟩
      have h1 := hu' (T j p)
      have h2 := hout hj p (hp.trans_le (min_le_right _ _))
      rw [hwn, hn' _ h2, hg' _ h2, hdT j p (hp.trans_le (min_le_left _ _)), star_one, one_mul,
        mul_one] at h1
      simpa only [imVec_imQ] using congrArg imVec h1
  · rw [show SmoothEulerStructure.mk u' hu1 = SmoothEulerStructure.mk w hw from Quotient.sound
      (homologous_of_conjugation he hws hw0 hus' hu0' hg.continuous hg1 hu')]
    exact isTranslate_of_twistDirection he hδ hδT hi hu hus hw huT
      (fun p hp => by rw [hwn, hnT p hp])
      fun y hy => by rw [hwn, hn' y hy]
  · rw [← mul_assoc, hσ.imQ_mul, mul_assoc, mul_assoc, hu', hwn]
    congr 1
    by_cases hy : y ∈ (T i).image δ
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [hqT p hp, hgT p hp, hnT p hp, huT p hp, imQ_mul_twistSection]
    · rw [hq' y hy, hg' y hy, hn' y hy]
      simp
  · rcases mul_eq_zero.1 hy with h1 | h1
    · obtain ⟨j, t, hj, rfl⟩ := hσ.exists_eq y h1
      exact ⟨j, t, by simp [hj], rfl⟩
    · by_cases hy : y ∈ (T i).image δ
      · obtain ⟨p, hp, rfl⟩ := hy
        rw [hqT p hp] at h1
        have h2 : p.2 = 0 := by_contra fun h => twistSection_ne_zero h h1
        exact ⟨i, p.1, by simp, congrArg (T i) (Prod.ext rfl h2)⟩
      · exact absurd ((hq' y hy).symm.trans h1) one_ne_zero
  · rcases eq_or_ne j i with rfl | hj
    · refine ⟨δ / 4, k j, by positivity, fun p hp => ?_⟩
      have hp' : ‖p.2‖ < δ := by linarith
      rw [hqT p hp', mul_twistSection_of_le hδ hp.le, hdk j p (hp'.trans_le hδd),
        spinorSMul_orbitSpinor]
      congr 1
      simp only [Pi.add_apply, Pi.single_eq_same]
      ring
    · refine ⟨min (d j) (T j).radius, k j, lt_min (hd0 j) (T j).radius_pos, fun p hp => ?_⟩
      rw [hq' _ (hout hj p (hp.trans_le (min_le_right _ _))), mul_one,
        hdk j p (hp.trans_le (min_le_left _ _))]
      simp [hj]

end SeibergWitten.VortexSurface
