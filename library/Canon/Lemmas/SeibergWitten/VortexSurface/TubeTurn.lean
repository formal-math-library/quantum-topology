/-
Conjugate fields, and maps from linear tubes to the unit quaternions.
-/
import Canon.Lemmas.Manifold.UnitExtension
import Canon.Lemmas.SeibergWitten.ConjugationChain
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Phase
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFields

/-!
# Turning fields near closed orbits

A map `g` to the unit quaternions turns a field into its conjugate, which gives the same spin-c
structure. A map that is given in disjoint linear tubes extends to the manifold.

## Main results

* `SeibergWitten.VortexSurface.exists_conjugate_field`: conjugate fields exist.
* `SeibergWitten.VortexSurface.exists_unit_eq_tube`: maps from tubes to the unit quaternions extend.
* `SeibergWitten.VortexSurface.exists_turn_near`: a unit field is conjugate to a constant one near a
  closed curve.
-/

open Filter Manifold Module Set Topology
open scoped ContDiff Manifold Quaternion Matrix

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

/-- A smooth curve in space misses a unit vector. -/
private theorem exists_forall_ne {γ : ℝ → Fin 3 → ℝ} (hγ : ContDiff ℝ 1 γ) :
    ∃ c : Fin 3 → ℝ, c ⬝ᵥ c = 1 ∧ c 1 ≠ 0 ∧ ∀ t, γ t ≠ -c := by
  have h1 : ContDiff ℝ 1 fun p : ℝ × ℝ => p.1 • γ p.2 :=
    contDiff_fst.smul (hγ.comp contDiff_snd)
  have h2 := h1.dense_compl_range_of_finrank_lt_finrank (by simp)
  obtain ⟨q, hq, hq'⟩ := h2.exists_mem_open (isOpen_ne_fun (continuous_apply (1 : Fin 3))
    (continuous_const (y := (0 : ℝ)))) ⟨fun _ => 1, one_ne_zero⟩
  have h3 : 0 < q ⬝ᵥ q := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [mul_self_pos.2 hq', mul_self_nonneg (q 0), mul_self_nonneg (q 2)]
  have h4 := Real.sqrt_pos.2 h3
  refine ⟨-((√(q ⬝ᵥ q))⁻¹ • q), ?_, ?_, fun t h => hq ⟨(√(q ⬝ᵥ q), t), ?_⟩⟩
  · rw [neg_dotProduct_neg, smul_dotProduct, dotProduct_smul, smul_smul, ← mul_inv,
      Real.mul_self_sqrt h3.le, smul_eq_mul, inv_mul_cancel₀ h3.ne']
  · simpa [h4.ne'] using hq'
  · simp only [h, neg_neg, smul_inv_smul₀ h4.ne']

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

/-- The conjugate of a field by a map to the unit quaternions. -/
theorem exists_conjugate_field {u : (y : Y) → TangentSpace (𝓡 3) y} (hu0 : ∀ y, u y ≠ 0)
    (hus : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    {g : Y → ℍ[ℝ]} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ y, Quaternion.normSq (g y) = 1) :
    ∃ u' : (y : Y) → TangentSpace (𝓡 3) y, (∀ y, u' y ≠ 0) ∧
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, u' y⟩ : TangentBundle (𝓡 3) Y)) ∧
      ∀ y, imQ (direction he u' y) = star (g y) * imQ (direction he u y) * g y := by
  have hn := contMDiff_direction he u hus hu0
  obtain ⟨w, h1, h2, h3⟩ := Cylinder.exists_field_direction (e := e)
    (v := fun y => conjVec (g y) (direction he u y))
    (by
      simp only [conjVec]
      exact imVecCLM.contMDiff.comp (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
        (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (contMDiff_star_quaternion hg)
          (imQCLM.contMDiff.comp hn)) hg))
    (fun y => by
      rw [conjVec_dotProduct_conjVec, hg1, dotProduct_direction_self he u (hu0 y)]
      norm_num) he
  exact ⟨w, h2, h1, fun y => by rw [h3, imQ_conjVec]⟩

variable [T2Space Y] {ι : Type*} [Finite ι] {T : ι → LinearTube e}

/-- **Maps from disjoint linear tubes to the unit quaternions extend.** -/
theorem exists_unit_eq_tube (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ (T i).radius) {g : ι → ℝ × ℂ → ℍ[ℝ]}
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) {p | ‖p.2‖ < ρ i})
    (hp : ∀ i t z, g i (t + (T i).period, z) = g i (t, z))
    (h1 : ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < ρ i → Quaternion.normSq (g i p) = 1) :
    ∃ (G : Y → ℍ[ℝ]) (d : ℝ), 0 < d ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ G ∧
      (∀ y, Quaternion.normSq (G y) = 1) ∧ (∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < d → G (T i p) = g i p) ∧
        ∀ y, (∀ i, y ∉ (T i).image (ρ i)) → G y = 1 := by
  have hn (q : ℍ[ℝ]) : ‖q‖ = 1 ↔ Quaternion.normSq q = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, mul_self_eq_one_iff, or_iff_left]
    exact fun h => by linarith [norm_nonneg q]
  have hi (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ i) : ‖p.2‖ < (T i).radius := hp.trans_le (hρ i).2
  obtain ⟨G, d, h2, h3, h4, h5⟩ := EmbeddedContact.Flat.exists_unit_eq (fun i => (T i).period_pos)
    (fun i => (hρ i).1) (fun i => (T i).contMDiffOn.mono (hi i))
    (fun i p hp => (LinearTube.isInvertible_mfderiv (he := he) (hi i p hp)).bijective)
    (fun i p q hp hq => (T i).eq_iff p q (hi i p hp) (hi i q hq))
    (fun i j hij => (hd hij).mono (image_mono (hi i)) (image_mono (hi j))) hg hp
    (fun i p hp => (hn _).2 (h1 i p hp))
  exact ⟨G, d, h2, h3, fun y => (hn _).1 (h4 y), h5⟩

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
/-- **Near a closed curve** a unit field is conjugate to a constant one. -/
theorem exists_turn_near {Ψ : ℝ × ℂ → Y} {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ)
    (hΨ : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Ψ {p | ‖p.2‖ < ρ})
    (hp : ∀ t z, ‖z‖ < ρ → Ψ (t + T, z) = Ψ (t, z)) {n : Y → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ y, n y ⬝ᵥ n y = 1) :
    ∃ (r : ℝ) (g : ℝ × ℂ → ℍ[ℝ]), (0 < r ∧ r ≤ ρ) ∧ ContDiffOn ℝ ∞ g {p | ‖p.2‖ < r} ∧
      (∀ t z, g (t + T, z) = g (t, z)) ∧ ∀ p : ℝ × ℂ, ‖p.2‖ < r →
        Quaternion.normSq (g p) = 1 ∧ imQ ![-1, 0, 0] = star (g p) * imQ (n (Ψ p)) * g p := by
  have hopen : IsOpen {p : ℝ × ℂ | ‖p.2‖ < ρ} := isOpen_lt (by fun_prop) continuous_const
  have hnΨ (p : ℝ × ℂ) (hp : ‖p.2‖ < ρ) : ContDiffAt ℝ ∞ (fun p => n (Ψ p)) p :=
    (hn.contMDiffAt.comp p (hΨ.contMDiffAt (hopen.mem_nhds hp))).contDiffAt
  obtain ⟨c, hc, hc1, hγ⟩ := exists_forall_ne (γ := fun t => n (Ψ (t, 0)))
    (contDiff_iff_contDiffAt.2 fun t => ((hnΨ (t, 0) (by simpa using hρ)).comp t
      (contDiff_id.prodMk contDiff_const).contDiffAt).of_le (by simp))
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t ∈ Icc 0 T, n (Ψ (t, z)) ≠ -c :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      (ContinuousAt.comp (f := Prod.swap) (x := ((0 : ℂ), t))
        (hnΨ (t, 0) (by simpa using hρ)).continuousAt
          continuous_swap.continuousAt).eventually_ne (hγ t)
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  set W : Set Y := Ψ '' {p | ‖p.2‖ < min ε ρ}
  have h3 : ∀ y ∈ W, n y ≠ -c := by
    rintro _ ⟨p, h3, rfl⟩
    obtain ⟨h4, h5⟩ := lt_min_iff.1 (mem_ofPred.1 h3)
    have h6 : Function.Periodic (fun t => Ψ (t, p.2)) T := fun t => hp t p.2 h5
    obtain ⟨t, ht, h7⟩ := h6.exists_mem_Ico₀ hT p.1
    exact h7 ▸ h2 (by simpa using h4) t (Ico_subset_Icc_self ht)
  set G : ℕ → Y → Fin 3 → ℝ := fun k =>
    if k = 0 then n else fun _ => if k = 1 then c else ![-1, 0, 0] with hG
  have hpos {a b : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (h : a ≠ -b) :
      0 < 1 + a ⬝ᵥ b := by
    have h4 : 0 < (a + b) ⬝ᵥ (a + b) := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h5 => h ?_
      exact eq_neg_of_add_eq_zero_left (dotProduct_self_eq_zero.1 h5.symm)
    rw [add_dotProduct, dotProduct_add, dotProduct_add, ha, hb, dotProduct_comm b a] at h4
    linarith
  have hG1 (k : ℕ) (y : Y) : G k y ⬝ᵥ G k y = 1 := by
    simp only [hG]
    split_ifs
    exacts [hn1 y, hc, by simp]
  obtain ⟨g, hg, hg1⟩ := exists_conjugating_of_chain (I := 𝓡 3) (W := W) (m := 2) (G := G)
    (fun k _ => ⟨by
      simp only [hG]
      split_ifs
      exacts [hn.contMDiffOn, contMDiffOn_const, contMDiffOn_const], fun y _ => hG1 k y⟩)
    (fun k hk y hy => hpos (hG1 k y) (hG1 (k + 1) y) (by
      interval_cases k
      · exact h3 y hy
      · intro h
        exact hc1 (by simpa [hG] using congrFun h 1))) 2 le_rfl
  have hW (p : ℝ × ℂ) (hp : ‖p.2‖ < min ε ρ) : Ψ p ∈ W := ⟨p, hp, rfl⟩
  refine ⟨min ε ρ, fun p => if ‖p.2‖ < min ε ρ then g (Ψ p) else 1,
    ⟨lt_min hε hρ, min_le_right _ _⟩, ?_, fun t z => ?_, fun p hp => ?_⟩
  · refine ContDiffOn.congr (f := fun p => g (Ψ p)) (contMDiffOn_iff_contDiffOn.1 (hg.comp
      (hΨ.mono fun p (hp : ‖p.2‖ < _) => hp.trans_le (min_le_right _ _)) hW)) fun p hp => if_pos hp
  · by_cases h4 : ‖z‖ < min ε ρ
    · simp only [if_pos h4, hp t z (h4.trans_le (min_le_right _ _))]
    · simp only [if_neg h4]
  · simp only [if_pos hp]
    exact hg1 _ (hW p hp)

end SeibergWitten.VortexSurface
