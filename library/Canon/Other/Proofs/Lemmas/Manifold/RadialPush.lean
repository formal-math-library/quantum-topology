import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Flow
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.PushForward
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pushing closed sets out of a ball radially

A closed set that misses a closed set which holds the centre of a ball and is star-shaped there is
pushed out of the ball along the rays from the centre, by an isotopy of compact support off the
star-shaped set. In a manifold the same holds in the image of the ball under a chart.

## Main results

* `Canon.exists_ambientIsotopy_off_closedBall`
* `Canon.exists_isIsotopicToIdIn_off_closedBall`
-/

noncomputable section

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A curve with `γ' = a γ` moves along the ray through its starting point, outwards if `a ≥ 0`. -/
private lemma exists_ray_eq {γ : ℝ → E3} {a : ℝ → ℝ} (hγ : ∀ u, HasDerivAt γ (a u • γ u) u)
    (ha : Continuous a) : ∀ u, γ u = Real.exp (∫ v in (0 : ℝ)..u, a v) • γ 0 := by
  have hI : ∀ u, HasDerivAt (fun w => ∫ v in (0 : ℝ)..w, a v) (a u) u := fun u =>
    (ha.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hd : ∀ u, HasDerivAt (fun w => Real.exp (-∫ v in (0 : ℝ)..w, a v) • γ w) 0 u := fun u => by
    refine (((hI u).fun_neg.exp).fun_smul (hγ u)).congr_deriv ?_
    rw [smul_smul, ← add_smul, show Real.exp (-∫ v in (0 : ℝ)..u, a v) * a u +
      Real.exp (-∫ v in (0 : ℝ)..u, a v) * -a u = 0 by ring, zero_smul]
  intro u
  have h := is_const_of_deriv_eq_zero (fun v => (hd v).differentiableAt) (fun v => (hd v).deriv) u 0
  simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_smul] at h
  rw [← h, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

/-- A closed set off a closed set that holds the centre of a ball and is star-shaped there is
pushed out of the ball by an isotopy of compact support off the latter. -/
theorem exists_ambientIsotopy_off_closedBall {F K : Set E3} (hK : IsClosed K) (hF : IsClosed F)
    (hFK : Disjoint F K) (h0 : (0 : E3) ∈ F) {R : ℝ}
    (hstar : ∀ x ∈ F, ‖x‖ ≤ R → ∀ s ∈ Icc (0 : ℝ) 1, s • x ∈ F) :
    ∃ (H : AmbientIsotopy) (C : Set E3), IsCompact C ∧ Disjoint C F ∧
      (∀ t x, x ∉ C → H.toFun t x = x) ∧ Disjoint (H.toFun 1 '' K) (closedBall 0 R) := by
  obtain ⟨c, hc, hcK⟩ : ∃ c > 0, ∀ x ∈ K ∩ closedBall 0 R, c ≤ ‖x‖ := by
    rcases (K ∩ closedBall 0 R).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨x, hx, hmin⟩ := ((isCompact_closedBall 0 R).inter_left hK).exists_isMinOn h
      continuous_norm.continuousOn
    exact ⟨‖x‖, norm_pos_iff.2 fun e => disjoint_left.1 hFK h0 (e ▸ hx.1), fun y hy => hmin hy⟩
  set P : Set E3 := (fun p : ℝ × E3 => p.1 • p.2) '' (Icc 1 (R / c) ×ˢ (K ∩ closedBall 0 R)) ∩
    closedBall 0 R
  have hP : IsCompact P := ((isCompact_Icc.prod ((isCompact_closedBall 0 R).inter_left hK)).image
    (by fun_prop)).inter (isCompact_closedBall 0 R)
  have hPF : P ⊆ Fᶜ := by
    rintro _ ⟨⟨⟨s, y⟩, ⟨⟨hs, -⟩, hy, -⟩, rfl⟩, hx⟩ hxF
    have hs0 : 0 < s := one_pos.trans_le hs
    refine disjoint_left.1 hFK ?_ hy
    have h := hstar _ hxF (mem_closedBall_zero_iff.1 hx) s⁻¹
      ⟨inv_nonneg.2 hs0.le, inv_le_one_of_one_le₀ hs⟩
    rwa [smul_smul, inv_mul_cancel₀ hs0.ne', one_smul] at h
  obtain ⟨C, hC, hPC, hCF⟩ := exists_compact_between hP hF.isOpen_compl hPF
  obtain ⟨ν, hν1, hν0, hνI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3)
    (n := (⊤ : ℕ∞)) hP.isClosed hPC
  have hνs : ContDiff ℝ ∞ ν := contMDiff_iff_contDiff.1 ν.contMDiff
  set T : ℝ := R / c + 1
  set V : E3 → E3 := fun x => (T * ν x) • x
  have hVs : ContDiff ℝ ∞ V := (contDiff_const.mul hνs).smul contDiff_id
  have hV0 : ∀ x ∉ C, V x = 0 := fun x hx => by simp [V, hν0 x hx]
  have hVc : HasCompactSupport V := HasCompactSupport.intro hC hV0
  obtain ⟨H, hH, -⟩ := AmbientIsotopy.exists_flowsAlong hVs hVc
  refine ⟨H, C, hC, disjoint_left.2 fun x hx => hCF hx,
    fun t x hx => hH.toFun_eq_self hVs hVc (hV0 x hx) t, disjoint_left.2 ?_⟩
  rintro _ ⟨x, hxK, rfl⟩ hmem
  rw [mem_closedBall_zero_iff] at hmem
  set γ : ℝ → E3 := fun u => H.toFun u x
  have hγd : ∀ u, HasDerivAt γ ((T * ν (γ u)) • γ u) u := fun u => hH x u
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun u => (hγd u).continuousAt
  have ha : Continuous fun u => T * ν (γ u) := continuous_const.mul (hνs.continuous.comp hγc)
  have hγ0 : γ 0 = x := H.map_zero x
  set I : ℝ → ℝ := fun u => ∫ v in (0 : ℝ)..u, T * ν (γ v)
  have hR : 0 ≤ R := (norm_nonneg _).trans hmem
  have hT : 0 ≤ T := by positivity
  have hI : ∀ u, HasDerivAt I (T * ν (γ u)) u := fun u => (ha.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hmono : Monotone I := monotone_of_deriv_nonneg (fun u => (hI u).differentiableAt)
    fun u => (hI u).deriv.symm ▸ mul_nonneg hT (hνI _).1
  have hray : ∀ u, γ u = Real.exp (I u) • x := fun u => hγ0 ▸ exists_ray_eq hγd ha u
  have hI0 : I 0 = 0 := intervalIntegral.integral_same
  have hnorm : ∀ u ∈ Icc (0 : ℝ) 1, Real.exp (I u) * ‖x‖ ≤ R := fun u hu => by
    refine le_trans ?_ hmem
    rw [show H.toFun 1 x = γ 1 from rfl, hray 1, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    gcongr
    exact hmono hu.2
  have hx : x ∈ K ∩ closedBall 0 R := ⟨hxK, mem_closedBall_zero_iff.2
    (by simpa [hI0] using hnorm 0 (left_mem_Icc.2 zero_le_one))⟩
  have hxc := hcK x hx
  have hν : ∀ u ∈ Icc (0 : ℝ) 1, ν (γ u) = 1 := fun u hu => by
    refine hν1.self_of_nhdsSet _ ⟨⟨(Real.exp (I u), x), ⟨⟨?_, ?_⟩, hx⟩, (hray u).symm⟩, ?_⟩
    · exact Real.one_le_exp (hI0 ▸ hmono hu.1)
    · rw [le_div_iff₀ hc]
      exact (mul_le_mul_of_nonneg_left hxc (Real.exp_pos _).le).trans (hnorm u hu)
    · rw [mem_closedBall_zero_iff, hray u, norm_smul, Real.norm_eq_abs, Real.abs_exp]
      exact hnorm u hu
  have h1 : I 1 = T := by
    have : ∫ v in (0 : ℝ)..1, T * ν (γ v) = ∫ _ in (0 : ℝ)..1, T :=
      intervalIntegral.integral_congr fun u hu => by
        simp [hν u (by rwa [uIcc_of_le zero_le_one] at hu)]
    show ∫ v in (0 : ℝ)..1, T * ν (γ v) = T
    rw [this]
    simp
  have h := (mul_le_mul_of_nonneg_left hxc (Real.exp_pos _).le).trans
    (hnorm 1 (right_mem_Icc.2 zero_le_one))
  rw [h1] at h
  have := Real.add_one_le_exp T
  have hTc : T * c = R + c := by rw [add_mul, div_mul_cancel₀ _ hc.ne', one_mul]
  nlinarith

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]

/-- In a manifold a closed set off a closed set `F` that, read in a chart, holds the centre of a
ball and is star-shaped there is pushed out of the image of the ball by an isotopy off `F`. -/
theorem exists_isIsotopicToIdIn_off_closedBall {φ : E3 → M}
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hinj : Injective φ) {F K : Set M}
    (hF : IsClosed F) (hK : IsClosed K) (hFK : Disjoint F K) (h0 : φ 0 ∈ F) {R : ℝ}
    (hstar : ∀ x, φ x ∈ F → ‖x‖ ≤ R → ∀ s ∈ Icc (0 : ℝ) 1, φ (s • x) ∈ F) :
    ∃ D, IsIsotopicToIdIn (𝓡 3) Fᶜ D ∧ Disjoint (D '' K) (φ '' closedBall 0 R) := by
  obtain ⟨H, C, hC, hCF, hHC, hout⟩ := exists_ambientIsotopy_off_closedBall
    (hK.preimage hφ.contMDiff.continuous) (hF.preimage hφ.contMDiff.continuous)
    (hFK.preimage φ) h0 hstar
  refine ⟨extendById φ (H.toFun 1), isIsotopicToIdIn_extendById hφ
    (hC.image hφ.contMDiff.continuous) H.smooth H.smooth_inv H.left_inv H.right_inv H.map_zero
    (fun t a b h => by rw [hinj h]) (fun t a b h => by rw [hinj h]) hHC
    (fun y ⟨p, hp, e⟩ hy => disjoint_left.1 hCF hp (show φ p ∈ F from e ▸ hy)),
    disjoint_left.2 ?_⟩
  rintro _ ⟨y, hy, rfl⟩ ⟨q, hq, e⟩
  by_cases h : y ∈ range φ
  · obtain ⟨p, rfl⟩ := h
    rw [extendById_apply hinj] at e
    exact disjoint_left.1 hout ⟨p, hy, (hinj e).symm⟩ hq
  · rw [extendById_of_notMem_range h] at e
    exact h ⟨q, e⟩

end Canon

end
