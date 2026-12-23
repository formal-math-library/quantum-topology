import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Homotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Displacement
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Homotopic tracks differ by a level-preserving diffeomorphism of space

A smooth family of tracks is followed by small planar pushes, one at each height. So homotopic
tracks in a compact part of an open set of the plane are carried onto each other by a
diffeomorphism of space that keeps heights and is the identity outside the open set and outside
the heights between `0` and `1`.

## Main results

* `Canon.PlaneMotion.exists_diffeomorph_of_homotopic`
-/

noncomputable section

open Set Metric Function
open scoped ContDiff Manifold NNReal

namespace Canon.PlaneMotion

private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {C S U : Set ℂ} {γ δ : ℂ → ℝ → ℂ}

/-- A diffeomorphism of space that keeps heights and moves nothing outside the slab over `U`
between the heights `0` and `1`. -/
private def IsLevelPush (U : Set ℂ) (Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V) : Prop :=
  (∀ y, Φ y 2 = y 2) ∧ ∀ y : V, shadow y ∉ U ∨ y 2 ∉ Ioo (0 : ℝ) 1 → Φ y = y

/-- A family of planar diffeomorphisms, one at each height, is a diffeomorphism of space. -/
private theorem exists_diffeomorph_of_levels {φ : ℝ → ℂ → ℂ}
    (hφ : ContDiff ℝ ∞ fun p : ℝ × ℂ => φ p.1 p.2) (hb : ∀ z, Bijective (φ z))
    (hd : ∀ z v, Injective (fderiv ℝ (φ z) v)) :
    ∃ Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V, ∀ y, Φ y = point (φ (y 2) (shadow y)) (y 2) := by
  obtain ⟨ψ, hψ, hl, hr⟩ := exists_inverse_family hφ hb hd
  have hc : ∀ {f : ℝ → ℂ → ℂ}, ContDiff ℝ ∞ (fun p : ℝ × ℂ => f p.1 p.2) →
      ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : V => point (f (y 2) (shadow y)) (y 2) := fun hf => by
    have h2 : ContDiff ℝ ∞ fun y : V => y 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    exact (contDiff_point.comp ((hf.comp (h2.prodMk contDiff_shadow)).prodMk h2)).contMDiff
  exact ⟨{ toFun := fun y => point (φ (y 2) (shadow y)) (y 2)
           invFun := fun y => point (ψ (y 2) (shadow y)) (y 2)
           left_inv := fun y => by simp [hl]
           right_inv := fun y => by simp [hr]
           contMDiff_toFun := hc hφ
           contMDiff_invFun := hc hψ }, fun _ => rfl⟩

/-- Points well apart are pushed a little by one diffeomorphism, at every height. -/
private theorem exists_push (hS : S.Finite) {r : ℝ} (hr : 0 < r) :
    ∃ η > (0 : ℝ), ∀ a b : ℂ → ℝ → ℂ, (∀ q ∈ S, ContDiff ℝ ∞ (a q)) →
      (∀ q ∈ S, ContDiff ℝ ∞ (b q)) → (∀ q ∈ S, ∀ z ∉ Ioo (0 : ℝ) 1, b q z = a q z) →
      (∀ q ∈ S, ∀ q' ∈ S, ∀ z, q ≠ q' → r ≤ ‖a q z - a q' z‖) →
      (∀ q ∈ S, ∀ z, closedBall (a q z) r ⊆ U) → (∀ q ∈ S, ∀ z, ‖b q z - a q z‖ ≤ η) →
      ∃ Φ, IsLevelPush U Φ ∧ ∀ q ∈ S, ∀ z, Φ (point (a q z) z) = point (b q z) z := by
  classical
  let χ : ContDiffBump (0 : ℂ) := ⟨r / 2, r, by positivity, by linarith⟩
  obtain ⟨L, hL⟩ := (χ.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((show ContDiff ℝ ∞ (χ : ℂ → ℝ) from χ.contDiff).continuous_fderiv (by simp))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hχ : ContDiff ℝ ∞ (χ : ℂ → ℝ) := χ.contDiff
  refine ⟨1 / (2 * (L + 1) * (hS.toFinset.card + 1)), by positivity, ?_⟩
  intro a b ha hb hend hsep hball hclose
  obtain ⟨X, hX⟩ : ∃ X : ℝ → ℂ → ℂ, ∀ z v,
      X z v = ∑ q ∈ hS.toFinset, χ (v - a q z) • (b q z - a q z) := ⟨_, fun _ _ => rfl⟩
  have hXs : ContDiff ℝ ∞ fun p : ℝ × ℂ => X p.1 p.2 := by
    simp only [hX]
    refine ContDiff.sum fun q hq => ?_
    have hA : ContDiff ℝ ∞ fun p : ℝ × ℂ => a q p.1 :=
      (ha q (hS.mem_toFinset.1 hq)).comp contDiff_fst
    have hB : ContDiff ℝ ∞ fun p : ℝ × ℂ => b q p.1 :=
      (hb q (hS.mem_toFinset.1 hq)).comp contDiff_fst
    exact (hχ.comp (contDiff_snd.sub hA)).smul (hB.sub hA)
  have hXz : ∀ z, ContDiff ℝ ∞ (X z) := fun z =>
    hXs.comp (f := fun v : ℂ => (z, v)) (contDiff_const.prodMk contDiff_id)
  have hder : ∀ z v, ‖fderiv ℝ (X z) v‖ ≤ 1 / 2 := fun z v => by
    have h : HasFDerivAt (X z) (∑ q ∈ hS.toFinset,
        (fderiv ℝ χ (v - a q z)).smulRight (b q z - a q z)) v := by
      rw [show X z = fun v => ∑ q ∈ hS.toFinset, χ (v - a q z) • (b q z - a q z) from
        funext (hX z)]
      exact HasFDerivAt.fun_sum fun q _ => ((hχ.differentiable (by simp) _).hasFDerivAt.comp v
        ((hasFDerivAt_id v).sub_const (a q z))).smul_const (b q z - a q z)
    rw [h.fderiv]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (L * (1 / (2 * (L + 1) * (hS.toFinset.card + 1))))
      fun q hq => ?_).trans ?_
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul (hL _) (hclose q (hS.mem_toFinset.1 hq) z) (norm_nonneg _) hL0
    · rw [nsmul_eq_mul, ← mul_assoc, mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [(Nat.cast_nonneg hS.toFinset.card : (0 : ℝ) ≤ _)]
  have hbij : ∀ z, Bijective fun v => v + X z v := fun z => by
    obtain ⟨T, W, -, -, hWT, hTW, -, hT1, -⟩ :=
      exists_displacement_isotopy (hXz z) fun v => by exact_mod_cast hder z v
    rw [show (fun v => v + X z v) = T 1 from (funext hT1).symm]
    exact ⟨LeftInverse.injective (hWT 1), RightInverse.surjective (hTW 1)⟩
  have hinj : ∀ z v, Injective (fderiv ℝ (fun u => u + X z u) v) := fun z v => by
    have hd : HasFDerivAt (fun u => u + X z u)
        (ContinuousLinearMap.id ℝ ℂ + fderiv ℝ (X z) v) v :=
      (hasFDerivAt_id v).add ((hXz z).differentiable (by simp) v).hasFDerivAt
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun u hu => norm_le_zero_iff.1 ?_
    simp only [add_apply, ContinuousLinearMap.id_apply] at hu
    have h := (ContinuousLinearMap.le_opNorm (fderiv ℝ (X z) v) u).trans
      (mul_le_mul_of_nonneg_right (hder z v) (norm_nonneg u))
    rw [eq_neg_of_add_eq_zero_right hu, norm_neg] at h
    linarith
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_levels (φ := fun z v => v + X z v)
    (contDiff_snd.add hXs) hbij hinj
  refine ⟨Φ, ⟨fun y => by simp [hΦ], fun y hy => ?_⟩, fun q hq z => ?_⟩
  · suffices h : X (y 2) (shadow y) = 0 by rw [hΦ, h, add_zero, point_shadow]
    rw [hX]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq' := hS.mem_toFinset.1 hq
    rcases hy with hy | hy
    · rw [χ.zero_of_le_dist, zero_smul]
      rw [dist_zero_right]
      by_contra h
      exact hy (hball q hq' (y 2) (mem_closedBall_iff_norm.2 (not_le.1 h).le))
    · rw [hend q hq' _ hy, sub_self, smul_zero]
  · rw [hΦ]
    simp only [shadow_point, point_two]
    have hsum : X z (a q z) = b q z - a q z := by
      rw [hX, Finset.sum_eq_single q (fun q' hq' hne => ?_)
        (fun h => absurd (hS.mem_toFinset.2 hq) h)]
      · rw [sub_self, χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le), one_smul]
      · rw [χ.zero_of_le_dist, zero_smul]
        rw [dist_zero_right]
        exact hsep q hq q' (hS.mem_toFinset.1 hq') z hne.symm
    rw [hsum, add_sub_cancel]

/-- A homotopy of tracks in a compact part of `U` is followed by a level-preserving
diffeomorphism supported in the slab over `U`. -/
private theorem exists_diffeomorph_of_step (hS : S.Finite) (hC : IsCompact C) (hU : IsOpen U)
    (hCU : C ⊆ U) (h : IsHomotopyStep C S γ δ) :
    ∃ Φ, IsLevelPush U Φ ∧ ∀ q ∈ S, ∀ z, Φ (point (γ q z) z) = point (δ q z) z := by
  obtain ⟨Γ, hsm, hΓ, h₀, h₁⟩ := h
  have hend : ∀ s, ∀ q ∈ S, ∀ z, ∃ z' ∈ Icc (0 : ℝ) 1, ∀ q' ∈ S, Γ s q' z = Γ s q' z' :=
    fun s q _ z => if hz : z ∈ Ioo (0 : ℝ) 1 then ⟨z, Ioo_subset_Icc_self hz, fun _ _ => rfl⟩
      else ⟨0, by simp, fun q' hq' => by
        rw [(hΓ s).ends q' hq' z hz, (hΓ s).ends q' hq' 0 (by simp)]⟩
  set B : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  obtain ⟨ρ, hρ, hρU⟩ := hC.exists_cthickening_subset_open hU hCU
  obtain ⟨r, hr, hrρ, hsep⟩ : ∃ r > 0, r ≤ ρ ∧ ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → ∀ x ∈ B,
      r ≤ ‖Γ x.1 q x.2 - Γ x.1 q' x.2‖ := by
    have hpair : ∀ p : ℂ × ℂ, ∃ r > 0, p.1 ∈ S → p.2 ∈ S → p.1 ≠ p.2 → ∀ x ∈ B,
        r ≤ ‖Γ x.1 p.1 x.2 - Γ x.1 p.2 x.2‖ := fun p => by
      by_cases hp : p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2
      · obtain ⟨h1, h2, h3⟩ := hp
        obtain ⟨r, hr, hr'⟩ := hB.exists_forall_le' (a := (0 : ℝ))
          (f := fun x : ℝ × ℝ => ‖Γ x.1 p.1 x.2 - Γ x.1 p.2 x.2‖)
          (((hsm _ h1).continuous.sub (hsm _ h2).continuous).norm.continuousOn)
          fun x _ => norm_pos_iff.2 (sub_ne_zero.2 fun e => h3 ((hΓ x.1).injective _ h1 _ h2 _ e))
        exact ⟨r, hr, fun _ _ _ => hr'⟩
      · exact ⟨1, one_pos, fun a b c => absurd ⟨a, b, c⟩ hp⟩
    choose R hR hRs using hpair
    classical
    obtain ⟨r, hr, hle⟩ : ∃ r > 0, r ≤ ρ ∧ ∀ p ∈ hS.toFinset ×ˢ hS.toFinset, r ≤ R p :=
      ⟨(insert ρ ((hS.toFinset ×ˢ hS.toFinset).image R)).min' (Finset.insert_nonempty _ _),
        by
          refine (Finset.lt_min'_iff _ _).2 fun y hy => ?_
          rcases Finset.mem_insert.1 hy with rfl | hy
          · exact hρ
          · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hy
            exact hR p,
        Finset.min'_le _ _ (Finset.mem_insert_self _ _),
        fun p hp => Finset.min'_le _ _
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem R hp))⟩
    exact ⟨r, hr, hle.1, fun q hq q' hq' hne x hx =>
      (hle.2 (q, q') (by simp [hq, hq'])).trans (hRs (q, q') hq hq' hne x hx)⟩
  obtain ⟨η, hη, hpush⟩ := exists_push (U := U) hS hr
  obtain ⟨ε, hε, hclose⟩ : ∃ ε > 0, ∀ q ∈ S, ∀ x ∈ B, ∀ y ∈ B, dist x y < ε →
      ‖Γ x.1 q x.2 - Γ y.1 q y.2‖ ≤ η := by
    have hq : ∀ q, ∃ ε > 0, q ∈ S → ∀ x ∈ B, ∀ y ∈ B, dist x y < ε →
        ‖Γ x.1 q x.2 - Γ y.1 q y.2‖ ≤ η := fun q => by
      by_cases hq : q ∈ S
      · obtain ⟨ε, hε, he⟩ := Metric.uniformContinuousOn_iff.1
          (hB.uniformContinuousOn_of_continuous (hsm q hq).continuous.continuousOn) η hη
        exact ⟨ε, hε, fun _ x hx y hy hd => by
          simpa [dist_eq_norm] using (he x hx y hy hd).le⟩
      · exact ⟨1, one_pos, fun h => absurd h hq⟩
    choose ε hε he using hq
    classical
    refine ⟨(insert 1 (hS.toFinset.image ε)).min' (Finset.insert_nonempty _ _),
      by simp [Finset.lt_min'_iff, hε], fun q hq x hx y hy hd => he q hq x hx y hy
        (hd.trans_le (Finset.min'_le _ _ (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem ε (hS.mem_toFinset.2 hq)))))⟩
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  have key : ∀ k : ℕ, k ≤ M + 1 → ∃ Φ, IsLevelPush U Φ ∧ ∀ q ∈ S, ∀ z,
      Φ (point (γ q z) z) = point (Γ (k / (M + 1)) q z) z := by
    intro k hk
    induction k with
    | zero => exact ⟨Diffeomorph.refl _ _ _, ⟨fun _ => rfl, fun _ _ => rfl⟩,
        fun q hq z => by simp [h₀ q hq]⟩
    | succ k ih =>
      obtain ⟨Φ, hΦ, hΦe⟩ := ih (by omega)
      have hs : ∀ j : ℕ, j ≤ M + 1 → (j : ℝ) / (M + 1) ∈ Icc (0 : ℝ) 1 := fun j hj =>
        ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hj)⟩
      obtain ⟨Ψ, hΨ, hΨe⟩ := hpush (Γ (k / (M + 1))) (Γ ((k + 1 : ℕ) / (M + 1)))
        (fun q hq => (hΓ _).contDiff q hq) (fun q hq => (hΓ _).contDiff q hq)
        (fun q hq z hz => by rw [(hΓ _).ends q hq z hz, (hΓ _).ends q hq z hz])
        (fun q hq q' hq' z hne => by
          obtain ⟨z', hz', he⟩ := hend (k / (M + 1)) q hq z
          rw [he q hq, he q' hq']
          exact hsep q hq q' hq' hne (_, z') ⟨hs k (by omega), hz'⟩)
        (fun q hq z => ((closedBall_subset_closedBall hrρ).trans
          (closedBall_subset_cthickening ((hΓ _).mem q hq z) ρ)).trans hρU)
        fun q hq z => by
          by_cases hz : z ∈ Ioo (0 : ℝ) 1
          · refine hclose q hq (_, z) ⟨hs _ hk, Ioo_subset_Icc_self hz⟩ (_, z)
              ⟨hs k (by omega), Ioo_subset_Icc_self hz⟩ ?_
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
            push_cast
            rw [← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]
            exact hM
          · rw [(hΓ _).ends q hq z hz, (hΓ _).ends q hq z hz, sub_self, norm_zero]
            exact hη.le
      refine ⟨Φ.trans Ψ, ⟨fun y => (hΨ.1 _).trans (hΦ.1 y), fun y hy => ?_⟩, fun q hq z => ?_⟩
      · show Ψ (Φ y) = y
        rw [hΦ.2 y hy, hΨ.2 y hy]
      · show Ψ (Φ _) = _
        rw [hΦe q hq z, hΨe q hq z]
  obtain ⟨Φ, hΦ, he⟩ := key (M + 1) le_rfl
  refine ⟨Φ, hΦ, fun q hq z => ?_⟩
  rw [he q hq z, Nat.cast_succ, div_self (by positivity), h₁ q hq]

/-- Homotopic tracks in a compact part of an open set `U` of the plane are carried onto each
other, height by height, by a diffeomorphism of space that keeps heights and is the identity
outside the slab over `U` between the heights `0` and `1`. -/
theorem exists_diffeomorph_of_homotopic (hS : S.Finite) (hC : IsCompact C) (hU : IsOpen U)
    (hCU : C ⊆ U) (h : Homotopic C S γ δ) :
    ∃ Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V, (∀ y, Φ y 2 = y 2) ∧
      (∀ y : V, shadow y ∉ U ∨ y 2 ∉ Ioo (0 : ℝ) 1 → Φ y = y) ∧
      ∀ q ∈ S, ∀ z, Φ (point (γ q z) z) = point (δ q z) z := by
  induction h with
  | single h =>
    obtain ⟨Φ, hΦ, he⟩ := exists_diffeomorph_of_step hS hC hU hCU h
    exact ⟨Φ, hΦ.1, hΦ.2, he⟩
  | tail _ h ih =>
    obtain ⟨Φ, hΦ₂, hΦ, he⟩ := ih
    obtain ⟨Ψ, hΨ, he'⟩ := exists_diffeomorph_of_step hS hC hU hCU h
    refine ⟨Φ.trans Ψ, fun y => (hΨ.1 _).trans (hΦ₂ y), fun y hy => ?_, fun q hq z => ?_⟩
    · show Ψ (Φ y) = y
      rw [hΦ y hy, hΨ.2 y hy]
    · show Ψ (Φ _) = _
      rw [he q hq z, he' q hq z]

end Canon.PlaneMotion
