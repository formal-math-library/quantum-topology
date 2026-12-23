/-
Cutting off a diffeomorphism that is the identity across a subspace.
-/
import Canon.Lemmas.Analysis.RadialField
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedPerturbation

/-!
# Cutting off a diffeomorphism that is the identity across a subspace

Let `b` be a smooth map of `P × F` near a compact piece `K` of `P`, which fixes the points of `P`
and is the identity across `P` to first order.  Its conjugates `b_r` by the dilations `r` of `F`
end for `r = 0` at the identity.  So `b_r`, with `r` a cut-off function of small support which is
one near `K`, is a diffeomorphism.

## Main results

* `WebFoams.exists_cutoff`.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace WebFoams

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Let linear maps `M (t, v)` of `F` to the product depend smoothly on the point, with second
component zero on `P`, and let `r` be a smooth function of compact support, stretched by a small
factor along `F`.  Then `(t, v) ↦ (t + r M₁ v, v + M₂ v)`, with `M` at `(t, r v)`, is a
diffeomorphism. -/
theorem exists_scaled {M : P × F → F →L[ℝ] P × F} (hM : ContDiff ℝ ∞ M)
    (hM0 : ∀ t y, (M (t, 0) y).2 = 0) {r : P × F → ℝ} (hr : ContDiff ℝ ∞ r) {C : Set (P × F)}
    (hC : IsCompact C) (hrC : ∀ x ∉ C, r x = 0) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ε ≠ 0 → ∃ f : P × F ≃ₜ P × F, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧
      ∀ t v, f (t, v) = (t + r (t, ε⁻¹ • v) • (M (t, r (t, ε⁻¹ • v) • v) v).1,
        v + (M (t, r (t, ε⁻¹ • v) • v) v).2) := by
  let L : ℝ → P × F → P × F := fun ε x => M (x.1, (ε * r x) • x.2) x.2
  let G : ℝ → P × F → P × F := fun ε x => ((ε * r x) • (L ε x).1, (L ε x).2)
  have hrc : ContDiff ℝ ∞ fun z : ℝ × (P × F) => z.1 * r z.2 :=
    contDiff_fst.mul (hr.comp contDiff_snd)
  have hL : ContDiff ℝ ∞ (Function.uncurry L) :=
    (hM.comp (contDiff_snd.fst.prodMk (hrc.smul contDiff_snd.snd))).clm_apply contDiff_snd.snd
  have hG : ContDiff ℝ ∞ (Function.uncurry G) := (hrc.smul hL.fst).prodMk hL.snd
  have hz : ∀ ε x, ε * r x = 0 → G ε x = 0 := fun ε x h => by
    simp only [G, L, h, zero_smul, hM0]
    rfl
  filter_upwards [Manifold.eventually_nnnorm_fderiv_le hG (fun x => hz 0 x (zero_mul _)) hC
    (fun ε x hx => hz ε x (by rw [hrC x hx, mul_zero])) (η := 1 / 2) (by norm_num)] with ε hε h0
  have hGε : ContDiff ℝ ∞ (G ε) := hG.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨k, hk, hl, hr'⟩ := IsotopyExtension.exists_contDiff_inverse_id_add (by simp) hGε
    (by norm_num) hε
  let D : ℝ → P × F → P × F := fun c x => (x.1, c • x.2)
  have hd (c : ℝ) : ContDiff ℝ ∞ (D c) := contDiff_fst.prodMk (contDiff_const.smul contDiff_snd)
  have hD (x : P × F) : D ε (D ε⁻¹ x) = x := by simp [D, smul_smul, h0]
  have hD' (x : P × F) : D ε⁻¹ (D ε x) = x := by simp [D, smul_smul, h0]
  have h1 : ContDiff ℝ ∞ fun x => D ε (D ε⁻¹ x + G ε (D ε⁻¹ x)) :=
    (hd ε).comp ((hd ε⁻¹).add (hGε.comp (hd ε⁻¹)))
  have h2 : ContDiff ℝ ∞ fun x => D ε (k (D ε⁻¹ x)) := (hd ε).comp (hk.comp (hd ε⁻¹))
  refine ⟨⟨⟨_, _, fun x => ?_, fun x => ?_⟩, h1.continuous, h2.continuous⟩, h1, h2, fun t v => ?_⟩
  · exact (congrArg (D ε) ((congrArg k (hD' _)).trans (hl _))).trans (hD x)
  · change D ε (D ε⁻¹ (D ε _) + G ε (D ε⁻¹ (D ε _))) = x
    rw [hD']
    exact (congrArg (D ε) (hr' _)).trans (hD x)
  · have e (s : ℝ) : ε * s * ε⁻¹ = s := by rw [mul_right_comm, mul_inv_cancel₀ h0, one_mul]
    change (t + (ε * _) • (M (t, (ε * _) • ε⁻¹ • v) (ε⁻¹ • v)).1,
      ε • (ε⁻¹ • v + (M (t, (ε * _) • ε⁻¹ • v) (ε⁻¹ • v)).2)) = _
    simp only [smul_smul, e, map_smul, Prod.smul_fst, Prod.smul_snd, smul_add,
      mul_inv_cancel₀ h0, one_smul]
    rfl

/-- **Cutting off.**  A smooth map that fixes the points of `P × 0` and is the identity across it
agrees near a compact piece with a diffeomorphism of small support, made of its conjugates by
dilations. -/
theorem exists_cutoff {b : P × F → P × F} {K : Set P} (hK : IsCompact K)
    (hb : ∀ᶠ t in 𝓝ˢ K, (∀ᶠ x in 𝓝 (t, (0 : F)), ContDiffAt ℝ ∞ b x) ∧ b (t, 0) = (t, 0) ∧
      ∀ y, (fderiv ℝ b (t, 0) (0, y)).2 = y) {N : Set (P × F)} (hN : IsOpen N)
    (hKN : K ×ˢ {0} ⊆ N) :
    ∃ f : P × F ≃ₜ P × F, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧
      (∃ Z ⊆ N, IsCompact Z ∧ ∀ x ∉ Z, f x = x) ∧ (∀ t, f (t, 0) = (t, 0)) ∧
      (∀ t ∈ K, ∀ᶠ x in 𝓝 (t, (0 : F)), f x = b x) ∧
      ∀ x, ∃ r ∈ Icc (0 : ℝ) 1,
        (0 < r → f x = ((b (x.1, r • x.2)).1, r⁻¹ • (b (x.1, r • x.2)).2)) ∧
        (r = 0 → f x = x) := by
  obtain ⟨V, hV, hKV, hVb⟩ := eventually_nhdsSet_iff_exists.1 (hb.and
    ((hN.preimage (Continuous.prodMk_left (0 : F))).mem_nhdsSet.2 fun t ht => hKN ⟨ht, rfl⟩))
  obtain ⟨χ, hχ, hχ1, hχK, C, hC, hCV, hχC⟩ := Manifold.exists_contDiff_eq_one_near hK hV hKV
  obtain ⟨η, hη, hη1, hη0, C', hC', -, hηC⟩ := Manifold.exists_contDiff_eq_one_near
    (isCompact_singleton (x := (0 : F))) isOpen_univ (subset_univ _)
  obtain ⟨θ, hθ, -, hθC, C₂, hC₂, hC₂W, hθ0⟩ := Manifold.exists_contDiff_eq_one_near
    (hC.prod (isCompact_singleton (x := (0 : F))))
    ((isOpen_setOfPred_eventually_nhds (p := fun x => ContDiffAt ℝ ∞ b x)).inter
      (hV.preimage continuous_fst))
    (fun x hx => by
      obtain ⟨t, y⟩ := x
      obtain ⟨ht, rfl : y = 0⟩ := hx
      exact ⟨(hVb t (hCV ht)).1.1, hCV ht⟩)
  let g : P × F → P × F := fun x => θ x • (b x - x)
  have hz (x) (hx : x ∉ C₂) : g =ᶠ[𝓝 x] fun _ => 0 :=
    eventually_of_mem (hC₂.isClosed.isOpen_compl.mem_nhds hx) fun y hy => by simp [g, hθ0 y hy]
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ C₂
    · exact hθ.contDiffAt.smul ((hC₂W hx).1.self_of_nhds.sub contDiffAt_id)
    · exact contDiffAt_const.congr_of_eventuallyEq (hz x hx)
  have hg0 (t : P) : g (t, 0) = 0 := by
    by_cases hx : (t, (0 : F)) ∈ C₂
    · simp [g, (hVb t (hC₂W hx).2).1.2.1]
    · exact (hz _ hx).self_of_nhds
  have hg1 (t : P) (y : F) : (fderiv ℝ g (t, 0) (0, y)).2 = 0 := by
    by_cases hx : (t, (0 : F)) ∈ C₂
    · obtain ⟨-, h0, h1⟩ := (hVb t (hC₂W hx).2).1
      have hd := ((hθ.differentiable (by simp) (t, 0)).hasFDerivAt.smul
        (((hC₂W hx).1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.sub
          (hasFDerivAt_id (t, (0 : F)))))
      rw [show fderiv ℝ g (t, 0) = _ from hd.fderiv]
      simp [h0, h1]
    · rw [(hz _ hx).fderiv_eq]
      simp
  obtain ⟨M, hM, hMg, hM0⟩ := RadialField.exists_linear hg
  let r : P × F → ℝ := fun x => χ x.1 * η x.2
  have hrC : ∀ x ∉ C ×ˢ C', r x = 0 := fun x hx => by
    by_cases h : x.1 ∈ C
    · exact mul_eq_zero_of_right _ (hηC _ fun h' => hx ⟨h, h'⟩)
    · exact mul_eq_zero_of_left (hχC _ h) _
  have hs : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ C ×ˢ C', (x.1, ε • x.2) ∈ N ∧ θ (x.1, ε • x.2) = 1 :=
    (hC.prod hC').eventually_forall_of_forall_eventually fun x hx => by
      have hc : Tendsto (fun z : ℝ × (P × F) => (z.2.1, z.1 • z.2.2)) (𝓝 (0, x)) (𝓝 (x.1, 0)) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      exact hc.eventually ((hN.eventually_mem (hVb _ (hCV hx.1)).2).and
        (eventually_nhdsSet_iff_forall.1 hθC _ ⟨hx.1, rfl⟩))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 ((exists_scaled hM (fun t y => by
    rw [hM0]; exact hg1 t y) (r := r) ((hχ.comp contDiff_fst).mul (hη.comp contDiff_snd))
    (hC.prod hC') hrC).and hs)
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hε : ∀ s ∈ Icc (0 : ℝ) 1, dist (s * (δ / 2)) 0 < δ := fun s hs => by
    rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg hs.1 hδ2.le)]
    nlinarith [hs.2]
  generalize δ / 2 = ε at hδ2 hε
  obtain ⟨f, hf, hf', hfe⟩ := (h (by simpa using hε 1 ⟨zero_le_one, le_rfl⟩)).1 hδ2.ne'
  have hr1 (x : P × F) : r x ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hχ1 _).1 (hη1 _).1, mul_le_one₀ (hχ1 _).2 (hη1 _).1 (hη1 _).2⟩
  have h0 (x : P × F) (hx : r (x.1, ε⁻¹ • x.2) = 0) : f x = x := by
    simpa [hx, hM0, hg1] using hfe x.1 x.2
  have h1 (x : P × F) (hx : 0 < r (x.1, ε⁻¹ • x.2)) :
      f x = ((b (x.1, r (x.1, ε⁻¹ • x.2) • x.2)).1,
        (r (x.1, ε⁻¹ • x.2))⁻¹ • (b (x.1, r (x.1, ε⁻¹ • x.2) • x.2)).2) := by
    have hm := ((h (hε _ (hr1 (x.1, ε⁻¹ • x.2)))).2 _ (by_contra fun hm => hx.ne' (hrC _ hm))).2
    have hv := hfe x.1 x.2
    generalize r (x.1, ε⁻¹ • x.2) = ρ at hx hm hv
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hδ2.ne', mul_one] at hm
    have hg' := hMg x.1 (ρ • x.2)
    rw [hg0, zero_add, map_smul, show g (x.1, ρ • x.2) = _ from congrArg (· • _) hm, one_smul,
      sub_eq_iff_eq_add'] at hg'
    rw [hg']
    simpa [smul_smul, hx.ne'] using hv
  refine ⟨f, hf, hf', ⟨(fun x => (x.1, ε • x.2)) '' (C ×ˢ C'), ?_,
    (hC.prod hC').image (by fun_prop), fun x hx => h0 x (hrC _ fun h' => hx ⟨_, h', ?_⟩)⟩,
    fun t => ?_, fun t ht => ?_, fun x => ⟨_, hr1 _, h1 x, h0 x⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ((h (by simpa using hε 1 ⟨zero_le_one, le_rfl⟩)).2 x hx).1
  · simp [smul_smul, hδ2.ne']
  · simpa using hfe t 0
  · have h2 : ∀ᶠ x : P × F in 𝓝 (t, 0), χ x.1 = 1 :=
      (continuous_fst.tendsto (t, (0 : F))).eventually (eventually_nhdsSet_iff_forall.1 hχK t ht)
    have h3 : ∀ᶠ x : P × F in 𝓝 (t, 0), η (ε⁻¹ • x.2) = 1 :=
      (Continuous.tendsto' (by fun_prop) _ 0 (by simp)).eventually
        (nhdsSet_singleton (X := F) ▸ hη0)
    filter_upwards [h2, h3] with x h2 h3
    have h4 : r (x.1, ε⁻¹ • x.2) = 1 := by simp [r, h2, h3]
    simpa [h4] using h1 x (h4 ▸ one_pos)

end WebFoams
