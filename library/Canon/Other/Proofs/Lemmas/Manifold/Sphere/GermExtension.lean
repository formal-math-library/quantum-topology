import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphGerm
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Extension

/-!
# Germs along the round sphere extend over space

A germ of a diffeomorphism along the round sphere of space that keeps the sphere and its inner
side is the germ of a diffeomorphism of space: its restriction to the sphere extends, and what is
left fixes the sphere and joins the identity by segments through germs of diffeomorphisms.

## Main results

* `Canon.image_ball_eq_of_image_sphere_eq`
* `Canon.exists_diffeomorph_eventuallyEq_nhdsSet_sphere`
-/

noncomputable section

open Set Filter Function Metric Module Topology
open scoped Manifold ContDiff RealInnerProductSpace

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The outside of a ball about the origin of space is connected. -/
theorem isPreconnected_compl_unitBall : IsPreconnected (closedBall (0 : E3) 1)ᶜ := by
  have h : (closedBall (0 : E3) 1)ᶜ =
      (fun p : E3 × ℝ => p.2 • p.1) '' (sphere (0 : E3) 1 ×ˢ Ioi 1) := by
    ext x
    constructor
    · intro hx
      have hx1 : 1 < ‖x‖ := by simpa using hx
      refine ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨?_, hx1⟩, smul_inv_smul₀ (by linarith) x⟩
      simp [norm_smul, (show x ≠ 0 from norm_pos_iff.1 (by linarith))]
    · rintro ⟨⟨u, r⟩, ⟨hu, hr⟩, rfl⟩
      have hu' : ‖u‖ = 1 := by simpa using hu
      have hr' : (1 : ℝ) < r := hr
      simp [norm_smul, hu', abs_of_pos (one_pos.trans hr'), hr']
  rw [h]
  exact ((isPreconnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
    0 1).prod isPreconnected_Ioi).image _ (continuous_snd.smul continuous_fst).continuousOn

/-- An open embedding of space that keeps the round sphere keeps the ball inside it. -/
theorem image_ball_eq_of_image_sphere_eq {g : E3 → E3} (hg : IsOpenEmbedding g)
    (hS : g '' sphere 0 1 = sphere 0 1) : g '' ball 0 1 = ball 0 1 := by
  set B := g '' ball (0 : E3) 1
  have hBo : IsOpen B := hg.isOpenMap _ isOpen_ball
  have hK : IsCompact (g '' closedBall 0 1) :=
    (isCompact_closedBall (0 : E3) 1).image hg.continuous
  have hcl : closure B ⊆ B ∪ sphere 0 1 :=
    (closure_minimal (image_mono ball_subset_closedBall) hK.isClosed).trans (by
      rw [← ball_union_sphere, image_union, hS])
  have hBS : Disjoint B (sphere 0 1) := by
    rw [← hS]
    exact (disjoint_image_iff hg.injective).2 (sphere_disjoint_ball.symm)
  have hBc : IsPreconnected B := (convex_ball _ _).isPreconnected.image _ hg.continuous.continuousOn
  have hsub : ∀ Q : Set E3, IsPreconnected Q → Disjoint Q (sphere 0 1) → (Q ∩ B).Nonempty →
      Q ⊆ B := fun Q hQ hd hne =>
    hQ.subset_left_of_subset_union hBo isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun x hx => by
        by_cases h : x ∈ closure B
        · exact Or.inl ((hcl h).resolve_right fun h' => disjoint_left.1 hd hx h')
        · exact Or.inr h) hne
  have hin : B ⊆ ball 0 1 := by
    refine (hBc.subset_or_subset isOpen_ball isClosed_closedBall.isOpen_compl
      (disjoint_compl_right.mono_left ball_subset_closedBall) fun x hx => ?_).resolve_right
      fun hout => ?_
    · by_cases h : x ∈ closedBall (0 : E3) 1
      · rw [← ball_union_sphere] at h
        exact Or.inl (h.resolve_right fun h' => disjoint_left.1 hBS hx h')
      · exact Or.inr h
    · obtain ⟨x, hx⟩ : B.Nonempty := (nonempty_ball.2 one_pos).image g
      have hall : (closedBall (0 : E3) 1)ᶜ ⊆ B := hsub _ isPreconnected_compl_unitBall
        (disjoint_compl_left.mono_right sphere_subset_closedBall) ⟨x, hout hx, hx⟩
      obtain ⟨R, hR⟩ := (hK.isBounded.subset (image_mono ball_subset_closedBall)).subset_ball 0
      set r := max R 2
      have hr : (1 : ℝ) < r := lt_of_lt_of_le one_lt_two (le_max_right R 2)
      have hn : ‖EuclideanSpace.single (0 : Fin 3) r‖ = r := by
        simp [abs_of_pos (one_pos.trans hr)]
      have := hR (hall (show EuclideanSpace.single (0 : Fin 3) r ∉ closedBall (0 : E3) 1 by
        simp [hn, hr]))
      rw [mem_ball_zero_iff, hn] at this
      exact absurd this (not_lt.2 (le_max_left R 2))
  refine hin.antisymm (hsub _ (convex_ball _ _).isPreconnected sphere_disjoint_ball.symm ?_)
  obtain ⟨x, hx⟩ : B.Nonempty := (nonempty_ball.2 one_pos).image g
  exact ⟨x, hin hx, hx⟩

/-- A map of space that keeps the round sphere pointwise and the ball inside it, with injective
differential at a point of the sphere, is deformed to the identity by segments without losing
injectivity of the differential there. -/
private theorem injective_segment {k : E3 → E3} (hS : ∀ y, ‖y‖ = 1 → k y = y)
    {x : E3} (hx : ‖x‖ = 1) (hB : ∀ᶠ y in 𝓝 x, ‖y‖ < 1 → ‖k y‖ ≤ 1) (hd : DifferentiableAt ℝ k x)
    (hinj : Injective (fderiv ℝ k x)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Injective ((1 - t) • ContinuousLinearMap.id ℝ E3 + t • fderiv ℝ k x) := by
  set D := fderiv ℝ k x
  have htan : ∀ w, ⟪x, w⟫ = 0 → D w = w := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    set a := ‖w‖
    have ha : a ≠ 0 := norm_ne_zero_iff.2 hw0
    set γ : ℝ → E3 := fun s => Real.cos (a * s) • x + Real.sin (a * s) • a⁻¹ • w
    have hγ : HasDerivAt γ w 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul a).cos.smul_const x
      have h2 := ((hasDerivAt_id (0 : ℝ)).const_mul a).sin.smul_const (a⁻¹ • w)
      have := h1.fun_add h2
      simpa [γ, smul_smul, ha] using this
    have hn : ∀ s, ‖γ s‖ = 1 := fun s => by
      have hu : ‖a⁻¹ • w‖ = 1 := by simp [norm_smul, a, hw0]
      refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
      show ‖Real.cos (a * s) • x + Real.sin (a * s) • a⁻¹ • w‖ ^ 2 = 1
      rw [norm_add_sq_real, norm_smul, norm_smul, hx, hu]
      simp [inner_smul_left, inner_smul_right, hw]
    have h0 : γ 0 = x := by simp [γ]
    have h1 : HasDerivAt (k ∘ γ) (D w) 0 := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ h0.symm
    rw [show k ∘ γ = γ from funext fun s => hS _ (hn s)] at h1
    exact h1.unique hγ
  set c := ⟪x, D x⟫
  have hc0 : 0 ≤ c := by
    have hl : HasDerivAt (fun s : ℝ => s • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have hq : HasDerivAt (fun s : ℝ => ⟪x, k (s • x)⟫) c 1 :=
      (innerSL ℝ x).hasFDerivAt.comp_hasDerivAt (1 : ℝ)
        (hd.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hl (one_smul ℝ x).symm)
    have hlim := (hasDerivAt_iff_tendsto_slope.1 hq).mono_left
      (nhdsWithin_mono _ (show Iio (1 : ℝ) ⊆ {1}ᶜ from fun s hs => ne_of_lt hs))
    refine ge_of_tendsto hlim ?_
    have hB' : ∀ᶠ s in 𝓝 (1 : ℝ), ‖s • x‖ < 1 → ‖k (s • x)‖ ≤ 1 :=
      ((continuous_id.smul continuous_const).tendsto' 1 x (one_smul ℝ x)).eventually hB
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num),
      hB'.filter_mono nhdsWithin_le_nhds] with s hs hs'

    have h1 : ⟪x, k ((1 : ℝ) • x)⟫ = 1 := by
      rw [one_smul, hS x hx, real_inner_self_eq_norm_sq, hx, one_pow]
    have h2 : ⟪x, k (s • x)⟫ ≤ 1 := (real_inner_le_norm _ _).trans (by
      rw [hx, one_mul]
      exact hs' (by rw [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.2))
    rw [slope_def_field, h1]
    exact div_nonneg_of_nonpos (by linarith) (by linarith [hs.2])
  have hc : c ≠ 0 := fun h => by
    have h1 : D x = x := hinj (htan (D x) h)
    have : c = 1 := by simp [c, h1, hx]
    linarith
  have hpos : 0 < 1 - t + t * c := by
    rcases ht.2.lt_or_eq with h | h
    · nlinarith [mul_nonneg ht.1 hc0]
    · subst h
      simpa using hc0.lt_of_ne' hc
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  set a := ⟪x, v⟫
  set w := v - a • x with hw
  have hwx : ⟪x, w⟫ = 0 := by
    simp [w, inner_sub_right, inner_smul_right, a, hx]
  have hv' : v = a • x + w := (add_sub_cancel _ _).symm
  have hL : (1 - t) • v + t • D v = 0 := hv
  rw [hv', map_add, map_smul, htan w hwx] at hL
  have hxx : ⟪x, x⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hi : a * (1 - t + t * c) = 0 := by
    have := congrArg (fun z => ⟪x, z⟫) hL
    simp only [inner_add_right, inner_smul_right, hwx, hxx, inner_zero_right] at this
    linarith
  have ha : a = 0 := (mul_eq_zero.1 hi).resolve_right hpos.ne'
  simp only [ha, zero_smul, zero_add] at hL
  rw [← add_smul, sub_add_cancel, one_smul] at hL
  rw [hv', ha, hL, zero_smul, zero_add]

/-- A germ of a diffeomorphism along the round sphere that keeps the sphere and its inner side is
the germ of a diffeomorphism of space. -/
theorem exists_diffeomorph_eventuallyEq_nhdsSet_sphere {g : E3 → E3} {V : Set E3} (hV : IsOpen V)
    (hKV : sphere (0 : E3) 1 ⊆ V) (hg : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x)
    (hinj : InjOn g (sphere 0 1)) (hS : g '' sphere 0 1 = sphere 0 1)
    (hB : ∀ᶠ y in 𝓝ˢ (sphere (0 : E3) 1), ‖y‖ < 1 → ‖g y‖ < 1) :
    ∃ G : E3 ≃ₘ[ℝ] E3, ∀ᶠ y in 𝓝ˢ (sphere (0 : E3) 1), G y = g y := by
  have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hgV : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g V := fun x hx => (hg x hx).contMDiffAt.contMDiffWithinAt
  have hmem : ∀ u : UnitSphere 2, g u ∈ sphere (0 : E3) 1 := fun u =>
    hS.subset (mem_image_of_mem g u.2)
  have huV : ∀ u : UnitSphere 2, (u : E3) ∈ V := fun u => hKV u.2
  let φ₀ : UnitSphere 2 → UnitSphere 2 := fun u => ⟨g u, hmem u⟩
  have hφ₀ : Bijective φ₀ :=
    ⟨fun a b h => Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val h)), fun v => by
      obtain ⟨u, hu, huv⟩ := hS.symm.subset v.2
      exact ⟨⟨u, hu⟩, Subtype.ext huv⟩⟩
  have hcφ : Continuous φ₀ := Continuous.subtype_mk
    (show Continuous fun u : UnitSphere 2 => g u from continuous_iff_continuousAt.2 fun u =>
      ((hg u (huV u)).contMDiffAt.continuousAt.comp continuous_subtype_val.continuousAt :)) hmem
  let φ := hcφ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ₀ hφ₀)
  have hgval : ContMDiff (𝓡 2) (𝓡 3) ∞ fun u : UnitSphere 2 => g u := fun u =>
    (hgV.contMDiffAt (hV.mem_nhds (huV u))).comp u contMDiff_coe_sphere.contMDiffAt
  have hφs : ContMDiff (𝓡 2) (𝓡 2) ∞ φ := hgval.codRestrict_sphere hmem
  have hsymm : ∀ v, g (φ.symm v) = v := fun v => congrArg Subtype.val (φ.apply_symm_apply v)
  have hφi : ContMDiff (𝓡 2) (𝓡 2) ∞ φ.symm := by
    have h : ContMDiff (𝓡 2) (𝓡 3) ∞ fun v : UnitSphere 2 => (φ.symm v : E3) := fun v => by
      have hloc := hg _ (huV (φ.symm v))
      have h1 := (IsLocalDiffeomorphAt.localInverse_isLocalDiffeomorphAt hloc).contMDiffAt
      rw [hsymm] at h1
      refine (h1.comp v contMDiff_coe_sphere.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [((continuous_subtype_val.comp φ.symm.continuous).continuousAt
        (x := v)).eventually (IsLocalDiffeomorphAt.localInverse_eventuallyEq_left hloc)] with w hw
      simp only [comp_apply] at hw ⊢
      rw [← hsymm w]
      exact hw.symm
    exact (h.codRestrict_sphere fun v => (φ.symm v).2).congr fun v => rfl
  obtain ⟨H₀, hH₀⟩ := exists_diffeomorph_extend_sphere φ hφs hφi
  have hHS : H₀.symm '' sphere 0 1 = sphere 0 1 := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [show v = H₀ (φ.symm ⟨v, hv⟩ : UnitSphere 2) by rw [hH₀, φ.apply_symm_apply],
        H₀.symm_apply_apply]
      exact (φ.symm ⟨v, hv⟩).2
    · exact fun hy => ⟨H₀ y, by rw [show H₀ y = _ from hH₀ ⟨y, hy⟩]; exact (φ ⟨y, hy⟩).2,
        H₀.symm_apply_apply y⟩
  have hHB := image_ball_eq_of_image_sphere_eq H₀.symm.toHomeomorph.isOpenEmbedding hHS
  set k : E3 → E3 := H₀.symm ∘ g with hk
  have hkS : ∀ y, ‖y‖ = 1 → k y = y := fun y hy => by
    have hy' : y ∈ sphere (0 : E3) 1 := mem_sphere_zero_iff_norm.2 hy
    show H₀.symm (g y) = y
    rw [show g y = H₀ y from (hH₀ ⟨y, hy'⟩).symm, H₀.symm_apply_apply]
  have hkB : ∀ x ∈ sphere (0 : E3) 1, ∀ᶠ y in 𝓝 x, ‖y‖ < 1 → ‖k y‖ ≤ 1 := fun x hx => by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hB x hx] with y hy h1
    exact (mem_ball_zero_iff.1
      (hHB.subset (mem_image_of_mem H₀.symm (mem_ball_zero_iff.2 (hy h1))))).le
  have hkreg : ∀ y ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ k y := fun y hy =>
    (hg y hy).comp (g := H₀.symm) (hg := H₀.symm.isLocalDiffeomorph _)
  have hkV : ContDiffOn ℝ ∞ k V := fun y hy =>
    (contMDiffAt_iff_contDiffAt.1 (hkreg y hy).contMDiffAt).contDiffWithinAt
  obtain ⟨H₁, hH₁⟩ := exists_diffeomorph_germ (isCompact_sphere (0 : E3) 1) hV hKV
    (φ := fun q => (1 - q.1) • q.2 + q.1 • k q.2)
    (((contDiffOn_const.sub contDiffOn_fst).smul contDiffOn_snd).add
      (contDiffOn_fst.smul (hkV.comp contDiffOn_snd fun q hq => hq.2)))
    (fun t _ y hy => by
      rw [show k y = y from hkS y (mem_sphere_zero_iff_norm.1 hy), ← add_smul, sub_add_cancel,
        one_smul])
    (fun t ht y hy => by
      have hd : DifferentiableAt ℝ k y :=
        (hkV.differentiableOn (by simp)).differentiableAt (hV.mem_nhds (hKV hy))
      have hinj : Injective (fderiv ℝ k y) := by
        rw [← mfderiv_eq_fderiv]
        exact ((hkreg y (hKV hy)).mfderivToContinuousLinearEquiv (by simp)).injective
      have hD : HasFDerivAt (fun z => (1 - t) • z + t • k z)
          ((1 - t) • ContinuousLinearMap.id ℝ E3 + t • fderiv ℝ k y) y :=
        ((hasFDerivAt_id y).const_smul (1 - t)).add (hd.hasFDerivAt.const_smul t)
      rw [hD.fderiv]
      exact injective_segment hkS (mem_sphere_zero_iff_norm.1 hy) (hkB y hy) hd hinj ht)
    (.of_forall fun y => by simp)
  refine ⟨H₁.trans H₀, ?_⟩
  filter_upwards [hH₁] with y hy
  show H₀ (H₁ y) = g y
  rw [hy, sub_self, zero_smul, zero_add, one_smul]
  exact H₀.apply_symm_apply _

end Canon

end
