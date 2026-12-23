import Canon.Other.Proofs.Lemmas.Knot.Alexander.Inversion
import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneExtension

/-!
# Germs along a cap are germs of diffeomorphisms that keep the sphere

A diffeomorphism of space which near a round cap takes the sphere, and only it, into the sphere and
the ball into the ball agrees near the cap with a diffeomorphism that takes the sphere to itself.
This is the disc theorem for the sphere, with the germ in space.

## Main results

* `Canon.Alexander.planeExtends_disc`: the statement in the inverted picture;
* `Canon.Alexander.exists_sphere_germ`.
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology ComplexConjugate

namespace Canon.Alexander

/-- Conjugation of the first factor, as a diffeomorphism of space. -/
def conjFst : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
  (Complex.conjCLE.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).toDiffeomorph

/-- The conjugation in coordinates. -/
@[simp] lemma conjFst_apply (p : ℂ × ℝ) : conjFst p = (conj p.1, p.2) := rfl

/-- The closed disc about the origin of the horizontal plane. -/
def planeDisc (R : ℝ) : Set (ℂ × ℝ) := closedBall 0 R ×ˢ {0}

/-- A germ along a disc about the origin which keeps the plane and both half spaces extends, after
a conjugation if it reverses the plane. -/
theorem planeExtends_disc {O O' : Set (ℂ × ℝ)} {g g' : ℂ × ℝ → ℂ × ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hO : IsOpen O) (hO' : IsOpen O') (hKO : planeDisc R ⊆ O) (hg : ContDiffOn ℝ ∞ g O)
    (hg' : ContDiffOn ℝ ∞ g' O') (hm : MapsTo g O O') (hl : ∀ y ∈ O, g' (g y) = y)
    (hr : ∀ x ∈ O', g (g' x) = x) (hm' : MapsTo g' O' O)
    (hp : ∀ y ∈ O, (g y).2 = 0 ↔ y.2 = 0) (hup : ∀ y ∈ O, 0 < y.2 → 0 < (g y).2) :
    PlaneExtends (planeDisc R) g ∨ PlaneExtends (planeDisc R) (conjFst ∘ g) := by
  have h0K : (0 : ℂ × ℝ) ∈ planeDisc R := ⟨mem_closedBall_self hR, rfl⟩
  have h0O : O ∈ 𝓝 (0 : ℂ × ℝ) := hO.mem_nhds (hKO h0K)
  set L : ℂ × ℝ →L[ℝ] ℂ × ℝ := fderiv ℝ g 0
  have hd : HasFDerivAt g L 0 := ((hg.contDiffAt h0O).differentiableAt (by simp)).hasFDerivAt
  have hinj : Injective L := by
    have hd' : HasFDerivAt g' (fderiv ℝ g' (g 0)) (g 0) :=
      ((hg'.contDiffAt (hO'.mem_nhds (hm (hKO h0K)))).differentiableAt (by simp)).hasFDerivAt
    have e : (fderiv ℝ g' (g 0)).comp L = ContinuousLinearMap.id ℝ (ℂ × ℝ) :=
      (hd'.comp 0 hd).unique ((hasFDerivAt_id 0).congr_of_eventuallyEq
        (eventually_of_mem h0O fun y hy => hl y hy))
    exact LeftInverse.injective fun v => DFunLike.congr_fun e v
  have hline : ∀ v : ℂ × ℝ, HasDerivAt (fun s : ℝ => (g (s • v)).2) (L v).2 0 := fun v => by
    have h1 : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hd0 : HasFDerivAt g L ((fun s : ℝ => s • v) 0) := by simpa using hd
    exact (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hd0.comp_hasDerivAt 0 h1)
  have hev : ∀ v : ℂ × ℝ, ∀ᶠ s : ℝ in 𝓝 0, s • v ∈ O := fun v =>
    ((continuous_id.smul continuous_const).tendsto' 0 0 (by simp)).eventually_mem h0O
  have hplane : ∀ z : ℂ, (L (z, 0)).2 = 0 := fun z =>
    (hline (z, 0)).unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
      ((hev (z, 0)).mono fun s hs => (hp _ hs).2 (by simp)))
  set γ : ℝ := (L ((0 : ℂ), (1 : ℝ))).2
  have hg00 : (g 0).2 = 0 := (hp 0 (hKO h0K)).2 rfl
  have hsplit : ∀ y : ℂ × ℝ, L y = L (y.1, 0) + y.2 • L ((0 : ℂ), (1 : ℝ)) := fun y => by
    rw [← map_smul, ← map_add]
    simp
  have hγ : 0 < γ := by
    have h := (hline ((0 : ℂ), (1 : ℝ))).tendsto_slope_zero_right
    have hle : 0 ≤ γ := by
      refine ge_of_tendsto h ?_
      filter_upwards [self_mem_nhdsWithin, (hev ((0 : ℂ), (1 : ℝ))).filter_mono nhdsWithin_le_nhds]
        with s hs hsO
      rw [zero_add, zero_smul, hg00, sub_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 (le_of_lt hs))
        (hup _ hsO (by simpa using hs)).le
    refine hle.lt_of_ne fun h0 => ?_
    let T : ℂ →ₗ[ℝ] ℂ :=
      ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp (L.comp (.inl ℝ ℂ ℝ))).toLinearMap
    have hT : Injective T := fun a b hab =>
      congrArg Prod.fst (hinj (Prod.ext (show (L (a, 0)).1 = (L (b, 0)).1 from hab)
        (by rw [hplane, hplane])))
    obtain ⟨a, ha⟩ := LinearMap.surjective_of_injective (f := T) hT (L ((0 : ℂ), (1 : ℝ))).1
    have : L (a, 0) = L ((0 : ℂ), (1 : ℝ)) := Prod.ext ha ((hplane a).trans h0)
    exact one_ne_zero (congrArg Prod.snd (hinj this)).symm
  set P : ℂ := (L ((1 : ℂ), (0 : ℝ))).1
  set Q : ℂ := (L (Complex.I, (0 : ℝ))).1
  set α : ℂ := (P - Q * Complex.I) / 2
  set β : ℂ := (P + Q * Complex.I) / 2
  set b : ℂ := (L ((0 : ℂ), (1 : ℝ))).1
  have hform : ∀ y : ℂ × ℝ, L y = (α * y.1 + β * conj y.1 + y.2 * b, γ * y.2) := fun y => by
    have hz : ((y.1, 0) : ℂ × ℝ) =
        y.1.re • ((1 : ℂ), (0 : ℝ)) + y.1.im • (Complex.I, (0 : ℝ)) := by
      refine Prod.ext ?_ (by simp)
      simp [Complex.real_smul]
    have h1 : (L (y.1, 0)).1 = α * y.1 + β * conj y.1 := by
      rw [hz, map_add, map_smul, map_smul]
      simp only [Prod.fst_add, Prod.smul_fst, Complex.real_smul, α, β]
      conv_rhs => rw [← Complex.re_add_im y.1]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      linear_combination (Q * (y.1.im : ℂ)) * Complex.I_mul_I
    rw [hsplit]
    refine Prod.ext ?_ ?_
    · simp [h1, b]
    · simp [hplane, γ, mul_comm]
  have hne : ‖α‖ ≠ ‖β‖ := fun h => by
    rcases eq_or_ne α 0 with hα | hα
    · have hβ : β = 0 := norm_eq_zero.1 (by rw [← h, hα, norm_zero])
      have : L ((1 : ℂ), (0 : ℝ)) = L 0 := by rw [hform, map_zero]; simp [hα, hβ]
      exact one_ne_zero (congrArg Prod.fst (hinj this))
    · obtain ⟨μ, hμ⟩ : ∃ μ, β = α * μ := ⟨β / α, (mul_div_cancel₀ _ hα).symm⟩
      have hμ1 : μ * conj μ = 1 := by
        rw [hμ, norm_mul] at h
        have : ‖μ‖ = 1 := (mul_right_eq_self₀.1 h.symm).resolve_right (norm_ne_zero_iff.2 hα)
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, this]
        norm_num
      have key : ∀ z : ℂ, z + μ * conj z = 0 → z = 0 := fun z hz => by
        have : L (z, 0) = L 0 := by
          rw [hform, map_zero]
          refine Prod.ext ?_ (by simp)
          simp only [hμ, Complex.ofReal_zero, zero_mul, add_zero, Prod.fst_zero]
          linear_combination α * hz
        exact congrArg Prod.fst (hinj this)
      have h1 : (1 : ℂ) - μ = 0 := key _ (by simp only [map_sub, map_one]; linear_combination -hμ1)
      have h2 := key Complex.I (by simp [← sub_eq_zero.1 h1])
      exact Complex.I_ne_zero h2
  -- the family shrinking the germ to its affine part
  obtain ⟨χ, hχ, hχ1, hχs, hχO⟩ :=
    exists_contDiff_bump ((isCompact_closedBall (0 : ℂ) R).prod isCompact_singleton) hO hKO
  obtain ⟨N, hN, hKN, hN1⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  obtain ⟨δ, hδ, hδN⟩ := ((isCompact_closedBall (0 : ℂ) R).prod
    isCompact_singleton).exists_thickening_subset_open hN hKN
  set V : Set (ℂ × ℝ) := thickening δ (planeDisc R)
  have hKV : planeDisc R ⊆ V := self_subset_thickening hδ _
  have hVN : V ⊆ N := hδN
  have hVO : V ⊆ O := fun y hy => hχO (subset_tsupport _ (by
    rw [mem_support, hN1 y (hVN hy)]; exact one_ne_zero))
  have hVc : Convex ℝ V := ((convex_closedBall 0 R).prod (convex_singleton 0)).thickening δ
  have hVs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ V, t • y ∈ V := fun t ht y hy =>
    hVc.smul_mem_of_zero_mem (hKV h0K) hy ht
  set Φ : ℂ × ℝ → ℂ × ℝ := fun y => χ y • (g y - g 0) with hΦdef
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ tsupport χ
    · exact hχ.contDiffAt.smul ((hg.contDiffAt (hO.mem_nhds (hχO hy))).sub contDiffAt_const)
    · exact (contDiffAt_const (c := (0 : ℂ × ℝ))).congr_of_eventuallyEq
        (eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hy) fun x hx => by
          simp [hΦdef, image_eq_zero_of_notMem_tsupport hx])
  have hΦV : ∀ y ∈ V, Φ y = g y - g 0 := fun y hy => by simp [hΦdef, hN1 y (hVN hy)]
  have hΦ0 : Φ 0 = 0 := by simp [hΦdef]
  have hΦd : fderiv ℝ Φ 0 = L :=
    ((hd.sub_const (g 0)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_thickening.mem_nhds (hKV h0K)) hΦV)).fderiv
  set φ : ℝ × (ℂ × ℝ) → ℂ × ℝ := fun q => g 0 + alexanderFamily Φ q.1 q.2
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_alexanderFamily hΦ)
  have hφ0 : ∀ y, φ (0, y) = g 0 + L y := fun y => by
    simp [φ, alexanderFamily, hΦd]
  have hφt : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y ∈ V, φ (t, y) = g 0 + t⁻¹ • (g (t • y) - g 0) := by
    intro t ht y hy
    rw [← hΦV _ (hVs t ⟨ht.1.le, ht.2⟩ y hy), ← smul_alexanderFamily hΦ hΦ0, smul_smul,
      inv_mul_cancel₀ ht.1.ne', one_smul]
  have hKp : ∀ y ∈ planeDisc R, y.2 = 0 := fun y hy => hy.2
  have hKc : IsCompact (planeDisc R) := (isCompact_closedBall (0 : ℂ) R).prod isCompact_singleton
  have main : ∀ κ : ℂ × ℝ → ℂ × ℝ, ContDiff ℝ ∞ κ → (∀ p, κ (κ p) = p) → (∀ p, (κ p).2 = p.2) →
      PlaneExtends (planeDisc R) (fun y => κ (φ (0, y))) → PlaneExtends (planeDisc R) (κ ∘ g) := by
    intro κ hκ hκκ hκ2 h0
    have h1 := PlaneExtends.of_family (φ := fun q => κ (φ q)) hKc hKp isOpen_thickening hKV
      (hκ.comp hφ).contDiffOn (fun t ht y hy hy0 => ?_) h0 fun t ht => ?_
    · refine h1.congr (eventually_of_mem
        (isOpen_thickening.mem_nhdsSet.2 hKV) fun y hy => ?_)
      show κ (φ (1, y)) = κ (g y)
      rw [hφt 1 ⟨one_pos, le_rfl⟩ y hy]
      simp
    · rw [hκ2]
      rcases ht.1.lt_or_eq with h | h
      · rw [hφt t ⟨h, ht.2⟩ y hy]
        simp [hg00, (hp _ (hVO (hVs t ht y hy))).2 (show (t • y).2 = 0 by simp [hy0])]
      · rw [← h, hφ0, hform]
        simp [hg00, hy0]
    · set u : ℂ × ℝ → ℂ × ℝ := fun x => g 0 + t • (κ x - g 0) with hudef
      set ψ : ℂ × ℝ → ℂ × ℝ := fun x => t⁻¹ • g' (u x)
      have hu : ContDiff ℝ ∞ u := contDiff_const.add ((hκ.sub contDiff_const).const_smul t)
      have hψ : ContDiffOn ℝ ∞ ψ (u ⁻¹' O') :=
        (hg'.comp hu.contDiffOn fun x hx => hx).const_smul t⁻¹
      have hopen : IsOpen (u ⁻¹' O' ∩ ψ ⁻¹' V) :=
        hψ.continuousOn.isOpen_inter_preimage (hO'.preimage hu.continuous) isOpen_thickening
      have hut : ∀ y ∈ V, u (κ (φ (t, y))) = g (t • y) := fun y hy => by
        simp only [hudef, hκκ, hφt t ht y hy, add_sub_cancel_left, smul_smul,
          mul_inv_cancel₀ ht.1.ne', one_smul, add_sub_cancel]
      have hleft : ∀ y ∈ V, ψ (κ (φ (t, y))) = y := fun y hy => by
        show t⁻¹ • g' (u _) = y
        rw [hut y hy, hl _ (hVO (hVs t ⟨ht.1.le, ht.2⟩ y hy)), smul_smul,
          inv_mul_cancel₀ ht.1.ne', one_smul]
      refine ⟨_, ψ, hopen, hψ.mono inter_subset_left, fun x hx => hx.2, fun x hx => ?_,
        fun y hy => ⟨?_, ?_⟩, eventually_of_mem (isOpen_thickening.mem_nhdsSet.2 hKV) hleft,
        fun x hx hx0 => ?_⟩
      · show κ (φ (t, ψ x)) = x
        rw [hφt t ht _ hx.2]
        simp only [ψ, smul_smul, mul_inv_cancel₀ ht.1.ne', one_smul]
        rw [hr (u x) hx.1]
        simp only [hudef, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul,
          add_sub_cancel, hκκ]
      · rw [mem_preimage, hut y (hKV hy)]
        exact hm (hVO (hVs t ⟨ht.1.le, ht.2⟩ y (hKV hy)))
      · rw [mem_preimage, hleft y (hKV hy)]
        exact hKV hy
      · have h2 : (u x).2 = 0 := by simp [hudef, hg00, hκ2, hx0]
        have := (hp _ (hm' hx.1)).1 (by rw [hr _ hx.1]; exact h2)
        simp [ψ, this]
  rcases hne.lt_or_gt with hlt | hlt
  · refine Or.inr (main conjFst conjFst.contDiff (fun p => by simp) (fun p => rfl) ?_)
    refine (planeExtends_affine (α := conj β) (β := conj α) (b := conj b) (c := conj (g 0).1)
      (by simpa using hlt) hγ hKc hKp).congr (Eventually.of_forall fun y => ?_)
    rw [hφ0, hform]
    simp [hg00]
    ring
  · refine Or.inl (main id contDiff_id (fun _ => rfl) (fun _ => rfl) ?_)
    refine (planeExtends_affine (b := b) (c := (g 0).1) hlt hγ hKc hKp).congr
      (Eventually.of_forall fun y => ?_)
    rw [hφ0, hform]
    refine Prod.ext ?_ ?_ <;> simp [hg00, add_assoc]

/-- Conjugation of the first factor commutes with the inversion. -/
lemma southInversion_conjFst (p : ℂ × ℝ) :
    southInversion (conjFst p) = conjFst (southInversion p) := by
  simp [southInversion, sqNorm_sub_south, map_ofNat]

/-- A diffeomorphism fixed outside a compact part of the slab is conjugated by the inversion to a
diffeomorphism. -/
lemma exists_diffeomorph_inversion (H : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) {R : ℝ}
    (hfix : ∀ y, 1 / 2 ≤ |y.2| ∨ R ≤ ‖y‖ → H y = y) :
    ∃ θ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), ∀ p, θ p = southInversion (H (southInversion p)) := by
  have hS : H south = south := hfix south (Or.inl (by norm_num [south]))
  have key : ∀ F : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), F south = south → (∀ y, R ≤ ‖y‖ → F y = y) →
      ContDiff ℝ ∞ fun p => southInversion (F (southInversion p)) := by
    intro F hFS hF
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    rcases eq_or_ne p south with rfl | hp
    · set C : ℝ := |R| ^ 2 + (|R| + 1) ^ 2
      have hC : 0 < C := by positivity
      have hnear : ∀ᶠ q in 𝓝 south, sqNorm (q - south) < 4 / C := by
        refine ((contDiff_sqNorm.continuous.comp (continuous_id.sub continuous_const)).tendsto'
          south 0 ?_).eventually_lt_const (by positivity)
        simp [sqNorm]
      refine contDiffAt_id.congr_of_eventuallyEq (hnear.mono fun q hq => ?_)
      rcases eq_or_ne q south with rfl | hq'
      · simp [hFS]
      show southInversion (F (southInversion q)) = q
      rw [hF _ ?_, southInversion_southInversion]
      by_contra hlt
      rw [not_le, Prod.norm_def, max_lt_iff, Real.norm_eq_abs] at hlt
      have h1 := sqNorm_southInversion_sub hq'
      rw [sqNorm_sub_south (southInversion q)] at h1
      have hd := sqNorm_sub_south_pos hq'
      rw [lt_div_iff₀ hC] at hq
      rw [eq_div_iff hd.ne'] at h1
      have hle : ‖(southInversion q).1‖ ^ 2 + ((southInversion q).2 + 1) ^ 2 ≤ C := by
        refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hlt.1.le.trans (le_abs_self R)) 2) ?_
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        exact (abs_add_le _ _).trans (by rw [abs_one]; linarith [hlt.2, le_abs_self R])
      nlinarith
    · have h1 := southInversion_ne_south hp
      have h2 : F (southInversion p) ≠ south := fun h => h1 (F.injective (h.trans hFS.symm))
      exact (contDiffAt_southInversion h2).comp p
        (F.contDiff.contDiffAt.comp p (contDiffAt_southInversion hp))
  have hS' : H.symm south = south := by
    conv_lhs => rw [← hS]
    exact H.symm_apply_apply south
  refine ⟨⟨⟨fun p => southInversion (H (southInversion p)),
    fun p => southInversion (H.symm (southInversion p)),
    fun p => by simp [southInversion_southInversion],
    fun p => by simp [southInversion_southInversion]⟩,
    (key H hS fun y hy => hfix y (Or.inr hy)).contMDiff,
    (key H.symm hS' fun y hy => ?_).contMDiff⟩, fun p => rfl⟩
  conv_lhs => rw [← hfix y (Or.inr hy)]
  exact H.symm_apply_apply y

/-- A diffeomorphism which near a round cap takes the sphere, and only it, into the sphere and the
ball into the ball agrees near the cap with a diffeomorphism that takes the sphere to itself. -/
theorem exists_sphere_germ {h : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {t : ℝ} (ht : -1 < t)
    {U : Set (ℂ × ℝ)} (hU : IsOpen U) (hAU : roundSphere ∩ {p | t ≤ p.2} ⊆ U)
    (hsph : ∀ p ∈ U, sqNorm (h p) = 1 ↔ sqNorm p = 1)
    (hball : ∀ p ∈ U, sqNorm p < 1 → sqNorm (h p) < 1) :
    ∃ θ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), θ '' roundSphere = roundSphere ∧
      ∀ᶠ p in 𝓝ˢ (roundSphere ∩ {p | t ≤ p.2}), θ p = h p := by
  set A : Set (ℂ × ℝ) := roundSphere ∩ {p | t ≤ p.2}
  rcases lt_or_ge 1 t with ht1 | ht1
  · refine ⟨Diffeomorph.refl _ _ _, image_id _, ?_⟩
    have hA : A = ∅ := eq_empty_of_forall_notMem fun p hp => by
      have h1 : sqNorm p = 1 := hp.1
      have h2 : t ≤ p.2 := hp.2
      rw [sqNorm] at h1
      nlinarith [sq_nonneg ‖p.1‖]
    simp [hA]
  -- a point of the sphere that `h` does not reach from the cap
  obtain ⟨w, hw, hwA⟩ : ∃ w, sqNorm w = 1 ∧ ∀ p ∈ A, h p ≠ w := by
    set c : ℝ := √(1 - t ^ 2)
    have hc : sqNorm ((c : ℂ), t) = 1 := by
      simp [sqNorm, c, Real.sq_sqrt (by nlinarith : (0 : ℝ) ≤ 1 - t ^ 2)]
    have hev : ∀ᶠ s in 𝓝 t, ((√(1 - s ^ 2) : ℂ), s) ∈ U :=
      (((Complex.continuous_ofReal.comp (by fun_prop)).prodMk continuous_id).tendsto t).eventually_mem
        (hU.mem_nhds (hAU ⟨hc, le_refl t⟩))
    obtain ⟨s, hsU, hst, hs1⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT ht)).exists
    have hs' : (-1 : ℝ) < s ∧ s < t := ⟨hst, hs1⟩
    have hsn : sqNorm ((√(1 - s ^ 2) : ℂ), s) = 1 := by
      have h0 : (0 : ℝ) ≤ 1 - s ^ 2 := by nlinarith [hs'.1, hs'.2]
      simp [sqNorm, Real.sq_sqrt h0]
    refine ⟨h ((√(1 - s ^ 2) : ℂ), s), (hsph _ hsU).2 hsn, fun p hp hpw => ?_⟩
    have h2 : t ≤ p.2 := hp.2
    rw [h.injective hpw] at h2
    exact not_lt.2 h2 hs'.2
  obtain ⟨T, hT, hTw⟩ := exists_turn_to_south hw
  set k : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := h.trans T
  have hk : ∀ p, sqNorm (k p) = sqNorm (h p) := fun p => hT _
  have hkA : ∀ p ∈ A, k p ≠ south := fun p hp he => hwA p hp (T.injective (he.trans hTw.symm))
  set O : Set (ℂ × ℝ) :=
    {y | y ≠ south} ∩ southInversion ⁻¹' (U ∩ {p | p ≠ south} ∩ {p | k p ≠ south})
  set O' : Set (ℂ × ℝ) :=
    {x | x ≠ south} ∩ southInversion ⁻¹' {p | p ≠ south ∧ k.symm p ≠ south ∧ k.symm p ∈ U}
  have hcI : ContinuousOn southInversion {y | y ≠ south} :=
    fun y hy => (contDiffAt_southInversion hy).continuousAt.continuousWithinAt
  have hO : IsOpen O := hcI.isOpen_inter_preimage isOpen_ne
    ((hU.inter isOpen_ne).inter (isOpen_ne_fun k.continuous continuous_const))
  have hO' : IsOpen O' := hcI.isOpen_inter_preimage isOpen_ne
    (isOpen_ne.inter ((isOpen_ne_fun k.symm.continuous continuous_const).inter
      (hU.preimage k.symm.continuous)))
  set g : ℂ × ℝ → ℂ × ℝ := fun y => southInversion (k (southInversion y))
  set g' : ℂ × ℝ → ℂ × ℝ := fun x => southInversion (k.symm (southInversion x))
  set R : ℝ := √((1 - t) / (1 + t))
  have hA0 : ∀ y ∈ planeDisc R, y ≠ south ∧ southInversion y ∈ A := by
    rintro ⟨z, s⟩ ⟨hz, hs⟩
    rw [mem_singleton_iff] at hs
    subst hs
    rw [mem_closedBall_zero_iff] at hz
    have hne : ((z, 0) : ℂ × ℝ) ≠ south := fun e => by simpa [south] using congrArg Prod.snd e
    refine ⟨hne, (southInversion_snd_eq_zero_iff (southInversion_ne_south hne)).1
      (by rw [southInversion_southInversion]), ?_⟩
    have hz2 : ‖z‖ ^ 2 * (1 + t) ≤ 1 - t := by
      have h2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
      rwa [Real.sq_sqrt (div_nonneg (by linarith) (by linarith)), le_div_iff₀ (by linarith)] at h2
    show t ≤ 2 * (0 + 1) / sqNorm (((z, 0) : ℂ × ℝ) - south) - 1
    rw [sqNorm_sub_south, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    simp only
    nlinarith [hz2]
  have hKO : planeDisc R ⊆ O := fun y hy => ⟨(hA0 y hy).1,
    ⟨hAU (hA0 y hy).2, southInversion_ne_south (hA0 y hy).1⟩, hkA _ (hA0 y hy).2⟩
  have hg : ContDiffOn ℝ ∞ g O := fun y hy => by
    have h1 : ContDiffAt ℝ ∞ southInversion (k (southInversion y)) :=
      contDiffAt_southInversion hy.2.2
    have h2 : ContDiffAt ℝ ∞ (fun y => k (southInversion y)) y :=
      k.contDiff.contDiffAt.comp y (contDiffAt_southInversion hy.1)
    exact (h1.comp y h2).contDiffWithinAt
  have hg' : ContDiffOn ℝ ∞ g' O' := fun x hx => by
    have h1 : ContDiffAt ℝ ∞ southInversion (k.symm (southInversion x)) :=
      contDiffAt_southInversion hx.2.2.1
    have h2 : ContDiffAt ℝ ∞ (fun x => k.symm (southInversion x)) x :=
      k.symm.contDiff.contDiffAt.comp x (contDiffAt_southInversion hx.1)
    exact (h1.comp x h2).contDiffWithinAt
  have hm : MapsTo g O O' := fun y hy => by
    refine ⟨southInversion_ne_south hy.2.2, ?_⟩
    show southInversion (g y) ≠ south ∧ _
    simp only [g, southInversion_southInversion, k.symm_apply_apply]
    exact ⟨hy.2.2, hy.2.1.2, hy.2.1.1⟩
  have hl : ∀ y ∈ O, g' (g y) = y := fun y _ => by simp [g, g', southInversion_southInversion]
  have hr : ∀ x ∈ O', g (g' x) = x := fun x _ => by simp [g, g', southInversion_southInversion]
  have hm' : MapsTo g' O' O := fun x hx => by
    refine ⟨southInversion_ne_south hx.2.2.1, ?_⟩
    rw [mem_preimage]
    simp only [g', southInversion_southInversion]
    exact ⟨⟨hx.2.2.2, hx.2.2.1⟩, by
      show k (k.symm _) ≠ south
      rw [k.apply_symm_apply]; exact hx.2.1⟩
  have hp : ∀ y ∈ O, (g y).2 = 0 ↔ y.2 = 0 := fun y hy => by
    have e := southInversion_snd_eq_zero_iff hy.2.1.2
    rw [southInversion_southInversion] at e
    show (southInversion (k (southInversion y))).2 = 0 ↔ y.2 = 0
    rw [southInversion_snd_eq_zero_iff hy.2.2, hk, hsph _ hy.2.1.1]
    exact e.symm
  have hup : ∀ y ∈ O, 0 < y.2 → 0 < (g y).2 := fun y hy hy0 => by
    have e := southInversion_snd_pos_iff hy.2.1.2
    rw [southInversion_southInversion] at e
    show 0 < (southInversion (k (southInversion y))).2
    rw [southInversion_snd_pos_iff hy.2.2, hk]
    exact hball _ hy.2.1.1 (e.1 hy0)
  -- undo the inversion and the turn
  obtain ⟨κ, hκ, hκκ, hκI, H, S, hH, hHp, hHf⟩ : ∃ κ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ),
      (∀ p, sqNorm (κ p) = sqNorm p) ∧ (∀ p, κ (κ p) = p) ∧
      (∀ p, southInversion (κ p) = κ (southInversion p)) ∧
      PlaneExtends (planeDisc R) (κ ∘ g) := by
    rcases planeExtends_disc (Real.sqrt_nonneg _) hO hO' hKO hg hg' hm hl hr hm' hp hup with e | e
    · exact ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ => rfl, fun _ => rfl, e⟩
    · exact ⟨conjFst, fun p => by simp [sqNorm], fun p => by simp, southInversion_conjFst, e⟩
  obtain ⟨θ, hθ⟩ := exists_diffeomorph_inversion H hHf
  have hHS : H south = south := hHf south (Or.inl (by norm_num [south]))
  have hTinv : ∀ p, sqNorm (T.symm p) = sqNorm p := fun p => by
    rw [← hT (T.symm p), T.apply_symm_apply]
  have hθs : ∀ p, sqNorm (θ p) = 1 ↔ sqNorm p = 1 := fun p => by
    rw [hθ]
    rcases eq_or_ne p south with rfl | hp'
    · simp [hHS]
    have h1 := southInversion_ne_south hp'
    have h2 : H (southInversion p) ≠ south := fun e => h1 (H.injective (e.trans hHS.symm))
    rw [← southInversion_snd_eq_zero_iff (southInversion_ne_south h2),
      southInversion_southInversion, hHp, southInversion_snd_eq_zero_iff hp']
  refine ⟨(θ.trans κ).trans T.symm, ?_, ?_⟩
  · have hiff : ∀ p, sqNorm (((θ.trans κ).trans T.symm) p) = 1 ↔ sqNorm p = 1 := fun p => by
      show sqNorm (T.symm (κ (θ p))) = 1 ↔ _
      rw [hTinv, hκ, hθs]
    ext y
    refine ⟨?_, fun hy => ⟨((θ.trans κ).trans T.symm).symm y, (hiff _).1 ?_,
      Diffeomorph.apply_symm_apply _ y⟩⟩
    · rintro ⟨p, hp', rfl⟩
      exact (hiff p).2 hp'
    · rw [Diffeomorph.apply_symm_apply]
      exact hy
  · obtain ⟨N, hN, hKN, hNe⟩ := eventually_nhdsSet_iff_exists.1 hH
    have hAI : ∀ p ∈ A, p ≠ south ∧ southInversion p ∈ planeDisc R := fun p hp' => by
      have h1 : sqNorm p = 1 := hp'.1
      have h2 : t ≤ p.2 := hp'.2
      have hne : p ≠ south := fun e => by rw [e] at h2; simp [south] at h2; linarith
      refine ⟨hne, ?_, (southInversion_snd_eq_zero_iff hne).2 h1⟩
      have hD : sqNorm (p - south) = 2 * (1 + p.2) := by
        rw [sqNorm_sub_south]
        rw [sqNorm] at h1
        linarith [show (p.2 + 1) ^ 2 = p.2 ^ 2 + 2 * p.2 + 1 by ring]
      rw [mem_closedBall_zero_iff]
      refine Real.le_sqrt_of_sq_le ?_
      have hp2 : p.2 ≤ 1 := by rw [sqNorm] at h1; nlinarith [sq_nonneg ‖p.1‖]
      have hn : ‖p.1‖ ^ 2 = (1 - p.2) * (1 + p.2) := by rw [sqNorm] at h1; nlinarith
      simp only [southInversion, hD, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hn]
      rw [div_pow, le_div_iff₀ (by linarith), div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_le_iff₀ (by nlinarith)]
      nlinarith [mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 1 + p.2 by linarith) (sub_nonneg.2 h2))
        (show (0:ℝ) ≤ 1 + p.2 by linarith)]
    have hcA : ∀ p ∈ A, ContinuousAt southInversion p := fun p hp' =>
      (contDiffAt_southInversion (hAI p hp').1).continuousAt
    filter_upwards [eventually_nhdsSet_iff_forall.2 fun p hp' =>
      (hcA p hp').eventually (hN.mem_nhds (hKN (hAI p hp').2))] with p hpN
    show T.symm (κ (θ p)) = h p
    have e : H (southInversion p) = κ (southInversion (k p)) := by
      rw [hNe _ hpN]
      simp [g, southInversion_southInversion]
    rw [hθ, e, hκI, southInversion_southInversion, hκκ]
    exact T.symm_apply_apply (h p)

end Canon.Alexander

end
