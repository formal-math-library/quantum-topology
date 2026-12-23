/-
The transverse signs at the two ends of a piece of a band that is a strip of a coordinate ball.
-/
import Canon.Lemmas.Skein.StripSurgery
import Canon.Lemmas.Skein.FlatChart
import Canon.Lemmas.Skein.WideStrip.Basic
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# The signs at the two ends of a strip agree

Let a piece of a band of a family of bands be the image, in an oriented coordinate ball `γ`, of
an embedded strip `S`, and let the band enter and leave the ball as the flat strip, with the
transverse signs `e₀` and `e₁`.  Then `e₀ = e₁`: the band is not turned over inside the ball.

The piece of the band and the strip are two parametrisations of the same compact set by
rectangles, so the change of parameters is a homeomorphism of rectangles.  It sends the two short
edges to the two short edges, and the long edge `s = 1` of the strip stays on the long edges of
the band: a point of the band off its edges has a neighbourhood in the band which is a smooth
immersed disc, and such a disc cannot touch an edge of the strip from inside.

## Main results

* `Manifold.exists_contDiffAt_leftInverse`: a smooth map with injective derivative at a point
  has a local left inverse which is smooth at the image of the point.
* `Skein.KCF.continuousOn_of_comp_injOn`: a map into a compact set is continuous when its
  composite with a continuous injective map on the compact set is.
* `Skein.KCF.not_injective_mfderiv_of_le_snd`: a smooth map of the plane which factors, near a
  point, through an embedded surface of a coordinate ball by a parameter change whose second
  coordinate has a local maximum at the point does not have injective differential there.
* `Skein.KCF.sign_eq_of_strip`: the two signs agree.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- A smooth map between finite-dimensional spaces whose derivative at the point `a` is
injective has a local left inverse which is smooth at the image of `a`. -/
theorem exists_contDiffAt_leftInverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E → F} (hg : ContDiff ℝ ∞ g) {a : E} (hinj : Injective (fderiv ℝ g a)) :
    ∃ ρ : F → E, ContDiffAt ℝ ∞ ρ (g a) ∧ ∀ᶠ u in 𝓝 a, ρ (g u) = u := by
  obtain ⟨q, -, L, Θ, V, hVo, haV, -, hΘ, -, hV⟩ :=
    exists_straightening (n := ∞) (by simp) isOpen_univ (mem_univ a) hg.contDiffOn hinj
  refine ⟨fun z => (L.symm (Θ z)).1, ?_, ?_⟩
  · have h1 : ContDiffAt ℝ ∞ Θ (g a) := hΘ.contDiffAt (Θ.open_source.mem_nhds (hV a haV).1)
    exact contDiff_fst.contDiffAt.comp (g a) (L.symm.contDiff.contDiffAt.comp (g a) h1)
  · filter_upwards [hVo.mem_nhds haV] with u hu
    rw [(hV u hu).2, L.symm_apply_apply]

end Manifold

namespace Skein.KCF

open Skein.StripSurgery

/-- A map `u` with values in a compact set `K` is continuous on `A` as soon as its composite
with a map `f` which is continuous and injective on `K`, with values in a Hausdorff space, is
continuous on `A`. -/
theorem continuousOn_of_comp_injOn {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace Z] {f : X → Y} {K : Set X} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hinj : InjOn f K) {u : Z → X} {A : Set Z} (hu : MapsTo u A K)
    (hfu : ContinuousOn (f ∘ u) A) : ContinuousOn u A := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hemb : Topology.IsClosedEmbedding (K.domRestrict f) :=
    (continuousOn_iff_continuous_domRestrict.1 hf).isClosedEmbedding (injOn_iff_injective.1 hinj)
  have hc : Continuous (hu.restrict u A K) := by
    rw [hemb.isInducing.continuous_iff]
    exact continuousOn_iff_continuous_domRestrict.1 hfu
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp hc)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {n : ℕ}
  {b : Fin n → ℝ × ℝ → M}

/-- **A disc cannot touch an edge from inside.**  Let the map `β` of the plane into `M`, smooth
at `x₀`, factor near `x₀` as `γ ∘ S ∘ g`, with `γ` an oriented coordinate ball, `S` a smooth map
of the plane with injective derivative at `g x₀`, the point `S (g x₀)` inside the open cube, and
`g` continuous at `x₀`.  If the second coordinate of `g` has a local maximum at `x₀`, then the
differential of `β` at `x₀` is not injective. -/
theorem not_injective_mfderiv_of_le_snd {β : ℝ × ℝ → M} {x₀ : ℝ × ℝ}
    (hβ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ β x₀) {γ : EuclideanSpace ℝ (Fin 3) → M}
    (hγ : IsOrientedBall o γ) {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : ContDiff ℝ ∞ S)
    {g : ℝ × ℝ → ℝ × ℝ} (hg : ContinuousAt g x₀) (hinj : Injective (fderiv ℝ S (g x₀)))
    (hcube : ∀ k, |S (g x₀) k| < 3) (hfac : ∀ᶠ x in 𝓝 x₀, β x = γ (S (g x)))
    (hmax : ∀ᶠ x in 𝓝 x₀, (g x).2 ≤ (g x₀).2) :
    ¬ Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I β x₀) := by
  intro hβinj
  -- the inverse of the ball on the open cube
  set V : Set (EuclideanSpace ℝ (Fin 3)) := {p | ∀ k, |p k| < 3} with hVdef
  have hVo : IsOpen V := by
    have : V = ⋂ k, {p : EuclideanSpace ℝ (Fin 3) | |p k| < 3} := by
      ext p
      simp [hVdef]
    rw [this]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const
  have hVinj : InjOn γ V := hγ.2.2.mono fun p hp k => (hp k).le
  have hβx₀ : β x₀ = γ (S (g x₀)) := hfac.self_of_nhds
  have hinv : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (invFunOn γ V) (β x₀) := by
    rw [hβx₀]
    exact contMDiffAt_invFunOn hVo hVinj hcube (isLocalDiffeomorph_of_preserves hγ.1 hγ.2.1 _)
  have hG : ContDiffAt ℝ ∞ (fun x => invFunOn γ V (β x)) x₀ :=
    contMDiffAt_iff_contDiffAt.1 (hinv.comp x₀ hβ)
  have hSg : ContinuousAt (fun x => S (g x)) x₀ := hS.continuous.continuousAt.comp hg
  have hGS : ∀ᶠ x in 𝓝 x₀, invFunOn γ V (β x) = S (g x) := by
    filter_upwards [hfac, hSg.preimage_mem_nhds (hVo.mem_nhds hcube)] with x hx hxV
    rw [hx]
    exact hVinj.leftInvOn_invFunOn hxV
  -- the parameter change is differentiable at `x₀`
  obtain ⟨ρ, hρ, hρS⟩ := Manifold.exists_contDiffAt_leftInverse hS hinj
  set g' : ℝ × ℝ → ℝ × ℝ := fun x => ρ (invFunOn γ V (β x)) with hg'def
  have hgρ : ∀ᶠ x in 𝓝 x₀, g' x = g x := by
    filter_upwards [hGS, hg.eventually hρS] with x hx hx'
    rw [hg'def]
    simp only
    rw [hx, hx']
  have hg'x₀ : g' x₀ = g x₀ := hgρ.self_of_nhds
  have hg'd : DifferentiableAt ℝ g' x₀ := by
    have h1 : ContDiffAt ℝ ∞ ρ (invFunOn γ V (β x₀)) := by
      rw [hGS.self_of_nhds]
      exact hρ
    exact (h1.comp x₀ hG).differentiableAt (by simp)
  -- its second coordinate has a local maximum, so its derivative vanishes
  have hloc : IsLocalMax (fun x => (g' x).2) x₀ := by
    filter_upwards [hgρ, hmax] with x hx hx'
    rw [hx, hg'x₀]
    exact hx'
  have hsnd : ∀ w, (fderiv ℝ g' x₀ w).2 = 0 := by
    intro w
    have h1 : HasFDerivAt (fun x => (g' x).2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ g' x₀)) x₀ := hg'd.hasFDerivAt.snd
    have h2 := hloc.fderiv_eq_zero
    rw [h1.fderiv] at h2
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L w) h2
  -- the chain rule
  have hβeq : β =ᶠ[𝓝 x₀] fun x => γ (S (g' x)) := by
    filter_upwards [hfac, hgρ] with x hx hx'
    rw [hx, hx']
  have hsig : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun q => γ (S q)) (g' x₀) :=
    MDifferentiableAt.comp (g' x₀) (hγ.1.mdifferentiableAt (by simp))
      (hS.differentiable (by simp)).differentiableAt.mdifferentiableAt
  have hcomp : ∀ v, mfderiv 𝓘(ℝ, ℝ × ℝ) I β x₀ v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => γ (S q)) (g' x₀) (fderiv ℝ g' x₀ v) := by
    intro v
    rw [hβeq.mfderiv_eq]
    have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun x => γ (S (g' x))) x₀ =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => γ (S q)) (g' x₀)).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g' x₀) :=
      mfderiv_comp x₀ hsig hg'd.mdifferentiableAt
    rw [h3, mfderiv_eq_fderiv]
    rfl
  -- the derivative of the parameter change is injective, hence onto
  have hDinj : Injective (fderiv ℝ g' x₀) := fun v w hvw =>
    hβinj (by rw [hcomp v, hcomp w, hvw])
  have hDsurj : Surjective (fderiv ℝ g' x₀) :=
    (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ g' x₀ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))).1 hDinj
  obtain ⟨w, hw⟩ := hDsurj (0, 1)
  have h0 := hsnd w
  rw [hw] at h0
  exact one_ne_zero h0

variable [T2Space M]

/-- Let the piece of the band `i₀` between the parameters `p₀` and `p₁` be
the image, in the oriented ball `γ`, of an embedded strip `S` which stays in the open cube
except at its two ends; let the band enter as the flat strip with the transverse sign `e₀` and
leave as the flat strip with the transverse sign `e₁`.  Then `e₀ = e₁`.

The two parametrisations of the piece differ by a homeomorphism of rectangles.  The point of the
band over the point `(t, 1)` of the long edge of the strip depends continuously on `t`; it
starts on the edge `s = e₀` and ends on the edge `s = e₁`, and it never leaves the two edges of
the band (`Skein.KCF.not_injective_mfderiv_of_le_snd`).  The two hypotheses on the speeds `c₀`
and `c₁` follow from the others and are not used. -/
theorem sign_eq_of_strip (hb : IsBandFamily I b) {γ : EuclideanSpace ℝ (Fin 3) → M}
    (hγ : IsOrientedBall o γ) {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : IsStripOn 1 S ℓ)
    (hin : ∀ t ∈ Ioo (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ k, |S (t, s) k| < 3)
    {i₀ : Fin n} {p₀ c₀ p₁ c₁ e₀ e₁ : ℝ} (he₀ : |e₀| = 1) (he₁ : |e₁| = 1)
    (_ : 0 < c₀ * (p₁ - p₀)) (_ : 0 < c₁ * (p₁ - p₀)) (hlt : |p₁ - p₀| < 1)
    (hentry : ∀ t ∈ Icc (-3 : ℝ) (-2), ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₀ (p₀ + c₀ * (t + 3), e₀ * s) = γ !₂[t, s / 4, 0])
    (hexit : ∀ t ∈ Icc (2 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₀ (p₁ + c₁ * (t - 3), e₁ * s) = γ !₂[t, s / 4, 0])
    (hpiece : b i₀ '' (uIcc p₀ p₁ ×ˢ Icc (-1 : ℝ) 1) =
      γ '' (S '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))) :
    e₀ = e₁ := by
  set β : ℝ × ℝ → M := b i₀ with hβdef
  set R : Set (ℝ × ℝ) := uIcc p₀ p₁ ×ˢ Icc (-1 : ℝ) 1 with hRdef
  set Q : Set (ℝ × ℝ) := Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 with hQdef
  have hβc : Continuous β := (hb.1 i₀).continuous
  have hσc : Continuous fun q => γ (S q) := hγ.1.continuous.comp hS.contDiff.continuous
  have hRc : IsCompact R := isCompact_uIcc.prod isCompact_Icc
  have hQc : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  -- the two parametrisations are injective
  have hβinj : InjOn β R := by
    rintro ⟨τ, s⟩ ⟨hτ, hs⟩ ⟨τ', s'⟩ ⟨hτ', hs'⟩ h
    obtain ⟨-, hss, k, hk⟩ := hb.2.2.2.1 i₀ i₀ τ s τ' s' (abs_le.2 hs) (abs_le.2 hs') h
    have hk0 : k = 0 := by
      have h1 : |τ' - τ| ≤ |p₁ - p₀| :=
        abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hτ hτ')
      have h2 : |(k : ℝ)| < 1 := by
        rw [show (k : ℝ) = τ' - τ by linarith]
        exact h1.trans_lt hlt
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    rw [hk0, Int.cast_zero, add_zero] at hk
    exact Prod.ext hk.symm hss
  have hσinj : InjOn (fun q => γ (S q)) Q := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩ ⟨t', s'⟩ ⟨ht', hs'⟩ h
    have h1 := hγ.2.2 (hS.mem t ht s (abs_le.2 hs)) (hS.mem t' ht' s' (abs_le.2 hs')) h
    obtain ⟨h2, h3⟩ := hS.inj t ht t' ht' s s' (abs_le.2 hs) (abs_le.2 hs') h1
    exact Prod.ext h2 h3
  -- the two short edges of the band lie over the two short edges of the strip
  have hsq : ∀ {e : ℝ}, |e| = 1 → e * e = 1 := fun {e} he => by
    rw [← abs_mul_abs_self, he, one_mul]
  have hmul : ∀ {e : ℝ}, |e| = 1 → ∀ s ∈ Icc (-1 : ℝ) 1, e * s ∈ Icc (-1 : ℝ) 1 :=
    fun {e} he s hs => abs_le.1 (by rw [abs_mul, he, one_mul]; exact abs_le.2 hs)
  have hend₀ : ∀ s ∈ Icc (-1 : ℝ) 1, β (p₀, s) = γ (S (-3, e₀ * s)) := by
    intro s hs
    have h := hentry (-3) ⟨le_refl _, by norm_num⟩ (e₀ * s) (hmul he₀ s hs)
    have h2 : (p₀ + c₀ * (-3 + 3), e₀ * (e₀ * s)) = (p₀, s) := by
      rw [← mul_assoc, hsq he₀, one_mul]
      norm_num
    rw [hS.flat (-3) (e₀ * s) (le_abs.2 (Or.inr (by norm_num))), ← h, h2]
  have hend₁ : ∀ s ∈ Icc (-1 : ℝ) 1, β (p₁, s) = γ (S (3, e₁ * s)) := by
    intro s hs
    have h := hexit 3 ⟨by norm_num, le_refl _⟩ (e₁ * s) (hmul he₁ s hs)
    have h2 : (p₁ + c₁ * (3 - 3), e₁ * (e₁ * s)) = (p₁, s) := by
      rw [← mul_assoc, hsq he₁, one_mul]
      norm_num
    rw [hS.flat 3 (e₁ * s) (le_abs.2 (Or.inl (by norm_num))), ← h, h2]
  -- the changes of parameters, continuous in both directions
  set k : ℝ × ℝ → ℝ × ℝ := fun q => invFunOn β R (γ (S q)) with hkdef
  have hkR : ∀ q ∈ Q, k q ∈ R ∧ β (k q) = γ (S q) := by
    intro q hq
    have hmem : γ (S q) ∈ β '' R := by
      rw [hpiece]
      exact ⟨S q, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨invFunOn_mem hmem, invFunOn_eq hmem⟩
  have hkc : ContinuousOn k Q :=
    continuousOn_of_comp_injOn hRc hβc.continuousOn hβinj (fun q hq => (hkR q hq).1)
      (hσc.continuousOn.congr fun q hq => (hkR q hq).2)
  set g : ℝ × ℝ → ℝ × ℝ := fun x => invFunOn (fun q => γ (S q)) Q (β x) with hgdef
  have hgQ : ∀ x ∈ R, g x ∈ Q ∧ γ (S (g x)) = β x := by
    intro x hx
    have hmem : β x ∈ (fun q => γ (S q)) '' Q := by
      have h : β x ∈ β '' R := mem_image_of_mem _ hx
      rw [hpiece] at h
      obtain ⟨_, ⟨q, hq, rfl⟩, h⟩ := h
      exact ⟨q, hq, h⟩
    exact ⟨invFunOn_mem hmem, invFunOn_eq hmem⟩
  have hgc : ContinuousOn g R :=
    continuousOn_of_comp_injOn hQc hσc.continuousOn hσinj (fun x hx => (hgQ x hx).1)
      (hβc.continuousOn.congr fun x hx => (hgQ x hx).2)
  -- the transverse coordinate, in the band, of the long edge `s = 1` of the strip
  set f : ℝ → ℝ := fun t => (k (t, 1)).2 with hfdef
  have hone : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_refl _⟩
  have hfc : ContinuousOn f (Icc (-3 : ℝ) 3) :=
    continuous_snd.comp_continuousOn
      (hkc.comp (Continuous.continuousOn (by fun_prop)) fun t ht => ⟨ht, hone⟩)
  have hf₀ : f (-3) = e₀ := by
    have h1 := hkR (-3, 1) ⟨⟨le_refl _, by norm_num⟩, hone⟩
    have h2 : k (-3, 1) = (p₀, e₀) :=
      hβinj h1.1 ⟨left_mem_uIcc, abs_le.1 he₀.le⟩
        (h1.2.trans (by rw [hend₀ e₀ (abs_le.1 he₀.le), hsq he₀]))
    rw [hfdef]
    simp only
    rw [h2]
  have hf₁ : f 3 = e₁ := by
    have h1 := hkR (3, 1) ⟨⟨by norm_num, le_refl _⟩, hone⟩
    have h2 : k (3, 1) = (p₁, e₁) :=
      hβinj h1.1 ⟨right_mem_uIcc, abs_le.1 he₁.le⟩
        (h1.2.trans (by rw [hend₁ e₁ (abs_le.1 he₁.le), hsq he₁]))
    rw [hfdef]
    simp only
    rw [h2]
  -- edge to edge
  have hfabs : ∀ t ∈ Icc (-3 : ℝ) 3, |f t| = 1 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hlt3
    · rw [hf₀]
      exact he₀
    rcases eq_or_lt_of_le ht.2 with rfl | hgt3
    · rw [hf₁]
      exact he₁
    by_contra hne
    obtain ⟨hkmem, hkeq⟩ := hkR (t, 1) ⟨ht, hone⟩
    set x₀ : ℝ × ℝ := k (t, 1) with hx₀
    have hs : x₀.2 ∈ Icc (-1 : ℝ) 1 := hkmem.2
    have hslt : |x₀.2| < 1 := lt_of_le_of_ne (abs_le.2 hs) hne
    have hτ0 : x₀.1 ≠ p₀ := by
      intro h
      have h1 : β x₀ = γ (S (-3, e₀ * x₀.2)) := by
        rw [← hend₀ x₀.2 hs, ← h]
      have h2 := hσinj ⟨ht, hone⟩ ⟨⟨le_refl _, by norm_num⟩, hmul he₀ _ hs⟩ (hkeq.symm.trans h1)
      have h3 : t = -3 := congrArg Prod.fst h2
      exact hlt3.ne' h3
    have hτ1 : x₀.1 ≠ p₁ := by
      intro h
      have h1 : β x₀ = γ (S (3, e₁ * x₀.2)) := by
        rw [← hend₁ x₀.2 hs, ← h]
      have h2 := hσinj ⟨ht, hone⟩ ⟨⟨by norm_num, le_refl _⟩, hmul he₁ _ hs⟩ (hkeq.symm.trans h1)
      have h3 : t = 3 := congrArg Prod.fst h2
      exact hgt3.ne h3
    have hlo : min p₀ p₁ < x₀.1 := lt_of_le_of_ne hkmem.1.1 (by
      rcases min_choice p₀ p₁ with h | h
      · rw [h]
        exact hτ0.symm
      · rw [h]
        exact hτ1.symm)
    have hhi : x₀.1 < max p₀ p₁ := lt_of_le_of_ne hkmem.1.2 (by
      rcases max_choice p₀ p₁ with h | h
      · rw [h]
        exact hτ0
      · rw [h]
        exact hτ1)
    have hRn : R ∈ 𝓝 x₀ :=
      mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        (show x₀ ∈ Ioo (min p₀ p₁) (max p₀ p₁) ×ˢ Ioo (-1 : ℝ) 1 from
          ⟨⟨hlo, hhi⟩, abs_lt.1 hslt⟩))
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have hgx₀ : g x₀ = (t, 1) :=
      hσinj (hgQ x₀ hkmem).1 ⟨ht, hone⟩ ((hgQ x₀ hkmem).2.trans hkeq)
    refine not_injective_mfderiv_of_le_snd (hb.1 i₀).contMDiffAt hγ hS.contDiff
      (hgc.continuousAt hRn) ?_ ?_ ?_ ?_ (hb.2.2.1 i₀ x₀.1 x₀.2 (abs_le.2 hs))
    · rw [hgx₀]
      exact hS.injective_fderiv t ht 1 (by norm_num)
    · rw [hgx₀]
      exact hin t ⟨hlt3, hgt3⟩ 1 hone
    · filter_upwards [hRn] with x hx
      exact (hgQ x hx).2.symm
    · filter_upwards [hRn] with x hx
      rw [hgx₀]
      exact (hgQ x hx).1.2.2
  -- a continuous function with the values `1` and `-1` on an interval is constant
  have hne : ∀ t ∈ Icc (-3 : ℝ) 3, f t ≠ 0 := fun t ht h => by
    have h1 := hfabs t ht
    rw [h, abs_zero] at h1
    exact zero_ne_one h1
  by_contra hcon
  rcases (abs_eq zero_le_one).1 he₀ with h0' | h0' <;>
    rcases (abs_eq zero_le_one).1 he₁ with h1' | h1'
  · exact hcon (h0'.trans h1'.symm)
  · obtain ⟨t, ht, htf⟩ := intermediate_value_Icc' (by norm_num : (-3 : ℝ) ≤ 3) hfc
      (show (0 : ℝ) ∈ Icc (f 3) (f (-3)) by rw [hf₀, hf₁, h0', h1']; norm_num)
    exact hne t ht htf
  · obtain ⟨t, ht, htf⟩ := intermediate_value_Icc (by norm_num : (-3 : ℝ) ≤ 3) hfc
      (show (0 : ℝ) ∈ Icc (f (-3)) (f 3) by rw [hf₀, hf₁, h0', h1']; norm_num)
    exact hne t ht htf
  · exact hcon (h0'.trans h1'.symm)

end Skein.KCF
