/-
Stretches of a knot which lie in layers over a regular level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.KnotFlow
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.MovingKnot
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.BandFlow
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Replace
import Canon.Lemmas.Geometry.Manifold.PeriodRealisation.Retraction
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Layered stretches of a knot

In the band of a regular level a curve is given by its height and its projection to the level
along the flow. A stretch of a knot along which the height is strictly monotone is therefore
embedded whatever its projection does, and an isotopy moves it along every homotopy of the
projection that avoids the projections of the rest of the knot at the heights of the stretch. A
knot whose projection is an embedded loop run through monotonously goes into the level.

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsKnotFlow.isBandFlow`
* `Manifold3.SeifertIsotopy.Thin.exists_isotopic_movingStretch`
* `Manifold3.SeifertIsotopy.Thin.exists_isotopic_layered`
* `Manifold3.SeifertIsotopy.Thin.exists_contMDiff_level_approx`
* `Manifold3.SeifertIsotopy.Thin.exists_isotopic_bridge_homotopy`
* `Manifold3.SeifertIsotopy.Thin.exists_isotopic_into_level`
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type*} [TopologicalSpace M] {h : M → ℝ} {Θ : ℝ → M → M} {t δ : ℝ}

/-- A point of the band of the level is its foot carried by the flow. -/
theorem IsBandFlow.carry_foot (hΘ : IsBandFlow h Θ t δ) (y : M) :
    Θ (h y - t) (Θ (t - h y) y) = y := by
  rw [← hΘ.map_add, show h y - t + (t - h y) = 0 by ring, hΘ.map_zero]

/-- The height of a point of the level carried within the band. -/
theorem IsBandFlow.height_of_eq (hΘ : IsBandFlow h Θ t δ) {a : ℝ} {x : M} (ha : |a| ≤ δ)
    (hx : h x = t) : h (Θ a x) = t + a := by
  rw [hΘ.height a x (by simp [hx, hΘ.pos.le]) (by simpa [hx] using ha), hx]

/-- The foot of a point of the band lies in the level. -/
theorem IsBandFlow.height_of_foot (hΘ : IsBandFlow h Θ t δ) {y : M} (hy : |h y - t| ≤ δ) :
    h (Θ (t - h y) y) = t := by
  rw [hΘ.height _ y hy (by simp [hΘ.pos.le])]
  ring

/-- The layer and the foot of a carried point are unique. -/
theorem IsBandFlow.carry_injective (hΘ : IsBandFlow h Θ t δ) {a b : ℝ} {x y : M} (ha : |a| ≤ δ)
    (hb : |b| ≤ δ) (hx : h x = t) (hy : h y = t) (he : Θ a x = Θ b y) : a = b ∧ x = y := by
  have h1 : a = b := by
    have := congrArg h he
    rw [hΘ.height_of_eq ha hx, hΘ.height_of_eq hb hy] at this
    linarith
  subst h1
  have h2 := congrArg (Θ (-a)) he
  rw [← hΘ.map_add, ← hΘ.map_add, neg_add_cancel, hΘ.map_zero, hΘ.map_zero] at h2
  exact ⟨rfl, h2⟩

/-- The foot of a carried point. -/
theorem IsBandFlow.foot_carry (hΘ : IsBandFlow h Θ t δ) {a : ℝ} {x : M} (ha : |a| ≤ δ)
    (hx : h x = t) : Θ (t - h (Θ a x)) (Θ a x) = x := by
  rw [← hΘ.map_add, hΘ.height_of_eq ha hx, show t - (t + a) + a = 0 by ring, hΘ.map_zero]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A flow of a slab that keeps a knot is a band flow of each band inside the slab. -/
theorem IsKnotFlow.isBandFlow {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {f : N → ℝ} {γ : ℝ → N} {Ψ : ℝ → N → N}
    {c d t δ : ℝ} (hΨ : IsKnotFlow f γ Ψ c d) (hδ : 0 < δ) (hc : c ≤ t - δ) (hd : t + δ ≤ d) :
    IsBandFlow f Ψ t δ :=
  ⟨hδ, hΨ.smooth.continuous, hΨ.map_zero, hΨ.map_add, fun s x hx hs =>
    hΨ.height s x ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩
      ⟨by linarith [(abs_le.1 hs).1], by linarith [(abs_le.1 hs).2]⟩⟩

/-- The velocity of a curve which agrees with another near a point. -/
theorem curveVelocity_congr {f g : ℝ → M} {u : ℝ} (he : f =ᶠ[𝓝 u] g) :
    curveVelocity f u = curveVelocity g u := by
  show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f u (1 : ℝ) = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g u (1 : ℝ)
  rw [he.mfderiv_eq]
  rfl

/-- The velocity of a shifted curve. -/
theorem curveVelocity_shift {f : ℝ → M} {v k : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) f (v - k)) :
    curveVelocity (fun r => f (r - k)) v = curveVelocity f (v - k) :=
  curveVelocity_comp (Φ := f) (k := fun r => r - k) hf ((hasDerivAt_id v).sub_const k)

/-- A layered curve is immersed where its height moves or its foot does. -/
theorem IsBandFlow.curveVelocity_ne_zero (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hΘs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (hΘ : IsBandFlow h Θ t δ) {φ : ℝ → ℝ} {x : ℝ → M} {u : ℝ}
    (hφ : ContDiffAt ℝ ∞ φ u) (hx : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ x u)
    (hlev : ∀ᶠ r in 𝓝 u, |φ r| ≤ δ ∧ h (x r) = t)
    (hne : deriv φ u ≠ 0 ∨ curveVelocity x u ≠ 0) :
    curveVelocity (fun r => Θ (φ r) (x r)) u ≠ 0 := by
  set g := fun r => Θ (φ r) (x r) with hg
  intro h0
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) g u :=
    ((hΘs.contMDiffAt).comp u (hφ.contMDiffAt.prodMk hx)).mdifferentiableAt (by simp)
  have hd0 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g u = 0 := ContinuousLinearMap.ext_ring (h0.trans rfl)
  rcases hne with hne | hne
  · have hm := ((hh.mdifferentiableAt (x := g u) (by simp)).hasMFDerivAt).comp u hgd.hasMFDerivAt
    rw [hd0, ContinuousLinearMap.comp_zero] at hm
    have hf : HasFDerivAt (h ∘ g) (0 : ℝ →L[ℝ] ℝ) u := hasMFDerivAt_iff_hasFDerivAt.1 hm
    have hd : HasDerivAt (h ∘ g) 0 u := by simpa using hf.hasDerivAt
    have he : h ∘ g =ᶠ[𝓝 u] fun r => t + φ r := hlev.mono fun r hr => hΘ.height_of_eq hr.1 hr.2
    have := (hd.congr_of_eventuallyEq he.symm).deriv
    rw [deriv_const_add] at this
    exact hne this
  · set π : M → M := fun y => Θ (t - h y) y
    have hπ : ContMDiff (𝓡 3) (𝓡 3) ∞ π :=
      hΘs.comp ((contMDiff_const.sub hh).prodMk contMDiff_id)
    have hm := ((hπ.mdifferentiableAt (x := g u) (by simp)).hasMFDerivAt).comp u hgd.hasMFDerivAt
    rw [hd0, ContinuousLinearMap.comp_zero] at hm
    have he : π ∘ g =ᶠ[𝓝 u] x := hlev.mono fun r hr => hΘ.foot_carry hr.1 hr.2
    refine hne ?_
    rw [← curveVelocity_congr he]
    show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (π ∘ g) u (1 : ℝ) = 0
    rw [hm.mfderiv]
    rfl

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {γ : ℝ → M} {u₀ : ℝ} {O K : Set ℝ}

/-- **A moving stretch of a knot is carried by an isotopy.** A smooth family of stretches over `O`
which keeps the knot outside the compact set `K` and gives embedded immersed curves off the rest
of the knot is followed by an isotopy. -/
theorem exists_isotopic_movingStretch (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (hper : Periodic γ 1)
    (hγi : ∀ s r, γ s = γ r → ∃ k : ℤ, r = s + k) (hγ' : ∀ s, curveVelocity γ s ≠ 0)
    (hO : IsOpen O) (hKc : IsCompact K) (hKO : K ⊆ O) (hOw : O ⊆ Ioo u₀ (u₀ + 1))
    {S : ℝ → ℝ → M}
    (hS : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun p : ℝ × ℝ => S p.1 p.2) (univ ×ˢ O))
    (hfix : ∀ s, ∀ u ∈ O, u ∉ K → S s u = γ u) (h0 : ∀ u ∈ O, S 0 u = γ u)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (S s) O)
    (hoff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ K, ∀ r ∈ Ico u₀ (u₀ + 1), r ∉ O → S s u ≠ γ r)
    (himm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ K, curveVelocity (S s) u ≠ 0) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      (∀ u ∈ O, f (γ u) = S 1 u) ∧ ∀ u ∈ Ico u₀ (u₀ + 1), u ∉ O → f (γ u) = γ u := by
  classical
  set R : ℝ → ℝ → M := fun s v =>
    if inWindow u₀ v ∈ O then S s (inWindow u₀ v) else γ (inWindow u₀ v) with hR
  have hRO : ∀ s v, inWindow u₀ v ∈ O → R s v = S s (inWindow u₀ v) := fun s v hv => if_pos hv
  have hKw : K ⊆ Ico u₀ (u₀ + 1) := hKO.trans (hOw.trans Ioo_subset_Ico_self)
  have hRK : ∀ s v, inWindow u₀ v ∉ K → R s v = γ v := fun s v hv => by
    rw [← apply_inWindow hper u₀ v]
    by_cases hvO : inWindow u₀ v ∈ O
    · rw [hRO s v hvO, hfix s _ hvO hv]
    · exact if_neg hvO
  have hcl := isClosed_setOf_inWindow_mem hKc hKw
  have hnearK : ∀ v, inWindow u₀ v ∉ K → ∀ᶠ w in 𝓝 v, inWindow u₀ w ∉ K := fun v hv =>
    hcl.isOpen_compl.mem_nhds hv
  have hnearO : ∀ v, inWindow u₀ v ∈ O → ∀ᶠ w in 𝓝 v, inWindow u₀ w = w - ⌊v - u₀⌋ ∧
      inWindow u₀ w ∈ O := by
    intro v hv
    have hcont : Continuous fun w : ℝ => w - (⌊v - u₀⌋ : ℝ) := continuous_id.sub continuous_const
    filter_upwards [hcont.continuousAt.eventually (hO.mem_nhds hv)] with w hw
    have he : inWindow u₀ w = w - ⌊v - u₀⌋ := by
      rw [← inWindow_of_mem (Ioo_subset_Ico_self (hOw hw)), sub_eq_add_neg w, ← Int.cast_neg,
        inWindow_add_int]
    exact ⟨he, he ▸ hw⟩
  have hRs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ => R p.1 p.2 := by
    rintro ⟨s, v⟩
    by_cases hv : inWindow u₀ v ∈ K
    · set k : ℝ := (⌊v - u₀⌋ : ℝ)
      refine ((hS.contMDiffAt ((isOpen_univ.prod hO).mem_nhds
        (show (s, v - k) ∈ univ ×ˢ O from ⟨mem_univ _, hKO hv⟩))).comp (s, v)
        (contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const)).contMDiffAt
        ).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.continuousAt (x := (s, v))).eventually
        (hnearO v (hKO hv))] with q hq
      simp only [comp_apply, hRO _ _ hq.2, hq.1]
      rfl
    · refine ((hγ.comp contDiff_snd.contMDiff).contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.continuousAt (x := (s, v))).eventually (hnearK v hv)] with q hq
      exact hRK _ _ hq
  have hRper : ∀ s, Periodic (R s) 1 := fun s v => by
    simp only [hR, show v + 1 = v + ((1 : ℤ) : ℝ) by simp, inWindow_add_int]
  have hwin : ∀ r r', inWindow u₀ r = inWindow u₀ r' → ∃ k : ℤ, r' = r + k := fun r r' he =>
    ⟨⌊r' - u₀⌋ - ⌊r - u₀⌋, by simp only [inWindow] at he; push_cast; linarith⟩
  have hwi : ∀ {x y : ℝ}, x ∈ Ico u₀ (u₀ + 1) → y ∈ Ico u₀ (u₀ + 1) → γ x = γ y → x = y := by
    intro x y hx hy he
    obtain ⟨k, hk⟩ := hγi x y he
    exact eq_of_eq_add_int hk (by linarith [hx.1, hy.2]) (by linarith [hx.2, hy.1])
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ O, ∀ y ∈ Ico u₀ (u₀ + 1), y ∉ O → S s x ≠ γ y := by
    intro s hs x hx y hy hyO he
    by_cases hxK : x ∈ K
    · exact hoff s hs x hxK y hy hyO he
    · rw [hfix s x hx hxK] at he
      exact hyO (hwi (Ioo_subset_Ico_self (hOw hx)) hy he ▸ hx)
  have hRinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r r', R s r = R s r' → ∃ k : ℤ, r' = r + k := by
    intro s hs r r' he
    refine hwin r r' ?_
    simp only [hR] at he
    split_ifs at he with h₁ h₂ h₂
    · exact hinj s hs h₁ h₂ he
    · exact absurd he (hne s hs _ h₁ _ (inWindow_mem u₀ r') h₂)
    · exact absurd he.symm (hne s hs _ h₂ _ (inWindow_mem u₀ r) h₁)
    · exact hwi (inWindow_mem u₀ r) (inWindow_mem u₀ r') he
  have hRimm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, curveVelocity (R s) v ≠ 0 := by
    intro s hs v
    by_cases hv : inWindow u₀ v ∈ K
    · have he : R s =ᶠ[𝓝 v] fun w => S s (w - ⌊v - u₀⌋) := by
        filter_upwards [hnearO v (hKO hv)] with w hw
        rw [hRO s w hw.2, hw.1]
      have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (S s) (inWindow u₀ v) :=
        ((hS.contMDiffAt ((isOpen_univ.prod hO).mem_nhds
          (show (s, inWindow u₀ v) ∈ univ ×ˢ O from ⟨mem_univ _, hKO hv⟩))).comp (inWindow u₀ v)
          (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt).mdifferentiableAt (by simp)
      rw [curveVelocity_congr he, curveVelocity_shift hd]
      exact himm s hs _ hv
    · rw [curveVelocity_congr (show R s =ᶠ[𝓝 v] γ from
        (hnearK v hv).mono fun w hw => hRK s w hw)]
      exact hγ' v
  obtain ⟨f, hf, hfR⟩ := exists_isotopic_of_movingKnot hRs hRper hRinj hRimm
  have hfγ : ∀ v, f (γ v) = R 1 v := fun v => by
    rw [← hfR]
    congr 1
    by_cases hv : inWindow u₀ v ∈ O
    · rw [hRO 0 v hv, h0 _ hv, apply_inWindow hper]
    · exact (hRK 0 v fun h => hv (hKO h)).symm
  refine ⟨f, hf, fun u hu => ?_, fun u hu huO => ?_⟩
  · have hw := inWindow_of_mem (Ioo_subset_Ico_self (hOw hu))
    rw [hfγ, hRO 1 u (hw.symm ▸ hu), hw]
  · rw [hfγ, hRK 1 u (by rw [inWindow_of_mem hu]; exact fun h => huO (hKO h))]

/-- **A stretch in layers is moved.** The family is given by heights and feet; it is embedded where
no two points share both, and immersed where the height or the foot moves. -/
theorem exists_isotopic_layered (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hΘs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (hΘ : IsBandFlow h Θ t δ) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (hper : Periodic γ 1)
    (hγi : ∀ s r, γ s = γ r → ∃ k : ℤ, r = s + k) (hγ' : ∀ s, curveVelocity γ s ≠ 0)
    (hO : IsOpen O) (hKc : IsCompact K) (hKO : K ⊆ O) (hOw : O ⊆ Ioo u₀ (u₀ + 1))
    {φ : ℝ → ℝ → ℝ} {x : ℝ → ℝ → M}
    (hφ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => φ p.1 p.2) (univ ×ˢ O))
    (hx : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun p : ℝ × ℝ => x p.1 p.2) (univ ×ˢ O))
    (hφδ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ O, |φ s u| ≤ δ) (hxt : ∀ s, ∀ u ∈ O, h (x s u) = t)
    (hfix : ∀ s, ∀ u ∈ O, u ∉ K → Θ (φ s u) (x s u) = γ u)
    (h0 : ∀ u ∈ O, Θ (φ 0 u) (x 0 u) = γ u)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ O, ∀ v ∈ O, φ s u = φ s v → x s u = x s v → u = v)
    (hoff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ K, ∀ r ∈ Ico u₀ (u₀ + 1), r ∉ O →
      h (γ r) = t + φ s u → Θ (t - h (γ r)) (γ r) ≠ x s u)
    (himm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ K, deriv (φ s) u ≠ 0 ∨ curveVelocity (x s) u ≠ 0) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      (∀ u ∈ O, f (γ u) = Θ (φ 1 u) (x 1 u)) ∧
      ∀ u ∈ Ico u₀ (u₀ + 1), u ∉ O → f (γ u) = γ u := by
  refine exists_isotopic_movingStretch hγ hper hγi hγ' hO hKc hKO hOw
    (S := fun s u => Θ (φ s u) (x s u)) (hΘs.comp_contMDiffOn (hφ.contMDiffOn.prodMk hx)) hfix h0
    (fun s hs u hu v hv he => ?_) (fun s hs u hu r hr hrO he => ?_) fun s hs u hu => ?_
  · obtain ⟨h1, h2⟩ := hΘ.carry_injective (hφδ s hs u hu) (hφδ s hs v hv) (hxt s u hu)
      (hxt s v hv) he
    exact hinj s hs u hu v hv h1 h2
  · have h1 := hΘ.height_of_eq (hφδ s hs u (hKO hu)) (hxt s u (hKO hu))
    have h2 := hΘ.foot_carry (hφδ s hs u (hKO hu)) (hxt s u (hKO hu))
    simp only [he] at h1 h2
    exact hoff s hs u hu r hr hrO h1 h2
  · have hsu : (s, u) ∈ univ ×ˢ O := ⟨mem_univ _, hKO hu⟩
    have hn := (isOpen_univ.prod hO).mem_nhds hsu
    exact hΘ.curveVelocity_ne_zero hh hΘs
      (ContDiffAt.comp (g := fun p : ℝ × ℝ => φ p.1 p.2) (f := fun r => (s, r)) u
        (hφ.contDiffAt hn) (contDiffAt_const.prodMk contDiffAt_id))
      ((hx.contMDiffAt hn).comp u (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt)
      (eventually_of_mem (hO.mem_nhds (hKO hu)) fun r hr => ⟨hφδ s hs r hr, hxt s r hr⟩)
      (himm s hs u hu)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] in
/-- The clamp to an interval is continuous. -/
theorem continuous_clamp {a b : ℝ} : Continuous fun u : ℝ => max a (min b u) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- **A map of the plane into a level is smoothed** within an open set and relative to a closed
set near which it is smooth. -/
theorem exists_contMDiff_level_approx (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hΘs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (hΘ : IsBandFlow h Θ t δ) {H : ℝ × ℝ → M} (hH : Continuous H) (hHt : ∀ p, h (H p) = t)
    {W : Set M} (hW : IsOpen W) (hHW : ∀ p, H p ∈ W) {C V : Set (ℝ × ℝ)} (hC : IsClosed C)
    (hV : IsOpen V) (hCV : C ⊆ V) (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ H V) :
    ∃ G : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ G ∧ (∀ p, h (G p) = t ∧ G p ∈ W) ∧
      EqOn G H C := by
  have : Nonempty M := ⟨H 0⟩
  obtain ⟨d, ι, U, r, Y, hι, hU, hr, -, hY, hinv⟩ :=
    Manifold.exists_smooth_retraction_near_isCompact (I := 𝓡 3) (isCompact_univ (X := M))
  set π : M → M := fun y => Θ (t - h y) y
  have hπ : ContMDiff (𝓡 3) (𝓡 3) ∞ π := hΘs.comp ((contMDiff_const.sub hh).prodMk contMDiff_id)
  have hπH : ∀ p, π (H p) = H p := fun p => by simp [π, hHt p, hΘ.map_zero]
  set W' : Set M := {y | |h y - t| < δ} ∩ π ⁻¹' W
  have hW' : IsOpen W' :=
    (isOpen_lt ((hh.continuous.sub continuous_const).abs) continuous_const).inter
      (hW.preimage hπ.continuous)
  obtain ⟨R, hR⟩ := (isCompact_univ.image hι.continuous).isBounded.subset_ball 0
  set U' := U ∩ r ⁻¹' W' ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R
  have hU' : IsOpen U' := (hr.continuousOn.isOpen_inter_preimage hU hW').inter Metric.isOpen_ball
  have hmem : ∀ p, ι (H p) ∈ U' := fun p => by
    obtain ⟨h1, h2⟩ := hinv (H p) (hY (mem_univ _))
    refine ⟨⟨h1, ?_⟩, hR ⟨_, mem_univ _, rfl⟩⟩
    rw [mem_preimage, h2]
    exact ⟨by simp [hHt p, hΘ.pos], by simpa [hπH p] using hHW p⟩
  have hproper : U'ᶜ.Nonempty ∨ d = 0 := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · exact Or.inr hd
    · refine Or.inl ⟨EuclideanSpace.single ⟨0, hd⟩ (|R| + 1), fun hv => ?_⟩
      have h1 := hv.2
      rw [mem_ball_zero_iff, PiLp.norm_single, Real.norm_eq_abs] at h1
      linarith [le_abs_self R, le_abs_self (|R| + 1)]
  set ε : ℝ × ℝ → ℝ := fun p => if d = 0 then 1 else Metric.infDist (ι (H p)) U'ᶜ
  have hεc : Continuous ε := by
    by_cases hd : d = 0
    · simpa [ε, hd] using continuous_const
    · simp only [ε, if_neg hd]
      exact (Metric.continuous_infDist_pt _).comp (hι.continuous.comp hH)
  have hεpos : ∀ p, 0 < ε p := fun p => by
    by_cases hd : d = 0
    · simp [ε, hd]
    · simp only [ε, if_neg hd]
      exact (hU'.isClosed_compl.notMem_iff_infDist_pos (hproper.resolve_right hd)).1
        (fun hc => hc (hmem p))
  obtain ⟨g, hg, hgC, -⟩ := (hι.continuous.comp hH).exists_contMDiff_approx_and_eqOn 𝓘(ℝ, ℝ × ℝ)
    (⊤ : ℕ∞) hεc hεpos hC (hV.mem_nhdsSet.2 hCV) (hι.comp_contMDiffOn hsm)
  have hgU : ∀ p, g p ∈ U' := fun p => by
    by_cases hd : d = 0
    · subst hd
      exact Subsingleton.elim (ι (H p)) (g p) ▸ hmem p
    · by_contra hc
      have h1 := hg p
      have h2 : Metric.infDist (ι (H p)) U'ᶜ ≤ dist (ι (H p)) (g p) :=
        Metric.infDist_le_dist_of_mem hc
      simp only [ε, if_neg hd, comp_apply] at h1
      rw [dist_comm] at h1
      linarith
  refine ⟨fun p => π (r (g p)), hπ.comp (hr.comp_contMDiff g.contMDiff fun p => (hgU p).1.1),
    fun p => ⟨hΘ.height_of_foot (hgU p).1.2.1.le, (hgU p).1.2.2⟩, fun p hp => ?_⟩
  show π (r (g p)) = H p
  rw [hgC hp, comp_apply, (hinv _ (hY (mem_univ _))).2, hπH]

/-- **A bridge follows a homotopy of its foot.** A stretch with strictly monotone height over
`[a, b]` is moved along a continuous homotopy of its foot in the level which keeps the ends and
avoids the feet of the rest of the knot at the heights of the stretch. -/
theorem exists_isotopic_bridge_homotopy (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hΘs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (hΘ : IsBandFlow h Θ t δ) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (hper : Periodic γ 1)
    (hγi : ∀ s r, γ s = γ r → ∃ k : ℤ, r = s + k) (hγ' : ∀ s, curveVelocity γ s ≠ 0)
    {a a' b' b : ℝ} (hO : IsOpen O) (hOw : O ⊆ Ioo u₀ (u₀ + 1)) (hI : Icc a b ⊆ O)
    (ha : a < a') (hab : a' ≤ b') (hb : b' < b)
    {φ : ℝ → ℝ} {x : ℝ → M} (hφ : ContDiffOn ℝ ∞ φ O)
    (hx : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ x O) (hφδ : ∀ u ∈ O, |φ u| ≤ δ)
    (hxt : ∀ u ∈ O, h (x u) = t) (hbase : ∀ u ∈ O, γ u = Θ (φ u) (x u))
    (hmono : InjOn φ (Icc a b)) (hφ' : ∀ u ∈ Icc a b, deriv φ u ≠ 0)
    {P : Set M} (hP : IsClosed P)
    (hfeet : ∀ r ∈ Ico u₀ (u₀ + 1), r ∉ Icc a b → h (γ r) - t ∈ φ '' Ioo a b →
      Θ (t - h (γ r)) (γ r) ∈ P)
    {H : ℝ × ℝ → M} (hH : ContinuousOn H (Icc 0 1 ×ˢ Icc a b))
    (hHt : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b, h (H p) = t)
    (hHP : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b, H p ∉ P)
    (hH0 : ∀ u ∈ Icc a b, H (0, u) = x u)
    (hHfix : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc a b, u ∉ Ioo a' b' → H (s, u) = x u)
    (hH1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun u => H (1, u)) (Ioo a b)) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      (∀ u ∈ Icc a b, f (γ u) = Θ (φ u) (H (1, u))) ∧
      ∀ u ∈ Ico u₀ (u₀ + 1), u ∉ Icc a b → f (γ u) = γ u := by
  classical
  set c : ℝ × ℝ → ℝ × ℝ := fun p => (max 0 (min 1 (2 * p.1 - 1 / 2)), max a (min b p.2))
  have hab' : a ≤ b := by linarith
  have hcmem : ∀ p, c p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b := fun p =>
    ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
      le_max_left _ _, max_le hab' (min_le_left _ _)⟩
  have hc2 : ∀ p : ℝ × ℝ, p.2 ∈ Icc a b → (c p).2 = p.2 := fun p hp => by
    simp only [c, min_eq_right hp.2, max_eq_right hp.1]
  have hcc : Continuous c :=
    (continuous_clamp.comp ((continuous_const.mul continuous_fst).sub continuous_const)).prodMk
      (continuous_clamp.comp continuous_snd)
  have hcont : Continuous fun p => H (c p) := hH.comp_continuous hcc hcmem
  -- where the homotopy is smooth
  set V : Set (ℝ × ℝ) := univ ×ˢ (Ioo a a' ∪ Ioo b' b) ∪ Iio (1 / 4 : ℝ) ×ˢ Ioo a b ∪
    Ioi (3 / 4 : ℝ) ×ˢ Ioo a b
  have hVo : IsOpen V := ((isOpen_univ.prod (isOpen_Ioo.union isOpen_Ioo)).union
    (isOpen_Iio.prod isOpen_Ioo)).union (isOpen_Ioi.prod isOpen_Ioo)
  obtain ⟨a₁, ha₁⟩ := exists_between ha
  obtain ⟨a₂, ha₂⟩ := exists_between ha₁.2
  obtain ⟨b₁, hb₁⟩ := exists_between hb
  obtain ⟨b₂, hb₂⟩ := exists_between hb₁.1
  set C : Set (ℝ × ℝ) := univ ×ˢ (Icc a₁ a₂ ∪ Icc b₂ b₁) ∪
    (Iic (0 : ℝ) ∪ Ici 1) ×ˢ Icc a₁ b₁
  have hCc : IsClosed C := (isClosed_univ.prod (isClosed_Icc.union isClosed_Icc)).union
    ((isClosed_Iic.union isClosed_Ici).prod isClosed_Icc)
  have hCV : C ⊆ V := by
    rintro ⟨s, u⟩ (⟨-, hu⟩ | ⟨hs, hu⟩)
    · refine Or.inl (Or.inl ⟨mem_univ _, hu.imp (fun h => ?_) fun h => ?_⟩)
      · exact ⟨ha₁.1.trans_le h.1, h.2.trans_lt ha₂.2⟩
      · exact ⟨hb₂.1.trans_le h.1, h.2.trans_lt hb₁.2⟩
    · have hu' : u ∈ Ioo a b := ⟨ha₁.1.trans_le hu.1, hu.2.trans_lt hb₁.2⟩
      rcases hs with hs | hs
      · exact Or.inl (Or.inr ⟨lt_of_le_of_lt hs (by norm_num : (0 : ℝ) < 1 / 4), hu'⟩)
      · exact Or.inr ⟨lt_of_lt_of_le (by norm_num : (3 / 4 : ℝ) < 1) hs, hu'⟩
  have hside : ∀ p : ℝ × ℝ, p.2 ∈ Ioo a a' ∪ Ioo b' b → H (c p) = x p.2 := fun p hp => by
    have hu : p.2 ∈ Icc a b := hp.elim (fun h => ⟨h.1.le, by linarith [h.2]⟩)
      fun h => ⟨by linarith [h.1], h.2.le⟩
    rw [show c p = ((c p).1, p.2) from Prod.ext rfl (hc2 p hu)]
    exact hHfix _ (hcmem p).1 _ hu fun h => hp.elim (fun h' => (h.1.trans h'.2).false)
      fun h' => (h.2.trans h'.1).false
  have hlow : ∀ p : ℝ × ℝ, p.1 ≤ 1 / 4 → p.2 ∈ Icc a b → H (c p) = x p.2 := fun p hp hu => by
    rw [show c p = (0, p.2) from Prod.ext (max_eq_left ((min_le_right _ _).trans (by linarith)))
      (hc2 p hu)]
    exact hH0 _ hu
  have hhigh : ∀ p : ℝ × ℝ, 3 / 4 ≤ p.1 → p.2 ∈ Icc a b → H (c p) = H (1, p.2) := fun p hp hu => by
    rw [show c p = (1, p.2) from Prod.ext (by
      simp only [c]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]) (hc2 p hu)]
  have hxs : ∀ p : ℝ × ℝ, p.2 ∈ O → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun q => x q.2) p := fun p hp =>
    (hx.contMDiffAt (hO.mem_nhds hp)).comp p contDiffAt_snd.contMDiffAt
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun p => H (c p)) V := by
    rintro p ((⟨-, hu⟩ | ⟨hs, hu⟩) | ⟨hs, hu⟩) <;> refine ContMDiffAt.contMDiffWithinAt ?_
    · refine (hxs p (hI (hu.elim (fun h => ⟨h.1.le, by linarith [h.2]⟩)
        fun h => ⟨by linarith [h.1], h.2.le⟩))).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.continuousAt (x := p)).eventually
        ((isOpen_Ioo.union isOpen_Ioo).mem_nhds hu)] with q hq
      exact hside q hq
    · refine (hxs p (hI (Ioo_subset_Icc_self hu))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.prod isOpen_Ioo).mem_nhds (show p ∈ _ from ⟨hs, hu⟩)] with q hq
      exact hlow q (le_of_lt hq.1) (Ioo_subset_Icc_self hq.2)
    · refine ((hH1.contMDiffAt (isOpen_Ioo.mem_nhds hu)).comp p
        contDiffAt_snd.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioi.prod isOpen_Ioo).mem_nhds (show p ∈ _ from ⟨hs, hu⟩)] with q hq
      exact hhigh q (le_of_lt hq.1) (Ioo_subset_Icc_self hq.2)
  obtain ⟨G, hG, hGW, hGC⟩ := exists_contMDiff_level_approx hh hΘs hΘ hcont
    (fun p => hHt _ (hcmem p)) hP.isOpen_compl (fun p => hHP _ (hcmem p)) hCc hVo hCV hsm
  set X : ℝ → ℝ → M := fun s u => if u ∈ Ioo a₁ b₁ then G (s, u) else x u with hX
  have hXside : ∀ s u, u ∉ Ioo a₂ b₂ → X s u = x u := by
    intro s u hu
    simp only [hX]
    split_ifs with h₁
    · have hu' : u ∈ Icc a₁ a₂ ∪ Icc b₂ b₁ := by
        rcases le_or_gt u a₂ with h | h
        · exact Or.inl ⟨h₁.1.le, h⟩
        · exact Or.inr ⟨not_lt.1 fun h' => hu ⟨h, h'⟩, h₁.2.le⟩
      rw [hGC (show (s, u) ∈ C from Or.inl ⟨mem_univ _, hu'⟩)]
      refine hside (s, u) (hu'.imp (fun h => ⟨ha₁.1.trans_le h.1, h.2.trans_lt ha₂.2⟩)
        fun h => ⟨hb₂.1.trans_le h.1, h.2.trans_lt hb₁.2⟩)
    · rfl
  have hsub : Icc a₂ b₂ ⊆ Ioo a₁ b₁ := fun u hu =>
    ⟨ha₂.1.trans_le hu.1, hu.2.trans_lt hb₂.2⟩
  have hKab : Icc a₁ b₁ ⊆ Ioo a b := fun u hu => ⟨ha₁.1.trans_le hu.1, hu.2.trans_lt hb₁.2⟩
  have hXsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun p : ℝ × ℝ => X p.1 p.2) (univ ×ˢ O) := by
    rintro p ⟨-, hp⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases hu : p.2 ∈ Icc a₂ b₂
    · refine (hG p).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.continuousAt (x := p)).eventually
        (isOpen_Ioo.mem_nhds (hsub hu))] with q hq
      show (if q.2 ∈ Ioo a₁ b₁ then G (q.1, q.2) else x q.2) = G q
      rw [if_pos (show q.2 ∈ Ioo a₁ b₁ from hq)]
    · refine (hxs p hp).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.continuousAt (x := p)).eventually
        (isClosed_Icc.isOpen_compl.mem_nhds hu)] with q hq
      exact hXside _ _ fun h => hq (Ioo_subset_Icc_self h)
  have hfix : ∀ s, ∀ u ∈ O, u ∉ Icc a₁ b₁ → Θ (φ u) (X s u) = γ u := fun s u hu hu' => by
    rw [hXside s u fun h => hu' (Ioo_subset_Icc_self (hsub (Ioo_subset_Icc_self h))), hbase u hu]
  have h0 : ∀ u, u ∈ Icc a₁ b₁ → X 0 u = x u ∧ X 1 u = H (1, u) := fun u hu => by
    have hu' := Ioo_subset_Icc_self (hKab hu)
    by_cases h₁ : u ∈ Ioo a₁ b₁
    · simp only [hX, if_pos h₁]
      rw [hGC (show ((0 : ℝ), u) ∈ C from Or.inr ⟨Or.inl (le_refl (0 : ℝ)), hu⟩),
        hGC (show ((1 : ℝ), u) ∈ C from Or.inr ⟨Or.inr (le_refl (1 : ℝ)), hu⟩)]
      exact ⟨hlow (0, u) (by norm_num) hu', hhigh (1, u) (by norm_num) hu'⟩
    · simp only [hX, if_neg h₁, true_and]
      refine (hHfix 1 (right_mem_Icc.2 zero_le_one) u hu' fun h => h₁ ?_).symm
      exact ⟨(ha₂.1.trans ha₂.2).trans h.1, h.2.trans (hb₂.1.trans hb₂.2)⟩
  have havoid : ∀ s, ∀ u ∈ Icc a₁ b₁, X s u ∉ P := fun s u hu => by
    by_cases h₁ : u ∈ Ioo a₁ b₁
    · simp only [hX, if_pos h₁]
      exact (hGW (s, u)).2
    · simp only [hX, if_neg h₁]
      rw [← hH0 u (Ioo_subset_Icc_self (hKab hu))]
      exact hHP _ ⟨left_mem_Icc.2 zero_le_one, Ioo_subset_Icc_self (hKab hu)⟩
  have hXt : ∀ s, ∀ u ∈ O, h (X s u) = t := fun s u hu => by
    simp only [hX]
    split_ifs
    exacts [(hGW _).1, hxt u hu]
  have hwi : ∀ u ∈ O, ∀ v ∈ O, γ u = γ v → u = v := fun u hu v hv he => by
    obtain ⟨k, hk⟩ := hγi u v he
    exact eq_of_eq_add_int hk (by linarith [(hOw hu).1, (hOw hv).2])
      (by linarith [(hOw hu).2, (hOw hv).1])
  have hXinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ O, ∀ v ∈ O,
      φ u = φ v → X s u = X s v → u = v := by
    intro s _ u hu v hv he hx'
    -- two points of the family share height and foot
    have key : ∀ u ∈ Icc a₁ b₁, ∀ v ∈ O, φ u = φ v → X s u = X s v → u = v := by
      intro u hu v hv he hx'
      by_cases hvI : v ∈ Icc a b
      · exact hmono (Ioo_subset_Icc_self (hKab hu)) hvI he
      · refine absurd (hfeet v (Ioo_subset_Ico_self (hOw hv)) hvI ?_) ?_
        · rw [hbase v hv, hΘ.height_of_eq (hφδ v hv) (hxt v hv), add_sub_cancel_left]
          exact ⟨u, hKab hu, he⟩
        · rw [hbase v hv, hΘ.foot_carry (hφδ v hv) (hxt v hv),
            ← hXside s v fun h => hvI (Ioo_subset_Icc_self (hKab (Ioo_subset_Icc_self
              (hsub (Ioo_subset_Icc_self h))))), ← hx']
          exact havoid s u hu
    by_cases huK : u ∈ Icc a₁ b₁
    · exact key u huK v hv he hx'
    by_cases hvK : v ∈ Icc a₁ b₁
    · exact (key v hvK u hu he.symm hx'.symm).symm
    · refine hwi u hu v hv ?_
      rw [← hfix s u hu huK, ← hfix s v hv hvK, he, hx']
  have hXoff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc a₁ b₁, ∀ r ∈ Ico u₀ (u₀ + 1), r ∉ O →
      h (γ r) = t + φ u → Θ (t - h (γ r)) (γ r) ≠ X s u := by
    intro s _ u hu r hr hrO he hx'
    refine havoid s u hu (hx' ▸ hfeet r hr (fun h => hrO (hI h)) ⟨u, hKab hu, ?_⟩)
    rw [he]
    ring
  obtain ⟨f, hf, hfO, hfout⟩ := exists_isotopic_layered hh hΘs hΘ hγ hper hγi hγ' hO
    (isCompact_Icc (a := a₁) (b := b₁)) (fun u hu => hI (Ioo_subset_Icc_self (hKab hu))) hOw
    (φ := fun _ => φ) (x := X)
    (hφ.comp contDiff_snd.contDiffOn fun p hp => hp.2) hXsm (fun s _ => hφδ) hXt hfix
    (fun u hu => by
      by_cases hK : u ∈ Icc a₁ b₁
      · rw [(h0 u hK).1, hbase u hu]
      · exact hfix 0 u hu hK)
    hXinj hXoff
    fun s _ u hu => Or.inl (hφ' u (Ioo_subset_Icc_self (hKab hu)))
  refine ⟨f, hf, fun u hu => ?_, fun u hu hu' => ?_⟩
  · rw [hfO u (hI hu)]
    by_cases hK : u ∈ Icc a₁ b₁
    · rw [(h0 u hK).2]
    · rw [hfix 1 u (hI hu) hK, hbase u (hI hu),
        hHfix 1 (right_mem_Icc.2 zero_le_one) u hu fun h =>
          hK ⟨((ha₂.1.trans ha₂.2).trans h.1).le, (h.2.trans (hb₂.1.trans hb₂.2)).le⟩]
  · by_cases huO : u ∈ O
    · rw [hfO u huO, hfix 1 u huO fun h => hu' (Ioo_subset_Icc_self (hKab h))]
    · exact hfout u hu huO

/-- **A knot over an embedded loop goes into the level.** The foot runs monotonously through the
loop and no two points of the knot share height and place on the loop. -/
theorem exists_isotopic_into_level (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hΘs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (hΘ : IsBandFlow h Θ t δ) {φ ρ : ℝ → ℝ} {D : ℝ → M}
    (hD : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ D) (hDper : Periodic D 1)
    (hDi : ∀ s r, D s = D r → ∃ k : ℤ, r = s + k) (hD' : ∀ s, curveVelocity D s ≠ 0)
    (hDt : ∀ u, h (D u) = t) (hφ : ContDiff ℝ ∞ φ) (hφper : Periodic φ 1)
    (hφδ : ∀ u, |φ u| ≤ δ) (hρ : ContDiff ℝ ∞ ρ) (hρper : ∀ u, ρ (u + 1) = ρ u + 1)
    (hρmono : ∀ u, 0 ≤ deriv ρ u) (hsep : ∀ u v, φ u = φ v → ρ u = ρ v → u = v)
    (himm : ∀ u, deriv ρ u = 0 → deriv φ u ≠ 0)
    (hbase : ∀ u, γ u = Θ (φ u) (D (ρ u))) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      range (f ∘ γ) ⊆ h ⁻¹' {t} := by
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ0 : σ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  set φs : ℝ → ℝ → ℝ := fun s u => (1 - σ s) * φ u
  set ρs : ℝ → ℝ → ℝ := fun s u => (1 - σ s) * ρ u + σ s * u
  have hδs : ∀ s u, |φs s u| ≤ δ := fun s u => by
    rw [abs_mul, abs_of_nonneg (by linarith [(hσ s).2])]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hσ s).1])).trans (hφδ u)
  have hper1 : ∀ u (k : ℤ), ρ (u + k) = ρ u + k := fun u k => by
    have hp : Periodic (fun x => ρ x - x) 1 := fun x => by
      show ρ (x + 1) - (x + 1) = ρ x - x
      rw [hρper]
      ring
    have := hp.int_mul k u
    simp only [mul_one] at this
    linarith
  have hd : ∀ s u, HasDerivAt (ρs s) ((1 - σ s) * deriv ρ u + σ s) u := fun s u => by
    exact ((((hρ.differentiable (by simp)) u).hasDerivAt.const_mul (1 - σ s)).add
      ((hasDerivAt_id u).const_mul (σ s))).congr_deriv (by ring)
  have hsinj : ∀ s r r', Θ (φs s r) (D (ρs s r)) = Θ (φs s r') (D (ρs s r')) →
      ∃ k : ℤ, r' = r + k := by
    intro s r r' he
    obtain ⟨h1, h2⟩ := hΘ.carry_injective (hδs s r) (hδs s r') (hDt _) (hDt _) he
    obtain ⟨k, hk⟩ := hDi _ _ h2
    refine ⟨k, ?_⟩
    have h3 : ρs s r' = ρs s (r + k) := by
      rw [hk]
      simp only [ρs, hper1]
      ring
    rcases (hσ s).1.eq_or_lt with h0 | hpos
    · simp only [φs, ρs, ← h0, sub_zero, one_mul, zero_mul, add_zero] at h1 h3
      refine hsep _ _ ?_ h3
      rw [show φ (r + k) = φ r by simpa using hφper.int_mul k r]
      exact h1.symm
    · exact (strictMono_of_deriv_pos fun v => by
        rw [(hd s v).deriv]
        nlinarith [hρmono v, (hσ s).2]).injective h3
  have hsimm : ∀ s u, curveVelocity (fun v => Θ (φs s v) (D (ρs s v))) u ≠ 0 := by
    intro s u
    refine hΘ.curveVelocity_ne_zero hh hΘs (φ := φs s) (x := fun v => D (ρs s v))
      (contDiff_const.mul hφ).contDiffAt ((hD.comp
        ((contDiff_const.mul hρ).add (contDiff_const.mul contDiff_id)).contMDiff).contMDiffAt)
      (Eventually.of_forall fun v => ⟨hδs s v, hDt _⟩) ?_
    by_cases h0 : (1 - σ s) * deriv ρ u + σ s = 0
    · have hσ' : σ s = 0 := by nlinarith [hρmono u, (hσ s).1, (hσ s).2]
      simp only [hσ', sub_zero, one_mul, add_zero] at h0
      exact Or.inl (by simpa [φs, hσ'] using himm u h0)
    · refine Or.inr ?_
      rw [curveVelocity_comp (hD.mdifferentiableAt (by simp)) (hd s u),
        show (1 - σ s) * deriv ρ u + σ s = ((1 - σ s) * deriv ρ u + σ s) • (1 : ℝ) by simp]
      exact ne_of_eq_of_ne (map_smul _ _ _) (smul_ne_zero h0 (hD' _))
  obtain ⟨f, hf, hfR⟩ := exists_isotopic_of_movingKnot
    (R := fun s u => Θ (φs s u) (D (ρs s u)))
    (hΘs.comp ((((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      (hφ.comp contDiff_snd)).contMDiff).prodMk (hD.comp
        (((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
          (hρ.comp contDiff_snd)).add
          ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_snd)).contMDiff)))
    (fun s u => by
      simp only [φs, ρs, hφper u, hρper u]
      rw [show (1 - σ s) * (ρ u + 1) + σ s * (u + 1) = (1 - σ s) * ρ u + σ s * u + 1 by ring,
        hDper])
    (fun s _ => hsinj s) fun s _ => hsimm s
  refine ⟨f, hf, range_subset_iff.2 fun u => ?_⟩
  have h1 : γ u = Θ (φs 0 u) (D (ρs 0 u)) := by simp [φs, ρs, hσ0, hbase u]
  rw [mem_preimage, mem_singleton_iff, comp_apply, h1, hfR]
  simp [φs, ρs, hσ1, hΘ.map_zero, hDt]

end Manifold3.SeifertIsotopy.Thin
