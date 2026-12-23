/-
The linearised equation along the surface of a disc near the short orbit.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DualSetting
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PunctureSheet
import Canon.Lemmas.SeibergWitten.VortexLine.Shrink
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFields
import Canon.Lemmas.SeibergWitten.VortexSurface.CylinderPart

/-!
# Punctures

Where a holomorphic disc contains the basepoint its surface runs to the short orbit. It is a graph
over this orbit there, and the orbit is nondegenerate. So the linearised equation and its adjoint
can be solved.

## Main results

* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_isSolvableOn_puncture`: near a puncture.
* `SeibergWitten.HeegaardPlug.exists_isSolvableOn_core`: along the short orbit.
-/

open Complex Filter HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L}

/-- **The short orbit** is nondegenerate. -/
theorem PlugField.isNondegenerate_short (hT : 1 < T) : F.short.IsNondegenerate := by
  intro w hw hp
  obtain ⟨k, hk⟩ := F.short_rotation
  let ν : ℝ := 2 * π * (1 / T + k)
  have h1 (t : ℝ) : HasDerivAt (fun t : ℝ => exp (-(t * ν * I)) * w t) 0 t := by
    have h2 : HasDerivAt (fun t : ℝ => exp (-(t * ν * I))) (exp (-(t * ν * I)) * -(1 * ν * I)) t :=
      ((((hasDerivAt_id t).ofReal_comp.mul_const (ν : ℂ)).mul_const I).neg).cexp
    refine (h2.mul (hw t)).congr_deriv ?_
    rw [flow, F.short_shear, hk]
    ring
  have h2 (t : ℝ) : exp (-(t * ν * I)) * w t = w 0 := by
    have h3 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
      (fun t => (h1 t).deriv) t 0
    simpa using h3
  have h3 (t : ℝ) : w t = exp (t * ν * I) * w 0 := by
    rw [← h2 t, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have h4 : exp (ν * I) * w 0 = w 0 := by
    have h5 := hp 0
    rw [F.short_period, zero_add, h3] at h5
    simpa using h5
  have h5 : exp (ν * I) ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
    have h6 : (ν : ℂ) = (n * (2 * π) : ℝ) := by
      refine mul_right_cancel₀ I_ne_zero (hn.trans ?_)
      push_cast
      ring
    have h7 : 1 / T = ((n - k : ℤ) : ℝ) := by
      refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
      have h8 : 2 * π * (1 / T + k) = n * (2 * π) := ofReal_inj.1 h6
      push_cast
      linarith
    have h8 : 0 < 1 / T := by positivity
    have h9 : 1 / T < 1 := (div_lt_one (by positivity)).2 hT
    rw [h7] at h8 h9
    norm_cast at h8 h9
    omega
  have h6 : w 0 = 0 := by
    by_contra h
    exact h5 (mul_right_cancel₀ h (h4.trans (one_mul _).symm))
  ext t
  rw [h3, h6, mul_zero, Pi.zero_apply]

/-- Nearby points of the pages have nearby coordinates. -/
theorem PlugField.eventually_mem_of_pageMap_eq (F : PlugField o ι a b c thin T L) (hT : 0 < T)
    {x : ℂ × S} (hx : (x.2, 2 - x.1.re) ∈ F.page.source) {O : Set (ℂ × S)} (hO : O ∈ 𝓝 x) :
    ∀ᶠ p in 𝓝 (F.pageMap x), ∀ y : ℂ × S, (y.2, 2 - y.1.re) ∈ F.page.source → F.pageMap y = p →
      y ∈ O := by
  let N (p : ℝ × M) : ℂ × S := let s := F.page.symm p.2; (⟨2 - s.2, p.1 + F.height s.1⟩, s.1)
  have hN (y : ℂ × S) (hy : (y.2, 2 - y.1.re) ∈ F.page.source) : N (F.pageMap y) = y := by
    have h1 : F.page.symm (F.page (y.2, 2 - y.1.re)) = (y.2, 2 - y.1.re) := F.page.left_inv hy
    simp only [N, pageMap, discMap]
    rw [h1]
    simp
  have hNc : ContinuousAt N (F.pageMap x) := by
    have h1 : ContinuousAt (fun p : ℝ × M => F.page.symm p.2) (F.pageMap x) :=
      ContinuousAt.comp (g := F.page.symm) (f := Prod.snd)
        (F.page.continuousAt_symm (F.page.map_source hx)) continuousAt_snd
    have h2 : F.page.symm (F.pageMap x).2 = (x.2, 2 - x.1.re) := F.page.left_inv hx
    have h3 : ContinuousAt (fun p : ℝ × M => F.height (F.page.symm p.2).1) (F.pageMap x) := by
      refine ContinuousAt.comp (g := F.height) (f := fun p : ℝ × M => (F.page.symm p.2).1) ?_ h1.fst
      rw [h2]
      exact F.continuousAt_height hT (F.page_source ▸ hx).1
    exact (equivRealProdCLM.symm.continuous.continuousAt.comp
      ((continuousAt_const.sub h1.snd).prodMk (continuousAt_fst.add h3))).prodMk h1.fst
  filter_upwards [hNc.eventually_mem (by rwa [hN x hx])] with p hp y hy hyp
  rwa [← hN y hy, hyp]

section Solvable

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **The short orbit**: if it belongs to the curve, the linearised equation and its adjoint can be
solved along it, at a distance from the ends of the region. -/
theorem exists_isSolvableOn_core (F : PlugField o ι a b c thin T L) {m : ℕ}
    (G : Fin m → ℂ × ℂ → ℂ × S) (f : Fin m → ℂ → ℂ) (hT : 1 < T) {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ K' L' : ℝ, ∀ {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
      {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ a₀ a₁ b₁ t : ℝ}
      {q : ℂ → SymmetricProductSpace S g} {X : Fin g ⊕ Fin g → ℂ → ℂ}
      (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t) (J : Set ℝ), IsOpen J → J.OrdConnected →
      (∀ s, ∀ t' ∈ J, (t', F.short (s, 0)) ∈ D.region ∧ D.σ t' (F.short (s, 0)) = 0) →
        D.IsInvertibleOn G f {p | Icc (p.1 - L') (p.1 + L') ⊆ J ∧ ∃ s, F.short (s, 0) = p.2}
          K' δ' := by
  obtain ⟨K', hK'⟩ := exists_isSolvablePart_of_graph (Y := M) (F.isNondegenerate_short hT)
  obtain ⟨L', -, hL'⟩ := hK' δ' hδ'
  refine ⟨K', L', fun {w d H P ν ε δ K κ ℓ a₀ a₁ b₁ t q X} D J hJ hJc hJσ => ?_⟩
  have hr : ‖(0 : ℂ)‖ < F.short.radius := norm_zero.trans_lt F.short.radius_pos
  have h := hL' (T := F.short.congr D.frame_eq) (a := fun _ => 0) D.isDiscSection.isCurveSetting rfl
    rfl rfl rfl hJ hJ hJc Subset.rfl contDiffOn_const (fun _ => rfl) (fun z hz => ⟨hr, by simp,
      D.region_subset (hJσ _ _ hz).1, (hJσ _ _ hz).2,
      D.direction_eq _ (hJσ _ _ hz).1 (hJσ _ _ hz).2 ⟨_, hr, rfl⟩⟩) D.isClosed_region
    D.region_subset fun z hz => (hJσ _ _ hz).1
  exact ⟨h.1, fun _ s hs => h.2 fun i => (hs i).isTestField.1.continuous⟩

variable [RiemannSurface S] [Nonempty S] {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ}

/-- **The punctures**: where the disc contains the basepoint, the linearised equation and its
adjoint can be solved near the short orbit, at a distance from the ends of the region. -/
theorem IsDiscPlan.exists_isSolvableOn_puncture {m : ℕ} (G : Fin m → ℂ × ℂ → ℂ × S)
    (f : Fin m → ℂ → ℂ) (hD : IsPlugDiagram a b c T)
    (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ verticalStrip 0 1)
    (h0 : c.symm 0 ∈ points (q ζ₀)) {δ' : ℝ} (hδ' : 0 < δ') : ∃ K' L' t : ℝ, 0 < t ∧
      ∃ O ∈ 𝓝 (ζ₀, c.symm 0), ∀ (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t) (J : Set ℝ),
        IsOpen J → J.OrdConnected → (∀ p ∈ D.surface, p.2 ∈ F.short.image F.short.radius →
          p.1 ∈ J → p ∈ D.region) → D.IsInvertibleOn G f {p | Icc (p.1 - L') (p.1 + L') ⊆ J ∧
            ∃ x ∈ O, x.2 ∈ points (q x.1) ∧ x.2 ≠ c.symm 0 ∧
              F.pageMap (narrowPoint ε D.μ x) = p} K' δ' := by
  have hT := hD.lt
  obtain ⟨K', hK'⟩ := exists_isSolvablePart_of_graph (Y := M)
    (F.isNondegenerate_short (by linarith))
  obtain ⟨L', hL'0, hL'⟩ := hK' δ' hδ'
  have hζ₀' : 0 < ζ₀.re ∧ ζ₀.re < 1 := hζ₀
  obtain ⟨η, hη, hηζ⟩ : ∃ η : ℝ, 0 < η ∧ ζ₀.re ∈ Ioo η (1 - η) :=
    ⟨min ζ₀.re (1 - ζ₀.re) / 2, half_pos (lt_min hζ₀'.1 (sub_pos.2 hζ₀'.2)),
      by linarith [min_le_left ζ₀.re (1 - ζ₀.re)], by linarith [min_le_right ζ₀.re (1 - ζ₀.re)]⟩
  have hW : IsOpen (re ⁻¹' Ioo η (1 - η)) := isOpen_Ioo.preimage continuous_re
  obtain ⟨S₀, μ₀, hμ₀, hsheet⟩ := F.exists_shortSheet hD h.mem_Ioc hζ₀ (h.contMDiffAt ζ₀ hζ₀)
    (h.isCleanAt ζ₀ hζ₀) h0 (hW.mem_nhds hηζ)
  obtain ⟨O, hO, hζO, hsheet⟩ := hsheet (S₀ + L') (by linarith)
  refine ⟨K', L', min μ₀ (η / 2), by positivity, O ∩ (re ⁻¹' Ioo η (1 - η)) ×ˢ univ,
    (hO.inter (hW.prod isOpen_univ)).mem_nhds ⟨hζO, hηζ, mem_univ _⟩, fun D J hJ hJc hJs => ?_⟩
  obtain ⟨a', ha', hap, ha1, ha2⟩ := hsheet D.μ ⟨D.pos, D.le.trans (min_le_left _ _)⟩
  have hμη : D.μ ≤ η / 2 := D.le.trans (min_le_right _ _)
  have hε := h.mem_Ioc
  have hk : ((1 - 2 * ε + 2 * D.μ : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (by linarith [hε.2, D.pos] : (0 : ℝ) < 1 - 2 * ε + 2 * D.μ).ne'
  have hre (x : ℂ × S) : (narrowPoint ε D.μ x).1.re = ε - D.μ + (1 - 2 * ε + 2 * D.μ) * x.1.re := by
    simp [narrowPoint]
  -- the points of the sheet between the pages
  have hpage {x : ℂ × S} (hx : x.1.re ∈ Ioo η (1 - η)) :
      (narrowPoint ε D.μ x).1.re ∈ Icc ε (1 - ε) := by
    rw [hre]
    constructor <;> nlinarith [hx.1, hx.2, hε.1, hε.2, D.pos]
  have hsource {x : ℂ × S} (hx : x.1.re ∈ Ioo η (1 - η)) (hxc : x.2 ≠ c.symm 0) :
      (x.2, 2 - (narrowPoint ε D.μ x).1.re) ∈ F.page.source := by
    obtain ⟨h1, h2⟩ := hpage hx
    rw [F.page_source]
    exact ⟨hxc, ⟨by linarith [hε.1], by linarith [hε.1]⟩,
      fun h => absurd h (by linarith [hε.1]), fun h => absurd h (by linarith [hε.1])⟩
  have hsurface {x : ℂ × S} (hx : x.1.re ∈ Ioo η (1 - η)) (hxq : x.2 ∈ points (q x.1))
      (hxc : x.2 ≠ c.symm 0) : F.pageMap (narrowPoint ε D.μ x) ∈ D.surface := by
    refine .inl (.inl ⟨_, hpage hx, x.2, ?_, hxc, rfl⟩)
    rwa [narrowDisc, narrowPoint, add_sub_cancel_left, mul_div_cancel_left₀ _ hk]
  -- the sheet is a graph over the short orbit
  have hJ₁ : IsOpen (J ∩ Ioi S₀) := hJ.inter isOpen_Ioi
  have hregion {z : ℂ} (hz : z.re ∈ J ∩ Ioi S₀) : (z.re, F.short (z.im, a' z)) ∈ D.region ∧
      D.σ z.re (F.short (z.im, a' z)) = 0 := by
    obtain ⟨hr, -, x, hxW, hxq, hxc, hx⟩ := ha1 z hz.2
    have h1 := hx ▸ hsurface hxW hxq hxc
    have h2 := hJs _ h1 ⟨_, hr, rfl⟩ hz.1
    refine ⟨h2, (D.isDiscSection.eq_zero_iff _ (D.region_subset h2) ?_).2 h1⟩
    rw [← hx]
    exact (F.winding_page _ (hsource hxW hxc)).trans_ne (exp_ne_zero _)
  have hpart := hL' (T := F.short.congr D.frame_eq) (a := a') D.isDiscSection.isCurveSetting rfl rfl
    rfl rfl hJ₁ hJ₁ (hJc.inter ordConnected_Ioi) Subset.rfl (ha'.mono fun z hz => hz.2) hap
    (fun z hz => ⟨(ha1 z hz.2).1, (ha1 z hz.2).2.1, D.region_subset (hregion hz).1, (hregion hz).2,
      D.direction_eq _ (hregion hz).1 (hregion hz).2 ⟨_, (ha1 z hz.2).1, rfl⟩⟩) D.isClosed_region
    D.region_subset fun z hz => (hregion hz).1
  have hsub {p : ℝ × M} (hp : p ∈ {p : ℝ × M | Icc (p.1 - L') (p.1 + L') ⊆ J ∧
      ∃ x ∈ O ∩ (re ⁻¹' Ioo η (1 - η)) ×ˢ univ, x.2 ∈ points (q x.1) ∧ x.2 ≠ c.symm 0 ∧
        F.pageMap (narrowPoint ε D.μ x) = p}) :
      p ∈ {p : ℝ × M | Icc (p.1 - L') (p.1 + L') ⊆ J ∩ Ioi S₀ ∧
        ∃ s, F.short.congr D.frame_eq (s, a' ⟨p.1, s⟩) = p.2} := by
    obtain ⟨hpJ, x, hx, hxq, hxc, hxp⟩ := hp
    obtain ⟨z, hz, hzx⟩ := ha2 x hx.1 hxq hxc
    obtain rfl := hzx.symm.trans hxp
    exact ⟨fun t ht => ⟨hpJ ht, by simp only [mem_Ioi]; linarith [ht.1]⟩, z.im, rfl⟩
  refine (fun hE => ⟨⟨hE, fun Z hZ hZ' hZE => hpart.1.isSolvable Z hZ hZ' fun p hp hσ =>
    hsub (hZE p hp hσ)⟩, fun _ s hs => ⟨hE, fun Z hZ hZ' hZE => (hpart.2 fun i =>
      (hs i).isTestField.1.continuous).isDualSolvable Z hZ hZ' fun p hp hσ =>
        hsub (hZE p hp hσ)⟩⟩) fun p hp => ?_
  obtain ⟨-, x, hx, -, hxc, rfl⟩ := id hp
  let N (u : ℂ × S) : ℂ × S := ((u.1 - (ε - D.μ : ℝ)) / (1 - 2 * ε + 2 * D.μ : ℝ), u.2)
  have hN (y : ℂ × S) : N (narrowPoint ε D.μ y) = y :=
    Prod.ext (by simp only [N, narrowPoint, add_sub_cancel_left, mul_div_cancel_left₀ _ hk]) rfl
  have hNc : Continuous N :=
    ((continuous_fst.sub continuous_const).div_const _).prodMk continuous_snd
  have hNO : N ⁻¹' O ∈ 𝓝 (narrowPoint ε D.μ x) :=
    hNc.continuousAt.preimage_mem_nhds ((hN x).symm ▸ hO.mem_nhds hx.1)
  filter_upwards [hpart.1.eventually_mem _ (hsub hp), F.eventually_mem_of_pageMap_eq (by linarith)
    (hsource hx.2.1 hxc) hNO] with p' h1 h2 hσ
  obtain ⟨h3, s, h4⟩ := h1 hσ
  obtain ⟨-, -, y, hyW, hyq, hyc, hy⟩ := ha1 ⟨p'.1, s⟩
    (h3 ⟨by linarith, by linarith⟩ : p'.1 ∈ J ∩ Ioi S₀).2
  have hy' : F.pageMap (narrowPoint ε D.μ y) = p' := hy.trans (Prod.ext rfl h4)
  have h5 : N (narrowPoint ε D.μ y) ∈ O := h2 _ (hsource hyW hyc) hy'
  rw [hN] at h5
  exact ⟨fun t ht => (h3 ht).1, y, ⟨h5, hyW, mem_univ _⟩, hyq, hyc, hy'⟩

end Solvable

end SeibergWitten.HeegaardPlug
