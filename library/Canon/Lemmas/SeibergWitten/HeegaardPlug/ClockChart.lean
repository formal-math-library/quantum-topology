/-
The clocks of a disc lie in coordinates along its surface.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameCoordinates
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxCoordinates
import Canon.Lemmas.FloerAnalysis.GenericCurves.OnePoint
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndPage
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaneAxis

/-!
# Coordinates along the sheets of a disc

Between the pages the surface of a holomorphic disc consists of its sheets, and the complex time
and a coordinate of the pages are holomorphic coordinates.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_isAxisChart`
-/

open Complex EmbeddedContact Filter FloerAnalysis.GenericCurves HeegaardFloer Manifold Metric Set
open SeibergWitten.LargeField SeibergWitten.MovingPath SeibergWitten.VortexSurface
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}

namespace AlignedField.IsGuided

/-- Between the pages the surface of a disc consists of the points of the disc. -/
theorem discMap_mem_surface_iff (h : N.IsGuided K κ ℓ η q G ξ V) (hμ : 0 < μ) (hd : 0 ≤ d)
    (hB : H.radius 0 < B) (hε : ε ∈ Ioo 0 (1 / 2))
    (hA : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) {ζ : ℂ}
    (hζ : ζ.re ∈ Ioo ε (1 - ε)) {p : S} (hp : p ≠ c.symm 0) :
    discMap F.height F.page (ζ, p) ∈ N.surface q ξ ↔ p ∈ points (narrowDisc ε μ q ζ) := by
  have hs {ζ : ℂ} (hζ : ζ.re ∈ Icc ε (1 - ε)) {p : S} (hp : p ≠ c.symm 0) :
      (p, 2 - ζ.re) ∈ F.page.source := PlugField.mem_page_source_of_mem_Ioo hp
    ⟨by linarith [hζ.2, hε.1], by linarith [hζ.1, hε.1]⟩
  have h1 : F.page (p, 2 - ζ.re) ∉ A := hA _ (hs (Ioo_subset_Icc_self hζ) hp)
    ⟨by linarith [hζ.2], by linarith [hζ.1]⟩
  refine ⟨?_, fun h2 => .inl (.inl ⟨ζ, Ioo_subset_Icc_self hζ, p, h2, hp, rfl⟩)⟩
  rintro ((⟨ζ', hζ', p', hp', hpc, h2⟩ | ⟨j, t, ht, h2⟩) | ⟨j, r, hr, h2⟩)
  · have h3 := F.page.injOn (hs hζ' hpc) (hs (Ioo_subset_Icc_self hζ) hp) (congrArg Prod.snd h2)
    obtain rfl : p' = p := congrArg Prod.fst h3
    have h4 : 2 - ζ'.re = 2 - ζ.re := congrArg Prod.snd h3
    have h5 : ζ'.im - F.height p' = ζ.im - F.height p' := congrArg Prod.fst h2
    rwa [Complex.ext (by linarith : ζ'.re = ζ.re) (by linarith : ζ'.im = ζ.im)] at hp'
  · change N.line j (ξ j (_, t), t) = F.page (p, 2 - ζ.re) at h2
    obtain h3 | h3 := eq_or_lt_of_le ht.1
    · obtain ⟨h4, h5⟩ := h.abs_im_edge_lt hμ hd j (discMap F.height F.page (ζ, p)).1
      have h6 : (0 : ℝ) ∈ Ioo (-δ) (μ / 16) := ⟨by linarith, by positivity⟩
      rw [← h3, N.line_eq_page j _ 0 h5 h6] at h2
      have h7 := congrArg Prod.snd (F.page.injOn (N.page_mem j _ 0 h5 h6)
        (hs (Ioo_subset_Icc_self hζ) hp) h2)
      obtain h8 | h8 := zeroSign_eq j <;> simp only [h8] at h7 <;> linarith [hζ.1, hζ.2]
    · exact absurd (h2 ▸ N.line_mem j _ (h.curve_mem j hμ _ ht).2 h3) h1
  · change N.handle j (spacePoint (r, 0)) = F.page (p, 2 - ζ.re) at h2
    exact absurd (h2 ▸ N.handle_subset j ((N.handle j).map_source (N.axis_mem_source j
      (by rw [abs_of_nonneg hr.1]; exact hr.2.trans_lt hB)))) h1

/-- **Coordinates along a sheet of a disc** between the pages. The constant `K` and the coordinates
are the same for all moving fields and surfaces that agree there with those of the disc. -/
theorem exists_isAxisChart [RiemannSurface S] [Nonempty S] (h : N.IsGuided K κ ℓ η q G ξ V)
    (hμ : 0 < μ) (hd : 0 ≤ d) (hB : H.radius 0 < B) (hε : ε ∈ Ioo 0 (1 / 2))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page x ∉ A ∧ F.toExactField.IsProductAt F.height F.page x)
    (hq : ∀ ζ ∈ verticalStrip 0 1, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω q ζ)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c' : ℂ} {r : ℝ}
    (hc : closedBall c' r ⊆ φ.target)
    (hcc : Disjoint (φ.symm '' closedBall c' r) (c.symm '' closedBall 0 1)) {z : ℂ} {s : ℝ}
    (hs : 0 < s) (hz : ∀ ζ ∈ closedBall z (2 * s), ζ.re ∈ Ioo 0 1 ∧ q ζ ∈ onePoint φ c' r g ∧
      ‖coordinate φ c' r (q ζ)‖ < r / 8)
    (hμz : ∀ ζ ∈ closedBall z (2 * s),
      (1 - 2 * ε + 2 * μ) * ζ.re + (ε - μ) ∈ Ioo ε (1 - ε)) :
    ∃ (K : ℝ) (Ψ : ℂ × ℂ → ℝ × M) (D : Set M), IsCompact D ∧
      (∀ y ∈ D, ∃ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) ∧ x.1 ∉ c.symm '' closedBall 0 1 ∧
        F.page x = y) ∧ MapsTo Ψ (ball 0 2) (univ ×ˢ D) ∧
      (∀ ζ ∈ ball z s, ∀ w ∈ ball c' (r / 8), ((1 - 2 * ε + 2 * μ) * ζ.im,
        F.page (φ.symm w, 2 - ((1 - 2 * ε + 2 * μ) * ζ.re + (ε - μ)))) ∈ Ψ '' ball 0 1) ∧
      ∀ {v : ℝ → M → Fin 3 → ℝ} {Z : Set (ℝ × M)}, (∀ t, ∀ y ∈ D, v t y = F.field y) →
        (∀ p : ℝ × M, p.2 ∈ D → (p ∈ Z ↔ p ∈ N.surface q ξ)) →
        IsAxisChart N.isFrame v K Z Ψ fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
  have hA (x) (hx : x ∈ F.page.source) (hx2 : x.2 ∈ Ioo (1 + ε) (2 - ε)) := (hF x hx hx2).1
  set l : ℝ := 1 - 2 * ε + 2 * μ
  have hl : 0 < l := by
    change 0 < 1 - 2 * ε + 2 * μ
    linarith [hε.2]
  have hr : 0 < r := by
    have h1 := (norm_nonneg _).trans_lt (hz z (mem_closedBall_self (by positivity))).2.2
    linarith
  have hl0 : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hr0 : (r / 4 : ℂ) ≠ 0 := div_ne_zero (ofReal_ne_zero.2 hr.ne') (by norm_num)
  -- the pages as coordinates
  let U : Set (S × ℝ) := F.page.source ∩ {x | x.2 ∈ Ioo (1 + ε) (2 - ε)}
  have hU : IsOpen U := F.page.open_source.inter (isOpen_Ioo.preimage continuous_snd)
  let W : Set (ℂ × ℂ) := {x | x.2 ∈ φ.target ∧ (φ.symm x.2, 2 - x.1.re) ∈ U}
  have hW : IsOpen W := by
    refine isOpen_iff_eventually.2 fun x hx => ?_
    have h1 : ContinuousAt (fun x : ℂ × ℂ => (φ.symm x.2, 2 - x.1.re)) x :=
      ((φ.continuousAt_symm hx.1).comp continuousAt_snd).prodMk
        (by fun_prop : ContinuousAt (fun x : ℂ × ℂ => 2 - x.1.re) x)
    exact (continuousAt_snd.eventually (φ.open_target.mem_nhds hx.1)).and
      (h1.eventually (hU.mem_nhds hx.2))
  have hΦ : IsBox (leftMul F.isFrame F.field) W (fun x => discMap F.height F.page (x.1, φ.symm x.2))
      fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ) :=
    F.isBox_discMap F.isSmoothChart_page inter_subset_left (fun x hx => (hF x hx.1 hx.2).2)
      (fun x hx => (h.field_eq_page hB hA hx.1 hx.2).self_of_nhds.2.1) hφ
  have hΦN : IsBox (leftMul N.isFrame F.field) W
      (fun x => discMap F.height F.page (x.1, φ.symm x.2))
      fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
    refine ⟨hΦ.contMDiffOn, hΦ.injOn, hΦ.injective_boxDeriv, hΦ.contDiffOn, fun x hx u =>
      (hΦ.boxDeriv_apply x hx u).trans
        (DFunLike.congr_fun (Flat.leftMul_congr (fun k => ?_) rfl) _)⟩
    exact ((h.field_eq_page hB hA hx.2.1 hx.2.2).self_of_nhds.2.2 k).symm
  -- the sheet
  let f (ζ : ℂ) : ℂ := c' + coordinate φ c' r (q ζ)
  obtain ⟨h1, h2, -⟩ := onePoint_props (d := g) hφ hc
  let O : Set ℂ := {ζ | ζ ∈ verticalStrip 0 1 ∧ q ζ ∈ onePoint φ c' r g} ∩
    {ζ | l * ζ.re + (ε - μ) ∈ Ioo ε (1 - ε)}
  have hO : IsOpen O := by
    refine isOpen_iff_eventually.2 fun ζ hζ => ?_
    exact inter_mem (inter_mem ((isOpen_Ioo.preimage continuous_re).mem_nhds hζ.1.1)
      ((hq ζ hζ.1.1).continuousAt.preimage_mem_nhds (h1.mem_nhds hζ.1.2)))
        ((isOpen_Ioo.preimage (by fun_prop : Continuous fun ζ : ℂ => l * ζ.re + (ε - μ))).mem_nhds
          hζ.2)
  have hf {ζ : ℂ} (hζ : ζ ∈ O) : ContDiffAt ℂ ω f ζ :=
    contDiffAt_const.add ((h2.contMDiffAt (h1.mem_nhds hζ.1.2)).comp ζ (hq ζ hζ.1.1)).contDiffAt
  let V' : Set (ℂ × ℂ) := {p | z + s * p.1 ∈ O ∧ f (z + s * p.1) + r / 4 * p.2 ∈ ball c' r}
  let Θ (p : ℂ × ℂ) : ℂ × ℂ :=
    (l * (z + s * p.1) + (ε - μ : ℝ), f (z + s * p.1) + r / 4 * p.2)
  have hΘ {p : ℂ × ℂ} (hp : p ∈ V') : ContDiffAt ℂ ω (fun p => f (z + s * p.1) + r / 4 * p.2) p :=
    ((hf hp.1).comp p (by fun_prop : ContDiffAt ℂ ω (fun p : ℂ × ℂ => z + s * p.1) p)).add
      (by fun_prop)
  have hV' : IsOpen V' := by
    refine isOpen_iff_eventually.2 fun p hp => ?_
    exact inter_mem ((hO.preimage (by fun_prop : Continuous fun p : ℂ × ℂ =>
      z + s * p.1)).mem_nhds hp.1)
        ((hΘ hp).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hp.2))
  have hzs {p : ℂ × ℂ} (hp : p ∈ closedBall (0 : ℂ × ℂ) 2) :
      z + s * p.1 ∈ closedBall z (2 * s) := by
    have h3 := (norm_fst_le p).trans (mem_closedBall_zero_iff.1 hp)
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, norm_real,
      Real.norm_of_nonneg hs.le]
    nlinarith
  have hball : closedBall (0 : ℂ × ℂ) 2 ⊆ V' := fun p hp => by
    obtain ⟨h3, h4, h5⟩ := hz _ (hzs hp)
    refine ⟨⟨⟨h3, h4⟩, hμz _ (hzs hp)⟩, ?_⟩
    have h6 := (norm_snd_le p).trans (mem_closedBall_zero_iff.1 hp)
    rw [mem_ball_iff_norm, add_assoc, add_sub_cancel_left]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, show (r / 4 : ℂ) = ((r / 4 : ℝ) : ℂ) by push_cast; ring, norm_real,
      Real.norm_of_nonneg (by positivity)]
    nlinarith
  have hd' {p : ℂ × ℂ} (hp : p ∈ V') : ∃ a : ℂ, HasFDerivAt Θ
      (((l * s : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
        (a • ContinuousLinearMap.fst ℂ ℂ ℂ + (r / 4 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)) p := by
    have h3 : HasFDerivAt (fun p : ℂ × ℂ => z + s * p.1)
        ((s : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ) p :=
      (hasFDerivAt_fst.const_mul (s : ℂ)).const_add z
    have h4 := ((hf hp.1).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt p h3
    refine ⟨deriv f (z + s * p.1) * s, ?_⟩
    have h5 : HasFDerivAt Θ _ p := ((h3.const_mul (l : ℂ)).add_const ((ε - μ : ℝ) : ℂ)).prodMk
      (h4.add (hasFDerivAt_snd.const_mul (r / 4 : ℂ)))
    exact h5.congr_fderiv (by ext <;> simp)
  have hVc {p : ℂ × ℂ} (hp : p ∈ V') : φ.symm (Θ p).2 ∉ c.symm '' closedBall 0 1 :=
    disjoint_left.1 hcc ⟨_, ball_subset_closedBall hp.2, rfl⟩
  have hVW : MapsTo Θ V' W := fun p hp => by
    have h3 : (Θ p).1.re = l * (z + s * p.1).re + (ε - μ) := by simp [Θ]
    have h4 : 2 - (Θ p).1.re ∈ Ioo (1 + ε) (2 - ε) := by
      obtain ⟨h5, h6⟩ := hp.1.2
      rw [h3]
      constructor <;> linarith
    exact ⟨hc (ball_subset_closedBall hp.2), PlugField.mem_page_source_of_mem_Ioo
      (fun h => hVc hp ⟨0, by simp, h.symm⟩)
      ⟨by linarith [h4.1, hε.1], by linarith [h4.2, hε.1]⟩, h4⟩
  have hΨ : IsBox (leftMul N.isFrame F.field) V'
      ((fun x => discMap F.height F.page (x.1, φ.symm x.2)) ∘ Θ)
      fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
    refine hΦN.comp hW hV' (fun p hp => ?_) (fun p hp p' hp' hpp => ?_) hVW (fun p hp => ?_)
      contDiffOn_const fun p hp u => ?_
    · have h3 : ContDiffAt ℂ ω (fun p : ℂ × ℂ => l * (z + s * p.1) + ((ε - μ : ℝ) : ℂ)) p := by
        fun_prop
      exact (((h3.prodMk (hΘ hp)).restrict_scalars ℝ).of_le le_top).contDiffWithinAt
    · obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hpp
      have h5 : p.1 = p'.1 :=
        mul_left_cancel₀ hs0 (add_left_cancel (mul_left_cancel₀ hl0 (add_right_cancel h3)))
      have h6 : f (z + s * p.1) + r / 4 * p.2 = f (z + s * p'.1) + r / 4 * p'.2 := h4
      rw [h5] at h6
      exact Prod.ext h5 (mul_left_cancel₀ hr0 (add_left_cancel h6))
    · obtain ⟨a, h3⟩ := hd' hp
      rw [(h3.restrictScalars ℝ).fderiv]
      intro u v huv
      obtain ⟨h4, h5⟩ := Prod.ext_iff.1 huv
      have h6 : u.1 = v.1 := mul_left_cancel₀ (mul_ne_zero hl0 hs0) h4
      have h7 : a * u.1 + r / 4 * u.2 = a * v.1 + r / 4 * v.2 := h5
      rw [h6] at h7
      exact Prod.ext h6 (mul_left_cancel₀ hr0 (add_left_cancel h7))
    · obtain ⟨a, h3⟩ := hd' hp
      rw [(h3.restrictScalars ℝ).fderiv]
      exact map_smul (((l * s : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
        (a • ContinuousLinearMap.fst ℂ ℂ ℂ + (r / 4 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)) I u
  obtain ⟨K', hK'⟩ := exists_isFieldChart_of_isBox hΨ hV' (isCompact_closedBall 0 2)
    ball_subset_closedBall hball
  set Ψ : ℂ × ℂ → ℝ × M := (fun x => discMap F.height F.page (x.1, φ.symm x.2)) ∘ Θ
  have hD {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ × ℂ) 2) :
      (Ψ p).2 ∈ (fun p => (Ψ p).2) '' closedBall 0 2 := ⟨p, ball_subset_closedBall hp, rfl⟩
  have hK0 : 0 ≤ K' := (norm_nonneg _).trans
    (hK'.norm_iteratedFDeriv_le 0 (mem_ball_self two_pos) 0 (by simp))
  refine ⟨K', Ψ, (fun p => (Ψ p).2) '' closedBall 0 2,
    (isCompact_closedBall 0 2).image_of_continuousOn
      (continuous_snd.comp_continuousOn (hΨ.contMDiffOn.continuousOn.mono hball)), ?_,
    fun p hp => ⟨trivial, hD hp⟩, fun ζ hζ w hw => ?_, fun {v Z} hv hZ => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨-, h3, h4⟩ := hVW (hball hp)
    exact ⟨_, h3, h4, hVc (hball hp), rfl⟩
  · have h3 := hz ζ (ball_subset_closedBall (ball_subset_ball (by linarith) hζ))
    have h4 : z + s * ((ζ - z) / s) = ζ := by rw [mul_div_cancel₀ _ hs0, add_sub_cancel]
    have h5 : Θ ((ζ - z) / s, (w - f ζ) / (r / 4)) = (l * ζ + (ε - μ : ℝ), w) := by
      simp only [Θ, h4, mul_div_cancel₀ _ hr0, add_sub_cancel]
    have h6 : ‖w - f ζ‖ < r / 4 := by
      rw [show w - f ζ = w - c' - coordinate φ c' r (q ζ) by simp only [f]; ring]
      linarith [norm_sub_le (w - c') (coordinate φ c' r (q ζ)), mem_ball_iff_norm.1 hw, h3.2.2]
    have h7 : w ∈ closedBall c' r := mem_closedBall.2 (by linarith [mem_ball.1 hw])
    refine ⟨((ζ - z) / s, (w - f ζ) / (r / 4)), ?_, ?_⟩
    · rw [mem_ball_zero_iff, Prod.norm_mk, max_lt_iff, norm_div, norm_div, norm_real,
        Real.norm_of_nonneg hs.le, div_lt_one hs, ← mem_ball_iff_norm]
      refine ⟨hζ, ?_⟩
      rwa [show (r / 4 : ℂ) = ((r / 4 : ℝ) : ℂ) by push_cast; ring, norm_real,
        Real.norm_of_nonneg (by positivity), div_lt_one (by positivity)]
    · change discMap F.height F.page ((Θ _).1, φ.symm (Θ _).2) = _
      rw [h5, discMap, F.height_eq_zero _ (disjoint_left.1 hcc ⟨w, h7, rfl⟩)]
      simp
  · refine ⟨⟨hK'.contMDiffOn, hK'.injOn, hK'.contDiffOn, hK'.isNearlyStandard, fun p hp x => ?_,
      hK'.norm_le, hK'.norm_iteratedFDeriv_le⟩, fun _ _ _ => rfl, fun p hp => ?_, fun p hp => ?_⟩
    · rw [hK'.boxQuaternion_apply p hp, hv _ _ (hD hp)]
    · rw [iteratedFDeriv_const_of_ne two_ne_zero]
      simpa using hK0
    · have h3 := hball (ball_subset_closedBall hp)
      have h4 : narrowDisc ε μ q (Θ p).1 = q (z + s * p.1) := by
        rw [narrowDisc, add_sub_cancel_right, mul_div_cancel_left₀ _ hl0]
      have h5 : (Θ p).1.re ∈ Ioo ε (1 - ε) := by
        rw [show (Θ p).1.re = l * (z + s * p.1).re + (ε - μ) by simp [Θ]]
        exact h3.1.2
      have h6 : φ.symm (Θ p).2 ≠ c.symm 0 := fun h => hVc h3 ⟨0, by simp, h.symm⟩
      rw [hZ _ (hD hp)]
      refine (h.discMap_mem_surface_iff hμ hd hB hε hA h5 h6).trans ?_
      rw [h4]
      have h7 := hc (ball_subset_closedBall h3.2)
      constructor
      · intro h8
        have h9 := coordinate_eq_of_mem h3.1.1.2 h8 (φ.map_target h7) (by
          rw [φ.right_inv h7]
          exact mem_ball_iff_norm.1 h3.2)
        rw [φ.right_inv h7] at h9
        have h10 : r / 4 * p.2 = 0 := by linear_combination -h9
        exact (mul_eq_zero.1 h10).resolve_left hr0
      · intro h8
        obtain ⟨t, h9, -⟩ := exists_points_eq_cons_coordinate h3.1.1.2 rfl
        have h10 : (Θ p).2 = c' + coordinate φ c' r (q (z + s * p.1)) := by simp [Θ, f, h8]
        rw [h10, h9]
        exact Multiset.mem_cons_self _ _

end AlignedField.IsGuided

end SeibergWitten.HeegaardPlug
