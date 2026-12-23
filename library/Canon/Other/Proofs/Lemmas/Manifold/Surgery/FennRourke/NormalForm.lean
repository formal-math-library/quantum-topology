import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.FingerLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.FingerTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.HalfArc
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.SideParam
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HandleSlideLinking

/-!
# Band slides are exchanges of arcs in a tube

The two links of a band slide are, up to isotopies that forget directions, the two links of an
exchange in coordinates about the component that is slid over: the banded component is pushed
along the band into a finger, and the band sum is moved onto the tail of the finger, its mirror
image and the further arc.

## Main results

* `Canon.SpatialFramedLink.IsBandedAlong.exists_tailMotion`
* `Canon.SpatialFramedLink.IsBandSlide.exists_isTubeExchange`
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Canon

open UnknotTube (point horiz)

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The tail lies in the upper half of the square of the band. -/
lemma tailArc_mem_square {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 4) {y : ℝ}
    (h : y ∈ Icc tailFoot (13 / 2)) :
    |(tailArc d y).re| ≤ 2 ∧ (tailArc d y).im ∈ Icc (0 : ℝ) 2 := by
  obtain ⟨h1, h2⟩ := tailArc_re_mem hd hd' y
  refine ⟨abs_le.2 ⟨by linarith, h2⟩, ?_⟩
  rcases h.1.eq_or_lt with rfl | h₁
  · rw [tailArc_tailFoot]; norm_num
  rcases h.2.eq_or_lt with rfl | h₂
  · rw [tailArc_top]; norm_num
  · exact Ioo_subset_Icc_self (tailArc_im_mem ⟨h₁, h₂⟩)

/-- Strictly between the feet the further arc turns less than a twentieth. -/
lemma abs_arcTurn_lt_twentieth {y : ℝ} (h : |y| < tailFoot) : |arcTurn y| < 1 / 20 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  have hy : 2 * y ^ 2 ≤ 1 := by
    nlinarith [two_mul_sq_tailFoot_lt, sq_abs y, abs_nonneg y, tailFoot_pos]
  rw [arcTurn_eq_arctan hy, abs_lt, ← arcTurn_tailFoot,
    arcTurn_eq_arctan two_mul_sq_tailFoot_lt.le, ← neg_div, ← Real.arctan_neg]
  exact ⟨div_lt_div_of_pos_right (Real.arctan_strictMono h₁) (by positivity),
    div_lt_div_of_pos_right (Real.arctan_strictMono h₂) (by positivity)⟩

/-- A curve that on an interval runs in the plane of the band is tangent to it there. -/
lemma IsBandChart.exists_deriv_eq_of_mem_bandPlane {φ : E → E} (hφ : IsBandChart φ) {c : ℝ → E}
    (hc : ContDiff ℝ ∞ c) {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Icc a b, ∃ z : ℂ, c t = bandPlane φ z) {t : ℝ} (ht : t ∈ Icc a b) {z : ℂ}
    (hz : c t = bandPlane φ z) :
    ∃ v : ℂ, deriv c t = fderiv ℝ φ (point z 0) (point v 0) := by
  set f : ℝ → ℂ := fun s => horiz (invFun φ (c s))
  have hf : ∀ s ∈ Icc a b, c s = bandPlane φ (f s) := fun s hs => by
    obtain ⟨w, e⟩ := h s hs
    simp [f, e, bandPlane, leftInverse_invFun hφ.injective _]
  have hft : ContDiffAt ℝ ∞ f t := by
    have h1 : ContDiffAt ℝ ∞ (invFun φ) (c t) := by rw [hz]; exact hφ.contDiffAt_invFun _
    exact (UnknotTube.contDiff_horiz.contDiffAt).comp t (h1.comp t hc.contDiffAt)
  have hzf : f t = z := hφ.injective_bandPlane ((hf t ht).symm.trans hz)
  refine ⟨deriv f t, ?_⟩
  have h1 := hφ.hasDerivAt_bandPlane (hft.differentiableAt (by simp)).hasDerivAt
  rw [hzf] at h1
  exact (uniqueDiffOn_Icc hab t ht).eq_deriv _
    (hc.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
    (h1.hasDerivWithinAt.congr_of_mem hf ht)

namespace SpatialFramedLink

variable {A B : SpatialFramedLink} {e : Fin A.numComponents ≃ Fin B.numComponents}
  {i j : Fin A.numComponents} {ε : ℝ} {φ : E → E}

/-- A band sum is moved by an ambient isotopy onto the tail, its mirror image and the parts of the
two summands outside the cube, every point of which stays in place with its framing; in the band
the moved component is tangent to the plane and its framing points above it. -/
theorem IsBandedAlong.exists_tailMotion (h : A.IsBandedAlong B e i j ε φ) {d : ℝ} (hd : 0 < d)
    (hd' : d ≤ 1 / 4) :
    ∃ θ : AmbientIsotopy,
      (∀ k, k ≠ i → (B.stage θ 1).curve (e k) = A.curve k ∧
        (B.stage θ 1).framing (e k) = A.framing k) ∧
      (∀ t, (∃ z v, point z 0 ∈ bandSquare ∧ (B.stage θ 1).curve (e i) t = bandPlane φ z ∧
          deriv ((B.stage θ 1).curve (e i)) t = fderiv ℝ φ (point z 0) (point v 0) ∧
          IsRaised φ z ((B.stage θ 1).framing (e i) t)) ∨
        B.curve (e i) t ∉ φ '' bandCube ∧ (B.stage θ 1).curve (e i) t = B.curve (e i) t ∧
          (B.stage θ 1).framing (e i) t = B.framing (e i) t) ∧
      (∀ y ∈ Icc tailFoot (13 / 2), ∀ τ : ℝ, τ = 1 ∨ τ = -1 →
        bandPlane φ (flipHalf τ (tailArc d y)) ∈ range ((B.stage θ 1).curve (e i))) ∧
      ∀ p ∈ (range (A.curve i) ∪ range (A.pushOff j ε)) \ φ '' bandCube,
        p ∈ range ((B.stage θ 1).curve (e i)) := by
  have H := h.isBandSum
  obtain ⟨-, -, -, -, -, hsame, havoid, -, -, -, hout, hins, -, -, hv, -, -⟩ := h
  have hφ := H.chart
  set γ := B.curve (e i)
  obtain ⟨x, y, z, w, σ, hxy, hyz, hzw, hwx, hσ, hXim, hZim, hy, hz, hw, hx, htop, hbot⟩ :=
    H.exists_arcs fun q hq hr => (hins ⟨hr, hq⟩).1
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  -- what must stay
  set R : Set E := (⋃ k ∈ {k | k ≠ i}, range (A.curve k)) ∪ range (A.curve i) ∪
    range (A.pushOff j ε)
  have hR : IsClosed R :=
    (((Set.toFinite _).isClosed_biUnion fun k _ => (A.isFramedLoop k).isClosed_range).union
      (A.isFramedLoop i).isClosed_range).union H.loop₂.isClosed_range
  have hRc : φ ⁻¹' R ∩ bandCube ⊆ {q | |q 0| = 1} := by
    rintro q ⟨(hq | hq) | hq, hc⟩
    · obtain ⟨k, hk, hq⟩ := mem_iUnion₂.1 hq
      exact absurd ⟨q, hc, rfl⟩ (disjoint_left.1 (havoid k hk) hq)
    · have : q ∈ φ ⁻¹' range (A.curve i) ∩ bandCube := ⟨hq, hc⟩
      rw [H.side₁] at this
      simp [this.1]
    · have : q ∈ φ ⁻¹' range (A.pushOff j ε) ∩ bandCube := ⟨hq, hc⟩
      rw [H.side₂] at this
      simp [this.1]
  have hcorner : ∀ a τ : ℝ, φ (bandSideEnd a (2 * τ)) = bandPlane φ (flipHalf τ ⟨a, 2⟩) :=
    fun a τ => by rw [bandSideEnd_eq_point, mul_comm]; rfl
  have hnegσ : -σ = 1 ∨ -σ = -1 :=
    hσ.symm.imp (fun e' => by rw [e']; norm_num) fun e' => by rw [e']
  have hlim : ∀ (p q : ℝ) (s₀ : ℝ), Tendsto (fun s => p + s * (q - p)) (𝓝 s₀)
      (𝓝 (p + s₀ * (q - p))) := fun p q s₀ =>
    ((continuous_const.add (continuous_id.mul continuous_const)).tendsto s₀ :)
  obtain ⟨θt, Tt, hθt, hrt, hTt, hfixt⟩ := hφ.exists_halfArcMotion H.loop.simple H.loop.smooth
    H.loop.deriv_ne_zero H.loop₁.simple H.loop₁.smooth H.loop₁.deriv_ne_zero H.side₁
    H.loop₂.simple H.loop₂.smooth H.loop₂.deriv_ne_zero H.side₂ hσ hyz.ne
    (by rw [abs_of_pos (sub_pos.2 hyz)]; linarith)
    (hy.trans (hcorner _ _)) (hz.trans (hcorner _ _))
    (fun t ht => by
      rw [uIcc_of_le hyz.le] at ht
      obtain ⟨q, hq, e', hpos⟩ := htop t ht
      refine ⟨horiz q, ?_, hq.1 0, hq.1 1, hpos⟩
      rw [bandPlane, point_horiz_of_eq_zero hq.2, e'])
    (by
      filter_upwards [((hlim y z 0).mono_left nhdsWithin_le_nhds).eventually
        (lt_mem_nhds (show x < y + 0 * (z - y) by linarith)), self_mem_nhdsWithin] with s h1 h2
      exact ((hXim ▸ mem_image_of_mem γ
        ⟨h1, by nlinarith [show s < 0 from h2]⟩ : γ _ ∈ range (A.curve i) \ φ '' bandSquare)).1)
    (by
      filter_upwards [((hlim y z 1).mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (show y + 1 * (z - y) < w by linarith)), self_mem_nhdsWithin] with s h1 h2
      exact ((hZim ▸ mem_image_of_mem γ ⟨by nlinarith [show 1 < s from h2], h1⟩ :
        γ _ ∈ range (A.pushOff j ε) \ φ '' bandSquare)).1)
    hR hRc hd hd'
  obtain ⟨θb, Tb, hθb, hrb, hTb, hfixb⟩ := hφ.exists_halfArcMotion H.loop.simple H.loop.smooth
    H.loop.deriv_ne_zero H.loop₁.simple H.loop₁.smooth H.loop₁.deriv_ne_zero H.side₁
    H.loop₂.simple H.loop₂.smooth H.loop₂.deriv_ne_zero H.side₂ hnegσ hwx.ne'
    (by rw [abs_of_neg (sub_neg.2 hwx)]; linarith)
    (by rw [show γ (x + 1) = γ x from H.loop.simple.periodic x, hx,
      show -2 * σ = 2 * -σ by ring, hcorner])
    (by rw [hw, show -2 * σ = 2 * -σ by ring, hcorner])
    (fun t ht => by
      rw [uIcc_of_ge hwx.le] at ht
      obtain ⟨q, hq, e', hneg⟩ := hbot t ht
      refine ⟨horiz q, ?_, hq.1 0, hq.1 1, ?_⟩
      · rw [bandPlane, point_horiz_of_eq_zero hq.2, e']
      · show 0 < -σ * q 1
        linarith)
    (by
      filter_upwards [((hlim (x + 1) w 0).mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (show x + 1 + 0 * (w - (x + 1)) < y + 1 by linarith)), self_mem_nhdsWithin]
        with s h1 h2
      rw [← show γ (x + 1 + s * (w - (x + 1)) - 1) = γ (x + 1 + s * (w - (x + 1))) from
        H.loop.simple.periodic.sub_eq _]
      exact ((hXim ▸ mem_image_of_mem γ ⟨by nlinarith [show s < 0 from h2], by linarith⟩ :
        γ _ ∈ range (A.curve i) \ φ '' bandSquare)).1)
    (by
      filter_upwards [((hlim (x + 1) w 1).mono_left nhdsWithin_le_nhds).eventually
        (lt_mem_nhds (show z < x + 1 + 1 * (w - (x + 1)) by linarith)), self_mem_nhdsWithin]
        with s h1 h2
      exact ((hZim ▸ mem_image_of_mem γ ⟨h1, by nlinarith [show 1 < s from h2]⟩ :
        γ _ ∈ range (A.pushOff j ε) \ φ '' bandSquare)).1)
    hR hRc hd hd'
  set θ : AmbientIsotopy := θt.trans θb
  have hθ : ∀ p, θ.toFun 1 p = θb.toFun 1 (θt.toFun 1 p) := fun p => rfl
  have hdθ : ∀ p, fderiv ℝ (θ.toFun 1) p =
      (fderiv ℝ (θb.toFun 1) (θt.toFun 1 p)).comp (fderiv ℝ (θt.toFun 1) p) := fun p =>
    (((θb.smooth_at 1).differentiable (by simp) _).hasFDerivAt.comp p
      ((θt.smooth_at 1).differentiable (by simp) p).hasFDerivAt).fderiv
  -- a point outside the cube stays with its vectors
  have hstay : ∀ p ∈ R \ φ '' bandCube,
      θ.toFun 1 p = p ∧ fderiv ℝ (θ.toFun 1) p = ContinuousLinearMap.id ℝ E := fun p hp => by
    obtain ⟨a1, a2⟩ := hfixt p (Or.inl hp)
    obtain ⟨b1, b2⟩ := hfixb p (Or.inl hp)
    exact ⟨by rw [hθ, a1, b1], by rw [hdθ, a1, a2, b2, ContinuousLinearMap.id_comp]⟩
  have hmove : ∀ ζ, θ.toFun 1 (bandPlane φ ζ) = bandPlane φ (Tb (Tt ζ)) := fun ζ => by
    rw [hθ, hθt, hθb]
  have hraise : ∀ ζ u, IsRaised φ ζ u →
      IsRaised φ (Tb (Tt ζ)) (fderiv ℝ (θ.toFun 1) (bandPlane φ ζ) u) := fun ζ u hu => by
    rw [hdθ, ContinuousLinearMap.comp_apply, hθt]
    exact hrb _ _ (hrt _ _ hu)
  set tails : ℝ → Set ℂ := fun τ => flipHalf τ '' (tailArc d '' Icc tailFoot (13 / 2))
  have hsq : ∀ τ, (τ = 1 ∨ τ = -1) → ∀ ζ ∈ tails τ,
      point ζ 0 ∈ bandSquare ∧ 0 ≤ τ * ζ.im := by
    rintro τ hτ _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    obtain ⟨h1, h2, h3⟩ := tailArc_mem_square hd hd' hu
    rcases hτ with rfl | rfl <;>
      exact ⟨point_mem_bandSquare.2 ⟨by simpa [flipHalf] using h1,
        by simpa [flipHalf, abs_le] using ⟨by linarith, h3⟩⟩, by simpa [flipHalf] using h2⟩
  -- on the arcs of the two halves
  have hkey : ∀ t ∈ Icc y z ∪ Icc w (x + 1), ∃ ζ, point ζ 0 ∈ bandSquare ∧
      γ t = bandPlane φ ζ ∧ point (Tb (Tt ζ)) 0 ∈ bandSquare := by
    rintro t (ht | ht)
    · obtain ⟨q, hq, e', hpos⟩ := htop t ht
      have hP : γ t = bandPlane φ (horiz q) := by
        rw [bandPlane, point_horiz_of_eq_zero hq.2, e']
      have hm : Tt (horiz q) ∈ tails σ := by
        show Tt (horiz q) ∈ flipHalf σ '' (tailArc d '' Icc tailFoot (13 / 2))
        rw [← hTt]
        exact mem_image_of_mem Tt
          (show bandPlane φ (horiz q) ∈ γ '' uIcc y z from ⟨t, by rwa [uIcc_of_le hyz.le], hP⟩)
      obtain ⟨hs, hsign⟩ := hsq σ hσ _ hm
      refine ⟨_, by rw [point_horiz_of_eq_zero hq.2]; exact hq, hP, ?_⟩
      have he : Tb (Tt (horiz q)) = Tt (horiz q) := hφ.injective_bandPlane <| by
        rw [← hθb]
        exact (hfixb _ (Or.inr ⟨_, ⟨hs.1, by
          show -σ * (Tt (horiz q)).im ≤ 0
          linarith⟩, rfl⟩)).1
      rwa [he]
    · obtain ⟨q, hq, e', hneg⟩ := hbot t ht
      have hP : γ t = bandPlane φ (horiz q) := by
        rw [bandPlane, point_horiz_of_eq_zero hq.2, e']
      have he : Tt (horiz q) = horiz q := hφ.injective_bandPlane <| by
        rw [← hθt]
        exact (hfixt _ (Or.inr ⟨q, ⟨hq.1, hneg.le⟩,
          by rw [bandPlane, point_horiz_of_eq_zero hq.2]⟩)).1
      refine ⟨_, by rw [point_horiz_of_eq_zero hq.2]; exact hq, hP, ?_⟩
      rw [he]
      refine (hsq (-σ) hnegσ _ ?_).1
      show Tb (horiz q) ∈ flipHalf (-σ) '' (tailArc d '' Icc tailFoot (13 / 2))
      rw [← hTb]
      exact mem_image_of_mem Tb (show bandPlane φ (horiz q) ∈ γ '' uIcc (x + 1) w from
        ⟨t, by rwa [uIcc_of_ge hwx.le], hP⟩)
  -- the parameters off the arcs are outside the cube
  have hoff : ∀ t ∈ Ioo x y ∪ Ioo z w, γ t ∈ R \ φ '' bandCube := by
    have key : ∀ {S : Set E} {a : ℝ}, φ ⁻¹' S ∩ bandCube = bandSide a → ∀ p ∈ S \ φ '' bandSquare,
        p ∉ φ '' bandCube := fun {S a} hside p hp ⟨q, hq, e'⟩ => by
      have : q ∈ φ ⁻¹' S ∩ bandCube := ⟨show φ q ∈ S from e'.symm ▸ hp.1, hq⟩
      rw [hside] at this
      exact hp.2 ⟨q, ⟨hq, this.2.2⟩, e'⟩
    rintro t (ht | ht)
    · have hp : γ t ∈ range (A.curve i) \ φ '' bandSquare := hXim ▸ mem_image_of_mem γ ht
      exact ⟨Or.inl (Or.inr hp.1), key H.side₁ _ hp⟩
    · have hp : γ t ∈ range (A.pushOff j ε) \ φ '' bandSquare := hZim ▸ mem_image_of_mem γ ht
      exact ⟨Or.inr hp.1, key H.side₂ _ hp⟩
  set γ₂ := (B.stage θ 1).curve (e i)
  set u₂ := (B.stage θ 1).framing (e i)
  have hin : ∀ a b, a < b → Icc a b ⊆ Icc y z ∪ Icc w (x + 1) → ∀ t ∈ Icc a b,
      ∃ ζ v, point ζ 0 ∈ bandSquare ∧ γ₂ t = bandPlane φ ζ ∧
        deriv γ₂ t = fderiv ℝ φ (point ζ 0) (point v 0) ∧ IsRaised φ ζ (u₂ t) := by
    intro a b hab hsub t ht
    obtain ⟨ζ, hζ, e', hζ'⟩ := hkey t (hsub ht)
    have hpt : γ₂ t = bandPlane φ (Tb (Tt ζ)) := by
      show θ.toFun 1 (γ t) = _
      rw [e', hmove]
    obtain ⟨v, hv'⟩ := hφ.exists_deriv_eq_of_mem_bandPlane ((B.stage θ 1).smooth (e i)) hab
      (fun s hs => by
        obtain ⟨η, -, es, -⟩ := hkey s (hsub hs)
        exact ⟨Tb (Tt η), by show θ.toFun 1 (γ s) = _; rw [es, hmove]⟩) ht hpt
    refine ⟨_, v, hζ', hpt, hv', ?_⟩
    show IsRaised φ _ (fderiv ℝ (θ.toFun 1) (γ t) (B.framing (e i) t))
    rw [e']
    exact hraise _ _ (hv.isRaised hζ e'.symm)
  have hper : Periodic γ₂ 1 ∧ Periodic u₂ 1 ∧ Periodic (deriv γ₂) 1 := by
    have hp := (B.stage θ 1).periodic (e i)
    refine ⟨hp, ((B.stage θ 1).isFraming (e i)).periodic, fun t => ?_⟩
    rw [← deriv_comp_add_const]
    exact congrArg (fun q => deriv q t) (funext hp)
  refine ⟨θ, fun k hk => ?_, fun t => ?_, fun u hu τ hτ => ?_, fun p hp => ?_⟩
  · obtain ⟨h1, h2⟩ := hsame k hk
    have hs : ∀ t, θ.toFun 1 (A.curve k t) = A.curve k t ∧
        fderiv ℝ (θ.toFun 1) (A.curve k t) = ContinuousLinearMap.id ℝ E := fun t =>
      hstay _ ⟨Or.inl (Or.inl (mem_iUnion₂.2 ⟨k, hk, mem_range_self t⟩)),
        disjoint_left.1 (havoid k hk) (mem_range_self t)⟩
    refine ⟨funext fun t => ?_, funext fun t => ?_⟩
    · show θ.toFun 1 (B.curve (e k) t) = _
      rw [h1]
      exact (hs t).1
    · show fderiv ℝ (θ.toFun 1) (B.curve (e k) t) (B.framing (e k) t) = _
      rw [h1, h2, (hs t).2, ContinuousLinearMap.id_apply]
  · -- reduce to one period
    obtain ⟨m, hm, -⟩ := existsUnique_sub_zsmul_mem_Ioc one_pos t x
    set t' := t - m • (1 : ℝ) with ht'
    have e1 : γ₂ t = γ₂ t' := (hper.1.sub_zsmul_eq m).symm
    have e2 : u₂ t = u₂ t' := (hper.2.1.sub_zsmul_eq m).symm
    have e3 : deriv γ₂ t = deriv γ₂ t' := (hper.2.2.sub_zsmul_eq m).symm
    have e4 : γ t = γ t' := (H.loop.simple.periodic.sub_zsmul_eq m).symm
    have e5 : B.framing (e i) t = B.framing (e i) t' :=
      (((B.isFraming (e i)).periodic).sub_zsmul_eq m).symm
    show (∃ z v, point z 0 ∈ bandSquare ∧ γ₂ t = bandPlane φ z ∧
        deriv γ₂ t = fderiv ℝ φ (point z 0) (point v 0) ∧ IsRaised φ z (u₂ t)) ∨
      γ t ∉ φ '' bandCube ∧ γ₂ t = γ t ∧ u₂ t = B.framing (e i) t
    rw [e1, e2, e3, e4, e5]
    rcases le_or_gt t' y with hA | hA
    · rcases hA.eq_or_lt with hA | hA
      · rw [hA]
        exact Or.inl (hin y z hyz subset_union_left y (left_mem_Icc.2 hyz.le))
      · obtain ⟨a1, a2⟩ := hoff t' (Or.inl ⟨hm.1, hA⟩)
        exact Or.inr ⟨a2, (hstay _ ⟨a1, a2⟩).1, by
          show fderiv ℝ (θ.toFun 1) (γ t') _ = _
          rw [(hstay _ ⟨a1, a2⟩).2, ContinuousLinearMap.id_apply]⟩
    rcases le_or_gt t' z with hB | hB
    · exact Or.inl (hin y z hyz subset_union_left t' ⟨hA.le, hB⟩)
    rcases lt_or_ge t' w with hC | hC
    · obtain ⟨a1, a2⟩ := hoff t' (Or.inr ⟨hB, hC⟩)
      exact Or.inr ⟨a2, (hstay _ ⟨a1, a2⟩).1, by
        show fderiv ℝ (θ.toFun 1) (γ t') _ = _
        rw [(hstay _ ⟨a1, a2⟩).2, ContinuousLinearMap.id_apply]⟩
    · exact Or.inl (hin w (x + 1) hwx subset_union_right t' ⟨hC, hm.2⟩)
  · -- the tail and its mirror image are reached
    rcases eq_or_ne τ σ with rfl | hne
    · obtain ⟨ζ, ⟨t, -, ht⟩, hζ⟩ : flipHalf τ (tailArc d u) ∈
          Tt '' {ζ | bandPlane φ ζ ∈ γ '' uIcc y z} := hTt ▸ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      obtain ⟨hs, hsign⟩ := hsq τ hσ _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨t, ?_⟩
      show θ.toFun 1 (γ t) = _
      rw [ht, hθ, hθt, hζ]
      exact (hfixb _ (Or.inr ⟨_, ⟨hs.1, by
        show -τ * (flipHalf τ (tailArc d u)).im ≤ 0
        linarith⟩, rfl⟩)).1
    · obtain rfl : τ = -σ := by
        rcases hτ with rfl | rfl <;> rcases hσ with rfl | rfl <;>
          first | exact absurd rfl hne | norm_num
      obtain ⟨ζ, ⟨t, ht', ht⟩, hζ⟩ : flipHalf (-σ) (tailArc d u) ∈
          Tb '' {ζ | bandPlane φ ζ ∈ γ '' uIcc (x + 1) w} := hTb ▸ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rw [uIcc_of_ge hwx.le] at ht'
      obtain ⟨q, hq, e', hneg⟩ := hbot t ht'
      refine ⟨t, ?_⟩
      show θ.toFun 1 (γ t) = _
      rw [hθ, show θt.toFun 1 (γ t) = γ t from (hfixt _ (Or.inr ⟨q, ⟨hq.1, hneg.le⟩, e'⟩)).1,
        ht, hθb, hζ]
  · obtain ⟨t, ht⟩ := (hout.symm ▸ hp : p ∈ range γ \ φ '' bandCube).1
    refine ⟨t, ?_⟩
    show θ.toFun 1 (γ t) = p
    rw [ht]
    exact (hstay p ⟨hp.1.elim (fun h => Or.inl (Or.inr h)) Or.inr, hp.2⟩).1

/-- The two links of a band slide are isotopic up to directions to the two links of an exchange
in coordinates about the component slid over. -/
theorem IsBandSlide.exists_isTubeExchange (h : A.IsBandSlide B) :
    ∃ G L L', IsTubeExchange G L L' ∧ A.IsIsotopicUnoriented L ∧ B.IsIsotopicUnoriented L' := by
  obtain ⟨e, i, j, ε, φ₀, h₀⟩ := h
  have H₀ := h₀.isBandSum
  obtain ⟨g, s, hs, hg⟩ := H₀.chart.exists_circleReparam_side H₀.loop₂.simple H₀.loop₂.smooth
    H₀.loop₂.deriv_ne_zero H₀.side₂
  obtain ⟨φ, h, hup⟩ : ∃ φ, A.IsBandedAlong B e i j ε φ ∧ ∀ x ∈ Icc (-(9 / 20) : ℝ) (9 / 20),
      A.pushOff j ε (g.toFun x) = φ (bandSideEnd 1 (40 / 9 * x)) := by
    rcases hs with rfl | rfl
    · exact ⟨φ₀, h₀, fun x hx => by simpa using hg x hx⟩
    · refine ⟨φ₀ ∘ bandTurn, h₀.flip, fun x hx => (hg x hx).trans ?_⟩
      simp [bandTurn_apply, bandSideEnd]
  obtain ⟨G, d, σ, hd, hd', hσ, hG, hemb, haxis, hhom, hclear, hnear, hfar, hfar', hmid⟩ :=
    h.exists_fingerTube g hup
  obtain ⟨L, L', E₁, E₂, hAL, hex, hLk, hLj, hLj', hLout⟩ :=
    h.exists_fingerLink g hd hd' hσ hG hemb haxis hhom hclear hnear
  obtain ⟨θ, hBk, hBi, htail, hrest⟩ := h.exists_tailMotion hd hd'
  have H := h.isBandSum
  obtain ⟨hij, -, -, -, -, -, -, -, -, -, -, -, -, v2, -, k1, k2⟩ := h
  have hφ := H.chart
  refine ⟨G, L, L', ⟨E₂, E₁ i, E₁ j, σ, hex⟩, hAL,
    (isIsotopic_stage B θ).isIsotopicUnoriented.trans ?_⟩
  set T : Fin B.numComponents ≃ Fin L'.numComponents := (e.symm.trans E₁).trans E₂
  -- the other components of the exchanged link
  have hLk' : ∀ k, k ≠ i → ∃ r : ℝ → ℝ, Surjective r ∧
      ∀ t, L'.curve (E₂ (E₁ k)) t = A.curve k (r t) ∧
        L'.framing (E₂ (E₁ k)) t = A.framing k (r t) := fun k hk => by
    obtain ⟨h1, h2⟩ := hex.others (E₁ k) (E₁.injective.ne hk)
    rcases eq_or_ne k j with rfl | hk'
    · exact ⟨g.toFun, g.surjective, fun t => ⟨by rw [h1, hLj], by rw [h2, hLj']⟩⟩
    · exact ⟨id, surjective_id, fun t => ⟨by rw [h1, (hLk k hk hk').1]; rfl,
        by rw [h2, (hLk k hk hk').2]; rfl⟩⟩
  -- a point of the new component
  set γ' := L'.curve (E₂ (E₁ i))
  set u' := L'.framing (E₂ (E₁ i))
  have hcls : ∀ s, (∃ ζ, point ζ 0 ∈ bandSquare ∧ γ' s = bandPlane φ ζ ∧ IsRaised φ ζ (u' s) ∧
        bandPlane φ ζ ∈ range ((B.stage θ 1).curve (e i))) ∨
      γ' s ∉ φ '' bandCube ∧ ∃ c : ℝ, 0 < c ∧
        ((∃ t, γ' s = A.curve i t ∧ u' s = c • A.framing i t) ∨
          ∃ t, γ' s = A.pushOff j ε t ∧ u' s = c • A.framing j t) := fun s => by
    set r := Int.fract s
    have e1 : γ' s = γ' r := by
      rw [show r = s - ⌊s⌋ * (1 : ℝ) by rw [mul_one]; rfl]
      exact ((L'.periodic _).sub_int_mul_eq ⌊s⌋).symm
    have e2 : u' s = u' r := by
      rw [show r = s - ⌊s⌋ * (1 : ℝ) by rw [mul_one]; rfl]
      exact ((L'.isFraming _).periodic.sub_int_mul_eq ⌊s⌋).symm
    rw [e1, e2]
    have hr0 : 0 ≤ r := Int.fract_nonneg s
    have hr1 : r ≤ 1 := (Int.fract_lt_one s).le
    rcases le_or_gt r (1 / 2) with hr | hr
    · obtain ⟨hc, hf⟩ := hex.inside' r ⟨hr0, hr⟩
      change γ' r = _ at hc
      change u' r = _ at hf
      set y := 8 * r - 2 with hy
      have hy2 : -2 ≤ y ∧ y ≤ 2 := ⟨by linarith, by linarith⟩
      rcases le_or_gt tailFoot y with hA | hA
      · obtain ⟨h1, h2⟩ := hfar y ⟨hA, by linarith⟩
        obtain ⟨s1, s2, s3⟩ := tailArc_mem_square hd hd' (y := y) ⟨hA, by linarith⟩
        refine Or.inl ⟨_, point_mem_bandSquare.2 ⟨s1, abs_le.2 ⟨by linarith, s3⟩⟩, hc.trans h1,
          hf ▸ h2, ?_⟩
        simpa [flipHalf] using htail y ⟨hA, by linarith⟩ 1 (Or.inl rfl)
      rcases le_or_gt y (-tailFoot) with hB | hB
      · obtain ⟨h1, h2⟩ := hfar' (-y) ⟨by linarith, by linarith⟩
        rw [neg_neg] at h1 h2
        obtain ⟨s1, s2, s3⟩ := tailArc_mem_square hd hd' (y := -y) ⟨by linarith, by linarith⟩
        refine Or.inl ⟨_, point_mem_bandSquare.2 ⟨by simpa [flipHalf] using s1,
          by simp [flipHalf, abs_le]; constructor <;> linarith⟩, hc.trans h1, hf ▸ h2, ?_⟩
        exact htail (-y) ⟨by linarith, by linarith⟩ (-1) (Or.inr rfl)
      obtain ⟨h1, c, hc', h2⟩ := hmid y (abs_le.2 ⟨hB.le, hA.le⟩)
      refine Or.inr ⟨?_, c, hc', Or.inr ⟨_, hc.trans h1, hf.trans h2⟩⟩
      rw [hc.trans h1]
      rintro ⟨q, hq, e'⟩
      have hq' : q ∈ φ ⁻¹' range (A.pushOff j ε) ∩ bandCube := ⟨⟨_, e'.symm⟩, hq⟩
      rw [H.side₂] at hq'
      obtain ⟨Y1, Y2⟩ := abs_le.1 hq'.2.1
      have hside : φ (bandSideEnd 1 (40 / 9 * (9 / 40 * q 1))) = φ q := by
        rw [eq_bandSideEnd_of_mem_bandSide hq']
        ring_nf
        simp [bandSideEnd]
      rw [← hup _ ⟨by linarith, by linarith⟩, e'] at hside
      obtain ⟨n, hn⟩ := H.loop₂.simple.eq_imp _ _ hside
      rw [← g.map_add_int] at hn
      have hn' := g.strictMono.injective hn
      obtain ⟨h3, h4⟩ := abs_lt.1 (abs_arcTurn_lt_twentieth (abs_lt.2 ⟨hB, hA⟩))
      have n1 : (0 : ℝ) < n := by linarith
      have n2 : (n : ℝ) < 1 := by linarith
      have : 0 < n := by exact_mod_cast n1
      have : n < 1 := by exact_mod_cast n2
      omega
    · obtain ⟨hc, hf⟩ := hex.outside r ⟨hr.le, hr1⟩
      change γ' r = _ at hc
      change u' r = _ at hf
      rcases hLout r ⟨hr.le, hr1⟩ with ⟨y, hy, hy', h1, h2⟩ | ⟨t, h1, hn, h2⟩
      · obtain ⟨s1, s2⟩ := fingerArc_mem_square hd hd' hy'
        refine Or.inl ⟨_, point_mem_bandSquare.2 ⟨s1, s2⟩, hc.trans h1, hf ▸ h2, ?_⟩
        obtain ⟨hy'1, hy'2⟩ := abs_le.1 hy'
        have hfoot : tailFoot < 2 := by nlinarith [two_mul_sq_tailFoot_lt, tailFoot_pos]
        rcases le_abs.1 hy with hp | hp
        · rw [← tailArc_eq_fingerArc d (by linarith)]
          simpa [flipHalf] using htail y ⟨by linarith, hy'2⟩ 1 (Or.inl rfl)
        · have he : fingerArc d y = flipHalf (-1) (tailArc d (-y)) := by
            rw [tailArc_eq_fingerArc d (by linarith), fingerArc_neg]
            apply Complex.ext <;> simp [flipHalf]
          rw [he]
          exact htail (-y) ⟨by linarith, by linarith⟩ (-1) (Or.inr rfl)
      · exact Or.inr ⟨by rw [hc, h1]; exact hn, 1, one_pos,
          Or.inl ⟨t, hc.trans h1, by rw [one_smul]; exact hf.trans h2⟩⟩
  have hsub : ∀ k, range (L'.curve (E₂ (E₁ k))) ⊆ range ((B.stage θ 1).curve (e k)) := by
    intro k
    rintro _ ⟨s, rfl⟩
    rcases eq_or_ne k i with rfl | hk
    · rcases hcls s with ⟨ζ, -, h1, -, h2⟩ | ⟨hn, c, -, ⟨t, h1, -⟩ | ⟨t, h1, -⟩⟩
      all_goals
        show γ' s ∈ _
        rw [h1]
      · exact h2
      · exact hrest _ ⟨Or.inl ⟨t, rfl⟩, h1 ▸ hn⟩
      · exact hrest _ ⟨Or.inr ⟨t, rfl⟩, h1 ▸ hn⟩
    · obtain ⟨ρ, -, hρ⟩ := hLk' k hk
      exact ⟨ρ s, by rw [(hρ s).1, (hBk k hk).1]⟩
  have hne : ∀ k s t, L'.curve (E₂ (E₁ k)) s = (B.stage θ 1).curve (e k) t →
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ D : ℝ, (1 - r) • L'.framing (E₂ (E₁ k)) s +
        r • (B.stage θ 1).framing (e k) t ≠ D • deriv ((B.stage θ 1).curve (e k)) t := by
    intro k s t e' r hr D
    set w₁ := L'.framing (E₂ (E₁ k)) s
    set w₂ := (B.stage θ 1).framing (e k) t with hw₂
    -- combinations are read from the other end
    rw [show (1 - r) • w₁ + r • w₂ = (1 - (1 - r)) • w₂ + (1 - r) • w₁ by
      rw [sub_sub_cancel, add_comm]]
    refine hφ.combination_ne_smul ((B.stage θ 1).isFraming (e k) |>.ne_smul_deriv t) ?_
      ⟨by linarith [hr.2], by linarith [hr.1]⟩ D
    rcases eq_or_ne k i with rfl | hk
    · rcases hBi t with ⟨ζ, v, hζ, h1, h2, h3⟩ | ⟨hn, h1, h2⟩
      · rcases hcls s with ⟨η, -, g1, g2, -⟩ | ⟨gn, -⟩
        · refine Or.inr ⟨ζ, v, h2, h3, ?_⟩
          rwa [hφ.injective_bandPlane (g1.symm.trans (e'.trans h1))] at g2
        · exact absurd ⟨_, hζ.1, h1.symm.trans e'.symm⟩ gn
      · rcases hcls s with ⟨η, hη, g1, -, -⟩ | ⟨-, c, hc, g⟩
        · exact absurd ⟨_, hη.1, g1.symm.trans (e'.trans h1)⟩ hn
        · refine Or.inl ?_
          rw [h2]
          rcases g with ⟨t', g1, g2⟩ | ⟨t', g1, g2⟩
          · obtain ⟨c', hc', g3⟩ := k1 t t' hn (h1.symm.trans (e'.symm.trans g1))
            exact ⟨c / c', div_pos hc hc', by
              show L'.framing _ s = _
              rw [g3, smul_smul, div_mul_cancel₀ c hc'.ne']; exact g2⟩
          · obtain ⟨c', hc', g3⟩ := k2 t t' hn (h1.symm.trans (e'.symm.trans g1))
            exact ⟨c / c', div_pos hc hc', by
              show L'.framing _ s = _
              rw [g3, smul_smul, div_mul_cancel₀ c hc'.ne']; exact g2⟩
    · obtain ⟨ρ, -, hρ⟩ := hLk' k hk
      obtain ⟨h1, h2⟩ := hBk k hk
      rw [(hρ s).1, h1] at e'
      obtain ⟨-, n, hn⟩ := A.eq_imp k k _ _ e'
      refine Or.inl ⟨1, one_pos, ?_⟩
      show L'.framing _ s = (1 : ℝ) • (B.stage θ 1).framing (e k) t
      rw [(hρ s).2, h2, one_smul, hn]
      simpa using ((A.isFraming k).periodic.int_mul n (ρ s)).symm
  refine IsIsotopicUnoriented.symm (isIsotopicUnoriented_of_range_eq_of_ne_smul
    (F := L') (G := B.stage θ 1) T.symm (fun K => ?_) fun K s t => ?_)
  · have h' := hsub (E₁.symm (E₂.symm K))
    rw [E₁.apply_symm_apply, E₂.apply_symm_apply] at h'
    exact h'
  · have h' := hne (E₁.symm (E₂.symm K)) s t
    rw [E₁.apply_symm_apply, E₂.apply_symm_apply] at h'
    exact h'

end SpatialFramedLink

end Canon
