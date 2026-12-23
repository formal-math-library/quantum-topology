/-
Lemmas only: straight bands in the solid torus whose fields differ by turns in one window.
-/
import Canon.Lemmas.Homfly.FramedSkein.WindowTurns
import Canon.Lemmas.SkeinCount.Bands.SolidTorus
import Canon.Lemmas.Skein.Kink.Infty

/-!
# Turns of a field along a window

Straight bands upstairs with one core and fields equal outside a window, along which the core runs
in the first axis of a chart and the normal parts of the fields differ by an angle growing from `0`
to `k` full turns, have classes differing by `a ^ k` in the framed HOMFLYPT skein
(`Skein.SolidTorus.ofClass_fieldLift_eq_zpow`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Skein.SolidTorus

open StripSurgery AxisWindow Homfly.FramedSkein

/-- The coordinates of a vector normal to the first axis. -/
def normalPart (w : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ := (w 1, w 2)

theorem normalPart_smul (c : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    normalPart (c • w) = c • normalPart w := rfl

/-- Turning commutes with scaling. -/
theorem turnVec_smul (θ c : ℝ) (N : ℝ × ℝ) : turnVec θ (c • N) = c • turnVec θ N := by
  refine Prod.ext ?_ ?_ <;> simp [turnVec] <;> ring

/-- A straight band upstairs periodic modulo the deck translations covers a periodic band. -/
theorem periodic_cover_fieldLift {A v : ℝ → ℝ × ℂ} (hper : ∀ s, A (s + 1) - A s ∈ deck)
    (hvp : ∀ s, v (s + 1) = v s) (t : ℝ) :
    Function.Periodic (fun x => cover (fieldLift A v (x, t))) 1 := fun x =>
  (isLatticeCover_cover.2.2.2 _ _).2 (by simpa [fieldLift, hvp x] using hper x)

variable {R : Type*} [CommRing R]
  {o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} {n : ℕ}

/-- **Turns of a field along a window.**  Let two fields along one system of cores agree outside
the window `|x| < r` about the parameter `m` of the core `i₀`, which runs along the first axis in
the coordinates `Y` there, and let the normal part of the second be that of the first turned by
the angle `θ`, up to positive factors, `θ` going from `0` to `k` full turns.  If the first gives a
germ of bands, so does the second, with `a ^ k` times the class. -/
theorem ofClass_fieldLift_eq_zpow (a : Rˣ) (z δ : R) {A v v' : Fin n → ℝ → ℝ × ℂ}
    (hA : ∀ k, ContDiff ℝ ∞ (A k)) (hv : ∀ k, ContDiff ℝ ∞ (v k))
    (hv' : ∀ k, ContDiff ℝ ∞ (v' k)) (hper : ∀ k s, A k (s + 1) - A k s ∈ deck)
    (hvp' : ∀ k s, v' k (s + 1) = v' k s)
    (hgerm : IsBandGerm ((𝓡 1).prod 𝓘(ℝ, ℂ)) fun k p => cover (fieldLift (A k) (v k) p))
    {ψ : EuclideanSpace ℝ (Fin 3) → Circle × ℂ}
    (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ ψ)
    (hψi : Function.Injective ψ) (hψo : (Manifold.Orientation.euclidean 3).Preserves o ψ)
    {D : Set (ℝ × ℂ)} (hD : IsOpen D) {Y : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hY : ContDiffOn ℝ ∞ Y D) (hψY : ∀ p ∈ D, ψ (Y p) = cover p) {i₀ : Fin n} {m r l : ℝ}
    (hr : 0 < r) (hrl : r < l) (hl : l ≤ 1 / 2) (hwin : ∀ x, |x| ≤ 3 * l → A i₀ (m + x) ∈ D)
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκ' : ∀ x, |x| < l → 0 < deriv κ x)
    (haxis : ∀ x, |x| < l → Y (A i₀ (m + x)) = !₂[κ x, 0, 0])
    (heq : ∀ k τ, (k ≠ i₀ ∨ r ≤ |coord m 1 τ|) → v' k τ = v k τ)
    (hN : ∀ x, |x| < l → normalPart (fderiv ℝ Y (A i₀ (m + x)) (v i₀ (m + x))) ≠ 0)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {k : ℤ} (h0 : ∀ x, x ≤ -r → θ x = 0)
    (h1 : ∀ x, r ≤ x → θ x = k * (2 * Real.pi))
    (hturn : ∀ x, |x| ≤ r → ∃ μ : ℝ, 0 < μ ∧
      normalPart (fderiv ℝ Y (A i₀ (m + x)) (v' i₀ (m + x))) =
        μ • turnVec (θ x) (normalPart (fderiv ℝ Y (A i₀ (m + x)) (v i₀ (m + x))))) :
    ∃ hgerm' : IsBandGerm ((𝓡 1).prod 𝓘(ℝ, ℂ)) fun k p => cover (fieldLift (A k) (v' k) p),
      ofClass o (a : R) z δ hgerm'.linkClass =
        ((a ^ k : Rˣ) : R) • ofClass o (a : R) z δ hgerm.linkClass := by
  have hl0 : 0 < l := hr.trans hrl
  -- a width for both fields along the window
  obtain ⟨η, hη, hηD⟩ : ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ, |s| ≤ 3 * η → ∀ y ∈ Icc (-(3 * l)) (3 * l),
      fieldLift (A i₀) (v i₀) (m + y, s) ∈ D ∧ fieldLift (A i₀) (v' i₀) (m + y, s) ∈ D := by
    have hev : ∀ᶠ s : ℝ in 𝓝 0, ∀ y ∈ Icc (-(3 * l)) (3 * l),
        fieldLift (A i₀) (v i₀) (m + y, s) ∈ D ∧ fieldLift (A i₀) (v' i₀) (m + y, s) ∈ D := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun y hy => ?_
      have hc : ∀ w : ℝ → ℝ × ℂ, ContDiff ℝ ∞ w → ∀ᶠ q : ℝ × ℝ in 𝓝 (0, y),
          fieldLift (A i₀) w (m + q.2, q.1) ∈ D := fun w hw => by
        refine ((contDiff_fieldLift (hA i₀) hw).continuous.comp
          ((continuous_const.add continuous_snd).prodMk continuous_fst)).continuousAt.eventually
          (hD.mem_nhds ?_)
        simpa [fieldLift_core] using hwin y (abs_le.2 hy)
      exact (hc _ (hv i₀)).and (hc _ (hv' i₀))
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨ε / 6, by positivity, fun s hs => h ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs]
    linarith
  set f : ℝ → ℝ := fun s => η * Kink.clamp s
  have hfs : ContDiff ℝ ∞ f := contDiff_const.mul Kink.contDiff_clamp
  have hf0 : f 0 = 0 := by simp [f, Kink.clamp_of_abs_le (show |(0 : ℝ)| ≤ 2 by norm_num)]
  have hfd : HasDerivAt f η 0 := by
    simpa using (Kink.hasDerivAt_clamp (show |(0 : ℝ)| ≤ 2 by norm_num)).const_mul η
  have hf1 : 0 < deriv f 0 := hfd.deriv.symm ▸ hη
  have hfle : ∀ s, |f s| ≤ 3 * η := fun s => by
    rw [abs_mul, abs_of_pos hη, mul_comm (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left (Kink.abs_clamp_le s) hη.le
  set cl : ℝ → ℝ := fun x => l * Kink.clamp (x / l)
  have hcls : ContDiff ℝ ∞ cl :=
    contDiff_const.mul (Kink.contDiff_clamp.comp (contDiff_id.div_const l))
  have hcl : ∀ x, cl x ∈ Icc (-(3 * l)) (3 * l) := fun x => by
    rw [mem_Icc, ← abs_le, abs_mul, abs_of_pos hl0, mul_comm (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left (Kink.abs_clamp_le _) hl0.le
  have hclid : ∀ x, |x| < l → cl x = x := fun x hx => by
    show l * Kink.clamp (x / l) = x
    rw [Kink.clamp_of_abs_le (by rw [abs_div, abs_of_pos hl0, div_le_iff₀ hl0]; linarith),
      mul_div_cancel₀ x hl0.ne']
  -- the lifts and their normal parts
  let G : (ℝ → ℝ × ℂ) → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun w p =>
    Y (fieldLift (A i₀) w (m + cl p.1, f p.2))
  have hGs : ∀ w, ContDiff ℝ ∞ w → (∀ s : ℝ, |s| ≤ 3 * η → ∀ y ∈ Icc (-(3 * l)) (3 * l),
      fieldLift (A i₀) w (m + y, s) ∈ D) → ContDiff ℝ ∞ (G w) := fun w hw hwD =>
    hY.comp_contDiff ((contDiff_fieldLift (hA i₀) hw).comp
      ((contDiff_const.add (hcls.comp contDiff_fst)).prodMk (hfs.comp contDiff_snd)))
      fun p => hwD _ (hfle p.2) _ (hcl p.1)
  have hG := hGs _ (hv i₀) fun s hs y hy => (hηD s hs y hy).1
  have hG' := hGs _ (hv' i₀) fun s hs y hy => (hηD s hs y hy).2
  have hax : ∀ w x, |x| < l → G w (x, 0) = !₂[κ x, 0, 0] := fun w x hx => by
    show Y (fieldLift (A i₀) w (m + cl x, f 0)) = _
    rw [hf0, hclid x hx, fieldLift_core]
    exact haxis x hx
  have hnormal : ∀ w, ContDiff ℝ ∞ (G w) → ∀ x, |x| < l →
      axisNormal (G w) x = η • normalPart (fderiv ℝ Y (A i₀ (m + x)) (w (m + x))) := by
    intro w hGw x hx
    have hline : HasDerivAt (fun s => A i₀ (m + x) + f s • w (m + x)) (η • w (m + x)) 0 :=
      (hfd.smul_const (w (m + x))).const_add _
    have hYd : HasFDerivAt Y (fderiv ℝ Y (A i₀ (m + x))) (A i₀ (m + x) + f 0 • w (m + x)) := by
      rw [hf0, zero_smul, add_zero]
      exact ((hY.contDiffAt (hD.mem_nhds (hwin x (by linarith [abs_nonneg x])))).differentiableAt
        (by simp)).hasFDerivAt
    have h2 := hYd.comp_hasDerivAt 0 hline
    have e : (fun s => G w (x, s)) = Y ∘ fun s => A i₀ (m + x) + f s • w (m + x) :=
      funext fun s => by simp [G, fieldLift, hclid x hx]
    rw [← e] at h2
    rw [← normalPart_smul, ← map_smul]
    exact congrArg normalPart ((hasDerivAt_transverse hGw x).unique h2)
  -- the bands of width `f`
  set h : Fin n → ℝ × ℝ → Circle × ℂ := fun k p => cover (fieldLift (A k) (v k) (p.1, f p.2))
  set h' : Fin n → ℝ × ℝ → Circle × ℂ := fun k p => cover (fieldLift (A k) (v' k) (p.1, f p.2))
  have hh : IsBandGerm ((𝓡 1).prod 𝓘(ℝ, ℂ)) h := hgerm.comp_width hfs hf0 hf1.ne'
  have hlift : ∀ x, |x| < l → ∀ s, ψ (G (v i₀) (x, s)) = h i₀ (m + x, s) := fun x hx s => by
    show ψ (Y (fieldLift (A i₀) (v i₀) (m + cl x, f s))) = _
    rw [hψY _ (hηD _ (hfle s) _ (hcl x)).1, hclid x hx]
  have hlift' : ∀ x, |x| < l → ∀ s, ψ (G (v' i₀) (x, s)) = h' i₀ (m + x, s) := fun x hx s => by
    show ψ (Y (fieldLift (A i₀) (v' i₀) (m + cl x, f s))) = _
    rw [hψY _ (hηD _ (hfle s) _ (hcl x)).2, hclid x hx]
  have hco : ∀ x, |x| < l → coord m 1 (m + x) = x := fun x hx => by
    simpa using coord_apply one_ne_zero m (t := x) (by rw [one_mul]; linarith) 0
  have hagree : ∀ x, r ≤ |x| → |x| < l → ∀ s, G (v' i₀) (x, s) = G (v i₀) (x, s) :=
    fun x h1x h2x s => by
      simp only [G, fieldLift, hclid x h2x, heq i₀ (m + x) (Or.inr (by rwa [hco x h2x]))]
  -- the band with the second field is the window band
  have ewin : windowBand h i₀ m r ψ (G (v' i₀)) = h' := by
    funext i p
    unfold windowBand
    split_ifs with hc
    · obtain ⟨rfl, hc⟩ := hc
      rw [hlift' _ (hc.trans_lt hrl)]
      show cover (fieldLift (A i) (v' i) (m + coord m 1 p.1, f p.2)) =
        cover (fieldLift (A i) (v' i) (p.1, f p.2))
      rw [show m + coord m 1 p.1 = p.1 + ((-round (p.1 - m) : ℤ) : ℝ) by
        rw [coord_one]; push_cast; ring]
      simpa using (periodic_cover_fieldLift (hper i) (hvp' i) (f p.2)).int_mul
        (-round (p.1 - m)) p.1
    · simp only [h, h', fieldLift]
      rw [heq i p.1 (if hi : i = i₀ then Or.inr (not_le.1 fun hle => hc ⟨hi, hle⟩).le
        else Or.inl hi)]
  have hball : IsOrientedBall o ψ := ⟨hψ, hψo, hψi.injOn⟩
  have hne' : ∀ x, |x| ≤ r → axisNormal (G (v' i₀)) x ≠ 0 := fun x hx => by
    obtain ⟨μ, hμ, hμe⟩ := hturn x hx
    rw [hnormal _ hG' x (hx.trans_lt hrl), hμe]
    exact smul_ne_zero hη.ne' (smul_ne_zero hμ.ne' (turnVec_ne_zero _ (hN x (hx.trans_lt hrl))))
  have hw' : IsBandGerm ((𝓡 1).prod 𝓘(ℝ, ℂ)) (windowBand h i₀ m r ψ (G (v' i₀))) :=
    isBandGerm_windowBand hh hball hrl hl hG'
      (fun x h1x h2x s => by rw [hagree x h1x h2x s, hlift x h2x])
      (fun x hx => by rw [hax _ x (hx.trans_lt hrl), ← hax (v i₀) x (hx.trans_lt hrl),
        hlift x (hx.trans_lt hrl)])
      fun x hx => injective_fderiv_of_axis hG' hκ (hx.trans_lt hrl) (hax _)
        (hκ' x (hx.trans_lt hrl)).ne' (hne' x hx)
  have hh' : IsBandGerm ((𝓡 1).prod 𝓘(ℝ, ℂ)) h' := ewin ▸ hw'
  -- back to the straight band
  have hgerm' : IsBandGerm ((𝓡 1).prod 𝓘(ℝ, ℂ))
      fun k p => cover (fieldLift (A k) (v' k) p) := by
    refine ⟨fun i => contMDiff_cover.comp (contDiff_fieldLift (hA i) (hv' i)).contMDiff,
      fun i s t => periodic_cover_fieldLift (hper i) (hvp' i) t s, fun i s => ?_,
      fun i j s s' he => hh'.2.2.2.1 i j s s' (by simpa [h', hf0] using he),
      fun i s => BoundarylessManifold.isInteriorPoint⟩
    set b : ℝ × ℝ → Circle × ℂ := fun p => cover (fieldLift (A i) (v' i) p)
    have hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ b :=
      contMDiff_cover.comp (contDiff_fieldLift (hA i) (hv' i)).contMDiff
    set L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (η • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hd : HasFDerivAt (fun p : ℝ × ℝ => (p.1, f p.2)) L (s, 0) :=
      hasFDerivAt_fst.prodMk
        ((show HasDerivAt f η ((s, (0 : ℝ)) : ℝ × ℝ).2 from hfd).comp_hasFDerivAt _ hasFDerivAt_snd)
    have hcomp := ((hb.mdifferentiableAt (by simp)
      (x := ((fun p : ℝ × ℝ => (p.1, f p.2)) (s, 0)))).hasMFDerivAt.comp (s, (0 : ℝ))
      hd.hasMFDerivAt).mfderiv
    have hpt : ((fun p : ℝ × ℝ => (p.1, f p.2)) (s, 0)) = (s, 0) := by simp [hf0]
    rw [hpt] at hcomp
    intro x y hxy
    have hsurj : Function.Surjective L := fun x => ⟨(x.1, η⁻¹ * x.2), by simp [L, hη.ne']⟩
    obtain ⟨x', rfl⟩ := hsurj x
    obtain ⟨y', rfl⟩ := hsurj y
    exact congrArg L (hh'.2.2.1 i s
      ((DFunLike.congr_fun hcomp x').trans (hxy.trans (DFunLike.congr_fun hcomp y').symm)))
  refine ⟨hgerm', ?_⟩
  have key := ofClass_windowBand_eq_zpow a z δ hh hψ hψi hψo (i₀ := i₀) (m := m) hr hrl hl hκ hκ'
    hG (hax _) (fun x hx => by rw [hnormal _ hG x hx]; exact smul_ne_zero hη.ne' (hN x hx))
    hlift hG' (hax _) hagree hθ h0 h1 (fun x hx => by
      obtain ⟨μ, hμ, hμe⟩ := hturn x hx
      refine ⟨μ, hμ, ?_⟩
      rw [hnormal _ hG' x (hx.trans_lt hrl), hnormal _ hG x (hx.trans_lt hrl), hμe,
        turnVec_smul, smul_comm]) hw'
  rw [hw'.linkClass_congr hh' ewin, hgerm'.linkClass_comp_width hfs hf0 hf1 hh',
    hgerm.linkClass_comp_width hfs hf0 hf1 hh] at key
  exact key

end Skein.SolidTorus

end
