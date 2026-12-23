import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Curve
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.PushedLoop
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CurveIsotopy

/-!
# A site seen from the capped plane

The map of a site read in polar coordinates about the centre of the cap of `y = 3` is a one to one
local diffeomorphism of the seen part of the plane into the part of the site below that line. An
isotopy of the surface there carries the circle which is slid to the pushed loop, and another
carries the capped loop to the slid circle.

## Main definitions

* `Canon.Floer.Heegaard.CurveSystem.SlideSite.capMap`: the map;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.belowOver`: the part of the site below `y = 3`.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.SlideSite.exists_isotopy_to_pushed`;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.exists_isotopy_to_slidCircle`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Canon.Floer.Heegaard

theorem range_comp_two_pi_mul {X : Type*} (f : ℝ → X) :
    (range fun u : ℝ => f (2 * π * u)) = range f :=
  (mul_left_surjective₀ Real.two_pi_pos.ne').range_comp f

namespace CurveSystem.SlideSite

open Slide

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k} {o : ManifoldOrientation (𝓡 2) S}
  (site : H.SlideSite o)

/-- The map of the site in polar coordinates about the cap of `y = 3`. -/
def capMap (w : EuclideanSpace ℝ (Fin 2)) : S :=
  bandPolar (fun p => site.map (p.1, 3 - p.2)) w

/-- The part of the site below the line `y = 3`. -/
def belowOver : Set S := site.map '' (bridgeDomain site.width ∩ {q | q.2 < 3})

theorem capMap_turnPolar {p : ℝ × ℝ} (hp : 0 < p.2) :
    site.capMap (turnPolar p) = site.map (p.1, 3 - p.2) := by
  have hn : 0 < ‖turnPolar p‖ := by rwa [norm_turnPolar, abs_of_pos hp]
  obtain ⟨h2, l, h1⟩ := turnPolar_eq hp (q :=
    ((Complex.orthonormalBasisOneI.repr.symm (turnPolar p)).arg / (2 * π), ‖turnPolar p‖)) hn
    (turnPolar_arg _).symm
  rw [capMap, bandPolar]
  simp only at h1 h2 ⊢
  rw [h1, ← h2, site.map_add_int]

theorem capMap_mem_belowOver {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ capDomain site.width) :
    site.capMap w ∈ site.belowOver :=
  ⟨_, ⟨hw.2, show 3 - ‖w‖ < 3 by linarith [norm_pos_iff.2 hw.1]⟩, rfl⟩

theorem injOn_capMap : InjOn site.capMap (capDomain site.width) := by
  intro v hv w hw e
  obtain ⟨h2, l, h1⟩ := site.injective_mod _ hv.2 _ hw.2 e
  simp only at h1 h2
  rw [← turnPolar_arg v, ← turnPolar_arg w, h1, sub_right_inj.1 h2]
  simp only [turnPolar]
  refine congrArg _ (congrArg _ ?_)
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-l, by push_cast; ring⟩

theorem contMDiffAt_capMap {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ capDomain site.width) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ site.capMap w ∧
      Injective (mfderiv (𝓡 2) (𝓡 2) site.capMap w) := by
  obtain ⟨L, hL, hev⟩ := exists_polar_branch hw.1
  set g : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun v => ((L v).1, 3 - (L v).2)
  have hg : ContDiffAt ℝ ∞ g w := hL.fst.prodMk (contDiffAt_const.sub hL.snd)
  have hmem : g w ∈ bridgeDomain site.width := by
    obtain ⟨hp, he⟩ := hev.self_of_nhds
    have hn : (0 : ℝ) < ‖w‖ := norm_pos_iff.2 hw.1
    obtain ⟨h2, l, h1⟩ := turnPolar_eq hp (q :=
      ((Complex.orthonormalBasisOneI.repr.symm w).arg / (2 * π), ‖w‖)) hn
      (he.trans (turnPolar_arg w).symm)
    simp only at h1 h2
    have h := hw.2
    rw [h1, ← h2, add_int_mem_bridgeDomain] at h
    exact h
  have heq : site.capMap =ᶠ[𝓝 w] site.map ∘ g := hev.mono fun v hv => by
    conv_lhs => rw [← hv.2]
    exact site.capMap_turnPolar hv.1
  refine ⟨((site.contMDiffAt _ hmem).comp w hg.contMDiffAt).congr_of_eventuallyEq heq, ?_⟩
  have hgd := hg.differentiableAt (by simp)
  rw [heq.mfderiv_eq, mfderiv_comp w ((site.contMDiffAt _ hmem).mdifferentiableAt (by simp))
    hgd.mdifferentiableAt, mfderiv_eq_fderiv]
  set h : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => turnPolar (p.1, 3 - p.2)
  have hid : h ∘ g =ᶠ[𝓝 w] id := hev.mono fun v hv => by simp [h, g, hv.2]
  have hh : DifferentiableAt ℝ h (g w) :=
    (contDiff_turnPolar.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd))).differentiable
      (by simp) _
  have hc := hid.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp w hh hgd, fderiv_id] at hc
  have hinj : Injective ((fderiv ℝ h (g w)).comp (fderiv ℝ g w)) := by
    rw [hc]; exact injective_id
  exact fun a b hab => hinj (congrArg (fderiv ℝ h (g w)) ((site.bijective_mfderiv _ hmem).1 hab))

theorem isOpen_belowOver : IsOpen site.belowOver :=
  site.isOpen_image ((isOpen_bridgeDomain _).inter (isOpen_lt continuous_snd continuous_const))
    inter_subset_left

theorem base_notMem_belowOver (l : Fin k) : H.base l ∉ site.belowOver :=
  fun h => site.base_notMem l (image_mono inter_subset_left h)

theorem disjoint_belowOver_beta (hd : Pairwise (Disjoint on H.beta)) {l : Fin m}
    (hl : l ≠ site.src) : Disjoint (H.beta l) site.belowOver := by
  rw [Set.disjoint_left]
  rintro _ hz ⟨q, ⟨hq, hlt⟩, rfl⟩
  rcases (site.beta_iff q hq).1 (mem_iUnion.2 ⟨l, hz⟩) with h0 | h3
  · exact Set.disjoint_left.1 (hd hl) hz
      (show site.map q ∈ H.beta site.src by
        rw [show q = (q.1, 0) from Prod.ext rfl h0]; exact site.map_mem_beta_src)
  · exact absurd h3 (ne_of_lt hlt)

theorem image_sphere_eq_beta_src : site.capMap '' Metric.sphere 0 3 = H.beta site.src := by
  rw [← site.range_src]
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hw
    exact ⟨(Complex.orthonormalBasisOneI.repr.symm w).arg / (2 * π), by
      simp only [capMap, bandPolar, hw, sub_self]⟩
  · rintro ⟨x, rfl⟩
    refine ⟨turnPolar (x, 3), by simp [norm_turnPolar], ?_⟩
    rw [site.capMap_turnPolar (p := (x, 3)) (by norm_num)]
    simp

variable [T2Space S]

/-- A regular simple family of loops in the seen part of the plane is followed by an isotopy of
the surface supported in the part of the site below `y = 3`. -/
theorem exists_isotopy_of_capFamily {G : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hG : ContDiff ℝ ∞ G) (hdom : ∀ p, G p ∈ capDomain site.width)
    (hper : ∀ u s, G (u, s + 2 * π) = G (u, s))
    (hinj : ∀ u s t, G (u, s) = G (u, t) → ∃ l : ℤ, t = s + l * (2 * π))
    (himm : ∀ u s, deriv (fun x => G (u, x)) s ≠ 0) :
    ∃ f, IsIsotopicToIdIn (𝓡 2) site.belowOver f ∧
      f '' (site.capMap '' range fun s => G (0, s)) = site.capMap '' range fun s => G (1, s) := by
  set G' : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => G (p.1, 2 * π * p.2)
  have hG' : ContDiff ℝ ∞ G' := hG.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
  have hH : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (site.capMap ∘ G') := fun p =>
    (site.contMDiffAt_capMap (hdom (p.1, 2 * π * p.2))).1.comp p hG'.contMDiff.contMDiffAt
  have hper' : ∀ u t, site.capMap (G' (u, t + 1)) = site.capMap (G' (u, t)) := fun u t => by
    simp only [G']
    rw [mul_add, mul_one, hper]
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, ∃ γ : SimpleClosedCurve (𝓡 2) S,
      ∀ t, γ t = (site.capMap ∘ G') (u, t) := by
    intro u _
    refine ⟨{ toFun := fun t => site.capMap (G' (u, t))
              contMDiff_toFun := hH.comp (contDiff_const.prodMk contDiff_id).contMDiff
              periodic := hper' u
              injective_mod := fun s t e => ?_
              immersion := fun t => ?_ }, fun t => rfl⟩
    · obtain ⟨l, hl⟩ := hinj u _ _ (site.injOn_capMap (hdom _) (hdom _) e)
      exact ⟨l, mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [hl]; ring)⟩
    · have hd : DifferentiableAt ℝ (fun x => G (u, x)) (2 * π * t) :=
        (hG.comp (contDiff_prodMk_right u)).differentiable (by simp) _
      have hg : HasDerivAt (fun t => G' (u, t))
          ((2 * π) • deriv (fun x => G (u, x)) (2 * π * t)) t :=
        hd.hasDerivAt.scomp t (by simpa using (hasDerivAt_id' t).const_mul (2 * π))
      intro h0
      change mfderiv 𝓘(ℝ) (𝓡 2) (site.capMap ∘ fun t => G' (u, t)) t (1 : ℝ) = 0 at h0
      rw [mfderiv_comp t ((site.contMDiffAt_capMap (hdom _)).1.mdifferentiableAt (by simp))
        hg.differentiableAt.mdifferentiableAt] at h0
      have hgu : mfderiv 𝓘(ℝ) (𝓡 2) (fun t => G' (u, t)) t (1 : ℝ) =
          (2 * π) • deriv (fun x => G (u, x)) (2 * π * t) := by
        rw [mfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
        exact one_smul ℝ _
      have h' := (site.contMDiffAt_capMap (hdom _)).2 (h0.trans (map_zero _).symm)
      exact himm u _ ((smul_eq_zero.1 (hgu.symm.trans h')).resolve_left Real.two_pi_pos.ne')
  obtain ⟨f, hf, hf'⟩ := exists_isIsotopicToIdIn_of_family o hH hfam hper'
    site.isOpen_belowOver fun u _ t => site.capMap_mem_belowOver (hdom _)
  refine ⟨f, hf, ?_⟩
  rw [← range_comp_two_pi_mul fun s => G (0, s), ← range_comp_two_pi_mul fun s => G (1, s),
    ← range_comp, ← range_comp, ← range_comp]
  exact congrArg range (funext hf')

/-- An isotopy supported below `y = 3` carries the circle that is slid to the pushed loop. -/
theorem exists_isotopy_to_pushed {d η : ℝ} (hp : IsPushParameter site.width d η) :
    ∃ f, IsIsotopicToIdIn (𝓡 2) site.belowOver f ∧
      f '' H.beta site.src =
        site.capMap '' (pushPoint d η '' range (capLoop site.width d)) := by
  set σ : ℝ → ℝ := fun u => 1 - Real.smoothTransition u with hσdef
  have hσ : ContDiff ℝ ∞ σ := contDiff_const.sub Real.smoothTransition.contDiff
  have hσI : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one u), by
      linarith [Real.smoothTransition.nonneg u, show σ u = 1 - Real.smoothTransition u from rfl]⟩
  obtain ⟨f, hf, himage⟩ := site.exists_isotopy_of_capFamily
    (G := fun p => capFamily site.width d η (σ p.1) p.2) (hp.contDiff_capFamily hσ)
    (fun p => hp.capFamily_mem_capDomain (hσI _) _)
    (fun u s => capFamily_periodic _ _ _ _ s) (fun u s t e => hp.capFamily_injective_mod (hσI u) e)
    fun u s => hp.deriv_capFamily_ne_zero (τ := σ u) s
  refine ⟨f, hf, ?_⟩
  simp only [hσdef, Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, sub_self,
    hp.capFamily_zero] at himage
  rw [← site.image_sphere_eq_beta_src, ← hp.range_capFamily_one, himage, ← range_comp,
    ← range_comp, ← range_comp]
  rfl

/-- The loops between the model loop and the capped loop, in the site. -/
def heightFamily (d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (loopX site.width p.2, loopStep site.width p.2 * ((1 - Real.smoothTransition p.1) * (5 / 2) +
    Real.smoothTransition p.1 * (3 - parabola site.width d p.2)))

omit [T2Space S] in
theorem heightFamily_bound {d : ℝ} (hd : IsCapParameter site.width d) (u s : ℝ) :
    5 / 2 ≤ (1 - Real.smoothTransition u) * (5 / 2) +
      Real.smoothTransition u * (3 - parabola site.width d s) ∧
    (1 - Real.smoothTransition u) * (5 / 2) +
      Real.smoothTransition u * (3 - parabola site.width d s) < 3 := by
  have h1 := parabola_pos site.width_pos site.width_le hd.pos s
  have h2 := parabola_le site.width_pos site.width_le hd s
  have h3 := Real.smoothTransition.nonneg u
  have h4 := Real.smoothTransition.le_one u
  have := site.width_le
  constructor <;> nlinarith

/-- An isotopy supported below `y = 3` carries the capped loop to the slid circle. -/
theorem exists_isotopy_to_slidCircle {d : ℝ} (hd : IsCapParameter site.width d) :
    ∃ f, IsIsotopicToIdIn (𝓡 2) site.belowOver f ∧
      f '' (site.capMap '' range (capLoop site.width d)) = site.slidCircle := by
  have hr := site.width_pos
  have hr' := site.width_le
  set G : ℝ × ℝ → ℝ × ℝ := fun p => site.heightFamily d (1 - p.1, 2 * π * p.2)
  have hL : ContDiff ℝ ∞ fun p : ℝ × ℝ => loopX site.width p.2 :=
    (contDiff_loop site.width).fst.comp contDiff_snd
  have hfam : ContDiff ℝ ∞ (site.heightFamily d) := hL.prodMk
    (((contDiff_loopStep site.width).comp contDiff_snd).mul
      (((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
        contDiff_const).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
          (contDiff_const.sub ((contDiff_const.div
            (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_loopAngle site.width)))
            fun s => (one_sub_cos_pos hr hr' s).ne').comp contDiff_snd)))))
  have hG : ContDiff ℝ ∞ G :=
    hfam.comp ((contDiff_const.sub contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
  have hdom : ∀ p, site.heightFamily d p ∈ bridgeDomain site.width ∩ {q | q.2 < 3} := by
    intro p
    obtain ⟨h1, h2⟩ := site.heightFamily_bound hd p.1 p.2
    obtain ⟨hS0, hS1⟩ := loopStep_mem site.width p.2
    refine ⟨?_, show _ * _ < (3 : ℝ) by nlinarith⟩
    by_cases h0 : loopY site.width p.2 = 0
    · refine Or.inl (show loopStep _ _ * _ < (1 : ℝ) from ?_)
      rw [loopY_eq] at h0
      rw [show loopStep site.width p.2 = 0 by linarith]
      simp
    by_cases h5 : loopY site.width p.2 = 5 / 2
    · refine Or.inr (Or.inl (show (2 : ℝ) < loopStep _ _ * _ from ?_))
      rw [loopY_eq] at h5
      rw [show loopStep site.width p.2 = 1 by linarith]
      linarith
    obtain ⟨n, hn⟩ := exists_abs_loopX_sub_lt hr hr' h0 h5
    exact Or.inr (Or.inr ⟨n, show |loopX _ _ - n| < _ by linarith⟩)
  have hH : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (site.map ∘ G) := fun p =>
    (site.contMDiffAt _ (hdom (1 - p.1, 2 * π * p.2)).1).comp p hG.contMDiff.contMDiffAt
  have hper : ∀ u t, site.map (G (u, t + 1)) = site.map (G (u, t)) := fun u t => by
    congr 1
    simp [G, heightFamily, mul_add, loopX, loopStep, parabola, loopAngle]
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, ∃ γ : SimpleClosedCurve (𝓡 2) S,
      ∀ t, γ t = (site.map ∘ G) (u, t) := by
    intro u _
    set c : ℝ → ℝ := fun s => (1 - Real.smoothTransition (1 - u)) * (5 / 2) +
      Real.smoothTransition (1 - u) * (3 - parabola site.width d s)
    refine ⟨{ toFun := fun t => site.map (G (u, t))
              contMDiff_toFun := hH.comp (contDiff_const.prodMk contDiff_id).contMDiff
              periodic := hper u
              injective_mod := fun s t e => ?_
              immersion := fun t => ?_ }, fun t => rfl⟩
    · obtain ⟨hy, n, hn⟩ := site.injective_mod _ (hdom _).1 _ (hdom _).1 e
      change loopStep _ (2 * π * s) * c _ = loopStep _ (2 * π * t) * c _ at hy
      change loopX _ (2 * π * t) = loopX _ (2 * π * s) + n at hn
      have hc : c (2 * π * t) = c (2 * π * s) := by
        simp only [c, parabola, loopAngle, hn]
        rw [show 2 * π * (loopX site.width (2 * π * s) + n) =
          2 * π * loopX site.width (2 * π * s) + n * (2 * π) by ring, Real.cos_add_int_mul_two_pi]
      rw [hc] at hy
      have hc0 : c (2 * π * s) ≠ 0 := by
        have := (site.heightFamily_bound hd (1 - u) (2 * π * s)).1
        exact ne_of_gt (by simp only [c]; linarith)
      obtain ⟨-, l, hl⟩ := loop_injective_mod hr hr' hn
        (by rw [loopY_eq, loopY_eq, mul_right_cancel₀ hc0 hy])
      exact ⟨l, mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [hl]; ring)⟩
    · set x := 2 * π * t
      have hg : HasDerivAt (fun t => G (u, t)) (deriv (fun t => G (u, t)) t) t :=
        ((hG.comp (contDiff_prodMk_right u)).differentiable (by simp) t).hasDerivAt
      intro h0
      change mfderiv 𝓘(ℝ) (𝓡 2) (site.map ∘ fun t => G (u, t)) t (1 : ℝ) = 0 at h0
      rw [mfderiv_comp t ((site.contMDiffAt _ (hdom _).1).mdifferentiableAt (by simp))
        hg.differentiableAt.mdifferentiableAt] at h0
      have hgu : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t => G (u, t)) t (1 : ℝ) =
          deriv (fun t => G (u, t)) t := by
        rw [mfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
        exact one_smul ℝ _
      have hz : deriv (fun t => G (u, t)) t = 0 :=
        hgu.symm.trans ((site.bijective_mfderiv _ (hdom _).1).1 (h0.trans (map_zero _).symm))
      rw [hz] at hg
      have hlin : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
        simpa using (hasDerivAt_id' t).const_mul (2 * π)
      have hX : HasDerivAt (loopX site.width) (amplitude site.width * Real.sin x) x :=
        (((Real.hasDerivAt_cos x).const_mul (amplitude site.width)).const_sub (1 / 2)).congr_deriv
          (by ring)
      have hX0 := (hX.comp t hlin).unique hg.fst
      have hs : Real.sin x = 0 := by
        have := amplitude_pos hr'
        simpa [this.ne', Real.pi_ne_zero] using hX0
      have hθ := hasDerivAt_loopAngle site.width x
      rw [hs, mul_zero] at hθ
      have hne := (one_sub_cos_pos hr hr' x).ne'
      have hP : HasDerivAt (parabola site.width d) 0 x :=
        ((hasDerivAt_const x d).div (hθ.cos.const_sub 1) hne).congr_deriv (by simp)
      have hc : HasDerivAt c 0 x := by
        simpa [c] using ((hP.const_sub 3).const_mul (Real.smoothTransition (1 - u))).const_add
          ((1 - Real.smoothTransition (1 - u)) * (5 / 2))
      have hY := (((hasDerivAt_loopStep site.width x).mul hc).comp t hlin).unique hg.snd
      rw [hs, mul_zero, zero_div, zero_add, mul_zero, add_zero,
        smoothTransition_hasDerivAt_half.deriv] at hY
      have hcos : Real.cos x ≠ 0 := fun hc' => by simpa [hs, hc'] using Real.sin_sq_add_cos_sq x
      have hc0 : c x ≠ 0 := by
        have := (site.heightFamily_bound hd (1 - u) x).1
        exact ne_of_gt (by simp only [c]; linarith)
      simp [hcos, hc0, hr.ne', Real.pi_ne_zero] at hY
  obtain ⟨f, hf, hf'⟩ := exists_isIsotopicToIdIn_of_family o hH hfam hper
    site.isOpen_belowOver fun u _ t => mem_image_of_mem site.map (hdom _)
  refine ⟨f, hf, ?_⟩
  rw [← range_comp_two_pi_mul (capLoop site.width d), ← range_comp, ← range_comp, slidCircle]
  refine congrArg range (funext fun t => ?_)
  have h := hf' t
  have e0 : site.map (G (0, t)) = site.capMap (capLoop site.width d (2 * π * t)) := by
    rw [capLoop, site.capMap_turnPolar (capRadius_mem hr hr' hd _).1]
    congr 1
    refine Prod.ext rfl ?_
    simp [G, heightFamily, capRadius]
    ring
  have e1 : site.map (G (1, t)) = site.slidParam t := by
    rw [slidParam]
    congr 1
    refine Prod.ext rfl ?_
    simp [G, heightFamily, loop, loopY_eq]
    ring
  simp only [comp_apply, e0, e1] at h ⊢
  exact h

end CurveSystem.SlideSite

end Canon.Floer.Heegaard

end
