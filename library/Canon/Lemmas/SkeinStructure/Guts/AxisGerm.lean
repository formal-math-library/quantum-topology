/-
A germ of a homeomorphism of the plane that keeps the axis, made linear.
-/
import Canon.Lemmas.Topology.HalfSpaceGerm
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Germs of plane homeomorphisms that keep an axis

A germ at the origin of a homeomorphism of the plane which keeps the real axis is, up to a motion
of the plane with small support which keeps the axis, a diagonal linear map: on the axis the germ
is monotone and is undone by a stretch, and then it is undone on each half-plane, where it fixes
the boundary.

## Main results

* `Topology.exists_isotopy_eventually_axis`: the motion.
-/

open Set Filter Topology Complex ComplexConjugate
open scoped unitInterval

noncomputable section

namespace Topology

/-- A continuous bijection of the plane that is the identity outside a compact set is a
homeomorphism. -/
theorem exists_homeomorph_of_compact_support {f : ℂ → ℂ} (hc : Continuous f)
    (hb : Function.Bijective f) {K : Set ℂ} (hK : IsCompact K) (hf : ∀ z ∉ K, f z = z) :
    ∃ e : ℂ ≃ₜ ℂ, ⇑e = f := by
  have ht : Tendsto f (cocompact ℂ) (cocompact ℂ) :=
    tendsto_id.congr' (Filter.mem_of_superset hK.compl_mem_cocompact fun z hz => (hf z hz).symm)
  exact ⟨(Equiv.ofBijective f hb).toHomeomorphOfContinuousClosed hc
    ((isProperMap_iff_tendsto_cocompact.2 ⟨hc, ht⟩).isClosedMap), rfl⟩

namespace AxisGerm

/-- The nearest point of `[-a, a]`. -/
private def clampTo (a x : ℝ) : ℝ :=
  max (-a) (min a x)

/-- A map of `[-a, a]` continued linearly to the identity outside `[-b, b]`. -/
private def stretch (β : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  x + (β (clampTo a x) - clampTo a x) * max 0 (1 - |x - clampTo a x| / (b - a))

variable {β : ℝ → ℝ} {a b : ℝ}

private theorem stretch_eq {x : ℝ} (ha : 0 < a) (hab : a < b) :
    (|x| ≤ a → stretch β a b x = β x) ∧
    (a ≤ x → x ≤ b → stretch β a b x = x + (β a - a) * (1 - (x - a) / (b - a))) ∧
    (-b ≤ x → x ≤ -a → stretch β a b x = x + (β (-a) + a) * (1 - (-a - x) / (b - a))) ∧
    (b ≤ |x| → stretch β a b x = x) := by
  have hba : 0 < b - a := sub_pos.2 hab
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h => ?_⟩
  · rw [abs_le] at h
    have : clampTo a x = x := by rw [clampTo, min_eq_right h.2, max_eq_right h.1]
    simp [stretch, this]
  · have : clampTo a x = a := by rw [clampTo, min_eq_left h1, max_eq_right (by linarith)]
    rw [stretch, this, abs_of_nonneg (sub_nonneg.2 h1), max_eq_right]
    rw [sub_nonneg, div_le_one hba]
    linarith
  · have : clampTo a x = -a := by rw [clampTo, min_eq_right (by linarith), max_eq_left h2]
    rw [stretch, this, sub_neg_eq_add, sub_neg_eq_add, abs_of_nonpos (by linarith), max_eq_right]
    · ring_nf
    · rw [sub_nonneg, div_le_one hba]
      linarith
  · have h' : b - a ≤ |x - clampTo a x| := by
      have : |clampTo a x| ≤ a :=
        abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      linarith [abs_sub_abs_le_abs_sub x (clampTo a x)]
    rw [stretch, max_eq_left (sub_nonpos.2 ((one_le_div hba).2 h')), mul_zero, add_zero]

private theorem strictMono_stretch (ha : 0 < a) (hab : a < b)
    (hm : StrictMonoOn β (Icc (-a) a)) (hb : β a < b) (hb' : -b < β (-a)) :
    StrictMono (stretch β a b) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have e := fun x => stretch_eq (β := β) (x := x) ha hab
  have m1 : StrictMonoOn (stretch β a b) (Iic (-b)) := fun x hx y hy hxy => by
    rw [(e x).2.2.2 (le_trans (le_neg_of_le_neg hx) (neg_le_abs x)),
      (e y).2.2.2 (le_trans (le_neg_of_le_neg hy) (neg_le_abs y))]
    exact hxy
  have m2 : StrictMonoOn (stretch β a b) (Icc (-b) (-a)) := fun x hx y hy hxy => by
    rw [(e x).2.2.1 hx.1 hx.2, (e y).2.2.1 hy.1 hy.2]
    have : 0 < (1 + (β (-a) + a) / (b - a)) * (y - x) := by
      refine mul_pos ?_ (sub_pos.2 hxy)
      rw [← neg_lt_iff_pos_add', lt_div_iff₀ hba]
      linarith
    have h : y + (β (-a) + a) * (1 - (-a - y) / (b - a)) -
        (x + (β (-a) + a) * (1 - (-a - x) / (b - a))) =
        (1 + (β (-a) + a) / (b - a)) * (y - x) := by
      field_simp
      ring
    linarith
  have m3 : StrictMonoOn (stretch β a b) (Icc (-a) a) := fun x hx y hy hxy => by
    rw [(e x).1 (abs_le.2 hx), (e y).1 (abs_le.2 hy)]
    exact hm hx hy hxy
  have m4 : StrictMonoOn (stretch β a b) (Icc a b) := fun x hx y hy hxy => by
    rw [(e x).2.1 hx.1 hx.2, (e y).2.1 hy.1 hy.2]
    have : 0 < (1 - (β a - a) / (b - a)) * (y - x) := by
      refine mul_pos ?_ (sub_pos.2 hxy)
      rw [sub_pos, div_lt_one hba]
      linarith
    have h : y + (β a - a) * (1 - (y - a) / (b - a)) -
        (x + (β a - a) * (1 - (x - a) / (b - a))) =
        (1 - (β a - a) / (b - a)) * (y - x) := by
      field_simp
      ring
    linarith
  have m5 : StrictMonoOn (stretch β a b) (Ici b) := fun x hx y hy hxy => by
    rw [(e x).2.2.2 (le_trans hx (le_abs_self x)), (e y).2.2.2 (le_trans hy (le_abs_self y))]
    exact hxy
  have g1 : IsGreatest (Iic (-b)) (-b) := isGreatest_Iic
  have l2 : IsLeast (Icc (-b) (-a)) (-b) := isLeast_Icc (by linarith)
  have u12 := m1.union m2 g1 l2
  rw [Iic_union_Icc_eq_Iic (by linarith : -b ≤ -a)] at u12
  have u123 := u12.union m3 isGreatest_Iic (isLeast_Icc (by linarith : -a ≤ a))
  rw [Iic_union_Icc_eq_Iic (by linarith : -a ≤ a)] at u123
  have u1234 := u123.union m4 isGreatest_Iic (isLeast_Icc hab.le)
  rw [Iic_union_Icc_eq_Iic hab.le] at u1234
  have u := u1234.union m5 isGreatest_Iic isLeast_Ici
  rw [Iic_union_Ici] at u
  exact strictMonoOn_univ.1 u

private theorem continuous_stretch (ha : 0 < a) (hc : ContinuousOn β (Icc (-a) a)) :
    Continuous (stretch β a b) := by
  have h1 : Continuous (clampTo a) := continuous_const.max (continuous_const.min continuous_id)
  have h2 : Continuous fun x => β (clampTo a x) := hc.comp_continuous h1 fun x =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  exact continuous_id.add ((h2.sub h1).mul (continuous_const.max
    (continuous_const.sub ((continuous_id.sub h1).abs.div_const _))))

/-- A monotone germ at the origin of a map of the axis is the end of a motion of the plane along
the lines parallel to the axis with small support. -/
private theorem exists_stretch {a r : ℝ} {β : ℝ → ℝ} (ha : 0 < a)
    (har : a < r) (hc : ContinuousOn β (Icc (-a) a)) (hm : StrictMonoOn β (Icc (-a) a))
    (hr : β a < r) (hr' : -r < β (-a)) :
    ∃ k : I → ℂ ≃ₜ ℂ, Continuous (fun p : I × ℂ => k p.1 p.2) ∧ k 0 = Homeomorph.refl ℂ ∧
      (∀ t z, (k t z).im = z.im) ∧ (∀ t z, r < |z.re| ∨ r < |z.im| → k t z = z) ∧
      ∀ z : ℂ, |z.re| ≤ a → |z.im| ≤ a → k 1 z = (β z.re : ℂ) + z.im * Complex.I := by
  set φ := stretch β a r
  have hφ : StrictMono φ := strictMono_stretch ha har hm hr hr'
  have hφc : Continuous φ := continuous_stretch ha hc
  have hφid : ∀ x, r ≤ |x| → φ x = x := fun x hx => (stretch_eq ha har).2.2.2 hx
  -- the share of the stretch at a height
  set share : I → ℝ → ℝ := fun t y => (t : ℝ) * max 0 (min 1 ((r - |y|) / (r - a))) with hshare
  have hshare01 : ∀ t y, share t y ∈ Icc (0 : ℝ) 1 := fun t y =>
    ⟨mul_nonneg t.2.1 (le_max_left _ _), mul_le_one₀ t.2.2 (le_max_left _ _)
      (max_le zero_le_one (min_le_left _ _))⟩
  have hshare0 : ∀ t y, r < |y| → share t y = 0 := fun t y hy => by
    have : (r - |y|) / (r - a) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simp [hshare, min_eq_right (this.trans zero_le_one), max_eq_left this]
  set f : I → ℂ → ℂ := fun t z =>
    ((z.re + share t z.im * (φ z.re - z.re) : ℝ) : ℂ) + z.im * Complex.I with hf
  have hre : ∀ t z, (f t z).re = z.re + share t z.im * (φ z.re - z.re) := fun t z => by simp [hf]
  have him : ∀ t z, (f t z).im = z.im := fun t z => by simp [hf]
  have hfc : Continuous fun p : I × ℂ => f p.1 p.2 := by
    have : Continuous fun p : I × ℂ => share p.1 p.2.im :=
      (continuous_subtype_val.comp continuous_fst).mul (continuous_const.max (continuous_const.min
        ((continuous_const.sub (Complex.continuous_im.comp continuous_snd).abs).div_const _)))
    exact (Complex.continuous_ofReal.comp ((Complex.continuous_re.comp continuous_snd).add
      (this.mul ((hφc.comp (Complex.continuous_re.comp continuous_snd)).sub
        (Complex.continuous_re.comp continuous_snd))))).add
      ((Complex.continuous_ofReal.comp (Complex.continuous_im.comp continuous_snd)).mul
        continuous_const)
  have hout : ∀ t z, r < |z.re| ∨ r < |z.im| → f t z = z := fun t z hz => by
    refine Complex.ext ?_ (him t z)
    rw [hre]
    rcases hz with h | h
    · simp [hφid _ h.le]
    · simp [hshare0 t _ h]
  have hline : ∀ s ∈ Icc (0 : ℝ) 1, StrictMono fun x => x + s * (φ x - x) := fun s hs x y hxy => by
    rcases hs.1.eq_or_lt with h | h
    · simp [← h, hxy]
    · have h1 : (1 - s) * x ≤ (1 - s) * y := mul_le_mul_of_nonneg_left hxy.le (by linarith [hs.2])
      have h2 : s * φ x < s * φ y := mul_lt_mul_of_pos_left (hφ hxy) h
      show x + s * (φ x - x) < y + s * (φ y - y)
      nlinarith
  have hbij : ∀ t, Function.Bijective (f t) := fun t => by
    refine ⟨fun z w h => ?_, fun w => ?_⟩
    · have hi : z.im = w.im := by rw [← him t z, h, him]
      refine Complex.ext ((hline _ (hshare01 t z.im)).injective ?_) hi
      show z.re + _ = w.re + _
      rw [← hre, h, hre, hi]
    · have hsurj : Function.Surjective fun x => x + share t w.im * (φ x - x) := by
        refine (continuous_id.add (continuous_const.mul (hφc.sub continuous_id))).surjective
          (tendsto_id.congr' ?_) (tendsto_id.congr' ?_)
        · filter_upwards [eventually_ge_atTop r] with x hx
          simp [hφid x (hx.trans (le_abs_self x))]
        · filter_upwards [eventually_le_atBot (-r)] with x hx
          simp [hφid x ((le_neg_of_le_neg hx).trans (neg_le_abs x))]
      obtain ⟨x, hx⟩ := hsurj w.re
      refine ⟨(x : ℂ) + w.im * Complex.I, Complex.ext ?_ (by simp [him])⟩
      rw [hre]
      simpa using hx
  have hK : IsCompact ((fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) '' Icc (-r) r ×ˢ Icc (-r) r)
      :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hft : ∀ t, Continuous (f t) := fun t => hfc.comp (Continuous.prodMk_right t)
  choose k hk using fun t => exists_homeomorph_of_compact_support (hft t) (hbij t) hK fun z hz => by
      refine hout t z ?_
      by_contra h
      push Not at h
      exact hz ⟨(z.re, z.im), ⟨abs_le.1 h.1, abs_le.1 h.2⟩, Complex.re_add_im z⟩
  refine ⟨k, ?_, Homeomorph.ext fun z => ?_, fun t z => ?_, fun t z hz => ?_, fun z h1 h2 => ?_⟩
  · simpa only [hk] using hfc
  · rw [hk]
    exact Complex.ext (by simp [hre, hshare]) (him 0 z)
  · rw [hk, him]
  · rw [hk, hout t z hz]
  · rw [hk]
    have : share 1 z.im = 1 := by
      have : 1 ≤ (r - |z.im|) / (r - a) := by rw [one_le_div (by linarith)]; linarith
      simp [hshare, min_eq_left this]
    refine Complex.ext ?_ (by simp [him])
    rw [hre, this, show φ z.re = β z.re from (stretch_eq ha har).1 h1]
    simp

end AxisGerm

/-- The point of the closed upper half-plane under a point of the plane. -/
private def upperPoint (z : ℂ) : ℝ × Ici (0 : ℝ) :=
  (z.re, ⟨max z.im 0, mem_Ici.2 (le_max_right _ _)⟩)

/-- The point of the plane of a point of the half-plane. -/
private def planePoint (x : ℝ × Ici (0 : ℝ)) : ℂ :=
  (x.1 : ℂ) + ((x.2 : ℝ) : ℂ) * Complex.I

private theorem planePoint_re (x : ℝ × Ici (0 : ℝ)) : (planePoint x).re = x.1 := by
  simp [planePoint]

private theorem planePoint_im (x : ℝ × Ici (0 : ℝ)) : (planePoint x).im = x.2 := by
  simp [planePoint]

private theorem planePoint_upperPoint {z : ℂ} (h : 0 ≤ z.im) : planePoint (upperPoint z) = z :=
  Complex.ext (by rw [planePoint_re]; rfl) (by rw [planePoint_im]; exact max_eq_left h)

private theorem upperPoint_planePoint (x : ℝ × Ici (0 : ℝ)) : upperPoint (planePoint x) = x :=
  Prod.ext (planePoint_re x) (Subtype.ext (by
    show max (planePoint x).im 0 = _
    rw [planePoint_im]
    exact max_eq_left x.2.2))

private theorem continuous_upperPoint : Continuous upperPoint :=
  Complex.continuous_re.prodMk ((Complex.continuous_im.max continuous_const).subtype_mk _)

private theorem continuous_planePoint : Continuous planePoint := by
  unfold planePoint
  fun_prop

/-- A germ fixing the axis and keeping the upper side is the end of a motion of the closed upper
half-plane that fixes the axis. -/
private theorem exists_upper (γ : OpenPartialHomeomorph ℂ ℂ) {N : Set ℂ} (hN : IsOpen N)
    (h0 : (0 : ℂ) ∈ N) (hNs : N ⊆ γ.source)
    (hfix : ∀ z ∈ N, z.im = 0 → γ z = z) (hup : ∀ z ∈ N, 0 ≤ z.im ↔ 0 ≤ (γ z).im)
    (hax : ∀ z ∈ N, (γ z).im = 0 → z.im = 0) {O : Set ℂ} (hO : O ∈ 𝓝 0) :
    ∃ H : I → (ℝ × Ici (0 : ℝ)) ≃ₜ (ℝ × Ici (0 : ℝ)),
      Continuous (fun p : I × (ℝ × Ici (0 : ℝ)) => H p.1 p.2) ∧ H 0 = Homeomorph.refl _ ∧
      (∀ t x, (x.2 : ℝ) = 0 → H t x = x) ∧
      (∃ K, IsCompact K ∧ planePoint '' K ⊆ O ∧ ∀ t, ∀ x ∉ K, H t x = x) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), 0 ≤ z.im → planePoint (H 1 (upperPoint z)) = γ z := by
  let G : OpenPartialHomeomorph (ℝ × Ici (0 : ℝ)) (ℝ × Ici (0 : ℝ)) :=
    { toFun := fun x => upperPoint (γ (planePoint x))
      invFun := fun x => upperPoint (γ.symm (planePoint x))
      source := planePoint ⁻¹' N
      target := planePoint ⁻¹' (γ.target ∩ γ.symm ⁻¹' N)
      map_source' := fun x hx => by
        have hp : 0 ≤ (γ (planePoint x)).im := (hup _ hx).1 (by rw [planePoint_im]; exact x.2.2)
        refine ⟨?_, ?_⟩
        · show planePoint (upperPoint (γ (planePoint x))) ∈ γ.target
          rw [planePoint_upperPoint hp]
          exact γ.map_source (hNs hx)
        · show γ.symm (planePoint (upperPoint (γ (planePoint x)))) ∈ N
          rwa [planePoint_upperPoint hp, γ.left_inv (hNs hx)]
      map_target' := fun x hx => by
        have hp : 0 ≤ (γ.symm (planePoint x)).im := (hup _ hx.2).2 (by
          rw [γ.right_inv hx.1, planePoint_im]; exact x.2.2)
        rw [mem_preimage, planePoint_upperPoint hp]
        exact hx.2
      left_inv' := fun x hx => by
        rw [planePoint_upperPoint ((hup _ hx).1 (by rw [planePoint_im]; exact x.2.2)),
          γ.left_inv (hNs hx), upperPoint_planePoint]
      right_inv' := fun x hx => by
        rw [planePoint_upperPoint ((hup _ hx.2).2 (by
            rw [γ.right_inv hx.1, planePoint_im]; exact x.2.2)),
          γ.right_inv hx.1, upperPoint_planePoint]
      open_source := hN.preimage continuous_planePoint
      open_target := (γ.isOpen_inter_preimage_symm hN).preimage continuous_planePoint
      continuousOn_toFun := continuous_upperPoint.comp_continuousOn
        (γ.continuousOn.comp continuous_planePoint.continuousOn fun x hx => hNs hx)
      continuousOn_invFun := continuous_upperPoint.comp_continuousOn
        (γ.continuousOn_symm.comp continuous_planePoint.continuousOn fun x hx => hx.1) }
  set e : ℝ × Ici (0 : ℝ) := ((0 : ℝ), ⟨0, self_mem_Ici⟩)
  have he0 : planePoint e = 0 := by simp [planePoint, e]
  have hes : e ∈ G.source := show planePoint e ∈ N by rwa [he0]
  have hfixG : ∀ x ∈ G.source, (x.2 : ℝ) = 0 → G x = x := fun x hx h => by
    show upperPoint (γ (planePoint x)) = x
    rw [hfix _ hx (by rw [planePoint_im, h]), upperPoint_planePoint]
  have hzeroG : ∀ x ∈ G.source, ((G x).2 : ℝ) = 0 → (x.2 : ℝ) = 0 := fun x hx h => by
    have hp : 0 ≤ (γ (planePoint x)).im := (hup _ hx).1 (by rw [planePoint_im]; exact x.2.2)
    rw [← planePoint_im x]
    exact hax _ hx (le_antisymm ((le_max_left _ 0).trans_eq h) hp)
  have hGe : G e = e := hfixG e hes rfl
  obtain ⟨H, hHc, hH0, hHfix, ⟨K, hK, hKO, hHout⟩, hHinv⟩ :=
    exists_isotopy_eventually_inverse G.symm (e := (0 : ℝ))
      (show e ∈ G.target from hGe ▸ G.map_source hes)
      (fun x hx h => by
        have h' : ((G.symm x).2 : ℝ) = 0 :=
          hzeroG _ (G.map_target hx) (by rw [G.right_inv hx]; exact h)
        have h'' := hfixG _ (G.map_target hx) h'
        rw [G.right_inv hx] at h''
        exact h''.symm)
      (fun x hx h => by
        have h'' := hfixG _ (G.map_target hx) h
        rw [G.right_inv hx] at h''
        exact h''.symm ▸ h)
      (continuous_planePoint.continuousAt.preimage_mem_nhds
          (show O ∈ 𝓝 (planePoint e) from he0.symm ▸ hO))
  refine ⟨H, hHc, hH0, hHfix, ⟨K, hK, image_subset_iff.2 hKO, hHout⟩, ?_⟩
  have hev : ∀ᶠ x in 𝓝 e, x ∈ G.source ∧ H 1 x = G x := by
    filter_upwards [G.open_source.mem_nhds hes,
      (show Tendsto G (𝓝 e) (𝓝 e) from (G.continuousAt hes).tendsto.trans_eq
          (by rw [hGe])).eventually
        hHinv] with x hx h
    exact ⟨hx, by rwa [G.left_inv hx] at h⟩
  have hcont : Tendsto upperPoint (𝓝 (0 : ℂ)) (𝓝 e) := by
    have := continuous_upperPoint.tendsto (0 : ℂ)
    rwa [show upperPoint 0 = e by
      rw [← he0, upperPoint_planePoint]] at this
  filter_upwards [hcont.eventually hev, hN.mem_nhds h0] with z hz hzN h
  rw [hz.2]
  show planePoint (upperPoint (γ (planePoint (upperPoint z)))) = γ z
  rw [planePoint_upperPoint h, planePoint_upperPoint ((hup z hzN).1 h)]

/-- **A germ of the plane that keeps the axis is linear up to a motion that keeps the axis.** -/
theorem exists_isotopy_eventually_axis (γ : OpenPartialHomeomorph ℂ ℂ) (hs : (0 : ℂ) ∈ γ.source)
    (h0 : γ 0 = 0) (hax : ∀ᶠ z in 𝓝 (0 : ℂ), (γ z).im = 0 ↔ z.im = 0)
    {O : Set ℂ} (hO : O ∈ 𝓝 (0 : ℂ)) :
    ∃ (A : ℂ ≃L[ℝ] ℂ) (k : I → ℂ ≃ₜ ℂ), (∀ z, (A z).im = 0 ↔ z.im = 0) ∧
      Continuous (fun p : I × ℂ => k p.1 p.2) ∧ k 0 = Homeomorph.refl ℂ ∧
      (∀ t z, (k t z).im = 0 ↔ z.im = 0) ∧
      (∃ K, IsCompact K ∧ K ⊆ O ∧ ∀ t, ∀ z ∉ K, k t z = z) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), k 1 (A z) = γ z := by
  -- a square in the domain
  obtain ⟨a₁, ha₁, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((γ.open_source.eventually_mem hs).and hax)
  have hseg : ∀ x : ℝ, |x| < a₁ → (x : ℂ) ∈ γ.source ∧ (γ x).im = 0 := fun x hx => by
    have := hball x (by simpa using hx)
    exact ⟨this.1, this.2.2 (Complex.ofReal_im x)⟩
  set f : ℝ → ℝ := fun x => (γ x).re with hf
  have hfc : ContinuousOn f (Icc (-(a₁ / 2)) (a₁ / 2)) :=
    Complex.continuous_re.comp_continuousOn (γ.continuousOn.comp
      Complex.continuous_ofReal.continuousOn fun x hx =>
        (hseg x (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])).1)
  have hfi : InjOn f (Icc (-(a₁ / 2)) (a₁ / 2)) := fun x hx y hy h => by
    obtain ⟨hx1, hx2⟩ := hseg x (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
    obtain ⟨hy1, hy2⟩ := hseg y (by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2])
    exact Complex.ofReal_injective (γ.injOn hx1 hy1 (Complex.ext h (hx2.trans hy2.symm)))
  obtain ⟨ε, hε, hmono⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      StrictMonoOn (fun x => f (ε * x)) (Icc (-(a₁ / 2)) (a₁ / 2)) := by
    rcases hfc.strictMonoOn_of_injOn_Icc' (by linarith) hfi with h | h
    · exact ⟨1, .inl rfl, by simpa using h⟩
    · refine ⟨-1, .inr rfl, fun x hx y hy hxy => ?_⟩
      simp only [neg_one_mul]
      exact h ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
        (neg_lt_neg hxy)
  have hεmem : ∀ {c x : ℝ}, x ∈ Icc (-c) c → ε * x ∈ Icc (-c) c := fun {c x} hx => by
    rcases hε with rfl | rfl
    · simpa using hx
    · exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  set β : ℝ → ℝ := fun x => f (ε * x) with hβ
  have hβc : ContinuousOn β (Icc (-(a₁ / 2)) (a₁ / 2)) :=
    hfc.comp (continuous_const.mul continuous_id).continuousOn fun x hx => hεmem hx
  have hβ0 : β 0 = 0 := by simp [hβ, hf, h0]
  -- the room for the supports
  obtain ⟨ρ, hρ, hρO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hO
  obtain ⟨r, hr, hrρ⟩ : ∃ r > 0, 2 * r ≤ ρ := ⟨ρ / 2, by linarith, by linarith⟩
  obtain ⟨a, ha, har, haa, hsmall⟩ : ∃ a > 0, a < r ∧ a ≤ a₁ / 2 ∧
      ∀ x, |x| ≤ a → |β x| < r := by
    have hcont := hβc.continuousAt (Icc_mem_nhds (by linarith : -(a₁ / 2) < 0) (by linarith))
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hδr⟩ := hcont r hr
    refine ⟨min (δ / 2) (min (r / 2) (a₁ / 2)), lt_min (by linarith) (lt_min (by linarith)
      (by linarith)), ?_, (min_le_right _ _).trans (min_le_right _ _), fun x hx => ?_⟩
    · linarith [(min_le_right (δ / 2) (min (r / 2) (a₁ / 2))).trans (min_le_left _ _)]
    · have := hδr (x := x) (by
        rw [Real.dist_eq, sub_zero]
        linarith [min_le_left (δ / 2) (min (r / 2) (a₁ / 2))])
      rwa [hβ0, Real.dist_eq, sub_zero] at this
  obtain ⟨k₁, hk₁c, hk₁0, hk₁im, hk₁out, hk₁β⟩ := AxisGerm.exists_stretch ha har
    (hβc.mono (Icc_subset_Icc (by linarith) haa))
    (hmono.mono (Icc_subset_Icc (by linarith) haa))
    (lt_of_abs_lt (hsmall a (abs_of_pos ha).le))
    (neg_lt_of_abs_lt (hsmall (-a) (by rw [abs_neg, abs_of_pos ha])))
  -- the sides
  set N₀ : Set ℂ := Metric.ball 0 a
  have hN₀ : ∀ z ∈ N₀, z ∈ γ.source ∧ ((γ z).im = 0 ↔ z.im = 0) := fun z hz =>
    hball z (Metric.ball_subset_ball (by linarith) hz)
  obtain ⟨δ, hδ, hside⟩ : ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧
      ∀ z ∈ N₀, z.im ≠ 0 → 0 < δ * z.im * (γ z).im := by
    have hne : ∀ z ∈ N₀, z.im ≠ 0 → (γ z).im ≠ 0 := fun z hz h h' => h ((hN₀ z hz).2.1 h')
    have hsign : ∀ U ⊆ N₀, IsPreconnected U → (∀ z ∈ U, z.im ≠ 0) →
        (∀ z ∈ U, 0 < (γ z).im) ∨ ∀ z ∈ U, (γ z).im < 0 := fun U hU hUc hUne => by
      have hc : IsPreconnected ((fun z => (γ z).im) '' U) := hUc.image _
        (Complex.continuous_im.comp_continuousOn (γ.continuousOn.mono fun z hz =>
            (hN₀ z (hU hz)).1))
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨z, hz, hz'⟩, w, hw, hw'⟩ := hcon
      obtain ⟨u, hu, hu'⟩ := hc.ordConnected.out ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩
        (show (0 : ℝ) ∈ Icc (γ z).im (γ w).im from ⟨hz', hw'⟩)
      exact hne u (hU hu) (hUne u hu) hu'
    -- a small vertical segment about the origin meets the images of both halves
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 ((γ.isOpen_image_of_subset_source
      Metric.isOpen_ball fun z hz => (hN₀ z hz).1).mem_nhds
        (show (0 : ℂ) ∈ γ '' N₀ from ⟨0, Metric.mem_ball_self ha, h0⟩))
    have hpt : ∀ s : ℝ, |s| = η / 2 → ∃ z ∈ N₀, z.im ≠ 0 ∧ (γ z).im = s := fun s hs => by
      obtain ⟨z, hz, hzs⟩ := hball (show (s : ℂ) * Complex.I ∈ Metric.ball 0 η by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          mul_one, hs]
        linarith)
      refine ⟨z, hz, fun h => ?_, by simp [hzs]⟩
      have := (hN₀ z hz).2.2 h
      rw [hzs] at this
      simp at this
      rw [this, abs_zero] at hs
      linarith
    obtain ⟨p, hp, hp0, hps⟩ := hpt (η / 2) (abs_of_pos (by linarith))
    obtain ⟨q, hq, hq0, hqs⟩ := hpt (-(η / 2)) (by rw [abs_neg, abs_of_pos (by linarith)])
    have hu := hsign (N₀ ∩ {z | 0 < z.im}) inter_subset_left
      ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected fun z hz => ne_of_gt hz.2
    have hl := hsign (N₀ ∩ {z | z.im < 0}) inter_subset_left
      ((convex_ball _ _).inter (convex_halfSpace_im_lt 0)).isPreconnected fun z hz => ne_of_lt hz.2
    have hhalf : ∀ z ∈ N₀, z.im ≠ 0 →
        z ∈ N₀ ∩ {z | 0 < z.im} ∨ z ∈ N₀ ∩ {z | z.im < 0} := fun z hz h =>
      (lt_or_gt_of_ne h).elim (fun h => .inr ⟨hz, h⟩) fun h => .inl ⟨hz, h⟩
    rcases hu with hu | hu <;> rcases hl with hl | hl
    · have := (hhalf q hq hq0).elim (hu q) (hl q)
      linarith
    · refine ⟨1, .inl rfl, fun z hz h => (hhalf z hz h).elim (fun h => ?_) fun h => ?_⟩
      · exact mul_pos (by linarith [h.2.out]) (hu z h)
      · exact mul_pos_of_neg_of_neg (by linarith [h.2.out]) (hl z h)
    · refine ⟨-1, .inr rfl, fun z hz h => (hhalf z hz h).elim (fun h => ?_) fun h => ?_⟩
      · exact mul_pos_of_neg_of_neg (by linarith [h.2.out]) (hu z h)
      · exact mul_pos (by linarith [h.2.out]) (hl z h)
    · have := (hhalf p hp hp0).elim (hu p) (hl p)
      linarith
  -- the diagonal map
  let A : ℂ ≃L[ℝ] ℂ := ((LinearEquiv.ofInvolutive
    { toFun := fun z : ℂ => ((ε * z.re : ℝ) : ℂ) + ((δ * z.im : ℝ) : ℂ) * Complex.I
      map_add' := fun z w => by apply Complex.ext <;> simp <;> ring
      map_smul' := fun c z => by apply Complex.ext <;> simp <;> ring }
    fun z => by
      apply Complex.ext <;> simp
      · rcases hε with rfl | rfl <;> ring
      · rcases hδ with rfl | rfl <;> ring)).toContinuousLinearEquiv
  have hAre : ∀ z, (A z).re = ε * z.re := fun z => by simp [A]
  have hAim : ∀ z, (A z).im = δ * z.im := fun z => by simp [A]
  have hAA : ∀ z, A (A z) = z := fun z => by
    apply Complex.ext
    · rw [hAre, hAre]; rcases hε with rfl | rfl <;> ring
    · rw [hAim, hAim]; rcases hδ with rfl | rfl <;> ring
  have hAax : ∀ z, (A z).im = 0 ↔ z.im = 0 := fun z => by
    rw [hAim]; rcases hδ with rfl | rfl <;> simp
  -- the germ with the axis fixed and the sides kept
  let γ' : OpenPartialHomeomorph ℂ ℂ :=
    (A.toHomeomorph.transOpenPartialHomeomorph γ).transHomeomorph (k₁ 1).symm
  have hγ' : ∀ z, γ' z = (k₁ 1).symm (γ (A z)) := fun z => rfl
  have hγ's : ∀ z, z ∈ γ'.source ↔ A z ∈ γ.source := fun z => by simp [γ']
  have hk₁s : ∀ w, ((k₁ 1).symm w).im = w.im := fun w => by
    rw [← hk₁im 1 ((k₁ 1).symm w), Homeomorph.apply_symm_apply]
  set N : Set ℂ := A ⁻¹' N₀ ∩ N₀ with hNdef
  have hA0 : A (0 : ℂ) = 0 := map_zero A
  have h0N : (0 : ℂ) ∈ N := ⟨show A 0 ∈ N₀ by rw [hA0]; exact Metric.mem_ball_self ha,
    Metric.mem_ball_self ha⟩
  have hNo : IsOpen N := (Metric.isOpen_ball.preimage A.continuous).inter Metric.isOpen_ball
  have hNs : N ⊆ γ'.source := fun z hz => (hγ's z).2 (hN₀ _ hz.1).1
  have hfix : ∀ z ∈ N, z.im = 0 → γ' z = z := fun z hz hi => by
    have hzre : |z.re| ≤ a :=
      (Complex.abs_re_le_norm z).trans (mem_ball_zero_iff.1 hz.2).le
    have hAz : A z = ((ε * z.re : ℝ) : ℂ) :=
      Complex.ext (by rw [hAre]; simp) (by rw [hAim, hi]; simp)
    rw [hγ', Homeomorph.symm_apply_eq, hk₁β z hzre (by simpa [hi] using ha.le)]
    refine Complex.ext (by simp [hβ, hf, hAz]) ?_
    simpa [hi] using (hN₀ _ hz.1).2.2 (by rw [hAim, hi, mul_zero])
  have hsides : ∀ z ∈ N, z.im ≠ 0 → 0 < z.im * (γ' z).im := fun z hz hzi => by
    have h := hside _ hz.1 (show (A z).im ≠ 0 from fun h => hzi ((hAax z).1 h))
    rw [hAim] at h
    rw [hγ', hk₁s]
    rcases hδ with rfl | rfl <;> linarith
  have hup : ∀ z ∈ N, 0 ≤ z.im ↔ 0 ≤ (γ' z).im := fun z hz => by
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact iff_of_false h.not_ge (neg_of_mul_pos_right (hsides z hz h.ne) h.le).not_ge
    · rw [hfix z hz h]
    · exact iff_of_true h.le (pos_of_mul_pos_right (hsides z hz h.ne') h.le).le
  have hax' : ∀ z ∈ N, (γ' z).im = 0 → z.im = 0 := fun z hz h => by
    by_contra h'
    simpa [h] using hsides z hz h'
  -- the same seen from below
  let conjH : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph
  let γ'' : OpenPartialHomeomorph ℂ ℂ :=
    (conjH.transOpenPartialHomeomorph γ').transHomeomorph conjH
  have hγ'' : ∀ z, γ'' z = conj (γ' (conj z)) := fun z => rfl
  set N' : Set ℂ := conj ⁻¹' N with hN'
  set O' : Set ℂ := Metric.closedBall 0 r
  have hr0 : O' ∈ 𝓝 (0 : ℂ) := Metric.closedBall_mem_nhds 0 hr
  obtain ⟨H, hHc, hH0, hHfix, ⟨KH, hKH, hKHO, hHout⟩, hH1⟩ :=
    exists_upper γ' hNo h0N hNs hfix hup hax' hr0
  obtain ⟨L, hLc, hL0, hLfix, ⟨KL, hKL, hKLO, hLout⟩, hL1⟩ :=
    exists_upper γ'' (hNo.preimage Complex.continuous_conj) (show conj (0 : ℂ) ∈ N by simpa)
      (fun z hz => by simpa [γ'', conjH] using hNs hz)
      (fun z hz h => by
        rw [hγ'', hfix _ hz (by simp [h]), Complex.conj_conj])
      (fun z hz => by
        rcases eq_or_ne z.im 0 with h | h
        · rw [hγ'', hfix _ hz (by simp [h]), Complex.conj_conj]
        · have h' := hsides _ hz (by simpa using h)
          simp only [Complex.conj_im] at h'
          rw [hγ'', Complex.conj_im]
          exact ⟨fun h0 => by nlinarith, fun h0 => by nlinarith⟩)
      (fun z hz h => by simpa using hax' _ hz (by simpa [hγ''] using h)) hr0
  -- the two halves together
  set g : I → ℂ → ℂ := fun t z =>
    if 0 ≤ z.im then planePoint (H t (upperPoint z))
    else conj (planePoint (L t (upperPoint (conj z)))) with hg
  have hax₀ : ∀ t z, z.im = 0 → planePoint (H t (upperPoint z)) = z ∧
      conj (planePoint (L t (upperPoint (conj z)))) = z := fun t z h => by
    rw [hHfix t _ (max_eq_right h.le), hLfix t _ (max_eq_right (by simp [h])),
      planePoint_upperPoint h.ge, planePoint_upperPoint (by simp [h]), Complex.conj_conj]
    exact ⟨rfl, rfl⟩
  have hlow : ∀ t z, z.im ≤ 0 → g t z = conj (planePoint (L t (upperPoint (conj z)))) :=
    fun t z h => by
      simp only [hg]
      split_ifs with h'
      · rw [(hax₀ t z (le_antisymm h h')).1, (hax₀ t z (le_antisymm h h')).2]
      · rfl
  have hgc : Continuous fun p : I × ℂ => g p.1 p.2 := by
    refine Continuous.if_le
      (f' := fun p : I × ℂ => planePoint (H p.1 (upperPoint p.2)))
      (continuous_planePoint.comp (hHc.comp (continuous_fst.prodMk
        (continuous_upperPoint.comp continuous_snd))))
      (Complex.continuous_conj.comp (continuous_planePoint.comp (hLc.comp (continuous_fst.prodMk
        (continuous_upperPoint.comp (Complex.continuous_conj.comp continuous_snd))))))
      continuous_const (Complex.continuous_im.comp continuous_snd) fun p hp => ?_
    rw [(hax₀ p.1 p.2 hp.symm).1]
    exact (hax₀ p.1 p.2 hp.symm).2.symm
  have hzero : ∀ (G : (ℝ × Ici (0 : ℝ)) ≃ₜ (ℝ × Ici (0 : ℝ))),
      (∀ x, (x.2 : ℝ) = 0 → G x = x) → ∀ x, ((G x).2 : ℝ) = 0 ↔ (x.2 : ℝ) = 0 := fun G hG x =>
    ⟨fun h => by rwa [G.injective (hG _ h)] at h, fun h => by rwa [hG x h]⟩
  have hgim : ∀ t z, (g t z).im = 0 ↔ z.im = 0 := fun t z => by
    simp only [hg]
    split_ifs with h
    · rw [planePoint_im, hzero _ (hHfix t)]
      show max z.im 0 = 0 ↔ _
      rw [max_eq_left h]
    · rw [Complex.conj_im, neg_eq_zero, planePoint_im, hzero _ (hLfix t)]
      show max (conj z).im 0 = 0 ↔ _
      rw [max_eq_left (by simp; linarith), Complex.conj_im, neg_eq_zero]
  have hgside : ∀ t z, 0 ≤ (g t z).im ↔ 0 ≤ z.im := fun t z => by
    constructor
    · intro h
      by_contra h'
      rw [hlow t z (le_of_not_ge h'), Complex.conj_im, neg_nonneg, planePoint_im] at h
      have h0 := (hzero _ (hLfix t) _).1 (le_antisymm h (L t _).2.2)
      replace h0 : max (conj z).im 0 = 0 := h0
      rw [max_eq_left (by simp; linarith [le_of_not_ge h'])] at h0
      simp at h0
      exact h' h0.ge
    · intro h
      simp only [hg, if_pos h, planePoint_im]
      exact (H t _).2.2
  have hgb : ∀ t, Function.Bijective (g t) := fun t => by
    refine ⟨fun z w h => ?_, fun w => ?_⟩
    · have hzw : 0 ≤ z.im ↔ 0 ≤ w.im := by rw [← hgside t z, h, hgside]
      by_cases hz : 0 ≤ z.im
      · simp only [hg, if_pos hz, if_pos (hzw.1 hz)] at h
        have h := congrArg upperPoint h
        rw [upperPoint_planePoint, upperPoint_planePoint] at h
        have h := congrArg planePoint ((H t).injective h)
        rwa [planePoint_upperPoint hz, planePoint_upperPoint (hzw.1 hz)] at h
      · have hw := hzw.not.1 hz
        simp only [hg, if_neg hz, if_neg hw] at h
        have h := congrArg upperPoint ((starRingEnd ℂ).injective h)
        rw [upperPoint_planePoint, upperPoint_planePoint] at h
        have h := congrArg planePoint ((L t).injective h)
        rw [planePoint_upperPoint (by simp; linarith), planePoint_upperPoint (by simp; linarith)]
            at h
        exact (starRingEnd ℂ).injective h
    · by_cases hw : 0 ≤ w.im
      · refine ⟨planePoint ((H t).symm (upperPoint w)), ?_⟩
        simp only [hg, if_pos ((planePoint_im _).symm ▸ ((H t).symm (upperPoint w)).2.2 :
          0 ≤ (planePoint ((H t).symm (upperPoint w))).im)]
        rw [upperPoint_planePoint, Homeomorph.apply_symm_apply, planePoint_upperPoint hw]
      · refine ⟨conj (planePoint ((L t).symm (upperPoint (conj w)))), ?_⟩
        rw [hlow t _ (by rw [Complex.conj_im, planePoint_im]; linarith [((L t).symm (upperPoint
            (conj w))).2.2.out]),
          Complex.conj_conj, upperPoint_planePoint, Homeomorph.apply_symm_apply,
          planePoint_upperPoint (by simp; linarith), Complex.conj_conj]
  have hgout : ∀ t z, r < ‖z‖ → g t z = z := fun t z hz => by
    have key : ∀ {K : Set (ℝ × Ici (0 : ℝ))} {w : ℂ}, planePoint '' K ⊆ O' → 0 ≤ w.im →
        r < ‖w‖ → upperPoint w ∉ K := fun {K w} hK hwi hw hm => by
      have := mem_closedBall_zero_iff.1 (hK ⟨_, hm, planePoint_upperPoint hwi⟩)
      linarith
    simp only [hg]
    split_ifs with h
    · rw [hHout t _ (key hKHO h hz), planePoint_upperPoint h]
    · rw [hLout t _ (key hKLO (by simp; linarith) (by rwa [Complex.norm_conj])),
        planePoint_upperPoint (by simp; linarith), Complex.conj_conj]
  have hgt : ∀ t, Continuous (g t) := fun t => hgc.comp (Continuous.prodMk_right t)
  choose k₂ hk₂ using fun t => exists_homeomorph_of_compact_support (hgt t) (hgb t)
      (isCompact_closedBall (0 : ℂ) r)
    fun z hz => hgout t z (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h))
  have hk₂c : Continuous fun p : I × ℂ => k₂ p.1 p.2 := by simpa only [hk₂] using hgc
  refine ⟨A, fun t => (k₂ t).trans (k₁ t), hAax,
    hk₁c.comp (continuous_fst.prodMk hk₂c), ?_, fun t z => ?_, ⟨Metric.closedBall 0 ρ,
    isCompact_closedBall _ _, hρO, fun t z hz => ?_⟩, ?_⟩
  · ext z
    show k₁ 0 (k₂ 0 z) = z
    rw [hk₂, hk₁0, hg]
    by_cases h : 0 ≤ z.im
    · simp [h, hH0, planePoint_upperPoint h]
    · simp [h, hL0, planePoint_upperPoint (show 0 ≤ (conj z).im by simp; linarith)]
  · show (k₁ t (k₂ t z)).im = 0 ↔ _
    rw [hk₁im, hk₂, hgim]
  · have hz' : ρ < ‖z‖ := not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)
    show k₁ t (k₂ t z) = z
    rw [hk₂, hgout t z (by linarith), hk₁out t z ?_]
    by_contra h
    push Not at h
    linarith [Complex.norm_le_abs_re_add_abs_im z]
  · have hconj : Tendsto (fun z : ℂ => conj z) (𝓝 0) (𝓝 0) :=
      Complex.continuous_conj.tendsto' 0 0 (by simp)
    have hA : Tendsto A (𝓝 0) (𝓝 0) := A.continuous.tendsto' 0 0 hA0
    filter_upwards [hA.eventually hH1, (hconj.comp hA).eventually hL1] with z h1 h2
    show k₁ 1 (k₂ 1 (A z)) = γ z
    rw [hk₂]
    have : g 1 (A z) = γ' (A z) := by
      simp only [hg]
      split_ifs with h
      · exact h1 h
      · simp only [Function.comp_apply] at h2
        rw [h2 (by simp; linarith), hγ'', Complex.conj_conj, Complex.conj_conj]
    rw [this, hγ', hAA, Homeomorph.apply_symm_apply]

end Topology
