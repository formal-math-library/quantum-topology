/-
Coordinates of a picture lifted to the parameters of strands across a strip.
-/
import Canon.Lemmas.Skein.StripPicture
import Canon.Skein.MulticurveLinkRelations

/-!
# Pictures of strands across a strip

A picture of a link of strands across a strip is lifted to their parameters: over an interval in
which a path of the picture has no tangency with itself, the strand is one, the parameter is
continuous and strictly monotone, and the velocities keep their relation.

* `Skein.StripModel.StripPaths.exists_monotone_lift`
-/

open Set
open scoped Manifold ContDiff

namespace Skein.StripModel.StripPaths

open HomotopicMulticurves MulticurveLink CrossingModel

noncomputable section

attribute [local instance] Complex.finrank_real_complex_fact

variable {m : ℕ} (P : StripPaths m)

/-- The strand `k` passes through `p` at the parameter `u` along the line of `v`. -/
def LiftsTo (p v : ℂ) (k : Fin m) (u : ℝ) : Prop :=
  |u| ≤ 3 ∧ P.path k u = p ∧ (starRingEnd ℂ v * deriv (P.path k) u).im = 0

variable {P}

/-- A vector on the line of a velocity is a multiple of it. -/
theorem exists_smul_of_im_eq_zero {v w : ℂ} (hw : w ≠ 0) (h : (starRingEnd ℂ v * w).im = 0) :
    ∃ c : ℝ, v = c • w := by
  refine ⟨(v / w).re, ?_⟩
  have h0 : (v / w).im = 0 := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h
    rw [Complex.div_im, ← sub_div, div_eq_zero_iff]
    left; linarith
  rw [Complex.real_smul, show (((v / w).re : ℝ) : ℂ) = v / w from Complex.ext rfl h0.symm,
    div_mul_cancel₀ _ hw]

/-- A line passes through a point of the strand at one parameter only. -/
theorem LiftsTo.unique {p v : ℂ} {k k' : Fin m} {u u' : ℝ} (hv : v ≠ 0)
    (h : P.LiftsTo p v k u) (h' : P.LiftsTo p v k' u') : k = k' ∧ u = u' := by
  suffices (k, u) = (k', u') from Prod.ext_iff.1 this
  by_contra hne
  refine (P.meet k k' u u' h.1 h'.1 (h.2.1.trans h'.2.1.symm) hne).2.2 ?_
  obtain ⟨c, hc⟩ := exists_smul_of_im_eq_zero (P.immersed k u) h.2.2
  have hc0 : c ≠ 0 := fun e => hv (by rw [hc, e, zero_smul])
  have h2 := h'.2.2
  rw [hc, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_left hc0

open Classical in
/-- The parameter of a strand with a given direction lifts it. -/
theorem liftsTo_of_hasDirection {p v : ℂ} {a : P.link.curves × ℝ}
    (h : P.link.HasDirection p a v) : P.LiftsTo p v (P.index a.1) (param a.2) := by
  obtain ⟨ha, hv, hray⟩ := h
  obtain ⟨h1, h2⟩ := P.mem_strands ha
  obtain rfl : p = P.path (P.index a.1) (param a.2) := h2.symm
  refine ⟨abs_param_le h1, rfl, ?_⟩
  have h0 : a.1.1.outward a.2 = (if a.2 = 1 then (-6 : ℝ) else 6) •
      deriv (P.path (P.index a.1)) (param a.2) := by
    rw [← P.arc_index a.1, P.outward_arc _ h1]
  have key : ∀ r : ℝ, r ≠ 0 → SameRay ℝ v (r • deriv (P.path (P.index a.1)) (param a.2)) →
      (starRingEnd ℂ v * deriv (P.path (P.index a.1)) (param a.2)).im = 0 := by
    intro r hr h
    obtain ⟨s, -, hs⟩ := h.exists_pos_left hv (smul_ne_zero hr (P.immersed _ _))
    have h1 : deriv (P.path (P.index a.1)) (param a.2) = (r⁻¹ * s) • v := by
      rw [mul_smul, hs, inv_smul_smul₀ hr]
    rw [h1, Complex.real_smul, mul_left_comm, Complex.im_ofReal_mul]
    simp [mul_comm]
  rcases hray with h | ⟨-, h⟩ <;> rw [h0] at h
  · exact key _ (by split_ifs <;> norm_num) h
  · rw [← neg_smul] at h
    exact key _ (by split_ifs <;> norm_num) h

variable {e : PartialEquiv ℂ ℂ} {o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ} {n : ℕ}
  {γ : Fin n → ℝ → ℂ} {h : Fin n → ℝ → ℝ}

/-- The velocity of a path of the picture, carried to the plane of the link. -/
def carried (e : PartialEquiv ℂ ℂ) (z v : ℂ) : ℂ :=
  mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm e.target z v

open Classical in
/-- Over the coordinates each passage of the picture has a strand in its direction. -/
theorem exists_hasDirection (hX : P.link.HasPicture e (fun _ => univ) γ h) (i : Fin n) {t : ℝ}
    (ht : γ i t ∈ e.target) :
    ∃ a, P.link.HasDirection (e.symm (γ i t)) a (carried e (γ i t) (deriv (γ i) t)) := by
  obtain ⟨a, -, ha, -⟩ := (hX.2 i i t (mem_univ t) t (mem_univ t) rfl ht).2 le_rfl
  exact ⟨a, (iff_of_eq (congrArg (fun x => P.link.HasDirection (e.symm (γ i t)) a
    (carried e (γ i t) x)) (congrFun (derivWithin_univ (f := γ i)) t))).1 ha⟩

open Classical in
/-- Two passages of the picture through one point are ordered as their lifts are. -/
theorem height_le_iff (hX : P.link.HasPicture e (fun _ => univ) γ h) {i j : Fin n} {t t' u u' : ℝ}
    {k k' : Fin m}
    (he : γ i t = γ j t') (ht : γ i t ∈ e.target)
    (hu : P.LiftsTo (e.symm (γ i t)) (carried e (γ i t) (deriv (γ i) t)) k u)
    (hu' : P.LiftsTo (e.symm (γ i t)) (carried e (γ i t) (deriv (γ j) t')) k' u') :
    h j t' ≤ h i t ↔ P.height k' u' ≤ P.height k u := by
  have hkey := hX.2 i j t (mem_univ t) t' (mem_univ t') he ht
  replace hkey : P.link.Above (e.symm (γ i t)) (carried e (γ i t) (deriv (γ i) t))
      (carried e (γ i t) (deriv (γ j) t')) ↔ h j t' ≤ h i t :=
    (iff_of_eq (congrArg₂ (fun x y => P.link.Above (e.symm (γ i t)) (carried e (γ i t) x)
      (carried e (γ i t) y)) (congrFun (derivWithin_univ (f := γ i)) t).symm
      (congrFun (derivWithin_univ (f := γ j)) t').symm)).trans hkey
  refine hkey.symm.trans ⟨?_, fun hle => ?_⟩
  · rintro ⟨a, b, ha, hb, hab⟩
    obtain ⟨rfl, rfl⟩ := (liftsTo_of_hasDirection ha).unique ha.2.1 hu
    obtain ⟨rfl, rfl⟩ := (liftsTo_of_hasDirection hb).unique hb.2.1 hu'
    exact hab.2
  · obtain ⟨a, ha⟩ := exists_hasDirection hX i ht
    obtain ⟨b, hb⟩ := exists_hasDirection hX j (he ▸ ht)
    rw [← he] at hb
    refine ⟨a, b, ha, hb, ⟨_, ha.1, hb.1⟩, ?_⟩
    obtain ⟨rfl, rfl⟩ := (liftsTo_of_hasDirection ha).unique ha.2.1 hu
    obtain ⟨rfl, rfl⟩ := (liftsTo_of_hasDirection hb).unique hb.2.1 hu'
    exact hle

/-- The carried velocity depends continuously on the parameter. -/
theorem continuousOn_carried (he : IsDiscChart o univ e) (i : Fin n) (hγ : ContDiff ℝ ∞ (γ i))
    {s : Set ℝ} (hs : MapsTo (γ i) s e.target) :
    ContinuousOn (fun t => e.symm (γ i t)) s ∧
      ContinuousOn (fun t => carried e (γ i t) (deriv (γ i) t)) s := by
  obtain ⟨U, hU, htU⟩ := he.2.1
  have hopen : IsOpen e.target := by rw [htU, univ_inter]; exact hU
  have hc : ContDiffOn ℝ ∞ e.symm e.target := contMDiffOn_iff_contDiffOn.1 he.2.2.2.2.1
  refine ⟨hc.continuousOn.comp hγ.continuous.continuousOn hs, ?_⟩
  simp only [carried, mfderivWithin_eq_fderivWithin]
  exact ((hc.continuousOn_fderivWithin hopen.uniqueDiffOn (by simp)).comp
    hγ.continuous.continuousOn hs).clm_apply (hγ.continuous_deriv (by simp)).continuousOn

/-- A positive chart multiplies determinants by one positive number at each point. -/
theorem im_conj_carried (z v w : ℂ) :
    (starRingEnd ℂ (carried e z v) * carried e z w).im =
      (starRingEnd ℂ v * w).im * (starRingEnd ℂ (carried e z 1) * carried e z Complex.I).im := by
  have key : ∀ x : ℂ, carried e z x =
      x.re • carried e z 1 + x.im • carried e z Complex.I := by
    intro x
    unfold carried
    conv_lhs => rw [show x = x.re • (1 : ℂ) + x.im • Complex.I by simp]
    exact (map_add _ _ _).trans (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))
  rw [key v, key w]
  simp
  ring

open Classical in
/-- **The lift**: over an interval on which a path of the picture has no tangency with itself
it runs on one strand, whose parameter is strictly monotone, and the velocities keep their
relation. -/
theorem exists_monotone_lift (he : IsDiscChart o univ e)
    (hD : ∀ z ∈ e.target, 0 < (starRingEnd ℂ (carried e z 1) * carried e z Complex.I).im)
    (hX : P.link.HasPicture e (fun _ => univ) γ h) (i : Fin n) (hγ : ContDiff ℝ ∞ (γ i))
    {r : ℝ} (hr : 0 ≤ r) (hs : MapsTo (γ i) (Icc (-r) r) e.target)
    (hinj : ∀ t ∈ Icc (-r) r, ∀ t' ∈ Icc (-r) r, γ i t = γ i t' →
      (starRingEnd ℂ (deriv (γ i) t) * deriv (γ i) t').im = 0 → t = t') :
    ∃ (k : Fin m) (u : ℝ → ℝ), ContinuousOn u (Icc (-r) r) ∧
      (∀ t ∈ Icc (-r) r, P.LiftsTo (e.symm (γ i t)) (carried e (γ i t) (deriv (γ i) t)) k (u t)) ∧
      (StrictMonoOn u (Icc (-r) r) ∨ StrictAntiOn u (Icc (-r) r)) ∧
      ∀ t ∈ Icc (-r) r, ∀ t' ∈ Icc (-r) r,
        0 < (starRingEnd ℂ (deriv (P.path k) (u t)) * carried e (γ i t) (deriv (γ i) t)).re *
          (starRingEnd ℂ (deriv (P.path k) (u t')) * carried e (γ i t') (deriv (γ i) t')).re := by
  set p := fun t => e.symm (γ i t) with hp
  set v := fun t => carried e (γ i t) (deriv (γ i) t) with hv
  have hex : ∀ t ∈ Icc (-r) r, ∃ x : Fin m × ℝ, P.LiftsTo (p t) (v t) x.1 x.2 ∧ v t ≠ 0 :=
    fun t ht =>
      let ⟨a, ha⟩ := exists_hasDirection hX i (hs ht)
      ⟨(P.index a.1, param a.2), liftsTo_of_hasDirection ha, ha.2.1⟩
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr⟩
  obtain ⟨hpc, hvc⟩ := continuousOn_carried he i hγ hs
  have : Nonempty (Fin m) := ⟨(hex 0 h0).choose.1⟩
  choose! x hx hv0 using hex
  -- the strand and its parameter depend continuously on the time
  have hpd : ∀ k, Continuous (P.path k) := fun k => (P.smooth k).continuous
  have hpd' : ∀ k, Continuous (deriv (P.path k)) := fun k =>
    (P.smooth k).continuous_deriv (by simp)
  have hxc : ContinuousOn x (Icc (-r) r) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    set K : Fin m → Set ℝ := fun k => Prod.fst '' {z : ℝ × ℝ |
      z.1 ∈ Icc (-r) r ∧ (k, z.2) ∈ C ∧ z.2 ∈ Icc (-3) 3 ∧
        P.path k z.2 - p z.1 = 0 ∧ (starRingEnd ℂ (v z.1) * deriv (P.path k) z.2).im = 0}
    refine ⟨⋃ k, K k, isClosed_iUnion_of_finite fun k => ?_, ?_⟩
    · set S : Set (ℝ × ℝ) := Icc (-r) r ×ˢ ({w | (k, w) ∈ C} ∩ Icc (-3) 3)
      have hCk : IsClosed {w : ℝ | (k, w) ∈ C} := hC.preimage (by fun_prop)
      have hS : IsClosed S := isClosed_Icc.prod (hCk.inter isClosed_Icc)
      have hcp : ContinuousOn (fun z : ℝ × ℝ => P.path k z.2 - p z.1) S :=
        ((hpd k).comp continuous_snd).continuousOn.sub
          (hpc.comp continuousOn_fst fun z hz => hz.1)
      have hcv : ContinuousOn
          (fun z : ℝ × ℝ => (starRingEnd ℂ (v z.1) * deriv (P.path k) z.2).im) S :=
        Complex.continuous_im.comp_continuousOn
          (((Complex.continuous_conj.comp_continuousOn
            (hvc.comp continuousOn_fst fun z hz => hz.1))).mul
              ((hpd' k).comp continuous_snd).continuousOn)
      have hK : IsCompact (S ∩ (fun z : ℝ × ℝ => (P.path k z.2 - p z.1,
          (starRingEnd ℂ (v z.1) * deriv (P.path k) z.2).im)) ⁻¹' {0}) :=
        (isCompact_Icc.prod (isCompact_Icc.inter_left hCk)).of_isClosed_subset
          ((hcp.prodMk hcv).preimage_isClosed_of_isClosed hS isClosed_singleton) inter_subset_left
      refine IsCompact.isClosed ?_
      convert hK.image continuous_fst using 1
      refine congrArg (Prod.fst '' ·) (Set.ext fun z => ?_)
      simp [S, and_assoc]
    · ext t
      constructor
      · rintro ⟨htC, ht⟩
        obtain ⟨h1, h2, h3⟩ := hx t ht
        exact ⟨mem_iUnion.2 ⟨_, (t, (x t).2),
          ⟨ht, htC, abs_le.1 h1, sub_eq_zero.2 h2, h3⟩, rfl⟩, ht⟩
      · rintro ⟨hU, ht⟩
        obtain ⟨k, ⟨t', w⟩, ⟨-, hwC, hw, h2, h3⟩, rfl⟩ := mem_iUnion.1 hU
        refine ⟨?_, ht⟩
        obtain ⟨e1, e2⟩ := (hx t' ht).unique (hv0 t' ht) ⟨abs_le.2 hw, sub_eq_zero.1 h2, h3⟩
        show x t' ∈ C
        rw [show x t' = (k, w) from Prod.ext e1 e2]
        exact hwC
  -- hence the strand is one
  set u := fun t => (x t).2
  set k := (x 0).1
  have hk : ∀ t ∈ Icc (-r) r, (x t).1 = k := fun t ht =>
    (isPreconnected_Icc.image _ (continuous_fst.comp_continuousOn hxc)).subsingleton
      (mem_image_of_mem _ ht) (mem_image_of_mem _ h0)
  have hu : ∀ t ∈ Icc (-r) r, P.LiftsTo (p t) (v t) k (u t) := fun t ht => hk t ht ▸ hx t ht
  have huc : ContinuousOn u (Icc (-r) r) := continuous_snd.comp_continuousOn hxc
  have huinj : InjOn u (Icc (-r) r) := by
    intro t ht t' ht' heq
    have hp' : p t = p t' := (hu t ht).2.1.symm.trans (heq ▸ (hu t' ht').2.1)
    have hg : γ i t = γ i t' := e.symm.injOn (hs ht) (hs ht') hp'
    refine hinj t ht t' ht' hg ?_
    obtain ⟨c, hc⟩ := exists_smul_of_im_eq_zero (P.immersed k _) (hu t ht).2.2
    obtain ⟨c', hc'⟩ := exists_smul_of_im_eq_zero (P.immersed k _) (hu t' ht').2.2
    have h0 : (starRingEnd ℂ (v t) * v t').im = 0 := by
      rw [hc, hc', ← heq]
      simp
      ring
    simp only [hv, hg] at h0
    rw [im_conj_carried] at h0
    exact (mul_eq_zero.1 h0).resolve_right (hD _ (hs ht')).ne'
  refine ⟨k, u, huc, hu, huc.strictMonoOn_of_injOn_Icc' (by linarith) huinj,
    fun t ht t' ht' => ?_⟩
  set g := fun t => (starRingEnd ℂ (deriv (P.path k) (u t)) * v t).re
  have hg0 : ∀ s ∈ Icc (-r) r, g s ≠ 0 := by
    intro s hs' h
    obtain ⟨c, hc⟩ := exists_smul_of_im_eq_zero (P.immersed k _) (hu s hs').2.2
    have hc0 : c ≠ 0 := fun e => hv0 s hs' (by rw [hc, e, zero_smul])
    simp only [g, hc, Complex.real_smul, mul_left_comm _ (c : ℂ), Complex.re_ofReal_mul,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at h
    exact P.immersed k (u s) (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 h).resolve_left hc0)))
  have hgc : ContinuousOn g (Icc (-r) r) := Complex.continuous_re.comp_continuousOn
    ((Complex.continuous_conj.comp_continuousOn ((hpd' k).comp_continuousOn huc)).mul hvc)
  have hconn := isPreconnected_Icc.image g hgc
  rcases lt_or_gt_of_ne (hg0 t ht) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (hg0 t' ht') with h2 | h2
  · exact mul_pos_of_neg_of_neg h1 h2
  · obtain ⟨s, hs', hz⟩ := hconn.Icc_subset (mem_image_of_mem g ht) (mem_image_of_mem g ht')
      ⟨h1.le, h2.le⟩
    exact absurd hz (hg0 s hs')
  · obtain ⟨s, hs', hz⟩ := hconn.Icc_subset (mem_image_of_mem g ht') (mem_image_of_mem g ht)
      ⟨h2.le, h1.le⟩
    exact absurd hz (hg0 s hs')
  · exact mul_pos h1 h2

end

end Skein.StripModel.StripPaths
