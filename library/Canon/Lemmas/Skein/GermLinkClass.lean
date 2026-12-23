/-
The oriented link class of a germ of bands.
-/
import Canon.Lemmas.Skein.BandWindow
import Canon.Lemmas.Skein.OrientedBandIsotopy

/-!
# The oriented link class of a germ of bands

A family of band germs gives, made thin enough, a family of bands, and the class of the framed
oriented link of these bands depends on the germ only.  It is unchanged along smooth families of
germs, so classes can be compared by conditions along the cores.

## Main results

* `Skein.IsBandGerm.linkClass`: the class.
* `Skein.IsBandGerm.linkClass_eq_mk`: for a family of bands it is the class of the family.
* `Skein.IsBandGerm.linkClass_eq_of_family`: it is unchanged along families of germs.
* `Skein.IsBandGerm.linkClass_comp_width`: it is unchanged by a change of the transverse variable
  which fixes zero with positive derivative.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.IsBandGerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n : ℕ} {b b' : Fin n → ℝ × ℝ → M}

/-- A germ gives a family of bands at every small enough width. -/
theorem exists_pos_isBandFamily_thinBand (hb : IsBandGerm I b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε → IsBandFamily I (Skein.thinBand w b) := by
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_isBandFamily_thinBand (Φ := fun _ : ℝ => b)
    (fun i => (hb.1 i).comp contDiff_snd.contMDiff) (fun _ _ => hb)
  exact ⟨ε, hε, fun w => h 0 (left_mem_Icc.2 zero_le_one) w⟩

/-- The class of the framed oriented link given by the germ made thin. -/
def linkClass (hb : IsBandGerm I b) : OrientedLinkClass I M :=
  OrientedLinkClass.mk (Skein.thinBand hb.exists_pos_isBandFamily_thinBand.choose b)
    (hb.exists_pos_isBandFamily_thinBand.choose_spec.2 _
      hb.exists_pos_isBandFamily_thinBand.choose_spec.1 le_rfl)

/-- All widths at which the germ is a family of bands give its class. -/
theorem linkClass_eq_mk_thinBand (hb : IsBandGerm I b) {w : ℝ} (hw : 0 < w)
    (hfam : IsBandFamily I (Skein.thinBand w b)) :
    hb.linkClass = OrientedLinkClass.mk (Skein.thinBand w b) hfam := by
  unfold linkClass
  set v := hb.exists_pos_isBandFamily_thinBand.choose
  have hv : 0 < v := hb.exists_pos_isBandFamily_thinBand.choose_spec.1
  have hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      fun p : ℝ × ℝ × ℝ => Skein.thinBand ((1 - p.1) * v + p.1 * w) b i p.2 := fun i => by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        (p.2.1, ((1 - p.1) * v + p.1 * w) * p.2.2) := by fun_prop
    have h2 : (fun p : ℝ × ℝ × ℝ => Skein.thinBand ((1 - p.1) * v + p.1 * w) b i p.2) =
        b i ∘ fun p : ℝ × ℝ × ℝ => (p.2.1, ((1 - p.1) * v + p.1 * w) * p.2.2) := by
      funext p
      simp [Skein.thinBand, widthAffine]
    rw [h2]
    exact (hb.1 i).comp h1.contMDiff
  have hgerm : ∀ u ∈ Icc (0 : ℝ) 1,
      IsBandGerm I (Skein.thinBand ((1 - u) * v + u * w) b) := by
    intro u hu
    refine hb.thinBand (ne_of_gt ?_)
    rcases hu.1.eq_or_lt with h0 | h0
    · rw [← h0]
      linarith
    · have := mul_pos h0 hw
      have := mul_nonneg (sub_nonneg.2 hu.2) hv.le
      linarith
  have h := OrientedFramedLink.isotopic_of_isBandGerm_family hΦ hgerm
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at h
  exact Quotient.sound (h (hb.exists_pos_isBandFamily_thinBand.choose_spec.2 _ hv le_rfl) hfam)

/-- The class of a family of bands is the class of the family. -/
theorem linkClass_eq_mk (hb : IsBandGerm I b) (hfam : IsBandFamily I b) :
    hb.linkClass = OrientedLinkClass.mk b hfam := by
  have h := hb.linkClass_eq_mk_thinBand one_pos (by rwa [thinBand_one])
  simpa only [thinBand_one] using h

/-- Equal germs have one class. -/
theorem linkClass_congr (hb : IsBandGerm I b) (hb' : IsBandGerm I b') (h : b = b') :
    hb.linkClass = hb'.linkClass := by
  subst h
  rfl

/-- The class is unchanged along a smooth family of germs. -/
theorem linkClass_eq_of_family {Φ : ℝ → Fin n → ℝ × ℝ → M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2)
    (hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I (Φ u)) :
    (hgerm 0 (left_mem_Icc.2 zero_le_one)).linkClass =
      (hgerm 1 (right_mem_Icc.2 zero_le_one)).linkClass := by
  obtain ⟨ε, hε, hfam⟩ := exists_pos_forall_isBandFamily_thinBand hΦ hgerm
  have h0 := hfam 0 (left_mem_Icc.2 zero_le_one) ε hε le_rfl
  have h1 := hfam 1 (right_mem_Icc.2 zero_le_one) ε hε le_rfl
  rw [linkClass_eq_mk_thinBand _ hε h0, linkClass_eq_mk_thinBand _ hε h1]
  refine Quotient.sound (OrientedFramedLink.isotopic_of_isBandGerm_family
    (Φ := fun u => Skein.thinBand ε (Φ u)) (fun i => ?_)
    (fun u hu => (hgerm u hu).thinBand hε.ne') h0 h1)
  have h2 : (fun p : ℝ × ℝ × ℝ => Skein.thinBand ε (Φ p.1) i p.2) =
      (fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2) ∘
        fun p : ℝ × ℝ × ℝ => (p.1, (p.2.1, ε * p.2.2)) := by
    funext p
    simp [Skein.thinBand, widthAffine]
  rw [h2]
  exact (hΦ i).comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    (contDiff_const.mul (contDiff_snd.comp contDiff_snd)))).contMDiff

omit [T2Space M] [IsManifold I ∞ M] in
/-- A change of the transverse variable fixing zero, with derivative there not zero, keeps
germs. -/
theorem comp_width (hb : IsBandGerm I b) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (h1 : deriv f 0 ≠ 0) : IsBandGerm I fun i p => b i (p.1, f p.2) := by
  have hW : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, f p.2) :=
    contDiff_fst.prodMk (hf.comp contDiff_snd)
  refine ⟨fun i => (hb.1 i).comp hW.contMDiff, fun i s t => hb.2.1 i s (f t), fun i s => ?_,
    fun i j s s' h => ?_, fun i s => ?_⟩
  · set L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (deriv f 0 • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hd : HasFDerivAt (fun p : ℝ × ℝ => (p.1, f p.2)) L (s, 0) := by
      have hfd : HasDerivAt f (deriv f 0) ((s, (0 : ℝ)) : ℝ × ℝ).2 :=
        (hf.differentiable (by simp) 0).hasDerivAt
      exact hasFDerivAt_fst.prodMk (hfd.comp_hasFDerivAt _ hasFDerivAt_snd)
    have hpt : ((fun p : ℝ × ℝ => (p.1, f p.2)) (s, 0)) = (s, 0) := by simp [h0]
    have hbd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (b i) ((fun p : ℝ × ℝ => (p.1, f p.2)) (s, 0)) :=
      (hb.1 i).mdifferentiableAt (by simp)
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i)
        ((fun p : ℝ × ℝ => (p.1, f p.2)) (s, 0))) := by
      rw [hpt]
      exact hb.2.2.1 i s
    have hcomp := mfderiv_comp (s, (0 : ℝ)) hbd hd.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hd.fderiv] at hcomp
    intro x y hxy
    change mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i ∘ fun p : ℝ × ℝ => (p.1, f p.2)) (s, 0) x =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i ∘ fun p : ℝ × ℝ => (p.1, f p.2)) (s, 0) y at hxy
    have hxy' := (DFunLike.congr_fun hcomp x).symm.trans (hxy.trans (DFunLike.congr_fun hcomp y))
    have key : L x = L y := hinj hxy'
    have e1 : (L x).1 = (L y).1 := congrArg Prod.fst key
    have e2 : (L x).2 = (L y).2 := congrArg Prod.snd key
    exact Prod.ext e1 (mul_left_cancel₀ h1 e2)
  · simp only [h0] at h
    exact hb.2.2.2.1 i j s s' h
  · simp only [h0]
    exact hb.2.2.2.2 i s

/-- A change of the transverse variable fixing zero with positive derivative keeps the class. -/
theorem linkClass_comp_width (hb : IsBandGerm I b) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : f 0 = 0) (h1 : 0 < deriv f 0) (hb' : IsBandGerm I fun i p => b i (p.1, f p.2)) :
    hb'.linkClass = hb.linkClass := by
  have hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      fun p : ℝ × ℝ × ℝ => b i (p.2.1, (1 - p.1) * f p.2.2 + p.1 * p.2.2) := fun i =>
    (hb.1 i).comp (contDiff_snd.fst.prodMk (((contDiff_const.sub contDiff_fst).mul
      (hf.comp contDiff_snd.snd)).add (contDiff_fst.mul contDiff_snd.snd))).contMDiff
  have hgerm : ∀ u ∈ Icc (0 : ℝ) 1,
      IsBandGerm I fun i (p : ℝ × ℝ) => b i (p.1, (1 - u) * f p.2 + u * p.2) := by
    intro u hu
    refine hb.comp_width ((contDiff_const.mul hf).add (contDiff_const.mul contDiff_id))
      (by simp [h0]) ?_
    have hd : HasDerivAt (fun t => (1 - u) * f t + u * t) ((1 - u) * deriv f 0 + u * 1) 0 :=
      ((hf.differentiable (by simp) 0).hasDerivAt.const_mul (1 - u)).add
        ((hasDerivAt_id' (0 : ℝ)).const_mul u)
    refine hd.deriv.trans_ne (ne_of_gt ?_)
    rcases hu.1.eq_or_lt with h | h
    · rw [← h]
      simpa using h1
    · have := mul_nonneg (sub_nonneg.2 hu.2) h1.le
      linarith
  have key := linkClass_eq_of_family hΦ hgerm
  calc hb'.linkClass
      = (hgerm 0 (left_mem_Icc.2 zero_le_one)).linkClass :=
        linkClass_congr _ _ (funext fun i => funext fun p => by simp)
    _ = (hgerm 1 (right_mem_Icc.2 zero_le_one)).linkClass := key
    _ = hb.linkClass := linkClass_congr _ _ (funext fun i => funext fun p => by simp)

end Skein.IsBandGerm

end
