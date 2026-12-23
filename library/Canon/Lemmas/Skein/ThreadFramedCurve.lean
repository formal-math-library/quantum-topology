/-
Threading along the thin bands of a framed link given by curves with a normal field.
-/
import Canon.Lemmas.Skein.FramedCurve
import Canon.Lemmas.Skein.ThreadFamily

/-!
# Threading along curves with a normal field

Threading polynomials along a family of bands (`Skein.threadFamily`) keeps the numbering of the bands,
one polynomial for each.  This file shows that the threading depends only on the cores of the
bands and on the side to which the bands leave them, and is invariant under isotopies of framed
links with numbered components, given by curves with a normal field (`Knot.FramedLink`).

## Main results

* `Skein.thread_thinBand`: making the bands thinner does not change the threading.
* `Skein.thread_eq_of_isBandGerm_family`: the threadings along the two ends of a smooth family
  of band germs agree; nothing is asked of the bands in between away from their cores.
* `Skein.thread_eq_of_core_eq`: in a normed space, two families of bands with the same cores,
  leaving them to the same side, have the same threadings.
* `Knot.FramedLink.thread_bandOfWidth_eq`: threading along the bands of a framed link does not
  depend on the admissible width.
* `Knot.FramedLink.IsotopicB.thread_bandOfWidth_eq`: isotopic framed links, with numbered
  components, have the same threadings along their thin bands.
* `Knot.FramedLink.thread_bandOfWidth_ofBands`: threading along the thin bands of the framed
  link of the cores of a family of bands is threading along the family.
-/

open Set Polynomial
open scoped Manifold ContDiff

namespace Skein

section Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {R : Type*} [CommRing R] (o : Manifold.Orientation I M) (A : Rˣ)

/-- **Thinner bands give the same threading.**  Threading polynomials along the bands
`(s, t) ↦ b i (s, w t)`, `0 < w ≤ 1`, of a family of bands `b` is threading along `b`. -/
theorem thread_thinBand [T2Space M] {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {w : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) (P : Fin n → R[X]) :
    threadFamily o A P (thinBand w b) = threadFamily o A P b := by
  have key := thread_eq_of_family o A (B := fun u => thinBand ((1 - u) + u * w) b)
    (fun i => ?_) (fun u hu => ?_) P
  · simpa [thinBand_one] using key.symm
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.2.1, ((1 - p.1) + p.1 * w) * p.2.2) := by
      fun_prop
    have h2 : (fun p : ℝ × ℝ × ℝ => thinBand ((1 - p.1) + p.1 * w) b i p.2) =
        b i ∘ fun p : ℝ × ℝ × ℝ => (p.2.1, ((1 - p.1) + p.1 * w) * p.2.2) := by
      funext p
      simp [thinBand, widthAffine]
    rw [h2]
    exact (hb.1 i).comp h1.contMDiff
  · refine hb.thinBand ?_ ?_
    · rcases hu.1.eq_or_lt with h0 | h0
      · rw [← h0]
        norm_num
      · have := mul_pos h0 hw
        linarith [hu.2]
    · have := mul_le_mul_of_nonneg_left hw1 hu.1
      linarith

/-- **Threading along the ends of a family of band germs.**  Let `Φ u`, `u ∈ ℝ`, be a jointly
smooth family of maps of the strip such that `Φ u` is a family of band germs for every
`u ∈ [0, 1]`.  If `Φ 0` and `Φ 1` are families of pairwise disjoint embedded annuli, threading
polynomials along `Φ 0` and along `Φ 1` gives the same element of the skein module.  Nothing is
asked of the bands `Φ u`, `0 < u < 1`, away from their cores. -/
theorem thread_eq_of_isBandGerm_family [T2Space M] {n : ℕ} {Φ : ℝ → Fin n → ℝ × ℝ → M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2)
    (hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I (Φ u))
    (h0 : IsBandFamily I (Φ 0)) (h1 : IsBandFamily I (Φ 1)) (P : Fin n → R[X]) :
    threadFamily o A P (Φ 0) = threadFamily o A P (Φ 1) := by
  obtain ⟨ε, hε, hfam⟩ := exists_pos_forall_isBandFamily_thinBand hΦ hgerm
  have hw0 : 0 < min ε 1 := lt_min hε one_pos
  have hwε : min ε 1 ≤ ε := min_le_left _ _
  have hw1 : min ε 1 ≤ 1 := min_le_right _ _
  rw [← thread_thinBand o A h0 hw0 hw1 P, ← thread_thinBand o A h1 hw0 hw1 P]
  refine thread_eq_of_family o A (B := fun u => thinBand (min ε 1) (Φ u)) (fun i => ?_)
    (fun u hu => hfam u hu _ hw0 hwε) P
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1, (p.2.1, min ε 1 * p.2.2)) := by fun_prop
  have h2 : (fun p : ℝ × ℝ × ℝ => thinBand (min ε 1) (Φ p.1) i p.2) =
      (fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2) ∘
        fun p : ℝ × ℝ × ℝ => (p.1, (p.2.1, min ε 1 * p.2.2)) := by
    funext p
    simp [thinBand, widthAffine]
  rw [h2]
  exact (hΦ i).comp h1.contMDiff

end Module

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {R : Type*} [CommRing R]
  (o : Manifold.Orientation 𝓘(ℝ, F) F) (A : Rˣ)

/-- The segment between two families of bands with the same cores, leaving them to the same
side, is a family of band germs: let `b` and `b'` be families of pairwise disjoint embedded
annuli of a normed space with the same core curves, such that along each core the transverse
derivative of `b'` is a positive multiple of that of `b` plus a multiple of the velocity of the
core.  Then the maps `(1 - u) • b i + u • b' i`, `u ∈ [0, 1]`, are germs of bands along these
cores. -/
theorem isBandGerm_segment_of_core_eq {b b' : Fin n → ℝ × ℝ → F}
    (hb : IsBandFamily 𝓘(ℝ, F) b) (hb' : IsBandFamily 𝓘(ℝ, F) b')
    (hcore : ∀ i s, b' i (s, 0) = b i (s, 0))
    (hside : ∀ i s, ∃ c : ℝ, 0 < c ∧ ∃ d : ℝ, fderiv ℝ (b' i) (s, 0) (0, 1) =
      c • fderiv ℝ (b i) (s, 0) (0, 1) + d • fderiv ℝ (b i) (s, 0) (1, 0))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsBandGerm 𝓘(ℝ, F) fun i p => (1 - u) • b i p + u • b' i p := by
  obtain ⟨hsm, hper, hinj, hdisj⟩ := isBandFamily_iff_fderiv.1 hb
  obtain ⟨hsm', hper', -, -⟩ := isBandFamily_iff_fderiv.1 hb'
  have hd : ∀ i (p : ℝ × ℝ), HasFDerivAt (b i) (fderiv ℝ (b i) p) p := fun i p =>
    ((hsm i).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hd' : ∀ i (p : ℝ × ℝ), HasFDerivAt (b' i) (fderiv ℝ (b' i) p) p := fun i p =>
    ((hsm' i).differentiable (by simp)).differentiableAt.hasFDerivAt
  -- the velocities of the cores agree
  have hvel : ∀ i s, fderiv ℝ (b' i) (s, 0) (1, 0) = fderiv ℝ (b i) (s, 0) (1, 0) := by
    intro i s
    have hline : HasDerivAt (fun r : ℝ => ((r, (0 : ℝ)) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
    have d1 := (hd' i (s, 0)).comp_hasDerivAt s hline
    have d2 := (hd i (s, 0)).comp_hasDerivAt s hline
    have e : (b' i ∘ fun r : ℝ => ((r, (0 : ℝ)) : ℝ × ℝ)) = b i ∘ fun r : ℝ => (r, (0 : ℝ)) :=
      funext fun r => hcore i r
    rw [e] at d1
    exact d1.unique d2
  rw [isBandGerm_iff_fderiv]
  refine ⟨fun i => ((hsm i).const_smul (1 - u)).add ((hsm' i).const_smul u), fun i s t => ?_,
    fun i s => ?_, fun i j s s' h => ?_⟩
  · simp only [hper i s t, hper' i s t]
  · have hD : HasFDerivAt (fun p => (1 - u) • b i p + u • b' i p)
        ((1 - u) • fderiv ℝ (b i) (s, 0) + u • fderiv ℝ (b' i) (s, 0)) (s, 0) :=
      ((hd i (s, 0)).const_smul (1 - u)).add ((hd' i (s, 0)).const_smul u)
    rw [hD.fderiv]
    obtain ⟨c, hc, d, hcd⟩ := hside i s
    have hpos : 0 < 1 - u + u * c := by
      have := mul_nonneg hu.1 hc.le
      rcases hu.1.eq_or_lt with h | h
      · rw [← h]
        norm_num
      · have := mul_pos h hc
        linarith [hu.2]
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ hxy
    have hxy' : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
      simp
    have key : fderiv ℝ (b i) (s, 0) ((x + y * (u * d), y * (1 - u + u * c)) : ℝ × ℝ) = 0 := by
      have e2 : ((x + y * (u * d), y * (1 - u + u * c)) : ℝ × ℝ) =
          (x + y * (u * d)) • ((1 : ℝ), (0 : ℝ)) +
            (y * (1 - u + u * c)) • ((0 : ℝ), (1 : ℝ)) := by
        simp
      rw [e2, map_add, map_smul, map_smul]
      rw [hxy'] at hxy
      simp only [add_apply, smul_apply, map_add,
        map_smul, hvel, hcd] at hxy
      rw [← hxy]
      module
    have hz := hinj i s 0 (by simp) (a₂ := 0) (by rw [key, map_zero])
    rw [Prod.mk_eq_zero] at hz
    have hy : y = 0 := (mul_eq_zero.1 hz.2).resolve_right hpos.ne'
    have hx : x = 0 := by
      have := hz.1
      rw [hy] at this
      simpa using this
    rw [hx, hy]
    rfl
  · simp only [hcore] at h
    have h' : b i (s, 0) = b j (s', 0) := by
      have e1 : (1 - u) • b i (s, 0) + u • b i (s, 0) = b i (s, 0) := by module
      have e2 : (1 - u) • b j (s', 0) + u • b j (s', 0) = b j (s', 0) := by module
      rw [e1, e2] at h
      exact h
    obtain ⟨hij, -, hk⟩ := hdisj i j s 0 s' 0 (by simp) (by simp) h'
    exact ⟨hij, hk⟩

/-- **Threading depends only on the cores and on the side of the bands.**  Let `b` and `b'` be
two families of pairwise disjoint embedded annuli of a normed space with the same core curves,
such that along each core the transverse derivative of `b'` is a positive multiple of that of
`b` plus a multiple of the velocity of the core.  Then threading polynomials along `b` and
along `b'` gives the same element of the skein module, with the numbering of the bands kept. -/
theorem thread_eq_of_core_eq {b b' : Fin n → ℝ × ℝ → F}
    (hb : IsBandFamily 𝓘(ℝ, F) b) (hb' : IsBandFamily 𝓘(ℝ, F) b')
    (hcore : ∀ i s, b' i (s, 0) = b i (s, 0))
    (hside : ∀ i s, ∃ c : ℝ, 0 < c ∧ ∃ d : ℝ, fderiv ℝ (b' i) (s, 0) (0, 1) =
      c • fderiv ℝ (b i) (s, 0) (0, 1) + d • fderiv ℝ (b i) (s, 0) (1, 0))
    (P : Fin n → R[X]) : threadFamily o A P b = threadFamily o A P b' := by
  have hsm := (isBandFamily_iff_fderiv.1 hb).1
  have hsm' := (isBandFamily_iff_fderiv.1 hb').1
  have e0 : (fun i p => (1 - (0 : ℝ)) • b i p + (0 : ℝ) • b' i p) = b := by
    funext i p
    simp
  have e1 : (fun i p => (1 - (1 : ℝ)) • b i p + (1 : ℝ) • b' i p) = b' := by
    funext i p
    simp
  have key := thread_eq_of_isBandGerm_family o A
    (Φ := fun u i p => (1 - u) • b i p + u • b' i p) (fun i => ?_)
    (fun u hu => isBandGerm_segment_of_core_eq hb hb' hcore hside hu)
    (by rw [e0]; exact hb) (by rw [e1]; exact hb') P
  · rwa [e0, e1] at key
  · refine contMDiff_iff_contDiff.2 ?_
    exact ((contDiff_const.sub contDiff_fst).smul ((hsm i).comp contDiff_snd)).add
      (contDiff_fst.smul ((hsm' i).comp contDiff_snd))

end NormedSpace

end Skein

namespace Knot

namespace FramedLink

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {R : Type*} [CommRing R]
  (o : Manifold.Orientation 𝓘(ℝ, F) F) (A : Rˣ)

/-- **Threading along a framed link does not depend on the width.**  For a framed link given by
curves with a normal field, threading polynomials along its bands of two admissible half-widths
gives the same element of the skein module. -/
theorem thread_bandOfWidth_eq (L : FramedLink F n) {w w' : ℝ} (hw : 0 < w) (hw' : 0 < w')
    (h : Skein.IsBandFamily 𝓘(ℝ, F) (L.bandOfWidth w))
    (h' : Skein.IsBandFamily 𝓘(ℝ, F) (L.bandOfWidth w')) (P : Fin n → R[X]) :
    Skein.threadFamily o A P (L.bandOfWidth w) = Skein.threadFamily o A P (L.bandOfWidth w') := by
  have key := Skein.thread_eq_of_family o A
    (B := fun u => L.bandOfWidth ((1 - u) * w + u * w')) (fun i => ?_) (fun u hu => ?_) P
  · simpa using key
  · refine contMDiff_iff_contDiff.2 ?_
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ((1 - p.1) * w + p.1 * w', p.2) :=
      (((contDiff_const.sub contDiff_fst).mul contDiff_const).add
        (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd
    exact (Skein.contDiff_curveBand_uncurry (fun i => L.toLink.contDiff i)
      (fun i => L.contDiff_framing i) i).comp h1
  · have hpos : 0 < (1 - u) * w + u * w' := by
      rcases hu.1.eq_or_lt with h0 | h0
      · rw [← h0]
        simpa using hw
      · have := mul_pos h0 hw'
        have := mul_nonneg (sub_nonneg.2 hu.2) hw.le
        linarith
    rcases le_total w w' with hle | hle
    · refine L.isBandFamily_bandOfWidth_of_le hpos ?_ h'
      nlinarith [hu.1, hu.2]
    · refine L.isBandFamily_bandOfWidth_of_le hpos ?_ h
      nlinarith [hu.1, hu.2]

/-- **Threading is invariant under isotopy of framed links with numbered components.**  If two
framed links, given by curves with a normal field, are isotopic, then threading polynomials
along their bands of admissible half-widths gives the same element of the skein module: the
`i`-th polynomial is threaded along the `i`-th component of each. -/
theorem IsotopicB.thread_bandOfWidth_eq {L L' : FramedLink F n} (hL : L.IsotopicB L')
    {w w' : ℝ} (hw : 0 < w) (hw' : 0 < w')
    (h : Skein.IsBandFamily 𝓘(ℝ, F) (L.bandOfWidth w))
    (h' : Skein.IsBandFamily 𝓘(ℝ, F) (L'.bandOfWidth w')) (P : Fin n → R[X]) :
    Skein.threadFamily o A P (L.bandOfWidth w) = Skein.threadFamily o A P (L'.bandOfWidth w') := by
  obtain ⟨G, hG1, hG2, rfl, rfl⟩ := hL
  obtain ⟨ε, hε, hband⟩ := NormalBand.exists_pos_band_family
    (c := fun u i => (G u).toFun i) (v := fun u i => (G u).framing i) Real.two_pi_pos
    (fun i => (hG1 i).of_le (by exact_mod_cast le_top))
    (fun i => (hG2 i).of_le (by exact_mod_cast le_top))
    (fun u i => (G u).toLink.periodic i) (fun u i => (G u).periodic_framing i)
    (fun u _ => (G u).toLink.injective')
    (fun u _ i t => (G u).linearIndependent_deriv_framing i t)
  have hfam : ∀ u ∈ Set.Icc (0 : ℝ) 1, Skein.IsBandFamily 𝓘(ℝ, F) ((G u).bandOfWidth ε) :=
    fun u hu => (G u).isBandFamily_bandOfWidth hε le_rfl (hband u hu).1 (hband u hu).2
  have h0 := hfam 0 (Set.left_mem_Icc.2 zero_le_one)
  have h1 := hfam 1 (Set.right_mem_Icc.2 zero_le_one)
  rw [(G 0).thread_bandOfWidth_eq o A hw hε h h0 P, (G 1).thread_bandOfWidth_eq o A hw' hε h' h1 P]
  refine Skein.thread_eq_of_family o A (B := fun u => (G u).bandOfWidth ε) (fun i => ?_) hfam P
  refine contMDiff_iff_contDiff.2 ?_
  have e1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1, 2 * Real.pi * p.2.1) :=
    contDiff_fst.prodMk (contDiff_const.mul (contDiff_fst.comp contDiff_snd))
  have e2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ε * p.2.2 :=
    contDiff_const.mul (contDiff_snd.comp contDiff_snd)
  exact ((hG1 i).comp e1).add (e2.smul ((hG2 i).comp e1))

/-- **Threading along a family of bands is threading along its cores with their field.**  For a
family of pairwise disjoint embedded annuli `b` of a normed space, threading polynomials along
the bands of an admissible half-width of the framed link of the cores of `b`, with the
derivative across the cores as normal field, is threading along `b`. -/
theorem thread_bandOfWidth_ofBands (b : Fin n → ℝ × ℝ → F) (hb : Skein.IsBandFamily 𝓘(ℝ, F) b)
    {w : ℝ} (hw : 0 < w) (h : Skein.IsBandFamily 𝓘(ℝ, F) ((ofBands b hb).bandOfWidth w))
    (P : Fin n → R[X]) :
    Skein.threadFamily o A P ((ofBands b hb).bandOfWidth w) = Skein.threadFamily o A P b := by
  refine (Skein.thread_eq_of_core_eq o A hb h (fun i s => ?_) (fun i s => ?_) P).symm
  · rw [bandOfWidth_zero_right, ofBands_toFun]
    congr 2
    field_simp
  · refine ⟨w, hw, 0, ?_⟩
    rw [bandOfWidth_eq_curveBand,
      (Skein.hasFDerivAt_curveBand (fun i => (ofBands b hb).toLink.contDiff i)
        (fun i => (ofBands b hb).contDiff_framing i) w i (s, 0)).fderiv]
    simp only [ContinuousLinearMap.comp_apply, Skein.bandScale_apply, NormalBand.bandDeriv_apply,
      mul_zero, zero_smul, add_zero, mul_one, zero_add, ofBands_framing]
    have e : 2 * Real.pi * s / (2 * Real.pi) = s := by
      field_simp
    rw [e]

end FramedLink

end Knot
