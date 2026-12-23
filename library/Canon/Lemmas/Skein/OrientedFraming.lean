/-
A function of framed oriented links which does not see twists of the framing sees only the cores.
-/
import Canon.Skein.FramedSkeinModule
import Canon.Lemmas.Skein.OrientedBandIsotopy
import Canon.Lemmas.Skein.CoreTwist
import Canon.Lemmas.Skein.RelTwist.Angle

/-!
# Forgetting the framing

Let `f` be a function of framed oriented links of an oriented three-manifold which has the same
value on isotopic links, and on a link and the link with one more twist of the framing of a
component.  Then `f` has the same value on two numbered families of bands with the same cores
(`Skein.OrientedFramedLink.apply_eq_of_core_eq`).

One component is changed at a time.  Around its core a tube `π : ℝ³ → M` is chosen in the
complement of the other bands (`Skein.CoreTube.exists_isLatticeCover_tube`).  The band, made
thinner, lifts into the tube and is deformed into the image of a strip turning by an angle
`Skein.StripSurgery.angleStrip θ` about the first axis, where `θ` increases by a number of full
turns over a period.  Angles with the same number of turns give isotopic links, and the turn which
is made in a short window is a twist of the framing.

## Main results

* `Skein.IsBandFamily.update`: a band of a family may be replaced by any embedded annulus which
  misses the other bands.
* `Skein.OrientedFramedLink.exists_isotopic_angleStrip`: near its core a band is a turning strip
  of a tube.
* `Skein.IsLatticeCover.isFramingTwistAt_angleStrip`: one turn more in a window of the tube is a
  twist of the framing.
* `Skein.OrientedFramedLink.apply_eq_of_core_eq`: the value depends on the cores only.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {c : Fin n → ℝ × ℝ → M} {a : Fin n}

/-! ### Replacing one band -/

/-- A band of a family may be replaced by an embedded annulus which misses the other bands. -/
theorem IsBandFamily.update (hc : IsBandFamily I c) {g : ℝ × ℝ → M}
    (hg : IsBandFamily I fun _ : Fin 1 => g)
    (hdisj : ∀ i, i ≠ a → ∀ s t s' t', |t| ≤ 1 → |t'| ≤ 1 → c i (s, t) ≠ g (s', t')) :
    IsBandFamily I (Function.update c a g) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t ht => ?_,
    fun i j s t s' t' ht ht' h => ?_, fun i s t ht => ?_⟩
  · rcases eq_or_ne i a with rfl | hi
    · simpa using g1 0
    · simpa [hi] using h1 i
  · rcases eq_or_ne i a with rfl | hi
    · simpa using g2 0 s t
    · simpa [hi] using h2 i s t
  · rcases eq_or_ne i a with rfl | hi
    · rw [Function.update_self]
      exact g3 0 s t ht
    · rw [Function.update_of_ne hi]
      exact h3 i s t ht
  · rcases eq_or_ne i a with rfl | hi <;> rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self] at h
      exact ⟨rfl, (g4 0 0 s t s' t' ht ht' h).2⟩
    · rw [Function.update_self, Function.update_of_ne hj] at h
      exact absurd h.symm (hdisj j hj s' t' s t ht' ht)
    · rw [Function.update_of_ne hi] at h
      exact h4 _ _ s t s' t' ht ht' h
    · rw [Function.update_of_ne hi] at h
      rcases eq_or_ne j a with rfl | hja
      · rw [Function.update_self] at h
        exact absurd h (hdisj i hi s t s' t' ht ht')
      · rw [Function.update_of_ne hja] at h
        exact h4 _ _ s t s' t' ht ht' h
  · rcases eq_or_ne i a with rfl | hi
    · rw [Function.update_self]
      exact g5 0 s t ht
    · rw [Function.update_of_ne hi]
      exact h5 i s t ht

/-- One band of a family may be made thinner. -/
theorem IsBandFamily.update_thin (hc : IsBandFamily I c) (a : Fin n) {w : ℝ} (hw : 0 < w)
    (hw1 : w ≤ 1) : IsBandFamily I (Function.update c a (Skein.thinBand w c a)) := by
  refine hc.update ((hc.thinBand hw hw1).reindex (σ := fun _ : Fin 1 => a)
    fun i j _ => Subsingleton.elim i j) fun i hi s t s' t' ht ht' h => ?_
  rw [thinBand_apply] at h
  refine hi (hc.2.2.2.1 i a s t s' (w * t') ht ?_ h).1
  rw [abs_mul, abs_of_pos hw]
  exact (mul_le_of_le_one_right hw.le ht').trans hw1

/-- A band of a family may be replaced by the germ of a band along the same core: the result is a
family of band germs. -/
theorem IsBandFamily.isBandGerm_update (hc : IsBandFamily I c) {g : ℝ × ℝ → M}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) (hper : ∀ s t, g (s + 1, t) = g (s, t))
    (hcore : ∀ s, g (s, 0) = c a (s, 0))
    (hinj : ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0))) :
    IsBandGerm I (Function.update c a g) := by
  have hgc := hc.isBandGerm
  have hcores : ∀ i s, Function.update c a g i (s, 0) = c i (s, 0) := fun i s => by
    rcases eq_or_ne i a with rfl | hi
    · rw [Function.update_self]
      exact hcore s
    · rw [Function.update_of_ne hi]
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s => ?_, fun i j s s' h => ?_, fun i s => ?_⟩
  · rcases eq_or_ne i a with rfl | hi
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hi]
      exact hgc.1 i
  · rcases eq_or_ne i a with rfl | hi
    · rw [Function.update_self]
      exact hper s t
    · rw [Function.update_of_ne hi]
      exact hgc.2.1 i s t
  · rcases eq_or_ne i a with rfl | hi
    · rw [Function.update_self]
      exact hinj s
    · rw [Function.update_of_ne hi]
      exact hgc.2.2.1 i s
  · rw [hcores, hcores] at h
    exact hgc.2.2.2.1 i j s s' h
  · rw [hcores]
    exact hgc.2.2.2.2 i s

/-! ### Turning strips in a tube -/

/-- A strip whose angle increases by full turns over a period is translated by the first basis
vector when the first variable advances by `1`. -/
theorem angleStrip_add_one {θ : ℝ → ℝ} {k : ℤ} (hθk : ∀ s, θ (s + 1) = θ s + k * (2 * Real.pi))
    (s t : ℝ) : StripSurgery.angleStrip θ (s + 1, t) = StripSurgery.angleStrip θ (s, t) +
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
  ext j
  fin_cases j <;>
    simp [StripSurgery.angleStrip, hθk, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Two points of a strip whose angle increases by full turns over a period are congruent modulo
the first basis vector only if their first parameters differ by an integer and the second ones
are equal. -/
theorem eq_of_angleStrip_sub_mem {θ : ℝ → ℝ} {k : ℤ}
    (hθk : ∀ s, θ (s + 1) = θ s + k * (2 * Real.pi)) {s t s' t' : ℝ}
    (h : StripSurgery.angleStrip θ (s, t) - StripSurgery.angleStrip θ (s', t') ∈
      (AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))) :
    t = t' ∧ ∃ m : ℤ, s' = s + m := by
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 h
  have h0 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 0) hm
  have h1 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 1) hm
  have h2 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 2) hm
  simp [StripSurgery.angleStrip] at h0 h1 h2
  have hs : s = s' + (m : ℝ) := by linarith
  have hper : Function.Periodic (fun s => Real.cos (θ s)) 1 ∧
      Function.Periodic (fun s => Real.sin (θ s)) 1 :=
    ⟨fun r => by simp [hθk, Real.cos_add_int_mul_two_pi],
      fun r => by simp [hθk, Real.sin_add_int_mul_two_pi]⟩
  have hc : Real.cos (θ s) = Real.cos (θ s') := by
    rw [hs]
    simpa using hper.1.int_mul m s'
  have hsn : Real.sin (θ s) = Real.sin (θ s') := by
    rw [hs]
    simpa using hper.2.int_mul m s'
  rw [hc] at h1
  rw [hsn] at h2
  refine ⟨?_, -m, by push_cast; linarith⟩
  have hcs := Real.cos_sq_add_sin_sq (θ s')
  linear_combination (-(t - t')) * hcs - 4 * Real.cos (θ s') * h1 - 4 * Real.sin (θ s') * h2

/-- A strip whose smooth angle increases by full turns over a period is a band modulo the first
basis vector. -/
theorem isBandFamilyMod_angleStrip {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {k : ℤ}
    (hθk : ∀ s, θ (s + 1) = θ s + k * (2 * Real.pi)) :
    IsBandFamilyMod (AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
      fun _ : Fin 1 => StripSurgery.angleStrip θ := by
  refine ⟨fun _ => StripSurgery.contDiff_angleStrip hθ, fun _ s t => ?_,
    fun _ s t _ => StripSurgery.injective_fderiv_angleStrip hθ (s, t),
    fun i j s t s' t' _ _ h => ⟨Subsingleton.elim i j, eq_of_angleStrip_sub_mem hθk h⟩⟩
  simp only [angleStrip_add_one hθk, add_sub_cancel_left]
  exact AddSubgroup.mem_zmultiples _

variable [IsManifold I ∞ M] {π : (EuclideanSpace ℝ (Fin 3)) → M}

omit [IsManifold I ∞ M] in
/-- The image of a turning strip of a tube may replace a band of a family whose other bands miss
the tube. -/
theorem isBandFamily_update_angleStrip (hc : IsBandFamily I c)
    (hπ : IsLatticeCover I π
      (AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))))
    (hdisj : ∀ i, i ≠ a → ∀ s t, |t| ≤ 1 → c i (s, t) ∉ range π) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) {k : ℤ} (hθk : ∀ s, θ (s + 1) = θ s + k * (2 * Real.pi)) :
    IsBandFamily I (Function.update c a fun p => π (StripSurgery.angleStrip θ p)) :=
  hc.update (hπ.isBandFamily (isBandFamilyMod_angleStrip hθ hθk))
    fun i hi s t _ _ ht _ h => hdisj i hi s t ht ⟨_, h.symm⟩

omit [IsManifold I ∞ M] in
/-- Turning strips of a tube with the same number of turns give isotopic links. -/
theorem OrientedFramedLink.isotopic_update_angleStrip (hc : IsBandFamily I c)
    (hπ : IsLatticeCover I π
      (AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))))
        (hdisj : ∀ i, i ≠ a → ∀ s t, |t| ≤ 1 → c i (s, t) ∉ range π)
    {θ θ' : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ') {k : ℤ}
    (hθk : ∀ s, θ (s + 1) = θ s + k * (2 * Real.pi))
    (hθ'k : ∀ s, θ' (s + 1) = θ' s + k * (2 * Real.pi)) :
    Isotopic (⟨n, _, isBandFamily_update_angleStrip hc hπ hdisj hθ hθk⟩ :
      OrientedFramedLink I M) ⟨n, _, isBandFamily_update_angleStrip hc hπ hdisj hθ' hθ'k⟩ := by
  refine isotopic_of_family _ _ (F := fun u => Function.update c a
    fun p => π (StripSurgery.angleStrip (fun s => (1 - u) * θ s + u * θ' s) p)) (fun i => ?_)
    (fun u _ => isBandFamily_update_angleStrip hc hπ hdisj
      (θ := fun s => (1 - u) * θ s + u * θ' s)
      ((contDiff_const.mul hθ).add (contDiff_const.mul hθ'))
      (k := k) fun s => ?_) ?_ ?_
  · rcases eq_or_ne i a with rfl | hi
    · simp only [Function.update_self]
      have hΘ : ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) * θ q.2 + q.1 * θ' q.2 :=
        ((contDiff_const.sub contDiff_fst).mul (hθ.comp contDiff_snd)).add
          (contDiff_fst.mul (hθ'.comp contDiff_snd))
      exact hπ.1.comp (StripSurgery.contDiff_angleStrip_uncurry
        (Θ := fun q => (1 - q.1) * θ q.2 + q.1 * θ' q.2) hΘ).contMDiff
    · simp only [Function.update_of_ne hi]
      exact (hc.1 i).comp contDiff_snd.contMDiff
  · rw [hθk, hθ'k]
    ring
  · simp
  · simp

variable [T2Space M] {o : Manifold.Orientation I M}

omit [T2Space M] in
/-- The derivative along the axis of a map of the plane which keeps the axis fixed. -/
theorem fderiv_axis_apply {G : ℝ × ℝ → (EuclideanSpace ℝ (Fin 3))} (hG : ContDiff ℝ ∞ G)
    (hax : ∀ s, G (s, 0) = !₂[s, 0, 0]) (s : ℝ) : fderiv ℝ G (s, 0) (1, 0) =
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
  have d1 : HasDerivAt (fun r : ℝ => G (r, 0)) (fderiv ℝ G (s, 0) (1, 0)) s :=
    ((hG.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))
  have d2 : HasDerivAt (fun r : ℝ => (!₂[r, 0, 0] : (EuclideanSpace ℝ (Fin 3))))
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) s := by
    have e : (fun r : ℝ => (!₂[r, 0, 0] : (EuclideanSpace ℝ (Fin 3)))) = fun r => r •
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
      funext r
      ext j
      fin_cases j <;> simp
    rw [e]
    simpa using (hasDerivAt_id s).smul_const (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))
  rw [funext hax] at d1
  exact d1.unique d2

omit [T2Space M] in
/-- A map of the plane into a tube which keeps the axis fixed, and whose transverse derivative on
the axis is not along the axis, has injective differential there. -/
theorem injective_fderiv_of_axis {G : ℝ × ℝ → (EuclideanSpace ℝ (Fin 3))} (hG : ContDiff ℝ ∞ G)
    (hax : ∀ s, G (s, 0) = !₂[s, 0, 0]) {s : ℝ}
    (hne : fderiv ℝ G (s, 0) (0, 1) 1 ≠ 0 ∨ fderiv ℝ G (s, 0) (0, 1) 2 ≠ 0) :
    Function.Injective (fderiv ℝ G (s, 0)) := by
  have h10 := fderiv_axis_apply hG hax s
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ hxy
  have e : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [e, map_add, map_smul, map_smul, h10] at hxy
  have h1 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 1) hxy
  have h2 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 2) hxy
  have h0 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 0) hxy
  simp at h0 h1 h2
  have hy : y = 0 := by
    rcases hne with h | h
    · exact h1.resolve_right h
    · exact h2.resolve_right h
  subst hy
  simp at h0
  simp [h0]

/-- **Near its core a band is a turning strip of a tube.**  If the core of the band `c a` is the
axis of a tube which the other bands miss, the link is isotopic to one in which this band is the
image of a turning strip of the tube. -/
theorem OrientedFramedLink.exists_isotopic_angleStrip (hc : IsBandFamily I c)
    (hπ : IsLatticeCover I π
      (AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))))
        (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    (hdisj : ∀ i, i ≠ a → ∀ s t, |t| ≤ 1 → c i (s, t) ∉ range π)
    (hax : ∀ s, π !₂[s, 0, 0] = c a (s, 0)) :
    ∃ (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (k : ℤ)
      (hθk : ∀ s, θ (s + 1) = θ s + k * (2 * Real.pi)),
      Isotopic (⟨n, c, hc⟩ : OrientedFramedLink I M)
        ⟨n, _, isBandFamily_update_angleStrip hc hπ hdisj hθ hθk⟩ := by
  obtain ⟨ε, hε, hlift⟩ := CoreTube.exists_lift hπ ho (hc.1 a) (hc.2.1 a) fun s => (hax s).symm
  set w : ℝ := min ε 1 with hwdef
  have hw : 0 < w := lt_min hε one_pos
  have hw1 : w ≤ 1 := min_le_right _ _
  obtain ⟨F, hF, hFper, hFax, hFπ⟩ := hlift w (by rw [abs_of_pos hw]; exact min_le_left _ _)
  -- the thin band, as a band in the tube
  have hπe : ∀ q : (EuclideanSpace ℝ (Fin 3)),
      π (q + (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) = π q := fun q =>
    (hπ.2.2.2 _ _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨1, by rw [one_smul]; abel⟩)
  have hd : IsBandFamily I (Function.update c a fun p => π (F p)) := by
    refine (hc.update_thin a hw hw1).of_eqOn_strip (fun i => ?_) (fun i s t => ?_)
      fun i s t ht => ?_ <;> rcases eq_or_ne i a with rfl | hi
    · simp only [Function.update_self]
      exact hπ.1.comp hF.contMDiff
    · simp only [Function.update_of_ne hi]
      exact hc.1 i
    · simp only [Function.update_self]
      rw [hFper, hπe]
    · simp only [Function.update_of_ne hi]
      exact hc.2.1 i s t
    · simp only [Function.update_self]
      rw [hFπ s t ht, thinBand_apply]
    · simp only [Function.update_of_ne hi]
  have step1 : Isotopic (⟨n, c, hc⟩ : OrientedFramedLink I M) ⟨n, _, hd⟩ := by
    refine Isotopic.trans ?_
      (isotopic_of_eqOn_strip (hc.update_thin a hw hw1) hd fun i s t ht => ?_)
    · refine isotopic_of_family _ _ (F := fun u => Function.update c a
        (thinBand ((1 - u) + u * w) c a)) (fun i => ?_) (fun u hu => ?_) ?_ ?_
      · rcases eq_or_ne i a with rfl | hi
        · simp only [Function.update_self]
          have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.2.1, ((1 - p.1) + p.1 * w) * p.2.2) := by
            fun_prop
          have h2 : (fun p : ℝ × ℝ × ℝ => thinBand ((1 - p.1) + p.1 * w) c i p.2) =
              c i ∘ fun p : ℝ × ℝ × ℝ => (p.2.1, ((1 - p.1) + p.1 * w) * p.2.2) := by
            funext p
            simp [thinBand, widthAffine]
          rw [h2]
          exact (hc.1 i).comp h1.contMDiff
        · simp only [Function.update_of_ne hi]
          exact (hc.1 i).comp contDiff_snd.contMDiff
      · refine hc.update_thin a ?_ ?_
        · rcases hu.1.eq_or_lt with h0 | h0
          · rw [← h0]
            norm_num
          · have := mul_pos h0 hw
            linarith [hu.2]
        · have := mul_le_mul_of_nonneg_left hw1 hu.1
          linarith
      · simp [thinBand_one]
      · simp
    · rcases eq_or_ne i a with rfl | hi
      · simp only [Function.update_self]
        rw [hFπ s t ht, thinBand_apply]
      · simp only [Function.update_of_ne hi]
  -- the transverse field
  have hFinj : ∀ s, Function.Injective (fderiv ℝ F (s, 0)) := by
    have hBF : IsBandFamily I fun (_ : Fin 1) (p : ℝ × ℝ) => π (F p) := by
      have h := hd.reindex (σ := fun _ : Fin 1 => a) fun i j _ => Subsingleton.elim i j
      simpa using h
    intro s
    exact (hπ.isBandFamilyMod_of_isBandFamily (b := fun _ : Fin 1 => F) (fun _ => hF) hBF).2.2.1
      0 s 0 (by simp)
  set v : ℝ → (EuclideanSpace ℝ (Fin 3)) := fun s => fderiv ℝ F (s, 0) (0, 1) with hv
  have hvs : ContDiff ℝ ∞ v :=
    ((hF.fderiv_right (by simp)).comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
  have hvper : ∀ s, v (s + 1) = v s := fun s => by
    simp only [hv, fderiv_add_one_of_period (fun p : ℝ × ℝ => hFper p.1 p.2)]
  have hvne : ∀ s, v s 1 ≠ 0 ∨ v s 2 ≠ 0 := by
    intro s
    by_contra h
    rw [not_or, not_not, not_not] at h
    have h10 := fderiv_axis_apply hF hFax s
    have hz : fderiv ℝ F (s, 0) ((-(v s 0), 1) : ℝ × ℝ) = 0 := by
      have e : ((-(v s 0), 1) : ℝ × ℝ) = (-(v s 0)) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
        simp
      rw [e, map_add, map_smul, h10]
      change -(v s 0) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) + v s = 0
      ext j
      fin_cases j <;> simp [h.1, h.2]
    have := hFinj s (a₂ := 0) (by rw [hz, map_zero])
    simp at this
  obtain ⟨ρ, θ, k, -, hθ, hx, hy, -, hθT⟩ := RelTwist.exists_polar_lift (T := 1)
    (x := fun s => v s 1) (y := fun s => v s 2)
    ((EuclideanSpace.proj (1 : Fin 3) : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ).contDiff.comp hvs)
    ((EuclideanSpace.proj (2 : Fin 3) : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ).contDiff.comp hvs) hvne
    (fun s => by simp only [hvper]) (fun s => by simp only [hvper])
  have hθk : ∀ s, θ (s + 1) = θ s + k * (2 * Real.pi) := fun s => by rw [hθT]; ring
  refine ⟨θ, hθ, k, hθk, step1.trans ?_⟩
  -- the straight homotopy in the tube is a family of germs
  set A := StripSurgery.angleStrip θ with hA
  have hAd : ContDiff ℝ ∞ A := StripSurgery.contDiff_angleStrip hθ
  have hAax : ∀ s, A (s, 0) = !₂[s, 0, 0] := fun s => by simp [hA, StripSurgery.angleStrip]
  have hAv : ∀ s, fderiv ℝ A (s, 0) (0, 1) 1 = Real.cos (θ s) / 4 ∧
      fderiv ℝ A (s, 0) (0, 1) 2 = Real.sin (θ s) / 4 := by
    intro s
    have d1 : HasDerivAt (fun t : ℝ => A (s, t)) (fderiv ℝ A (s, 0) (0, 1)) 0 :=
      ((hAd.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt 0
        ((hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ)))
    have e1 : HasDerivAt (fun t : ℝ => A (s, t) 1) (fderiv ℝ A (s, 0) (0, 1) 1) 0 :=
      (EuclideanSpace.proj (1 : Fin 3) : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ).hasFDerivAt
        |>.comp_hasDerivAt 0 d1
    have e2 : HasDerivAt (fun t : ℝ => A (s, t) 2) (fderiv ℝ A (s, 0) (0, 1) 2) 0 :=
      (EuclideanSpace.proj (2 : Fin 3) : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ).hasFDerivAt
        |>.comp_hasDerivAt 0 d1
    constructor
    · refine e1.unique ?_
      have : (fun t : ℝ => A (s, t) 1) = fun t => t / 4 * Real.cos (θ s) := by
        funext t
        simp [hA, StripSurgery.angleStrip]
      rw [this]
      exact (((hasDerivAt_id (0 : ℝ)).div_const 4).mul_const _).congr_deriv (by ring)
    · refine e2.unique ?_
      have : (fun t : ℝ => A (s, t) 2) = fun t => t / 4 * Real.sin (θ s) := by
        funext t
        simp [hA, StripSurgery.angleStrip]
      rw [this]
      exact (((hasDerivAt_id (0 : ℝ)).div_const 4).mul_const _).congr_deriv (by ring)
  set G : ℝ → ℝ × ℝ → (EuclideanSpace ℝ (Fin 3)) := fun u p => (1 - u) • F p + u • A p with hG
  have hGd : ∀ u, ContDiff ℝ ∞ (G u) := fun u => (hF.const_smul (1 - u)).add (hAd.const_smul u)
  have hGax : ∀ u s, G u (s, 0) = !₂[s, 0, 0] := fun u s => by
    simp only [hG, hFax, hAax, ← add_smul, sub_add_cancel, one_smul]
  set Φ : ℝ → Fin n → ℝ × ℝ → M := fun u => Function.update c a fun p => π (G u p) with hΦdef
  have h0 : Φ 0 = Function.update c a fun p => π (F p) := by simp [hΦdef, hG]
  have h1 : Φ 1 = Function.update c a fun p => π (A p) := by simp [hΦdef, hG]
  have hΦ0 : IsBandFamily I (Φ 0) := h0 ▸ hd
  have hΦ1 : IsBandFamily I (Φ 1) := h1 ▸ isBandFamily_update_angleStrip hc hπ hdisj hθ hθk
  have key := isotopic_of_isBandGerm_family (Φ := Φ) (fun i => ?_) (fun u hu => ?_) hΦ0 hΦ1
  · exact ((isotopic_of_eqOn_strip hd hΦ0 fun i s t _ => by rw [h0]).trans key).trans
      (isotopic_of_eqOn_strip hΦ1 _ fun i s t _ => by rw [h1])
  · rcases eq_or_ne i a with rfl | hi
    · simp only [hΦdef, Function.update_self, hG]
      exact hπ.1.comp (((contDiff_const.sub contDiff_fst).smul (hF.comp contDiff_snd)).add
        (contDiff_fst.smul (hAd.comp contDiff_snd))).contMDiff
    · simp only [hΦdef, Function.update_of_ne hi]
      exact (hc.1 i).comp contDiff_snd.contMDiff
  · refine hc.isBandGerm_update (hπ.1.comp (hGd u).contMDiff) (fun s t => ?_)
      (fun s => by simp [hGax, hax]) fun s => ?_
    · have e : G u (s + 1, t) =
          G u (s, t) + (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
        simp only [hG, hA, hFper, angleStrip_add_one hθk]
        module
      simp only [e, hπe]
    · have hder : fderiv ℝ (G u) (s, 0) =
          (1 - u) • fderiv ℝ F (s, 0) + u • fderiv ℝ A (s, 0) :=
        ((((hF.differentiable (by simp)).differentiableAt.hasFDerivAt).const_smul (1 - u)).add
          (((hAd.differentiable (by simp)).differentiableAt.hasFDerivAt).const_smul u)).fderiv
      have hinjG : Function.Injective (fderiv ℝ (G u) (s, 0)) := by
        refine injective_fderiv_of_axis (hGd u) (hGax u) ?_
        have hpos : 0 < (1 - u) * Real.exp (ρ s) + u / 4 := by
          rcases hu.2.lt_or_eq with h | h
          · have := mul_pos (sub_pos.2 h) (Real.exp_pos (ρ s))
            linarith [hu.1]
          · rw [h]
            norm_num
        have c1 : fderiv ℝ (G u) (s, 0) (0, 1) 1 =
            ((1 - u) * Real.exp (ρ s) + u / 4) * Real.cos (θ s) := by
          simp only [hder, add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            (hAv s).1]
          rw [show fderiv ℝ F (s, 0) (0, 1) 1 = v s 1 from rfl, show v s 1 = _ from hx s]
          ring
        have c2 : fderiv ℝ (G u) (s, 0) (0, 1) 2 =
            ((1 - u) * Real.exp (ρ s) + u / 4) * Real.sin (θ s) := by
          simp only [hder, add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            (hAv s).2]
          rw [show fderiv ℝ F (s, 0) (0, 1) 2 = v s 2 from rfl, show v s 2 = _ from hy s]
          ring
        rw [c1, c2]
        by_contra h
        rw [not_or, not_not, not_not] at h
        have := Real.cos_sq_add_sin_sq (θ s)
        rw [(mul_eq_zero.1 h.1).resolve_left hpos.ne', (mul_eq_zero.1 h.2).resolve_left hpos.ne']
          at this
        norm_num at this
      have hcomp := mfderiv_comp ((s, 0) : ℝ × ℝ) (g := π) (f := G u)
        (hπ.1.mdifferentiableAt (by simp)) ((hGd u).contMDiff.mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at hcomp
      change Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (π ∘ G u) (s, 0))
      rw [hcomp]
      exact (hπ.2.1 _).comp hinjG

/-- **One turn more in a window of the tube is a twist of the framing.**  Let the angle `θ` be a
multiple of a full turn within `3 l` of the integers, and let `θ'` be `θ` plus the staircase with
steps of half-width `l` times a full turn. -/
theorem IsLatticeCover.isFramingTwistAt_angleStrip (hc : IsBandFamily I c)
    (hπ : IsLatticeCover I π
      (AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))))
        (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    (hdisj : ∀ i, i ≠ a → ∀ s t, |t| ≤ 1 → c i (s, t) ∉ range π)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {k : ℤ} (hθk : ∀ s, θ (s + 1) = θ s + k * (2 * Real.pi))
    {l : ℝ} (hl : 0 < l) (hl' : 3 * l < 1 / 2)
    (hflat : ∀ s, |s| ≤ 3 * l → Real.cos (θ s) = 1 ∧ Real.sin (θ s) = 0) :
    IsFramingTwistAt o (Function.update c a fun p => π (StripSurgery.angleStrip θ p)) a
      fun p => π (StripSurgery.angleStrip (fun s => θ s + 2 * Real.pi * twistStair l s) p) := by
  have hl4 : l ≤ 1 / 4 := by linarith
  set θ' : ℝ → ℝ := fun s => θ s + 2 * Real.pi * twistStair l s with hθ'def
  have hθ' : ContDiff ℝ ∞ θ' := hθ.add (contDiff_const.mul (contDiff_twistStair hl hl4))
  have hθ'k : ∀ s, θ' (s + 1) = θ' s + (k + 1 : ℤ) * (2 * Real.pi) := fun s => by
    simp only [hθ'def, hθk, twistStair_add_one]
    push_cast
    ring
  set g : ℝ × ℝ → M := fun p => π (StripSurgery.angleStrip θ p) with hg
  set g' : ℝ × ℝ → M := fun p => π (StripSurgery.angleStrip θ' p) with hg'
  have hB : IsBandFamily I (Function.update c a g) :=
    isBandFamily_update_angleStrip hc hπ hdisj hθ hθk
  have hB' : IsBandFamily I (Function.update (Function.update c a g) a g') := by
    rw [Function.update_idem]
    exact isBandFamily_update_angleStrip hc hπ hdisj hθ' hθ'k
  refine ⟨hB, hB', ⟨id, strictMono_id, fun s => ?_⟩, ⟨_, n, _, hB, rfl⟩, ⟨_, n, _, hB', rfl⟩,
    rfl, rfl, ?_⟩
  · simp [hg, hg', StripSurgery.angleStrip]
  -- the chart
  set φ : (EuclideanSpace ℝ (Fin 3)) → M := fun p => π (tubeScale l (1 / 4) p) with hφdef
  have hscale : ∀ p : (EuclideanSpace ℝ (Fin 3)), tubeScale l (1 / 4) p = !₂[l * p 0, p 1, p 2] :=
      fun p => by
    rw [tubeScale_apply]
    norm_num
  have hφ : IsOrientedBall o φ := by
    refine ⟨hπ.1.comp (tubeScale l (1 / 4)).contDiff.contMDiff, fun x => ?_,
      fun p hp p' hp' h => ?_⟩
    · have h2 := preservesAt_comp_tubeScale (F := fun q : (EuclideanSpace ℝ (Fin 3)) => q)
        contDiff_id hl
        (show (0 : ℝ) < 1 / 4 by norm_num) (y := x) (by
          have e : (fun j => fderiv ℝ (fun q : (EuclideanSpace ℝ (Fin 3)) => q)
              (tubeScale l (1 / 4) x)
              (EuclideanSpace.single j (1 : ℝ))) =
              (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
            funext j
            simp
          rw [e, Module.Basis.det_self]
          norm_num)
      exact Manifold.Orientation.PreservesAt.comp (f := tubeScale l (1 / 4)) (g := π) (x := x)
        (ho _) h2 (hπ.1.mdifferentiableAt (by simp))
        ((tubeScale l (1 / 4)).contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    · obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 ((hπ.2.2.2 _ _).1 h)
      rw [hscale, hscale] at hm
      have h0 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 0) hm
      have h1 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 1) hm
      have h2 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 2) hm
      simp at h0 h1 h2
      have hm0 : |(m : ℝ)| < 1 := by
        have a1 := abs_le.1 (hp 0)
        have a2 := abs_le.1 (hp' 0)
        rw [abs_lt]
        constructor <;> nlinarith [mul_le_mul_of_nonneg_left a1.1 hl.le,
          mul_le_mul_of_nonneg_left a1.2 hl.le, mul_le_mul_of_nonneg_left a2.1 hl.le,
          mul_le_mul_of_nonneg_left a2.2 hl.le]
      have hm1 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hm0)
      subst hm1
      simp at h0
      ext j
      fin_cases j
      · show p 0 = p' 0
        exact mul_left_cancel₀ hl.ne' (by linarith)
      · show p 1 = p' 1
        linarith
      · show p 2 = p' 2
        linarith
  -- on the window the strip is flat
  have hper : ∀ {θ : ℝ → ℝ} {k : ℤ}, (∀ s, θ (s + 1) = θ s + k * (2 * Real.pi)) →
      ∀ (j : ℤ) s t, π (StripSurgery.angleStrip θ (s + j, t)) =
        π (StripSurgery.angleStrip θ (s, t)) := by
    intro θ k hθk j s t
    refine apply_add_int_of_periodic (f := fun p => π (StripSurgery.angleStrip θ p))
      (fun s t => ?_) j s t
    rw [hπ.2.2.2, angleStrip_add_one hθk, add_sub_cancel_left]
    exact AddSubgroup.mem_zmultiples _
  have hwin : ∀ t : ℝ, |t| ≤ 3 → |l * t| ≤ 3 * l := fun t ht => by
    rw [abs_mul, abs_of_pos hl]
    nlinarith
  have hflat' : ∀ t s (j : ℤ), |t| ≤ 3 → |s| ≤ 1 →
      Function.update c a g a (l * t + j, s) = φ (flatStrip (t, s)) := by
    intro t s j ht _
    obtain ⟨h1, h2⟩ := hflat _ (hwin t ht)
    simp only [Function.update_self, hg, hφdef, hper hθk, hscale]
    congr 1
    simp [StripSurgery.angleStrip, flatStrip, h1, h2]
  have hinter : bandSet (Function.update c a g) ∩ φ '' standardBall =
      φ '' (flatStrip '' stripDomain ∩ standardBall) := by
    ext x
    constructor
    · rintro ⟨⟨i, σ, s, hs, rfl⟩, p, hp, hpx⟩
      rcases eq_or_ne i a with rfl | hi
      · rw [Function.update_self] at hpx ⊢
        obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 ((hπ.2.2.2 _ _).1 hpx)
        have h0 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 0) hm
        rw [hscale] at h0
        simp [StripSurgery.angleStrip] at h0
        have ht : |p 0| ≤ 3 := hp 0
        have hσ : σ = l * p 0 + ((-m : ℤ) : ℝ) := by
          push_cast
          linarith
        have e := hflat' (p 0) s (-m) ht hs
        rw [Function.update_self, ← hσ] at e
        exact ⟨flatStrip (p 0, s), ⟨⟨(p 0, s), hs, rfl⟩,
          StripSurgery.flat_mem_standardBall ht hs⟩, e.symm⟩
      · rw [Function.update_of_ne hi] at hpx
        exact absurd ⟨_, hpx⟩ (hdisj i hi σ s hs)
    · rintro ⟨_, ⟨⟨⟨t, s⟩, hs, rfl⟩, hp⟩, rfl⟩
      have ht : |t| ≤ 3 := by simpa [flatStrip] using hp 0
      exact ⟨⟨a, l * t + (0 : ℤ), s, hs, hflat' t s 0 ht hs⟩, _, hp, rfl⟩
  have hwinΘ := bandSet_eq_of_window (f := Function.update c a g)
    (f' := Function.update (Function.update c a g) a g') (φ := φ) (i₀ := a) hl hl'
    (Θ := twistAngle) hB.2.2.2.1 hflat'
    (fun t s j ht hs => ?_) (fun τ s hτ => ?_) (fun i hi => Function.update_of_ne hi _ _)
    hinter.subset
  swap
  · obtain ⟨h1, h2⟩ := hflat _ (hwin t ht)
    have hlt : |l * t| < 1 / 2 := (hwin t ht).trans_lt hl'
    have he := two_pi_mul_twistStair_window hl hlt 0
    simp only [Int.cast_zero, zero_mul, zero_add] at he
    simp only [Function.update_self, hg', hφdef, hper hθ'k, hscale]
    congr 1
    simp [StripSurgery.angleStrip, hθ'def, he, Real.cos_add, Real.sin_add, h1, h2]
  swap
  · obtain ⟨j, hj⟩ := twistStair_of_one_le (l := l) (x := τ) (by linarith)
    simp only [Function.update_self, hg, hg']
    congr 1
    refine StripSurgery.angleStrip_congr ?_ ?_ s
    · simp only [hθ'def, hj, mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi]
    · simp only [hθ'def, hj, mul_comm (2 * Real.pi), Real.sin_add_int_mul_two_pi]
  have hsubball : StripSurgery.angleStrip twistAngle '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ⊆
      standardBall := by
    rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ k
    have h12 := StripSurgery.abs_angleStrip_le twistAngle t (abs_le.2 hs)
    fin_cases k
    · simpa [StripSurgery.angleStrip] using abs_le.2 ht
    · exact h12.1
    · exact h12.2
  refine ⟨φ, hφ, ⟨n, _, hB, rfl, a, 0, l, 1, hl.ne', abs_one, fun t ht s hs => ?_⟩, hinter,
    ?_, ?_⟩
  · have e := hflat' t s 0 (abs_le.2 ht) (abs_le.2 hs)
    simpa using e
  · change bandSet (Function.update (Function.update c a g) a g') ∩ _ = _
    rw [hwinΘ, union_inter_distrib_right, sdiff_inter_self, empty_union,
      inter_eq_left.2 (image_mono hsubball)]
    congr 1
    ext q
    constructor
    · rintro ⟨⟨t, s⟩, hts, rfl⟩
      exact ⟨⟨(t, s), abs_le.2 hts.2, rfl⟩, hsubball ⟨_, hts, rfl⟩⟩
    · rintro ⟨⟨⟨t, s⟩, hs, rfl⟩, hp⟩
      exact ⟨(t, s), ⟨abs_le.1 (by simpa [twistedStrip] using hp 0), abs_le.1 hs⟩, rfl⟩
  · change bandSet (Function.update c a g) \ _ =
      bandSet (Function.update (Function.update c a g) a g') \ _
    rw [hwinΘ, union_sdiff_distrib, Set.sdiff_sdiff, union_self,
      sdiff_eq_empty.2 (image_mono hsubball), union_empty]

namespace OrientedFramedLink

variable {X : Type*} {f : OrientedFramedLink I M → X}

/-- A function which does not see isotopies and twists of the framing does not see the turns of
a turning strip of a tube. -/
theorem apply_update_angleStrip_eq (hiso : ∀ L L', Isotopic L L' → f L = f L')
    (htw : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (k : Fin n) (g : ℝ × ℝ → M) (hb : IsBandFamily I b)
      (hg : IsBandFamily I (Function.update b k g)), IsFramingTwistAt o b k g →
        f ⟨n, _, hg⟩ = f ⟨n, b, hb⟩)
    (hc : IsBandFamily I c)
      (hπ : IsLatticeCover I π
        (AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))))
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    (hdisj : ∀ i, i ≠ a → ∀ s t, |t| ≤ 1 → c i (s, t) ∉ range π) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) {k : ℤ} (hθk : ∀ s, θ (s + 1) = θ s + k * (2 * Real.pi)) :
    f ⟨n, _, isBandFamily_update_angleStrip hc hπ hdisj hθ hθk⟩ =
      f ⟨n, _, isBandFamily_update_angleStrip hc hπ hdisj (θ := fun _ => 0) contDiff_const
        (k := 0) (by simp)⟩ := by
  -- the model with `k` turns, all made near the half integers
  have hst : ∀ j : ℤ, ContDiff ℝ ∞ fun s : ℝ => (j : ℝ) * (2 * Real.pi) *
      twistStair (1 / 8) (s - 1 / 2) := fun j => contDiff_const.mul
    ((contDiff_twistStair (by norm_num) (by norm_num)).comp (contDiff_id.sub contDiff_const))
  have hstk : ∀ (j : ℤ) (s : ℝ), (j : ℝ) * (2 * Real.pi) * twistStair (1 / 8) (s + 1 - 1 / 2) =
      (j : ℝ) * (2 * Real.pi) * twistStair (1 / 8) (s - 1 / 2) + (j : ℤ) * (2 * Real.pi) := by
    intro j s
    rw [show s + 1 - 1 / 2 = s - 1 / 2 + 1 by ring, twistStair_add_one]
    ring
  have step : ∀ j : ℤ,
      f ⟨n, _, isBandFamily_update_angleStrip hc hπ hdisj (hst (j + 1)) (hstk (j + 1))⟩ =
        f ⟨n, _, isBandFamily_update_angleStrip hc hπ hdisj (hst j) (hstk j)⟩ := by
    intro j
    have hflat : ∀ s : ℝ, |s| ≤ 3 * (1 / 20) →
        Real.cos ((j : ℝ) * (2 * Real.pi) * twistStair (1 / 8) (s - 1 / 2)) = 1 ∧
          Real.sin ((j : ℝ) * (2 * Real.pi) * twistStair (1 / 8) (s - 1 / 2)) = 0 := by
      intro s hs
      obtain ⟨i, hi⟩ := twistStair_of_one_le (l := 1 / 8) (x := s - 1 / 2) (by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), le_div_iff₀ (by norm_num)]
        have hs' := abs_le.1 hs
        rcases le_or_gt (round (s - 1 / 2)) (-1) with h | h
        · have h' : (round (s - 1 / 2) : ℝ) ≤ -1 := by exact_mod_cast h
          rw [abs_of_nonneg (by linarith)]
          linarith
        · have h' : (0 : ℝ) ≤ round (s - 1 / 2) := by
            have : (0 : ℤ) ≤ round (s - 1 / 2) := by omega
            exact_mod_cast this
          rw [abs_of_neg (by linarith)]
          linarith)
      have e : (j : ℝ) * (2 * Real.pi) * twistStair (1 / 8) (s - 1 / 2) =
          ((j * i : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hi]
        push_cast
        ring
      rw [e]
      exact ⟨Real.cos_int_mul_two_pi _, by simpa using Real.sin_add_int_mul_two_pi 0 (j * i)⟩
    have htw' := hπ.isFramingTwistAt_angleStrip hc ho hdisj (hst j) (hstk j)
      (l := 1 / 20) (by norm_num) (by norm_num) hflat
    have hnew : ContDiff ℝ ∞ fun s : ℝ => (j : ℝ) * (2 * Real.pi) *
        twistStair (1 / 8) (s - 1 / 2) + 2 * Real.pi * twistStair (1 / 20) s :=
      (hst j).add (contDiff_const.mul (contDiff_twistStair (by norm_num) (by norm_num)))
    have hnewk : ∀ s : ℝ, (j : ℝ) * (2 * Real.pi) * twistStair (1 / 8) (s + 1 - 1 / 2) +
        2 * Real.pi * twistStair (1 / 20) (s + 1) =
        (j : ℝ) * (2 * Real.pi) * twistStair (1 / 8) (s - 1 / 2) +
          2 * Real.pi * twistStair (1 / 20) s + ((j + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      intro s
      rw [hstk, twistStair_add_one]
      push_cast
      ring
    refine (hiso _ _ (isotopic_update_angleStrip hc hπ hdisj (hst (j + 1)) hnew (hstk (j + 1))
      hnewk)).trans ?_
    refine Eq.trans ?_ (htw _ _ _ _ (isBandFamily_update_angleStrip hc hπ hdisj (hst j) (hstk j))
      htw'.2.1 htw')
    exact hiso _ _ (isotopic_of_eqOn_strip _ _ fun i s t _ => by rw [Function.update_idem])
  refine (hiso _ _ (isotopic_update_angleStrip hc hπ hdisj hθ (hst k) hθk (hstk k))).trans ?_
  induction k using Int.induction_on generalizing θ with
  | zero =>
    exact hiso _ _ (isotopic_update_angleStrip hc hπ hdisj (θ' := fun _ => 0) (hst 0) contDiff_const
      (hstk 0) (by simp))
  | succ i ih => exact (step i).trans (ih (hst i) (hstk i))
  | pred i ih =>
    refine Eq.trans ?_ (ih (hst (-i)) (hstk (-i)))
    have e := step (-(i : ℤ) - 1)
    simp only [sub_add_cancel] at e
    exact e.symm

/-- A function which does not see isotopies and twists of the framing has the same value on two
families of bands which differ in one component only, along the same core. -/
theorem apply_eq_of_update_core_eq (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    (hiso : ∀ L L', Isotopic L L' → f L = f L')
    (htw : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (k : Fin n) (g : ℝ × ℝ → M) (hb : IsBandFamily I b)
      (hg : IsBandFamily I (Function.update b k g)), IsFramingTwistAt o b k g →
        f ⟨n, _, hg⟩ = f ⟨n, b, hb⟩)
    (hc : IsBandFamily I c) {c' : Fin n → ℝ × ℝ → M} (hc' : IsBandFamily I c')
    (hne : ∀ i, i ≠ a → c' i = c i) (hcore : ∀ s, c' a (s, 0) = c a (s, 0)) :
    f ⟨n, c, hc⟩ = f ⟨n, c', hc'⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := a.pos; omega⟩
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have hrest : IsBandFamily I fun j => c (a.succAbove j) :=
    hc.reindex Fin.succAbove_right_injective
  set Lrest : FramedLink I M := ⟨bandSet fun j => c (a.succAbove j), m, _, hrest, rfl⟩ with hLrest
  set U : TopologicalSpace.Opens M := ⟨(Lrest : Set M)ᶜ, Lrest.isClosed_coe.isOpen_compl⟩ with hU
  have hcoreU : ∀ s, c a (s, 0) ∈ (U : Set M) := by
    rintro s ⟨j, s', t', ht', h⟩
    exact Fin.succAbove_ne a j (hc.2.2.2.1 _ _ s' t' s 0 ht' h0 h).1
  obtain ⟨π, hπ, ho, hπax, hπU⟩ := CoreTube.exists_isLatticeCover_tube o hE (hc.1 a) (hc.2.1 a)
    (fun s => hc.2.2.1 a s 0 h0) (fun s s' h => (hc.2.2.2.1 a a s 0 s' 0 h0 h0 h).2.2)
    (fun s => hc.2.2.2.2 a s 0 h0) U.isOpen hcoreU
  have hdisj : ∀ i, i ≠ a → ∀ s t, |t| ≤ 1 → c i (s, t) ∉ range π := fun i hi s t ht hmem => by
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    exact hπU hmem ⟨j, s, t, ht, rfl⟩
  have hdisj' : ∀ i, i ≠ a → ∀ s t, |t| ≤ 1 → c' i (s, t) ∉ range π := fun i hi => by
    rw [hne i hi]
    exact hdisj i hi
  obtain ⟨θ, hθ, k, hθk, hi⟩ := exists_isotopic_angleStrip hc hπ ho hdisj hπax
  obtain ⟨θ', hθ', k', hθk', hi'⟩ := exists_isotopic_angleStrip hc' hπ ho hdisj'
    fun s => (hπax s).trans (hcore s).symm
  rw [hiso _ _ hi, hiso _ _ hi', apply_update_angleStrip_eq hiso htw hc hπ ho hdisj hθ hθk,
    apply_update_angleStrip_eq hiso htw hc' hπ ho hdisj' hθ' hθk']
  refine hiso _ _ (isotopic_of_eqOn_strip _ _ fun i s t _ => ?_)
  rcases eq_or_ne i a with rfl | hi
  · simp
  · simp [hi, hne i hi]

/-- **A function of framed oriented links which does not see twists depends on the cores only.**
Let `f` have the same value on isotopic links and on a link and the link with one more twist of
the framing of a component, in an oriented three-manifold.  Then `f` has the same value on two
numbered families of bands with the same cores. -/
theorem apply_eq_of_core_eq (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    (hiso : ∀ L L', Isotopic L L' → f L = f L')
    (htw : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (k : Fin n) (g : ℝ × ℝ → M) (hb : IsBandFamily I b)
      (hg : IsBandFamily I (Function.update b k g)), IsFramingTwistAt o b k g →
        f ⟨n, _, hg⟩ = f ⟨n, b, hb⟩)
    {b b' : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (hcore : ∀ i s, b' i (s, 0) = b i (s, 0)) : f ⟨n, b, hb⟩ = f ⟨n, b', hb'⟩ := by
  suffices key : ∀ (S : Finset (Fin n)) {b b' : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
      (hb' : IsBandFamily I b'), (∀ i s, b' i (s, 0) = b i (s, 0)) →
      (∀ i, i ∉ S → b' i = b i) → f ⟨n, b, hb⟩ = f ⟨n, b', hb'⟩ from
    key Finset.univ hb hb' hcore fun i hi => absurd (Finset.mem_univ i) hi
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro b b' hb hb' _ h
    obtain rfl : b' = b := funext fun i => h i (Finset.notMem_empty i)
    rfl
  | insert a S _ ih =>
    intro b b' hb hb' hcore h
    have hgerm : IsBandGerm I (Function.update b a (b' a)) :=
      hb.isBandGerm_update (hb'.1 a) (hb'.2.1 a) (hcore a) fun s =>
        hb'.2.2.1 a s 0 (by simp)
    obtain ⟨ε, hε, hfam⟩ := exists_pos_forall_isBandFamily_thinBand
      (Φ := fun _ : ℝ => Function.update b a (b' a))
      (fun i => (hgerm.1 i).comp contDiff_snd.contMDiff) fun _ _ => hgerm
    have hw : 0 < min ε 1 := lt_min hε one_pos
    have hd := hfam 0 (left_mem_Icc.2 zero_le_one) _ hw (min_le_left _ _)
    rw [hiso _ _ (isotopic_thinBand hb hw (min_le_right _ _)),
      hiso _ _ (isotopic_thinBand hb' hw (min_le_right _ _))]
    refine (apply_eq_of_update_core_eq o hE hiso htw _ hd (a := a) (fun i hi => ?_)
      fun s => ?_).trans (ih hd _ (fun i s => ?_) fun i hi => ?_)
    · funext p
      simp [thinBand, hi]
    · simp [thinBand_apply, hcore]
    · rw [thinBand_apply, thinBand_apply]
      rcases eq_or_ne i a with rfl | hi
      · simp
      · simp [hi, hcore]
    · funext p
      rcases eq_or_ne i a with rfl | hia
      · simp [thinBand]
      · simp [thinBand, hia, h i (by simp [hi, hia])]

end OrientedFramedLink

end Skein
