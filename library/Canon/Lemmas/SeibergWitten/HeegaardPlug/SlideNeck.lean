/-
Slides in the neck of a handle move a line of their fields.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatNeck
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidingLine
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedHandle

/-!
# Slides are sliding lines

Near the plane of the neck the fields of a slide have length at least one, and along the moved line
they have length one. So the length is stationary there.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.exists_isSlidingLine`: **slides move lines.**
-/

open Complex Filter HeegaardFloer Manifold Matrix Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {j : Fin g ⊕ Fin g} {E : Slide}
  {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ → ExactField o}

/-- The line moves in the ball of the handle. -/
theorem Slide.IsFlat.part_subset {w d B : ℝ} {H : Handle w d} {E : Slide} (hE : E.IsFlat w d)
    (hB : H.radius d + 1 ≤ B) : E.part H ⊆ ball 0 B := fun p hp => by
  have h1 : 0 < H.radius d := H.radius_pos (by linarith [hE.one_le, hE.lt, hE.le_sub])
  have h2 : √(p 0 ^ 2 + p 1 ^ 2) < H.radius d :=
    hp.1.2.trans_lt (H.strictMono_radius (by linarith [hE.le_sub]))
  rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (by linarith), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  have h3 := (Real.sqrt_lt (by positivity) h1.le).1 h2
  have h4 := (sq_le_one_iff_abs_le_one _).2 hp.2
  nlinarith

/-- The neck in coordinates in which the graph of `k` is a line. -/
private theorem AlignedField.mfderiv_neck_add {k : ℝ → ℝ} {q : ℂ × ℝ}
    (hk : DifferentiableAt ℝ k q.2)
    (h : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) (q.1 + k q.2, q.2)) (u : ℂ × ℝ) :
    mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (fun p => N.neck j (p.1 + k p.2, p.2)) q u =
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) (q.1 + k q.2, q.2)
        (u.1 + (deriv k q.2 * u.2 : ℝ), u.2) := by
  have h1 : HasFDerivAt (fun p : ℂ × ℝ => (p.1 + (k p.2 : ℂ), p.2)) _ q :=
    (hasFDerivAt_fst.add (ofRealCLM.hasFDerivAt.comp q
      (hk.hasDerivAt.comp_hasFDerivAt q hasFDerivAt_snd))).prodMk hasFDerivAt_snd
  refine (congrArg (fun D : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => D u)
    (HasMFDerivAt.comp q h.hasMFDerivAt h1.hasMFDerivAt).mfderiv).trans ?_
  refine congrArg (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) (q.1 + k q.2, q.2)) (Prod.ext ?_ rfl)
  change u.1 + ((deriv k q.2 • u.2 : ℝ) : ℂ) = _
  rw [smul_eq_mul]

/-- The field of a slide near the moved line. -/
private theorem AlignedField.IsSlide.dotProduct_self_eq (h : N.IsSlide j E Θ K) (hμ : 0 < μ)
    {r : ℝ} (hr : N.HasNeckMetric j E r (K 0)) {s t : ℝ} {z : ℂ} (ht : t ∈ Ioo 0 d)
    (hz : |z.im| < r) (hK : (K s).vector ((K s).field (N.neck j (z, t))) (N.neck j (z, t)) =
      (zeroSign j / μ) • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) (z, t) (E.vector s (z, t))) :
    ∃ f : ℝ, (K s).field (N.neck j (z, t)) ⬝ᵥ (K s).field (N.neck j (z, t)) =
      1 + (z.im * f) ^ 2 := by
  have h1 := hr z t ht hz ((zeroSign j / μ) • E.vector s (z, t)) ((K s).field (N.neck j (z, t)))
    ((map_smul (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j) (z, t)) (zeroSign j / μ)
      (E.vector s (z, t))).trans (hK.symm.trans (by simp only [ExactField.vector, h.frame_eq s])))
  have hσ : zeroSign j ^ 2 = 1 := by cases j <;> simp [zeroSign]
  have hb := abs_le.1 (h.isFlat.abs_width_sub_le z.re t)
  have hb0 : 0 < E.width (z.re, t) := by linarith
  have hD : E.density s z.re t ^ 2 *
      ((E.slope s t + E.shear (z.re, t)) ^ 2 + E.width (z.re, t) ^ 2) = 1 := by
    rw [Slide.density, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  refine ⟨E.width (z.re, t) * (deriv (fun t => E.density s z.re t) t +
    E.slope s t * deriv (fun x => E.density s x t) z.re), h1.trans ?_⟩
  simp only [Slide.vector, Prod.smul_fst, Prod.smul_snd, smul_re, smul_im, smul_eq_mul]
  field_simp
  rw [hσ]
  linear_combination hD

/-- **Slides are lines that slide**, in the handle. -/
theorem AlignedField.IsSlide.exists_isSlidingLine (h : N.IsSlide j E Θ K) (hw : 0 < w) (hμ : 0 < μ)
    (hB : H.radius d + 1 ≤ B) : ∃ Z : ℝ → M → Fin 3 → ℝ, ∀ᶠ ζ in 𝓝[>] 0,
      let n (p : ℂ × ℝ) : M := N.neck j (p.1 + E.curve (0, p.2), p.2)
      IsSlidingLine K Θ Z n E.first E.last ζ ∧
        MapsTo n (lineBox E.first E.last ζ) (N.handle j).target := by
  have hE := h.isFlat
  obtain ⟨r, hr, hmetric, hslide⟩ := h.exists_pos
  have hcore := H.core_pos
  let κ := min (min 1 r) (min (w / 2) (π * H.core ^ 2 / (2 * w)))
  have hκ : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hκr : κ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have hκw : κ ≤ w / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hball {p : ℂ × ℝ} (hp : |p.1.im| ≤ κ) (ht : p.2 ∈ Ioo 0 d) :
      neckPoint w H.radius p ∈ ball 0 B := by
    refine mem_ball_zero_iff.2 ((H.norm_neckPoint_le hw.le ⟨ht.1.le, ht.2.le⟩ hp).trans_lt
      (lt_of_lt_of_le ?_ hB))
    gcongr
    rw [div_lt_one (by positivity)]
    have h1 : κ ≤ π * H.core ^ 2 / (2 * w) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 < π * H.core ^ 2 := by positivity
    linarith
  have hcurve (s : ℝ) : ContDiff ℝ ∞ fun t => E.curve (s, t) :=
    hE.contDiff_curve.comp (contDiff_const.prodMk contDiff_id)
  -- the moved line
  have hline {s t : ℝ} (ht : t ∈ Ioo 0 d) :
      Θ s (N.neck j ((0 : ℂ) + E.curve (0, t), t)) = N.neck j (E.curve (s, t), t) := by
    obtain ⟨⟨y, hy, h1⟩, -⟩ := hslide s (0 + E.curve (0, t)) t ht (by simpa)
    rw [h1, hy (by simp)]
    exact congrArg (N.neck j) (Prod.ext (Complex.ext (by simp) (by simp)) rfl)
  refine ⟨fun s y => (K 0).coord y (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s' => Θ s' ((Θ s).symm y)) s
    (1 : ℝ)), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hκ] with ζ hζ
  have ht {t : ℝ} (h : t ∈ Ioo (E.first - ζ) (E.last + ζ)) : t ∈ Ioo 0 d :=
    ⟨by linarith [h.1, hE.one_le, hζ.2], by linarith [h.2, hE.le_sub, hζ.2]⟩
  have him {p : ℂ × ℝ} (hp : p ∈ lineBox E.first E.last ζ) : |p.1.im| < κ ∧ |p.1.re| < ζ := by
    have h1 := mem_ball_zero_iff.1 hp.1
    exact ⟨((abs_im_le_norm _).trans_lt h1).trans hζ.2, (abs_re_le_norm _).trans_lt h1⟩
  have hsource {p : ℂ × ℝ} (hp : p ∈ lineBox E.first E.last ζ) :
      neckPoint w H.radius (p.1 + (E.curve (0, p.2) : ℂ), p.2) ∈ (N.handle j).source :=
    (N.isScaled j).source_eq ▸ hball (by simpa using (him hp).1.le) (ht hp.2)
  refine ⟨⟨h.isIsotopy, h.frame_eq, h.pullback_form, fun s y => ?_, fun p hp => ?_,
    fun p hp p' hp' hpp => ?_, fun t ht' => ?_, fun s t ht' => ?_, fun s t ht' ht'' => ?_⟩,
    fun p hp => (N.handle j).map_source (hsource hp)⟩
  · have h1 : (fun s' => Θ s' ((Θ s).symm (Θ s y))) = fun s' => Θ s' y := by
      simp only [(Θ s).symm_apply_apply]
    refine Eq.trans ?_ (congrArg (fun f : ℝ → M => (K 0).vector ((K 0).coord (Θ s y)
      (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f s (1 : ℝ))) (Θ s y)) h1.symm)
    exact ((K 0).vector_coord _ _).symm
  · have hf : ContDiff ℝ ∞ fun p : ℂ × ℝ => (p.1 + (E.curve (0, p.2) : ℂ), p.2) :=
      (contDiff_fst.add (ofRealCLM.contDiff.comp ((hcurve 0).comp contDiff_snd))).prodMk
        contDiff_snd
    have hs {p : ℂ × ℝ} (hp : p ∈ lineBox E.first E.last ζ) :
        ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (N.neck j) (p.1 + (E.curve (0, p.2) : ℂ), p.2) := by
      have h1 : |(p.1 + (E.curve (0, p.2) : ℂ)).im| < κ := by simpa using (him hp).1
      exact N.contMDiffAt_neck j ⟨(ht hp.2).1, (ht hp.2).2.le⟩ (h1.le.trans hκ1)
        (hball h1.le (ht hp.2))
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      ?_ ?_
    · filter_upwards [(isOpen_ball.prod isOpen_Ioo).mem_nhds hp] with p hp
      exact ContMDiffAt.comp (g := N.neck j) p (hs hp) hf.contMDiff.contMDiffAt
    · have h1 : |(p.1 + (E.curve (0, p.2) : ℂ)).im| < κ := by simpa using (him hp).1
      have h2 : Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3)
          (fun p => N.neck j (p.1 + E.curve (0, p.2), p.2)) p) := fun v => by
        obtain ⟨u, hu⟩ := N.exists_mfderiv_neck_eq j hμ
          (q := (p.1 + (E.curve (0, p.2) : ℂ), p.2)) ⟨(ht hp.2).1, (ht hp.2).2.le⟩
          (h1.le.trans hκ1) (hball h1.le (ht hp.2)) v
        refine ⟨(u.1 - (deriv (fun t => E.curve (0, t)) p.2 * u.2 : ℝ), u.2), ?_⟩
        refine (AlignedField.mfderiv_neck_add ((hcurve 0).differentiable (by simp) _)
          ((hs hp).mdifferentiableAt (by simp)) _).trans (Eq.trans ?_ hu)
        simp
      have h3 : Module.finrank ℝ (ℂ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
      exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h3).2 h2, h2⟩
  · obtain ⟨h2, h3, k, hk⟩ := H.eq_of_neckPoint_eq (ht hp.2).1.le (ht hp'.2).1.le
      ((N.handle j).injOn (hsource hp) (hsource hp') hpp)
    simp only [h2, add_re, add_im, ofReal_re, ofReal_im, add_zero, add_sub_add_right_eq_sub]
      at h3 hk
    have h4 := abs_lt.1 (him hp).2
    have h5 := abs_lt.1 (him hp').2
    have h6 : |(k : ℝ)| < 1 := by
      rw [← mul_lt_mul_iff_left₀ hw, ← abs_of_pos hw, ← abs_mul, abs_of_pos hw, ← hk, one_mul,
        abs_lt]
      constructor <;> linarith [hζ.2]
    have h7 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
    rw [h7, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    exact Prod.ext (Complex.ext hk h3) h2
  · have h1 := (hslide 0 ((0 : ℂ) + E.curve (0, t)) t (ht ht') (by simpa)).2 (by simpa)
    refine ⟨zeroSign j / μ * (E.width (E.curve (0, t), t) * E.density 0 (E.curve (0, t)) t),
      h1.trans ?_⟩
    have h2 := AlignedField.mfderiv_neck_add (N := N) (j := j) (q := ((0 : ℂ), t))
      ((hcurve 0).differentiable (by simp) t)
      ((N.contMDiffAt_neck j (q := ((0 : ℂ) + E.curve (0, t), t)) ⟨(ht ht').1, (ht ht').2.le⟩
        (by simp) (hball (by simpa using hκ.le) (ht ht'))).mdifferentiableAt (by simp))
          ((0 : ℂ), (1 : ℝ))
    have h3 : E.vector 0 ((0 : ℂ) + E.curve (0, t), t) =
        (E.width (E.curve (0, t), t) * E.density 0 (E.curve (0, t)) t) •
          ((0 : ℂ) + (deriv (fun t => E.curve (0, t)) t * 1 : ℝ), (1 : ℝ)) := by
      simp only [Slide.vector]
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [Slide.slope]
      ring
    rw [mul_smul, h3]
    exact congrArg ((zeroSign j / μ) • ·) ((map_smul (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck j)
      ((0 : ℂ) + E.curve (0, t), t)) _ _).trans (congrArg ((E.width (E.curve (0, t), t) *
        E.density 0 (E.curve (0, t)) t) • ·) h2.symm))
  · dsimp only
    rw [hline (ht ht')]
    set q : ℂ × ℝ := (E.curve (s, t), t) with hq
    have h1 {p : ℂ × ℝ} (hp : p.2 ∈ Ioo 0 d) (hp' : |p.1.im| < r)
        (hp'' : |p.1.re - E.curve (s, p.2)| < r) := h.dotProduct_self_eq hμ hmetric hp hp'
      ((hslide s p.1 p.2 hp hp').2 hp'')
    have h2 : (K s).field (N.neck j q) ⬝ᵥ (K s).field (N.neck j q) = 1 := by
      obtain ⟨f, hf⟩ := h1 (p := q) (ht ht') (by simpa [hq]) (by simpa [hq])
      simpa [hq] using hf
    refine ⟨h2, ?_⟩
    have h3 := N.contMDiffAt_neck j (q := q) ⟨(ht ht').1, (ht ht').2.le⟩ (by simp [hq])
      (hball (by simpa [hq] using hκ.le) (ht ht'))
    let f (y : M) : ℝ := (K s).field y ⬝ᵥ (K s).field y
    have h4 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := by
      have h5 : ContDiff ℝ ∞ fun a : Fin 3 → ℝ => a ⬝ᵥ a := by
        simp only [dotProduct]
        fun_prop
      exact h5.contMDiff.comp (K s).contMDiff
    have h5 : IsLocalMin (f ∘ N.neck j) q := by
      have h6 : Continuous fun p : ℂ × ℝ => |p.1.re - E.curve (s, p.2)| :=
        ((continuous_re.comp continuous_fst).sub ((hcurve s).continuous.comp continuous_snd)).abs
      filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds (ht ht' : q.2 ∈ Ioo 0 d),
        (continuous_im.comp continuous_fst).abs.continuousAt.eventually_lt continuousAt_const
          (by simpa [hq] : |q.1.im| < r),
        h6.continuousAt.eventually_lt continuousAt_const
          (by simpa [hq] : |q.1.re - E.curve (s, q.2)| < r)] with p hp hp' hp''
      obtain ⟨f', hf⟩ := h1 hp hp' hp''
      change (K s).field (N.neck j q) ⬝ᵥ (K s).field (N.neck j q) ≤ _
      rw [h2]
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans hf.ge
    ext v
    obtain ⟨u, rfl⟩ := N.exists_mfderiv_neck_eq j hμ (q := q) ⟨(ht ht').1, (ht ht').2.le⟩
      (by simp [hq]) (hball (by simpa [hq] using hκ.le) (ht ht')) v
    have h6 := HasMFDerivAt.comp q ((h4 (N.neck j q)).mdifferentiableAt (by simp)).hasMFDerivAt
      (h3.mdifferentiableAt (by simp)).hasMFDerivAt
    exact congrArg (fun D : ℂ × ℝ →L[ℝ] ℝ => D u)
      (IsLocalMin.hasFDerivAt_eq_zero h5 (hasMFDerivAt_iff_hasFDerivAt.1 h6))
  · have h1 (s' : ℝ) : Θ s' (N.neck j ((0 : ℂ) + E.curve (0, t), t)) =
        N.neck j (E.curve (0, t), t) := by
      rw [hline (ht ht'), hE.curve_eq s' t ht'']
    have h2 : (fun s' => Θ s' ((Θ s).symm (Θ s (N.neck j ((0 : ℂ) + E.curve (0, t), t))))) =
        fun _ => N.neck j (E.curve (0, t), t) :=
      funext fun s' => by rw [(Θ s).symm_apply_apply, h1]
    have h3 : (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s' => Θ s' ((Θ s).symm
        (Θ s (N.neck j ((0 : ℂ) + E.curve (0, t), t))))) s (1 : ℝ)) = 0 := by
      rw [h2, mfderiv_const]
      rfl
    have h4 := (congrArg ((K 0).coord (Θ s (N.neck j ((0 : ℂ) + E.curve (0, t), t)))) h3).trans
      (map_zero _)
    exact (congrArg (· ⨯₃ _) h4).trans (by simp)

end SeibergWitten.HeegaardPlug
