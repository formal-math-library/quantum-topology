/-
The closed annulus swept out by a band of a surface, and its twist.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Skein.ChebyshevFrobenius.LoopAnnulus
import Canon.Lemmas.Surface.AnnulusExtension
import Canon.Lemmas.Surface.TorusShear

/-!
# Annuli from bands

A band `τ : ℝ × ℝ → S` of a surface (`Skein.IsBandFamily`) has period `1` in its first variable,
so each of its sub-bands `ℝ × [a, b]`, `-1 ≤ a < b ≤ 1`, is the image of the closed annulus
`Circle × [0, 1]` under the map `Surface.AnnulusExtension.bandAnnulus τ a b`, which sends
`(exp (2 π i s), h)` to `τ (s, a + h (b - a))`.  This map is injective, smooth, and its
differential is invertible at every point, the two boundary circles included: it is an embedded
annulus in the sense of `Surface.AnnulusExtension.exists_twist`, which then gives the twist
about it.

A smooth simple closed curve of an oriented surface which misses a closed set `P` is the centre
line `t ↦ τ (t, 0)` of such a band whose annuli miss `P`.

## Main results

* `Surface.AnnulusExtension.bandAnnulus`: the annulus of a sub-band.
* `Surface.AnnulusExtension.injective_bandAnnulus`, `contMDiff_bandAnnulus`,
  `bijective_mfderiv_bandAnnulus`, `range_bandAnnulus`: it is an embedded annulus.
* `Surface.AnnulusExtension.exists_band_of_isLoop`: a simple closed curve off a closed set is
  the centre line of a band off that set.
* `Surface.AnnulusExtension.exists_twist_bandAnnulus`: the twist about the annulus of a sub-band.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Surface.AnnulusExtension

section Section

/-- A local section of the covering `(s, u) ↦ (exp (2 π i s), (u - a) / (b - a))` of the open
cylinder by the plane, on the closed annulus: the angle is measured by the branch of the
argument centred at `t₀`. -/
def bandSection (t₀ a b : ℝ) (p : Circle × Icc (0 : ℝ) 1) : ℝ × ℝ :=
  ((Complex.arg ((p.1 : ℂ) * (Circle.exp t₀ : ℂ)⁻¹) + t₀) / (2 * Real.pi), a + p.2 * (b - a))

/-- The covering of the open cylinder by the plane which the sections `bandSection t₀ a b`
invert. -/
def bandCover (a b : ℝ) (x : ℝ × ℝ) : Circle × ℝ :=
  (Circle.exp (2 * Real.pi * x.1), (x.2 - a) / (b - a))

/-- The angle of a section is an angle of the point. -/
theorem circleExp_bandSection (t₀ a b : ℝ) (p : Circle × Icc (0 : ℝ) 1) :
    Circle.exp (2 * Real.pi * (bandSection t₀ a b p).1) = p.1 := by
  have h : 2 * Real.pi * (bandSection t₀ a b p).1 =
      Complex.arg ((p.1 : ℂ) * (Circle.exp t₀ : ℂ)⁻¹) + t₀ := by
    simp only [bandSection]
    field_simp
  rw [h, Manifold.circleExp_arg_mul_inv_add]

/-- The sections are sections of the covering. -/
theorem bandCover_bandSection (t₀ : ℝ) {a b : ℝ} (hab : a ≠ b) (p : Circle × Icc (0 : ℝ) 1) :
    bandCover a b (bandSection t₀ a b p) = Prod.map id Subtype.val p := by
  refine Prod.ext (circleExp_bandSection t₀ a b p) ?_
  have h : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  simp only [bandCover, bandSection, Prod.map_snd]
  field_simp
  exact add_sub_cancel_left _ _

/-- The covering is smooth. -/
theorem contMDiff_bandCover (a b : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ (bandCover a b) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun x : ℝ × ℝ => 2 * Real.pi * x.1 :=
    (contDiff_const.mul contDiff_fst).contMDiff
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun x : ℝ × ℝ => (x.2 - a) / (b - a) :=
    ((contDiff_snd.sub contDiff_const).div_const _).contMDiff
  exact (contMDiff_circleExp.comp h1).prodMk h2

/-- The section centred at `t₀` is smooth at the points whose angle is not opposite to `t₀`. -/
theorem contMDiffAt_bandSection (t₀ a b : ℝ) {p : Circle × Icc (0 : ℝ) 1}
    (hp : (p.1 : ℂ) * (Circle.exp t₀ : ℂ)⁻¹ ∈ Complex.slitPlane) :
    ContMDiffAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) ∞ (bandSection t₀ a b) p := by
  have h1 : ContMDiffAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : Circle × Icc (0 : ℝ) 1 =>
        Complex.arg ((q.1 : ℂ) * (Circle.exp t₀ : ℂ)⁻¹) + t₀) p := by
    have h := (Manifold.contMDiffOn_arg_mul_inv_add (n := ∞) t₀).contMDiffAt
      ((Complex.isOpen_slitPlane.preimage (by fun_prop : Continuous fun z : Circle =>
        (z : ℂ) * (Circle.exp t₀ : ℂ)⁻¹)).mem_nhds hp)
    exact ContMDiffAt.comp p h contMDiffAt_fst
  have h2 : ContMDiffAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : Circle × Icc (0 : ℝ) 1 => (q.2 : ℝ)) p :=
    ContMDiffAt.comp p (contMDiff_subtypeVal_Icc p.2) contMDiffAt_snd
  have h3 : ContMDiffAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : Circle × Icc (0 : ℝ) 1 => a + (q.2 : ℝ) * (b - a)) p := by
    have hc : ContDiff ℝ ∞ fun u : ℝ => a + u * (b - a) := by fun_prop
    exact ContMDiffAt.comp (g := fun u : ℝ => a + u * (b - a)) p hc.contMDiff.contMDiffAt h2
  exact (h1.div_const _).prodMk_space h3

/-- The differential of a section is injective where the section is smooth. -/
theorem injective_mfderiv_bandSection (t₀ : ℝ) {a b : ℝ} (hab : a ≠ b)
    {p : Circle × Icc (0 : ℝ) 1}
    (hp : (p.1 : ℂ) * (Circle.exp t₀ : ℂ)⁻¹ ∈ Complex.slitPlane) :
    Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) (bandSection t₀ a b) p) := by
  -- the inclusion of the closed annulus into the open cylinder has injective differential,
  -- since the projection onto the closed annulus is a left inverse
  have hι : Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ, ℝ))
      (Prod.map (id : Circle → Circle) (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) p) := by
    have hf : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) 1
        (Prod.map (id : Circle → Circle) (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) :=
      ContMDiff.prodMap contMDiff_id contMDiff_subtypeVal_Icc
    have hfd : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ, ℝ))
        (Prod.map (id : Circle → Circle) (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) p :=
      hf.mdifferentiable one_ne_zero p
    have hg : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡∂ 1)) 1
        (Prod.map (id : Circle → Circle) (projIcc (0 : ℝ) 1 zero_le_one))
        ((univ : Set Circle) ×ˢ Icc (0 : ℝ) 1) :=
      ContMDiffOn.prodMap contMDiffOn_id contMDiffOn_projIcc
    have hgd : MDifferentiableWithinAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡∂ 1))
        (Prod.map (id : Circle → Circle) (projIcc (0 : ℝ) 1 zero_le_one))
        ((univ : Set Circle) ×ˢ Icc (0 : ℝ) 1)
        (Prod.map (id : Circle → Circle) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) p) :=
      (hg _ ⟨mem_univ _, p.2.2⟩).mdifferentiableWithinAt one_ne_zero
    have hgf : Prod.map (id : Circle → Circle) (projIcc (0 : ℝ) 1 zero_le_one) ∘
        Prod.map (id : Circle → Circle) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) = id :=
      funext fun q => Prod.ext rfl (projIcc_val zero_le_one q.2)
    obtain ⟨G, hG⟩ : ∃ G, HasMFDerivWithinAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡∂ 1))
        (Prod.map (id : Circle → Circle) (projIcc (0 : ℝ) 1 zero_le_one))
        ((univ : Set Circle) ×ˢ Icc (0 : ℝ) 1)
        (Prod.map (id : Circle → Circle) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) p) G :=
      ⟨_, hgd.hasMFDerivWithinAt⟩
    have h := HasMFDerivWithinAt.comp p hG (hasMFDerivWithinAt_univ.2 hfd.hasMFDerivAt)
      (fun q _ => ⟨mem_univ _, q.2.2⟩)
    have h1 := (hasMFDerivWithinAt_univ.1 h).mfderiv
    rw [hgf, mfderiv_id] at h1
    intro v w hvw
    have hv := DFunLike.congr_fun h1 v
    have hw := DFunLike.congr_fun h1 w
    exact hv.trans ((congrArg (fun u => G u) hvw).trans hw.symm)
  have hcomp : bandCover a b ∘ bandSection t₀ a b =
      Prod.map id (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
    funext (bandCover_bandSection t₀ hab)
  have hL : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (bandCover a b)
      (bandSection t₀ a b p) :=
    (contMDiff_bandCover a b).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) (bandSection t₀ a b) p :=
    (contMDiffAt_bandSection t₀ a b hp).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp p hL hs
  rw [hcomp] at h1
  intro v w hvw
  apply hι
  rw [h1]
  change mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (bandCover a b) (bandSection t₀ a b p)
      (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) (bandSection t₀ a b) p v) =
    mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (bandCover a b) (bandSection t₀ a b p)
      (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) (bandSection t₀ a b) p w)
  rw [hvw]

end Section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The map of the closed annulus onto the sub-band `ℝ × [a, b]` of the band `τ`: the point
`(exp (2 π i s), h)` goes to `τ (s, a + h (b - a))` when `τ` has period `1` in its first
variable (`bandAnnulus_exp`). -/
def bandAnnulus (τ : ℝ × ℝ → S) (a b : ℝ) (p : Circle × Icc (0 : ℝ) 1) : S :=
  τ (Complex.arg (p.1 : ℂ) / (2 * Real.pi), a + p.2 * (b - a))

omit [TopologicalSpace S] in
/-- A map of period `1` in its first variable takes the same values at first coordinates with
the same angle. -/
theorem band_eq_of_circleExp_eq {τ : ℝ × ℝ → S} (hper : ∀ s t, τ (s + 1, t) = τ (s, t)) {s s' : ℝ}
    (h : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * s')) (t : ℝ) :
    τ (s, t) = τ (s', t) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hs : s = s' + m * 1 := by
    have h2 : (2 * Real.pi) * s = (2 * Real.pi) * (s' + m * 1) := by rw [hm]; ring
    exact mul_left_cancel₀ (by positivity) h2
  have hp : Periodic (fun s => τ (s, t)) 1 := fun s => hper s t
  rw [hs]
  exact hp.int_mul m s'

omit [TopologicalSpace S] in
/-- The annulus of a sub-band, at a point with the angle `2 π s`. -/
theorem bandAnnulus_of_circleExp_eq {τ : ℝ × ℝ → S} (hper : ∀ s t, τ (s + 1, t) = τ (s, t))
    (a b : ℝ) {s : ℝ} {p : Circle × Icc (0 : ℝ) 1} (h : Circle.exp (2 * Real.pi * s) = p.1) :
    bandAnnulus τ a b p = τ (s, a + p.2 * (b - a)) := by
  refine band_eq_of_circleExp_eq hper ?_ _
  rw [h, mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0), Circle.exp_arg]

omit [TopologicalSpace S] in
/-- **The annulus of a sub-band in the coordinates of the band.** -/
theorem bandAnnulus_exp {τ : ℝ × ℝ → S} (hper : ∀ s t, τ (s + 1, t) = τ (s, t)) (a b s : ℝ)
    (h : Icc (0 : ℝ) 1) :
    bandAnnulus τ a b (Circle.exp (2 * Real.pi * s), h) = τ (s, a + h * (b - a)) :=
  bandAnnulus_of_circleExp_eq hper a b rfl

omit [TopologicalSpace S] in
/-- The annulus of a sub-band is the band composed with any of the local sections. -/
theorem bandAnnulus_eq_comp_bandSection {τ : ℝ × ℝ → S}
    (hper : ∀ s t, τ (s + 1, t) = τ (s, t)) (t₀ a b : ℝ) :
    bandAnnulus τ a b = τ ∘ bandSection t₀ a b :=
  funext fun p => bandAnnulus_of_circleExp_eq hper a b (circleExp_bandSection t₀ a b p)

/-- The second coordinate of the points of a sub-band of the band `ℝ × [-1, 1]`. -/
theorem abs_add_mul_sub_le {a b : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (h : Icc (0 : ℝ) 1) : |a + h * (b - a)| ≤ 1 := by
  have h0 := h.2.1
  have h1 := h.2.2
  rw [abs_le]
  constructor
  · exact le_add_of_le_of_nonneg ha (mul_nonneg h0 (sub_nonneg.2 hab.le))
  · nlinarith

variable {τ : ℝ × ℝ → S}

/-- The annulus of a sub-band of a band is injective. -/
theorem injective_bandAnnulus (hτ : Skein.IsBandFamily I fun _ : Fin 1 => τ) {a b : ℝ}
    (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) : Injective (bandAnnulus τ a b) := by
  intro p q hpq
  obtain ⟨-, h1, k, hk⟩ := hτ.2.2.2.1 0 0 _ _ _ _ (abs_add_mul_sub_le ha hab hb p.2)
    (abs_add_mul_sub_le ha hab hb q.2) hpq
  have h2 : (p.2 : ℝ) = q.2 := by
    have h3 : (p.2 : ℝ) * (b - a) = q.2 * (b - a) := by linarith
    exact mul_right_cancel₀ (sub_pos.2 hab).ne' h3
  have h4 : Circle.exp (Complex.arg (q.1 : ℂ)) = Circle.exp (Complex.arg (p.1 : ℂ)) := by
    refine Circle.exp_eq_exp.2 ⟨k, ?_⟩
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    field_simp at hk
    linarith
  rw [Circle.exp_arg, Circle.exp_arg] at h4
  exact Prod.ext h4.symm (Subtype.ext h2)

omit [TopologicalSpace S] in
/-- The image of the annulus of a sub-band is the sub-band. -/
theorem range_bandAnnulus (hper : ∀ s t, τ (s + 1, t) = τ (s, t)) {a b : ℝ} (hab : a < b) :
    range (bandAnnulus τ a b) = τ '' (univ ×ˢ Icc a b) := by
  have hba : 0 < b - a := sub_pos.2 hab
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨_, ⟨mem_univ _, ?_, ?_⟩, rfl⟩
    · have := mul_nonneg p.2.2.1 hba.le
      exact le_add_of_nonneg_right this
    · have := mul_le_mul_of_nonneg_right p.2.2.2 hba.le
      linarith
  · rintro ⟨⟨s, t⟩, ⟨-, ht1, ht2⟩, rfl⟩
    refine ⟨(Circle.exp (2 * Real.pi * s), ⟨(t - a) / (b - a), div_nonneg (sub_nonneg.2 ht1) hba.le,
      (div_le_one hba).2 (sub_le_sub ht2 le_rfl)⟩), ?_⟩
    rw [bandAnnulus_exp hper]
    congr 2
    field_simp
    ring

/-- The annulus of a sub-band of a band is smooth. -/
theorem contMDiff_bandAnnulus (hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ τ)
    (hper : ∀ s t, τ (s + 1, t) = τ (s, t)) (a b : ℝ) :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ (bandAnnulus τ a b) := by
  intro p
  rw [bandAnnulus_eq_comp_bandSection hper (Complex.arg (p.1 : ℂ)) a b]
  refine ContMDiffAt.comp p (hsm _) (contMDiffAt_bandSection _ a b ?_)
  rw [Circle.exp_arg, mul_inv_cancel₀ (Circle.coe_ne_zero _)]
  exact Complex.one_mem_slitPlane

/-- The differential of the annulus of a sub-band of a band of a surface is invertible at every
point, the two boundary circles included. -/
theorem bijective_mfderiv_bandAnnulus [IsManifold I ∞ S] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2) (hτ : Skein.IsBandFamily I fun _ : Fin 1 => τ) {a b : ℝ}
    (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) (p : Circle × Icc (0 : ℝ) 1) :
    Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I (bandAnnulus τ a b) p) := by
  have hp : (p.1 : ℂ) * (Circle.exp (Complex.arg (p.1 : ℂ)) : ℂ)⁻¹ ∈ Complex.slitPlane := by
    rw [Circle.exp_arg, mul_inv_cancel₀ (Circle.coe_ne_zero _)]
    exact Complex.one_mem_slitPlane
  set σ := bandSection (Complex.arg (p.1 : ℂ)) a b with hσ
  have hd1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I τ (σ p) := (hτ.1 0).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) σ p :=
    (contMDiffAt_bandSection _ a b hp).mdifferentiableAt (by simp)
  have hinj : Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I (bandAnnulus τ a b) p) := by
    rw [bandAnnulus_eq_comp_bandSection (hτ.2.1 0) (Complex.arg (p.1 : ℂ)) a b,
      mfderiv_comp p hd1 hd2]
    exact (hτ.2.2.1 0 _ _ (abs_add_mul_sub_le ha hab hb p.2)).comp
      (injective_mfderiv_bandSection _ hab.ne hp)
  let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] E :=
    mfderiv ((𝓡 1).prod (𝓡∂ 1)) I (bandAnnulus τ a b) p
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) =
      Module.finrank ℝ E := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, hE]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (D : _ →ₗ[ℝ] _)) hdim).1 hinj⟩

omit [TopologicalSpace S] in
/-- The annulus of a sub-band of a band which misses `P` misses `P`. -/
theorem disjoint_range_bandAnnulus {P : Set S} (hτP : ∀ s t, |t| ≤ 1 → τ (s, t) ∉ P) {a b : ℝ}
    (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) : Disjoint (range (bandAnnulus τ a b)) P := by
  refine Set.disjoint_left.2 ?_
  rintro x ⟨p, rfl⟩ hx
  exact hτP _ _ (abs_add_mul_sub_le ha hab hb p.2) hx

variable [IsManifold I ∞ S] [T2Space S] [FiniteDimensional ℝ E]

/-- **A simple closed curve off a closed set is the centre line of a band off that set.**  A
parametrised smooth simple closed curve in the interior of an oriented Hausdorff surface which
misses the closed set `P` is the centre line of an embedded annulus which misses `P`. -/
theorem exists_band_of_isLoop (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S)
    {γ : ℝ → S} (hγ : Skein.KCF.IsLoop I γ) {P : Set S} (hP : IsClosed P)
    (hγP : ∀ t, γ t ∉ P) :
    ∃ τ : ℝ × ℝ → S, Skein.IsBandFamily I (fun _ : Fin 1 => τ) ∧ (∀ t, τ (t, 0) = γ t) ∧
      ∀ s t, |t| ≤ 1 → τ (s, t) ∉ P := by
  obtain ⟨τ₀, hτ₀, hcore⟩ := Skein.KCF.exists_isBandFamily_of_isLoop hE o hγ
  -- a thinner band misses `P`
  have hn : IsOpen (τ₀ ⁻¹' Pᶜ) := hP.isOpen_compl.preimage (hτ₀.1 0).continuous
  have hsub : Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆ τ₀ ⁻¹' Pᶜ := by
    rintro ⟨s, t⟩ ⟨-, ht⟩
    rw [mem_singleton_iff] at ht
    subst ht
    change τ₀ (s, 0) ∉ P
    rw [hcore]
    exact hγP s
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hn hsub
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  have hw : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
  have hw1 : min (ε / 2) 1 ≤ 1 := min_le_right _ _
  set w := min (ε / 2) 1 with hwdef
  refine ⟨fun p => τ₀ (p.1, w * p.2), ?_, fun t => ?_, fun s t ht => ?_⟩
  · have h := hτ₀.thinBand hw hw1
    have he : Skein.thinBand w (fun _ : Fin 1 => τ₀) = fun _ p => τ₀ (p.1, w * p.2) := by
      funext i p
      exact Skein.thinBand_apply w _ i p.1 p.2
    rwa [he] at h
  · change τ₀ (t, w * 0) = γ t
    rw [mul_zero, hcore]
  · have hp : Periodic (fun s => τ₀ (s, w * t)) 1 := fun s => hτ₀.2.1 0 s _
    have h1 : τ₀ (s, w * t) = τ₀ (Int.fract s, w * t) := by
      have h2 := hp.int_mul ⌊s⌋ (Int.fract s)
      rw [mul_one, Int.fract_add_floor] at h2
      exact h2
    change τ₀ (s, w * t) ∉ P
    rw [h1]
    refine huv (⟨hu ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, hεv ?_⟩ :
      (Int.fract s, w * t) ∈ u ×ˢ v)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hw]
    calc w * |t| ≤ w * 1 := mul_le_mul_of_nonneg_left ht hw.le
      _ = w := mul_one w
      _ ≤ ε / 2 := min_le_left _ _
      _ < ε := half_lt_self hε

/-- **The twist about the annulus of a sub-band.**  For a band `τ` of an oriented Hausdorff
surface whose annulus misses `P`, some member of `Surface.diffeoGroup o P` is the identity off
the sub-band `ℝ × [a, b]` and, read through `bandAnnulus τ a b`, the twist of the annulus by one
turn. -/
theorem exists_twist_bandAnnulus (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S)
    {P : Set S} (hτ : Skein.IsBandFamily I fun _ : Fin 1 => τ)
    (hτP : ∀ s t, |t| ≤ 1 → τ (s, t) ∉ P) {a b : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ f : diffeoGroup o P,
      (∀ p, (f : S ≃ₜ S) (bandAnnulus τ a b p) = bandAnnulus τ a b (AnnulusTwist.twist 1 p)) ∧
      ∀ x, x ∉ range (bandAnnulus τ a b) → (f : S ≃ₜ S) x = x :=
  exists_twist o (injective_bandAnnulus hτ ha hab hb)
    (contMDiff_bandAnnulus (hτ.1 0) (hτ.2.1 0) a b)
    (bijective_mfderiv_bandAnnulus hE hτ ha hab hb) (disjoint_range_bandAnnulus hτP ha hab hb)

end Surface.AnnulusExtension
