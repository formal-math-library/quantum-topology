import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons.Abelian
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.FlatData
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The exact part of the Chern–Simons form

A cutoff vanishes about the cores and is one outside the tubes. With it the twist along the fibre
and the weighted diagonal of the connection give two pairs of a function and a one-form, whose
exact three-forms take out the Chern–Simons form outside the tubes.

## Main definitions

* `Canon.SeifertDecomposition.FlatData.remainder`: what is left of the density.

## Main results

* `Canon.SeifertDecomposition.FlatData.pairs_eq`,
  `Canon.SeifertDecomposition.FlatData.remainder_change`,
  `Canon.SeifertDecomposition.FlatData.sum_integral_remainder`
-/

noncomputable section

open Set Filter Topology Function Matrix Metric MeasureTheory
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

/-- The derivative of a function to the circle. -/
theorem fderiv_eq_argDifferential {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℂ}
    {U : Set V} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (h1 : ∀ y ∈ U, ‖f y‖ = 1) {t : V}
    (ht : t ∈ U) (v : V) :
    fderiv ℝ f t v = f t * ((argDifferential 𝓘(ℝ, V) f t v : ℝ) : ℂ) * Complex.I := by
  obtain ⟨W, a, hW, htW, -, ha, hfa⟩ := exists_localArg hU hf.contMDiffOn h1 ht
  have had : DifferentiableAt ℝ a t :=
    ((ha.contMDiffAt (hW.mem_nhds htW)).contDiffAt).differentiableAt (by simp)
  have hd : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
      (Complex.exp ((a t : ℂ) * Complex.I) * Complex.I) (a t) :=
    (((hasDerivAt_id (a t)).ofReal_comp).mul_const Complex.I).cexp.congr_deriv (by simp)
  have e : f =ᶠ[𝓝 t] (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I)) ∘ a :=
    eventually_of_mem (hW.mem_nhds htW) fun y hy => (hfa y hy).1
  have ev : argDifferential 𝓘(ℝ, V) f t v = fderiv ℝ a t v := by
    refine ((hfa t htW).2 v).symm.trans ?_
    rw [mfderiv_eq_fderiv]
    rfl
  rw [e.fderiv_eq, (hd.hasFDerivAt.comp t had.hasFDerivAt).fderiv, (hfa t htW).1, ev]
  show fderiv ℝ a t v • (Complex.exp ((a t : ℂ) * Complex.I) * Complex.I) = _
  rw [Complex.real_smul]
  ring

namespace SeifertDecomposition

variable {M : ClosedOrientedManifold 3} {D : SeifertDecomposition M} {n : ℕ}

namespace FlatData

variable (d : D.FlatData n)

/-- The weights of the twist along the fibre. -/
def weight (k : Fin n) : ℝ := d.winding k + d.shift

/-- A bump on the disc: one out to a quarter of the radius and zero from half of it. -/
def discBump (z : ℂ) : ℝ :=
  Real.smoothTransition (((d.radius / 2) ^ 2 - Complex.normSq z) /
    ((d.radius / 2) ^ 2 - (d.radius / 4) ^ 2))

theorem contDiff_discBump : ContDiff ℝ ∞ d.discBump :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub
    ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff))).div_const _)

theorem discBump_eq_one {z : ℂ} (hz : ‖z‖ ≤ d.radius / 4) : d.discBump z = 1 := by
  refine Real.smoothTransition.one_of_one_le ((one_le_div ?_).2 ?_)
  · nlinarith [d.radius_pos]
  · rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]

theorem discBump_eq_zero {z : ℂ} (hz : d.radius / 2 ≤ ‖z‖) : d.discBump z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ ?_)
  · rw [Complex.normSq_eq_norm_sq]
    nlinarith [d.radius_pos]
  · nlinarith [d.radius_pos]

/-- The bump about a core. -/
def coreBump (i : Fin D.count) : M.carrier → ℝ :=
  (range (D.tube i)).indicator fun x => d.discBump (D.meridianCoord i x)

theorem coreBump_eq_zero {i : Fin D.count} {x : M.carrier}
    (h : x ∉ D.tube i '' (univ ×ˢ closedBall 0 (d.radius / 2))) : d.coreBump i x = 0 := by
  by_cases hx : x ∈ range (D.tube i)
  · rw [coreBump, indicator_of_mem hx]
    refine d.discBump_eq_zero (le_of_not_ge fun hle => h ?_)
    obtain ⟨z, hz, -⟩ := D.tube_meridianCoord hx
    exact ⟨(z, D.meridianCoord i x), ⟨trivial, by simpa using hle⟩, hz⟩
  · exact indicator_of_notMem hx _

theorem contMDiff_coreBump (i : Fin D.count) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (d.coreBump i) := fun x => by
  by_cases hx : x ∈ range (D.tube i)
  · exact (d.contDiff_discBump.contMDiff.contMDiffAt.comp x
      (D.contMDiffAt_tubeCoords hx).1).congr_of_eventuallyEq
      (eventually_of_mem ((D.isOrientedTube i).isOpenEmbedding.isOpen_range.mem_nhds hx)
        fun y hy => indicator_of_mem hy _)
  · refine contMDiffAt_const.congr_of_eventuallyEq (eventually_of_mem
      (((isCompact_univ.prod (isCompact_closedBall (0 : ℂ) (d.radius / 2))).image
        (D.isOrientedTube i).isOpenEmbedding.continuous).isClosed.isOpen_compl.mem_nhds
          fun h => hx (image_subset_range _ _ h)) fun y hy => d.coreBump_eq_zero hy)

/-- The cutoff: zero about the cores and one outside the tubes. -/
def cutoff (x : M.carrier) : ℝ := 1 - ∑ i, d.coreBump i x

theorem contMDiff_cutoff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ d.cutoff :=
  (contDiff_const.sub contDiff_id : ContDiff ℝ ∞ fun r : ℝ => 1 - r).contMDiff.comp
    (contMDiff_finsetSum fun i _ => d.contMDiff_coreBump i)

theorem cutoff_eq_of_mem {i : Fin D.count} {x : M.carrier} (hx : x ∈ range (D.tube i)) :
    d.cutoff x = 1 - d.discBump (D.meridianCoord i x) := by
  rw [cutoff, Finset.sum_eq_single i (fun k _ hk => show d.coreBump k x = 0 from indicator_of_notMem
    (Set.disjoint_left.1 (D.disjoint_range_tube hk.symm) hx) _) (by simp), coreBump,
    indicator_of_mem hx]

/-- The part outside the tubes out to half the radius. -/
def farPart : Set M.carrier :=
  ⋂ i, (D.tube i '' (univ ×ˢ closedBall 0 (d.radius / 2)))ᶜ

theorem isOpen_farPart : IsOpen d.farPart :=
  isOpen_iInter_of_finite fun i => (((isCompact_univ.prod (isCompact_closedBall _ _)).image
    (D.isOrientedTube i).isOpenEmbedding.continuous).isClosed).isOpen_compl

theorem cutoff_eq_one {x : M.carrier} (hx : x ∈ d.farPart) : d.cutoff x = 1 := by
  rw [cutoff, Finset.sum_eq_zero fun i _ => d.coreBump_eq_zero (mem_iInter.1 hx i), sub_zero]

theorem farPart_subset_outerPart : d.farPart ⊆ d.outerPart := fun x hx => by
  refine ⟨D.mem_regularPart_iff.2 fun i z e => mem_iInter.1 hx i
    ⟨(z, 0), ⟨trivial, by simpa using (half_pos d.radius_pos).le⟩, e⟩, mem_iInter.2 fun i h => ?_⟩
  obtain ⟨y, hy, e⟩ := h
  exact mem_iInter.1 hx i
    ⟨y, ⟨trivial, closedBall_subset_closedBall (by linarith [d.radius_pos]) hy.2⟩, e⟩

/-- About each point off the regular part the cutoff vanishes. -/
theorem cutoff_eventuallyEq_zero {x : M.carrier} (hx : x ∉ D.regularPart) :
    ∀ᶠ y in 𝓝 x, d.cutoff y = 0 := by
  obtain ⟨i, z, rfl⟩ : ∃ i z, D.tube i (z, 0) = x := by
    by_contra h
    exact hx (D.mem_regularPart_iff.2 fun i z e => h ⟨i, z, e⟩)
  refine eventually_of_mem ((D.isOpen_tubeBall i (d.radius / 4)).mem_nhds
    ⟨(z, 0), ⟨trivial, by simpa using d.radius_pos⟩, rfl⟩) fun y hy => ?_
  obtain ⟨hy1, hy2⟩ := D.mem_tubeBall.1 hy
  rw [d.cutoff_eq_of_mem hy1, d.discBump_eq_one hy2.le, sub_self]

/-- The sine and cosine along the fibre times the cutoff. -/
def cutFibre (f : ℂ →L[ℝ] ℝ) (x : M.carrier) : ℝ := f (D.fibreCoord x) * d.cutoff x

theorem contMDiff_cutFibre (f : ℂ →L[ℝ] ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (d.cutFibre f) := fun x => by
  by_cases hx : x ∈ D.regularPart
  · exact (contDiff_fst.mul contDiff_snd : ContDiff ℝ ∞ fun w : ℝ × ℝ =>
      w.1 * w.2).contMDiff.contMDiffAt.comp x
      ((f.contDiff.contMDiff.contMDiffAt.comp x
        (D.contMDiffAt_projection_fibreCoord hx).2).prodMk_space d.contMDiff_cutoff.contMDiffAt)
  · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      ((d.cutoff_eventuallyEq_zero hx).mono fun y hy => by simp [cutFibre, hy])

/-- The factor of the one-form in the first pair. -/
def firstFactor (x : M.carrier) : ℝ := d.cutFibre Complex.reCLM x / 2

/-- The factor of the one-form in the second pair. -/
def secondFactor (x : M.carrier) : ℝ := -(d.cutFibre Complex.imCLM x / 2)

theorem contMDiff_firstFactor : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ d.firstFactor :=
  (contDiff_id.div_const 2 : ContDiff ℝ ∞ fun r : ℝ => r / 2).contMDiff.comp
    (d.contMDiff_cutFibre _)

theorem contMDiff_secondFactor : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ d.secondFactor :=
  ((contDiff_id.div_const 2).neg : ContDiff ℝ ∞ fun r : ℝ => -(r / 2)).contMDiff.comp
    (d.contMDiff_cutFibre _)

/-- The weighted diagonal of the connection in coordinates. -/
def weighted (p : (Fin 3 → ℝ) → M.carrier) (z v : Fin 3 → ℝ) : ℝ :=
  weightIm d.weight (d.form.pullback p z v)

/-- The first exact density. -/
def firstPair (p : (Fin 3 → ℝ) → M.carrier) (t : Fin 3 → ℝ) : ℝ :=
  pairDensity (d.cutFibre Complex.imCLM ∘ p) (fun z v => d.firstFactor (p z) * d.weighted p z v) t

/-- The second exact density. -/
def secondPair (p : (Fin 3 → ℝ) → M.carrier) (t : Fin 3 → ℝ) : ℝ :=
  pairDensity (d.cutFibre Complex.reCLM ∘ p) (fun z v => d.secondFactor (p z) * d.weighted p z v) t

/-- The density less the two exact ones. -/
def remainder (p : (Fin 3 → ℝ) → M.carrier) (t : Fin 3 → ℝ) : ℝ :=
  chernSimonsDensity (d.form.pullback p) t - d.firstPair p t - d.secondPair p t

variable {U U' : Set (Fin 3 → ℝ)} {p p' : (Fin 3 → ℝ) → M.carrier} {t : Fin 3 → ℝ}

theorem remainder_change (hn : 2 ≤ n) (hp : IsPositiveParametrisation M.orientation U p)
    (hp' : IsPositiveParametrisation M.orientation U' p') (ht : t ∈ U ∩ p ⁻¹' (p' '' U')) :
    d.remainder p t = (fderiv ℝ (IsPositiveParametrisation.change p p' U') t).det *
      d.remainder p' (IsPositiveParametrisation.change p p' U' t) := by
  have hA := d.isSUConnection_form
  have hu := (IsPositiveParametrisation.change_mem ht).1
  have key : ∀ {ψ φ : M.carrier → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ →
      pairDensity (φ ∘ p) (fun z v => ψ (p z) * d.weighted p z v) t =
        (fderiv ℝ (IsPositiveParametrisation.change p p' U') t).det *
          pairDensity (φ ∘ p') (fun z v => ψ (p' z) * d.weighted p' z v)
            (IsPositiveParametrisation.change p p' U' t) := by
    intro ψ φ hψ hφ
    have hY := hA.weightedAbelianForm hn d.weight hψ
    have h1 := density_change
      ((isGaugeTransformation_abelianGauge hn hφ).isSUConnection_gaugeTransform hY) hp hp' ht
    rw [density_gaugeTransform_weightedAbelianForm hn hA d.weight hψ hφ hp ht.1,
      density_gaugeTransform_weightedAbelianForm hn hA d.weight hψ hφ hp' hu,
      density_change hY hp hp' ht] at h1
    simp only [weighted]
    linear_combination h1
  rw [remainder, remainder, firstPair, firstPair, secondPair, secondPair,
    density_change hA hp hp' ht,
    key d.contMDiff_firstFactor (d.contMDiff_cutFibre _),
    key d.contMDiff_secondFactor (d.contMDiff_cutFibre _)]
  ring

/-- The remainder gives the same integral as the density. -/
theorem sum_integral_remainder (hn : 2 ≤ n) {m : ℕ} {V : Fin m → Set (Fin 3 → ℝ)}
    {g : Fin m → (Fin 3 → ℝ) → M.carrier} {ρ : Fin m → C(M.carrier, ℝ)}
    (hV : ∀ i, IsPositiveParametrisation M.orientation (V i) (g i))
    (hρ : ∀ i, HasCompactSupport (ρ i) ∧ tsupport (ρ i) ⊆ g i '' V i)
    (h1 : ∀ x, ∑ i, ρ i x = 1) :
    ∑ i, chernSimonsIntegral d.form (V i) (g i) (ρ i) =
      1 / (8 * Real.pi ^ 2) * ∑ i, ∫ t in V i, ρ i (g i t) * d.remainder (g i) t := by
  have hA := d.isSUConnection_form
  have e1 := sum_integral_pairDensity_eq_zero (o := M.orientation) hn finrank_euclideanSpace_fin hA
    d.weight d.contMDiff_firstFactor (d.contMDiff_cutFibre Complex.imCLM) hV hρ h1
  have e2 := sum_integral_pairDensity_eq_zero (o := M.orientation) hn finrank_euclideanSpace_fin hA
    d.weight d.contMDiff_secondFactor (d.contMDiff_cutFibre Complex.reCLM) hV hρ h1
  simp only [chernSimonsIntegral, ← Finset.mul_sum]
  refine congrArg _ ?_
  have es : ∀ i, ∫ t in V i, ρ i (g i t) * d.remainder (g i) t =
      (∫ t in V i, ρ i (g i t) * chernSimonsDensity (d.form.pullback (g i)) t) -
        (∫ t in V i, ρ i (g i t) * d.firstPair (g i) t) -
          ∫ t in V i, ρ i (g i t) * d.secondPair (g i) t := fun i => by
    have i0 := integrableOn_density hA (hV i) (ρ i).continuous (hρ i).1 (hρ i).2
    have i1 : IntegrableOn (fun t => ρ i (g i t) * d.firstPair (g i) t) (V i) :=
      integrableOn_pairDensity hn hA d.weight d.contMDiff_firstFactor
        (d.contMDiff_cutFibre Complex.imCLM) (hV i) (ρ i).continuous (hρ i).1 (hρ i).2
    have i2 : IntegrableOn (fun t => ρ i (g i t) * d.secondPair (g i) t) (V i) :=
      integrableOn_pairDensity hn hA d.weight d.contMDiff_secondFactor
        (d.contMDiff_cutFibre Complex.reCLM) (hV i) (ρ i).continuous (hρ i).1 (hρ i).2
    have i01 : IntegrableOn (fun t => ρ i (g i t) * chernSimonsDensity (d.form.pullback (g i)) t -
        ρ i (g i t) * d.firstPair (g i) t) (V i) := i0.sub i1
    rw [← integral_sub i0 i1, ← integral_sub i01 i2]
    refine setIntegral_congr_fun (hV i).isOpen.measurableSet fun s _ => ?_
    simp only [remainder]
    ring
  have f1 : ∑ i, ∫ t in V i, ρ i (g i t) * d.firstPair (g i) t = 0 := e1
  have f2 : ∑ i, ∫ t in V i, ρ i (g i t) * d.secondPair (g i) t = 0 := e2
  simp only [es, Finset.sum_sub_distrib, f1, f2, sub_zero]

/-- Off the cores the two exact densities in any coordinates. -/
theorem pairs_eq (hp : IsPositiveParametrisation M.orientation U p) (ht : t ∈ U)
    (hx : p t ∈ D.regularPart) :
    d.firstPair p t + d.secondPair p t =
      -∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℝ) *
        (argDifferential 𝓘(ℝ, Fin 3 → ℝ) (D.fibreCoord ∘ p) t (coordinateVector (π 0)) *
          fderiv ℝ (fun z => d.cutoff (p z) ^ 2 * d.weighted p z (coordinateVector (π 2))) t
            (coordinateVector (π 1))) := by
  set W := U ∩ p ⁻¹' D.regularPart
  have hWo : IsOpen W :=
    hp.contMDiffOn.continuousOn.isOpen_inter_preimage hp.isOpen D.isOpen_regularPart
  set f := D.fibreCoord ∘ p with hf
  have hfs : ContDiffOn ℝ ∞ f W := fun z hz =>
    (((D.contMDiffAt_projection_fibreCoord hz.2).2.comp z
      (hp.contMDiffAt hz.1)).contDiffAt).contDiffWithinAt
  have hfd : DifferentiableAt ℝ f t :=
    (hfs.contDiffAt (hWo.mem_nhds ⟨ht, hx⟩)).differentiableAt (by simp)
  have hd := fderiv_eq_argDifferential hWo hfs (fun z _ => D.norm_fibreCoord _)
    (t := t) ⟨ht, hx⟩
  have hχ : DifferentiableAt ℝ (fun z => d.cutoff (p z)) t :=
    ((d.contMDiff_cutoff.contMDiffAt.comp t (hp.contMDiffAt ht)).contDiffAt).differentiableAt
      (by simp)
  have hb : ∀ v, DifferentiableAt ℝ (fun z => d.weighted p z v) t := fun v =>
    (ContDiffAt.sum (s := Finset.univ) (f := fun k z => d.weight k * (d.form.pullback p z v k k).im)
      fun k _ => contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp t
        ((contDiffOn_pullback d.isSUConnection_form hp v k k).contDiffAt
          (hp.isOpen.mem_nhds ht)))).differentiableAt (by simp)
  have h := pairDensity_add_pairDensity (C := fun z => (f z).re) (S := fun z => (f z).im)
    (θ := fun v => argDifferential 𝓘(ℝ, Fin 3 → ℝ) f t v)
    (b := d.weighted p) (Complex.reCLM.differentiableAt.comp t hfd)
    (Complex.imCLM.differentiableAt.comp t hfd) hχ hb ?_ ?_ ?_
  · exact h
  · have h1 := D.norm_fibreCoord (p t)
    have h2 := Complex.normSq_eq_norm_sq (f t)
    rw [hf, Function.comp_apply, h1, Complex.normSq_apply] at h2
    show (D.fibreCoord (p t)).re ^ 2 + (D.fibreCoord (p t)).im ^ 2 = 1
    linear_combination h2
  · intro v
    rw [show (fun z => (f z).re) = Complex.reCLM ∘ f from rfl,
      (Complex.reCLM.hasFDerivAt.comp t hfd.hasFDerivAt).fderiv]
    show (fderiv ℝ f t v).re = _
    rw [hd v, Complex.mul_I_re, Complex.im_mul_ofReal]
  · intro v
    rw [show (fun z => (f z).im) = Complex.imCLM ∘ f from rfl,
      (Complex.imCLM.hasFDerivAt.comp t hfd.hasFDerivAt).fderiv]
    show (fderiv ℝ f t v).im = _
    rw [hd v, Complex.mul_I_im, Complex.re_mul_ofReal]

/-- Where the cutoff vanishes about a point so do the two exact densities. -/
theorem pairs_eq_zero (h : ∀ᶠ z in 𝓝 t, d.cutoff (p z) = 0) :
    d.firstPair p t + d.secondPair p t = 0 := by
  have e : ∀ f : ℂ →L[ℝ] ℝ, fderiv ℝ (d.cutFibre f ∘ p) t = 0 := fun f => by
    rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : ℝ))
      (h.mono fun z hz => by simp [cutFibre, hz])]
    simp
  simp [firstPair, secondPair, pairDensity, e]

end FlatData

end SeifertDecomposition

end Canon

end
