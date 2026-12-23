/-
The pages of exact lines near their edges, in the coordinates of a disc.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.ClockWeight
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarBound
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageCoordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageRigidity

/-!
# The pages near their edges

A holomorphic map of a strip is near a rigid disc, and has one point near each curve at the edges.
Near the edges it is given by smooth functions to the collars of the curves. If the clocks show the
same time, then these functions, with their derivatives, differ from those of the disc by at most a
constant times their imaginary parts at the edges.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_page_le`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.NearbyStrips
open FloerAnalysis.TR Function HeegaardFloer MeasureTheory Metric Set SymmetricProductSpace Topology
open HeegaardFloer.CurveFamily (IsCurveFamily Crosses)
open scoped ContDiff ENNReal Manifold RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Two tuples with one point in each of some disjoint open sets. -/
private theorem eq_of_mk_eq_mk {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {g : ℕ} {W : Fin g → Set S} (hW : ∀ i, IsOpen (W i))
    (hd : Pairwise (Disjoint on W)) {p q : Fin g → S} (hp : ∀ i, p i ∈ W i) (hq : ∀ i, q i ∈ W i)
    (h : SymmetricProductSpace.mk p = SymmetricProductSpace.mk q) : p = q := by
  obtain ⟨π, hπ⟩ := exists_contMDiffAt_points hW hd
  rw [← (hπ p fun i _ => hp i).1, h, (hπ q fun i _ => hq i).1]

/-- Integrals over a part of a strip. -/
private theorem integral_intervalIntegral_eq {F : ℝ × ℝ → ℝ} {r r' : ℝ} (hr : r ≤ r')
    (hF : IntegrableOn F (univ ×ˢ Icc r r')) :
    ∫ s, ∫ t in r..r', F (s, t) = ∫ x in univ ×ˢ Icc r r', F x := by
  rw [Measure.volume_eq_prod, setIntegral_prod F hF, Measure.restrict_univ]
  simp only [intervalIntegral.integral_of_le hr, integral_Icc_eq_integral_Ioc]

/-- The weighted square of a bounded function on a part of a strip is integrable. -/
private theorem integrableOn_norm_div_cosh_sq {G : ℝ × ℝ → ℂ} {γ r r' B : ℝ} (hγ : γ ≠ 0)
    (hG : ContinuousOn G (univ ×ˢ Icc r r')) (hB : ∀ s, ∀ t ∈ Icc r r', ‖G (s, t)‖ ≤ B) :
    IntegrableOn (fun x => (‖G x‖ / Real.cosh (γ * x.1)) ^ 2) (univ ×ˢ Icc r r') := by
  have h1 : (volume : Measure ℝ).prod (volume.restrict (Icc r r')) =
      volume.restrict (univ ×ˢ Icc r r') := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have h2 := ((integrable_inv_cosh_sq hγ).const_mul (B ^ 2)).comp_fst (volume.restrict (Icc r r'))
  rw [h1] at h2
  have h3 : MeasurableSet (univ ×ˢ Icc r r' : Set (ℝ × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Icc
  refine h2.mono' (((hG.norm.div (by fun_prop) fun x _ =>
    (Real.cosh_pos _).ne').pow 2).aestronglyMeasurable h3) ?_
  filter_upwards [ae_restrict_mem h3] with x hx
  refine (Real.norm_of_nonneg (sq_nonneg _)).trans_le ?_
  rw [div_pow, div_eq_mul_inv]
  gcongr
  exact hB x.1 x.2 hx.2

/-- The difference of a holomorphic curve in a collar and an edge, with its derivative, from the
difference in a larger part of the collar. -/
private theorem IsEdge.exists_integral_sq_add_le {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {w δ κ ℓ σ : ℝ} {C : ℕ → ℝ} {P : ℂ → S} {ν : ℂ × ℝ → ℂ} {f : ℝ × ℝ → ℂ} (hw : 0 < w)
    (hδ : 0 < δ) (hℓ : 0 < ℓ) (hκ : 0 < κ) (hσ : σ = 1 ∨ σ = -1) (hν : IsSqueeze w δ P ν)
    (hf : IsEdge σ κ ℓ C ν f) :
    ∃ ε ∈ Ioo 0 (min δ ℓ), ∀ r ∈ Ioo 0 (ε / 2), ∃ K : ℝ, ∀ (γ t₀ L : ℝ) (Y : ℝ × ℝ → ℂ),
      γ ∈ Ioc 0 1 → t₀ ∈ Ioo 0 (r / 4) → L ∈ Ico (2 * r) ℓ →
      ContinuousOn Y (univ ×ˢ Icc t₀ L) → (∃ B, ∀ s, ∀ t ∈ Icc t₀ L, ‖Y (s, t)‖ ≤ B) →
      ContDiffOn ℝ ∞ Y (univ ×ˢ Ioo (r / 4) (2 * r)) →
      (∀ s, ∀ t ∈ Ioo (r / 4) (2 * r), |(Y (s, t)).im| ≤ ε ∧ fderiv ℝ Y (s, t) (0, 1) =
        σ * quarterTurn (ν (Y (s, t), 0)) (fderiv ℝ Y (s, t) (1, 0))) →
      let F (x : ℝ × ℝ) : ℝ := (‖Y x - f x‖ ^ 2 +
        ‖fderiv ℝ Y x (1, 0) - fderiv ℝ f x (1, 0)‖ ^ 2) / Real.cosh (γ * x.1) ^ 2
      IntegrableOn F (univ ×ˢ Icc (r / 2) r) ∧ ∫ x in univ ×ˢ Icc (r / 2) r, F x ≤
        K * ∫ s, ∫ t in t₀..L, (‖Y (s, t) - f (s, t)‖ / Real.cosh (γ * s)) ^ 2 := by
  obtain ⟨ε, hε, H⟩ := hf.exists_integral_fderiv_sq_le hw hδ hℓ hκ hσ hν
  refine ⟨ε, hε, fun r hr => ?_⟩
  obtain ⟨K, H⟩ := H r hr
  refine ⟨1 + |K|, fun γ t₀ L Y hγ ht₀ hL hY hB hYs hYe => ?_⟩
  intro F
  have hr0 := hr.1
  let G (x : ℝ × ℝ) : ℝ := (‖Y x - f x‖ / Real.cosh (γ * x.1)) ^ 2
  let D (x : ℝ × ℝ) : ℝ := (‖fderiv ℝ (fun q => Y q - f q) x (1, 0)‖ / Real.cosh (γ * x.1)) ^ 2
  have hsub {t t' : ℝ} (ht : t₀ ≤ t) (ht' : t' ≤ L) : Icc t t' ⊆ Icc t₀ L := Icc_subset_Icc ht ht'
  have hG {t t' : ℝ} (ht : t₀ ≤ t) (ht' : t' ≤ L) : IntegrableOn G (univ ×ˢ Icc t t') := by
    obtain ⟨B, hB⟩ := hB
    have h1 : Icc t₀ L ⊆ Ioo (-ℓ) ℓ := fun t ht => ⟨by linarith [ht.1, ht₀.1], ht.2.trans_lt hL.2⟩
    exact (integrableOn_norm_div_cosh_sq (B := B + C 0) hγ.1.ne' (hY.sub
      (hf.contDiffOn.continuousOn.mono (prod_mono_right h1))) fun s t ht => (norm_sub_le _ _).trans
        (add_le_add (hB s t ht) (hf.norm_le s t (h1 ht)))).mono_set (prod_mono_right (hsub ht ht'))
  have hmono {t t' : ℝ} (ht : t₀ ≤ t) (ht' : t' ≤ L) :
      ∫ x in univ ×ˢ Icc t t', G x ≤ ∫ x in univ ×ˢ Icc t₀ L, G x :=
    setIntegral_mono_set (hG le_rfl le_rfl) (.of_forall fun x => sq_nonneg _)
      (prod_mono_right (hsub ht ht')).eventuallyLE
  obtain ⟨h1, h2⟩ := H γ Y hγ hYs (hB.imp fun B hB s t ht => hB s t
    ⟨by linarith [ht.1, ht₀.2], by linarith [ht.2, hL.1]⟩) hYe
  change IntegrableOn D _ at h1
  change ∫ s, ∫ t in r / 2..r, D (s, t) ≤ K * ∫ s, ∫ t in r / 4..2 * r, G (s, t) at h2
  change IntegrableOn F _ ∧ ∫ x in univ ×ˢ Icc (r / 2) r, F x ≤
    (1 + |K|) * ∫ s, ∫ t in t₀..L, G (s, t)
  rw [integral_intervalIntegral_eq (by linarith) h1, integral_intervalIntegral_eq (by linarith)
    (hG (by linarith [ht₀.2]) hL.1)] at h2
  rw [integral_intervalIntegral_eq (by linarith [ht₀.2, hL.1]) (hG le_rfl le_rfl)]
  have h3 := hG (t := r / 2) (t' := r) (by linarith [ht₀.2]) (by linarith [hL.1])
  have h4 : EqOn F (fun x => G x + D x) (univ ×ˢ Icc (r / 2) r) := by
    intro x hx
    have h5 : x.2 ∈ Ioo (r / 4) (2 * r) := ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
    have h6 : DifferentiableAt ℝ Y x := (hYs.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      ⟨trivial, h5⟩)).differentiableAt (by simp)
    have h7 : DifferentiableAt ℝ f x := (hf.contDiffOn.contDiffAt ((isOpen_univ.prod
      isOpen_Ioo).mem_nhds ⟨trivial, by linarith [h5.1], by linarith [h5.2, hL.1, hL.2]⟩)
        ).differentiableAt (by simp)
    simp only [F, G, D, fderiv_fun_sub h6 h7, sub_apply, div_pow, add_div]
  have h5 : MeasurableSet (univ ×ˢ Icc (r / 2) r : Set (ℝ × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Icc
  refine ⟨(h3.add h1).congr_fun h4.symm h5, ?_⟩
  rw [setIntegral_congr_fun h5 h4, integral_add h3 h1, add_mul, one_mul]
  refine add_le_add (hmono (by linarith [ht₀.2]) (by linarith [hL.1])) (h2.trans ?_)
  refine (mul_le_mul_of_nonneg_right (le_abs_self K) (integral_nonneg fun x => sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (hmono (by linarith [ht₀.2]) hL.1) (abs_nonneg K))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {g : ℕ} {a b : Fin g → Circle → S}
  {x y : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ξ : StripSections g p}
  {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  (hp : 2 < p) (hp' : p ≠ ⊤) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
  (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
  (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
  (hΦ : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
    (chartLead Φ fun _ => complexStructurePath _) (chartZero Φ fun _ => complexStructurePath _))
  (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
  (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u)
  (hends : HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) u x y) (hξ : IsSectionOf Φ ρ ξ u)
  {w δ κ ℓ : ℝ} {C : ℕ → ℝ} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} (hw : 0 < w) (hκ : 0 < κ) (hℓ : 0 < ℓ)
  (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j) ∧ IsSqueeze w δ (P j) (ν j))
  (hf : ∀ j, IsEdge (zeroSign j) κ ℓ C (ν j) (f j) ∧ ∀ s, ∀ r ∈ Ioo (-ℓ) ℓ, |(f j (s, r)).im| < δ)
  (hfq : ∀ (j : Fin g ⊕ Fin g) (s : ℝ), ∀ r ∈ Ico 0 ℓ, ∀ p,
    p ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - r), s)) ↔
      ∃ i, zeroSign i = zeroSign j ∧ p = P i (f i (s, r)))

include hp hp' ha hb hu h hΦ hhol hsm hends hξ hw hκ hℓ hP hf hfq

/-- **Rigidity of the pages**, with clocks that are given by functions on the surface. -/
private theorem exists_forall_integral_collar_le_of_clock (hab : Crosses a b) {m : ℕ}
    {φ : Fin m → OpenPartialHomeomorph S ℂ} {c e : Fin m → ℂ} {r : Fin m → ℝ} {α β : Fin m → ℝ → ℝ}
    {J : Set S} (hc : ∀ i, IsStripClock (fun ζ => stripForm u (ζ.re, ζ.im)) J (φ i) (c i) (r i)
      (α i) (β i)) {k : Fin m → S → ℝ}
    (hk : ∀ i, Function.support (k i) ⊆ (φ i).symm '' ball (c i) (r i))
    (hke : ∀ i, ∀ ζ : ℂ, ζ.re ∈ tsupport (α i) → ζ.im ∈ tsupport (β i) →
      ∀ᶠ s in 𝓝 ((φ i).symm (c i + coordinate (φ i) (c i) (r i) (stripForm u (ζ.re, ζ.im)))),
        k i s = ⟪e i, φ i s⟫)
    (hker : ∀ η : StripSections g p, linearisation Φ (complexStructurePath _) ξ η = 0 →
      (∀ i, ∫ ζ : ℂ, ⟪(α i ζ.re * β i ζ.im) • e i, pointVelocity Φ (φ i) (c i) (r i)
        ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (CR.rep η (ζ.re, ζ.im))⟫ = 0) → η = 0) :
    ∃ C ε r₀ ℓ' : ℝ, 0 < ε ∧ r₀ ∈ Ioo 0 ℓ' ∧ ℓ' < ℓ ∧
      (∀ j s, ∀ t ∈ Icc 0 r₀, |(f j (s, t)).im| ≤ ε / 2) ∧
      ∃ r₁ ∈ Ioc 0 r₀, ∃ O ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g)), ∀ μ' μ : ℝ, 0 ≤ μ' →
      μ' < μ → μ ≤ r₀ → ∀ γ ∈ Ioc 0 ε, ∀ U : ℂ → SymmetricProductSpace S g,
      (∀ ζ : ℂ, ζ.re ∈ Ioo μ' (1 - μ') → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U ζ) →
      (∀ ζ : ℂ, ζ.re ∈ Icc r₁ (1 - r₁) → (U ζ, stripForm u (ζ.re, ζ.im)) ∈ O) →
      (∀ i, ∫ ζ : ℂ, α i ζ.re * β i ζ.im * ((points (U ζ)).map (k i)).sum =
          ∫ ζ : ℂ, α i ζ.re * β i ζ.im * ((points (stripForm u (ζ.re, ζ.im))).map (k i)).sum) →
      ∀ Y : Fin g ⊕ Fin g → ℝ × ℝ → ℂ, (∀ j, ContinuousOn (Y j) (univ ×ˢ Ioc μ' ℓ') ∧
        (∃ B, ∀ s, ∀ t ∈ Ioc μ' ℓ', ‖Y j (s, t)‖ ≤ B) ∧
        (∀ s, ∀ t ∈ Ioc μ' r₀, |(Y j (s, t)).im| ≤ ε) ∧
        ∀ s, ∀ t ∈ Icc r₀ ℓ', ‖Y j (s, t) - f j (s, t)‖ ≤ ε) →
      (∀ s, ∀ t ∈ Ioc μ' ℓ',
        (U ⟨1 - t, s⟩ = SymmetricProductSpace.mk fun i => P (.inl i) (Y (.inl i) (s, t))) ∧
        U ⟨t, s⟩ = SymmetricProductSpace.mk fun i => P (.inr i) (Y (.inr i) (s, t))) →
      let D (j : Fin g ⊕ Fin g) (s t : ℝ) : ℝ := (‖Y j (s, t) - f j (s, t)‖ / Real.cosh (γ * s)) ^ 2
      let E (j : Fin g ⊕ Fin g) (s : ℝ) : ℝ :=
        ((Y j (s, μ) - f j (s, μ)).im / Real.cosh (γ * s)) ^ 2
      ∑ j, ∫ s, ∫ t in μ..ℓ', D j s t ≤ C * ∑ j, ∫ s, E j s ∧ (∑ j, ∫ s, E j s = 0 →
        ∀ ζ : ℂ, ζ.re ∈ Icc μ (1 - μ) → U ζ = stripForm u (ζ.re, ζ.im)) := by
  let K (i : Fin m) : Set ℂ := {ζ | ζ.re ∈ tsupport (α i) ∧ ζ.im ∈ tsupport (β i)}
  have hα (i : Fin m) : IsCompact (tsupport (α i)) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      ((hc i).tsupport_subset.trans Ioo_subset_Icc_self)
  have hK (i : Fin m) : IsCompact (K i) ∧ ∀ ζ ∈ K i, ζ.re ∈ Ioo 0 1 ∧
      stripForm u (ζ.re, ζ.im) ∈ onePoint (φ i) (c i) (r i) g :=
    ⟨(hα i).reProdIm (hc i).hasCompactSupport, fun ζ hζ =>
      ⟨(hc i).tsupport_subset hζ.1, (hc i).mem_onePoint ζ hζ.1 hζ.2⟩⟩
  let χ (i : Fin m) (z : ℂ × ℂ) : ℝ := α i z.1.re * β i z.1.im * ⟪e i, z.2⟫
  have hχ (i : Fin m) : ContDiff ℝ ∞ (χ i) ∧ ∀ ζ w, χ i (ζ, w) ≠ 0 → ζ ∈ K i := by
    refine ⟨(((hc i).contDiff_re.comp (reCLM.contDiff.comp contDiff_fst)).mul
      ((hc i).contDiff_im.comp (imCLM.contDiff.comp contDiff_fst))).mul
        (contDiff_const.inner ℝ contDiff_snd), fun ζ w h1 => ?_⟩
    have h2 := left_ne_zero_of_mul h1
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul h2), subset_tsupport _ (right_ne_zero_of_mul h2)⟩
  have hχd (i : Fin m) (ζ w v : ℂ) : fderiv ℝ (fun w => χ i (ζ, w)) w v =
      ⟪(α i ζ.re * β i ζ.im) • e i, v⟫ := by
    have h1 : (fun w => χ i (ζ, w)) = innerSL ℝ ((α i ζ.re * β i ζ.im) • e i) :=
      funext fun w => (real_inner_smul_left _ _ _).symm
    rw [h1, ContinuousLinearMap.fderiv, innerSL_apply_apply]
  obtain ⟨C₀, ε₀, r₀, ℓ', hε₀, hr₀, hℓ', him, O₀, hO₀, H₀⟩ := exists_forall_integral_collar_le
    hp hp' ha hb hu h hΦ hhol hsm hends hξ hw hκ hℓ hP hf hfq hab
    (fun i => ⟨(hc i).mem_maximalAtlas, (hc i).closedBall_subset⟩) hK hχ fun η hη h1 =>
      hker η hη fun i => by simpa only [hχd] using h1 i
  choose O₁ hO₁ H₁ using fun i => exists_forall_sum_eq_inner (hc i)
    ((StripDisc.continuousOn_stripForm u).comp (f := fun ζ : ℂ => (ζ.re, ζ.im)) (by fun_prop)
      fun ζ hζ => ⟨Ioo_subset_Icc_self ((hc i).tsupport_subset hζ.1), trivial⟩) (hk i) (hke i)
  obtain ⟨r₁, hr₁, hαr⟩ : ∃ r₁ ∈ Ioc 0 r₀, ∀ i, tsupport (α i) ⊆ Icc r₁ (1 - r₁) := by
    have h1 : ∀ᶠ r₁ in 𝓝[>] (0 : ℝ), ∀ i, tsupport (α i) ⊆ Icc r₁ (1 - r₁) := by
      refine eventually_all.2 fun i => ?_
      obtain ⟨r₁, hr₁, h1⟩ := (hα i).exists_forall_le' (f := fun t => min t (1 - t)) (by fun_prop)
        fun t ht => lt_min ((hc i).tsupport_subset ht).1 (sub_pos.2 ((hc i).tsupport_subset ht).2)
      filter_upwards [Ioc_mem_nhdsGT hr₁] with r₂ hr₂ t ht
      have h2 := le_min_iff.1 (hr₂.2.trans (h1 t ht))
      exact ⟨h2.1, by linarith [h2.2]⟩
    obtain ⟨r₁, h2, h3⟩ := (h1.and (Ioc_mem_nhdsGT hr₀.1)).exists
    exact ⟨r₁, h3, h2⟩
  have hO : (Prod.swap ⁻¹' O₀) ∩ ⋂ i, O₁ i ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g)) := by
    refine inter_mem (mem_nhdsSet_iff_forall.2 ?_) (iInter_mem.2 hO₁)
    rintro ⟨z, z'⟩ (rfl : z = z')
    exact continuous_swap.continuousAt.preimage_mem_nhds (nhds_le_nhdsSet (mem_diagonal z) hO₀)
  refine ⟨C₀, ε₀, r₀, ℓ', hε₀, hr₀, hℓ', him, r₁, hr₁, _, hO, fun μ' μ hμ' hμ hμr γ hγ U hU hUO
    hUc => H₀ μ' μ hμ' hμ hμr γ hγ U hU (fun ζ hζ => (hUO ζ ⟨hr₁.2.trans hζ.1, by
      linarith [hζ.2, hr₁.2]⟩).1) fun i => ⟨χ i, (hχ i).1.of_le (by simp), (hχ i).2, fun ζ w => by
        simpa using hε₀.le, ?_⟩⟩
  have h1 (q : ℂ → SymmetricProductSpace S g)
      (hq : ∀ ζ ∈ K i, (q ζ, stripForm u (ζ.re, ζ.im)) ∈ O₁ i) :
      ∫ ζ, χ i (ζ, c i + coordinate (φ i) (c i) (r i) (q ζ)) =
        ∫ ζ, α i ζ.re * β i ζ.im * ((points (q ζ)).map (k i)).sum := by
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    by_cases hζ : ζ ∈ K i
    · simp only [χ, (H₁ i ζ hζ.1 hζ.2 _ (hq ζ hζ)).2]
    · have h2 : α i ζ.re * β i ζ.im = 0 := by
        by_contra h2
        exact hζ ⟨subset_tsupport _ (left_ne_zero_of_mul h2),
          subset_tsupport _ (right_ne_zero_of_mul h2)⟩
      simp only [χ, h2, zero_mul]
  rw [h1 U fun ζ hζ => mem_iInter.1 (hUO ζ (hαr i hζ.1)).2 i, hUc i, h1 _ fun ζ _ =>
    subset_of_mem_nhdsSet (hO₁ i) (mem_diagonal _)]

/-- **The pages near their edges**, in the coordinates of the disc. -/
theorem exists_forall_page_le (hab : Crosses a b) (hδ : 0 < δ)
    (hd : Pairwise (Disjoint on fun i => P (.inl i) '' {z | |z.im| < δ}) ∧
      Pairwise (Disjoint on fun i => P (.inr i) '' {z | |z.im| < δ})) (hℓ4 : ℓ ≤ 1 / 4)
    (hfδ : ∀ j s, ∀ t ∈ Ico 0 ℓ, |(f j (s, t)).im| ≤ δ / 4) {m : ℕ}
    {φ : Fin m → OpenPartialHomeomorph S ℂ} {c e : Fin m → ℂ} {r : Fin m → ℝ} {α β : Fin m → ℝ → ℝ}
    {J : Set S} (hc : ∀ i, IsStripClock (fun ζ => stripForm u (ζ.re, ζ.im)) J (φ i) (c i) (r i)
      (α i) (β i)) {k : Fin m → S → ℝ}
    (hk : ∀ i, Function.support (k i) ⊆ (φ i).symm '' ball (c i) (r i))
    (hke : ∀ i, ∀ ζ : ℂ, ζ.re ∈ tsupport (α i) → ζ.im ∈ tsupport (β i) →
      ∀ᶠ s in 𝓝 ((φ i).symm (c i + coordinate (φ i) (c i) (r i) (stripForm u (ζ.re, ζ.im)))),
        k i s = ⟪e i, φ i s⟫)
    (hker : ∀ η : StripSections g p, linearisation Φ (complexStructurePath _) ξ η = 0 →
      (∀ i, ∫ ζ : ℂ, ⟪(α i ζ.re * β i ζ.im) • e i, pointVelocity Φ (φ i) (c i) (r i)
        ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (CR.rep η (ζ.re, ζ.im))⟫ = 0) → η = 0) :
    ∃ ε' L γ₀ : ℝ, 0 < ε' ∧ L ∈ Ioo 0 ℓ ∧ 0 < γ₀ ∧ ∃ O ∈ 𝓝ˢ (diagonal (SymmetricProductSpace S g)),
      ∀ q ∈ Ioo 0 (L / 2), ∃ C' : ℝ, 0 ≤ C' ∧ ∀ μ r₁ : ℝ, 0 ≤ μ → r₁ ∈ Ioo μ L →
      ∀ U : ℂ → SymmetricProductSpace S g,
      (∀ ζ : ℂ, ζ.re ∈ Ioo μ (1 - μ) → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U ζ) →
      (∀ ζ : ℂ, ζ.re ∈ Icc r₁ (1 - r₁) → (U ζ, stripForm u (ζ.re, ζ.im)) ∈ O) →
      (∀ ζ : ℂ, ζ.re ∈ Ioo μ r₁ →
        U ζ ∈ SymmetricProductSpace.mk '' univ.pi fun i => P (.inr i) '' {z | |z.im| < ε'}) →
      (∀ ζ : ℂ, ζ.re ∈ Ioo (1 - r₁) (1 - μ) →
        U ζ ∈ SymmetricProductSpace.mk '' univ.pi fun i => P (.inl i) '' {z | |z.im| < ε'}) →
      (∀ i, ∫ ζ : ℂ, α i ζ.re * β i ζ.im * ((points (U ζ)).map (k i)).sum =
          ∫ ζ : ℂ, α i ζ.re * β i ζ.im * ((points (stripForm u (ζ.re, ζ.im))).map (k i)).sum) →
      ∃ Y : Fin g ⊕ Fin g → ℝ × ℝ → ℂ, (∀ j, ContDiffOn ℝ ∞ (Y j) (univ ×ˢ Ioo μ L) ∧
        ∀ s, ∀ t ∈ Ioo μ L, |(Y j (s, t)).im| < δ ∧ fderiv ℝ (Y j) (s, t) (0, 1) =
          zeroSign j * quarterTurn (ν j (Y j (s, t), 0)) (fderiv ℝ (Y j) (s, t) (1, 0))) ∧
        (∀ s, ∀ t ∈ Ioo μ L,
          (U ⟨1 - t, s⟩ = SymmetricProductSpace.mk fun i => P (.inl i) (Y (.inl i) (s, t))) ∧
          U ⟨t, s⟩ = SymmetricProductSpace.mk fun i => P (.inr i) (Y (.inr i) (s, t))) ∧
        (∀ γ ∈ Ioc 0 γ₀, ∀ t ∈ Ioo μ (q / 4),
          let F (j : Fin g ⊕ Fin g) (x : ℝ × ℝ) : ℝ := (‖Y j x - f j x‖ ^ 2 +
            ‖fderiv ℝ (Y j) x (1, 0) - fderiv ℝ (f j) x (1, 0)‖ ^ 2) / Real.cosh (γ * x.1) ^ 2
          let E : ℝ := ∑ j, ∫ s, ((Y j (s, t) - f j (s, t)).im / Real.cosh (γ * s)) ^ 2
          (∀ j, IntegrableOn (F j) (univ ×ˢ Icc (q / 2) q)) ∧
            ∑ j, ∫ x in univ ×ˢ Icc (q / 2) q, F j x ≤ C' * E ∧
            (E = 0 → ∀ j s, ∀ t ∈ Ioo μ L, Y j (s, t) = f j (s, t))) ∧
        ∀ r₂ ∈ Ioc μ L, (∀ j s, ∀ t ∈ Ioo μ r₂, Y j (s, t) = f j (s, t)) →
          ∀ ζ : ℂ, ζ.re ∈ Ioo μ (1 - μ) → U ζ = stripForm u (ζ.re, ζ.im) := by
  have hσ (j : Fin g ⊕ Fin g) : zeroSign j = 1 ∨ zeroSign j = -1 := by
    rcases j with i | i
    exacts [.inl rfl, .inr rfl]
  obtain ⟨C₀, ε₀, r₀, ℓ', hε₀, hr₀, hℓ', him, r₁', hr₁', O₀, hO₀, H₀⟩ :=
    exists_forall_integral_collar_le_of_clock hp hp' ha hb hu h hΦ hhol hsm hends hξ hw hκ hℓ hP hf
      hfq hab hc hk hke hker
  obtain ⟨ε₁, hε₁, H₁⟩ := exists_forall_contDiffOn_collar ha hb hw hδ hP
  choose ε₂ hε₂ H₂ using fun j => (hf j).1.exists_integral_sq_add_le hw hδ hℓ hκ (hσ j) (hP j).2
  -- the constants
  obtain ⟨η, hη, hη₀, hη₁, hηδ, hηw, hη₂⟩ : ∃ η > 0, η ≤ ε₀ ∧ η ≤ ε₁ ∧ η ≤ δ ∧ η ≤ w ∧
      ∀ j, η ≤ ε₂ j := by
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j, η ∈ Ioc 0 (ε₂ j) :=
      eventually_all.2 fun j => Ioc_mem_nhdsGT (hε₂ j).1
    obtain ⟨η, h2, h3, h4⟩ := (h1.and (Ioc_mem_nhdsGT (show 0 < min (min ε₀ ε₁) (min δ w) by
      positivity))).exists
    simp only [le_min_iff] at h4
    exact ⟨η, h3, h4.1.1, h4.1.2, h4.2.1, h4.2.2, fun j => (h2 j).2⟩
  obtain ⟨L, hL, hLr, hLη, hLC⟩ : ∃ L > 0, L ≤ r₁' ∧ L ≤ η ∧ |C 1| * L ≤ η / 2 := by
    refine ⟨min (min r₁' η) (η / 2 / (|C 1| + 1)), lt_min (lt_min hr₁'.1 hη) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    have h1 : min (min r₁' η) (η / 2 / (|C 1| + 1)) ≤ η / 2 / (|C 1| + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 < min (min r₁' η) (η / 2 / (|C 1| + 1)) :=
      lt_min (lt_min hr₁'.1 hη) (by positivity)
    linarith
  have hLℓ' : L < ℓ' := (hLr.trans hr₁'.2).trans_lt hr₀.2
  -- the disc near the edges
  have huf (s t : ℝ) (ht : t ∈ Ico 0 ℓ) :
      (SymmetricProductSpace.mk fun i => P (.inl i) (f (.inl i) (s, t))) = stripForm u (1 - t, s) ∧
      (SymmetricProductSpace.mk fun i => P (.inr i) (f (.inr i) (s, t))) = stripForm u (t, s) := by
    have h1 (k : Fin g → Fin g ⊕ Fin g)
        (hd : Pairwise (Disjoint on fun i => P (k i) '' {z | |z.im| < δ})) :
        Function.Injective fun i => P (k i) (f (k i) (s, t)) := by
      intro i i' hi
      have h2 (i) : P (k i) (f (k i) (s, t)) ∈ P (k i) '' {z | |z.im| < δ} :=
        mem_image_of_mem _ ((hf (k i)).2 s t ⟨by linarith [ht.1], ht.2⟩)
      by_contra hne
      refine disjoint_left.1 (hd hne) (h2 i) ?_
      rw [show P (k i) (f (k i) (s, t)) = _ from hi]
      exact h2 i'
    refine ⟨mk_eq_of_mem_points (h1 _ hd.1) fun i => ?_,
      mk_eq_of_mem_points (h1 _ hd.2) fun i => ?_⟩
    · have h2 := (hfq (.inl i) s t ht _).2 ⟨.inl i, rfl, rfl⟩
      rwa [show 1 / 2 + zeroSign (.inl i) * (1 / 2 - t) = 1 - t by
        rw [show zeroSign (.inl i) = 1 from rfl]; ring] at h2
    · have h2 := (hfq (.inr i) s t ht _).2 ⟨.inr i, rfl, rfl⟩
      rwa [show 1 / 2 + zeroSign (.inr i) * (1 / 2 - t) = t by
        rw [show zeroSign (.inr i) = -1 from rfl]; ring] at h2
  -- the coordinates near the edges
  have hcol (k : Fin g → Fin g ⊕ Fin g)
      (hd : Pairwise (Disjoint on fun i => P (k i) '' {z | |z.im| < δ})) :=
    exists_forall_collar_lift (ℓ := ℓ') (δ' := δ / 4) (ε := η / 4) (f := fun i => f (k i)) hw
      (fun i => (hP (k i)).1) hd (fun i => (hf (k i)).1.contDiffOn.continuousOn.mono
        (prod_mono_right fun t ht => ⟨by linarith [ht.1], ht.2.trans_lt hℓ'⟩)) (by linarith)
      (fun i s t ht => hfδ (k i) s t ⟨ht.1, ht.2.trans_lt hℓ'⟩) (by positivity)
  obtain ⟨O₁, hO₁, hY₁⟩ := hcol Sum.inl hd.1
  obtain ⟨O₂, hO₂, hY₂⟩ := hcol Sum.inr hd.2
  choose! K hK using fun j q (hq : q ∈ Ioo 0 (ε₂ j / 2)) => H₂ j q hq
  refine ⟨η / 4, L, min ε₀ 1, by positivity, ⟨hL, hLℓ'.trans hℓ'⟩, lt_min hε₀ one_pos, O₀ ∩ O₁ ∩ O₂,
    inter_mem (inter_mem hO₀ hO₁) hO₂, fun q hq => ⟨(∑ j, |K j q|) * |C₀|, by positivity,
      fun μ r₁ hμ hr₁ U hU hUO hU₂ hU₁ hUc => ?_⟩⟩
  have hℓ'4 : ℓ' < 1 / 4 := hℓ'.trans_le hℓ4
  have hr₁ℓ' : r₁ < ℓ' := hr₁.2.trans hLℓ'
  have hμ4 : μ < 1 / 4 := by linarith [hr₁.1]
  have hℓ'μ {t : ℝ} (ht : t ∈ Ioc μ ℓ') : t < 1 - μ ∧ μ < 1 - t := by
    constructor <;> linarith [ht.2]
  have hm1 : Continuous fun x : ℝ × ℝ => (⟨1 - x.2, x.1⟩ : ℂ) :=
    equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun x : ℝ × ℝ => (1 - x.2, x.1))
  have hm2 : Continuous fun x : ℝ × ℝ => (⟨x.2, x.1⟩ : ℂ) :=
    equivRealProdCLM.symm.continuous.comp continuous_swap
  obtain ⟨Y₁, hY₁, hUY₁⟩ := hY₁ μ r₁ (fun x => U ⟨1 - x.2, x.1⟩) hμ ⟨hr₁.1, hr₁ℓ'⟩
    (fun x hx => (ContinuousAt.comp (g := U) (hU _ ⟨(hℓ'μ hx.2).2, by
      linarith [hx.2.1]⟩).continuousAt hm1.continuousAt).continuousWithinAt)
    (fun s t ht => by
      rw [(huf s t ⟨by linarith [ht.1, hr₁.1], ht.2.trans_lt hℓ'⟩).1]
      exact (hUO ⟨1 - t, s⟩ ⟨by linarith [ht.2], by linarith [ht.1]⟩).1.2)
    (η / 4) ⟨by positivity, by linarith⟩ fun s t ht =>
      hU₁ ⟨1 - t, s⟩ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨Y₂, hY₂, hUY₂⟩ := hY₂ μ r₁ (fun x => U ⟨x.2, x.1⟩) hμ ⟨hr₁.1, hr₁ℓ'⟩
    (fun x hx => (ContinuousAt.comp (g := U) (hU _ ⟨hx.2.1, (hℓ'μ hx.2).1⟩).continuousAt
      hm2.continuousAt).continuousWithinAt)
    (fun s t ht => by
      rw [(huf s t ⟨by linarith [ht.1, hr₁.1], ht.2.trans_lt hℓ'⟩).2]
      exact (hUO ⟨t, s⟩ ⟨ht.1, by linarith [ht.2]⟩).2)
    (η / 4) ⟨by positivity, by linarith⟩ fun s t ht => hU₂ ⟨t, s⟩ ht
  let Y : Fin g ⊕ Fin g → ℝ × ℝ → ℂ := Sum.elim Y₁ Y₂
  have hY (j) : ContinuousOn (Y j) (univ ×ˢ Ioc μ ℓ') ∧
      (∀ s, ∀ t ∈ Ioo μ r₁, |(Y j (s, t)).im| < η / 4) ∧
      ∀ s, ∀ t ∈ Icc r₁ ℓ', ‖Y j (s, t) - f j (s, t)‖ ≤ η / 4 := by
    rcases j with i | i
    exacts [hY₁ i, hY₂ i]
  have hUY (s t) (ht : t ∈ Ioc μ ℓ') :
      (U ⟨1 - t, s⟩ = SymmetricProductSpace.mk fun i => P (.inl i) (Y (.inl i) (s, t))) ∧
      U ⟨t, s⟩ = SymmetricProductSpace.mk fun i => P (.inr i) (Y (.inr i) (s, t)) :=
    ⟨hUY₁ s t ht, hUY₂ s t ht⟩
  clear_value Y
  clear hY₁ hY₂ hUY₁ hUY₂ Y₁ Y₂
  -- the imaginary parts
  have hfB {t : ℝ} (ht : t ∈ Ioc μ ℓ') : t ∈ Ioo (-ℓ) ℓ :=
    ⟨by linarith [ht.1], ht.2.trans_lt hℓ'⟩
  have hY4 (j) (s t : ℝ) (ht : t ∈ Icc r₁ ℓ') :
      |(Y j (s, t)).im| ≤ η / 4 + |(f j (s, t)).im| := by
    have h1 := (abs_im_le_norm _).trans ((hY j).2.2 s t ht)
    rw [sub_im] at h1
    linarith [abs_sub_abs_le_abs_sub (Y j (s, t)).im (f j (s, t)).im]
  have himδ (j) (s t : ℝ) (ht : t ∈ Ioc μ ℓ') : |(Y j (s, t)).im| < δ := by
    rcases lt_or_ge t r₁ with h1 | h1
    · linarith [(hY j).2.1 s t ⟨ht.1, h1⟩]
    · linarith [hY4 j s t ⟨h1, ht.2⟩, hfδ j s t ⟨by linarith [ht.1], ht.2.trans_lt hℓ'⟩]
  have himL (j) (s t : ℝ) (ht : t ∈ Ioo μ L) : |(Y j (s, t)).im| ≤ 3 * η / 4 := by
    rcases lt_or_ge t r₁ with h1 | h1
    · linarith [(hY j).2.1 s t ⟨ht.1, h1⟩]
    · have h2 := (hf j).1.abs_im_le hκ s (hfB ⟨ht.1, by linarith [ht.2]⟩)
      rw [abs_of_pos (hμ.trans_lt ht.1)] at h2
      have h3 := mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg (C 1))
      linarith [hY4 j s t ⟨h1, by linarith [ht.2]⟩]
  have hLsub : Ioo μ L ⊆ Ioc μ ℓ' := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  have h7 := H₁ U (univ ×ˢ Ioo μ L) Y (isOpen_univ.prod isOpen_Ioo)
    (fun j => (hY j).1.mono (prod_mono_right hLsub)) fun x hx =>
      ⟨⟨hU _ ⟨(hℓ'μ (hLsub hx.2)).2, by linarith [hx.2.1]⟩,
        hU _ ⟨hx.2.1, (hℓ'μ (hLsub hx.2)).1⟩⟩, (hUY x.1 x.2 (hLsub hx.2)).1,
        (hUY x.1 x.2 (hLsub hx.2)).2, fun i => by linarith [himL i x.1 x.2 hx.2]⟩
  -- the curves are bounded
  have hYf (j) (s t : ℝ) (ht : t ∈ Icc r₁ ℓ') : ‖Y j (s, t)‖ ≤ C 0 + η / 4 := by
    have h1 := (hf j).1.norm_le s t (hfB ⟨hr₁.1.trans_le ht.1, ht.2⟩)
    linarith [(hY j).2.2 s t ht, norm_le_norm_add_norm_sub' (Y j (s, t)) (f j (s, t))]
  have hB {μ' : ℝ} (hμ' : μ < μ') (j) : ∃ B, ∀ s, ∀ t ∈ Icc μ' ℓ', ‖Y j (s, t)‖ ≤ B := by
    obtain ⟨B, hB⟩ := (hP j).2.exists_norm_le hw (hσ j) (ε := 3 * η / 4) (by linarith) (h7 j).1
      (fun s t ht => ⟨himL j s t ht, (h7 j).2 (s, t) ⟨trivial, ht⟩⟩) hr₁
      ⟨C 0 + η / 4, fun s t ht => hYf j s t ⟨ht.1, by linarith [ht.2]⟩⟩ hμ'
    refine ⟨max B (C 0 + η / 4), fun s t ht => ?_⟩
    rcases lt_or_ge t L with h1 | h1
    · exact (hB s t ⟨ht.1, h1⟩).trans (le_max_left _ _)
    · exact (hYf j s t ⟨by linarith [hr₁.2], ht.2⟩).trans (le_max_right _ _)
  -- if the map is the disc, then the coordinates agree
  have hUf (h1 : ∀ ζ : ℂ, ζ.re ∈ Ioo μ (1 - μ) → U ζ = stripForm u (ζ.re, ζ.im)) (j s t)
      (ht : t ∈ Ioc μ ℓ') : Y j (s, t) = f j (s, t) := by
    have h2 (j) (s t) (ht : t ∈ Ioc μ ℓ') : P j (Y j (s, t)) = P j (f j (s, t)) := by
      have h3 := huf s t ⟨hμ.trans ht.1.le, ht.2.trans_lt hℓ'⟩
      have h4 := hUY s t ht
      have h5 (j) : P j (Y j (s, t)) ∈ P j '' {z | |z.im| < δ} ∧
          P j (f j (s, t)) ∈ P j '' {z | |z.im| < δ} :=
        ⟨mem_image_of_mem _ (himδ j s t ht), mem_image_of_mem _ ((hf j).2 s t (hfB ht))⟩
      have h6 (j) := (hP j).1.isOpen_image
      rcases j with i | i
      · refine congrFun (eq_of_mk_eq_mk (fun i => h6 (.inl i)) hd.1 (fun i => (h5 (.inl i)).1)
          (fun i => (h5 (.inl i)).2) ?_) i
        rw [← h4.1, h3.1, h1 _ ⟨(hℓ'μ ht).2, by linarith [ht.1]⟩]
      · refine congrFun (eq_of_mk_eq_mk (fun i => h6 (.inr i)) hd.2 (fun i => (h5 (.inr i)).1)
          (fun i => (h5 (.inr i)).2) ?_) i
        rw [← h4.2, h3.2, h1 _ ⟨ht.1, (hℓ'μ ht).1⟩]
    have hr₁' : r₁ ∈ Ioc μ ℓ' := ⟨hr₁.1, hr₁ℓ'.le⟩
    have h3 : Y j (s, r₁) = f j (s, r₁) := by
      obtain ⟨n, hn⟩ := ((hP j).1.eq_iff _ _ (himδ j s r₁ hr₁') ((hf j).2 s r₁ (hfB hr₁'))).1
        (h2 j s r₁ hr₁')
      have h4 := (hY j).2.2 s r₁ ⟨le_rfl, hr₁ℓ'.le⟩
      rw [hn, sub_add_cancel_left, norm_neg, norm_mul, norm_real, Real.norm_of_nonneg hw.le,
        norm_intCast] at h4
      have h5 : |(n : ℝ)| < 1 := by nlinarith
      have h6 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h5)
      simp [hn, h6]
    have : PreconnectedSpace (Ioc μ ℓ') := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioc
    exact congrFun ((hP j).1.eq_of_comp_eq hw.ne' (A := Ioc μ ℓ') (f := fun t => Y j (s, t))
      (g := fun t => f j (s, t)) ((hY j).1.comp_continuous (by fun_prop) fun t => ⟨trivial, t.2⟩)
      ((hf j).1.contDiffOn.continuousOn.comp_continuous (by fun_prop) fun t => ⟨trivial, hfB t.2⟩)
      (fun t => himδ j s t t.2) (fun t => (hf j).2 s t (hfB t.2)) (fun t => h2 j s t t.2)
      (a := ⟨r₁, hr₁'⟩) h3) ⟨t, ht⟩
  refine ⟨Y, fun j => ⟨(h7 j).1, fun s t ht => ⟨himδ j s t (hLsub ht),
    (h7 j).2 (s, t) ⟨trivial, ht⟩⟩⟩, fun s t ht => hUY s t (hLsub ht), fun γ hγ t ht => ?_,
      fun r₂ hr₂ h8 => ?_⟩
  · intro F E
    have hγ' := le_min_iff.1 hγ.2
    have hq0 := hq.1
    have ht0 : 0 < t := hμ.trans_lt ht.1
    have htL : t < L := by linarith [ht.2, hq.2]
    have h8 := H₀ ((μ + t) / 2) t (by linarith) (by linarith [ht.1]) (by linarith [hr₁'.2]) γ
      ⟨hγ.1, hγ'.1⟩ U (fun ζ hζ => hU ζ ⟨by linarith [hζ.1, ht.1], by linarith [hζ.2, ht.1]⟩)
      (fun ζ hζ => (hUO ζ ⟨by linarith [hζ.1, hr₁.2], by linarith [hζ.2, hr₁.2]⟩).1.1) hUc Y
      (fun j => ⟨?_, ?_, ?_, ?_⟩) fun s t' ht' => hUY s t' ⟨by linarith [ht'.1, ht.1], ht'.2⟩
    · let I (j : Fin g ⊕ Fin g) : ℝ :=
        ∫ s, ∫ t' in t..ℓ', (‖Y j (s, t') - f j (s, t')‖ / Real.cosh (γ * s)) ^ 2
      have hI (j) : 0 ≤ I j := integral_nonneg fun s =>
        intervalIntegral.integral_nonneg (by linarith) fun t _ => sq_nonneg _
      have h9 (j) := hK j q ⟨hq0, by linarith [hq.2, hη₂ j]⟩ γ t ℓ' (Y j) ⟨hγ.1, hγ'.2⟩ ⟨ht0, ht.2⟩
        ⟨by linarith [hq.2], hℓ'⟩
        ((hY j).1.mono (prod_mono_right fun t' ht' => ⟨ht.1.trans_le ht'.1, ht'.2⟩)) (hB ht.1 j)
        ((h7 j).1.mono (prod_mono_right (Ioo_subset_Ioo (ht.1.trans ht.2).le
          (by linarith [hq.2]))))
        fun s t' ht' => ?_
      · refine ⟨fun j => (h9 j).1, ?_, fun hE j s t' ht' => hUf (eq_stripForm_of_forall hhol hμ hU
          (r := t) (r' := 1 - t) (by linarith) ht.1.le (by linarith [ht.1]) fun ζ hζ => h8.2 hE ζ
            (Ioo_subset_Icc_self hζ)) j s t' (hLsub ht')⟩
        have h10 (j) : ∫ x in univ ×ˢ Icc (q / 2) q, F j x ≤ |K j q| * ∑ i, I i :=
          (h9 j).2.trans (mul_le_mul (le_abs_self _) (Finset.single_le_sum (f := I)
            (fun i _ => hI i) (Finset.mem_univ j)) (hI j) (abs_nonneg _))
        refine (Finset.sum_le_sum fun j _ => h10 j).trans ?_
        rw [← Finset.sum_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left (h8.1.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
          ?_)) (Finset.sum_nonneg fun j _ => abs_nonneg _)
        exact Finset.sum_nonneg fun j _ => integral_nonneg fun s => sq_nonneg _
      · have h10 : t' ∈ Ioo μ L := ⟨ht.1.trans (ht.2.trans ht'.1), by linarith [ht'.2, hq.2]⟩
        exact ⟨by linarith [himL j s t' h10, hη₂ j], (h7 j).2 (s, t') ⟨trivial, h10⟩⟩
    · exact (hY j).1.mono (prod_mono_right fun t' ht' => ⟨by linarith [ht'.1, ht.1], ht'.2⟩)
    · exact (hB (μ' := (μ + t) / 2) (by linarith [ht.1]) j).imp fun B hB s t' ht' =>
        hB s t' (Ioc_subset_Icc_self ht')
    · intro s t' ht'
      rcases lt_or_ge t' r₁ with h9 | h9
      · linarith [(hY j).2.1 s t' ⟨by linarith [ht'.1, ht.1], h9⟩]
      · linarith [hY4 j s t' ⟨h9, by linarith [ht'.2, hr₀.2]⟩,
          him j s t' ⟨by linarith [ht'.1], ht'.2⟩]
    · intro s t' ht'
      linarith [(hY j).2.2 s t' ⟨by linarith [ht'.1, hr₁.2, hr₁'.2], ht'.2⟩]
  · refine eq_stripForm_of_forall hhol hμ hU hr₂.1 le_rfl (by linarith [hr₂.2]) fun ζ hζ => ?_
    have h9 : ζ.re ∈ Ioc μ ℓ' := ⟨hζ.1, by linarith [hζ.2, hr₂.2]⟩
    rw [← (huf ζ.im ζ.re ⟨hμ.trans hζ.1.le, h9.2.trans_lt hℓ'⟩).2]
    simp only [← h8 _ _ _ hζ]
    exact (hUY ζ.im ζ.re h9).2

end SeibergWitten.HeegaardPlug
