/-
Normal fields of the surface of a disc that are dual to clocks.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.ClockFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscMotion
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DualSetting

/-!
# Free clocks

The kernel of the linearised equation of a holomorphic disc has as many clocks as dimensions. We
show that the products of normal fields of its surface with the clocks can be prescribed, for fields
that are nearly in the kernel of the linearised equation of the surface.

## Main definition

* `SeibergWitten.HeegaardPlug.HasFreeClocks`: discs with such clocks.

## Main results

* `SeibergWitten.HeegaardPlug.derivMap_eq_pageMotion_sheet`: motions of the disc in a sheet.
* `SeibergWitten.HeegaardPlug.PlugField.hasFreeClocks`: these clocks exist.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer
open Manifold MeasureTheory Metric FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface
open SeibergWitten.LargeField SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff ENNReal Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- Along the surface of the disc `q` there are normal fields that are nearly dual to the clocks and
nearly in the kernel of the linearised equation, if the handles are small and the barriers are high.
The clocks are given by the functions `f i` in the sheets with the coordinates `G i`. -/
def HasFreeClocks {w d : ℝ} (F : PlugField o ι a b c thin T L) (H : Handle w d)
    (P : Fin g ⊕ Fin g → ℂ → S) (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ) (ε δ K κ ℓ a₀ a₁ b₁ : ℝ)
    (q : ℂ → SymmetricProductSpace S g) (X : Fin g ⊕ Fin g → ℂ → ℂ) {m : ℕ}
    (G : Fin m → ℂ × ℂ → ℂ × S) (f : Fin m → ℂ → ℂ) : Prop :=
  ∀ δ' > 0, ∃ K' : ℝ, ∃ t > 0, ∀ (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t)
    (s : Fin m → ℝ → M → ℍ[ℝ]), (∀ i, D.IsDualField (G i) (f i) t (s i)) →
      ∀ i, ∃ η w : ℝ → M → ℍ[ℝ], D.HasValue K' η w ∧
        curveIntegral D.field.frame D.σ D.foot (fun t y => ‖w t y‖ ^ 2) ≤ δ' ^ 2 ∧
        ∀ k, |curveIntegral D.field.frame D.σ D.foot (fun t y => ⟪s k t y, η t y⟫) -
          if k = i then 1 else 0| ≤ δ'

variable [T2Space M] [CompactSpace M] [RiemannSurface S] [CompactSpace S] [Nonempty S] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {x y : SymmetricProductSpace S g}
  {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [CompactSpace S] in
/-- A motion of a point of the disc, in a sheet. -/
theorem derivMap_eq_pageMotion_sheet (F : PlugField o ι a b c thin T L) {ε μ : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y} {σ : ℝ → M → ℍ[ℝ]}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => σ p.1 p.2) {ζ : ℂ}
    (hζ : ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε)) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c' : ℂ} {r : ℝ} (hc : closedBall c' r ⊆ φ.target)
    (hζ' : ζ ∈ verticalStrip 0 1) (hq : stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g)
    {X : Fin g → ℂ} {w : ℍ[ℝ]} :
    let s (ζ : ℂ) : ℂ := c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im))
    let G (y : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (y.1, φ.symm (s y.1 + y.2)))
    φ.symm (s ζ) ≠ c.symm 0 → mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, 0)
      ((0 : ℂ), pointVelocity Φ φ c' r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) X) =
        tangentVector e (G (ζ, 0)) w →
      derivMap e σ (G (ζ, 0)) w = pageMotion F ε μ σ Φ u ξ φ c' r ζ X := by
  intro s G h0 hw
  obtain ⟨t, h1, h2, h3, h4⟩ := exists_points_eq_cons_coordinate hq rfl
  have h5 := isSheetChart_of_onePoint hhol hφ hc
  have h6 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, 0) :=
    ((F.contMDiffAt_pageMap_narrowPoint hε (x := (ζ, φ.symm (s ζ + 0)))
      ⟨hζ, by rwa [add_zero]⟩ hF).comp (ζ, 0) (h5.contMDiffOn.contMDiffAt (h5.isOpen.mem_nhds
        ⟨hζ', hq, show c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)) + 0 ∈ ball c' r by
          rwa [coordinate_eq h1 h2 h3 h4, add_sub_cancel, add_zero,
            mem_ball_iff_norm]⟩))).mdifferentiableAt (by simp)
  rw [derivMap_eq_fderiv hσ h6 hw, pageMotion, ContinuousLinearMap.comp_apply]
  have h7 : DifferentiableAt ℝ (fun y => σ (G y).1 (G y).2) (ζ, 0) :=
    mdifferentiableAt_iff_differentiableAt.1 ((hσ.mdifferentiableAt (by simp)).comp _ h6)
  have h8 := fderiv_comp_add_left (𝕜 := ℝ) (f := fun y => σ (F.pageMap (narrowPoint ε μ
    (ζ, φ.symm y))).1 (F.pageMap (narrowPoint ε μ (ζ, φ.symm y))).2) (x := 0) (s ζ)
  rw [add_zero] at h8
  exact DFunLike.congr_fun ((h7.hasFDerivAt.comp (0 : ℂ)
    (hasFDerivAt_prodMk_right ζ (0 : ℂ))).fderiv.symm.trans h8) _

/-- **The clocks of a disc are free**: along its surface there are normal fields that are nearly
dual to clocks that see the kernel of the linearised equation of the disc, and nearly in the kernel
of the linearised equation of the surface. -/
theorem PlugField.hasFreeClocks (F : PlugField o ι a b c thin T L) (hD : IsPlugDiagram a b c T)
    {ε : ℝ} (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    -- the disc
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hΦ : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (chartLead Φ fun _ => complexStructurePath _) (chartZero Φ fun _ => complexStructurePath _))
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) u x y) (hξ : IsSectionOf Φ ρ ξ u)
    (hz : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ)
    -- its edges
    {w d K κ ℓ δ a₀ a₁ b₁ : ℝ} (hw : 0 < w) (hd : 2 < d) (hK : 1 ≤ K) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) (hℓδ : ℓ ≤ δ) (H : Handle w d) (ha₀ : 1 ≤ a₀) (ha₁ : a₀ + 9 ≤ a₁) (hab : a₁ < b₁)
    (hb₁ : b₁ + 1 ≤ H.tubeLength) (hH : ∀ t ≥ a₀, H.speed t = 1)
    (hH1 : ∀ t ∈ Icc a₀ b₁, H.rate t = 1) {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {C : ℕ → ℝ} {f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j) ∧ IsSqueeze w δ (P j) (ν j) ∧
      ∀ z : ℂ, |z.im| < δ → P j z ∉ c.symm '' closedBall 0 1)
    (hf : ∀ j, IsEdge (zeroSign j) κ ℓ C (ν j) (f j) ∧ ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      |(f j (z.im, z.re)).im| ≤ δ / 2 ∧
        ‖fderiv ℝ (fun z : ℂ => f j (z.im, z.re)) z‖ ≤ K * Real.exp (-κ * |z.im|))
    (hfq : ∀ (j : Fin g ⊕ Fin g) (s : ℝ), ∀ r ∈ Ico 0 ℓ, ∀ p,
      p ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - r), s)) ↔
        ∃ i, zeroSign i = zeroSign j ∧ p = P i (f i (s, r)))
    -- the clocks
    [FiniteDimensional ℝ (linearisation Φ (complexStructurePath _) ξ).ker] {m : ℕ}
    (hm : Module.finrank ℝ (linearisation Φ (complexStructurePath _) ξ).ker = m)
    {φ : Fin m → OpenPartialHomeomorph S ℂ} {c' : Fin m → ℂ} {r : Fin m → ℝ}
    {α β : Fin m → ℝ → ℝ} {e : Fin m → ℂ}
    (hc : ∀ i, IsStripClock (fun ζ => stripForm u (ζ.re, ζ.im)) (c.symm '' closedBall 0 1) (φ i)
      (c' i) (r i) (α i) (β i))
    (hker : ∀ η : StripSections g p, linearisation Φ (complexStructurePath _) ξ η = 0 →
      (∀ i, ∫ ζ : ℂ, ⟪(α i ζ.re * β i ζ.im) • e i, pointVelocity Φ (φ i) (c' i) (r i)
        ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (CR.rep η (ζ.re, ζ.im))⟫ = 0) → η = 0) :
    HasFreeClocks F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im))
      (fun j z => f j (z.im, z.re)) (fun i x => (x.1, (φ i).symm (c' i +
        coordinate (φ i) (c' i) (r i) (stripForm u (x.1.re, x.1.im)) + x.2)))
      (fun i ζ => (α i ζ.re * β i ζ.im) • e i) := by
  intro δ' hδ'
  obtain ⟨Z, K₀, hZ, key⟩ := F.exists_isMotionField hD hε hF hu h hΦ hhol hsm hends hξ hz hw hd hK
    hκ hℓ hℓ1 hℓδ H ha₀ ha₁ hab hb₁ hH hH1 hP hf hfq (ν := ν)
  obtain ⟨ε₁, hε₁, hε₁δ, hε₁K⟩ : ∃ ε₁ > 0, ε₁ ≤ δ' / 2 ∧ g * (K₀ ^ 2 * ε₁) ≤ δ' ^ 2 / 2 := by
    refine ⟨min (δ' / 2) (δ' ^ 2 / 2 / (g * K₀ ^ 2 + 1)), by positivity, min_le_left _ _, ?_⟩
    have h1 := min_le_right (δ' / 2) (δ' ^ 2 / 2 / (g * K₀ ^ 2 + 1))
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 < min (δ' / 2) (δ' ^ 2 / 2 / (g * K₀ ^ 2 + 1)) := by positivity
    linarith
  choose X hX hXc hXr hXZ hX1 hX2 using fun i =>
    exists_clockField hp hp' h hΦ hsm hends hξ hm hc hker hZ hε₁ i
  -- the rectangles of the clocks
  let Q (i : Fin m) : Set ℂ := tsupport (α i) ×ℂ tsupport (β i)
  have hQ : IsCompact (⋃ i, Q i) := isCompact_iUnion fun i => (isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport _) ((hc i).tsupport_subset.trans Ioo_subset_Icc_self)).reProdIm
      (hc i).hasCompactSupport
  have hQ' (ζ : ℂ) (hζ : ζ ∈ ⋃ i, Q i) : ζ ∈ verticalStrip 0 1 ∧
      (points (stripForm u (ζ.re, ζ.im))).Nodup ∧ c.symm 0 ∉ points (stripForm u (ζ.re, ζ.im)) := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hζ
    exact ⟨(hc i).tsupport_subset hi.1, (hc i).nodup ζ hi.1 hi.2,
      fun h => (hc i).notMem ζ hi.1 hi.2 _ h ⟨0, by simp, rfl⟩⟩
  choose K' t ht key using fun i => key (X i) 0 _ (hX i) (hXc i) (hXr i) (hXZ i) continuous_zero
    .zero hQ hQ' (δ' ^ 2 / 2) (by positivity)
  obtain ⟨ρ₀, hρ₀, hQρ⟩ := hQ.exists_forall_le' (f := fun ζ => min ζ.re (1 - ζ.re)) (a := 0)
    (by fun_prop) fun ζ hζ => lt_min (hQ' ζ hζ).1.1 (sub_pos.2 (hQ' ζ hζ).1.2)
  set K₁ := ∑ i, |K' i|
  have hK₁ : 0 ≤ K₁ := by positivity
  obtain ⟨t₀, ⟨ht₀, ht₀'⟩, htt⟩ := ((eventually_mem_set.2 (Ioc_mem_nhdsGT (lt_min
    (show 0 < δ' / (2 * (K₁ + 1)) by positivity) (show 0 < ρ₀ / 4 by positivity)))).and
      (eventually_all.2 fun i => Ioc_mem_nhdsGT (ht i))).exists
  obtain ⟨ht₀δ, ht₀ρ⟩ := le_min_iff.1 ht₀'
  refine ⟨K₁, t₀, ht₀, fun D s hs i => ?_⟩
  obtain ⟨η, w, h1, h2⟩ := key i (D.ofLE (htt i).2) 0
    { isTestField := ⟨contMDiff_const, HasCompactSupport.zero, subset_univ _⟩
      exists_eq := fun t y h0 hy => absurd rfl hy
      mul_eq := fun ζ hζ φ hφ c' r hc hq h0 hp h hh => by simp }
  have h3 : K' i ^ 2 ≤ K₁ ^ 2 := sq_le_sq.2 ((Finset.single_le_sum
    (fun i _ => abs_nonneg (K' i)) (Finset.mem_univ i)).trans (le_abs_self _))
  refine ⟨η, w, ⟨h1.isTestField, h1.isTestField_spread, h1.imQ_mul, h1.isTestField_equation,
    h1.eq_curveOperator, h1.curveIntegral_le.trans h3⟩, ?_, fun k => ?_⟩
  · simp only [Pi.zero_apply, sub_zero] at h2
    refine h2.trans ?_
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hX1 i) (sq_nonneg K₀))
      (Nat.cast_nonneg (α := ℝ) g)
    linarith
  · have h4 := (hs k).abs_sub_le η (fun ζ => pointVelocity Φ (φ k) (c' k) (r k)
      ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (X i (ζ.re, ζ.im))) h1.isTestField h1.isTestField_spread
      fun ζ hζ h' => by
        intro G₁ hh'
        have hζk : ζ ∈ Q k := closure_minimal (fun ζ hζ => by
          have h5 := mul_ne_zero_iff.1 (smul_ne_zero_iff.1 hζ).1
          exact ⟨subset_tsupport _ h5.1, subset_tsupport _ h5.2⟩)
            (((isClosed_tsupport _).preimage continuous_re).inter
              ((isClosed_tsupport _).preimage continuous_im)) hζ
        obtain ⟨h5, -, h6⟩ := hQ' ζ (mem_iUnion.2 ⟨k, hζk⟩)
        have h7 := (hc k).mem_onePoint ζ hζk.1 hζk.2
        obtain ⟨t', h8, -⟩ := exists_points_eq_cons_coordinate h7 rfl
        refine Eq.trans ?_ (derivMap_eq_pageMotion_sheet F hε (fun x hx hx' => (hF x hx hx').1) hhol
          D.isDiscSection.isCurveSetting.isNormalSection.contMDiff ?_ (hc k).mem_maximalAtlas
            (hc k).closedBall_subset h5 h7 (fun h => h6 (h ▸ h8 ▸ Multiset.mem_cons_self _ _))
              hh').symm
        · simp only [G₁, add_zero]
          exact h1.eq_pageMotion ζ (mem_iUnion.2 ⟨k, hζk⟩) (φ k) (hc k).mem_maximalAtlas (c' k)
            (r k) (hc k).closedBall_subset h7
        · obtain ⟨h9, h10⟩ := le_min_iff.1 (hQρ ζ (mem_iUnion.2 ⟨k, hζk⟩))
          have h11 : 1 / 2 ≤ 1 - 2 * ε + 2 * D.μ := by linarith [hε.2, D.pos]
          have h12 := mul_le_mul h11 h9 hρ₀.le (by linarith)
          have h13 := mul_le_mul h11 h10 hρ₀.le (by linarith)
          have h14 := D.le
          constructor <;> linarith
    have h5 := hX2 i k
    have h6 : t₀ * √(curveIntegral D.field.frame D.σ D.foot fun t y => ‖η t y‖ ^ 2) ≤ δ' / 2 := by
      refine (mul_le_mul ht₀δ (Real.sqrt_le_iff.2 ⟨hK₁, h1.curveIntegral_le.trans h3⟩)
        (Real.sqrt_nonneg _) (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    exact (abs_sub_le _ _ _).trans ((add_le_add (h4.trans h6) (h5.trans hε₁δ)).trans_eq
      (add_halves δ'))

end SeibergWitten.HeegaardPlug
