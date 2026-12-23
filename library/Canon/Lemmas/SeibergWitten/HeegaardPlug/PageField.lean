/-
Fields along holomorphic discs in the pages of a plug.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.Sheets
import Canon.Lemmas.FloerAnalysis.TR.AugmentedChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NarrowPage
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UprightSurface
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartField

/-!
# Fields in the pages

The points of the tuples of a holomorphic disc give a surface between the pages of a plug. Motions
of these tuples, with compact support, are normal fields of the surface.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_pageField`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer Metric
open Set SeibergWitten.DiscSurface SeibergWitten.VortexSurface SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open HeegaardFloer.CurveFamily (IsCurveFamily)
open scoped ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {x y : SymmetricProductSpace S g} {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}

omit [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [Nonempty S] in
/-- The only point of a tuple in a disc. -/
private theorem mem_points_of_onePoint {φ : OpenPartialHomeomorph S ℂ} {c : ℂ} {r : ℝ}
    {q : SymmetricProductSpace S g} (hq : q ∈ onePoint φ c r g) :
    c + coordinate φ c r q ∈ φ.target ∧ φ.symm (c + coordinate φ c r q) ∈ points q := by
  obtain ⟨s, t, hs, h1, h2, ht⟩ := hq
  rw [coordinate_eq hs h1 h2 ht, add_sub_cancel, φ.left_inv h1, hs]
  exact ⟨φ.map_source h1, Multiset.mem_cons_self _ _⟩

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [CompactSpace S] in
/-- The velocity of a point of the product does not depend on the chart of the surface. -/
private theorem mfderiv_pointVelocity_eq {Tα Tβ : Set (SymmetricProductSpace S g)}
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {φ φ' : OpenPartialHomeomorph S ℂ} {c c' : ℂ} {r r' : ℝ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc : closedBall c r ⊆ φ.target)
    (hφ' : φ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc' : closedBall c' r' ⊆ φ'.target)
    {q : (ℝ × ℝ) × (Fin g → ℂ)} (hq : q ∈ V) (h1 : Φ q ∈ onePoint φ c r g)
    (h2 : Φ q ∈ onePoint φ' c' r' g)
    (hs : φ.symm (c + coordinate φ c r (Φ q)) = φ'.symm (c' + coordinate φ' c' r' (Φ q)))
    {H : S → ℝ × M} (hH : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) H
      (φ.symm (c + coordinate φ c r (Φ q)))) (v : Fin g → ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun y => H (φ.symm y)) (c + coordinate φ c r (Φ q))
      (pointVelocity Φ φ c r q v) : ℝ × EuclideanSpace ℝ (Fin 3)) =
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun y => H (φ'.symm y))
      (c' + coordinate φ' c' r' (Φ q)) (pointVelocity Φ φ' c' r' q v) := by
  obtain ⟨s, t, hst, hs1, hs2, ht⟩ := h1
  obtain ⟨s', t', hst', hs1', hs2', ht'⟩ := h2
  rw [coordinate_eq hst hs1 hs2 ht, coordinate_eq hst' hs1' hs2' ht', add_sub_cancel,
    add_sub_cancel] at hs ⊢
  rw [coordinate_eq hst hs1 hs2 ht, add_sub_cancel, φ.left_inv hs1] at hH
  rw [φ.left_inv hs1, φ'.left_inv hs1'] at hs
  subst hs
  obtain rfl : t = t' := (Multiset.cons_inj_right s).1 (hst.symm.trans hst')
  rw [pointVelocity_eq h hφ hc hφ' hc' hq hst ⟨hs1, hs2⟩ ⟨hs1', hs2'⟩
    (fun p hp => ⟨ht p hp, ht' p hp⟩) v]
  have h3 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ'.symm (φ' s) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hφ').contMDiffAt
      (φ'.open_target.mem_nhds (φ'.map_source hs1'))
  have h4 : DifferentiableAt ℂ (φ' ∘ φ.symm) (φ s) := by
    refine (ContMDiffAt.comp (I' := 𝓘(ℂ)) (φ s) ((contMDiffOn_of_mem_maximalAtlas hφ').contMDiffAt
      (φ'.open_source.mem_nhds ?_)) ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
        (φ.open_target.mem_nhds (φ.map_source hs1)))).contDiffAt.differentiableAt (by simp)
    rwa [φ.left_inv hs1]
  have h5 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun y => H (φ'.symm y)) (φ' s) := by
    refine MDifferentiableAt.comp (I' := 𝓘(ℝ, ℂ)) (φ' s) ?_ (ContMDiffAt.mdifferentiableAt (n := 1)
      ⟨h3.1, (h3.2.restrict_scalars ℝ).of_le le_top⟩ (by simp))
    rwa [φ'.left_inv hs1']
  have h6 : (fun y => H (φ.symm y)) =ᶠ[𝓝 (φ s)] (fun y => H (φ'.symm y)) ∘ (φ' ∘ φ.symm) := by
    filter_upwards [(φ.continuousAt_symm (φ.map_source hs1)).eventually_mem (φ'.open_source.mem_nhds
      (by rwa [φ.left_inv hs1]))] with y hy
    simp only [Function.comp_apply, φ'.left_inv hy]
  have h7 : (φ' ∘ φ.symm) (φ s) = φ' s := congrArg φ' (φ.left_inv hs1)
  rw [← h7] at h5
  have h8 := (h5.hasMFDerivAt.comp (φ s) (h4.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt)
  rw [(h8.congr_of_eventuallyEq h6).mfderiv, ← h7]
  refine congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun y => H (φ'.symm y))
    ((φ' ∘ φ.symm) (φ s))) ?_
  exact (fderiv_eq_smul_deriv (𝕜 := ℂ) (f := φ' ∘ φ.symm) (x := φ s)
    (pointVelocity Φ φ c r q v)).trans (mul_comm _ _)

/-- The narrow strip is in the strip. -/
private theorem mem_Ioo_of_narrow {ε μ t : ℝ} (hε : ε ∈ Ioc 0 (1 / 4)) (hμ : 0 < μ)
    (h : ε - μ + (1 - 2 * ε + 2 * μ) * t ∈ Ioo ε (1 - ε)) : t ∈ Ioo 0 1 := by
  have h1 : 0 < 1 - 2 * ε + 2 * μ := by linarith [hε.2]
  constructor
  · by_contra h2
    have := mul_nonpos_of_nonneg_of_nonpos h1.le (not_lt.1 h2)
    linarith [h.1]
  · by_contra h2
    have := mul_le_mul_of_nonneg_left (not_lt.1 h2) h1.le
    linarith [h.2]

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace S] in
/-- A motion of the tuples of a disc is a field on its surface. -/
private theorem PlugField.exists_motion (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x) {Tα Tβ : Set (SymmetricProductSpace S g)}
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ u) {μ : ℝ} (hμ : 0 < μ)
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (σ : ℝ → M → ℍ[ℝ])
    (X : ℝ × ℝ → Fin g → ℂ) : ∃ η : ℝ → M → ℍ[ℝ],
      (∀ ζ : ℂ, ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) →
        ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c' : ℂ) (r : ℝ), closedBall c' r ⊆ φ.target →
        stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g →
        let s := c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im))
        let G (y : ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (ζ, φ.symm y))
        φ.symm s ≠ c.symm 0 → ∀ h : ℍ[ℝ],
          mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G s
            (pointVelocity Φ φ c' r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (X (ζ.re, ζ.im))) =
              tangentVector e (G s) h → η (G s).1 (G s).2 = derivMap e σ (G s) h) ∧
      ∀ t y, η t y ≠ 0 → ∃ ζ : ℂ, ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) ∧
        X (ζ.re, ζ.im) ≠ 0 ∧ ∃ s ∈ points (stripForm u (ζ.re, ζ.im)), s ≠ c.symm 0 ∧
          F.pageMap (narrowPoint ε μ (ζ, s)) = (t, y) := by
  classical
  let P (p : ℝ × M) (w : ℍ[ℝ]) : Prop :=
    ∃ ζ : ℂ, ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) ∧
      ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∃ (c' : ℂ) (r : ℝ), closedBall c' r ⊆ φ.target ∧
        stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g ∧
        let s := c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im))
        let G (y : ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (ζ, φ.symm y))
        φ.symm s ≠ c.symm 0 ∧ G s = p ∧ ∃ h : ℍ[ℝ],
          mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G s
            (pointVelocity Φ φ c' r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (X (ζ.re, ζ.im))) =
              tangentVector e (G s) h ∧ w = derivMap e σ (G s) h
  have hkey {p₁ p₂ : ℝ × M} (h1 : p₁ = p₂) {h₁ h₂ : ℍ[ℝ]} (h2 : (tangentVector e p₁ h₁ :
      ℝ × EuclideanSpace ℝ (Fin 3)) = tangentVector e p₂ h₂) : h₁ = h₂ := by
    subst h1
    exact injective_tangentVector he h2
  have hP {p : ℝ × M} {w w' : ℍ[ℝ]} (h1 : P p w) (h2 : P p w') : w = w' := by
    obtain ⟨ζ, hζ, φ, hφ, c₁, r₁, hc₁, hq, hs, hp, h₁, hh, rfl⟩ := h1
    obtain ⟨ζ', hζ', φ', hφ', c₂, r₂, hc₂, hq', hs', hp', h₂, hh', rfl⟩ := h2
    have h3 := F.pageMap_narrowPoint_inj (x := (ζ, _)) (y := (ζ', _)) hε ⟨hζ, hs⟩ hμ ⟨hζ', hs'⟩
      (hp.trans hp'.symm)
    obtain rfl : ζ = ζ' := congrArg Prod.fst h3
    have h5 : (ζ.re, ζ.im) ∈ strip :=
      ⟨Ioo_subset_Icc_self (mem_Ioo_of_narrow hε hμ hζ), mem_univ _⟩
    have h6 := hξ.2 _ h5
    have h8 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (fun s => F.pageMap (narrowPoint ε μ (ζ, s)))
        (φ.symm (c₁ + coordinate φ c₁ r₁ (stripForm u (ζ.re, ζ.im)))) :=
      ((F.contMDiffAt_pageMap_narrowPoint (x := (ζ, _)) hε ⟨hζ, hs⟩ hF).comp _
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    have h9 := mfderiv_pointVelocity_eq h hφ hc₁ hφ' hc₂ (h.rep_mem_source hξ h5) (h6 ▸ hq)
      (h6 ▸ hq') (h6 ▸ congrArg Prod.snd h3) (h6 ▸ h8) (X (ζ.re, ζ.im))
    rw [← h6] at h9
    rw [hkey (hp.trans hp'.symm) (hh.symm.trans (h9.trans hh')), hp, hp']
  refine ⟨fun t y => if hp : ∃ w, P (t, y) w then hp.choose else 0, ?_, fun t y hty => ?_⟩
  · intro ζ hζ φ hφ c' r hc' hq s G hs h₁ hh
    have h1 : ∃ w, P (G s) w := ⟨_, ζ, hζ, φ, hφ, c', r, hc', hq, hs, rfl, h₁, hh, rfl⟩
    exact (dif_pos h1).trans
      (hP h1.choose_spec ⟨ζ, hζ, φ, hφ, c', r, hc', hq, hs, rfl, h₁, hh, rfl⟩)
  · obtain ⟨w, hw, hw0⟩ : ∃ w, P (t, y) w ∧ w ≠ 0 := by
      by_cases hp : ∃ w, P (t, y) w
      · exact ⟨_, hp.choose_spec, fun h0 => hty ((dif_pos hp).trans h0)⟩
      · exact absurd (dif_neg hp) hty
    obtain ⟨ζ, hζ, φ, hφ, c₁, r₁, hc₁, hq, hs, hp, h₁, hh, rfl⟩ := hw
    refine ⟨ζ, hζ, fun h1 => hw0 ?_, _, (mem_points_of_onePoint hq).2, hs, hp⟩
    rw [h1, map_zero] at hh
    have h2 (p : ℝ × M) : tangentVector e p 0 = 0 := Prod.ext rfl (by
      simp [tangentVector]
      rfl)
    rw [← injective_tangentVector he ((h2 _).trans ((ContinuousLinearMap.map_zero _).symm.trans
      hh)), map_zero]

/-- A smooth function on a compact set, with small support. -/
private theorem exists_isPlaneTest_eq {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) {A O : Set ℂ}
    (hA : IsCompact (tsupport χ ∩ A)) (hO : IsOpen O) (h : tsupport χ ∩ A ⊆ O) :
    ∃ K ⊆ O, IsCompact K ∧ ∃ r : ℂ → ℝ, IsPlaneTest (interior K) r ∧ ∀ ζ ∈ A, r ζ = χ ζ := by
  obtain ⟨K', hK', h1, h2⟩ := exists_compact_between hA hO h
  obtain ⟨K, hK, h3, h4⟩ := exists_compact_between hK' hO h2
  obtain ⟨f, hf, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℂ) (n := ⊤)
    hA.isClosed h1
  have h5 : tsupport (fun ζ => f ζ * χ ζ) ⊆ K' := closure_minimal
    (fun ζ hζ => by_contra fun h => hζ (mul_eq_zero_of_left (hf0 ζ h) _)) hK'.isClosed
  refine ⟨K, h4, hK, fun ζ => f ζ * χ ζ, ⟨f.contMDiff.contDiff.mul hχ,
    hK'.of_isClosed_subset (isClosed_tsupport _) h5, h5.trans h3⟩, fun ζ hζ => ?_⟩
  change f ζ * χ ζ = χ ζ
  by_cases h6 : ζ ∈ tsupport χ
  · rw [hf.self_of_nhdsSet ζ ⟨h6, hζ⟩, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport h6, mul_zero]

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S]
  [CompactSpace S] [Nonempty S] in
/-- Derivatives of the pages in the direction of the surface. -/
private theorem PlugField.mfderiv_pageMap_snd (F : PlugField o ι a b c thin T L) {ε μ : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {ζ s : ℂ} (hs : s ∈ φ.target)
    (hζ : ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε)) (hsc : φ.symm s ≠ c.symm 0) (z : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun y => F.pageMap (narrowPoint ε μ (ζ, φ.symm y))) s z :
      ℝ × EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (fun y : ℂ × ℂ => F.pageMap (narrowPoint ε μ (y.1, φ.symm y.2))) (ζ, s) ((0 : ℂ), z) := by
  have h1 := (contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_target.mem_nhds hs)
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm s :=
    ⟨h1.1, (h1.2.restrict_scalars ℝ).of_le le_top⟩
  have h3 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun y : ℂ × ℂ => F.pageMap (narrowPoint ε μ (y.1, φ.symm y.2))) (ζ, s) :=
    ((F.contMDiffAt_pageMap_narrowPoint (x := (ζ, φ.symm s)) hε ⟨hζ, hsc⟩ hF).comp (ζ, s)
      (f := fun y : ℂ × ℂ => (y.1, φ.symm y.2)) (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (contDiff_fst.contMDiff.contMDiffAt.prodMk
          (h2.comp (ζ, s) contDiff_snd.contMDiff.contMDiffAt))).mdifferentiableAt (by simp)
  exact DFunLike.congr_fun
    (h3.hasMFDerivAt.comp s (hasFDerivAt_prodMk_right ζ s).hasMFDerivAt).mfderiv z

/-- **Fields in the pages**: a motion of the tuples of a disc is a normal field of its surface. -/
theorem PlugField.exists_pageField (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hca : ∀ i, c.symm 0 ∉ range (a i) ∪ range (b i))
    (hz : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 (ε / 2)) {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
    {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
    {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hS : IsCurveSetting he τ v Ω σ P B d foot R')
    (hσ : ∀ ζ : ℂ, ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) →
      ∀ s ∈ points (stripForm u (ζ.re, ζ.im)), s ≠ c.symm 0 →
        let p := F.pageMap (narrowPoint ε μ (ζ, s))
        p ∈ interior Ω → σ p.1 p.2 = 0 ∧
          ∀ᶠ x in 𝓝 p, v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2)
    {X : ℝ × ℝ → Fin g → ℂ} (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X)
    (hXs : ∀ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport X →
      ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) ∧
      (points (stripForm u (ζ.re, ζ.im))).Nodup ∧ ∀ s ∈ points (stripForm u (ζ.re, ζ.im)),
        s ≠ c.symm 0 ∧ F.pageMap (narrowPoint ε μ (ζ, s)) ∈ interior Ω) :
    ∃ η w : ℝ → M → ℍ[ℝ], IsTestField univ η ∧ IsTestField univ w ∧
      (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he τ y)) ∧
      (∀ t y, σ t y = 0 → w t y = curveOperator he τ P B σ (normalField he τ v σ d foot η) t y) ∧
      (∀ t y, σ t y = 0 → (∀ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport X →
        ∀ s ∈ points (stripForm u (ζ.re, ζ.im)), F.pageMap (narrowPoint ε μ (ζ, s)) ≠ (t, y)) →
          η t y = 0 ∧ w t y = 0) ∧
      (∀ Ω' : Set (ℝ × M), (∀ p : ℝ × M, ‖σ p.1 p.2‖ < d → (∃ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport X ∧
        ∃ s ∈ points (stripForm u (ζ.re, ζ.im)), F.pageMap (narrowPoint ε μ (ζ, s)) = foot p) →
          p ∈ Ω') → IsTestField Ω' (spread σ d foot η)) ∧
      ∀ ζ : ℂ, ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) →
        ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c' : ℂ) (r : ℝ), closedBall c' r ⊆ φ.target →
        stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g →
        let s := c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im))
        let G (y : ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (ζ, φ.symm y))
        φ.symm s ≠ c.symm 0 → G s ∈ interior Ω → ∀ h : ℍ[ℝ],
          mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G s
            (pointVelocity Φ φ c' r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (X (ζ.re, ζ.im))) =
              tangentVector e (G s) h → η (G s).1 (G s).2 = derivMap e σ (G s) h := by
  classical
  have hF' : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x := fun x hx hx2 => (hF x hx hx2).1
  obtain ⟨Y, hY1, hY2⟩ := F.exists_motion hε hF' h hξ hμ.1 he σ X
  set q : ℂ → SymmetricProductSpace S g := fun ζ => stripForm u (ζ.re, ζ.im) with hq
  let N : Set ℂ := {ζ | ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε)}
  have hN : IsOpen N := isOpen_Ioo.preimage (by fun_prop)
  have hNs {ζ : ℂ} (hζ : ζ ∈ N) : ζ ∈ verticalStrip 0 1 := mem_Ioo_of_narrow hε hμ.1 hζ
  have hqs {ζ : ℂ} (hζ : ζ ∈ verticalStrip 0 1) : ContinuousAt q ζ :=
    (contMDiffAt_stripForm hhol hζ).continuousAt
  let A : Set ℂ := {ζ | (ζ.re, ζ.im) ∈ tsupport X}
  have hA : IsCompact A := equivRealProdCLM.toHomeomorph.isCompact_preimage.2 hXc
  obtain ⟨n, U, K₀, χ, φ, c₀, r₀, hU, -, hχ1, -, hφ⟩ := exists_sheets (z₀ := c.symm 0) (q := q)
    (fun ζ hζ => (hqs hζ).continuousWithinAt) hA fun ζ hζ => ⟨hNs (hXs ζ hζ).1, (hXs ζ hζ).2.1,
      fun hc => ((hXs ζ hζ).2.2 _ hc).1 rfl⟩
  let s (i : Fin n) (j : Fin g) (ζ : ℂ) : S :=
    (φ i j).symm (c₀ i j + coordinate (φ i j) (c₀ i j) (r₀ i j) (q ζ))
  let p (i : Fin n) (j : Fin g) (ζ : ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (ζ, s i j ζ))
  have hφ1 {i : Fin n} {ζ : ℂ} (hζ : ζ ∈ U i) (j : Fin g) :
      q ζ ∈ onePoint (φ i j) (c₀ i j) (r₀ i j) g := ((hφ i).2 ζ hζ).2.2.2.1 j
  have hs {i : Fin n} {ζ : ℂ} (hζ : ζ ∈ U i) (j : Fin g) : s i j ζ ∈ points (q ζ) ∧
      s i j ζ ≠ c.symm 0 := by
    have h1 := (mem_points_of_onePoint (hφ1 hζ j)).2
    exact ⟨h1, fun h2 => ((hφ i).2 ζ hζ).2.1 (h2 ▸ h1)⟩
  have hp {i : Fin n} {ζ : ℂ} (hζ : ζ ∈ U i ∩ N) (j : Fin g) : ContinuousAt (p i j) ζ := by
    have h1 := (contMDiffOn_coordinate ((hφ i).1 j).1 ((hφ i).1 j).2).continuousOn.continuousAt
      ((isOpen_onePoint ((hφ i).1 j).2).mem_nhds (hφ1 hζ.1 j))
    have h2 : ContinuousAt (s i j) ζ :=
      ((φ i j).continuousAt_symm (mem_points_of_onePoint (hφ1 hζ.1 j)).1).comp
        (f := fun ζ => c₀ i j + coordinate (φ i j) (c₀ i j) (r₀ i j) (q ζ))
          (continuousAt_const.add (h1.comp (hqs (hNs hζ.2))))
    exact (F.contMDiffAt_pageMap_narrowPoint (x := (ζ, s i j ζ)) hε ⟨hζ.2, (hs hζ.1 j).2⟩
      hF').continuousAt.comp (f := fun ζ => (ζ, s i j ζ)) (continuousAt_id.prodMk h2)
  let O (i : Fin n) : Set ℂ := {ζ ∈ U i ∩ N | ∀ j, p i j ζ ∈ interior Ω}
  have hO (i : Fin n) : IsOpen (O i) := by
    refine isOpen_iff_eventually.2 fun ζ hζ => ?_
    filter_upwards [((hU i).1.inter hN).mem_nhds hζ.1, eventually_all.2 fun j =>
      (hp hζ.1 j).eventually_mem (isOpen_interior.mem_nhds (hζ.2 j))] with ζ' h1 h2 using ⟨h1, h2⟩
  have hK (i : Fin n) := exists_isPlaneTest_eq (hU i).2.2.2.contDiff (A := A)
    ((hU i).2.2.2.hasCompactSupport.isCompact.inter_right hA.isClosed) (hO i) (fun ζ hζ =>
      ⟨⟨(hU i).2.2.2.tsupport_subset hζ.1, (hXs ζ hζ.2).1⟩, fun j => ((hXs ζ hζ.2).2.2 _
        (hs ((hU i).2.2.2.tsupport_subset hζ.1) j).1).2⟩)
  choose K hKO hKc r hr hrχ using hK
  obtain ⟨_, hC⟩ := F.exists_uprightChart hε hF ha hb hu h hhol hξ hca hz
  let f (j : Fin n × Fin g) (ζ : ℂ) : ℂ := pointVelocity Φ (φ j.1 j.2) (c₀ j.1 j.2) (r₀ j.1 j.2)
    ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (X (ζ.re, ζ.im))
  have hk (j : Fin n × Fin g) : ∃ (K' : ℝ) (k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]),
      IsCurveChart he τ v σ P B d foot K' (interior (K j.1)) (p j.1 j.2) k k'
        (fun _ => .mul ℝ ℂ I) (fun _ => -.id ℝ ℂ) (fun _ => 0) ∧ ∀ ζ ∈ interior (K j.1),
          Y (p j.1 j.2 ζ).1 (p j.1 j.2 ζ).2 = k ζ (f j ζ) := by
    obtain ⟨K', hK'⟩ := hC _ ((hφ j.1).1 j.2).1 _ _ ((hφ j.1).1 j.2).2 ({μ} ×ˢ K j.1)
      (isCompact_singleton.prod (hKc j.1)) (by
        rintro ⟨_, ζ⟩ ⟨rfl, hζ⟩
        have h1 := (hKO _ hζ).1
        exact ⟨⟨hμ.1.le, hμ.2⟩, h1.2, hφ1 h1.1 j.2, (hs h1.1 j.2).2⟩)
    obtain ⟨k, k', hk, hk2⟩ := hK' hμ.1 hS (fun ζ hζ => by
      have h1 := hKO _ hζ.2
      exact ⟨h1.2 j.2, hσ ζ h1.1.2 _ (hs h1.1.1 j.2).1 (hs h1.1.1 j.2).2 (h1.2 j.2)⟩)
    have h1 : {ζ | (μ, ζ) ∈ ({μ} : Set ℝ) ×ˢ K j.1} = K j.1 := by
      ext
      simp
    rw [h1] at hk hk2
    refine ⟨K', k, k', hk, fun ζ hζ => ?_⟩
    obtain ⟨_, -, -, -, hk3, -⟩ := hk2 ζ hζ
    have h2 := (hKO _ (interior_subset hζ)).1
    have h3 := F.mfderiv_pageMap_snd hε hF' ((hφ j.1).1 j.2).1
      (mem_points_of_onePoint (hφ1 h2.1 j.2)).1 h2.2 (hs h2.1 j.2).2 (f j ζ)
    obtain ⟨w, hw⟩ := surjective_tangentVector (he := he) (p := p j.1 j.2 ζ)
      (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun y : ℂ × ℂ =>
        F.pageMap (narrowPoint ε μ (y.1, (φ j.1 j.2).symm y.2))) (ζ, _) ((0 : ℂ), f j ζ))
    rw [(hk3 (f j ζ)).2 w hw.symm]
    exact hY1 ζ h2.2 _ ((hφ j.1).1 j.2).1 _ _ ((hφ j.1).1 j.2).2 (hφ1 h2.1 j.2) (hs h2.1 j.2).2 w
      (h3.trans hw.symm)
  choose K' k k' hk hkY using hk
  have hinj {i : Fin n} {ζ ζ' : ℂ} (hζ : ζ ∈ K i) (hζ' : ζ' ∈ N) {s' : S} (hs' : s' ≠ c.symm 0)
      (j : Fin g) (hpp : p i j ζ = F.pageMap (narrowPoint ε μ (ζ', s'))) :
      ζ = ζ' ∧ s i j ζ = s' := by
    have h1 := (hKO i hζ).1
    exact Prod.ext_iff.1 (F.pageMap_narrowPoint_inj (x := (ζ, _)) (y := (ζ', _)) hε
      ⟨h1.2, (hs h1.1 j).2⟩ hμ.1 ⟨hζ', hs'⟩ hpp)
  let ψ (j : Fin n × Fin g) (t : ℝ) (y : M) : ℝ :=
    if h : (t, y) ∈ p j.1 j.2 '' interior (K j.1) then r j.1 h.choose else 0
  have hψ (j : Fin n × Fin g) (ζ : ℂ) (hζ : ζ ∈ interior (K j.1)) :
      ψ j (p j.1 j.2 ζ).1 (p j.1 j.2 ζ).2 = r j.1 ζ := by
    have h1 : ((p j.1 j.2 ζ).1, (p j.1 j.2 ζ).2) ∈ p j.1 j.2 '' interior (K j.1) := ⟨ζ, hζ, rfl⟩
    have h2 := (hKO _ (interior_subset hζ)).1
    exact (dif_pos h1).trans (congrArg (r j.1) (hinj (interior_subset h1.choose_spec.1) h2.2
      (hs h2.1 j.2).2 j.2 h1.choose_spec.2).1)
  have hψ1 (t : ℝ) (y : M) (hy : Y t y ≠ 0) : ∑ᶠ j, ψ j t y = 1 := by
    obtain ⟨ζ, hζ, hXζ, s', hs', hsc, hty⟩ := hY2 t y hy
    have hζA : ζ ∈ A := subset_tsupport _ hXζ
    rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, ← hχ1 ζ hζA]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hrχ i ζ hζA]
    by_cases hi : ζ ∈ interior (K i)
    · obtain ⟨-, -, h1, -, h2⟩ := (hφ i).2 ζ (hKO i (interior_subset hi)).1.1
      obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 (h2 ▸ hs')
      have h3 : p i j ζ = (t, y) :=
        (congrArg (fun s => F.pageMap (narrowPoint ε μ (ζ, s))) hj).trans hty
      refine (Finset.sum_eq_single j (fun j' _ hj' => dif_neg ?_) (by simp)).trans
        ((congrArg (fun p : ℝ × M => ψ (i, j) p.1 p.2) h3).symm.trans (hψ (i, j) ζ hi))
      rintro ⟨ζ', hζ', h4⟩
      obtain ⟨rfl, h5⟩ := hinj (interior_subset hζ') hζ hsc j' (h4.trans hty.symm)
      exact hj' (Multiset.inj_on_of_nodup_map (h2 ▸ h1) _ (Finset.mem_univ _) _
        (Finset.mem_univ _) (h5.trans hj.symm))
    · rw [image_eq_zero_of_notMem_tsupport fun h => hi ((hr i).tsupport_subset h)]
      refine Finset.sum_eq_zero fun j _ => dif_neg ?_
      rintro ⟨ζ', hζ', h4⟩
      exact hi ((hinj (interior_subset hζ') hζ hsc j (h4.trans hty.symm)).1 ▸ hζ')
  have hf (j : Fin n × Fin g) : ContDiffOn ℝ ∞ (f j) (interior (K j.1)) := by
    have h1 : ContDiff ℝ ∞ fun ζ : ℂ => (ζ.re, ζ.im) := equivRealProdCLM.contDiff
    have h2 {ζ : ℂ} (hζ : ζ ∈ interior (K j.1)) := (hKO _ (interior_subset hζ)).1
    have h3 {ζ : ℂ} (hζ : ζ ∈ interior (K j.1)) : (ζ.re, ζ.im) ∈ openStrip :=
      ⟨hNs (h2 hζ).2, mem_univ _⟩
    refine ContDiffOn.clm_apply ((contDiffOn_pointVelocity h ((hφ j.1).1 j.2).1
      ((hφ j.1).1 j.2).2).comp (h1.contDiffOn.prodMk ((contDiffOn_rep h hξ
        (StripDisc.contMDiffOn_stripForm hhol.1)).comp h1.contDiffOn fun ζ hζ => h3 hζ))
          fun ζ hζ => ?_) (hX.comp h1).contDiffOn
    have h4 := openStrip_subset_strip (h3 hζ)
    refine ⟨h.rep_mem_source hξ h4, ?_⟩
    rw [mem_preimage, ← hξ.2 _ h4]
    exact hφ1 (h2 hζ).1 j.2
  have hfA (j : Fin n × Fin g) : tsupport (fun ζ => r j.1 ζ • f j ζ) ⊆ interior (K j.1) ∩ A := by
    refine subset_inter ((tsupport_smul_subset_left _ _).trans (hr j.1).tsupport_subset)
      (closure_minimal (fun ζ hζ => subset_tsupport _ fun h0 => hζ ?_) hA.isClosed)
    change r j.1 ζ • pointVelocity _ _ _ _ _ (X (ζ.re, ζ.im)) = 0
    rw [h0, map_zero, smul_zero]
  obtain ⟨η, w, h1, h2, h3, h4, -, h6, h7⟩ := exists_normalField_of_charts
    (contMDiff_direction he τ hS.contMDiff_field hS.field_ne_zero) hS.contMDiff
    (fun _ => isOpen_interior) hk (fun j ζ hζ => by
      have h1 := hKO _ (interior_subset hζ)
      exact (hσ ζ h1.1.2 _ (hs h1.1.1 j.2).1 (hs h1.1.1 j.2).2 (h1.2 j.2)).1) (fun j => hr j.1) hψ
    (fun j t y _ h => dif_neg h) (fun t y _ => hψ1 t y) hf hkY
  refine ⟨η, w, h1, h3, h2, fun t y h0 => (h4 t y h0).2, fun t y h0 hty => ⟨?_, ?_⟩,
    fun Ω' hΩ' => h7 Ω' fun z hz hzj => hΩ' z hz ?_, ?_⟩
  · refine (h4 t y h0).1.trans (by_contra fun hy => ?_)
    obtain ⟨ζ, -, hXζ, s', hs', -, h5⟩ := hY2 t y hy
    exact hty ζ (subset_tsupport _ hXζ) s' hs' h5
  · refine h6 t y h0 fun j => ?_
    rintro ⟨ζ, hζ, h5⟩
    exact hty ζ (hfA j hζ).2 _ (hs (hKO _ (interior_subset (hfA j hζ).1)).1.1 j.2).1 h5
  · obtain ⟨j, ζ, hζ, h5⟩ := hzj
    exact ⟨ζ, (hfA j hζ).2, _, (hs (hKO _ (interior_subset (hfA j hζ).1)).1.1 j.2).1, h5⟩
  · intro ζ hζ φ' hφ' c' r' hc' hq' s' G hs' hG w' hw'
    exact (h4 _ _ (hσ ζ hζ _ (mem_points_of_onePoint hq').2 hs' hG).1).1.trans
      (hY1 ζ hζ φ' hφ' c' r' hc' hq' hs' w' hw')

end SeibergWitten.HeegaardPlug
