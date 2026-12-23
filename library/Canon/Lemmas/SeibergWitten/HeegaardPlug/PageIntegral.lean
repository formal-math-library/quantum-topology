/-
Integrals over the surface of a holomorphic disc between the pages of a plug.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.PointVelocity
import Canon.Lemmas.FloerAnalysis.GenericCurves.Sheets
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NarrowPage
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UprightSurface
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveArea
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveChart
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting

/-!
# Integrals over the pages

The surface of a holomorphic disc in a symmetric product consists of the points of its tuples. Over
a compact part of the strip on which these points are different, an integral over the surface is an
integral over the strip.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.exists_curveIntegral_le`: an upper bound.
* `SeibergWitten.HeegaardPlug.PlugField.exists_curveIntegral_eq`: the integral over the pages.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer
open Manifold MeasureTheory Metric FurtherProofs.MonopoleKnot Set SeibergWitten.DiscSurface
open SeibergWitten.LargeField SeibergWitten.VortexSurface SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open HeegaardFloer.CurveFamily (IsCurveFamily)
open scoped ComplexConjugate ContDiff ENNReal Manifold Matrix Quaternion RealInnerProductSpace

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

/-- The area of the parallelogram of a quaternion and its product with a unit imaginary one. -/
private theorem area_imQ_mul {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) {h : ℍ[ℝ]} (hh : h ≠ 0) :
    √(‖h‖ ^ 2 * ‖imQ v * h‖ ^ 2 - ⟪h, imQ v * h⟫ ^ 2) = ‖h‖ ^ 2 ∧
      LinearIndependent ℝ ![h, imQ v * h] := by
  have h1 : ⟪h, imQ v * h⟫ = 0 := by
    have h2 := inner_imQ_mul v h h
    rw [real_inner_comm] at h2
    linarith
  have h2 : ‖imQ v * h‖ = ‖h‖ := by rw [norm_mul, LargeField.norm_imQ hv, one_mul]
  refine ⟨?_, linearIndependent_of_ne_zero_of_inner_eq_zero (fun i => ?_) fun i j hij => ?_⟩
  · rw [h1, h2, zero_pow two_ne_zero, sub_zero, ← pow_two, Real.sqrt_sq (sq_nonneg _)]
  · fin_cases i
    · exact hh
    · exact norm_pos_iff.1 (h2.symm ▸ norm_pos_iff.2 hh)
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h1
    · exact (real_inner_comm _ _).trans h1
    · exact (hij rfl).elim

/-- **The sheets of the surface** of a disc over a compact part of the strip. -/
private theorem PlugField.exists_pageSheets (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hca : ∀ i, c.symm 0 ∉ range (a i) ∪ range (b i))
    (hz : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ)
    {D : Set ℝ} {A A' : Set ℂ} (hD : IsCompact D) (hA : IsCompact A) (hAA : A ⊆ interior A')
    (hDA : ∀ μ ∈ D, μ ∈ Icc 0 (ε / 2) ∧ ∀ ζ ∈ A',
      ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε))
    (hAq : ∀ ζ ∈ A', ζ ∈ verticalStrip 0 1 ∧ (points (stripForm u (ζ.re, ζ.im))).Nodup ∧
      c.symm 0 ∉ points (stripForm u (ζ.re, ζ.im))) :
    ∃ (n : ℕ) (U K : Fin n → Set ℂ) (φ : Fin n → Fin g → OpenPartialHomeomorph S ℂ)
      (c' : Fin n → Fin g → ℂ) (r : Fin n → Fin g → ℝ) (K' : ℝ),
      (∀ i, IsOpen (U i) ∧ IsCompact (K i) ∧ K i ∩ A ⊆ U i) ∧ A ⊆ ⋃ i, K i ∧
      (∀ f : ℂ → ℝ, (∀ ζ, 0 ≤ f ζ) → IntegrableOn f (verticalStrip 0 1) →
        ∑ i, ∫ ζ in K i, f ζ ≤ ∫ ζ in verticalStrip 0 1, f ζ) ∧
      let s (x : Fin n × Fin g) (ζ : ℂ) : S := (φ x.1 x.2).symm (c' x.1 x.2 +
        coordinate (φ x.1 x.2) (c' x.1 x.2) (r x.1 x.2) (stripForm u (ζ.re, ζ.im)))
      (∀ i, (∀ j, φ i j ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S ∧
          closedBall (c' i j) (r i j) ⊆ (φ i j).target) ∧ ∀ ζ ∈ K i, ζ ∈ verticalStrip 0 1 ∧
        (∀ j, stripForm u (ζ.re, ζ.im) ∈ onePoint (φ i j) (c' i j) (r i j) g) ∧
          (points (stripForm u (ζ.re, ζ.im))).Nodup ∧
          points (stripForm u (ζ.re, ζ.im)) = Finset.univ.val.map fun j => s (i, j) ζ) ∧
      ∀ {μ : ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
        {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
        {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, μ ∈ D → 0 < μ →
        IsCurveSetting he τ v Ω σ P B d foot R' →
        (∀ ζ ∈ A', ∀ s ∈ points (stripForm u (ζ.re, ζ.im)),
          let p := F.pageMap (narrowPoint ε μ (ζ, s))
          p ∈ interior Ω ∧ σ p.1 p.2 = 0 ∧
            ∀ᶠ x in 𝓝 p, v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2) →
        let G (x : Fin n × Fin g) (ζ : ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (ζ, s x ζ))
        (∀ x y, ∀ ζ ∈ U x.1, ∀ ζ' ∈ U y.1, G x ζ = G y ζ' → ζ = ζ' ∧ s x ζ = s y ζ') ∧
        ∃ H : Fin n × Fin g → ℂ → ℍ[ℝ], ∀ x,
          ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (G x) (U x.1) ∧ ∀ ζ ∈ U x.1,
            let w := imQ (v (G x ζ).1 (G x ζ).2) * H x ζ
            (G x ζ ∈ interior Ω ∧ σ (G x ζ).1 (G x ζ).2 = 0) ∧ ‖H x ζ‖ ≤ K' ∧
            (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (G x) ζ (1 : ℂ) =
                tangentVector e (G x ζ) (H x ζ) ∧
              mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (G x) ζ I = tangentVector e (G x ζ) w ∧
              LinearIndependent ℝ ![H x ζ, w]) ∧
            √(‖H x ζ‖ ^ 2 * ‖w‖ ^ 2 - ⟪H x ζ, w⟫ ^ 2) = ‖H x ζ‖ ^ 2 := by
  have hq : ContinuousOn (fun ζ : ℂ => stripForm u (ζ.re, ζ.im)) (verticalStrip 0 1) :=
    fun ζ hζ => (contMDiffAt_stripForm hhol hζ).continuousAt.continuousWithinAt
  obtain ⟨n, U₁, K, χ, φ, c', r, hU₁, hAK, -, hint, hφ⟩ :=
    exists_sheets hq hA fun ζ hζ => hAq ζ (interior_subset (hAA hζ))
  have h1 (i : Fin n) : ∃ Q, IsCompact Q ∧ K i ∩ A ⊆ interior Q ∧ Q ⊆ U₁ i ∩ interior A' :=
    exists_compact_between ((hU₁ i).2.1.inter hA) ((hU₁ i).1.inter isOpen_interior)
      (inter_subset_inter (hU₁ i).2.2.1 hAA)
  choose Q hQ hKQ hQU using h1
  have hQA {i : Fin n} {ζ : ℂ} (hζ : ζ ∈ Q i) : ζ ∈ A' := interior_subset (hQU i hζ).2
  have hQp {i : Fin n} {ζ : ℂ} (hζ : ζ ∈ Q i) (j : Fin g) :
      (φ i j).symm (c' i j + coordinate (φ i j) (c' i j) (r i j) (stripForm u (ζ.re, ζ.im))) ∈
        points (stripForm u (ζ.re, ζ.im)) :=
    (symm_add_coordinate_mem (((hφ i).2 ζ (hQU i hζ).1).2.2.2.1 j)).2
  obtain ⟨_, h2⟩ := F.exists_uprightChart hε hF ha hb hu h hhol hξ hca hz
  have h3 (i : Fin n) (j : Fin g) := h2 (φ i j) ((hφ i).1 j).1 (c' i j) (r i j) ((hφ i).1 j).2
    (D ×ˢ Q i) (hD.prod (hQ i)) fun y hy => ⟨(hDA _ hy.1).1, (hDA _ hy.1).2 _ (hQA hy.2),
      ((hφ i).2 _ (hQU i hy.2).1).2.2.2.1 j, fun h => (hAq _ (hQA hy.2)).2.2 (h ▸ hQp hy.2 j)⟩
  choose K' hK' using h3
  refine ⟨n, fun i => interior (Q i), K, φ, c', r, ∑ i, ∑ j, |K' i j|,
    fun i => ⟨isOpen_interior, (hU₁ i).2.1, hKQ i⟩, hAK, hint, ?_⟩
  intro s
  refine ⟨fun i => ⟨(hφ i).1, fun ζ hζ => ?_⟩,
    fun {μ e he v τ Ω σ P B d foot R'} hμ hμ0 hS hΩ => ?_⟩
  · obtain ⟨h4, -, h5, h6, h7⟩ := (hφ i).2 ζ ((hU₁ i).2.2.1 hζ)
    exact ⟨h4, h6, h5, h7⟩
  intro G
  have h4 (x : Fin n × Fin g) (ζ : ℂ) (hζ : ζ ∈ interior (Q x.1)) : ∃ H : ℍ[ℝ], H ≠ 0 ∧
      ‖H‖ ≤ ∑ i, ∑ j, |K' i j| ∧
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (G x) ζ (1 : ℂ) = tangentVector e (G x ζ) H ∧
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (G x) ζ I =
        tangentVector e (G x ζ) (imQ (v (G x ζ).1 (G x ζ).2) * H) := by
    obtain ⟨k, k', -, h5⟩ := hK' x.1 x.2 hμ0 hS fun ζ hζ => hΩ ζ (hQA hζ.2) _ (hQp hζ.2 x.2)
    have h6 : {ζ | (μ, ζ) ∈ D ×ˢ Q x.1} = Q x.1 := by
      ext ζ
      simp [hμ]
    obtain ⟨H, hH, hHK, hd, -⟩ := h5 ζ (by rwa [h6])
    refine ⟨H, fun h0 => ?_, hHK.trans ?_, (hd 1).trans ?_, (hd I).trans ?_⟩
    · rw [h0, norm_zero, mul_zero] at hH
      exact hH.not_gt one_pos
    · exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |K' x.1 j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ x.2)).trans (Finset.single_le_sum
          (f := fun i => ∑ j, |K' i j|) (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
            (Finset.mem_univ x.1)))
    · rw [one_re, one_im, one_smul, zero_smul, add_zero]
    · rw [I_re, I_im, one_smul, zero_smul, zero_add]
  choose! H hH using h4
  have h6 (x : Fin n × Fin g) {ζ : ℂ} (hζ : ζ ∈ interior (Q x.1)) :
      ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε) ∧ s x ζ ≠ c.symm 0 :=
    have h5 := interior_subset hζ
    ⟨(hDA μ hμ).2 ζ (hQA h5), fun h => (hAq _ (hQA h5)).2.2 (h ▸ hQp h5 x.2)⟩
  refine ⟨fun x y ζ hζ ζ' hζ' h => Prod.ext_iff.1 (F.pageMap_narrowPoint_inj hε (h6 x hζ) hμ0
    (h6 y hζ') h), H, fun x => ⟨fun ζ hζ => ?_, fun ζ hζ => ?_⟩⟩
  · have h8 := isSheetChart_of_onePoint hhol ((hφ x.1).1 x.2).1 ((hφ x.1).1 x.2).2
    have h9 := (hφ x.1).2 ζ (hQU x.1 (interior_subset hζ)).1
    have h10 := ContMDiffAt.comp ζ (h8.contMDiffOn.contMDiffAt (h8.isOpen.mem_nhds (x := (ζ, 0))
      ⟨h9.1, h9.2.2.2.1 x.2, by
        simpa using (symm_add_coordinate_mem (h9.2.2.2.1 x.2)).1⟩))
      (contDiff_prodMk_left (𝕜 := ℝ) (0 : ℂ)).contMDiff.contMDiffAt
    simp only [Function.comp_def, add_zero] at h10
    exact (ContMDiffAt.comp ζ (F.contMDiffAt_pageMap_narrowPoint hε (h6 x hζ)
      fun x hx hx' => (hF x hx hx').1) h10).contMDiffWithinAt
  · obtain ⟨h7, h8, h9, h10⟩ := hH x ζ hζ
    have h5 := hΩ ζ (hQA (interior_subset hζ)) _ (hQp (interior_subset hζ) x.2)
    have h11 := area_imQ_mul (hS.dotProduct_self (G x ζ).1 (G x ζ).2) h7
    exact ⟨⟨h5.1, h5.2.1⟩, h8, ⟨h9, h10, h11.2⟩, h11.1⟩

/-- **Integrals over the pages** of the surface of a disc are bounded by integrals over the disc. -/
theorem PlugField.exists_curveIntegral_le (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hca : ∀ i, c.symm 0 ∉ range (a i) ∪ range (b i))
    (hz : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ)
    {D : Set ℝ} {A A' : Set ℂ} (hD : IsCompact D) (hA : IsCompact A) (hAA : A ⊆ interior A')
    (hDA : ∀ μ ∈ D, μ ∈ Icc 0 (ε / 2) ∧ ∀ ζ ∈ A',
      ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε))
    (hAq : ∀ ζ ∈ A', ζ ∈ verticalStrip 0 1 ∧ (points (stripForm u (ζ.re, ζ.im))).Nodup ∧
      c.symm 0 ∉ points (stripForm u (ζ.re, ζ.im))) :
    ∃ K' : ℝ, ∀ {μ : ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
      {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
      {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, μ ∈ D → 0 < μ →
      IsCurveSetting he τ v Ω σ P B d foot R' →
      (∀ ζ ∈ A', ∀ s ∈ points (stripForm u (ζ.re, ζ.im)),
        let p := F.pageMap (narrowPoint ε μ (ζ, s))
        p ∈ interior Ω ∧ σ p.1 p.2 = 0 ∧
          ∀ᶠ x in 𝓝 p, v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2) →
      ∀ {J : Type} [Fintype J] {U K : J → Set ℂ} {F' : J → ℂ → ℝ × M} {h h' : J → ℂ → ℍ[ℝ]}
        {φ₀ : ℝ → M → ℝ} {f : ℂ → ℝ}, (∀ j, IsOpen (U j) ∧ IsCompact (K j) ∧ K j ⊆ U j ∧
          ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (F' j) (U j) ∧ InjOn (F' j) (U j) ∧
          ∀ z ∈ U j, F' j z ∈ interior Ω ∧ σ (F' j z).1 (F' j z).2 = 0 ∧
            mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F' j) z (1 : ℂ) =
              tangentVector e (F' j z) (h j z) ∧
            mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F' j) z I = tangentVector e (F' j z) (h' j z) ∧
            LinearIndependent ℝ ![h j z, h' j z]) →
        (∀ t y, 0 ≤ φ₀ t y) → (Continuous fun p : ℝ × M => φ₀ p.1 p.2) →
        (∀ t y, σ t y = 0 → φ₀ t y ≠ 0 → (∃ j, (t, y) ∈ F' j '' K j) ∨ ∃ ζ ∈ A,
          ∃ s ∈ points (stripForm u (ζ.re, ζ.im)), F.pageMap (narrowPoint ε μ (ζ, s)) = (t, y)) →
        (∀ ζ, 0 ≤ f ζ) → IntegrableOn f (verticalStrip 0 1) →
        (∀ ζ ∈ A, ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c' : ℂ) (r : ℝ),
          closedBall c' r ⊆ φ.target → stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g →
          let p (ζ : ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ
            (ζ, φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))))
          ∀ h : ℍ[ℝ], ‖h‖ ≤ K' → mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ (1 : ℂ) =
            tangentVector e (p ζ) h → φ₀ (p ζ).1 (p ζ).2 * ‖h‖ ^ 2 ≤ f ζ) →
        curveIntegral e σ foot φ₀ ≤ g * (∫ ζ in verticalStrip 0 1, f ζ) +
          ∑ j, ∫ z in K j, φ₀ (F' j z).1 (F' j z).2 *
            √(‖h j z‖ ^ 2 * ‖h' j z‖ ^ 2 - ⟪h j z, h' j z⟫ ^ 2) := by
  obtain ⟨n, U₁, K₁, φ, c', r, K', hU, hAK, hint, hφ, hK'⟩ :=
    F.exists_pageSheets hε hF ha hb hu h hhol hξ hca hz hD hA hAA hDA hAq
  refine ⟨K', fun {μ e he v τ Ω σ P B d foot R'} hμ hμ0 hS hΩ {J _ U K F' h h' φ₀ f}
    hF' hφ₀ hφ₀c hcov hf hfi hfφ => ?_⟩
  obtain ⟨hG, H, hH⟩ := hK' hμ hμ0 hS hΩ
  set G : Fin n × Fin g → ℂ → ℝ × M := fun x ζ => F.pageMap (narrowPoint ε μ
    (ζ, (φ x.1 x.2).symm (c' x.1 x.2 + coordinate (φ x.1 x.2) (c' x.1 x.2) (r x.1 x.2)
      (stripForm u (ζ.re, ζ.im)))))
  refine (curveIntegral_le_sum (he := he) hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le
    (ι := J ⊕ (Fin n × Fin g)) (U := Sum.elim U fun x => U₁ x.1)
    (K := Sum.elim K fun x => K₁ x.1 ∩ A) (F := Sum.elim F' G) (h := Sum.elim h H)
    (h' := Sum.elim h' fun x ζ => imQ (v (G x ζ).1 (G x ζ).2) * H x ζ)
    (Sum.forall.2 ⟨fun j => (hF' j).1, fun x => (hU x.1).1⟩)
    (Sum.forall.2 ⟨fun j => (hF' j).2.1, fun x => (hU x.1).2.1.inter hA⟩)
    (Sum.forall.2 ⟨fun j => (hF' j).2.2.1, fun x => (hU x.1).2.2⟩)
    (Sum.forall.2 ⟨fun j => (hF' j).2.2.2.1, fun x => (hH x).1⟩)
    (Sum.forall.2 ⟨fun j => (hF' j).2.2.2.2.1, fun x ζ hζ ζ' hζ' h => (hG x x ζ hζ ζ' hζ' h).1⟩)
    (Sum.forall.2 ⟨fun j z hz => ⟨((hF' j).2.2.2.2.2 z hz).1, ((hF' j).2.2.2.2.2 z hz).2.1⟩,
      fun x ζ hζ => ((hH x).2 ζ hζ).1⟩)
    (Sum.forall.2 ⟨fun j z hz => ((hF' j).2.2.2.2.2 z hz).2.2, fun x ζ hζ =>
      ((hH x).2 ζ hζ).2.2.1⟩)
    hφ₀ hφ₀c fun t y h8 h9 => ?_).trans ?_
  · obtain ⟨j, hj⟩ | ⟨ζ, hζ, s, hs, hsy⟩ := hcov t y h8 h9
    · exact ⟨.inl j, hj⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hAK hζ)
      rw [((hφ i).2 ζ hi).2.2.2] at hs
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hs
      exact ⟨.inr (i, j), ζ, ⟨hi, hζ⟩, hsy⟩
  · rw [Fintype.sum_sum_type, add_comm]
    refine add_le_add ?_ le_rfl
    calc _ ≤ ∑ x : Fin n × Fin g, ∫ ζ in K₁ x.1, f ζ := Finset.sum_le_sum fun x _ => ?_
      _ = g * ∑ i, ∫ ζ in K₁ i, f ζ := by
        simp [Fintype.sum_prod_type, Finset.mul_sum]
      _ ≤ g * ∫ ζ in verticalStrip 0 1, f ζ :=
        mul_le_mul_of_nonneg_left (hint f hf hfi) g.cast_nonneg
    have h8 : IntegrableOn f (K₁ x.1) := hfi.mono_set fun ζ hζ => ((hφ x.1).2 ζ hζ).1
    refine (integral_mono_of_nonneg (.of_forall fun ζ => mul_nonneg (hφ₀ _ _) (Real.sqrt_nonneg _))
      (h8.mono_set inter_subset_left) ((ae_restrict_iff' ((hU x.1).2.1.inter
        hA).measurableSet).2 (.of_forall fun ζ hζ => ?_))).trans
      (setIntegral_mono_set h8 (.of_forall hf) inter_subset_left.eventuallyLE)
    obtain ⟨-, h10, h11, h12⟩ := (hH x).2 ζ ((hU x.1).2.2 hζ)
    refine (congrArg (φ₀ (G x ζ).1 (G x ζ).2 * ·) h12).trans_le ?_
    exact hfφ ζ hζ.2 (φ x.1 x.2) ((hφ x.1).1 x.2).1 _ _ ((hφ x.1).1 x.2).2
      (((hφ x.1).2 ζ hζ.1).2.1 x.2) _ h10 h11.1

/-- **Integrals over the pages** are integrals over the disc, of sums over the points of its
tuples. -/
theorem PlugField.exists_curveIntegral_eq (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hca : ∀ i, c.symm 0 ∉ range (a i) ∪ range (b i))
    (hz : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ)
    {A A' : Set ℂ} (hA : IsCompact A) (hAA : A ⊆ interior A') {μ : ℝ} (hμ : μ ∈ Ioc 0 (ε / 2))
    (hμA : ∀ ζ ∈ A', ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε))
    (hAq : ∀ ζ ∈ A', ζ ∈ verticalStrip 0 1 ∧ (points (stripForm u (ζ.re, ζ.im))).Nodup ∧
      c.symm 0 ∉ points (stripForm u (ζ.re, ζ.im)))
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
    {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
    {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hS : IsCurveSetting he τ v Ω σ P B d foot R')
    (hΩ : ∀ ζ ∈ A', ∀ s ∈ points (stripForm u (ζ.re, ζ.im)),
      let p := F.pageMap (narrowPoint ε μ (ζ, s))
      p ∈ interior Ω ∧ σ p.1 p.2 = 0 ∧
        ∀ᶠ x in 𝓝 p, v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2)
    {φ₀ : ℝ → M → ℝ} (hφ₀ : Continuous fun p : ℝ × M => φ₀ p.1 p.2)
    (hcov : ∀ t y, σ t y = 0 → φ₀ t y ≠ 0 → ∃ ζ ∈ A, ∃ s ∈ points (stripForm u (ζ.re, ζ.im)),
      F.pageMap (narrowPoint ε μ (ζ, s)) = (t, y)) :
    ∃ f : ℂ → ℝ, IntegrableOn f A ∧ curveIntegral e σ foot φ₀ = ∫ ζ in A, f ζ ∧ ∀ ζ ∈ A,
      ∃ (φ : Fin g → OpenPartialHomeomorph S ℂ) (c' : Fin g → ℂ) (r : Fin g → ℝ) (H : Fin g → ℍ[ℝ]),
        (∀ j, φ j ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S ∧ closedBall (c' j) (r j) ⊆ (φ j).target ∧
          stripForm u (ζ.re, ζ.im) ∈ onePoint (φ j) (c' j) (r j) g) ∧
        let s (j : Fin g) (ζ : ℂ) : S :=
          (φ j).symm (c' j + coordinate (φ j) (c' j) (r j) (stripForm u (ζ.re, ζ.im)))
        let p (j : Fin g) (ζ : ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (ζ, s j ζ))
        points (stripForm u (ζ.re, ζ.im)) = Finset.univ.val.map (s · ζ) ∧
        (∀ j, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (p j) ζ (1 : ℂ) =
          tangentVector e (p j ζ) (H j)) ∧
        f ζ = ∑ j, φ₀ (p j ζ).1 (p j ζ).2 * ‖H j‖ ^ 2 := by
  obtain ⟨n, U, K, φ, c', r, K', hU, hAK, -, hφ, hK'⟩ :=
    F.exists_pageSheets hε hF ha hb hu h hhol hξ hca hz (isCompact_singleton (x := μ)) hA hAA
      (fun _ hx => hx ▸ ⟨Ioc_subset_Icc_self hμ, hμA⟩) hAq
  obtain ⟨hG, H, hH⟩ := hK' rfl hμ.1 hS hΩ
  set s : Fin n × Fin g → ℂ → S := fun x ζ => (φ x.1 x.2).symm (c' x.1 x.2 +
    coordinate (φ x.1 x.2) (c' x.1 x.2) (r x.1 x.2) (stripForm u (ζ.re, ζ.im)))
  set G : Fin n × Fin g → ℂ → ℝ × M := fun x ζ => F.pageMap (narrowPoint ε μ (ζ, s x ζ))
  -- the places of each part that are in no earlier part
  let A₁ (i : Fin n) : Set ℂ := (K i ∩ A) \ ⋃ k ∈ Iio i, K k
  have hA₁ (i : Fin n) : MeasurableSet (A₁ i) := ((hU i).2.1.inter hA).measurableSet.diff
    (.biUnion (to_countable _) fun k _ => (hU k).2.1.measurableSet)
  have hA₁A {i : Fin n} {ζ : ℂ} (hζ : ζ ∈ A₁ i) : ζ ∈ K i ∩ A := hζ.1
  have hd (i k : Fin n) (ζ : ℂ) (hi : ζ ∈ A₁ i) (hk : ζ ∈ A₁ k) : i = k := by
    by_contra hik
    obtain h1 | h1 := lt_or_gt_of_ne hik
    · exact hk.2 (mem_biUnion h1 hi.1.1)
    · exact hi.2 (mem_biUnion h1 hk.1.1)
  have hc (ζ : ℂ) (hζ : ζ ∈ A) : ∃ i, ζ ∈ A₁ i := by
    classical
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hAK hζ)
    obtain ⟨k, hk, hk'⟩ := Finset.exists_min_image {k | ζ ∈ K k} id ⟨i, by simpa using hi⟩
    refine ⟨k, ⟨(Finset.mem_filter.1 hk).2, hζ⟩, fun h1 => ?_⟩
    obtain ⟨l, h2, h3⟩ := mem_iUnion₂.1 h1
    exact (hk' l (Finset.mem_filter.2 ⟨Finset.mem_univ l, h3⟩)).not_gt h2
  have hAG : Pairwise fun x y : Fin n × Fin g => Disjoint (G x '' A₁ x.1) (G y '' A₁ y.1) := by
    refine fun x y hxy => disjoint_left.2 ?_
    rintro _ ⟨ζ, hζ, rfl⟩ ⟨ζ', hζ', h1⟩
    obtain ⟨rfl, h2⟩ := hG y x ζ' ((hU y.1).2.2 (hA₁A hζ')) ζ ((hU x.1).2.2 (hA₁A hζ)) h1
    obtain ⟨i, j⟩ := x
    obtain ⟨i', k⟩ := y
    obtain rfl : i = i' := hd i i' ζ' hζ hζ'
    obtain ⟨-, -, h3, h4⟩ := (hφ i).2 ζ' (hA₁A hζ).1
    rw [h4] at h3
    exact hxy (congrArg (Prod.mk i) (Multiset.inj_on_of_nodup_map h3 j (Finset.mem_univ j) k
      (Finset.mem_univ k) h2.symm))
  have hAσ (t : ℝ) (y : M) (h0 : σ t y = 0) (hy : φ₀ t y ≠ 0) : ∃ x, (t, y) ∈ G x '' A₁ x.1 := by
    obtain ⟨ζ, hζ, s', hs, hsy⟩ := hcov t y h0 hy
    obtain ⟨i, hi⟩ := hc ζ hζ
    rw [((hφ i).2 ζ (hA₁A hi).1).2.2.2] at hs
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hs
    exact ⟨(i, j), ζ, hi, hsy⟩
  obtain ⟨h1, h2⟩ := curveIntegral_eq_sum_integral (he := he) hS.contMDiff_field hS.field_ne_zero
    hS.contMDiff hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le
    (U := fun x : Fin n × Fin g => U x.1) (K := fun x => K x.1 ∩ A) (F := G) (h := H)
    (h' := fun x ζ => imQ (v (G x ζ).1 (G x ζ).2) * H x ζ) (fun x => (hU x.1).1)
    (fun x => (hU x.1).2.1.inter hA) (fun x => (hU x.1).2.2) (fun x => (hH x).1)
    (fun x ζ hζ ζ' hζ' h => (hG x x ζ hζ ζ' hζ' h).1) (fun x ζ hζ => ((hH x).2 ζ hζ).1)
    (fun x ζ hζ => ((hH x).2 ζ hζ).2.2.1) hφ₀ (A := fun x => A₁ x.1) (fun x => hA₁ x.1)
    (fun x => sdiff_subset) hAG hAσ
  let f (x : Fin n × Fin g) (ζ : ℂ) : ℝ := φ₀ (G x ζ).1 (G x ζ).2 * ‖H x ζ‖ ^ 2
  have h3 (x : Fin n × Fin g) : IntegrableOn (f x) (A₁ x.1) := (h1 x).congr_fun
    (fun ζ hζ => congrArg (φ₀ (G x ζ).1 (G x ζ).2 * ·)
      ((hH x).2 ζ ((hU x.1).2.2 (hA₁A hζ))).2.2.2) (hA₁ x.1)
  have h4 (x : Fin n × Fin g) : IntegrableOn ((A₁ x.1).indicator (f x)) A :=
    ((integrable_indicator_iff (hA₁ x.1)).2 (h3 x)).integrableOn
  refine ⟨fun ζ => ∑ x : Fin n × Fin g, (A₁ x.1).indicator (f x) ζ,
    integrable_finsetSum _ fun x _ => h4 x, ?_, fun ζ hζ => ?_⟩
  · rw [h2, integral_finsetSum _ fun x _ => h4 x]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [setIntegral_indicator (hA₁ x.1), inter_eq_right.2 fun ζ hζ => (hA₁A hζ).2]
    exact setIntegral_congr_fun (hA₁ x.1) fun ζ hζ => congrArg (φ₀ (G x ζ).1 (G x ζ).2 * ·)
      ((hH x).2 ζ ((hU x.1).2.2 (hA₁A hζ))).2.2.2
  · obtain ⟨i, hi⟩ := hc ζ hζ
    obtain ⟨-, h5, -, h6⟩ := (hφ i).2 ζ (hA₁A hi).1
    refine ⟨φ i, c' i, r i, fun j => H (i, j) ζ, fun j => ⟨((hφ i).1 j).1, ((hφ i).1 j).2, h5 j⟩,
      h6, fun j => ((hH (i, j)).2 ζ ((hU i).2.2 (hA₁A hi))).2.2.1.1, ?_⟩
    refine (Fintype.sum_prod_type _).trans ((Finset.sum_eq_single i ?_ ?_).trans ?_)
    · exact fun k _ hk => Finset.sum_eq_zero fun j _ =>
        indicator_of_notMem (fun h => hk (hd k i ζ h hi)) _
    · simp
    · exact Finset.sum_congr rfl fun j _ => indicator_of_mem hi _

end SeibergWitten.HeegaardPlug
