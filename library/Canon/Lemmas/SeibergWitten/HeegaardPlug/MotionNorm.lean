/-
Lower bounds for the normal fields of the surface of a holomorphic disc over the pages.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.MotionEquation
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscOverPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TupleFormBound

/-!
# The norms of motions over the pages

Motions of the tuples of a holomorphic disc are normal fields of its surface. Their norm on the disc
is bounded by the norm along the surface, also near the places where points of the tuples come
together.

## Main results

* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_integral_norm_sq_le`: the norm of a motion.
* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_motion_points`: the points of the surface.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer MeasureTheory
open Metric SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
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
  {F : PlugField o ι a b c thin T L} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {f : Fin g ⊕ Fin g → ℂ → ℂ}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace S] in
/-- A motion of a tuple is the sum of the motions of its points. -/
private theorem sum_pointMotion_pointVelocity
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) {q : ℝ × ℝ} (hq : q ∈ strip)
    (hn : (points (stripForm u q)).Nodup) {φ : Fin g → OpenPartialHomeomorph S ℂ}
    {c' : Fin g → ℂ} {r : Fin g → ℝ}
    (hφ : ∀ j, φ j ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S ∧ closedBall (c' j) (r j) ⊆ (φ j).target ∧
      stripForm u q ∈ onePoint (φ j) (c' j) (r j) g)
    (hs : points (stripForm u q) = Finset.univ.val.map fun j =>
      (φ j).symm (c' j + coordinate (φ j) (c' j) (r j) (stripForm u q))) (X : Fin g → ℂ) :
    ∑ j, pointMotion Ψ u (φ j) (c' j) (r j) q
      (pointVelocity Φ (φ j) (c' j) (r j) (q, CR.rep ξ q) X) = X := by
  have hi : Function.Injective fun j => (φ j).symm (c' j +
      coordinate (φ j) (c' j) (r j) (stripForm u q)) := fun j k hjk =>
    Multiset.inj_on_of_nodup_map (hs ▸ hn) j (Finset.mem_univ j) k (Finset.mem_univ k) hjk
  refine eq_of_pointVelocity_eq h hξ hq hn fun s hsq => ?_
  rw [hs] at hsq
  obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hsq
  obtain ⟨hφk, hck, hqk⟩ := hφ k
  obtain ⟨t, h1, h2, h3, h4⟩ := exists_points_eq_cons_coordinate hqk rfl
  refine ⟨φ k, hφk, c' k, r k, hck, hqk, h2, h3, ?_⟩
  rw [map_sum, Finset.sum_eq_single k]
  · exact (pointVelocity_pointMotion h hξ hφk hck hq h1 h2 h3 h4 _).1
  · intro j _ hj
    rw [pointVelocity_pointMotion_eq h hξ (hφ j).1 (hφ j).2.1 hφk hck hq (hφ j).2.2 hqk,
      if_neg (hi.ne hj)]
  · simp

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- A motion of a tuple over the pages is bounded by the velocities of the surface at its points,
taken with its density. -/
private theorem IsDiscPlan.exists_norm_le_sum (hD : IsPlugDiagram a b c T)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f) :
    ∃ N : ℝ, ∀ {t x₁ r : ℝ} {E : Set ℂ}
      {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t},
      D.IsOverPages x₁ r E → ∀ ζ ∈ E, ∀ {φ : Fin g → OpenPartialHomeomorph S ℂ} {c' : Fin g → ℂ}
        {r : Fin g → ℝ} {h : Fin g → ℍ[ℝ]},
        (∀ j, φ j ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S ∧ closedBall (c' j) (r j) ⊆ (φ j).target ∧
          stripForm u (ζ.re, ζ.im) ∈ onePoint (φ j) (c' j) (r j) g) →
        let s (j : Fin g) (ζ : ℂ) : S :=
          (φ j).symm (c' j + coordinate (φ j) (c' j) (r j) (stripForm u (ζ.re, ζ.im)))
        let p (j : Fin g) (ζ : ℂ) : ℝ × M := F.pageMap (narrowPoint ε D.μ (ζ, s j ζ))
        points (stripForm u (ζ.re, ζ.im)) = Finset.univ.val.map (s · ζ) →
        (∀ j, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (p j) ζ (1 : ℂ) =
          tangentVector D.field.frame (p j ζ) (h j)) → ∀ X, ‖X‖ ≤ N * ∑ j, ‖h j‖ *
            ‖pageMotion F ε D.μ D.σ Φ u ξ (φ j) (c' j) (r j) ζ X‖ := by
  have hε := hP.mem_Ioc
  have hF := hP.isProductAt
  have hF' (x : S × ℝ) (hx : x ∈ F.page.source) (hx' : x.2 ∈ Ioo (1 + ε) (2 - ε)) := (hF x hx hx').1
  obtain ⟨N, hN⟩ := F.exists_norm_motion_le hD hε hF h hhol hξ
  refine ⟨N, fun {t x₁ r E D} hE ζ hζ {φ c' r' h₁} hφ => ?_⟩
  intro s p hs hh X
  have hS := D.isDiscSection.isCurveSetting
  have hζs := hE.mem_strip hε ζ hζ
  refine (congrArg norm (sum_pointMotion_pointVelocity h hξ (q := (ζ.re, ζ.im))
    ⟨⟨hζs.1.le, hζs.2.le⟩, mem_univ _⟩ (hE.nodup ζ hζ) hφ hs X)).ge.trans ?_
  rw [Finset.mul_sum]
  refine norm_sum_le_of_le _ fun j _ => ?_
  obtain ⟨hφj, hcj, hqj⟩ := hφ j
  obtain ⟨h1, h2, -⟩ := hE.mem_region ζ hζ _ (symm_add_coordinate_mem hqj).2
  have h3 := D.region_subset h2
  have h4 := (hE.isPageSection ζ (hE.mem_Ioo ζ hζ) _ (symm_add_coordinate_mem hqj).2 h1 h3).2
  have hσ : ∀ᶠ ζ' in 𝓝 ζ, D.σ (p j ζ').1 (p j ζ').2 = 0 := by
    filter_upwards [(eventually_page F hε hF' D.pos (hE.mem_Ioo ζ hζ) hφj hcj hqj isOpen_interior
      h1 h3).2] with ζ' h5
    exact (hE.isPageSection ζ' h5.1 _ h5.2.2.1 h5.2.2.2.1 h5.2.2.2.2).1
  set b := pointVelocity Φ (φ j) (c' j) (r' j) ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) X
  obtain ⟨w, hw⟩ := surjective_tangentVector (he := D.field.isFrame) (p := p j ζ)
    (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun y : ℂ × ℂ => F.pageMap (narrowPoint ε D.μ (y.1, (φ j).symm y.2)))
      (ζ, c' j + coordinate (φ j) (c' j) (r' j) (stripForm u (ζ.re, ζ.im))) ((0 : ℂ), b))
  have h5 := (hN hE.mem_Ioc hS ζ (hE.mem_Ioo ζ hζ) (φ j) hφj (c' j) (r' j) hcj hqj h1 h3 hσ h4
    (h₁ j) (hh j)).1 b w hw.symm
  have h6 := derivMap_eq_pageMotion_chart (ξ := ξ) (Φ := Φ) (X := X) F hε hF'
    hS.isNormalSection.contMDiff (hE.mem_Ioo ζ hζ) hφj hqj h1 (.inl hw.symm)
  exact h5.trans_eq (congrArg (fun v => N * (‖h₁ j‖ * ‖v‖)) h6)

/-- **The norm of a motion** over the pages is bounded by that of a field along the surface which is
not shorter, also near the places where points of the tuples come together. -/
theorem IsDiscPlan.exists_integral_norm_sq_le (hD : IsPlugDiagram a b c T)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ {t x₁ r C : ℝ} {E : Set ℂ}
      {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t},
      D.IsOverPages x₁ r E → ∀ {π : ℝ × M → ℂ} {N₁ N₂ : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]},
      D.IsMotionMap Φ ξ E π N₁ N₂ → ∀ {Z : ℝ × ℝ → Fin g → ℂ} {φ : ℝ → M → ℍ[ℝ]}, Continuous Z →
        HasCompactSupport Z → (∀ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport Z → ζ ∈ E) →
        (Continuous fun p : ℝ × M => φ p.1 p.2) →
        (∀ t y, D.σ t y = 0 → φ t y ≠ 0 → ((π (t, y)).re, (π (t, y)).im) ∈ tsupport Z) →
        (∀ t y, D.σ t y = 0 →
          ‖N₁ (t, y) (Z ((π (t, y)).re, (π (t, y)).im))‖ ≤ C * ‖φ t y‖) →
        ∫ ζ : ℂ, ‖Z (ζ.re, ζ.im)‖ ^ 2 ≤
          N * C ^ 2 * curveIntegral D.field.frame D.σ D.foot fun t y => ‖φ t y‖ ^ 2 := by
  have hε := hP.mem_Ioc
  obtain ⟨N, hN⟩ := hP.exists_norm_le_sum hD h hhol hξ
  refine ⟨N ^ 2 * g, by positivity, fun {t x₁ r C E D} hE {π N₁ N₂} hm {Z φ} hZ hZc hZs hφ hφs
    hφZ => ?_⟩
  have hS := D.isDiscSection.isCurveSetting
  set A : Set ℂ := {ζ | (ζ.re, ζ.im) ∈ tsupport Z}
  have hA : IsCompact A := equivRealProdCLM.toHomeomorph.isCompact_preimage.2 hZc
  have hE' (ζ : ℂ) (hζ : ζ ∈ E) (s : S) (hs : s ∈ points (stripForm u (ζ.re, ζ.im))) :=
    have h1 := hE.mem_region ζ hζ s hs
    have h2 := D.region_subset h1.2.1
    And.intro h2 (hE.isPageSection ζ (hE.mem_Ioo ζ hζ) s hs h1.1 h2)
  obtain ⟨f₀, h1, h2, h3⟩ := F.exists_curveIntegral_eq hε hP.isProductAt hD.isCurveFamily_lower
    hD.isCurveFamily_upper hu h hhol hξ hD.notMem_curves hP.isCleanAt (A := A) (A' := E) hA
    (hE.isOpen.interior_eq.symm ▸ hZs) hE.mem_Ioc hE.mem_Ioo (fun ζ hζ => ⟨hE.mem_strip hε ζ hζ,
      hE.nodup ζ hζ, fun h => (hE.mem_region ζ hζ _ h).1 rfl⟩) hS hE'
    (φ₀ := fun t y => ‖φ t y‖ ^ 2) (hφ.norm.pow 2) fun t y h0 hy => by
      have h1 := hφs t y h0 fun h => hy (by rw [h, norm_zero, zero_pow two_ne_zero])
      obtain ⟨-, h2⟩ | ⟨h2, -⟩ := hm.exists_eq (t, y)
      · exact ⟨_, h1, h2⟩
      · exact absurd (hZs _ h1) h2
  have h4 (ζ : ℂ) (hζ : ζ ∈ A) : ‖Z (ζ.re, ζ.im)‖ ^ 2 ≤ N ^ 2 * g * C ^ 2 * f₀ ζ := by
    obtain ⟨φ', c', r', h', h4, h5, h6, h7⟩ := h3 ζ hζ
    have h8 := pow_le_pow_left₀ (norm_nonneg _) (hN hE ζ (hZs ζ hζ) h4 h5 h6 (Z (ζ.re, ζ.im))) 2
    refine h8.trans ?_
    rw [mul_pow, mul_assoc, mul_assoc, h7]
    refine mul_le_mul_of_nonneg_left (le_trans sq_sum_le_card_mul_sum_sq ?_) (sq_nonneg N)
    rw [Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left ?_ g.cast_nonneg
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨h9, h10, -⟩ := hm.eq_pageMotion ζ (hZs ζ hζ) (φ' j) (h4 j).1 (c' j) (r' j) (h4 j).2.1
      (h4 j).2.2
    have h11 := hφZ _ _ (hE' ζ (hZs ζ hζ) _ (symm_add_coordinate_mem (h4 j).2.2).2).2.1
    simp only [Prod.mk.eta] at h9 h11
    rw [h9, h10] at h11
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h11
      (norm_nonneg (h' j))) 2).trans_eq ?_
    ring
  have h5 : ∫ ζ : ℂ, ‖Z (ζ.re, ζ.im)‖ ^ 2 = ∫ ζ in A, ‖Z (ζ.re, ζ.im)‖ ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ => by
      rw [image_eq_zero_of_notMem_tsupport hζ, norm_zero, zero_pow two_ne_zero]).symm
  rw [h5, h2, ← integral_const_mul]
  exact setIntegral_mono_on (Continuous.continuousOn (by fun_prop) |>.integrableOn_compact hA)
    (h1.const_mul _) hA.measurableSet h4

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace S] in
/-- Over a closed part of the strip motions are bounded by the right sides with the same values. -/
theorem IsDiscPlan.exists_norm_motion_le_value
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {A : Set ℂ} (hA : IsClosed A) {x₁ : ℝ} (hx₁ : 0 < x₁) (hA' : ∀ ζ ∈ A, ζ.re ∈ Icc x₁ (1 - x₁) ∧
      (points (stripForm u (ζ.re, ζ.im))).Nodup ∧ c.symm 0 ∉ points (stripForm u (ζ.re, ζ.im))) :
    ∃ K' : ℝ, ∀ {t r : ℝ} {E : Set ℂ}
      {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t},
      D.IsOverPages x₁ r E → ∀ {π : ℝ × M → ℂ} {N₁ N₂ : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]},
      D.IsMotionMap Φ ξ E π N₁ N₂ → ∀ p, π p ∈ A → ∀ X, ‖N₁ p X‖ ≤ K' * ‖N₂ p X‖ := by
  obtain ⟨K', hK'⟩ := hP.exists_norm_tangent_le hA hx₁ hA'
  refine ⟨K', fun {t r E D} hE {π N₁ N₂} hm p hp X => ?_⟩
  have hε := hP.mem_Ioc
  obtain ⟨hπ, s, hs, hps⟩ | ⟨-, hN, hN'⟩ := hm.exists_eq p
  · obtain ⟨h4, h5, -⟩ := hE.mem_region _ hπ _ hs
    obtain ⟨φ, c', r', hφ, h0⟩ := exists_discs (hE.nodup _ hπ) (z₀ := c.symm 0)
      fun h => (hE.mem_region _ hπ _ h).1 rfl
    obtain ⟨-, -, hq, h0⟩ := h0.self_of_nhds
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 (h0 ▸ hs)
    obtain ⟨-, h1, h, -, h2, h3⟩ := hm.eq_pageMotion _ hπ _ (hφ j).1 _ _ (hφ j).2 (hq j)
    obtain ⟨h6, h7⟩ := continuousAt_point hhol (hE.mem_strip hε _ hπ) (hφ j).1 (hφ j).2 (hq j)
    have h8 := (hE.isPageSection _ (hE.mem_Ioo _ hπ) _ hs h4
      (D.region_subset h5)).2.self_of_nhds.2
    have h9 : ‖h‖ ≤ K' := hK' _ hp D.μ ⟨D.pos.le, by linarith [hE.le]⟩ h6 h7 h (h2.trans (by
      simp only [tangentVector, h8]
      rfl))
    have h10 := h3 X
    simp only [hps] at h1 h10
    rw [h1, ← h10, norm_mul]
    exact mul_le_mul_of_nonneg_right h9 (norm_nonneg _)
  · simp [hN, hN']

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- **The points of the surface over the pages** depend smoothly on the place in the strip. Right
sides are determined by their values at the points. -/
theorem IsDiscPlan.exists_motion_points (hD : IsPlugDiagram a b c T)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {x₁ r : ℝ} {E : Set ℂ} (hE : D.IsOverPages x₁ r E) {π : ℝ × M → ℂ}
    {N₁ N₂ : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]} (hm : D.IsMotionMap Φ ξ E π N₁ N₂) {ζ₀ : ℂ}
    (hζ₀ : ζ₀ ∈ E) : ∃ q : Fin g → ℂ → ℝ × M,
      (∀ᶠ ζ in 𝓝 ζ₀, (∀ j, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (q j) ζ ∧
        q j ζ ∈ interior D.domain ∧ D.σ (q j ζ).1 (q j ζ).2 = 0 ∧ π (q j ζ) = ζ) ∧
        ∀ p, π p = ζ → ∃ j, q j ζ = p) ∧
      ∀ X, (∀ j, N₂ (q j ζ₀) X = 0) → X = 0 := by
  have hε := hP.mem_Ioc
  have hF' (x : S × ℝ) (hx : x ∈ F.page.source) (hx' : x.2 ∈ Ioo (1 + ε) (2 - ε)) :=
    (hP.isProductAt x hx hx').1
  obtain ⟨N, hN⟩ := hP.exists_norm_le_sum hD h hhol hξ
  obtain ⟨φ, c', r', hφ, h1⟩ := exists_discs (hE.nodup ζ₀ hζ₀) (z₀ := c.symm 0)
    fun h => (hE.mem_region ζ₀ hζ₀ _ h).1 rfl
  have h2 := (contMDiffAt_stripForm hhol (hE.mem_strip hε ζ₀ hζ₀)).continuousAt.eventually h1
  let s (j : Fin g) (ζ : ℂ) : S :=
    (φ j).symm (c' j + coordinate (φ j) (c' j) (r' j) (stripForm u (ζ.re, ζ.im)))
  have h3 := h2.self_of_nhds
  refine ⟨fun j ζ => F.pageMap (narrowPoint ε D.μ (ζ, s j ζ)), ?_, fun X hX => ?_⟩
  · filter_upwards [h2, hE.isOpen.mem_nhds hζ₀] with ζ hζ hζE
    refine ⟨fun j => ?_, fun p hp => ?_⟩
    · obtain ⟨h4, h5⟩ := symm_add_coordinate_mem (hζ.2.2.1 j)
      obtain ⟨h6, h7, -⟩ := hE.mem_region ζ hζE _ h5
      replace h7 := D.region_subset h7
      refine ⟨?_, h7, (hE.isPageSection ζ (hE.mem_Ioo ζ hζE) _ h5 h6 h7).1, hm.place_eq hE hζE h5⟩
      have h8 := isSheetChart_of_onePoint hhol (hφ j).1 (hφ j).2
      have h9 := ContMDiffAt.comp ζ (h8.contMDiffOn.contMDiffAt (h8.isOpen.mem_nhds (x := (ζ, 0))
        ⟨hE.mem_strip hε ζ hζE, hζ.2.2.1 j, by simpa using h4⟩))
        (contDiff_prodMk_left (𝕜 := ℝ) (0 : ℂ)).contMDiff.contMDiffAt
      simp only [Function.comp_def, add_zero] at h9
      exact ContMDiffAt.comp (g := fun x => F.pageMap (narrowPoint ε D.μ x)) ζ
        (F.contMDiffAt_pageMap_narrowPoint hε ⟨hE.mem_Ioo ζ hζE, h6⟩ hF') h9
    · obtain ⟨hπ, s', hs', hps⟩ | ⟨hπ, -⟩ := hm.exists_eq p
      · rw [hp, hζ.2.2.2] at hs'
        obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hs'
        exact ⟨j, hp ▸ hps⟩
      · exact absurd (hp ▸ hζE) hπ
  · choose h4 h5 H h6 h7 h8 using fun j => hm.eq_pageMotion ζ₀ hζ₀ (φ j) (hφ j).1 (c' j) (r' j)
      (hφ j).2 (h3.2.2.1 j)
    have h9 := hN hE ζ₀ hζ₀ (fun j => ⟨(hφ j).1, (hφ j).2, h3.2.2.1 j⟩) h3.2.2.2 h7 X
    rw [Finset.sum_eq_zero fun j _ => ?_, mul_zero] at h9
    · exact norm_le_zero_iff.1 h9
    · rw [← h8, hX j, mul_zero, norm_zero, mul_zero]

end SeibergWitten.HeegaardPlug
