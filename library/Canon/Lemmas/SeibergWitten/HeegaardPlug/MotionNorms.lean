/-
Norms of the motions of a holomorphic disc over the pages of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MotionNorm

/-!
# Norms of motions over the pages

The motions of the tuples of a holomorphic disc are normal fields of its surface over the pages. The
integral of the square of a motion over the strip and the one of its normal field over the surface
bound each other. The bound does not depend on the part of the strip, so it also holds near tuples
with double points and near the short orbit.

## Main result

* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_forall_curveIntegral_motion_le`
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer MeasureTheory
open Metric SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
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
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ : ℝ} {f : Fin g ⊕ Fin g → ℂ → ℂ}

/-- **Norms of motions up to the multiple points**: one bound for all parts of the strip over the
pages. -/
theorem IsDiscPlan.exists_forall_curveIntegral_motion_le (hD : IsPlugDiagram a b c T)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f) :
    ∃ K' > 0, ∀ {t x₁ r : ℝ} {E : Set ℂ} {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁
        (fun ζ => stripForm u (ζ.re, ζ.im)) f t}, 0 < r → D.IsOverPages x₁ r E →
      ∀ {π : ℝ × M → ℂ} {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]}, D.IsMotionMap Φ ξ E π N N' →
      ∀ {Z : ℝ × ℝ → Fin g → ℂ}, ContDiff ℝ ∞ Z → HasCompactSupport Z →
        (∀ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport Z → ζ ∈ E) →
        ∫ ζ : ℂ, ‖Z (ζ.re, ζ.im)‖ ^ 2 ≤ K' * curveIntegral D.field.frame D.σ D.foot
            (fun t y => ‖N (t, y) (Z ((π (t, y)).re, (π (t, y)).im))‖ ^ 2) ∧
          curveIntegral D.field.frame D.σ D.foot
            (fun t y => ‖N' (t, y) (Z ((π (t, y)).re, (π (t, y)).im))‖ ^ 2) ≤
              K' * ∫ ζ : ℂ, ‖Z (ζ.re, ζ.im)‖ ^ 2 := by
  have hε := hP.mem_Ioc
  obtain ⟨K₀, hK₀⟩ := exists_norm_pageMotion_le F hε hP.isProductAt hD.isCurveFamily_lower
    hD.isCurveFamily_upper hu h hhol hξ hD.notMem_curves hP.isCleanAt
  obtain ⟨K₁, -, hK₁⟩ := hP.exists_integral_norm_sq_le hD hu h hhol hξ
  refine ⟨max 1 (max K₁ (g * K₀ ^ 2)), lt_max_of_lt_left one_pos,
    fun {t x₁ r E D} hr hE {π N N'} hm {Z} hZ hZc hZs => ?_⟩
  have hS := D.isDiscSection.isCurveSetting
  let A : Set ℂ := {ζ | (ζ.re, ζ.im) ∈ tsupport Z}
  have hA : IsCompact A := equivRealProdCLM.toHomeomorph.isCompact_preimage.2 hZc
  -- lengths along the surface are integrals over the strip
  have key {L : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]} (hL : ∀ p, π p ∉ E → L p = 0) {η : ℝ → M → ℍ[ℝ]}
      (hη : Continuous fun p : ℝ × M => η p.1 p.2)
      (hηL : ∀ t y, D.σ t y = 0 → η t y = L (t, y) (Z ((π (t, y)).re, (π (t, y)).im))) :=
    F.exists_curveIntegral_eq hε hP.isProductAt hD.isCurveFamily_lower hD.isCurveFamily_upper hu h
      hhol hξ hD.notMem_curves hP.isCleanAt (A' := E) hA
      (fun ζ hζ => hE.isOpen.interior_eq.symm ▸ hZs ζ hζ) hE.mem_Ioc hE.mem_Ioo
      (fun ζ hζ => ⟨hE.mem_strip hε ζ hζ, hE.nodup ζ hζ, fun h0 => (hE.mem_region ζ hζ _ h0).1 rfl⟩)
      hS (fun ζ hζ s hs => by
        obtain ⟨h1, h2, -⟩ := hE.mem_region ζ hζ s hs
        have h3 := D.region_subset h2
        exact ⟨h3, hE.isPageSection ζ (hE.mem_Ioo ζ hζ) s hs h1 h3⟩)
      (φ₀ := fun t y => ‖η t y‖ ^ 2) (hη.norm.pow 2) fun t y h0 hy => by
        rw [hηL t y h0] at hy
        obtain ⟨-, s, hs, hp⟩ | ⟨h4, -⟩ := hm.exists_eq (t, y)
        · exact ⟨π (t, y), subset_tsupport Z fun h0 => hy (by simp [h0]), s, hs, hp⟩
        · exact absurd (by simp [hL _ h4]) hy
  have hE0 (p : ℝ × M) (hp : π p ∉ E) : N p = 0 ∧ N' p = 0 :=
    ((hm.exists_eq p).resolve_left fun h => hp h.1).2
  constructor
  · obtain ⟨η, w, k1, -, -, k4, -⟩ := hm.exists_field hD hu h hhol hξ hP hE hZ hZc hZs
    obtain ⟨f, -, h2, h3⟩ := key (fun p hp => (hE0 p hp).1) k1.1.continuous fun t y h0 =>
      (k4 t y h0).1
    have h4 : 0 ≤ curveIntegral D.field.frame D.σ D.foot fun t y => ‖η t y‖ ^ 2 := by
      rw [h2]
      refine setIntegral_nonneg hA.measurableSet fun ζ hζ => ?_
      obtain ⟨φ, c', r', h', -, -, -, h7⟩ := h3 ζ hζ
      rw [h7]
      positivity
    have h1 := hK₁ hE hm (C := 1) hZ.continuous hZc hZs k1.1.continuous (fun t y h0 hy => by
      rw [(k4 t y h0).1] at hy
      exact subset_tsupport Z fun h0 => hy (by simp [h0])) fun t y h0 => by
        rw [(k4 t y h0).1, one_mul]
    rw [one_pow, mul_one] at h1
    rw [hS.curveIntegral_congr fun t y h0 => by rw [← (k4 t y h0).1]]
    exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) h4)
  · obtain ⟨η, k1, -, k3, -⟩ := hm.exists_value hD hu h hhol hξ hP hE hr hZ hZc hZs
    obtain ⟨f, h1, h2, h3⟩ := key (fun p hp => (hE0 p hp).2) k1.1.continuous k3
    have hZA : IntegrableOn (fun ζ : ℂ => ‖Z (ζ.re, ζ.im)‖ ^ 2) A :=
      (hZ.continuous.comp (by fun_prop) |>.norm.pow 2).continuousOn.integrableOn_compact hA
    have hZi : ∫ ζ in A, ‖Z (ζ.re, ζ.im)‖ ^ 2 = ∫ ζ : ℂ, ‖Z (ζ.re, ζ.im)‖ ^ 2 :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ => by
        rw [image_eq_zero_of_notMem_tsupport hζ, norm_zero, zero_pow two_ne_zero]
    rw [hS.curveIntegral_congr fun t y h0 => by rw [← k3 t y h0], h2, ← hZi, ← integral_const_mul]
    refine setIntegral_mono_on h1 (hZA.const_mul _) hA.measurableSet fun ζ hζ => ?_
    obtain ⟨φ, c', r', h', h4, -, h6, h7⟩ := h3 ζ hζ
    rw [h7]
    calc _ ≤ ∑ j : Fin g, K₀ ^ 2 * ‖Z (ζ.re, ζ.im)‖ ^ 2 := Finset.sum_le_sum fun j _ => ?_
      _ = g * K₀ ^ 2 * ‖Z (ζ.re, ζ.im)‖ ^ 2 := by simp [mul_assoc]
      _ ≤ _ := by
        gcongr
        exact (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨hφ, hc, hq⟩ := h4 j
    have h8 := (symm_add_coordinate_mem hq).2
    have h9 := hE.mem_region ζ (hZs ζ hζ) _ h8
    obtain ⟨h10, -, h₁, -, h11, h12⟩ := hm.eq_pageMotion ζ (hZs ζ hζ) (φ j) hφ (c' j) (r' j) hc hq
    obtain rfl : h₁ = h' j := injective_tangentVector D.field.isFrame (h11.symm.trans (h6 j))
    have h13 := k3 _ _ (hE.isPageSection ζ (hE.mem_Ioo ζ (hZs ζ hζ)) _ h8 h9.1
      (D.region_subset h9.2.1)).1
    simp only [Prod.mk.eta] at h13 h10
    rw [h13, h10, mul_comm, ← mul_pow, ← norm_mul, h12, ← mul_pow]
    gcongr
    exact (hK₀ hE.mem_Ioc hS hE.isPageSection (hE.mem_Ioo ζ (hZs ζ hζ)) (φ j) hφ (c' j) (r' j) hc hq
      h9.1 (D.region_subset h9.2.1)).1 _

end SeibergWitten.HeegaardPlug
