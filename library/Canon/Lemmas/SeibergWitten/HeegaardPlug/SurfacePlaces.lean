/-
The places of a wide strip and the points of the surface of a holomorphic disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceTimes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideLift

/-!
# Places of a wide strip

The surface of a holomorphic disc lies over a wide strip. The coordinate on the strip is the time on
the pages, and behind them the surface is off the pages. Off the places where points of the tuples
are at the basepoint, the surface has a distance from the short orbit. This distance does not depend
on the size of the handles.

## Main result

* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_surface_place`
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation FloerAnalysis.TR
open HeegaardFloer Metric SeibergWitten.DiscSurface SeibergWitten.VortexSurface Set
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}
  {F : PlugField o ι a b c thin T L} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {f : Fin g ⊕ Fin g → ℂ → ℂ}

omit [T2Space M] [CompactSpace M] [CompactSpace S] in
/-- **Sheets near the edges of the pages and behind them** belong to the surface of the disc. -/
private theorem sheet_props {q : ℂ → SymmetricProductSpace S g} (hT : 6 < T)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q f t} (hμ : D.μ ≤ ℓ / 16)
    (hH : ∀ j, ∀ y ∈ (D.field.handle j).target, F.winding y ≠ 0) {R : RaySheet w d} {K₁ h r₀ : ℝ}
    {j : Fin g ⊕ Fin g} (Z : D.EdgeSheet R K₁ h r₀ j) {z : ℂ}
    (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo (Z.back - 8 * D.μ) (ℓ / 4)) :
    Z.map z ∈ D.surface ∧ ‖F.winding (Z.map z).2‖ = 1 ∧
      (0 ≤ (edgeCoord (zeroSign j) z).re → ∃ x : S,
        (x, 2 - ε - (1 - 2 * ε) * z.re) ∈ F.page.source ∧
          F.page (x, 2 - ε - (1 - 2 * ε) * z.re) = (Z.map z).2) ∧
      ((edgeCoord (zeroSign j) z).re < 0 → (Z.map z).2 ∈ D.support) := by
  have hε := hP.mem_Ioc
  have hℓ := hP.edge_mem_Ioc
  have hT0 : 0 < T := by linarith
  have hμ0 := D.pos
  obtain ⟨-, hdom, h0, -, htar⟩ := Z.mem_domain z hz
  have hω : F.winding (Z.map z).2 ≠ 0 := by
    obtain h1 | ⟨x, hx, h1⟩ := htar
    · exact hH j _ h1
    · obtain ⟨τ, h2, h3⟩ := D.field.exists_page_eq_line j x hx
      rw [← h1, ← h3, F.winding_page _ h2]
      exact exp_ne_zero _
  have hsurf : Z.map z ∈ D.surface := (D.isDiscSection.eq_zero_iff _ hdom hω).1 h0
  obtain ⟨h', τ, h1, h2, h3⟩ := DiscSetting.exists_winding_eq hP D hμ hsurf
  have hexp (hτ : min (2 - ε - τ) (τ - 1 - ε) ≤ (1 - 2 * ε) * (ℓ / 4)) :
      ‖F.winding (Z.map z).2‖ = 1 := by
    rw [h1, h3 hτ, norm_exp_time, mul_zero, Real.exp_zero]
  have hedge : (edgeCoord (zeroSign j) z).re = 1 / 2 + zeroSign j * (1 / 2 - z.re) := rfl
  rcases lt_or_ge (edgeCoord (zeroSign j) z).re 0 with h4 | h4
  · -- behind the pages
    have h5 := Z.mem_support z ⟨hz.1, h4⟩
    refine ⟨hsurf, hexp ?_, fun h6 => absurd h4 (not_lt.2 h6), fun _ => h5⟩
    have h6 : τ ∉ Ioo (1 + ε) (2 - ε) := fun h6 => by
      obtain ⟨x, hx, h7, h8⟩ := F.exists_page_eq hT (by linarith [h6.1, hε.1] : 1 < τ)
        (by linarith [h6.2, hε.1]) (F.mem_slab (left_mem_Icc.2 le_rfl) h1) hω
      obtain rfl : x.2 = τ := le_antisymm h7.2 h7.1
      exact D.page_notMem x hx h6 (h8 ▸ h5)
    have h7 : 0 ≤ (1 - 2 * ε) * (ℓ / 4) := by nlinarith [hε.2, hℓ.1]
    rcases lt_or_ge (1 + ε) τ with h8 | h8
    · exact (min_le_left _ _).trans (by linarith [not_lt.1 fun h9 => h6 ⟨h8, h9⟩])
    · exact (min_le_right _ _).trans (by linarith)
  · -- on the pages
    have h5 : z.re ∈ Icc 0 1 ∧ min z.re (1 - z.re) ≤ ℓ / 4 := by
      have h6 := hz.2
      rw [hedge] at h4 h6
      rcases zeroSign_eq j with h7 | h7 <;> rw [h7] at h4 h6
      · exact ⟨⟨by linarith [hℓ.2], by linarith⟩, (min_le_right _ _).trans (by linarith)⟩
      · exact ⟨⟨by linarith, by linarith [hℓ.2]⟩, (min_le_left _ _).trans (by linarith)⟩
    have h6 := Z.map_eq_page z ⟨h4, hz.2⟩
    set x := P j (f j (edgeCoord (zeroSign j)
      (((1 - 2 * ε : ℝ) * z + D.μ) / (1 - 2 * ε + 2 * D.μ : ℝ)))) with hx
    have h7 : (ε + (1 - 2 * ε : ℝ) * z : ℂ).re = ε + (1 - 2 * ε) * z.re := by
      rw [add_re, ofReal_re, re_ofReal_mul]
    have h8 : (Z.map z).2 = F.page (x, 2 - ε - (1 - 2 * ε) * z.re) := by
      rw [h6, sub_sub, ← h7]
      rfl
    have h9 : (x, 2 - ε - (1 - 2 * ε) * z.re) ∈ F.page.source := by
      refine PlugField.mem_page_source_of_mem_Ioo (fun h9 => ?_) ⟨?_, ?_⟩
      · obtain ⟨h10, -⟩ := (hP.edgeCoord_mem D hμ j z).1 ⟨h4, hz.2⟩
        exact (hP.collar j _ ((hP.norm_le j _ ⟨h10.1, by linarith [h10.2, hℓ.1]⟩).1.trans_lt
          (half_lt_self (hℓ.1.trans_le hP.edge_le)))).2.2 ⟨0, by simp, h9.symm⟩
      all_goals nlinarith [h5.1.1, h5.1.2, hε.1, hε.2]
    refine ⟨hsurf, hexp ?_, fun _ => ⟨x, h9, h8.symm⟩, fun h10 => absurd h10 (not_lt.2 h4)⟩
    have h10 := F.winding_page _ h9
    rw [← h8, h1] at h10
    obtain rfl := eq_of_exp_eq hT0 (abs_lt.2 ⟨by nlinarith [h2.1, h5.1.1, hε.1, hε.2],
      by nlinarith [h2.2, h5.1.2, hε.1, hε.2]⟩) h10
    have h11 : 0 ≤ 1 - 2 * ε := by linarith [hε.2]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h5.2 h11)
    rw [mul_min_of_nonneg _ _ h11]
    congr 1 <;> ring

omit [T2Space M] [CompactSpace M] in
/-- **Places of a wide strip and points of the surface** of a disc, at the distance `s` from the
places where points of the tuples come together or are at the basepoint. -/
theorem IsDiscPlan.exists_surface_place (hT : 6 < T)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {ℓ' s : ℝ} (hℓ' : ℓ' ∈ Ioc 0 (ℓ / 4)) (hs : 0 < s) : ∃ c₀ > 0, ∃ t₀ > 0, ∀ {t : ℝ}
      {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t},
      t ≤ t₀ → (∀ j, ∀ y ∈ (D.field.handle j).target, F.winding y ≠ 0) →
      ∀ {R : Fin g ⊕ Fin g → RaySheet w d} {K₁ h r₀ : ℝ} {Z : ∀ j, D.EdgeSheet (R j) K₁ h r₀ j}
        {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {ρ N : ℝ} {K' : ℝ → ℝ} {π : ℝ × M → ℂ}
        {Λ Λ' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
        {A C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)},
        D.IsWideLift Z Φ ξ G ℓ' ρ N K' π Λ Λ' A C →
        (∀ (j : Fin g ⊕ Fin g) (p : ℝ × M),
          (edgeCoord (zeroSign j) (π p)).re ∈ Ioo ((Z j).back - 8 * D.μ) ℓ' →
          ∃ j' : Fin g ⊕ Fin g, zeroSign j' = zeroSign j ∧
            (edgeCoord (zeroSign j) (π p)).re ∈ Ioo ((Z j').back - 8 * D.μ) ℓ' ∧
            (Z j').map (π p) = p) → ρ ≤ s → ∀ (i : Fin g) (p : ℝ × M),
        D.σ p.1 p.2 = 0 → π p ∈ D.stripPart Z s i → p ∈ D.surface ∧ c₀ ≤ ‖F.winding p.2‖ ∧
          ((π p).re ∈ Icc 0 1 → ∃ x : S, (x, 2 - ε - (1 - 2 * ε) * (π p).re) ∈ F.page.source ∧
            F.page (x, 2 - ε - (1 - 2 * ε) * (π p).re) = p.2) ∧
          ((π p).re ∉ Icc 0 1 → p.2 ∈ D.support) := by
  have hε := hP.mem_Ioc
  have hℓ := hP.edge_mem_Ioc
  set Q : Set ℂ := {ζ ∈ verticalStrip 0 1 | ¬((points (stripForm u (ζ.re, ζ.im))).Nodup ∧
    c.symm 0 ∉ points (stripForm u (ζ.re, ζ.im)))} with hQ
  obtain ⟨b₀, hb₀⟩ := hP.finite.isBounded.exists_norm_le
  let B : Set ℂ := {ζ | ζ.re ∈ Icc (ℓ' / 4) (1 - ℓ' / 4) ∧ ∀ ζ' ∈ Q, s / 2 ≤ ‖ζ - ζ'‖}
  have hB : IsClosed B := by
    have h1 : B = re ⁻¹' Icc (ℓ' / 4) (1 - ℓ' / 4) ∩ ⋂ ζ' ∈ Q, {ζ | s / 2 ≤ ‖ζ - ζ'‖} := by
      ext ζ
      simp [B]
    rw [h1]
    exact (isClosed_Icc.preimage continuous_re).inter
      (isClosed_biInter fun ζ' _ => isClosed_le continuous_const (by fun_prop))
  obtain ⟨r, t₁, E, hr, ht₁, hBE, hE⟩ := hP.exists_isOverPages hB (x₁ := ℓ' / 4)
    (by linarith [hℓ'.1]) fun ζ hζ => ⟨hζ.1, by_contra fun h1 => by
      have h2 := hζ.2 ζ ⟨⟨by linarith [hζ.1.1, hℓ'.1], by linarith [hζ.1.2, hℓ'.1]⟩, h1⟩
      rw [sub_self, norm_zero] at h2
      linarith⟩
  have hℓ0 := hℓ'.1
  refine ⟨min r 1, by positivity, min t₁ (min (ℓ' / 16) (s / (8 * (1 + 2 * |b₀|)))), by positivity,
    fun {t D} ht hH {R K₁ h r₀ Z G ρ N K' π Λ Λ' A C} hZ hmap hρ i p h0 hp => ?_⟩
  simp only [le_min_iff] at ht
  obtain ⟨ht₁', hℓt, hst⟩ := ht
  have hμ0 := D.pos
  have hμℓ := D.le.trans hℓt
  have hμs := (le_div_iff₀ (by positivity)).1 (D.le.trans hst)
  have hback (j : Fin g ⊕ Fin g) : (Z j).back - 8 * D.μ < 0 := by
    linarith [(Z j).isBarrier.le, (Z j).isBarrier.nonpos]
  set z := π p with hz
  -- points on the sheets
  have hsheet (j : Fin g ⊕ Fin g)
      (hj : (edgeCoord (zeroSign j) z).re ∈ Ioo ((Z j).back - 8 * D.μ) ℓ') :
      p ∈ D.surface ∧ min r 1 ≤ ‖F.winding p.2‖ ∧ (z.re ∈ Icc 0 1 → ∃ x : S,
        (x, 2 - ε - (1 - 2 * ε) * z.re) ∈ F.page.source ∧
          F.page (x, 2 - ε - (1 - 2 * ε) * z.re) = p.2) ∧ (z.re ∉ Icc 0 1 → p.2 ∈ D.support) := by
    obtain ⟨j', h1, h2, h3⟩ := hmap j p hj
    rw [← h1] at h2
    have h4 := sheet_props hT hP (by linarith [hℓ'.2]) hH (Z j') (z := z)
      ⟨h2.1, h2.2.trans_le hℓ'.2⟩
    rw [h3] at h4
    have h5 : (edgeCoord (zeroSign j') z).re = 1 / 2 + zeroSign j' * (1 / 2 - z.re) := rfl
    refine ⟨h4.1, h4.2.1 ▸ min_le_right _ _, fun h6 => h4.2.2.1 ?_, fun h6 => h4.2.2.2 ?_⟩
    · rw [h5]
      rcases zeroSign_eq j' with h7 | h7 <;> rw [h7] <;> linarith [h6.1, h6.2]
    · refine not_le.1 fun h8 => h6 ?_
      have h9 := h2.2
      rw [h5] at h8 h9
      rcases zeroSign_eq j' with h7 | h7 <;> rw [h7] at h8 h9 <;> constructor <;>
        linarith [hℓ'.2, hℓ.2]
  rcases lt_or_ge z.re ℓ' with h1 | h1
  · refine hsheet (.inr i) ?_
    have h2 : (edgeCoord (zeroSign (.inr i : Fin g ⊕ Fin g)) z).re = z.re := by
      change 1 / 2 + (-1 : ℝ) * (1 / 2 - z.re) = z.re
      ring
    exact h2.symm ▸ ⟨hp.1.1, h1⟩
  rcases lt_or_ge (1 - z.re) ℓ' with h2 | h2
  · refine hsheet (.inl i) ?_
    have h3 : (edgeCoord (zeroSign (.inl i : Fin g ⊕ Fin g)) z).re = 1 - z.re := by
      change 1 / 2 + (1 : ℝ) * (1 / 2 - z.re) = 1 - z.re
      ring
    exact h3.symm ▸ ⟨by linarith [hp.1.2], h2⟩
  -- points over the middle of the pages
  obtain ⟨x₁, r', E', π₀, N₁, N₂, -, hl⟩ := hZ.exists_isPageLift
  have h3 := ((hl i).motion_eq p ⟨⟨by linarith, by linarith⟩, fun ζ hζ h3 =>
    hp.2 ζ hζ (h3.trans hρ)⟩).1
  obtain ⟨-, s', hs', h4⟩ := ((hl i).isMotionMap.exists_eq p).resolve_right fun h4 => h4.1 h3
  have h5 := (hl i).place_eq p h3
  rw [← hz] at h5
  set ζ := π₀ p
  set c₁ : ℝ := 1 - 2 * ε with hc₁
  have hc0 : 1 / 2 ≤ c₁ := by linarith [hε.2]
  have hc1 : c₁ ≤ 1 := by linarith [hε.1]
  have h6 : (c₁ : ℂ) * z + D.μ = (c₁ + 2 * D.μ : ℝ) * ζ := by
    have h6 : (c₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
    rw [h5]
    push_cast
    field_simp
    ring
  have h7 : c₁ * z.re + D.μ = (c₁ + 2 * D.μ) * ζ.re := by
    have := congrArg re h6
    rwa [add_re, re_ofReal_mul, re_ofReal_mul, ofReal_re] at this
  have hζ : ζ ∈ B := by
    have hμ1 : D.μ * ℓ' ≤ D.μ := mul_le_of_le_one_right hμ0.le (by linarith [hℓ'.2, hℓ.2])
    refine ⟨⟨le_of_mul_le_mul_left ?_ (by linarith : 0 < c₁ + 2 * D.μ),
      le_of_mul_le_mul_left ?_ (by linarith : 0 < c₁ + 2 * D.μ)⟩, fun ζ' hζ' => ?_⟩
    · nlinarith
    · nlinarith
    · have h8 : s < ‖z - ζ'‖ := not_le.1 fun h8 => hζ'.2 (hp.2 ζ' hζ'.1 h8)
      have h9 : (c₁ : ℂ) * (z - ζ') = (c₁ + 2 * D.μ : ℝ) * (ζ - ζ') + D.μ * (2 * ζ' - 1) := by
        push_cast at h6 ⊢
        linear_combination h6
      have h10 := congrArg norm h9
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith)] at h10
      have h11 : ‖((c₁ + 2 * D.μ : ℝ) * (ζ - ζ') + D.μ * (2 * ζ' - 1) : ℂ)‖ ≤
          (c₁ + 2 * D.μ) * ‖ζ - ζ'‖ + D.μ * (1 + 2 * |b₀|) := by
        refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
        · rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]
        · rw [norm_mul, norm_real, Real.norm_of_nonneg hμ0.le]
          refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hμ0.le
          rw [norm_mul, norm_one, norm_ofNat]
          linarith [hb₀ ζ' hζ', le_abs_self b₀]
      have h12 : D.μ ≤ 1 / 64 := by linarith [hℓ'.2, hℓ.2]
      by_contra! h13
      nlinarith [norm_nonneg (ζ - ζ')]
  obtain ⟨h8, h9, h10⟩ := (hE (D.ofLE ht₁')).mem_region ζ (hBE hζ) s' hs'
  replace h9 : p ∈ D.region := h4 ▸ h9
  replace h10 : r ≤ ‖F.winding p.2‖ := h4 ▸ h10
  have h11 : F.winding p.2 ≠ 0 := norm_pos_iff.1 (hr.trans_le h10)
  refine ⟨(D.isDiscSection.eq_zero_iff p (D.region_subset h9) h11).1 h0,
    (min_le_left _ _).trans h10, fun _ => ⟨s', ?_, ?_⟩,
    fun h12 => absurd ⟨by linarith, by linarith⟩ h12⟩
  · exact PlugField.mem_page_source_of_mem_Ioo h8 ⟨by nlinarith [hε.1], by nlinarith [hε.1]⟩
  · rw [← h4]
    refine congrArg F.page (Prod.ext rfl ?_)
    change _ = 2 - (((ε - D.μ : ℝ) : ℂ) + (c₁ + 2 * D.μ : ℝ) * ζ).re
    rw [add_re, ofReal_re, re_ofReal_mul]
    linarith

end SeibergWitten.HeegaardPlug
