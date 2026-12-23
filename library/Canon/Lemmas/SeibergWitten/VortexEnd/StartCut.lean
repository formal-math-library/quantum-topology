/-
Cutting the linearised equations at an approximate solution of the Seiberg-Witten equations.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.NearTubeField
import Canon.Lemmas.SeibergWitten.VortexEnd.NormalTube
import Canon.Lemmas.SeibergWitten.VortexEnd.Start
import Canon.Lemmas.SeibergWitten.VortexEnd.StartPartition
import Canon.Lemmas.SeibergWitten.VortexSurface.Solvable
import Canon.Lemmas.SeibergWitten.VortexSurface.VariationParts
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.VortexEnd.StartCut.Basic

/-!
# Variations where a current is simple

In tubes about closed orbits, where the sheets of a current come together, the adjoint of the
linearised Seiberg-Witten equations at an approximate solution bounds variations. So only variations
matter that live where the current is simple, up to small errors.

## Main results

* `SeibergWitten.VortexEnd.exists_cut_of_isStart`: cutting variations.
-/

open Complex Filter Manifold MeasureTheory MonopoleFloer Polynomial Topology
open FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {ι : Type*}
  {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {κ S₀ : ℝ} {f : ℂ → ℝ}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hκ : 0 < κ) (hf : IsProfile κ f) (hT : ∀ i, (T i).IsAdapted he u v b₀)
  (hTd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  (hk : ∀ i, 1 < k i → 1 < m i ∧ 1 < m' i)
  (hν : ∀ i, 1 < m i ∨ 1 < m' i → Irrational (ν i * (T i).period / (2 * Real.pi)) ∧
    ∀ t, (T i).rotation t = ν i ∧ (T i).shear t = 0)
  (ha : ∀ i, 1 < m i → IsSheets (T i).period (-ν i * (T i).period) S₀ (a i))
  (ha' : ∀ i, 1 < m' i → IsSheets (T i).period (ν i * (T i).period) S₀ (a' i))

section Tubes

include hu hu0 hκ hT hk hν ha ha'

/-- **The estimate in the tubes** for the fields of a start, in all universes, for the linearised
equations if the rates of the sheets are no resonances, and for their adjoint. -/
private theorem exists_pathMean_le_of_isTubeStart_aux [Finite ι] {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hr : s = 1 → ∀ i, (1 < m i → IsNonresonant (T i).period (-ν i * (T i).period) S₀ (a i)) ∧
      (1 < m' i → IsNonresonant (T i).period (ν i * (T i).period) S₀ (a' i))) :
    ∃ K S₁ ε : ℝ, 0 ≤ K ∧ 0 < ε ∧ ∀ {S l r δ M ρ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]}, S₁ ≤ S → 1 ≤ ρ → 0 ≤ δ →
      (∀ i, 4 * r < (T i).radius) → IsTubeStart he u T k m m' ν κ ρ S l r δ ε M a a' A φ →
        ∀ (i : ι) (j : Fin 3), 1 < ![m i, k i, m' i] j →
          ∀ V : ℝ → Y → SpinorPair, IsTestField (tubeParts (T i) S l r j) V →
            pathMean e V ≤ K * (pathMean e (pathHessian he u s A φ V) + δ * pathMean e V) := by
  have h (i : ι) (j : Fin 3) : ∃ K S₁ ε : ℝ, 0 ≤ K ∧ 0 < ε ∧ (1 < ![m i, k i, m' i] j →
      ∀ {S l r δ ε' M ρ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]}, S₁ ≤ S → ε' ≤ ε → 1 ≤ ρ → 0 ≤ δ →
        4 * r < (T i).radius → IsTubeStart he u T k m m' ν κ ρ S l r δ ε' M a a' A φ →
          ∀ V : ℝ → Y → SpinorPair, IsTestField (tubeParts (T i) S l r j) V →
            pathMean e V ≤ K * (pathMean e (pathHessian he u s A φ V) + δ * pathMean e V)) := by
    have hr0 := (T i).radius_pos
    fin_cases j
    · by_cases hi : 1 < m i
      · obtain ⟨h1, h2⟩ := hν i (.inl hi)
        obtain ⟨K, S₁, ε, hK, hε, -, h3⟩ := IsSheets.exists_pathMean_le_of_isNearTubeField hu hu0 hs
          hκ (hT i) h2 h1 (S₀ := S₀) (ς := -1) (.inr rfl) (a := a i) (by
            rw [neg_one_mul]
            exact ha i hi) (by
            rw [neg_one_mul]
            exact fun h => (hr h i).1 hi)
        refine ⟨K, S₁, ε, hK, hε, fun _ S l r δ ε' M ρ A φ hS hε' hρ hδ hr4 hst V hV => ?_⟩
        obtain ⟨g, hg, hgv, hg'⟩ := hst.exists_left i hi
        refine h3 ρ S (2 / 3 * (T i).radius) δ M g A φ V hρ hS (by linarith) hδ hst.contMDiff_form
          hst.contMDiff_spinor ?_ hgv ?_ ?_
        · rw [neg_one_mul]
          exact hg.mono hε'
        · simpa only [ofReal_neg, ofReal_one, neg_one_mul, lt_neg] using hg'
        · simp only [neg_one_mul, lt_neg]
          exact hV
      · exact ⟨0, 0, 1, le_rfl, one_pos, fun h => (hi h).elim⟩
    · by_cases hi : 1 < k i
      · obtain ⟨h1, h2⟩ := hν i (.inl (hk i hi).1)
        obtain ⟨K, hK, h3⟩ := exists_pathMean_le_of_isNearTubeField hu hu0 hs hκ (hT i) h2 h1 (k i)
        exact ⟨K, 0, 1, hK, one_pos, fun _ S l r δ ε' M ρ A φ hS hε' hρ hδ hr4 hst V hV =>
          h3 ρ (S + l) (2 * r) δ M A φ V hρ (by linarith) hδ hst.contMDiff_form hst.contMDiff_spinor
            (hst.isNearTubeField_core i hi) hV⟩
      · exact ⟨0, 0, 1, le_rfl, one_pos, fun h => (hi h).elim⟩
    · by_cases hi : 1 < m' i
      · obtain ⟨h1, h2⟩ := hν i (.inr hi)
        obtain ⟨K, S₁, ε, hK, hε, -, h3⟩ := IsSheets.exists_pathMean_le_of_isNearTubeField hu hu0 hs
          hκ (hT i) h2 h1 (S₀ := S₀) (ς := 1) (.inl rfl) (a := a' i) (by
            rw [one_mul]
            exact ha' i hi) (by
            rw [one_mul]
            exact fun h => (hr h i).2 hi)
        refine ⟨K, S₁, ε, hK, hε, fun _ S l r δ ε' M ρ A φ hS hε' hρ hδ hr4 hst V hV => ?_⟩
        obtain ⟨g, hg, hgv, hg'⟩ := hst.exists_right i hi
        refine h3 ρ S (2 / 3 * (T i).radius) δ M g A φ V hρ hS (by linarith) hδ hst.contMDiff_form
          hst.contMDiff_spinor ?_ hgv ?_ ?_
        · rw [one_mul]
          exact hg.mono hε'
        · simpa only [ofReal_one, one_mul] using hg'
        · simp only [one_mul]
          exact hV
      · exact ⟨0, 0, 1, le_rfl, one_pos, fun h => (hi h).elim⟩
  choose K S₁ ε hK hε h using h
  obtain ⟨K', hK'0, hK'⟩ : ∃ x, 0 ≤ x ∧ ∀ i j, K i j ≤ x :=
    ((eventually_ge_atTop 0).and (eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_ge_atTop (K i j))).exists
  obtain ⟨S', hS'⟩ : ∃ x, ∀ i j, S₁ i j ≤ x := (eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_ge_atTop (S₁ i j)).exists
  have h1 : ∀ᶠ x : ℝ in 𝓝[>] 0, (∀ i j, x ≤ ε i j) ∧ 0 < x :=
    (eventually_all.2 fun i => eventually_all.2 fun j =>
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hε i j))).and self_mem_nhdsWithin
  obtain ⟨ε', hε', hε'0⟩ := h1.exists
  refine ⟨K', S', ε', hK'0, hε'0, fun hS hρ hδ hr hst i j hij V hV => ?_⟩
  refine (h i j hij ((hS' i j).trans hS) (hε' i j) hρ hδ (hr i) hst V hV).trans
    (mul_le_mul_of_nonneg_right (hK' i j) ?_)
  exact add_nonneg (pathMean_nonneg _) (mul_nonneg hδ (pathMean_nonneg _))

end Tubes

section Parts

include hu hu0 hv hv1 hκ hf hTd hk

/-- **Cutting a start into parts**: the functions and their derivatives. -/
theorem IsNormalTube.exists_parts [Fintype ι] {S l r d : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}
    {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hS : 0 ≤ S) (hl : 4 ≤ l)
    (h : IsNormalTube he u v T k m m' ν a a' S l r d σ P B foot R) :
    ∃ q : ι × Fin 3 → ℝ → Y → ℝ,
      (∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => q j p.1 p.2) ∧
      (∀ j t y, 0 ≤ q j t y) ∧ (∀ t y, ∑ j, q j t y ≤ 1) ∧
      (∀ p ∈ simpleRegion T k m m' S (2 * r) (2 / 3), ∑ j, q j p.1 p.2 = 0) ∧
      (∀ p ∉ simpleRegion T k m m' (S + l - 1) r (1 / 2), ∑ j, q j p.1 p.2 = 1) ∧
      (∀ j, q j = 0 ∨ 1 < ![m j.1, k j.1, m' j.1] j.2) ∧
      (∀ j, tsupport (fun p : ℝ × Y => q j p.1 p.2) ⊆ tubeParts (T j.1) S (2 * l) r j.2) ∧
      ∀ η > 0, ∃ ρ₀ : ℝ, ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (U : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
        (∀ p ∈ simpleRegion T k m m' (S + 2 * l) r (1 / 2),
          ‖A p.1 p.2 - vortexForm he u (fun _ => v) f ρ P σ p.1 p.2‖ ≤ 1 ∧
            ‖φ p.1 p.2 - vortexSpinor κ f ρ σ B p.1 p.2‖ ≤ 1) → IsTestField Set.univ U →
          ∀ j, pathMean e (fun t y => ‖pathGradient e (q j) t y‖ • U t y) ≤ 8 / l * pathMean e U +
            η * (pathMean e U + pathMean e (pathHessian he u (-1) A φ U)) := by
  have hl0 : 0 < l := by linarith
  obtain ⟨τ, χ, hτ, hχ, h1, h2, h3, h4, h5, h6⟩ := exists_startPartition he (T := T) (k := k)
    (m := m) (m' := m') hTd hk hS hl h.pos h.lt_radius
  obtain ⟨c, hc, hlarge⟩ := h.exists_large
  have hring (j : ι × Fin 3) (t : ℝ) (y : Y) (b : Fin 3) (ht : τ j t ≠ 0)
      (hy : frameDeriv e b (χ j) y ≠ 0) :
      c ≤ ‖σ t y‖ ∧ (t, y) ∈ simpleRegion T k m m' (S + 2 * l) r (1 / 2) := by
    obtain ⟨p, rfl, hp⟩ := h6 j t y b ht hy
    have hl' : S + l ≤ S + 2 * l := by linarith
    exact ⟨hlarge j.1 t p (hp.imp_left fun hp => ⟨hp.1, hp.2.1.trans hl', hp.2.2⟩),
      mem_simpleRegion_of_tube hTd h.lt_radius
        (hp.imp (fun hp => ⟨hp.2.1.trans hl', hp.2.2⟩) fun hp => hp.2)⟩
  have hG (j : ι × Fin 3) := h.isNormalSection.exists_pathMean_gradient_le hu hu0
    (hv.comp contMDiff_snd) (exists_norm_pathDerivs_const_le he hv) (fun _ => hv1) hf hκ hc
    (hτ j).1.1 (hχ j).1 (s := 8 / l)
    (fun t => ⟨abs_le.2 ⟨by linarith [((hτ j).2 t).1.1], ((hτ j).2 t).1.2⟩, ((hτ j).2 t).2⟩)
    (fun y => abs_le.2 ⟨by linarith [((hχ j).2 y).1], ((hχ j).2 y).2⟩)
    fun t y b ht hy => (hring j t y b ht hy).1
  choose C ρ₁ hG using hG
  have hs0 : 0 ≤ ∑ j, |ρ₁ j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hs1 : 0 ≤ ∑ j, |C j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨fun j t y => τ j t * χ j y,
    fun j => ((hτ j).1.1.contMDiff.comp contMDiff_fst).mul ((hχ j).1.comp contMDiff_snd),
    fun j t y => mul_nonneg ((hτ j).2 t).1.1 ((hχ j).2 y).1, h1, h2, h3,
    fun j => (h4 j).symm.imp_left fun h0 => funext fun t => funext fun y => by simp [h0],
    fun j => (h5 j).trans (tubeParts_subset _ _ _ (by linarith) _),
    fun η hη => ⟨1 + ∑ j, |ρ₁ j| + (∑ j, |C j|) / η, fun ρ A φ U hρ hA hφ hn hU j => ?_⟩⟩
  have k1 := Finset.single_le_sum (f := fun j => |ρ₁ j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)
  have k2 := Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)
  have k3 : 0 ≤ (∑ j, |C j|) / η := div_nonneg hs1 hη.le
  have k4 : C j / ρ ≤ η := by
    rw [div_le_comm₀ (by linarith) hη]
    linarith [div_le_div_of_nonneg_right ((le_abs_self _).trans k2) hη.le]
  exact (hG j ρ A φ U (by linarith [le_abs_self (ρ₁ j)]) hA hφ
    (fun t y b ht hy => hn _ (hring j t y b ht hy).2) hU).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right k4 (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _))) _)

end Parts

include hu hu0 hv hv1 hκ hf hT hTd hk hν ha ha'

/-- **Cutting variations of a start**: a variation is small where the current is not simple, up to
the part of its image there. -/
theorem exists_cut_of_isStart [Finite ι] : ∃ K S₁ ε : ℝ, 0 < ε ∧
    ∀ {S l r d : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]},
      S₁ ≤ S → 4 ≤ l → IsNormalTube he u v T k m m' ν a a' S l r d σ P B foot R →
      ∃ β : ℝ → Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => β p.1 p.2) ∧
        (∀ t y, β t y ∈ Set.Icc 0 1) ∧
        (∀ p ∈ simpleRegion T k m m' S (2 * r) (2 / 3), β p.1 p.2 = 1) ∧
        tsupport (fun p : ℝ × Y => β p.1 p.2) ⊆
          curveRegion σ d foot (simpleRegion T k m m' (S + l) r (1 / 2)) ∧
        tsupport (fun p : ℝ × Y => β p.1 p.2) ⊆ simpleRegion T k m m' (S + l - 1) r (1 / 2) ∧
        ∀ M η : ℝ, 0 < η → ∃ δ ρ₀ : ℝ, 0 < δ ∧ ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
          IsStart he u v T k m m' ν κ ρ S (2 * l) r δ ε M f σ P B a a' A φ →
            ∀ U : ℝ → Y → SpinorPair, IsTestField Set.univ U →
              let V := pathHessian he u (-1) A φ U
              let N := pathMean e U + pathMean e V
              pathMean e (fun t y => U t y - β t y • U t y) ≤
                K * (pathMean e (fun t y => {t | β t y ≠ 1}.indicator (V · y) t) +
                  pathMean e U / l) + η * N ∧
              pathMean e (fun t y => pathHessian he u (-1) A φ (fun s z => β s z • U s z) t y -
                β t y • V t y) ≤ K * pathMean e U / l + η * N := by
  cases nonempty_fintype ι
  obtain ⟨K₁, S₁, ε, hK₁, hε, hQ⟩ := exists_pathMean_le_of_isTubeStart_aux hu hu0 hκ hT hk hν ha ha'
    (s := -1) (.inr rfl) (by norm_num)
  obtain ⟨n, hn'⟩ : ∃ n : ℝ, n = Fintype.card (ι × Fin 3) := ⟨_, rfl⟩
  have hn : 0 ≤ n := hn' ▸ Nat.cast_nonneg _
  refine ⟨n * (9 * (K₁ + 1)), max S₁ 0, ε, hε, fun {S l r d σ P B foot R} hS hl h => ?_⟩
  have hl0 : 0 < l := by linarith
  have hl1 : 1 / l ≤ 1 := (div_le_one hl0).2 (by linarith)
  obtain ⟨q, hq, hq0, h1, h2, h3, h4, h5, hG⟩ :=
    h.exists_parts hu hu0 hv hv1 hκ hf hTd hk ((le_max_right _ _).trans hS) hl
  have hβ : tsupport (fun p : ℝ × Y => 1 - ∑ j, q j p.1 p.2) ⊆
      simpleRegion T k m m' (S + l - 1) r (1 / 2) :=
    closure_minimal (fun p hp => by_contra
      fun h' => hp ((congrArg _ (h3 p h')).trans (sub_self 1))) (isClosed_simpleRegion he k m m' _
        (fun i => by linarith [h.lt_radius i, (T i).radius_pos]) (by norm_num))
  refine ⟨fun t y => 1 - ∑ j, q j t y, ?_, fun t y => ⟨?_, ?_⟩, fun p hp => ?_, fun p hp hpd => ?_,
    hβ, fun M η hη => ?_⟩
  · exact contMDiff_const.sub (contMDiff_finsetSum fun j _ => hq j)
  · exact sub_nonneg.2 (h1 t y)
  · exact sub_le_self _ (Finset.sum_nonneg fun j _ => hq0 j t y)
  · exact (congrArg _ (h2 p hp)).trans (sub_zero 1)
  · have h6 := (h.mem_simpleRegion p (l - 1) hpd ⟨by linarith, by linarith⟩).1
      (by rw [← add_sub_assoc]; exact hβ hp)
    rwa [add_assoc, sub_add_cancel] at h6
  obtain ⟨ρ₀, hG⟩ := hG (η / ((n + 1) * (K₁ + 1))) (by positivity)
  refine ⟨1 / l, max ρ₀ 1, by positivity, fun ρ A φ hρ hst U hU => ?_⟩
  have hA := hst.contMDiff_form
  have hφ := hst.contMDiff_spinor
  have hG' := hG ρ A φ U ((le_max_left _ _).trans hρ) hA hφ (fun p hp =>
    (hst.norm_sub_le p hp).imp (·.trans hl1) (·.trans hl1)) hU
  have hqU (j : ι × Fin 3) : IsTestField (tubeParts (T j.1) S (2 * l) r j.2)
      fun t y => q j t y • U t y := hU.smul_of_tsupport (hq j) (h5 j)
  have hQ' (j : ι × Fin 3) (hj : 1 < ![m j.1, k j.1, m' j.1] j.2) :=
    hQ ((le_max_left _ _).trans hS) ((le_max_right _ _).trans hρ) (one_div_pos.2 hl0).le
      h.lt_radius hst.toIsTubeStart j.1 j.2 hj _ (hqU j)
  obtain ⟨k1, k2⟩ := pathMean_sub_smul_le hu hu0 (.inr rfl) hq hq0 h1 hA hφ hU hK₁
    (one_div_pos.2 hl0).le hG' fun j => (h4 j).imp_right (hQ' j)
  rw [← hn'] at k1 k2
  intro V N
  have hJ := pathMean_nonneg (e := e) fun t y => {t | 1 - ∑ j, q j t y ≠ 1}.indicator (V · y) t
  have hU0 := pathMean_nonneg (e := e) U
  have hN : 0 ≤ N := add_nonneg hU0 (pathMean_nonneg _)
  have e1 : η / ((n + 1) * (K₁ + 1)) * N = η * N / ((n + 1) * (K₁ + 1)) := by ring
  have e2 : (n + 1) * ((K₁ + 1) * (η * N / ((n + 1) * (K₁ + 1)))) = η * N := by field_simp
  have e3 : 8 / l * pathMean e U = 8 * (pathMean e U / l) := by ring
  have e4 : 1 / l * pathMean e U = pathMean e U / l := by ring
  rw [show pathMean e U + pathMean e (pathHessian he u (-1) A φ U) = N from rfl, e1, e3] at k1 k2
  have hU1 : 0 ≤ pathMean e U / l := div_nonneg hU0 hl0.le
  have hz : 0 ≤ η * N / ((n + 1) * (K₁ + 1)) := by positivity
  rw [e4] at k1
  rw [mul_div_assoc, ← e2]
  generalize η * N / ((n + 1) * (K₁ + 1)) = z at *
  generalize pathMean e U / l = x at *
  refine ⟨k1.trans ?_, k2.trans ?_⟩
  · generalize pathMean e (fun t y => {t | 1 - ∑ j, q j t y ≠ 1}.indicator (V · y) t) = J at *
    have := mul_nonneg hn hK₁
    nlinarith [mul_nonneg hn hJ, mul_nonneg hn hU1, mul_nonneg this hJ, mul_nonneg this hU1,
      mul_nonneg this hz, mul_nonneg hn hz, mul_nonneg hK₁ hz]
  · have := mul_nonneg hn hK₁
    nlinarith [mul_nonneg hn hU1, mul_nonneg this hU1, mul_nonneg this hz, mul_nonneg hn hz,
      mul_nonneg hK₁ hz]

end SeibergWitten.VortexEnd
