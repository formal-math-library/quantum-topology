import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Clearing a level seen from one side

Let an open part of a compact set have its border in the level one of a map with values on the
circle, all seen from the positive side. Turning the map back once inside the part, by a step in the
imaginary part across the border, removes exactly the border from the level; away from it the turn
is an integer.

## Main results

* `Canon.Sutured.exists_clearing`
* `Canon.ncard_image_connectedComponentIn_lt`: removing a clopen part removes components.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon

/-- Removing a non-empty clopen part of a set with finitely many components lowers their number. -/
theorem ncard_image_connectedComponentIn_lt {X : Type*} [TopologicalSpace X] {A F : Set X}
    (hfin : (connectedComponentIn A '' A).Finite) (hFA : F ⊆ A) (hne : F.Nonempty)
    (hF : IsClopen (Subtype.val ⁻¹' F : Set A)) :
    (connectedComponentIn (A \ F) '' (A \ F)).ncard < (connectedComponentIn A '' A).ncard := by
  have hcomp : ∀ x ∈ A \ F, connectedComponentIn (A \ F) x = connectedComponentIn A x := by
    intro x hx
    refine (connectedComponentIn_mono x sdiff_subset).antisymm ?_
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx.1) fun y hy =>
        ⟨connectedComponentIn_subset _ _ hy, fun hyF => ?_⟩
    rw [connectedComponentIn_eq_image hx.1] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    exact hF.compl.connectedComponent_subset (x := ⟨x, hx.1⟩) hx.2 hy' hyF
  rw [Set.image_congr hcomp]
  refine Set.ncard_lt_ncard ⟨image_mono sdiff_subset, fun hsub => ?_⟩ hfin
  obtain ⟨a, ha⟩ := hne
  obtain ⟨x, hx, hxa⟩ := hsub (mem_image_of_mem _ (hFA ha))
  have : a ∈ connectedComponentIn A x := hxa.symm ▸ mem_connectedComponentIn (hFA ha)
  rw [← hcomp x hx] at this
  exact (connectedComponentIn_subset _ _ this).2 ha

namespace Sutured

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A unit number turned back by `h`, where its turn is less than `h` and more than `h - 1`,
is not one. -/
private theorem mul_exp_ne_one {z : ℂ} (hz : ‖z‖ = 1) {h : ℝ}
    (h1 : z.arg / (2 * π) < h) (h2 : h < 1 + z.arg / (2 * π)) :
    z * (Circle.exp (-(2 * π * h)) : ℂ) ≠ 1 := by
  intro e
  have hz' : (Circle.exp z.arg : ℂ) = z := by
    rw [Circle.coe_exp]
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  rw [← hz', ← Circle.coe_mul, ← Circle.exp_add, Circle.coe_eq_one] at e
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 e
  have hπ := Real.two_pi_pos
  rw [div_lt_iff₀ hπ] at h1
  have h2' : h * (2 * π) < z.arg + 2 * π := by
    have := mul_lt_mul_of_pos_right h2 hπ
    rwa [add_mul, one_mul, div_mul_cancel₀ _ hπ.ne', add_comm] at this
  have hlo : (-1 : ℝ) < m := by nlinarith
  have hhi : (m : ℝ) < 0 := by nlinarith
  have : (-1 : ℤ) < m ∧ m < 0 := ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  omega

/-- An open part whose border lies in the level one, all seen from the positive side, is cleared by
turning the map back once there; near the other points of the level and of a closed set away from
the border the turn is constantly zero or one. -/
theorem exists_clearing {X W B : Set N} {f : N → ℂ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f)
    (hX : IsCompact X) (hn : ∀ x ∈ X, ‖f x‖ = 1) (hWX : W ⊆ X) (hWo : ∀ x ∈ W, W ∈ 𝓝[X] x)
    (hfr : ∀ x ∈ closure W \ W, f x = 1 ∧
      ∀ᶠ y in 𝓝[X] x, (y ∈ W ↔ 0 < (f y).im) ∧ (f y = 1 → y ∈ closure W))
    (hB : IsClosed B) (hBF : Disjoint B (closure W \ W)) :
    ∃ H : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H ∧
      (∀ x ∈ X, f x * (Circle.exp (-(2 * π * H x)) : ℂ) = 1 ↔ f x = 1 ∧ x ∉ closure W \ W) ∧
      ∀ x ∈ X, (x ∈ B ∨ f x = 1 ∧ x ∉ closure W \ W) →
        (x ∈ W ∧ ∀ᶠ y in 𝓝 x, H y = 1) ∨ (x ∉ W ∧ ∀ᶠ y in 𝓝 x, H y = 0) := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hWc : closure W ⊆ X := hX.isClosed.closure_subset_iff.2 hWX
  obtain ⟨G, hG, hWG⟩ : ∃ G, IsOpen G ∧ W = G ∩ X := by
    refine ⟨⋃₀ {O | IsOpen O ∧ O ∩ X ⊆ W}, isOpen_sUnion fun O hO => hO.1,
      Subset.antisymm (fun x hx => ?_) ?_⟩
    · obtain ⟨O, hO, hxO, hOW⟩ := mem_nhdsWithin.1 (hWo x hx)
      exact ⟨⟨O, ⟨hO, hOW⟩, hxO⟩, hWX hx⟩
    · rintro x ⟨⟨O, ⟨-, hOW⟩, hxO⟩, hxX⟩
      exact hOW ⟨hxO, hxX⟩
  set F := closure W \ W
  have hFX : F ⊆ X := fun x hx => hWc hx.1
  have hFc : IsCompact F := by
    have hFe : F = closure W ∩ Gᶜ := by
      ext x
      refine ⟨fun hx => ⟨hx.1, fun hxG => hx.2 (hWG ▸ ⟨hxG, hFX hx⟩)⟩,
        fun hx => ⟨hx.1, fun hxW => hx.2 (hWG ▸ hxW).1⟩⟩
    exact hFe ▸ (hX.of_isClosed_subset isClosed_closure hWc).inter_right hG.isClosed_compl
  -- a neighbourhood of the border
  have hnear : ∀ x ∈ F, ∀ᶠ y in 𝓝 x, y ∉ B ∧ 0 < (f y).re ∧
      (y ∈ X → (y ∈ W ↔ 0 < (f y).im) ∧ (f y = 1 → y ∈ F)) := fun x hx => by
    obtain ⟨hx1, hev⟩ := hfr x hx
    filter_upwards [hB.isOpen_compl.mem_nhds (Set.disjoint_right.1 hBF hx),
      (isOpen_lt continuous_const (Complex.continuous_re.comp hf.continuous)).mem_nhds
        (show 0 < (f x).re by simp [hx1]),
      eventually_nhdsWithin_iff.1 hev] with y hyB hyre hy
    exact ⟨hyB, hyre, fun hyX => ⟨(hy hyX).1, fun h1 => ⟨(hy hyX).2 h1,
      fun hyW => lt_irrefl (0 : ℝ) (by simpa [h1] using (hy hyX).1.1 hyW)⟩⟩⟩
  set U := interior {y | y ∉ B ∧ 0 < (f y).re ∧
    (y ∈ X → (y ∈ W ↔ 0 < (f y).im) ∧ (f y = 1 → y ∈ F))}
  have hFU : F ⊆ U := fun x hx => mem_interior_iff_mem_nhds.2 (hnear x hx)
  have hU : ∀ y ∈ U, y ∉ B ∧ 0 < (f y).re ∧
      (y ∈ X → (y ∈ W ↔ 0 < (f y).im) ∧ (f y = 1 → y ∈ F)) := fun y hy => (interior_subset hy :)
  obtain ⟨L, hLc, hFL, hLU⟩ := exists_compact_between hFc isOpen_interior hFU
  obtain ⟨L', hL'c, hLL', hL'U⟩ := exists_compact_between hLc isOpen_interior hLU
  -- the cut-off and the indicator of the part
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    (isOpen_interior (s := L')).isClosed_compl hLc.isClosed
    (Set.disjoint_left.2 fun y hy hyL => hy (hLL' hyL))
  have hsd : ∀ {Y : Set N}, Y ⊆ X → IsClosed (Y ∪ F) → IsClosed (Y \ interior L) := fun hY hc => by
    rw [show _ \ interior L = (_ ∪ F) ∩ (interior L)ᶜ from Set.ext fun y =>
      ⟨fun hy => ⟨Or.inl hy.1, hy.2⟩, fun hy => ⟨hy.1.resolve_right fun h => hy.2 (hFL h), hy.2⟩⟩]
    exact hc.inter isOpen_interior.isClosed_compl
  obtain ⟨σ, hσ0, hσ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    (hsd (Y := X \ W) sdiff_subset (IsClosed.union (by
      rw [show X \ W = X ∩ Gᶜ from Set.ext fun y => by simp [hWG]]
      exact hX.isClosed.inter hG.isClosed_compl) hFc.isClosed))
    (hsd hWX (by rw [union_sdiff_self, union_eq_right.2 subset_closure]; exact isClosed_closure))
    (Set.disjoint_left.2 fun y hy hy' => hy.1.2 hy'.1)
  -- on the transition away from the border the imaginary part is not small
  obtain ⟨η, hη, hη4, hηb⟩ : ∃ η, 0 < η ∧ η ≤ 1 / 4 ∧
      ∀ y ∈ (X ∩ L') \ interior L, η ≤ |(f y).im| := by
    have hK : IsCompact ((X ∩ L') \ interior L) := (hX.inter hL'c).diff isOpen_interior
    rcases ((X ∩ L') \ interior L).eq_empty_or_nonempty with he | hne
    · exact ⟨1 / 4, by norm_num, le_rfl, fun y hy => absurd hy (he ▸ notMem_empty y)⟩
    obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne
      (continuous_abs.comp (Complex.continuous_im.comp hf.continuous)).continuousOn
    refine ⟨min (1 / 4) |(f y₀).im|, lt_min (by norm_num) (abs_pos.2 fun h0 => hy₀.2 (hFL ?_)),
      min_le_left _ _, fun y hy => (min_le_right _ _).trans (hmin hy)⟩
    obtain ⟨-, hre, hX'⟩ := hU y₀ (hL'U hy₀.1.2)
    refine (hX' hy₀.1.1).2 (Complex.ext ?_ (by simpa using h0))
    have h1 := Complex.sq_norm (f y₀)
    rw [hn y₀ hy₀.1.1, Complex.normSq_apply, h0] at h1
    simp only [Complex.one_re]
    nlinarith
  set st : ℝ → ℝ := fun s => Real.smoothTransition ((s + η) / (2 * η)) with hst
  have hst1 : ∀ s, η ≤ s → st s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hst0 : ∀ s, s ≤ -η → st s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by positivity))
  refine ⟨fun y => χ y * st (f y).im + (1 - χ y) * σ y, ?_, ?_⟩
  · exact (χ.contMDiff.mul (((Real.smoothTransition.contDiff.comp
      ((contDiff_id.add contDiff_const).div_const _)).contMDiff).comp
        (Complex.imCLM.contMDiff.comp hf))).add ((contMDiff_const.sub χ.contMDiff).mul σ.contMDiff)
  -- off the neighbourhood the turn is the indicator
  have houtW : ∀ y ∈ X, y ∉ interior L → (y ∈ W → σ y = 1 ∧ (χ y ≠ 0 → st (f y).im = 1)) ∧
      (y ∉ W → σ y = 0 ∧ (χ y ≠ 0 → st (f y).im = 0)) := fun y hyX hyL => by
    have hχy : χ y ≠ 0 → y ∈ L' := fun h => interior_subset <|
      by_contra fun h' => h (hχ0.self_of_nhdsSet _ h')
    refine ⟨fun hy => ⟨hσ1.self_of_nhdsSet _ ⟨hy, hyL⟩, fun h => hst1 _ ?_⟩,
      fun hy => ⟨hσ0.self_of_nhdsSet _ ⟨⟨hyX, hy⟩, hyL⟩, fun h => hst0 _ ?_⟩⟩
    · have hpos := ((hU y (hL'U (hχy h))).2.2 hyX).1.1 hy
      simpa [abs_of_pos hpos] using hηb y ⟨⟨hyX, hχy h⟩, hyL⟩
    · have hnon : (f y).im ≤ 0 := not_lt.1 fun h' =>
        hy (((hU y (hL'U (hχy h))).2.2 hyX).1.2 h')
      have := hηb y ⟨⟨hyX, hχy h⟩, hyL⟩
      rw [abs_of_nonpos hnon] at this
      linarith
  refine ⟨fun y hy => ?_, fun y hy hyB => ?_⟩
  · by_cases hyL : y ∈ interior L
    · have hχy : χ y = 1 := hχ1.self_of_nhdsSet _ (interior_subset hyL)
      obtain ⟨-, hre, hX'⟩ := hU y (hLU (interior_subset hyL))
      refine iff_of_false ?_ fun h => h.2 ((hX' hy).2 h.1)
      simp only [hχy, one_mul, sub_self, zero_mul, add_zero]
      have harg : |(f y).arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
      have hπ := Real.pi_pos
      obtain ⟨ha1, ha2⟩ := abs_lt.1 harg
      have hr1 : -(1 / 4) < (f y).arg / (2 * π) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      have hr2 : (f y).arg / (2 * π) < 1 / 4 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      have hm : Monotone st := fun a b hab => Real.smoothTransition.monotone (by gcongr)
      have h12 : st 0 = 1 / 2 := by
        simp only [hst, zero_add]
        rw [show η / (2 * η) = 1 / 2 by field_simp, Real.smoothTransition]
        have h0 := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
        norm_num
        field_simp
        ring
      refine mul_exp_ne_one (hn y hy) ?_ ?_
      · rcases lt_or_ge (f y).im 0 with hlt | hge
        · exact (div_neg_of_neg_of_pos (Complex.arg_neg_iff.2 hlt) (by positivity)).trans_le
            (Real.smoothTransition.nonneg _)
        · exact hr2.trans_le (by have := hm hge; rw [h12] at this; linarith)
      · rcases lt_or_ge (f y).im 0 with hlt | hge
        · have := hm hlt.le; rw [h12] at this; linarith
        · rcases hge.lt_or_eq with hgt | heq
          · have : 0 < (f y).arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hge)
              fun e => hgt.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
            linarith [Real.smoothTransition.le_one (((f y).im + η) / (2 * η)),
              div_pos this (by positivity : (0:ℝ) < 2 * π)]
          · rw [← heq, h12]; linarith
    · obtain ⟨h1, h0⟩ := houtW y hy hyL
      have hyF : y ∉ F := fun h => hyL (hFL h)
      suffices hH : (Circle.exp (-(2 * π * (χ y * st (f y).im + (1 - χ y) * σ y))) : ℂ) = 1 by
        simp only [hH, mul_one]
        exact ⟨fun h => ⟨h, hyF⟩, And.left⟩
      rw [Circle.coe_eq_one, Circle.exp_eq_one]
      by_cases hyW : y ∈ W
      · refine ⟨-1, ?_⟩
        rcases eq_or_ne (χ y) 0 with hc | hc
        · simp [hc, (h1 hyW).1]
        · simp [(h1 hyW).1, (h1 hyW).2 hc]
      · refine ⟨0, ?_⟩
        rcases eq_or_ne (χ y) 0 with hc | hc
        · simp [hc, (h0 hyW).1]
        · simp [(h0 hyW).1, (h0 hyW).2 hc]
  · have hyU : y ∉ U := fun hyU => by
      obtain ⟨hb, -, hX'⟩ := hU y hyU
      exact hyB.elim hb fun h => h.2 ((hX' hy).2 h.1)
    have hyL' : y ∈ (interior L')ᶜ := fun h => hyU (hL'U (interior_subset h))
    have hyL : y ∉ interior L := fun h => hyU (hLU (interior_subset h))
    have hχy : ∀ᶠ z in 𝓝 y, χ z = 0 := hχ0.filter_mono (nhds_le_nhdsSet hyL')
    by_cases hyW : y ∈ W
    · refine Or.inl ⟨hyW, ?_⟩
      filter_upwards [hχy, hσ1.filter_mono
        (nhds_le_nhdsSet (show y ∈ W \ interior L from ⟨hyW, hyL⟩))] with z hz hz'
      simp [hz, hz']
    · refine Or.inr ⟨hyW, ?_⟩
      filter_upwards [hχy, hσ0.filter_mono
        (nhds_le_nhdsSet (show y ∈ (X \ W) \ interior L from ⟨⟨hy, hyW⟩, hyL⟩))] with z hz hz'
      simp [hz, hz']

end Sutured

end Canon

end
