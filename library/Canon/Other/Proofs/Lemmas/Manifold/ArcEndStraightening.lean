import Canon.Other.Proofs.Knot.Manifold.ProperLink
import Canon.Other.Proofs.Lemmas.Analysis.ConvexEntry
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Window
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Straightening the start of a family of arcs

A smooth family of arcs that start at one boundary point, not tangent to the boundary, is deformed,
inside a small neighbourhood of the point and with the start fixed, to a family whose members all
start along one straight segment of the chart.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M]

/-- The velocity within a set of a curve in a chart is zero if that of the curve is. -/
lemma derivWithin_extChartAt_comp_eq_zero {x : M} {γ : ℝ → M} {S : Set ℝ} {t : ℝ}
    (hu : UniqueMDiffWithinAt 𝓘(ℝ) S t) (hx : γ t ∈ (extChartAt J x).source)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) J γ S t)
    (h : mfderivWithin 𝓘(ℝ) J γ S t (1 : ℝ) = 0) :
    derivWithin (extChartAt J x ∘ γ) S t = 0 := by
  have hκ : MDifferentiableAt J 𝓘(ℝ, E) (extChartAt J x) (γ t) :=
    (contMDiffAt_extChartAt' (n := ∞) (by simpa using hx)).mdifferentiableAt (by simp)
  show fderivWithin ℝ (extChartAt J x ∘ γ) S t (1 : ℝ) = 0
  rw [← mfderivWithin_eq_fderivWithin, mfderiv_comp_mfderivWithin t hκ hγ hu]
  exact (congrArg (mfderiv J 𝓘(ℝ, E) (extChartAt J x) (γ t)) h).trans (map_zero _)

omit [IsManifold J ∞ M] in
/-- The velocity of a curve at its start, read in the chart there. -/
lemma mfderivWithin_eq_derivWithin_extChartAt {x : M} {γ : ℝ → M} {S : Set ℝ} (h0 : γ 0 = x)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) J γ S 0) :
    (mfderivWithin 𝓘(ℝ) J γ S 0 (1 : ℝ) : E) = derivWithin (extChartAt J x ∘ γ) S 0 := by
  rw [hγ.mfderivWithin]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, h0, modelWithCornersSelf_coe, range_id,
    inter_univ, preimage_id_eq, id_eq]
  exact (fderivWithin_derivWithin :
    fderivWithin ℝ (extChartAt J x ∘ γ) S 0 1 = derivWithin (extChartAt J x ∘ γ) S 0)

/-- A family of arcs that start at `p` without being tangent to the boundary has a uniform length
below which it can be deformed, near `p` and with the start fixed, until all its members start on
one segment of the chart. -/
theorem exists_arc_start_straightening {f : ℝ × ℝ → M} {p : M}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ f (univ ×ˢ Icc 0 1)) (h0 : ∀ u, f (u, 0) = p)
    (hp : J.IsBoundaryPoint p) (hint : ∀ u, ∀ t ∈ Ioo (0 : ℝ) 1, J.IsInteriorPoint (f (u, t)))
    (hnt : ∀ u, ¬IsTangentToBoundary J p
      (mfderivWithin 𝓘(ℝ) J (fun t => f (u, t)) (Icc 0 1) 0 (1 : ℝ))) :
    ∃ η₁ ∈ Ioo (0 : ℝ) (1 / 2), ∀ V ∈ 𝓝 p, ∃ η ∈ Ioc 0 η₁, ∃ F : ℝ → ℝ × ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ (fun q : ℝ × ℝ × ℝ => F q.1 q.2)
        (univ ×ˢ (univ ×ˢ Icc 0 1)) ∧
      (∀ u, ∀ t ∈ Icc (0 : ℝ) 1, F 0 (u, t) = f (Real.smoothTransition u, t)) ∧
      (∀ s u t, η ≤ t → F s (u, t) = f (Real.smoothTransition u, t)) ∧
      (∀ s u, F s (u, 0) = p) ∧
      (∀ u v t, t ≤ η / 4 → F 1 (u, t) = F 1 (v, t)) ∧
      (∀ s u, ∀ t ∈ Icc 0 η, F s (u, t) ∈ V) ∧
      (∀ s u, ∀ t ∈ Ioc 0 η, J.IsInteriorPoint (F s (u, t))) ∧
      (∀ s u, ∀ t ∈ Icc 0 η,
        mfderivWithin 𝓘(ℝ) J (fun t => F s (u, t)) (Icc 0 1) t (1 : ℝ) ≠ 0) ∧
      (∀ s u, ¬IsTangentToBoundary J p
        (mfderivWithin 𝓘(ℝ) J (fun t => F s (u, t)) (Icc 0 1) 0 (1 : ℝ))) ∧
      ∀ s u, InjOn (fun t => F s (u, t)) (Icc 0 η₁) := by
  set κ := extChartAt J p with hκ
  set R := range J
  have hR : Convex ℝ R := J.convex_range
  set y := κ p with hy
  have hpS : p ∈ κ.source := mem_extChartAt_source p
  have hyR : y ∈ R := extChartAt_target_subset_range p (κ.map_source hpS)
  have hyi : y ∉ interior R := fun h =>
    (J.isBoundaryPoint_iff_not_isInteriorPoint p).1 hp h
  obtain ⟨l, hl⟩ := geometric_hahn_banach_point_open hR.interior isOpen_interior hyi
  -- the family in the chart
  set c : ℝ × ℝ → E := fun q => κ (f q) with hc
  set I01 : Set (ℝ × ℝ) := univ ×ˢ Icc 0 1
  obtain ⟨U, hU, hUsub⟩ : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ U ∩ I01 = I01 ∩ f ⁻¹' κ.source := by
    obtain ⟨U, hU, h⟩ := continuousOn_iff'.1 hf.continuousOn _ (isOpen_extChartAt_source (I := J) p)
    exact ⟨U, hU, by rw [← h, inter_comm]⟩
  have hUf : ∀ q ∈ U ∩ I01, f q ∈ κ.source := fun q hq => (hUsub.subset hq).2
  have hU0 : ∀ u, ((u, 0) : ℝ × ℝ) ∈ U := fun u =>
    (hUsub.symm.subset ⟨show ((u, 0) : ℝ × ℝ) ∈ I01 by simp [I01],
      show f (u, 0) ∈ κ.source by rw [h0]; exact hpS⟩).1
  have hcs : ContDiffOn ℝ ∞ c (U ∩ I01) := fun q hq => contMDiffWithinAt_iff_contDiffWithinAt.1
    ((contMDiffAt_extChartAt' (by simpa [κ] using hUf q hq)).comp_contMDiffWithinAt q
      ((hf q hq.2).mono inter_subset_right))
  have hud : UniqueDiffOn ℝ (U ∩ I01) := by
    rw [inter_comm]
    exact (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)).inter hU
  set dc : ℝ × ℝ → E := fun q => fderivWithin ℝ c (U ∩ I01) q (0, 1) with hdc
  have hdcc : ContinuousOn dc (U ∩ I01) :=
    ((hcs.continuousOn_fderivWithin hud (by simp)).clm_apply continuousOn_const)
  have hslice : ∀ u t, ((u, t) : ℝ × ℝ) ∈ U ∩ I01 →
      HasDerivWithinAt (fun t => c (u, t)) (dc (u, t)) (Icc 0 1) t := fun u t hq => by
    have h1 := ((hcs.differentiableOn (by simp)) _ hq).hasFDerivWithinAt
    have hmem : (fun t => ((u, t) : ℝ × ℝ)) ⁻¹' U ∈ 𝓝 t :=
      (hU.preimage (by fun_prop)).mem_nhds hq.1
    refine (hasDerivWithinAt_inter hmem).1 ?_
    exact h1.comp_hasDerivWithinAt t ((hasDerivWithinAt_const t _ u).prodMk
      (hasDerivWithinAt_id t _))
      fun r hr => ⟨hr.2, mem_univ _, hr.1⟩
  have hcy : ∀ u, c (u, 0) = y := fun u => by simp [hc, h0, hy]
  -- all starts point inwards
  have hinw : ∀ u, dc (u, 0) ∈ inwardDirections R y := fun u => by
    have hq : ((u, 0) : ℝ × ℝ) ∈ U ∩ I01 := ⟨hU0 u, by simp [I01]⟩
    have hd := hslice u 0 hq
    have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), ((u, t) : ℝ × ℝ) ∈ U ∧ t ∈ Ioo (0 : ℝ) 1 :=
      Eventually.and (nhdsWithin_le_nhds ((hU.preimage (f := fun t => ((u, t) : ℝ × ℝ))
        (by fun_prop)).mem_nhds hq.1)) (Ioo_mem_nhdsGT one_pos)
    refine mem_inwardDirections_of_entering hR ?_ hyR (γ := fun t => c (u, t)) (hcy u)
      (hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE one_pos)) ?_ ?_
    · obtain ⟨t, ht, htI⟩ := hnear.exists
      exact ⟨_, (Skein.isInteriorPoint_iff_extChartAt
        (hUf _ ⟨ht, mem_univ _, Ioo_subset_Icc_self htI⟩)).1 (hint u t htI)⟩
    · exact hnear.mono fun t ht => (Skein.isInteriorPoint_iff_extChartAt
        (hUf _ ⟨ht.1, mem_univ _, Ioo_subset_Icc_self ht.2⟩)).1 (hint u t ht.2)
    · intro hv
      refine hnt u ?_
      have hm : MDifferentiableWithinAt 𝓘(ℝ) J (fun t => f (u, t)) (Icc 0 1) 0 :=
        ((hf.comp ((contDiff_prodMk_right u).contMDiff.contMDiffOn)
          fun t ht => ⟨mem_univ _, ht⟩) 0 (by simp)).mdifferentiableWithinAt (by simp)
      have he : (mfderivWithin 𝓘(ℝ) J (fun t => f (u, t)) (Icc 0 1) 0 (1 : ℝ) : E) = dc (u, 0) :=
        (mfderivWithin_eq_derivWithin_extChartAt (h0 u) hm).trans
          (hd.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 (by simp)))
      show _ ∈ tangentConeAt ℝ (frontier R) y
      rwa [he]
  -- one slow inward direction
  have hlpos : ∀ u, 0 < l (dc (u, 0)) := fun u =>
    apply_pos_of_mem_inwardDirections hl (hinw u)
  obtain ⟨u₀, -, hmin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_isMinOn (by simp)
    (f := fun u => l (dc (u, 0))) ((l.continuous.comp_continuousOn hdcc).comp
      (Continuous.prodMk continuous_id continuous_const).continuousOn
      fun u _ => ⟨hU0 u, by simp [I01]⟩)
  set a : E := (1 / 2 : ℝ) • dc (u₀, 0) with ha
  have haI : a ∈ inwardDirections R y := inwardDirections.smul (hinw u₀) one_half_pos
  have hla : 0 < l a := apply_pos_of_mem_inwardDirections hl haI
  have hlt : ∀ u ∈ Icc (0 : ℝ) 1, l a < l (dc (u, 0)) := fun u hu => by
    have : l (dc (u₀, 0)) ≤ l (dc (u, 0)) := hmin hu
    rw [ha, map_smul, smul_eq_mul]
    linarith [hlpos u₀]
  -- a uniform length
  have tube : ∀ {g : ℝ × ℝ → E}, ContinuousOn g (U ∩ I01) → ∀ {W : Set E}, IsOpen W →
      (∀ u ∈ Icc (0 : ℝ) 1, g (u, 0) ∈ W) → ∃ η : ℝ, 0 < η ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 η,
        ((u, t) : ℝ × ℝ) ∈ U ∩ I01 ∧ g (u, t) ∈ W := by
    intro g hg W hW hgW
    have hev : ∀ u ∈ Icc (0 : ℝ) 1, {q | q ∈ U ∩ I01 ∧ g q ∈ W} ∈ 𝓝 u ×ˢ 𝓝[Icc 0 1] (0 : ℝ) :=
      fun u hu => by
      rw [show 𝓝 u ×ˢ 𝓝[Icc 0 1] (0 : ℝ) = 𝓝[I01] ((u, 0) : ℝ × ℝ) by
        rw [nhdsWithin_prod_eq, nhdsWithin_univ]]
      have hmem : U ∩ I01 ∈ 𝓝[I01] ((u, 0) : ℝ × ℝ) :=
        inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (hU0 u))) self_mem_nhdsWithin
      exact inter_mem hmem (((hg _ ⟨hU0 u, by simp [I01]⟩).mono_of_mem_nhdsWithin hmem)
        (hW.mem_nhds (hgW u hu)))
    obtain ⟨A, hA, B, hB, hAB⟩ :=
      mem_prod_iff.1 (isCompact_Icc.mem_nhdsSet_prod_of_forall hev)
    rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one] at hB
    obtain ⟨η, hη, hηB⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hB
    exact ⟨η, hη, fun u hu t ht => hAB ⟨subset_of_mem_nhdsSet hA hu, hηB ht⟩⟩
  obtain ⟨η₁, hη₁, hgood⟩ : ∃ η₁ ∈ Ioo (0 : ℝ) (1 / 2), ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 η₁,
      ((u, t) : ℝ × ℝ) ∈ U ∩ I01 ∧ l a < l (dc (u, t)) := by
    obtain ⟨η, hη, h⟩ := tube hdcc (isOpen_lt continuous_const l.continuous) hlt
    exact ⟨min η (1 / 4), ⟨lt_min hη (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
      fun u hu t ht => h u hu t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩⟩
  refine ⟨η₁, hη₁, fun V hV => ?_⟩
  have hη₁1 : η₁ < 1 := by linarith [hη₁.2]
  -- where the deformation takes place
  have hVt : κ.target ∩ κ.symm ⁻¹' V ∈ 𝓝[R] y :=
    inter_mem (extChartAt_target_mem_nhdsWithin p) (mem_nhdsWithin_of_mem_nhds
      ((continuousAt_extChartAt_symm'' (mem_extChartAt_target p)).preimage_mem_nhds
        (by rwa [extChartAt_to_inv])))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hVt
  obtain ⟨τ, hτ, hτa⟩ := id haI
  obtain ⟨η₂, hη₂, hnear⟩ := tube hcs.continuousOn (Metric.isOpen_ball (x := y) (ε := r))
    fun u _ => by rw [hcy]; exact Metric.mem_ball_self hr
  obtain ⟨η, hη, hηη₁, hητ, hηη₂, hηr⟩ :
      ∃ η : ℝ, 0 < η ∧ η < η₁ ∧ η ≤ τ ∧ η ≤ η₂ ∧ η * ‖a‖ < r := by
    refine ⟨min (min (η₁ / 2) τ) (min η₂ (r / (2 * (‖a‖ + 1)))), ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min (by linarith [hη₁.1]) hτ) (lt_min hη₂ (by positivity))
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith [hη₁.1])
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · calc _ ≤ r / (2 * (‖a‖ + 1)) * ‖a‖ := by
            gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
        _ < r := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg a]
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  set b : ℝ → ℝ := fun t => 1 - σ (4 * t / η - 1) with hb
  have hbs : ContDiff ℝ ∞ b := contDiff_const.sub (hσs.comp (by fun_prop))
  have hb1 : ∀ t, t ≤ η / 4 → b t = 1 := fun t ht => by
    have : 4 * t / η - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hη]; linarith
    simp [hb, σ, Real.smoothTransition.zero_of_nonpos this]
  have hb0 : ∀ t, η / 2 ≤ t → b t = 0 := fun t ht => by
    have : 1 ≤ 4 * t / η - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ hη]; linarith
    simp [hb, σ, Real.smoothTransition.one_of_one_le this]
  have hbI : ∀ t, b t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨sub_nonneg.2 (hσ _).2, sub_le_self _ (hσ _).1⟩
  have hbm : Antitone b := fun x x' h => sub_le_sub_left (Real.smoothTransition.monotone
    (by gcongr)) 1
  set K : ℝ → ℝ → ℝ := fun s t => σ s * b t with hK
  have hKI : ∀ s t, K s t ∈ Icc (0 : ℝ) 1 := fun s t =>
    ⟨mul_nonneg (hσ s).1 (hbI t).1, mul_le_one₀ (hσ s).2 (hbI t).1 (hbI t).2⟩
  set ρ : ℝ → ℝ × ℝ → E := fun s q =>
    c (σ q.1, q.2) + K s q.2 • (y + q.2 • a - c (σ q.1, q.2)) with hρ
  have hρc : ∀ s u t, η / 2 ≤ t → ρ s (u, t) = c (σ u, t) := fun s u t ht => by
    simp [hρ, hK, hb0 t ht]
  have hρ0 : ∀ s u, ρ s (u, 0) = y := fun s u => by simp [hρ, hcy]
  have hcU : ∀ u, ∀ t ∈ Icc 0 η₁, ((σ u, t) : ℝ × ℝ) ∈ U ∩ I01 := fun u t ht =>
    (hgood _ (hσ u) t ht).1
  -- the deformed family stays in the chart
  have hsegI : ∀ t ∈ Ioc 0 η, y + t • a ∈ interior R := fun t ht =>
    mem_interior_of_le hR hyR hτa ht.1 (ht.2.trans hητ)
  have hin : ∀ s u, ∀ t ∈ Ioc 0 η, ρ s (u, t) ∈ interior R := fun s u t ht => by
    have hu := hcU u t ⟨ht.1.le, ht.2.trans hηη₁.le⟩
    exact hR.interior.add_smul_sub_mem ((Skein.isInteriorPoint_iff_extChartAt (hUf _ hu)).1
      (hint _ t ⟨ht.1, by linarith [ht.2]⟩)) (hsegI t ht) (hKI s t)
  have hρt : ∀ s u, ∀ t ∈ Icc 0 η, ρ s (u, t) ∈ κ.target ∩ κ.symm ⁻¹' V := fun s u t ht => by
    refine hball ⟨(convex_ball y r).add_smul_sub_mem
      (hnear _ (hσ u) t ⟨ht.1, ht.2.trans hηη₂⟩).2 ?_ (hKI s t), ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg a)) hηr
    · rcases ht.1.eq_or_lt with rfl | h
      · rw [hρ0]; exact hyR
      · exact interior_subset (hin s u t ⟨h, ht.2⟩)
  have hρT : ∀ s u, ∀ t ∈ Icc 0 η₁, ρ s (u, t) ∈ κ.target := fun s u t ht => by
    rcases le_or_gt t η with h | h
    · exact (hρt s u t ⟨ht.1, h⟩).1
    · rw [hρc s u t (by linarith)]; exact κ.map_source (hUf _ (hcU u t ht))
  set F : ℝ → ℝ × ℝ → M := fun s q => if q.2 < η then κ.symm (ρ s q) else f (σ q.1, q.2) with hF
  have hFf : ∀ s u t, η / 2 ≤ t → F s (u, t) = f (σ u, t) := fun s u t ht => by
    simp only [hF]
    split_ifs with h
    · rw [hρc s u t ht]
      exact κ.left_inv (hUf _ (hcU u t ⟨by linarith, by linarith⟩))
    · rfl
  have hFρ : ∀ s u, ∀ t ∈ Icc 0 η₁, F s (u, t) = κ.symm (ρ s (u, t)) := fun s u t ht => by
    rcases lt_or_ge t η with h | h
    · simp [hF, h]
    · rw [hFf s u t (by linarith), hρc s u t (by linarith)]
      exact (κ.left_inv (hUf _ (hcU u t ht))).symm
  have hκF : ∀ s u, ∀ t ∈ Icc 0 η₁, κ (F s (u, t)) = ρ s (u, t) := fun s u t ht => by
    rw [hFρ s u t ht, κ.right_inv (hρT s u t ht)]
  set S₃ : Set (ℝ × ℝ × ℝ) := univ ×ˢ (univ ×ˢ Icc 0 1)
  have hFs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ (fun q : ℝ × ℝ × ℝ => F q.1 q.2) S₃ := by
    intro q hq
    rcases lt_or_ge q.2.2 η with h | h
    · have hnb : {r : ℝ × ℝ × ℝ | r.2.2 < η} ∈ 𝓝 q :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds h
      refine (contMDiffWithinAt_inter hnb).1 ?_
      refine ContMDiffWithinAt.congr ?_ (f := fun r : ℝ × ℝ × ℝ => κ.symm (ρ r.1 r.2))
        (fun r hr => by simp [hF, show r.2.2 < η from hr.2]) (by simp [hF, h])
      refine (contMDiffOn_extChartAt_symm p).comp ?_ (fun r hr => hρT _ _ _
        ⟨hr.1.2.2.1, (show r.2.2 < η from hr.2).le.trans hηη₁.le⟩) q ⟨hq, h⟩
      refine ContDiffOn.contMDiffOn ?_
      have hc' : ContDiffOn ℝ ∞ (fun r : ℝ × ℝ × ℝ => c (σ r.2.1, r.2.2))
          (S₃ ∩ {r | r.2.2 < η}) :=
        hcs.comp ((hσs.comp contDiff_snd.fst).prodMk contDiff_snd.snd).contDiffOn
          fun r hr => hcU _ _ ⟨hr.1.2.2.1, (show r.2.2 < η from hr.2).le.trans hηη₁.le⟩
      exact hc'.add (((hσs.comp contDiff_fst).mul (hbs.comp contDiff_snd.snd)).contDiffOn.smul
        ((contDiff_const.add (contDiff_snd.snd.smul contDiff_const)).contDiffOn.sub hc'))
    · have hnb : {r : ℝ × ℝ × ℝ | η / 2 < r.2.2} ∈ 𝓝 q :=
        (isOpen_lt continuous_const (by fun_prop)).mem_nhds (show η / 2 < q.2.2 by linarith)
      refine (contMDiffWithinAt_inter hnb).1 ?_
      refine ContMDiffWithinAt.congr ?_ (f := fun r : ℝ × ℝ × ℝ => f (σ r.2.1, r.2.2))
        (fun r hr => hFf _ _ _ (le_of_lt hr.2)) (hFf _ _ _ (by linarith))
      exact hf.comp ((hσs.comp contDiff_snd.fst).prodMk contDiff_snd.snd).contMDiff.contMDiffOn
        (fun r hr => ⟨mem_univ _, hr.1.2.2⟩) q ⟨hq, (show η / 2 < q.2.2 by linarith)⟩
  -- velocities in the chart
  have hgrow : ∀ u, MonotoneOn (fun t => l (c (σ u, t)) - t * l a) (Icc 0 η₁) := fun u => by
    have hd : ∀ t ∈ Icc 0 η₁, HasDerivWithinAt (fun t => l (c (σ u, t)) - t * l a)
        (l (dc (σ u, t)) - 1 * l a) (Icc 0 η₁) t := fun t ht =>
      ((l.hasFDerivAt.comp_hasDerivWithinAt t ((hslice _ _ (hcU u t ht)).mono
        (Icc_subset_Icc le_rfl hη₁1.le))).sub ((hasDerivWithinAt_id t _).mul_const (l a)))
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 η₁)
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset) fun t ht => ?_
    rw [one_mul]
    linarith [(hgood _ (hσ u) t (interior_subset ht)).2]
  have hslope : ∀ s u, ∀ t ∈ Icc 0 η₁, ∃ d, HasDerivWithinAt (fun t => ρ s (u, t)) d (Icc 0 1) t ∧
      l a ≤ l d ∧ (t = 0 → d ∈ inwardDirections R y) := fun s u t ht => by
    have h1 := hslice _ _ (hcU u t ht)
    have h2 : HasDerivWithinAt (K s) (σ s * deriv b t) (Icc 0 1) t :=
      (((hbs.differentiable (by simp) t).hasDerivAt).const_mul (σ s)).hasDerivWithinAt
    have h3 : HasDerivWithinAt (fun t => y + t • a - c (σ u, t)) ((1 : ℝ) • a - dc (σ u, t))
        (Icc 0 1) t := (((hasDerivWithinAt_id t _).smul_const a).const_add y).sub h1
    refine ⟨_, h1.add (h2.smul h3), ?_, fun h => ?_⟩
    · have hg : l y + t * l a - l (c (σ u, t)) ≤ 0 := by
        have := hgrow u (left_mem_Icc.2 hη₁.1.le) ht ht.1
        simp only [hcy, zero_mul, sub_zero] at this
        linarith
      simp only [map_add, map_smul, map_sub, smul_eq_mul, one_smul]
      nlinarith [(hgood _ (hσ u) t ht).2, hKI s t |>.1, hKI s t |>.2,
        mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (hσ s).1 (hbm.deriv_nonpos (x := t))) hg]
    · subst h
      rw [hcy, zero_smul, add_zero, sub_self, smul_zero, add_zero, one_smul]
      exact (convex_inwardDirections hR hyR).add_smul_sub_mem (hinw _) haI (hKI s 0)
  have hev : ∀ s u, ∀ t ∈ Icc 0 η, κ ∘ (fun t => F s (u, t)) =ᶠ[𝓝[Icc 0 1] t]
      fun t => ρ s (u, t) := fun s u t ht => by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (ht.2.trans_lt hηη₁))] with r hr hr'
    exact hκF s u r ⟨hr.1, le_of_lt hr'⟩
  have hFd : ∀ s u, ∀ t ∈ Icc (0 : ℝ) 1,
      MDifferentiableWithinAt 𝓘(ℝ) J (fun t => F s (u, t)) (Icc 0 1) t := fun s u t ht =>
    (hFs.comp (f := fun t => ((s, u, t) : ℝ × ℝ × ℝ))
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contMDiff.contMDiffOn
      (fun r hr => ⟨mem_univ _, mem_univ _, hr⟩) t ht).mdifferentiableWithinAt (by simp)
  refine ⟨η, ⟨hη, hηη₁.le⟩, F, hFs, fun u t ht => ?_, fun s u t ht => hFf s u t (by linarith),
    fun s u => ?_, fun u v t ht => ?_, fun s u t ht => ?_, fun s u t ht => ?_,
    fun s u t ht h => ?_, fun s u => ?_, fun s u => ?_⟩
  · rcases lt_or_ge t η with h | h
    · rw [hFρ 0 u t ⟨ht.1, by linarith⟩]
      simp only [hρ, hK, σ, Real.smoothTransition.zero, zero_mul, zero_smul, add_zero]
      exact κ.left_inv (hUf _ (hcU u t ⟨ht.1, by linarith⟩))
    · exact hFf 0 u t (by linarith)
  · rw [hFρ s u 0 (left_mem_Icc.2 hη₁.1.le), hρ0, hy]
    exact κ.left_inv hpS
  · simp [hF, show t < η by linarith, hρ, hK, σ, hb1 t ht, add_sub_cancel]
  · rw [hFρ s u t ⟨ht.1, ht.2.trans hηη₁.le⟩]
    exact (hρt s u t ht).2
  · have ht' : t ∈ Icc 0 η₁ := ⟨ht.1.le, ht.2.trans hηη₁.le⟩
    rw [Skein.isInteriorPoint_iff_extChartAt
      (show F s (u, t) ∈ κ.source by rw [hFρ s u t ht']; exact κ.map_target (hρT s u t ht')),
      hκF s u t ht']
    exact hin s u t ht
  · obtain ⟨d, hd, hld, -⟩ := hslope s u t ⟨ht.1, ht.2.trans hηη₁.le⟩
    have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    have hz := derivWithin_extChartAt_comp_eq_zero (x := p)
      ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht1)
      (show F s (u, t) ∈ κ.source by
        rw [hFρ s u t ⟨ht.1, ht.2.trans hηη₁.le⟩]
        exact κ.map_target (hρT s u t ⟨ht.1, ht.2.trans hηη₁.le⟩)) (hFd s u t ht1) h
    rw [(hev s u t ht).derivWithin_eq ((hev s u t ht).self_of_nhdsWithin ht1),
      hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht1)] at hz
    rw [hz, map_zero] at hld
    linarith
  · obtain ⟨d, hd, -, hd0⟩ := hslope s u 0 (left_mem_Icc.2 hη₁.1.le)
    have hF0 : F s (u, 0) = p := by
      rw [hFρ s u 0 (left_mem_Icc.2 hη₁.1.le), hρ0, hy]
      exact κ.left_inv hpS
    show ¬_ ∈ tangentConeAt ℝ (frontier R) y
    rw [mfderivWithin_eq_derivWithin_extChartAt (J := J) hF0 (hFd s u 0 (by simp))]
    show derivWithin (κ ∘ fun t => F s (u, t)) (Icc 0 1) 0 ∉ _
    have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have he := hev s u 0 (left_mem_Icc.2 hη.le)
    rw [he.derivWithin_eq (he.self_of_nhdsWithin h0I),
      hd.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 h0I)]
    exact notMem_tangentConeAt_frontier hR hyR hyi (hd0 rfl)
  · intro t ht t' ht' h
    have hmono : StrictMonoOn (fun t => l (ρ s (u, t))) (Icc 0 η₁) := by
      choose! d hd hld _hd0 using hslope s u
      have hdl : ∀ r ∈ Icc 0 η₁, HasDerivWithinAt (fun t => l (ρ s (u, t))) (l (d r))
          (Icc 0 η₁) r := fun r hr => l.hasFDerivAt.comp_hasDerivWithinAt r
        ((hd r hr).mono (Icc_subset_Icc le_rfl hη₁1.le))
      exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 η₁)
        (fun r hr => (hdl r hr).continuousWithinAt)
        (fun r hr => (hdl r (interior_subset hr)).mono interior_subset)
        fun r hr => hla.trans_le (hld r (interior_subset hr))
    refine hmono.injOn ht ht' ?_
    show l (ρ s (u, t)) = l (ρ s (u, t'))
    rw [← hκF s u t ht, ← hκF s u t' ht', show F s (u, t) = F s (u, t') from h]

end Canon
