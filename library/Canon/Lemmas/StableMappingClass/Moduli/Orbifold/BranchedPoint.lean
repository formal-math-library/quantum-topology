/-
The class of the fundamental cycle at the centre of a branched ball.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.PointClass

/-!
# The class at a branched point

A continuous map `φ` of the unit ball with the single point `0` over `φ 0` may fail to be
injective.  Suppose that arbitrarily close to `φ 0` there are points `x` over which the half ball
has finitely many sheets, each holomorphically lifted into the chart centred at `x`, with the
product of the number of sheets and the weight equal to `a`.  At such a point the fundamental
cycle is, by the point class of each sheet, the multiple `L / a` of the image of the orientation
of the ball, and by detection at points the same holds at `φ 0`.

## Main definitions

* `StableMappingClass.Moduli.HasSheets`: the points with sheets close to the centre.
* `StableMappingClass.Moduli.ballOrientation`: the orientation of the unit ball.

## Main results

* `StableMappingClass.Moduli.IsOrbifoldAtlas.exists_homologousRel_of_hasSheets`: the class.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology

universe u

noncomputable section

namespace StableMappingClass

open StableMappingClass.Moduli in
/-- A sum of chains which represent the orientation each at its point of a finite set and avoid
the other points is a fundamental chain of the set. -/
theorem IsOrientation.isOrientedFundamentalChain_sum {M : Type} [TopologicalSpace M] {n : ℕ}
    {O : singularChain M n → M → Prop} (hO : IsOrientation O) {F : Finset M}
    {B : singularChain M n} (hB : IsOrientedFundamentalChain O (F : Set M) B)
    {g : M → singularChain M n}
    (hg : ∀ b ∈ F, g b ∈ singularChainsIn M ((F : Set M) \ {b})ᶜ n ∧ O (g b) b) :
    IsOrientedFundamentalChain O (F : Set M) (∑ b ∈ F, g b) := by
  classical
  refine ⟨?_, fun u hu => ?_⟩
  · rw [map_sum]
    refine Submodule.sum_mem _ fun b hb => ?_
    refine singularChainsIn_mono (fun v hv hvF => hv.1 ⟨hvF, hv.2⟩) _ (mem_singularChainsIn_inter
      (singularChainBoundary_mem_singularChainsIn (hg b hb).1)
      (boundary_mem_of_homologousRel (S := ({b}ᶜ : Set M))
        (singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 hb)) _ hB.1)
        (hO.homologousRel (hB.2 b hb) (hg b hb).2)))
  · rw [← Finset.add_sum_erase F g (Finset.mem_coe.1 hu)]
    refine hO.of_homologousRel (hg u hu).2 ⟨0, ∑ b ∈ F.erase u, g b,
      Submodule.sum_mem _ fun b hb => singularChainsIn_mono (fun v hv hvu => ?_) _
        (hg b (Finset.mem_of_mem_erase hb)).1, by rw [map_zero]; abel⟩
    rw [mem_singleton_iff.1 hvu] at hv
    exact hv ⟨hu, fun h => Finset.ne_of_mem_erase hb (mem_singleton_iff.1 h).symm⟩

end StableMappingClass

namespace StableMappingClass.Moduli

variable {d : ℕ}

/-- Arbitrarily close to `φ 0` there is a point `x` whose preimages in the closed half ball are
the centres of finitely many open embedded sheets with holomorphic lifts into the chart at `x`,
their number times the weight of `x` being `a`. -/
def HasSheets {X : Type u} [TopologicalSpace X] (weight : X → ℕ) (chart : X → OrbifoldChart d X)
    (φ : Metric.ball (0 : Fin d → ℂ) 1 → X) (a : ℕ) : Prop :=
  ∀ O : Set X, IsOpen O → φ ⟨0, Metric.mem_ball_self one_pos⟩ ∈ O →
    ∃ x ∈ O, ∃ F : Finset (Metric.ball (0 : Fin d → ℂ) 1),
      (∀ b, b ∈ F ↔ φ b = x ∧ ‖(b : Fin d → ℂ)‖ ≤ 1 / 2) ∧ a = F.card * weight x ∧
        ∀ b ∈ F, ∃ (U : Set (Fin d → ℂ)) (hU : U ⊆ Metric.ball 0 1), IsOpen U ∧ ↑b ∈ U ∧
          IsOpenEmbedding (fun v : U => φ ⟨v, hU v.2⟩) ∧
            ∃ f : (Fin d → ℂ) → (Fin d → ℂ), DifferentiableOn ℂ f U ∧
              MapsTo f U (chart x).source ∧ ∀ v (hv : v ∈ U), (chart x).toFun (f v) = φ ⟨v, hU hv⟩

/-- The complex orientation of the unit ball. -/
def ballOrientation (d : ℕ) :
    singularChain (Metric.ball (0 : Fin d → ℂ) 1) (2 * d) → Metric.ball (0 : Fin d → ℂ) 1 → Prop :=
  (ballChart (d := d) id IsOpenEmbedding.id).orientation

/-- The orientation of the unit ball is an orientation. -/
theorem isOrientation_ballOrientation (d : ℕ) : IsOrientation (ballOrientation d) :=
  (ballChart (d := d) id IsOpenEmbedding.id).isOrientation_orientation

/-- The order of the group of the chart at a point is the weight of the point. -/
theorem IsOrbifoldAtlas.natCard_group {X : Type u} [TopologicalSpace X] {weight : X → ℕ}
    {chart : X → OrbifoldChart d X} (h : IsOrbifoldAtlas weight chart) (x : X) :
    Nat.card (chart x).G = weight x := by
  have h1 := h.weight_eq x 0 (chart x).zero_mem
  rw [h.apply_zero] at h1
  rw [h1]
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv fun γ => map_zero ((chart x).act γ))).symm

variable {X : Type} [TopologicalSpace X] [T2Space X]

/-- **The class of one sheet.**  Over a sheet around `b` with a holomorphic lift into the chart
`c` centred at `φ b`, every neighbourhood of `b` carries a chain `g` representing the orientation
at `b` at whose image the class is, rationally, `L / |G|` times the image of `g`. -/
theorem OrbifoldChart.exists_homologousRel_of_sheet (c : OrbifoldChart d X)
    {z : singularChain X (2 * d)} {L : ℤ} (hz : singularChainBoundary X (2 * d) z = 0)
    (hc : c.IsChartClass z L) (φ : C(Metric.ball (0 : Fin d → ℂ) 1, X))
    {b : Metric.ball (0 : Fin d → ℂ) 1} (hcb : c.toFun 0 = φ b) {U : Set (Fin d → ℂ)}
    (hU : U ⊆ Metric.ball 0 1) (hUo : IsOpen U) (hbU : ↑b ∈ U)
    (hemb : IsOpenEmbedding fun v : U => φ ⟨v, hU v.2⟩) {f : (Fin d → ℂ) → (Fin d → ℂ)}
    (hf : DifferentiableOn ℂ f U) (hfs : MapsTo f U c.source)
    (heq : ∀ v (hv : v ∈ U), c.toFun (f v) = φ ⟨v, hU hv⟩)
    {S : Set (Metric.ball (0 : Fin d → ℂ) 1)} (hS : IsOpen S) (hbS : b ∈ S) :
    ∃ g ∈ singularChainsIn (Metric.ball (0 : Fin d → ℂ) 1) S (2 * d),
      ballOrientation d g b ∧ ∃ N : ℤ, N ≠ 0 ∧
        HomologousRel {φ b}ᶜ ((N * Nat.card c.G) • z)
          ((N * L) • singularChainPush (2 * d) φ g) := by
  let e := ballChart (d := d) id IsOpenEmbedding.id
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1
    (hUo.inter (Metric.isOpen_ball.isOpenMap_subtype_val S hS)) b ⟨hbU, b, hbS, rfl⟩
  have hmem : ∀ v ∈ Metric.ball (0 : Fin d → ℂ) 1,
      (b : Fin d → ℂ) + r • v ∈ U ∩ Subtype.val '' S := fun v hv => hrU (by
    rw [mem_ball_zero_iff] at hv
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr hv)
  let A : C(Metric.ball (0 : Fin d → ℂ) 1, Metric.ball (0 : Fin d → ℂ) 1) :=
    ⟨fun v => ⟨b + r • (v : Fin d → ℂ), hU (hmem v v.2).1⟩, by fun_prop⟩
  have hA0 : A ⟨0, Metric.mem_ball_self one_pos⟩ = b := Subtype.ext
    (show (b : Fin d → ℂ) + r • (0 : Fin d → ℂ) = b by rw [smul_zero, add_zero])
  have hAinj : Function.Injective A := fun v w hvw => Subtype.ext (smul_right_injective _ hr.ne'
    (add_left_cancel (congrArg Subtype.val hvw)))
  have hAU : IsOpenEmbedding fun v : Metric.ball (0 : Fin d → ℂ) 1 =>
      (⟨b + r • (v : Fin d → ℂ), (hmem v v.2).1⟩ : U) :=
    .of_comp _ hUo.isOpenEmbedding_subtypeVal
      (((Homeomorph.smulOfNeZero r hr.ne').trans
        (Homeomorph.addLeft (b : Fin d → ℂ))).isOpenEmbedding.comp
          Metric.isOpen_ball.isOpenEmbedding_subtypeVal)
  have hψ : IsOpenEmbedding (φ.comp A) := hemb.comp hAU
  let e' := ballChart (φ.comp A) hψ
  have hmap : e'.map = φ.comp A := ContinuousMap.ext (ballChart_map hψ)
  obtain ⟨g, hg⟩ := exists_isOrientedFundamentalChain e.isOrientation_orientation
    (isCompact_singleton (x := (⟨0, e.zero_mem⟩ : e.source)))
  have hg0 : e.orientation g ⟨0, e.zero_mem⟩ := hg.2 _ rfl
  refine ⟨singularChainPush (2 * d) A g, singularChainPush_mem_singularChainsIn_of_forall _ A
    (fun v => ?_) g, ?_, ?_⟩
  · obtain ⟨w, hw, hwv⟩ := (hmem v v.2).2
    rwa [show A v = w from Subtype.ext hwv.symm]
  · obtain ⟨t, ht, het⟩ := exists_chart_of_isLocalHomeomorph
      e.isOpenEmbedding_coord.isLocalHomeomorph (A ⟨0, Metric.mem_ball_self one_pos⟩)
    let T : EuclideanSpace ℝ (Fin (2 * d)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (2 * d)) :=
      ⟨fun y => realCoord d b + r • y, r • LinearMap.id, fun y v => by
        simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_add]
        abel⟩
    have key : e.orientation (singularChainPush (2 * d) A g)
        (A ⟨0, Metric.mem_ball_self one_pos⟩) :=
      IsOrientationCycleAt.singularChainPush_of_eventually_of_det_pos hAinj ht het (A := T)
        (Filter.Eventually.of_forall fun v => by
          change realCoord d ((b : Fin d → ℂ) + r • (v : Fin d → ℂ)) =
            realCoord d b + r • realCoord d v
          rw [map_add, _root_.map_smul])
        (by
          change 0 < LinearMap.det (r • LinearMap.id)
          rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
          positivity) hg0
    rwa [hA0] at key
  · obtain ⟨N, hN, hrel⟩ := OrbifoldChart.exists_homologousRel_of_lift e' c
      (fun v w hvw => hψ.injective (by rwa [← hmap])) hz hc Metric.isOpen_ball
      (Metric.mem_ball_self one_pos) subset_rfl
      (f := fun v => f (b + r • v))
      (hf.comp (differentiableOn_id.const_smul r |>.const_add _) fun v hv => (hmem v hv).1)
      (fun v hv => hfs (hmem v hv).1)
      (fun v hv => (heq _ (hmem v hv).1).trans (ballChart_map hψ ⟨v, hv⟩).symm)
      (hcb.trans ((congrArg φ hA0).symm.trans (ballChart_map hψ ⟨0, e'.zero_mem⟩).symm))
      (g := g) hg0
    rw [hmap] at hrel
    refine ⟨N, hN, ?_⟩
    rw [← hA0, ← singularChainPush_comp (2 * d) φ A g]
    exact hrel

variable {weight : X → ℕ} {chart : X → OrbifoldChart d X}

/-- The class at a point with sheets. -/
theorem IsOrbifoldAtlas.exists_homologousRel_sum (h : IsOrbifoldAtlas weight chart)
    {z : singularChain X (2 * d)} {L : ℤ} (hz : singularChainBoundary X (2 * d) z = 0) {x : X}
    (hc : (chart x).IsChartClass z L) (φ : C(Metric.ball (0 : Fin d → ℂ) 1, X))
    {F : Finset (Metric.ball (0 : Fin d → ℂ) 1)}
    (hF : ∀ b, b ∈ F ↔ φ b = x ∧ ‖(b : Fin d → ℂ)‖ ≤ 1 / 2)
    (hsheet : ∀ b ∈ F, ∃ (U : Set (Fin d → ℂ)) (hU : U ⊆ Metric.ball 0 1), IsOpen U ∧ ↑b ∈ U ∧
      IsOpenEmbedding (fun v : U => φ ⟨v, hU v.2⟩) ∧
        ∃ f : (Fin d → ℂ) → (Fin d → ℂ), DifferentiableOn ℂ f U ∧
          MapsTo f U (chart x).source ∧ ∀ v (hv : v ∈ U), (chart x).toFun (f v) = φ ⟨v, hU hv⟩)
    (hFhalf : ∀ b ∈ F, ‖(b : Fin d → ℂ)‖ < 1 / 2) {B : singularChain (Metric.ball 0 1) (2 * d)}
    (hB : IsOrientedFundamentalChain (ballOrientation d)
      (F : Set (Metric.ball (0 : Fin d → ℂ) 1)) B)
    (hBU : B ∈ singularChainsIn (Metric.ball (0 : Fin d → ℂ) 1)
      {b | ‖(b : Fin d → ℂ)‖ < 1 / 2} (2 * d)) :
    ∃ N : ℤ, N ≠ 0 ∧ HomologousRel {x}ᶜ ((N * (F.card * weight x : ℕ)) • z)
      ((N * L) • singularChainPush (2 * d) φ B) := by
  classical
  set W : Set (Metric.ball (0 : Fin d → ℂ) 1) := {b | ‖(b : Fin d → ℂ)‖ < 1 / 2}
  have hWo : IsOpen W := isOpen_lt (by fun_prop) continuous_const
  have hO := isOrientation_ballOrientation d
  -- a small chain on every sheet
  have hex : ∀ b, ∃ g : singularChain (Metric.ball (0 : Fin d → ℂ) 1) (2 * d), b ∈ F →
      g ∈ singularChainsIn _ (W ∩ ((F : Set _) \ {b})ᶜ) (2 * d) ∧
      ballOrientation d g b ∧ ∃ N : ℤ, N ≠ 0 ∧
        HomologousRel {x}ᶜ ((N * weight x) • z) ((N * L) • singularChainPush (2 * d) φ g) := by
    intro b
    by_cases hb : b ∈ F
    · obtain ⟨U, hU, hUo, hbU, hemb, f, hf, hfs, heq⟩ := hsheet b hb
      obtain ⟨g, hg, hgo, hN⟩ := (chart x).exists_homologousRel_of_sheet hz hc φ
        ((h.apply_zero x).trans ((hF b).1 hb).1.symm) hU hUo hbU hemb hf hfs heq
        (hWo.inter (F.finite_toSet.sdiff (t := {b})).isClosed.isOpen_compl)
        ⟨hFhalf b hb, fun hb' => hb'.2 rfl⟩
      rw [h.natCard_group, ((hF b).1 hb).1] at hN
      exact ⟨g, fun _ => ⟨hg, hgo, hN⟩⟩
    · exact ⟨0, fun hb' => absurd hb' hb⟩
  choose g hg using hex
  -- the sum of the sheets
  have hsum : ∀ s ⊆ F, ∃ N : ℤ, N ≠ 0 ∧ HomologousRel {x}ᶜ
      ((N * (s.card * weight x : ℕ)) • z)
      ((N * L) • singularChainPush (2 * d) φ (∑ b ∈ s, g b)) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      refine fun _ => ⟨1, one_ne_zero, ?_⟩
      simp only [Finset.card_empty, zero_mul, Nat.cast_zero, mul_zero, zero_smul,
        Finset.sum_empty, map_zero, smul_zero]
      exact HomologousRel.refl _ _
    | insert b s hb ih =>
      intro hs
      obtain ⟨M, hM, hMs⟩ := ih ((Finset.subset_insert b s).trans hs)
      obtain ⟨-, -, M', hM', hMb⟩ := hg b (hs (Finset.mem_insert_self b s))
      refine ⟨M * M', mul_ne_zero hM hM', ?_⟩
      convert (hMb.zsmul M).add (hMs.zsmul M') using 1
      · rw [Finset.card_insert_of_notMem hb]
        push_cast
        module
      · rw [Finset.sum_insert hb, map_add]
        module
  obtain ⟨N, hN, hNF⟩ := hsum F subset_rfl
  refine ⟨N, hN, hNF.trans ?_⟩
  -- the fundamental chain of the fibre is homologous to the sum inside the half ball
  have hrel : HomologousRel (F : Set (Metric.ball (0 : Fin d → ℂ) 1))ᶜ (∑ b ∈ F, g b) B :=
    (IsOrientation.isOrientedFundamentalChain_sum hO hB fun b hb =>
      ⟨singularChainsIn_mono inter_subset_right _ (hg b hb).1, (hg b hb).2.1⟩).homologousRel hO
        F.finite_toSet.isCompact hB
  obtain ⟨w, -, u, hu, hw⟩ := exists_boundary_eq_of_homologousRel
    F.finite_toSet.isClosed hWo hFhalf
    (Submodule.sum_mem _ fun b hb => singularChainsIn_mono inter_subset_left _ (hg b hb).1)
    hBU hrel
  refine HomologousRel.zsmul ?_ _
  exact homologousRel_push φ (S := W ∩ (F : Set (Metric.ball (0 : Fin d → ℂ) 1))ᶜ) (T := {x}ᶜ)
    (fun v hv hvx => hv.2 ((hF v).2 ⟨hvx, hv.1.le⟩)) ⟨w, u, hu, hw⟩

/-- **The class at a branched point.**  If `φ` takes the value `φ 0` only at `0` and has sheets
with multiplicity `a` close to it, then at `φ 0` the cycle is, rationally, `L / a` times the image
of a chain representing the orientation of the ball at `0`. -/
theorem IsOrbifoldAtlas.exists_homologousRel_of_hasSheets (h : IsOrbifoldAtlas weight chart)
    {z : singularChain X (2 * d)} {L : ℤ} (hz : singularChainBoundary X (2 * d) z = 0)
    (hc : ∀ x, (chart x).IsChartClass z L) (φ : C(Metric.ball (0 : Fin d → ℂ) 1, X))
    (hfib : ∀ b, φ b = φ ⟨0, Metric.mem_ball_self one_pos⟩ → (b : Fin d → ℂ) = 0) {a : ℕ}
    (ha : HasSheets weight chart φ a) {g : singularChain (Metric.ball 0 1) (2 * d)}
    (hg : ballOrientation d g
      ⟨0, Metric.mem_ball_self one_pos⟩) :
    ∃ N : ℤ, N ≠ 0 ∧ HomologousRel {φ ⟨0, Metric.mem_ball_self one_pos⟩}ᶜ ((N * a) • z)
      ((N * L) • singularChainPush (2 * d) φ g) := by
  set o : Metric.ball (0 : Fin d → ℂ) 1 := ⟨0, Metric.mem_ball_self one_pos⟩
  have hO := isOrientation_ballOrientation d
  have hcpt : ∀ S : Set (Fin d → ℂ), IsClosed S → S ⊆ Metric.closedBall 0 (1 / 2) →
      IsCompact ((Subtype.val : Metric.ball (0 : Fin d → ℂ) 1 → _) ⁻¹' S) := fun S hS hSb => by
    rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2
      (hSb.trans (Metric.closedBall_subset_ball (by norm_num)))]
    exact (isCompact_closedBall _ _).of_isClosed_subset hS hSb
  let S : Set (Fin d → ℂ) := {v | 1 / 4 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 / 2}
  let K' : Set X := φ '' (Subtype.val ⁻¹' S)
  have hK' : IsCompact K' :=
    (hcpt S ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun v hv =>
        mem_closedBall_zero_iff.2 hv.2).image φ.continuous
  let C : Set (Metric.ball (0 : Fin d → ℂ) 1) := Subtype.val ⁻¹' Metric.closedBall 0 (1 / 4)
  obtain ⟨B, hBU, hB⟩ := exists_isOrientedFundamentalChain_mem hO
    (K := C) (W := {b | ‖(b : Fin d → ℂ)‖ < 1 / 2})
    (hcpt _ Metric.isClosed_closedBall (Metric.closedBall_subset_closedBall (by norm_num)))
    (isOpen_lt (by fun_prop) continuous_const)
    fun b hb => (mem_closedBall_zero_iff.1 hb).trans_lt (by norm_num)
  have hoC : o ∈ C := Metric.mem_closedBall_self (by norm_num)
  set D := (a : ℤ) • z - L • singularChainPush (2 * d) φ B with hD
  have hdD : singularChainBoundary X (2 * d) D ∈
      singularChainsIn X {φ o}ᶜ (2 * d - 1) := by
    rw [hD, map_sub, map_zsmul, map_zsmul, singularChainBoundary_singularChainPush, hz,
      smul_zero, zero_sub]
    refine Submodule.neg_mem _ (Submodule.smul_mem _ _ (singularChainPush_mem_singularChainsIn _
      φ (S := Cᶜ) (T := {φ o}ᶜ) (fun v hv hv' => hv ?_) hB.1))
    rwa [show v = o from Subtype.ext (hfib v hv')]
  obtain ⟨N, hN, hND⟩ := (chart (φ o)).exists_zsmul_homologousRel_zero isCompact_singleton
    (singleton_subset_iff.2 ((chart (φ o)).range_map.subset
      ⟨⟨0, (chart (φ o)).zero_mem⟩, h.apply_zero _⟩)) hdD
    fun O hO' ⟨v₀, hv₀O, hv₀⟩ => by
    have hmem : φ o ∈ (chart (φ o)).map '' O ∩ K'ᶜ := by
      refine ⟨⟨v₀, hv₀O, hv₀⟩, fun ⟨b, hb, hbo⟩ => ?_⟩
      have h1 : (1 / 4 : ℝ) ≤ ‖(b : Fin d → ℂ)‖ := hb.1
      rw [hfib b hbo, norm_zero] at h1
      norm_num at h1
    obtain ⟨x, ⟨⟨w, hwO, hwx⟩, hxK⟩, F, hF, haF, hsheet⟩ :=
      ha _ (((chart (φ o)).isOpenMap_map O hO').inter hK'.isClosed.isOpen_compl) hmem
    have hFC : (↑F : Set _) ⊆ C := fun b hb => mem_closedBall_zero_iff.2
      (le_of_not_gt fun h4 => hxK ⟨b, ⟨h4.le, ((hF b).1 hb).2⟩, ((hF b).1 hb).1⟩)
    obtain ⟨M, hM, hMF⟩ := h.exists_homologousRel_sum hz (hc x) φ hF hsheet
      (fun b hb => (mem_closedBall_zero_iff.1 (hFC hb)).trans_lt (by norm_num))
      (hB.mono hFC) hBU
    refine ⟨w, hwO, M, hM, ?_⟩
    rw [hwx]
    have h1 := hMF.add (HomologousRel.refl _ (-((M * L) • singularChainPush (2 * d) φ B)))
    rw [add_neg_cancel, ← sub_eq_add_neg, ← haF] at h1
    convert h1 using 1
    rw [hD]
    module
  refine ⟨N, hN, ?_⟩
  have hBg : HomologousRel {φ o}ᶜ (singularChainPush (2 * d) φ B)
      (singularChainPush (2 * d) φ g) :=
    homologousRel_push φ (S := ({o}ᶜ : Set _)) (T := {φ o}ᶜ)
      (fun v hv hv' => hv (Subtype.ext (hfib v hv')))
      (hO.homologousRel (hB.2 o hoC) hg)
  have h3 := hND.add (HomologousRel.refl _ ((N * L) • singularChainPush (2 * d) φ B))
  rw [zero_add, hD, smul_sub, smul_smul, smul_smul, sub_add_cancel] at h3
  exact h3.trans (hBg.zsmul _)

end StableMappingClass.Moduli
