/-
Closed forms with compact support in a box of a chart of a manifold without boundary.
-/
import Canon.Lemmas.Manifold.LocalCohomology.CompactSupport
import Canon.Lemmas.Manifold.LocalCohomology.Contraction

/-!
# Boxes in charts of manifolds without boundary

Closed boxes, an induction principle for the compact subsets of a manifold without boundary which
starts from their preimages by charts, and the cohomology with compact supports of the preimage of
an open box: up to exterior derivatives of such forms, every closed form is a multiple of one,
which is zero outside the top degree.

## Main results

* `Manifold.LocalCohomology.compact_induction`
* `Manifold.LocalCohomology.exists_smul_sub_mem_of_openBox`
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

variable {n : ℕ}

/-- The closed box with the given sides. -/
def closedBox (l r : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∀ i, z i ∈ Icc (l i) (r i)}

/-- A closed box is compact. -/
theorem isCompact_closedBox (l r : Fin n → ℝ) : IsCompact (closedBox l r) := by
  have : closedBox l r =
      EuclideanSpace.equiv (Fin n) ℝ ⁻¹' Set.pi univ fun i => Icc (l i) (r i) := by
    ext z
    simp [closedBox, Pi.le_def, forall_and]
  rw [this]
  exact (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isCompact_preimage.2
    (isCompact_univ_pi fun i => isCompact_Icc)

/-- A closed box is convex. -/
theorem convex_closedBox (l r : Fin n → ℝ) : Convex ℝ (closedBox l r) := by
  simp only [closedBox, Set.ofPred_forall]
  exact convex_iInter fun i =>
    (convex_Icc (l i) (r i)).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap

/-- Two closed boxes meet in a closed box. -/
theorem closedBox_inter (l r l' r' : Fin n → ℝ) : closedBox l r ∩ closedBox l' r' =
    closedBox (fun i => max (l i) (l' i)) fun i => min (r i) (r' i) := by
  ext z
  simp only [closedBox, mem_inter_iff, mem_ofPred_eq, mem_Icc, max_le_iff, le_min_iff]
  grind

/-- Around a closed box in an open set there is an open box whose closed box is still in the
set. -/
theorem exists_openBox_closedBox_between {l r : Fin n → ℝ} (hne : (closedBox l r).Nonempty)
    {G : Set (EuclideanSpace ℝ (Fin n))} (hG : IsOpen G) (hsub : closedBox l r ⊆ G) :
    ∃ a b : Fin n → ℝ, (∀ i, a i < b i) ∧ closedBox l r ⊆ openBox a b ∧ closedBox a b ⊆ G := by
  obtain ⟨z₀, hz₀⟩ := hne
  set φ := EuclideanSpace.equiv (Fin n) ℝ
  have hlr : ∀ i, l i ≤ r i := fun i => (hz₀ i).1.trans (hz₀ i).2
  obtain ⟨δ, hδ, hδG⟩ := (isCompact_univ_pi fun i => isCompact_Icc (a := l i) (b := r i))
    |>.exists_thickening_subset_open (hG.preimage φ.symm.continuous) fun w hw =>
      hsub fun i => hw i trivial
  refine ⟨fun i => l i - δ / 2, fun i => r i + δ / 2, fun i => by linarith [hlr i],
    fun z hz i => ⟨by linarith [(hz i).1], by linarith [(hz i).2]⟩, fun z hz => ?_⟩
  set w : Fin n → ℝ := fun i => max (l i) (min (r i) (z i))
  have hw : w ∈ Set.pi univ fun i => Icc (l i) (r i) := fun i _ =>
    ⟨le_max_left _ _, max_le (hlr i) (min_le_left _ _)⟩
  have hd : dist (φ z) w < δ := (dist_pi_lt_iff hδ).2 fun i => by
    show |z i - w i| < δ
    have h1 := (hz i).1
    have h2 := (hz i).2
    rw [abs_lt]
    rcases le_total (r i) (z i) with h | h
    · rw [show w i = r i by simp [w, h, hlr i]]
      constructor <;> linarith
    · rcases le_total (l i) (z i) with h' | h'
      · rw [show w i = z i by simp [w, h, h']]
        constructor <;> linarith
      · rw [show w i = l i by simp [w, h, h']]
        constructor <;> linarith
  simpa using hδG (Metric.mem_thickening_iff.2 ⟨w, hw, hd⟩)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- A property of compact sets which holds for the empty set and for the preimages of closed boxes
by charts, passes to unions from the two sets and their intersection, and to a set which has sets
with the property arbitrarily close above it, holds for every compact set. -/
theorem compact_induction {Q : Set M → Prop} (h0 : Q ∅)
    (hu : ∀ K₁ K₂, IsCompact K₁ → IsCompact K₂ → Q K₁ → Q K₂ → Q (K₁ ∩ K₂) → Q (K₁ ∪ K₂))
    (hbetween : ∀ K, (∀ U, IsOpen U → K ⊆ U → ∃ K', K ⊆ K' ∧ K' ⊆ U ∧ Q K') → Q K)
    (hbox : ∀ (c : M) (l r : Fin n → ℝ), closedBox l r ⊆ (extChartAt (𝓡 n) c).target →
      Q ((extChartAt (𝓡 n) c).symm '' closedBox l r))
    {K : Set M} (hK : IsCompact K) : Q K := by
  have hsource : ∀ {c : M} {K : Set M}, IsCompact K → K ⊆ (extChartAt (𝓡 n) c).source → Q K := by
    intro c K hK hKc
    set e := extChartAt (𝓡 n) c
    refine hbetween K fun U hU hKU => ?_
    have hG : IsOpen (e.target ∩ e.symm ⁻¹' U) :=
      (continuousOn_extChartAt_symm c).isOpen_inter_preimage (isOpen_extChartAt_target c) hU
    have hsmall : ∀ x ∈ K, ∃ l r : Fin n → ℝ, closedBox l r ⊆ e.target ∩ e.symm ⁻¹' U ∧
        e x ∈ openBox l r := fun x hx => by
      have hxG : e x ∈ e.target ∩ e.symm ⁻¹' U := ⟨e.map_source (hKc hx), by
        rw [mem_preimage, e.left_inv (hKc hx)]; exact hKU hx⟩
      have hpt : closedBox (fun i => e x i) (fun i => e x i) = {e x} := by
        ext z
        simp only [closedBox, mem_ofPred_eq, mem_Icc, mem_singleton_iff]
        exact ⟨fun h => PiLp.ext fun i => le_antisymm (h i).2 (h i).1,
          fun h i => by rw [h]; exact ⟨le_rfl, le_rfl⟩⟩
      obtain ⟨a, b, -, hab, hsub⟩ := exists_openBox_closedBox_between
        (by rw [hpt]; exact singleton_nonempty _) hG (by rw [hpt]; exact singleton_subset_iff.2 hxG)
      exact ⟨a, b, hsub, hab (by rw [hpt]; exact mem_singleton _)⟩
    choose l r hlrG hlr using hsmall
    obtain ⟨s, hs⟩ := hK.elim_nhds_subcover'
      (fun x hx => e.source ∩ e ⁻¹' openBox (l x hx) (r x hx)) fun x hx =>
        inter_mem ((isOpen_extChartAt_source c).mem_nhds (hKc hx))
          ((continuousAt_extChartAt' (hKc hx)).preimage_mem_nhds
            ((isOpen_openBox _ _).mem_nhds (hlr x hx)))
    refine ⟨⋃ a ∈ s, e.symm '' closedBox (l a.1 a.2) (r a.1 a.2), fun x hx => ?_,
      iUnion₂_subset fun a _ => ?_,
      biUnion_induction h0 hu
        {D | ∃ l r, closedBox l r ⊆ e.target ∧ D = e.symm '' closedBox l r}
        ?_ ?_ ?_ s _ fun a _ => ⟨_, _, (hlrG a.1 a.2).trans inter_subset_left, rfl⟩⟩
    · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hs hx)
      exact mem_iUnion₂.2 ⟨a, ha, e x, fun i => ⟨(hxa.2 i).1.le, (hxa.2 i).2.le⟩,
        e.left_inv hxa.1⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact (hlrG a.1 a.2 hz).2
    · rintro _ ⟨l', r', hC, rfl⟩
      exact (isCompact_closedBox l' r').image_of_continuousOn
        ((continuousOn_extChartAt_symm c).mono hC)
    · rintro _ ⟨l₁, r₁, hC, rfl⟩ _ ⟨l₂, r₂, hC', rfl⟩
      exact ⟨_, _, closedBox_inter l₁ r₁ l₂ r₂ ▸ inter_subset_left.trans hC, by
        rw [← closedBox_inter, e.symm.injOn.image_inter (s := closedBox l₁ r₁)
          (t := closedBox l₂ r₂) hC hC']⟩
    · rintro _ ⟨l', r', hC, rfl⟩
      exact hbox c l' r' hC
  have : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  refine hbetween K fun U hU hKU => ?_
  have hnhds : ∀ x ∈ K, ∃ L, IsCompact L ∧ L ∈ 𝓝 x ∧
      L ⊆ (extChartAt (𝓡 n) x).source ∩ U := fun x hx => by
    obtain ⟨L, hL, hxL, hLs⟩ := exists_compact_subset
      ((isOpen_extChartAt_source (I := 𝓡 n) x).inter hU) ⟨mem_extChartAt_source x, hKU hx⟩
    exact ⟨L, hL, mem_interior_iff_mem_nhds.1 hxL, hLs⟩
  choose L hLc hLn hLs using hnhds
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover' L hLn
  refine ⟨⋃ a ∈ s, L a.1 a.2, hs, iUnion₂_subset fun a _ => (hLs a.1 a.2).trans inter_subset_right,
    biUnion_induction h0 hu {D | IsCompact D ∧ ∃ c, D ⊆ (extChartAt (𝓡 n) c).source}
      (fun D hD => hD.1)
      (fun D hD D' hD' => ⟨hD.1.inter hD'.1, hD.2.imp fun _ h => inter_subset_left.trans h⟩)
      (fun D hD => hD.2.elim fun _ h => hsource hD.1 h) s _
      fun a _ => ⟨hLc a.1 a.2, a.1, (hLs a.1 a.2).trans inter_subset_left⟩⟩

variable [IsManifold (𝓡 n) ∞ M]

open Classical in
/-- In the preimage of an open box by a chart, the closed forms with support in a given compact
subset are multiples of one form, which is zero outside the top degree, up to exterior derivatives
of forms with compact support in the preimage. -/
theorem exists_smul_sub_mem_of_openBox {c : M} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (hOt : openBox a b ⊆ (extChartAt (𝓡 n) c).target) {K : Set M} (hK : IsCompact K)
    (hKV : K ⊆ (extChartAt (𝓡 n) c).source ∩ extChartAt (𝓡 n) c ⁻¹' openBox a b) (q : ℕ) :
    ∃ Ω : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ, (q ≠ n → Ω = 0) ∧
      ∀ θ ∈ cocyclesOn (unrestricted (I := 𝓡 n) (M := M)) univ q, (∀ x ∉ K, θ x = 0) →
        ∃ t : ℝ, θ - t • Ω ∈ compactCoboundariesIn (I := 𝓡 n) unrestricted
          ((extChartAt (𝓡 n) c).source ∩ extChartAt (𝓡 n) c ⁻¹' openBox a b) q := by
  set e := extChartAt (𝓡 n) c
  set O := openBox a b
  set V := e.source ∩ e ⁻¹' O
  have hV : IsOpen V := (continuousOn_extChartAt c).isOpen_inter_preimage
    (isOpen_extChartAt_source c) (isOpen_openBox a b)
  set C := e '' K
  have hC : IsCompact C :=
    hK.image_of_continuousOn ((continuousOn_extChartAt c).mono (hKV.trans inter_subset_left))
  have hCO : C ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hKV hx).2
  obtain ⟨l, r, hlr, hbox⟩ := exists_subset_closedBox hab hC hCO
  have hrange : range (𝓡 n) = univ := ModelWithCorners.Boundaryless.range_eq_univ
  obtain ⟨Ω₀, -, hΩ0, hΩ⟩ := CompactPoincare.exists_isExactInBox_sub_smul (l := l) (r := r)
    (fun i => (hlr i).2.1) 0 q (Nat.zero_le n)
  refine ⟨fun x => if x ∈ V then chartForm (𝓡 n) c Ω₀ x else 0, fun h => ?_,
    fun θ hθ hθ0 => ?_⟩
  · funext x
    show (if x ∈ V then chartForm (𝓡 n) c Ω₀ x else 0) = 0
    rw [hΩ0 (by simpa using h)]
    split_ifs <;> rfl
  set τ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ :=
    fun z => if z ∈ O then formInChartB (𝓡 n) c θ z else 0
  have hτC : ∀ z ∉ C, τ z = 0 := fun z hz => by
    show (if z ∈ O then formInChartB (𝓡 n) c θ z else 0) = 0
    split_ifs with hzO
    · have hx : e.symm z ∉ K := fun h => hz ⟨_, h, e.right_inv (hOt hzO)⟩
      show (θ (e.symm z)).compContinuousLinearMap _ = 0
      rw [hθ0 _ hx]
      rfl
    · rfl
  have hev : ∀ z ∉ C, τ =ᶠ[𝓝 z] fun _ => 0 := fun z hz =>
    eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds hz) hτC
  have hin : ∀ z ∈ O, τ =ᶠ[𝓝 z] formInChartB (𝓡 n) c θ := fun z hz =>
    eventually_of_mem ((isOpen_openBox a b).mem_nhds hz) fun y hy => if_pos hy
  have hτ : ContDiff ℝ ∞ τ := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ C
    · have h := contDiffWithinAt_formInChart c (hOt (hCO hz)) (hθ.1 _ (mem_univ (e.symm z))).1
      rw [hrange, contDiffWithinAt_univ] at h
      exact h.congr_of_eventuallyEq (hin z (hCO hz))
    · exact contDiffAt_const.congr_of_eventuallyEq (hev z hz)
  have hτd : ∀ z, _root_.extDeriv τ z = 0 := fun z => by
    by_cases hz : z ∈ C
    · rw [(hin z (hCO hz)).extDeriv_eq, ← extDerivWithin_univ, ← hrange,
        ← formInChart_extDeriv_of_differentiableWithinAt c (hOt (hCO hz))
          (differentiableWithinAt_of_mem hθ.1 (mem_univ _))]
      show (Manifold.extDeriv (𝓡 n) θ (e.symm z)).compContinuousLinearMap _ = 0
      rw [hθ.2 _ (mem_univ _)]
      rfl
    · rw [(hev z hz).extDeriv_eq]
      exact CompactPoincare.extDeriv_zero_form z
  have hτs : CompactPoincare.SupportedInBox univ 0 l r τ := fun z _ i _ hzi =>
    hτC z fun h => hzi (hbox z h i)
  have hτθ : ∀ x ∈ V, chartForm (𝓡 n) c τ x = θ x := fun x hx => by
    refine Eq.trans (ContinuousAlternatingMap.ext fun v => ?_) (chartForm_formInChartB c θ hx.1)
    show τ (e x) _ = formInChartB (𝓡 n) c θ (e x) _
    rw [show τ (e x) = formInChartB (𝓡 n) c θ (e x) from if_pos hx.2]
  obtain ⟨t, hex⟩ := hΩ τ hτ hτd hτs fun _ _ _ _ i hi => absurd hi (Nat.not_lt_zero _)
  refine ⟨t, ?_⟩
  have hval : ∀ x, (θ - t • fun y => if y ∈ V then chartForm (𝓡 n) c Ω₀ y else 0) x =
      if x ∈ V then chartForm (𝓡 n) c (τ - t • Ω₀) x else 0 := fun x => by
    show θ x - t • (if x ∈ V then chartForm (𝓡 n) c Ω₀ x else 0) = _
    by_cases hx : x ∈ V
    · rw [if_pos hx, if_pos hx, ← hτθ x hx]
      exact ContinuousAlternatingMap.ext fun v => rfl
    · rw [if_neg hx, if_neg hx, hθ0 x fun h => hx (hKV h), smul_zero, sub_zero]
  cases q with
  | zero =>
    have hτ0 : τ - t • Ω₀ = 0 := hex
    show θ - t • (fun y => if y ∈ V then chartForm (𝓡 n) c Ω₀ y else 0) ∈ (⊥ : Submodule ℝ _)
    rw [Submodule.mem_bot]
    funext x
    rw [hval x, hτ0]
    split_ifs <;> rfl
  | succ m =>
    obtain ⟨β, hβ, hβs, hβd⟩ := hex
    have hCt : closedBox l r ⊆ O := fun z hz i =>
      ⟨(hlr i).1.trans_le (hz i).1, (hz i).2.trans_lt (hlr i).2.2⟩
    set L := e.symm '' closedBox l r
    have hL : IsCompact L := (isCompact_closedBox l r).image_of_continuousOn
      ((continuousOn_extChartAt_symm c).mono (hCt.trans hOt))
    have hLV : L ⊆ V := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨e.map_target (hOt (hCt hz)), ?_⟩
      rw [mem_preimage, e.right_inv (hOt (hCt hz))]
      exact hCt hz
    set α : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin m]→L[ℝ] ℝ :=
      fun x => if x ∈ V then chartForm (𝓡 n) c β x else 0
    have hα0 : ∀ x ∉ L, α x = 0 := fun x hx => by
      show (if x ∈ V then chartForm (𝓡 n) c β x else 0) = 0
      split_ifs with hxV
      · obtain ⟨i, hi⟩ : ∃ i, e x i ∉ Icc (l i) (r i) := by
          by_contra h
          push Not at h
          exact hx ⟨e x, h, e.left_inv hxV.1⟩
        refine ContinuousAlternatingMap.ext fun v => ?_
        show β (e x) _ = 0
        rw [hβs _ (mem_univ _) i (Nat.zero_le _) hi]
        rfl
      · rfl
    have hiV : ∀ x ∈ V, ∀ᶠ y in 𝓝 x, α y = chartForm (𝓡 n) c β y := fun x hx =>
      eventually_of_mem (hV.mem_nhds hx) fun y hy => if_pos hy
    have hoV : ∀ x ∉ V, ∀ᶠ y in 𝓝 x, α y =
        (0 : (y : M) → TangentSpace (𝓡 n) y [⋀^Fin m]→L[ℝ] ℝ) y := fun x hx =>
      eventually_of_mem (hL.isClosed.isOpen_compl.mem_nhds fun h => hx (hLV h)) hα0
    refine ⟨α, ⟨mem_smoothFormsOn_of_eventuallyEq fun x _ => ?_, L, hL, hLV, hα0⟩, fun x => ?_⟩
    · by_cases hx : x ∈ V
      · exact ⟨_, contDiffWithinAt_chartForm hx.1 hβ.contDiffAt.contDiffWithinAt, trivial,
          hiV x hx⟩
      · exact ⟨0, by rw [formInChart_zero]; exact contDiffWithinAt_const, Submodule.zero_mem _,
          hoV x hx⟩
    · rw [hval x]
      by_cases hx : x ∈ V
      · rw [if_pos hx, extDeriv_congr_of_eventuallyEq (hiV x hx),
          extDeriv_chartForm hx.1 hβ.contDiffAt.contDiffWithinAt, hrange, extDerivWithin_univ,
          hβd]
      · rw [if_neg hx, extDeriv_congr_of_eventuallyEq (hoV x hx)]
        exact extDeriv_zero_apply x

end Manifold.LocalCohomology
