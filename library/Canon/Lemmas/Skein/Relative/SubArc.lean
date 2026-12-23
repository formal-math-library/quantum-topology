/-
Sub-arcs of one framed point of a relative skein module, from the trim of the end of one chart.
-/
import Canon.Lemmas.Skein.Relative.TrimSubBand
import Canon.Lemmas.Skein.Relative.SubBandEquiv
import Canon.Lemmas.Skein.Relative.EndNormal.CollarMap
import Canon.Lemmas.Skein.Relative.EndNormal.ConeCollar

/-!
# Replacing a framed point by a sub-arc

Let `ξ` be a system of framed points on the boundary of a manifold and `φ` an increasing smooth
map of `[-1, 1]` into itself.  This file shows that the relative skein modules of `ξ` and of the
system in which the framed point `ξ i` is replaced by its sub-arc `ξ i ∘ φ` are identified by a
sub-band equivalence (`Skein.SubBandEquivalent`), assuming that the collars in a chart of the end
pieces of framed points have the end normal form (`Skein.HasEndNormalForm`).

The trim of a framed point to its part below a parameter `t₃` is a sub-band equivalence when the
piece of the framed point above some `c < t₃` lies in one chart (`Skein.subBandEquivalent_trim`
with a collar of that piece).  A Lebesgue number for the charts along the framed point cuts a
trim to any parameter into finitely many such steps; the lower end is trimmed in the same way
after reversing all framed points, and the sub-arc so obtained is the given one up to an
increasing reparametrisation of the interval.

## Main results

* `Skein.subBandEquivalent_trim_of`: one trim at the end of one chart.
* `Skein.rel_subArc_of_trim`: a transitive relation of systems of framed points which contains these
  trims contains the passage to a sub-arc.
* `Skein.subBandEquivalent_subArc_of`: replacing one framed point by a sub-arc.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {k : ℕ}

/-- The edge map with edge `h` in `(-1, 1]` reparametrises an arc onto a sub-arc. -/
theorem isSubArcParam_edgeMap {h : ℝ} (hh : -1 < h) (hh1 : h ≤ 1) : IsSubArcParam (edgeMap h) := by
  have := IsSubArcParam.affine (c := (h + 1) / 2) (d := (h - 1) / 2) (by linarith) (by linarith)
    (by linarith)
  refine this.congr fun t _ => ?_
  simp only [edgeMap]
  ring

/-- The edge map with edge `h` after the edge map with edge `t` is the edge map with edge
`edgeMap h t`. -/
theorem edgeMap_edgeMap (h t s : ℝ) : edgeMap h (edgeMap t s) = edgeMap (edgeMap h t) s := by
  simp only [edgeMap]
  ring

/-- **One trim at the end of one chart.**  Assume that every collar in a chart of the end piece
of a framed point has the end normal form.  If the piece `[c, 1]` of the framed point `ξ i` lies
in the domain of one chart and `c < t₃ < 1`, then the relative skein modules of `ξ` and of the
system in which `ξ i` is cut down to its part below `t₃` are identified by a sub-band
equivalence. -/
theorem subBandEquivalent_trim_of (o : Manifold.Orientation I W) (R : Type*) [CommRing R]
    (A : Rˣ)
    (hEN : ∀ ξ ξ' : Fin k → ℝ → W, IsFramedPoints I univ ξ → ∀ (i : Fin k) (x₀ : W) (c : ℝ)
      (G : ℝ × ℝ → E), IsChartCollar I ξ i x₀ c 1 G → ∀ c₁ : ℝ, c < c₁ → c₁ < 1 →
      HasEndNormalForm o ξ i (collarMap I x₀ G) c₁ R A (Directed.RelSkeinModule o univ ξ' R A))
    {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ) (i : Fin k) (x₀ : W) {c t₃ : ℝ}
    (hc : -1 ≤ c) (hct : c < t₃) (ht₃ : t₃ < 1)
    (hs : ∀ t ∈ Icc c 1, ξ i t ∈ (chartAt H x₀).source) :
    SubBandEquivalent I o ξ (Function.update ξ i fun t => ξ i (edgeMap t₃ t)) R A := by
  obtain ⟨G, hG⟩ := exists_isChartCollar hξ i x₀ (hct.trans ht₃) hc le_rfl hs
  have ht₃' : -1 < t₃ := hc.trans_lt hct
  have h0 : 0 < t₃ + 1 := by linarith
  have hξ₁ : IsFramedPoints I univ (Function.update ξ i fun t => ξ i (edgeMap t₃ t)) :=
    hξ.trimPoints i ht₃' ht₃.le
  have hc₁ : c < (c + t₃) / 2 := by linarith
  have hc₁' : (c + t₃) / 2 < t₃ := by linarith
  refine subBandEquivalent_trim o hξ i hc hc₁ hc₁' ht₃ hG.contMDiffOn_collarMap
    (fun q hq => hG.injective_mfderivWithin_collarMap hq) hG.injOn_collarMap
    (fun q hq => hG.collarMap_mem_boundary_iff hξ hq) (fun t ht => hG.collarMap_zero ht) R A
    (hEN ξ _ hξ i x₀ c G hG _ hc₁ (hc₁'.trans ht₃)) ?_
  refine hEN _ ξ hξ₁ i x₀ _ _ (hG.trim hct ht₃.le) _ ?_ ?_
  · exact div_lt_div_of_pos_right (by linarith) h0
  · rw [div_lt_one h0]
    linarith

/-- The identity is an increasing reparametrisation of the interval. -/
theorem KRel.isEndReparam_id : KRel.IsEndReparam fun t : ℝ => t where
  contDiffOn := contDiffOn_id
  derivWithin_pos t ht := by
    rw [(hasDerivAt_id' t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) t ht)]
    exact one_pos
  apply_neg_one := rfl
  apply_one := rfl

/-- An increasing reparametrisation of the interval reparametrises an arc onto a sub-arc, the
whole arc. -/
theorem KRel.IsEndReparam.isSubArcParam {τ : ℝ → ℝ} (h : KRel.IsEndReparam τ) :
    IsSubArcParam τ :=
  ⟨h.contDiffOn, h.derivWithin_pos, h.mapsTo⟩

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- The system in which one arc is reparametrised is the system reparametrised by the family of
maps which is the identity for the other arcs. -/
theorem update_comp_apply (ξ : Fin k → ℝ → W) (i : Fin k) (ψ : ℝ → ℝ) (j : Fin k) (t : ℝ) :
    Function.update ξ i (fun t => ξ i (ψ t)) j t =
      ξ j (Function.update (fun _ t => t) i ψ j t) := by
  by_cases hj : j = i
  · subst hj
    simp
  · simp [Function.update_of_ne hj]

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- Reparametrising one arc of a system twice is reparametrising it by the composition. -/
theorem update_update_comp (ξ : Fin k → ℝ → W) (i : Fin k) (ψ χ : ℝ → ℝ) :
    Function.update (Function.update ξ i fun t => ξ i (ψ t)) i
      (fun t => Function.update ξ i (fun t => ξ i (ψ t)) i (χ t)) =
      Function.update ξ i fun t => ξ i (ψ (χ t)) := by
  rw [Function.update_idem]
  congr 1
  funext t
  rw [Function.update_self]

/-- The family of maps which is a reparametrisation onto a sub-arc for one index and the
identity for the others consists of reparametrisations onto sub-arcs. -/
theorem isSubArcParam_update (i : Fin k) {ψ : ℝ → ℝ} (hψ : IsSubArcParam ψ) (j : Fin k) :
    IsSubArcParam (Function.update (fun _ t => t) i ψ j) := by
  by_cases hj : j = i
  · subst hj
    simpa using hψ
  · simpa [Function.update_of_ne hj] using isSubArcParam_id

/-- The family of maps which is an increasing reparametrisation of the interval for one index
and the identity for the others consists of increasing reparametrisations. -/
theorem isEndReparam_update (i : Fin k) {τ : ℝ → ℝ} (hτ : KRel.IsEndReparam τ) (j : Fin k) :
    KRel.IsEndReparam (Function.update (fun _ t => t) i τ j) := by
  by_cases hj : j = i
  · subst hj
    simpa using hτ
  · simpa [Function.update_of_ne hj] using KRel.isEndReparam_id

/-- The framed points of a system, all run through in the opposite direction, are a system of
framed points. -/
theorem IsFramedPoints.comp_neg_univ {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ) :
    IsFramedPoints I univ fun i t => ξ i (-t) := by
  have hm : MapsTo (fun t : ℝ => -t) (Icc (-1) 1) (Icc (-1) 1) :=
    fun t ht => ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  refine ⟨fun i => (hξ.1 i).comp contDiff_neg.contMDiff.contMDiffOn hm, fun i t ht h0 => ?_,
    fun i j t ht t' ht' h => ?_, fun i t ht => hξ.2.2.2 i _ (hm ht)⟩
  · have huniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) t :=
      (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)).uniqueMDiffOn t ht
    have hnd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (Icc (-1) 1) t :=
      differentiable_neg.differentiableAt.differentiableWithinAt.mdifferentiableWithinAt
    have had : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (ξ i) (Icc (-1) 1) (-t) :=
      (hξ.1 i (-t) (hm ht)).mdifferentiableWithinAt (by simp)
    have hcomp := mfderivWithin_comp t had hnd hm huniq
    have h1 : mfderivWithin 𝓘(ℝ, ℝ) I (ξ i) (Icc (-1) 1) (-t)
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (Icc (-1) 1) t (1 : ℝ)) = 0 := by
      have := DFunLike.congr_fun (hcomp.symm.trans h0) (1 : ℝ)
      exact this
    rw [mfderivWithin_eq_fderivWithin] at h1
    have h3 : derivWithin (fun t : ℝ => -t) (Icc (-1) 1) t = -1 :=
      (hasDerivAt_id' t).neg.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) t ht)
    have h2 : fderivWithin ℝ (fun t : ℝ => -t) (Icc (-1) 1) t (1 : ℝ) =
        derivWithin (fun t : ℝ => -t) (Icc (-1) 1) t • (1 : ℝ) := by
      simp [derivWithin]
    rw [h3] at h2
    apply hξ.2.1 i (-t) (hm ht)
    refine ContinuousLinearMap.ext_ring ?_
    erw [h2, map_smul] at h1
    exact ((smul_eq_zero.1 h1).resolve_left (by norm_num)).trans rfl
  · obtain ⟨hij, htt⟩ := hξ.2.2.1 i j _ (hm ht) _ (hm ht') h
    exact ⟨hij, neg_injective htt⟩

omit [T2Space W] [IsManifold I ∞ W] in
/-- **A Lebesgue number for the charts along an arc.**  For an arc continuous on `[-1, 1]` there
is `δ > 0` such that every piece of the arc of parameter length less than `δ` about a point lies
in the domain of one chart. -/
theorem exists_pos_forall_mem_chart_source {α : ℝ → W} (hα : ContinuousOn α (Icc (-1) 1)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc (-1 : ℝ) 1, ∃ x₀ : W, ∀ t ∈ Icc (-1 : ℝ) 1, |t - x| < δ →
      α t ∈ (chartAt H x₀).source := by
  have hex : ∀ s : Icc (-1 : ℝ) 1, ∃ u : Set ℝ, IsOpen u ∧
      α ⁻¹' (chartAt H (α s)).source ∩ Icc (-1) 1 = u ∩ Icc (-1) 1 :=
    fun s => (continuousOn_iff'.1 hα) _ (chartAt H (α s)).open_source
  choose u hu hu' using hex
  have hcov : Icc (-1 : ℝ) 1 ⊆ ⋃ s, u s := by
    intro t ht
    have : t ∈ α ⁻¹' (chartAt H (α t)).source ∩ Icc (-1) 1 := ⟨mem_chart_source H (α t), ht⟩
    have h2 := hu' ⟨t, ht⟩
    rw [h2] at this
    exact mem_iUnion.2 ⟨⟨t, ht⟩, this.1⟩
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hu hcov
  refine ⟨δ, hδ, fun x hx => ?_⟩
  obtain ⟨s, hs⟩ := h x hx
  refine ⟨α s, fun t ht htx => ?_⟩
  have h1 : t ∈ u s ∩ Icc (-1) 1 := ⟨hs (by rwa [Metric.mem_ball, Real.dist_eq]), ht⟩
  rw [← hu' s] at h1
  exact h1.1

/-- **From trims at the end of one chart to all trims.**  Let `r` be a transitive relation of
systems of framed points which contains the passage from `ξ` to the system in which `ξ i` is cut
down to its part below a parameter, as long as the part of `ξ i` cut off lies in one chart, and the
passage to increasing reparametrisations of the interval.  Then `r` contains the passage from `ξ` to
the system in which `ξ i` is cut down to its part below `h`, for `-1 < h ≤ 1`. -/
theorem rel_edgeMap_of_trim {r : (Fin k → ℝ → W) → (Fin k → ℝ → W) → Prop}
    (htrans : ∀ ξ ξ' ξ'', r ξ ξ' → r ξ' ξ'' → r ξ ξ'')
    (hrep : ∀ ξ, IsFramedPoints I univ ξ → ∀ (i : Fin k) (τ : ℝ → ℝ), KRel.IsEndReparam τ →
      r ξ (Function.update ξ i fun t => ξ i (τ t)))
    (htrim : ∀ ξ, IsFramedPoints I univ ξ → ∀ (i : Fin k) (x₀ : W) (c t₃ : ℝ), -1 ≤ c → c < t₃ →
      t₃ < 1 → (∀ t ∈ Icc c 1, ξ i t ∈ (chartAt H x₀).source) →
      r ξ (Function.update ξ i fun t => ξ i (edgeMap t₃ t)))
    {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ) (i : Fin k) {h : ℝ} (hh : -1 < h)
    (hh1 : h ≤ 1) : r ξ (Function.update ξ i fun t => ξ i (edgeMap h t)) := by
  obtain ⟨δ, hδ, hcov⟩ := exists_pos_forall_mem_chart_source (H := H) (hξ.1 i).continuousOn
  -- one step
  have step : ∀ h h' : ℝ, -1 < h' → h' < h → h ≤ 1 → h - h' ≤ δ / 2 →
      r (Function.update ξ i fun t => ξ i (edgeMap h t))
        (Function.update ξ i fun t => ξ i (edgeMap h' t)) := by
    intro h h' hh' hlt hh1 hd
    have hh : -1 < h := hh'.trans hlt
    have h0 : 0 < h + 1 := by linarith
    obtain ⟨x₀, hx₀⟩ := hcov h ⟨hh.le, hh1⟩
    have he₁ : -1 ≤ max (-1) (h' - δ / 4) := le_max_left _ _
    have he₂ : h' - δ / 4 ≤ max (-1) (h' - δ / 4) := le_max_right _ _
    have he₃ : max (-1) (h' - δ / 4) < h' := max_lt hh' (by linarith)
    have hc := div_mem_Icc_of_mem_Icc hh ⟨he₁, (he₃.trans hlt).le⟩
    have key := htrim _ (hξ.trimPoints i hh hh1) i x₀
      ((2 * max (-1) (h' - δ / 4) - (h - 1)) / (h + 1)) ((2 * h' - (h - 1)) / (h + 1))
      hc.1 (div_lt_div_of_pos_right (by linarith) h0) (by rw [div_lt_one h0]; linarith) ?_
    · rw [trimPoints, update_update_comp] at key
      simpa only [edgeMap_edgeMap, edgeMap_div hh] using key
    · intro t ht
      rw [trimPoints_self]
      have htm : t ∈ Icc (-1 : ℝ) 1 := ⟨hc.1.trans ht.1, ht.2⟩
      have hm := edgeMap_mem_Icc hh htm
      have hge : max (-1) (h' - δ / 4) ≤ edgeMap h t := by
        have h1 : edgeMap h ((2 * max (-1) (h' - δ / 4) - (h - 1)) / (h + 1)) ≤ edgeMap h t :=
          (edgeMap_le_edgeMap hh).2 ht.1
        rwa [edgeMap_div hh] at h1
      exact hx₀ _ ⟨hm.1, hm.2.trans hh1⟩ (abs_lt.2 ⟨by linarith, by linarith [hm.2]⟩)
  -- finitely many steps
  have key : ∀ n : ℕ, ∀ h : ℝ, -1 < h → h ≤ 1 → 1 - h ≤ n * (δ / 2) →
      r ξ (Function.update ξ i fun t => ξ i (edgeMap h t)) := by
    intro n
    induction n with
    | zero =>
      intro h _ hh1 hn
      obtain rfl : h = 1 := by
        simp only [Nat.cast_zero, zero_mul] at hn
        linarith
      simpa only [edgeMap_one] using hrep ξ hξ i _ KRel.isEndReparam_id
    | succ n ih =>
      intro h hh hh1 hn
      by_cases hle : 1 - h ≤ n * (δ / 2)
      · exact ih h hh hh1 hle
      · rw [not_le] at hle
        have hn0 : (0 : ℝ) ≤ n * (δ / 2) := by positivity
        have hlt : h < min 1 (h + δ / 2) := lt_min (by linarith) (by linarith)
        have h₀n : 1 - min 1 (h + δ / 2) ≤ n * (δ / 2) := by
          rcases le_total 1 (h + δ / 2) with h1 | h1
          · rw [min_eq_left h1]
            linarith
          · rw [min_eq_right h1]
            push_cast at hn
            linarith
        exact htrans _ _ _ (ih _ (hh.trans hlt) (min_le_left _ _) h₀n)
          (step _ _ hh hlt (min_le_left _ _) (by linarith [min_le_right 1 (h + δ / 2)]))
  obtain ⟨n, hn⟩ := exists_nat_ge ((1 - h) / (δ / 2))
  exact key n h hh hh1 (by rwa [div_le_iff₀ (by linarith)] at hn)

/-- **From trims at the end of one chart to sub-arcs.**  In the situation of
`Skein.rel_edgeMap_of_trim`, let the relation `r` also be compatible with the reversal of all framed
points.  Then it contains the passage from `ξ` to the system in which `ξ i` is replaced by a
sub-arc: the upper end of `ξ i` is trimmed, then the lower end, which is the upper end after
reversal, and the sub-arc so obtained is the given one up to an increasing reparametrisation of the
interval. -/
theorem rel_subArc_of_trim {r : (Fin k → ℝ → W) → (Fin k → ℝ → W) → Prop}
    (htrans : ∀ ξ ξ' ξ'', r ξ ξ' → r ξ' ξ'' → r ξ ξ'')
    (hneg : ∀ ξ ξ', r (fun i t => ξ i (-t)) (fun i t => ξ' i (-t)) → r ξ ξ')
    (hrep : ∀ ξ, IsFramedPoints I univ ξ → ∀ (i : Fin k) (τ : ℝ → ℝ), KRel.IsEndReparam τ →
      r ξ (Function.update ξ i fun t => ξ i (τ t)))
    (htrim : ∀ ξ, IsFramedPoints I univ ξ → ∀ (i : Fin k) (x₀ : W) (c t₃ : ℝ), -1 ≤ c → c < t₃ →
      t₃ < 1 → (∀ t ∈ Icc c 1, ξ i t ∈ (chartAt H x₀).source) →
      r ξ (Function.update ξ i fun t => ξ i (edgeMap t₃ t)))
    {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ) (i : Fin k) {φ : ℝ → ℝ}
    (hφ : IsSubArcParam φ) : r ξ (Function.update ξ i (ξ i ∘ φ)) := by
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := left_mem_Icc.2 (by norm_num)
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := right_mem_Icc.2 (by norm_num)
  have hab : φ (-1) < φ 1 := hφ.strictMonoOn hm1 h1 (by norm_num)
  have ha := hφ.2.2 hm1
  have hb := hφ.2.2 h1
  have hbb : -1 < φ 1 := lt_of_le_of_lt ha.1 hab
  have hb0 : 0 < φ 1 + 1 := by linarith
  have hba : 0 < φ 1 - φ (-1) := by linarith
  -- the upper end: the part of `ξ i` below `φ 1`
  have hξ₁ : IsFramedPoints I univ (Function.update ξ i fun t => ξ i (edgeMap (φ 1) t)) :=
    hξ.trimPoints i hbb hb.2
  have s1 := rel_edgeMap_of_trim htrans hrep htrim hξ i hbb hb.2
  -- the lower end: the trim at the upper end of the reversed system
  have hdm := div_mem_Icc_of_mem_Icc hbb ⟨ha.1, hab.le⟩
  have hdlt : (2 * φ (-1) - (φ 1 - 1)) / (φ 1 + 1) < 1 := by
    rw [div_lt_one hb0]
    linarith
  have hψ : IsSubArcParam fun t => -edgeMap (-((2 * φ (-1) - (φ 1 - 1)) / (φ 1 + 1))) (-t) := by
    have := IsSubArcParam.affine
      (c := (-((2 * φ (-1) - (φ 1 - 1)) / (φ 1 + 1)) + 1) / 2)
      (d := (1 - -((2 * φ (-1) - (φ 1 - 1)) / (φ 1 + 1))) / 2) (by linarith)
      (by linarith [hdm.1]) (by linarith)
    refine this.congr fun t _ => ?_
    simp only [edgeMap]
    ring
  have hξ₂ := hξ₁.update_comp_univ i hψ
  have s2r := rel_edgeMap_of_trim htrans hrep htrim hξ₁.comp_neg_univ i
    (h := -((2 * φ (-1) - (φ 1 - 1)) / (φ 1 + 1))) (by linarith) (by linarith [hdm.1])
  have e2 : (Function.update (fun j t => Function.update ξ i (fun t => ξ i (edgeMap (φ 1) t)) j
      (-t)) i fun t => Function.update ξ i (fun t => ξ i (edgeMap (φ 1) t)) i
        (-edgeMap (-((2 * φ (-1) - (φ 1 - 1)) / (φ 1 + 1))) t)) =
      fun j t => Function.update (Function.update ξ i fun t => ξ i (edgeMap (φ 1) t)) i
        (Function.update ξ i (fun t => ξ i (edgeMap (φ 1) t)) i ∘
          fun t => -edgeMap (-((2 * φ (-1) - (φ 1 - 1)) / (φ 1 + 1))) (-t)) j (-t) := by
    funext j t
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Function.update_of_ne hj]
  rw [e2] at s2r
  -- the sub-arc is the affine image of `[-1, 1]`, reparametrised
  have hτ : KRel.IsEndReparam fun t => (2 * φ t - (φ 1 + φ (-1))) / (φ 1 - φ (-1)) := by
    refine ⟨((contDiffOn_const.mul hφ.1).sub contDiffOn_const).div_const _, fun t ht => ?_, ?_, ?_⟩
    · have hd : HasDerivWithinAt φ (derivWithin φ (Icc (-1) 1) t) (Icc (-1) 1) t :=
        (hφ.1.differentiableOn (by simp) t ht).hasDerivWithinAt
      rw [(((hd.const_mul 2).sub_const _).div_const _).derivWithin
        (uniqueDiffOn_Icc (by norm_num) t ht)]
      exact div_pos (mul_pos two_pos (hφ.2.1 t ht)) hba
    · field_simp
      ring
    · field_simp
      ring
  have s3 := hrep _ hξ₂ i _ hτ
  have e3 : Function.update (Function.update (Function.update ξ i fun t => ξ i (edgeMap (φ 1) t)) i
      (Function.update ξ i (fun t => ξ i (edgeMap (φ 1) t)) i ∘
        fun t => -edgeMap (-((2 * φ (-1) - (φ 1 - 1)) / (φ 1 + 1))) (-t))) i
      (fun t => Function.update (Function.update ξ i fun t => ξ i (edgeMap (φ 1) t)) i
        (Function.update ξ i (fun t => ξ i (edgeMap (φ 1) t)) i ∘
          fun t => -edgeMap (-((2 * φ (-1) - (φ 1 - 1)) / (φ 1 + 1))) (-t)) i
        ((2 * φ t - (φ 1 + φ (-1))) / (φ 1 - φ (-1)))) = Function.update ξ i (ξ i ∘ φ) := by
    funext j t
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, Function.comp_apply]
      congr 1
      simp only [edgeMap]
      field_simp
      ring
    · simp [Function.update_of_ne hj]
  rw [e3] at s3
  exact htrans _ _ _ (htrans _ _ _ s1 (hneg _ _ s2r)) s3

/-- **Sub-arcs of one framed point.**  Assume that every collar in a chart of the end piece of a
framed point has the end normal form.  Then the relative skein modules of a system of framed
points `ξ` and of the system in which the framed point `ξ i` is replaced by a sub-arc `ξ i ∘ φ`
are identified by a sub-band equivalence. -/
theorem subBandEquivalent_subArc_of (o : Manifold.Orientation I W) (R : Type*) [CommRing R]
    (A : Rˣ)
    (hEN : ∀ ξ ξ' : Fin k → ℝ → W, IsFramedPoints I univ ξ → ∀ (i : Fin k) (x₀ : W) (c : ℝ)
      (G : ℝ × ℝ → E), IsChartCollar I ξ i x₀ c 1 G → ∀ c₁ : ℝ, c < c₁ → c₁ < 1 →
      HasEndNormalForm o ξ i (collarMap I x₀ G) c₁ R A (Directed.RelSkeinModule o univ ξ' R A))
    {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ) (i : Fin k) {φ : ℝ → ℝ}
    (hφ : IsSubArcParam φ) :
    SubBandEquivalent I o ξ (Function.update ξ i (ξ i ∘ φ)) R A := by
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  obtain ⟨-, -, -, h⟩ := rel_subArc_of_trim (I := I) (r := fun ξ ξ' => ∃ φ : Fin k → ℝ → ℝ,
    (∀ i, IsSubArcParam (φ i)) ∧ (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t = ξ i (φ i t)) ∧
      (IsFramedPoints I univ ξ → SubBandEquivalent I o ξ ξ' R A))
    (fun ξ ξ' ξ'' ⟨φ, hφ, he, h⟩ ⟨φ', hφ', he', h'⟩ => ⟨fun i => φ i ∘ φ' i,
      fun i => (hφ i).comp (hφ' i), fun i t ht => (he' i t ht).trans (he i _ ((hφ' i).2.2 ht)),
      fun hξ => (h hξ).trans (h' ((hξ.comp_univ hφ).congr_univ he)) hξ hφ hφ' he he'⟩)
    (fun ξ ξ' ⟨φ, hφ, he, h⟩ => ⟨fun i t => -φ i (-t), fun i => (hφ i).neg_comp_neg,
      fun i t ht => by simpa using he i _ (hneg t ht),
      fun hξ => (h hξ.comp_neg_univ).of_comp_neg hξ⟩)
    (fun ξ hξ i τ hτ => ⟨_, isSubArcParam_update i hτ.isSubArcParam,
      fun j t _ => update_comp_apply ξ i τ j t, fun _ => subBandEquivalent_of_isEndReparam o hξ
        (isEndReparam_update i hτ) (fun j t _ => update_comp_apply ξ i τ j t) R A⟩)
    (fun ξ hξ i x₀ c t₃ hc hct ht₃ hs => ⟨_, isSubArcParam_update i
      (isSubArcParam_edgeMap (hc.trans_lt hct) ht₃.le), fun j t _ => update_comp_apply ξ i _ j t,
      fun _ => subBandEquivalent_trim_of o R A hEN hξ i x₀ hc hct ht₃ hs⟩) hξ i hφ
  exact h hξ

end Skein
