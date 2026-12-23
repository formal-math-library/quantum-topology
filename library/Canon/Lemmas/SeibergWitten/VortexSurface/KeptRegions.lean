/-
Combinations of late paths of perturbations keep the regions of a family of lines.
-/
import Canon.Lemmas.MonopoleFloer.Lines.FallingSequences
import Canon.Lemmas.MonopoleFloer.Lines.StillLowLines
import Canon.Lemmas.SeibergWitten.VortexSurface.LateRegions
import Canon.Lemmas.SeibergWitten.VortexSurface.MixedEnergy

/-!
# Regions along combinations of late paths

Two sequences of paths of perturbations tend to the lines of a family for two near parameters. Each
line has a region of solutions. We consider the combinations of late paths, and the region of the
line in between. The solutions in this region keep the labels, and they keep the pairs of small
values.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_eventually_keepsRegion`
-/

open Filter MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}

/-- The one-forms of a family of lines are bounded. -/
private theorem exists_forall_abs_le {s : ℝ} {Λ : Type*} {A : Λ → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : GradedLabel A}
    {R E₀ h a ε E C v α v' S : ℝ} {Ξ : ℝ → ℝ → Y → Fin 3 → ℝ} {φ : ℝ → ℝ}
    (H : (P.datum s).IsRegionFamily lab l R E₀ h a ε E C v α v' S Ξ φ) : ∃ K, ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ t y k, |exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u t) y k| ≤ K := by
  have hS := (H.isRegionLine (left_mem_Icc.2 zero_le_one)).nonneg
  obtain ⟨K, hK⟩ := (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -S) (b := S))).prod (isCompact_univ (X := Y))).exists_bound_of_continuousOn
      (isSmoothFunctionFamily_exactForm (P.isLocalFrameOn s) H.isSmooth).continuous.continuousOn
  refine ⟨K, fun u hu t y k => ?_⟩
  have key {t : ℝ} (ht : t ∈ Icc (-S) S) :
      |exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u t) y k| ≤ K :=
    (norm_le_pi_norm _ k).trans (hK ((u, t), y) ⟨⟨hu, ht⟩, mem_univ y⟩)
  rcases le_total t (-S) with ht | ht
  · rw [H.eq_left u ht, ← H.eq_left u le_rfl]
    exact key ⟨le_rfl, by linarith⟩
  rcases le_total S t with ht' | ht'
  · rw [H.eq_right u ht']
    exact key ⟨by linarith, le_rfl⟩
  · exact key ⟨ht, ht'⟩

/-- **Late monopoles keep the regions.**  Two sequences of paths of perturbations tend to near
members of a family of lines with regions. The solutions for their combinations keep the region of
the line in between, and they keep the pairs of small values. -/
theorem exists_forall_eventually_keepsRegion [MeasurableSpace Y] [BorelSpace Y]
    (hP : ∀ t, P.frame t = P.frame 0) : ∃ C₀ > 0,
    ∀ {s : ℝ} {Λ : Type} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)}
      {l : GradedLabel A} {R E₀ h a ε E C v α v' S : ℝ} {Ξ : ℝ → ℝ → Y → Fin 3 → ℝ} {φ : ℝ → ℝ},
      C₀ ≤ C → (P.datum s).IsRegionFamily lab l R E₀ h a ε E C v α v' S Ξ φ → 0 < h → ε ≤ 1 / 2 →
      0 < R → 0 ≤ E₀ → 5 * (E₀ + (a + 5) / h + R + 20) + 2 ≤ E → A l.label ≤ a → ∀ {α₀ : ℝ},
      α₀ < v → ∀ {S' : ℝ}, S ≤ S' →
      let w (u t : ℝ) : Y → Fin 3 → ℝ := exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u t)
      ∀ u₀ ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, |u - u₀| ≤ δ →
        |u' - u₀| ≤ δ → ∀ {X X' : ℕ → (P.datum s).LabelledDatum lab a},
        (∀ n, (X n).allowed ⊆ ((P.datum s).lowChange (X n).isTame α₀).allowed) →
        (∀ n, ((P.datum s).lowChange (X' n).isTame α).allowed ⊆ (X' n).allowed) → ∀ {c : ℕ → ℝ}
          {p p' : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y},
        IsPlaceSequence X X' (w u) (fun t => w ((TimeLine.step u u').toFun t) S) S' c p →
        IsPlaceSequence X X' (w u') (fun _ => w u' S) S' c p' → ∀ {β β' η : ℕ → ℝ},
        Tendsto β atTop (𝓝 0) → Tendsto β' atTop (𝓝 0) → Tendsto η atTop (𝓝 0) → (∀ n, 0 < η n) →
        ∀ᶠ n in atTop, (X n).HasFallingLabels l ∧ (X' n).HasFallingLabels l ∧
          ∀ r ∈ Icc (0 : ℝ) 1, ∀ ζ, IsSmallForm (P.frame s) (η n) (fun _ : Fin 1 => 0) ζ →
            let q := mixedPath (p n) (p' n) r (familyCorrection P s Ξ S (c n) u u' r + ζ)
            KeepsPairs (X n) (X' n) q ∧ KeepsRegion (X n) (X' n) l q (fluxBorder P s
              (Ξ (AffineMap.lineMap u u' r)) (φ (AffineMap.lineMap u u' r)) R
                (AffineMap.lineMap (β n) (β' n) r)) := by
  obtain ⟨C₀, hC₀, hpairs⟩ := exists_forall_keepsPairs P hP
  refine ⟨C₀, hC₀, fun {s Λ A lab l R E₀ h a ε E C v α v' S Ξ φ} hC H h0 hε hR hE₀ hE hla {α₀} hα
    {S'} hS' => ?_⟩
  intro w u₀ hu₀
  have hS := (H.isRegionLine (left_mem_Icc.2 zero_le_one)).nonneg
  obtain ⟨K, hK⟩ := exists_forall_abs_le H
  obtain ⟨N, hN⟩ := exists_forall_isNearPath_mixedPath (P := P) (s := s) H.isSmooth hS
    (fun u t ht => (H.eq_left u ht).trans (H.eq_left u le_rfl).symm)
    (fun u hu t ht => H.eq_right u ht) hS'
  obtain ⟨ρ, hρ, hpairs⟩ := hpairs s K N (sub_pos.2 hα)
  obtain ⟨δ₁, hδ₁, hN⟩ := hN u₀ hρ
  obtain ⟨δ₂, hδ₂, hB⟩ := exists_forall_eventually_integral_sq_le H h0 hε hR hE hla hS' u₀
  obtain ⟨δ₃, hδ₃, hC'⟩ := exists_forall_eventually_confined H hR rfl u₀ hu₀
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun u hu u' hu' hd hd' X X' hX hX' c p p'
    hp hp' β β' η hβ hβ' hη hη0 => ?_⟩
  obtain ⟨hd1, hd2, hd3⟩ := (le_min_iff.trans (and_congr_right fun _ => le_min_iff)).1 hd
  obtain ⟨hd1', hd2', hd3'⟩ := (le_min_iff.trans (and_congr_right fun _ => le_min_iff)).1 hd'
  have hfall {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ht : t = -S ∨ t = S)
      {X : ℕ → (P.datum s).LabelledDatum lab a}
      (hX : (P.datum s).TendsToForm (fun n => (X n).perturbation) (w u t)) :
      ∀ᶠ n in atTop, (X n).HasFallingLabels l := by
    obtain ⟨b, b', h1, h2, -⟩ := (H.isRegionLine hu).exists_isLevelEnd
    have hE' : 5 * ((a + 4) / h) + 2 ≤ E := by
      have h3 : (a + 4) / h ≤ (a + 5) / h := by gcongr; norm_num
      linarith
    rcases ht with rfl | rfl
    exacts [h1.isClusterLabelling.eventually_hasFallingLabels h0 (by linarith) hE'
      (left_mem_Icc.2 zero_le_one) hX hla, h2.isClusterLabelling.eventually_hasFallingLabels h0
        (by linarith) hE' (left_mem_Icc.2 zero_le_one) hX hla]
  have hw (u : ℝ) : w u (-S') = w u (-S) ∧ w u S' = w u S :=
    ⟨congrArg (exactForm (Y := Y) (P.isLocalFrameOn s))
      ((H.eq_left u (neg_le_neg hS')).trans (H.eq_left u le_rfl).symm),
      congrArg (exactForm (Y := Y) (P.isLocalFrameOn s)) (H.eq_right u hS')⟩
  have hl := (hw u).1 ▸ hp.tendsToForm_left
  have hr := hp'.tendsToForm_right
  rw [add_sub_cancel_right, (hw u').2] at hr
  filter_upwards [hfall hu (.inl rfl) hl, hfall hu' (.inr rfl) hr,
    hN u hu u' hu' hd1 hd1' hp hp' hη hη0, hB u hu u' hu' hd2 hd2' hp hp' hβ hβ' hη hη0,
    hC' u hu u' hu' hd3 hd3' hS' hp hp' hβ hβ' hη hη0,
    hp.tendsto_atTop.eventually_ge_atTop S] with n h1 h2 h3 h4 h5 h6
  refine ⟨h1, h2, fun r hr ζ hζ => ⟨?_, ?_⟩⟩
  · have hv := (convex_Icc (0 : ℝ) 1).lineMap_mem hu hu' hr
    have hL := H.isRegionLine hv
    have hends {t : ℝ} (ht : c n + 1 < |t|) {Q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
        (h7 : p n t = Q) (h8 : p' n t = Q) :
        mixedPath (p n) (p' n) r (familyCorrection P s Ξ S (c n) u u' r + ζ) t = Q := by
      have h9 := (familyCorrection_eq_zero (P := P) (s := s) (Ξ := Ξ) u u' (fun u t => H.eq_left u)
        (fun u t => H.eq_right u) h6 hS).1 r t ht
      have h10 : ζ t = 0 := hζ.eq_zero fun _ h10 => by
        rw [zero_add] at h10
        rw [abs_of_nonneg h10.1] at ht
        linarith [h10.2]
      refine funext fun x => ?_
      rw [mixedPath, Pi.add_apply, h7, h8, h9, h10, ← add_smul, sub_add_cancel, one_smul, add_zero,
        Prod.mk_zero_zero, add_zero]
    apply hpairs hL.isSmooth (fun t ht => hL.eq_left ht) (fun t ht => hL.eq_right ht) hC (hK _ hv)
      (h3 r hr ζ hζ) (hX n) (hX' n)
    · filter_upwards [eventually_le_atBot (-S'), eventually_lt_atBot (-(c n + 1))] with t ht ht'
      exact hends (lt_abs.2 (.inr (by linarith))) (hp.eq_left n t ht) (hp'.eq_left n t ht)
    · filter_upwards [eventually_ge_atTop (c n + S'), eventually_gt_atTop (c n + 1)] with t ht ht'
      exact hends (lt_abs.2 (.inl ht')) (hp.eq_right n t ht) (hp'.eq_right n t ht)
    · intro hf
      have h7 := hL.add_integral_lt hf
      linarith
  · intro z x y x₀ y₀ m m' k k' hz hzx hzy hx hy hx₀ hy₀ hxx hyy hk hk' hkk hm hxm hb hm' hxm'
    exact h5 r hr ζ hζ hz hzx hzy hx hy (h4 r hr ζ hζ hz hzx hzy hx hy hx₀ hy₀ hxx hyy hk hk' hkk hm
      hxm hb) hb (hm'.trans hm) hxm'

end FurtherProofs.MonopoleKnot.DataPath
