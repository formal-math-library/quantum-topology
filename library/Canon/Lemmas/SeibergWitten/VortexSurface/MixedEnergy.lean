/-
The energy of solutions in the region of a line, for combinations of late paths of perturbations.
-/
import Canon.Lemmas.MonopoleFloer.Lines.NearMixtures
import Canon.Lemmas.SeibergWitten.VortexSurface.FluxBorder
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionEnergy

/-!
# The energy along combinations of late paths

Two sequences of paths of perturbations tend to the lines of a family for two near parameters. We
consider the solutions for their combinations which lie in the region of the line in between. They
have bounded energy.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_eventually_integral_sq_le`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {P : DataPath Y} {s : ℝ} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : GradedLabel A}
  {R E₀ h a ε E C v α v' S : ℝ} {Ξ : ℝ → ℝ → Y → Fin 3 → ℝ} {φ : ℝ → ℝ}

/-- **The energy of solutions** in the regions of a family of lines, for the combinations of two
late paths of perturbations. -/
theorem exists_forall_eventually_integral_sq_le
    (H : (P.datum s).IsRegionFamily lab l R E₀ h a ε E C v α v' S Ξ φ) (h0 : 0 < h)
    (hε : ε ≤ 1 / 2) (hR : 0 < R) (hE : 5 * (E₀ + (a + 5) / h + R + 20) + 2 ≤ E)
    (hla : A l.label ≤ a) {S' : ℝ} (hS' : S ≤ S') (u₀ : ℝ) :
    let w (u t : ℝ) : Y → Fin 3 → ℝ := exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u t)
    ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, |u - u₀| ≤ δ → |u' - u₀| ≤ δ →
      ∀ {X X' : ℕ → (P.datum s).LabelledDatum lab a} {c : ℕ → ℝ}
        {p p' : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y},
        IsPlaceSequence X X' (w u) (fun t => w ((TimeLine.step u u').toFun t) S) S' c p →
        IsPlaceSequence X X' (w u') (fun _ => w u' S) S' c p' → ∀ {β β' η : ℕ → ℝ},
        Tendsto β atTop (𝓝 0) → Tendsto β' atTop (𝓝 0) → Tendsto η atTop (𝓝 0) → (∀ n, 0 < η n) →
        ∀ᶠ n in atTop, ∀ r ∈ Icc (0 : ℝ) 1, ∀ ζ,
          IsSmallForm (P.frame s) (η n) (fun _ : Fin 1 => 0) ζ → ∀ {z x y x₀ y₀ m k k'},
            IsFlowOn (P.datum s).isLocalFrameOn (P.datum s).field
              (mixedPath (p n) (p' n) r (familyCorrection P s Ξ S (c n) u u' r + ζ)) univ z →
            TendsToField (P.datum s).frame atBot z x → TendsToField (P.datum s).frame atTop z y →
            IsStationary (P.datum s).isLocalFrameOn (P.datum s).field (X n).perturbation x →
            IsStationary (P.datum s).isLocalFrameOn (P.datum s).field (X' n).perturbation y →
            IsStationary (P.datum s).isLocalFrameOn (P.datum s).field (X n).perturbation x₀ →
            IsStationary (P.datum s).isLocalFrameOn (P.datum s).field (X' n).perturbation y₀ →
            (X n).toChange.datum.functional x ≤ (X n).toChange.datum.functional x₀ →
            (X' n).toChange.datum.functional y₀ ≤ (X' n).toChange.datum.functional y →
            (X n).toChange.datum.HasDegree x₀ k → (X' n).toChange.datum.HasDegree y₀ k' →
            k' ≤ k + 1 → m ≤ l → x₀ ∈ lab m →
            fluxBorder P s (Ξ (AffineMap.lineMap u u' r)) (φ (AffineMap.lineMap u u' r)) R
              (AffineMap.lineMap (β n) (β' n) r) z ≤ 0 → ∀ a b, a ≤ b →
              ∫ t in a..b, fieldNorm (P.datum s).frame 0 (timeDeriv 1 z t) ^ 2 ≤ E := by
  borelize Y
  intro w
  have hS := (H.isRegionLine (left_mem_Icc.2 zero_le_one)).nonneg
  obtain ⟨N, hN⟩ := exists_forall_isNearPath_mixedPath (P := P) (s := s) H.isSmooth hS
    (fun u t ht => (H.eq_left u ht).trans (H.eq_left u le_rfl).symm)
    (fun u hu t ht => (H.isRegionLine hu).eq_right ht) hS'
  obtain ⟨ρ, hρ, hE'⟩ := H.exists_forall_integral_sq_le rfl h0 hε hR hE hla N u₀
  obtain ⟨δ, hδ, hN⟩ := hN u₀ hρ
  refine ⟨min δ ρ, lt_min hδ hρ, fun u hu u' hu' huδ huδ' X X' c p p' hp hp' β β' η hβ hβ' hη
    hη0 => ?_⟩
  have hl : (P.datum s).TendsToForm (fun n => (X n).perturbation)
      (exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ 0 (-S))) :=
    H.eq_left u (neg_le_neg hS') ▸ hp.tendsToForm_left
  have hr : (P.datum s).TendsToForm (fun n => (X' n).perturbation)
      (exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u' S)) := by
    have h1 : w u' S' + w u' S - w u' S = w u' S := (add_sub_cancel_right _ _).trans
      (congrArg (exactForm (Y := Y) (P.isLocalFrameOn s)) ((H.isRegionLine hu').eq_right hS'))
    exact (congrArg ((P.datum s).TendsToForm fun n => (X' n).perturbation) h1).mp
      hp'.tendsToForm_right
  filter_upwards [hN u hu u' hu' (huδ.trans (min_le_left _ _)) (huδ'.trans (min_le_left _ _)) hp hp'
    hη hη0, hE' u' hu' (huδ'.trans (min_le_right _ _)) hl hr, hβ.eventually_le_const one_pos,
    hβ'.eventually_le_const one_pos] with n h1 h2 h3 h4 r hr ζ hζ z x y x₀ y₀ m k k' hz hzx hzy hx
      hy hx₀ hy₀ hxx hyy hk hk' hkk hm hxm hb
  refine h2 (c := (X n).toChange) (c' := (X' n).toChange) rfl rfl _
    ((convex_Icc 0 1).lineMap_mem hu hu' hr) ((convex_closedBall u₀ ρ).lineMap_mem
      (huδ.trans (min_le_right _ _)) (huδ'.trans (min_le_right _ _)) hr) (h1 r hr ζ hζ) hz hzx hzy
        hx hy hx₀ hy₀ hxx hyy hk hk' hkk hm hxm ?_
  have h5 : AffineMap.lineMap (β n) (β' n) r ≤ 1 := (convex_Iic (1 : ℝ)).lineMap_mem h3 h4 hr
  have h6 : ((P.datum s).velocityFlux (Ξ (AffineMap.lineMap u u' r)) z -
    φ (AffineMap.lineMap u u' r)) ^ 2 - R ^ 2 - AffineMap.lineMap (β n) (β' n) r ≤ 0 := hb
  exact abs_le_of_sq_le_sq (by nlinarith) (by linarith)

end FurtherProofs.MonopoleKnot.DataPath
