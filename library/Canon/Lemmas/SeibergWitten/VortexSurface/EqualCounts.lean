/-
Different equations of one line count the same solutions.
-/
import Canon.Lemmas.MonopoleFloer.Lines.CountedTrajectories
import Canon.Lemmas.MonopoleFloer.Lines.SmallForms
import Canon.Lemmas.SeibergWitten.VortexSurface.KeptRegions
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionCounts

/-!
# Solutions for different equations of one line

Late perturbations tend to the one-forms of a line with a region, and there are many sequences of
paths of perturbations which do.  The numbers of solutions in the region for two of them differ by a
boundary only, between generators with one label.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.IsLineSequence.comp`: subsequences.
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_isCountMap_eq`: **two equations of one
  line**.
-/

open Filter Finsupp Manifold MonopoleFloer Set
open scoped ContDiff Manifold Topology

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}

/-- Subsequences of a sequence of lines. -/
theorem IsLineSequence.comp {s : ℝ} {Λ : Type*} {A : Λ → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}
    {X X' : ℕ → (P.datum s).LabelledDatum lab a} {w : ℝ → Y → Fin 3 → ℝ} {S : ℝ}
    {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} (h : IsLineSequence X X' w S p)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : IsLineSequence (X ∘ φ) (X' ∘ φ) w S (p ∘ φ) where
  tendsToForm_left :=
    let ⟨E, i, j, k, Q, ε, hε, h⟩ := h.tendsToForm_left
    ⟨E, i, j, k, Q, ε ∘ φ, hε.comp hφ, fun _ => h _⟩
  tendsToForm_right :=
    let ⟨E, i, j, k, Q, ε, hε, h⟩ := h.tendsToForm_right
    ⟨E, i, j, k, Q, ε ∘ φ, hε.comp hφ, fun _ => h _⟩
  exists_eq :=
    let ⟨θ, h1, h2, h3⟩ := h.exists_eq
    ⟨θ ∘ φ, fun _ => h1 _, fun a ha b hb k => (h2 a ha b hb k).comp hφ, fun _ => h3 _⟩

/-- **Two equations of one line** have the same number of solutions in the region, up to a boundary.
The solutions do not raise labels. -/
theorem exists_forall_isCountMap_eq (hP : ∀ t, P.frame t = P.frame 0) : ∃ C₀ > 0, ∀ {s : ℝ}
    {Λ : Type} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : GradedLabel A}
    {R E₀ h a ε E C v α v' S : ℝ} {Ξ : ℝ → ℝ → Y → Fin 3 → ℝ} {φ : ℝ → ℝ}, C₀ ≤ C →
    (P.datum s).IsRegionFamily lab l R E₀ h a ε E C v α v' S Ξ φ → ContDiff ℝ ∞ φ → 0 < h →
    ε ≤ 1 / 2 → 0 < R → 0 ≤ E₀ → 5 * (E₀ + (a + 5) / h + R + 20) + 2 ≤ E → A l.label ≤ a →
    ∀ {α₀ : ℝ}, α₀ < v → ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 →
    ∀ {X X' : ℕ → (P.datum s).LabelledDatum lab a},
    (∀ n, (X n).allowed ⊆ ((P.datum s).lowChange (X n).isTame α₀).allowed) →
    (∀ n, ((P.datum s).lowChange (X' n).isTame α).allowed ⊆ (X' n).allowed) → ∀ {T T' : ℝ},
    (∀ t ≤ -T, Ξ u t = Ξ u (-T)) → (∀ t ≥ T, Ξ u t = Ξ u T) → 1 ≤ T →
    (∀ t ≤ -T', Ξ u t = Ξ u (-T')) → (∀ t ≥ T', Ξ u t = Ξ u T') → 1 ≤ T' →
    ∀ {p p' : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {β β' : ℕ → ℝ},
    IsLineSequence X X' (fun t => exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u t)) T p →
    IsLineSequence X X' (fun t => exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u t)) T' p' →
    Tendsto β atTop (𝓝 0) → Tendsto β' atTop (𝓝 0) → ∀ᶠ n in atTop,
      ∀ {σ : (X n).toChange.datum.CriticalClass}, (∃ y ∈ lab l, σ.IsRepresentedBy y) → ∀ {f},
        IsCountMap (X n) (X' n) (p n) (fluxBorder P s (Ξ u) (φ u) R (β n)) f →
        (∀ g, f (single σ 1) g ≠ 0 → ∃ m ≤ l, ∃ y ∈ lab m, g.IsRepresentedBy y) ∧
        ((∀ g, (X n).label g = l.label → g = σ) → ∀ {f'},
          IsCountMap (X n) (X' n) (p' n) (fluxBorder P s (Ξ u) (φ u) R (β' n)) f' →
          ∃ z : (X' n).toChange.datum.CriticalClass →₀ ℤ,
            (∀ g, z g ≠ 0 → (X' n).label g = l.label) ∧ ∀ g, (X' n).label g = l.label →
              f' (single σ 1) g = f (single σ 1) g + (X' n).counted.differential z g) := by
  borelize Y
  obtain ⟨C₀, hC₀, hlate⟩ := exists_forall_eventually_keepsRegion hP
  refine ⟨C₀, hC₀, fun {s Λ A lab l R E₀ h a ε E C v α v' S Ξ φ} hC hΞ hφ hh hε hR hE₀ hE hl {α₀}
    hα₀ {u} hu {X X'} hX hX' {T T'} hl₁ hr₁ hT hl₂ hr₂ hT' {p p' β β'} hp hp' hβ hβ' => ?_⟩
  let w (t : ℝ) : Y → Fin 3 → ℝ := exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u t)
  have hline := hΞ.isRegionLine hu
  have hw : IsSmoothFunctionFamily w :=
    isSmoothFunctionFamily_exactForm (P.isLocalFrameOn s) hline.isSmooth
  have hrest {t t' : ℝ} (h : Ξ u t = Ξ u t') : w t = w t' :=
    congrArg (exactForm (Y := Y) (P.isLocalFrameOn s)) h
  -- the perturbations move at one place
  have hplace {T S' : ℝ} (hT : 1 ≤ T) (hl : ∀ t ≤ -T, Ξ u t = Ξ u (-T))
      (hr : ∀ t ≥ T, Ξ u t = Ξ u T) {p} (hp : IsLineSequence X X' w T p) (hS' : T + 1 ≤ S') :
      IsPlaceSequence X X' w (fun _ => w S) S' (fun n => (n : ℝ)) p := by
    have h1 : w T = w S := hrest ((le_total S T).elim hline.eq_right fun h => (hr S h).symm)
    exact h1 ▸ hp.isPlaceSequence (zero_le_one.trans hT) hw (fun t ht => hrest (hl t ht))
      (fun t ht => hrest (hr t ht)) tendsto_natCast_atTop_atTop (fun n => n.cast_nonneg) hS'
  obtain ⟨S', hS, hTS, hTS'⟩ : ∃ S', S ≤ S' ∧ T + 1 ≤ S' ∧ T' + 1 ≤ S' :=
    ⟨max S (max (T + 1) (T' + 1)), by simp, by simp, by simp⟩
  obtain ⟨δ, hδ, hlate⟩ := hlate hC hΞ hh hε hR hE₀ hE hl hα₀ hS u hu
  have hδu : |u - u| ≤ δ := by simp [hδ.le]
  have hstep : (fun t => exactForm (Y := Y) (P.isLocalFrameOn s)
      (Ξ ((TimeLine.step u u).toFun t) S)) = fun _ => w S := by
    funext t
    simp [TimeLine.step, w]
  filter_upwards [hlate u hu u hu hδu hδu hX hX' (hstep ▸ hplace hT hl₁ hr₁ hp hTS)
    (hplace hT' hl₂ hr₂ hp' hTS') hβ hβ' tendsto_one_div_add_atTop_nhds_zero_nat
    fun n => by positivity, eventually_ge_atTop ⌈S⌉₊] with n ⟨h1, h2, h3⟩ hn σ hσ f hf
  replace hn := Nat.ceil_le.1 hn
  have hη : 0 < 1 / ((n : ℝ) + 1) := by positivity
  refine ⟨fun g hg => hf.exists_le (l := l) ?_ ?_ hσ hg, fun hσ' f' hf' =>
    hΞ.exists_countMap_eq_add hφ
      (hp.isWeightedPath hw hT (fun t ht => hrest (hl₁ t ht)) (fun t ht => hrest (hr₁ t ht)) n)
      (hp'.isWeightedPath hw hT' (fun t ht => hrest (hl₂ t ht)) (fun t ht => hrest (hr₂ t ht)) n)
      hn hη h1 h2 h3 hσ hσ' hf hf'⟩
  · exact (isCondition_fluxBorder (P := P) (s := s) (Ξ := fun _ => Ξ u)
      (hline.isSmooth.comp_left contDiff_snd) (fun _ => ⟨fun _ => hline.eq_left,
        fun _ => hline.eq_right⟩) contDiff_const contDiff_const R).precomp (f := fun _ : Unit => 0)
          contDiff_const
  -- the solutions for `p` keep the region
  have h4 : mixedPath (p n) (p' n) 0 0 = p n := funext₂ fun t x =>
    show (1 - (0 : ℝ)) • p n t x + (0 : ℝ) • p' n t x + 0 = p n t x by simp
  obtain ⟨-, h5⟩ := h3 0 (by simp) 0 (isSmallForm_zero hη.le)
  rw [(familyCorrection_eq_zero (P := P) (s := s) (Ξ := Ξ) u u (fun u _ => hΞ.eq_left u)
    (fun u _ => hΞ.eq_right u) hn hline.nonneg).2.1, add_zero, h4] at h5
  simp only [AffineMap.lineMap_same_apply, AffineMap.lineMap_apply_zero] at h5
  exact @h5

end FurtherProofs.MonopoleKnot.DataPath
