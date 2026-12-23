/-
Maps for lines with a region of solutions.
-/
import Canon.Lemmas.MonopoleFloer.Lines.LineSequences
import Canon.Lemmas.MonopoleFloer.Lines.NearMixtures
import Canon.Lemmas.MonopoleFloer.Lines.SmallForms
import Canon.Lemmas.MonopoleFloer.Lines.StillEquations
import Canon.Lemmas.MonopoleFloer.Lines.StillLowLines
import Canon.Lemmas.MonopoleFloer.Signs.ComplexLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.GenericRegion
import Canon.Lemmas.SeibergWitten.VortexSurface.FluxBorder
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionLine

/-!
# Maps for lines with a region

Exact one-forms move for a bounded time, and the solutions with nearly a given flux are a region.
Data whose perturbations tend to the one-forms at the two ends are joined by regular equations near
the moving one-forms. So the solutions in the region are counted by a map. Only data of small values
are considered in torsion classes, and the equations keep them.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_isRegionMap`
-/

open Filter MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [ConnectedSpace Y] in
/-- Moving one-forms that come to rest are bounded. -/
private theorem exists_forall_abs_le {w : ℝ → Y → Fin 3 → ℝ} (hw : IsSmoothFunctionFamily w) {S : ℝ}
    (hS : 0 ≤ S) (hl : ∀ t ≤ -S, w t = w (-S)) (hr : ∀ t ≥ S, w t = w S) :
    ∃ K, ∀ t y k, |w t y k| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -S) (b := S)).prod (isCompact_univ (X := Y))
    |>.exists_bound_of_continuousOn hw.continuous.continuousOn
  have h1 {t : ℝ} (ht : t ∈ Icc (-S) S) (y k) : |w t y k| ≤ K :=
    (norm_le_pi_norm (w t y) k).trans (hK (t, y) ⟨ht, mem_univ y⟩)
  refine ⟨K, fun t => ?_⟩
  rcases lt_or_ge t (-S) with h | h
  · rw [hl t h.le]
    exact h1 ⟨le_rfl, by linarith⟩
  rcases lt_or_ge S t with h' | h'
  · rw [hr t h'.le]
    exact h1 ⟨by linarith, le_rfl⟩
  · exact h1 ⟨h, h'⟩

/-- **Region maps exist.**  Data which tend to the one-forms at the ends of a line with a region are
joined by regular equations near the line, and there is a region map. -/
theorem exists_isRegionMap (hP : ∀ t, P.frame t = P.frame 0) : ∃ C₀ > 0, ∀ {s : ℝ} {Λ : Type}
    {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : GradedLabel A}
    {R E₀ h a ε E C v α v' S φ : ℝ} {ξ : ℝ → Y → Fin 3 → ℝ}, C₀ ≤ C →
    (P.datum s).IsRegionLine lab l R E₀ h a ε E C v α v' S ξ φ → ∀ {α₀ : ℝ}, α₀ < v →
    ∀ {X X' : ℕ → (P.datum s).LabelledDatum lab a},
      (P.datum s).TendsToForm (fun n => (X n).perturbation)
        (exactForm (Y := Y) (P.isLocalFrameOn s) (ξ (-S))) →
      (P.datum s).TendsToForm (fun n => (X' n).perturbation)
        (exactForm (Y := Y) (P.isLocalFrameOn s) (ξ S)) →
      (∀ n, (X n).allowed ⊆ ((P.datum s).lowChange (X n).isTame α₀).allowed) →
      (∀ n, ((P.datum s).lowChange (X' n).isTame α).allowed ⊆ (X' n).allowed) → ∀ {S' : ℝ}, S ≤ S' →
      1 ≤ S' → ∃ (p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y) (β : ℕ → ℝ),
        IsLineSequence X X' (fun t => exactForm (Y := Y) (P.isLocalFrameOn s) (ξ t)) S' p ∧
        Tendsto β atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∃ f, IsRegionMap (X n) (X' n) (p n) (fluxBorder P s ξ φ R (β n)) f := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨C₀, hC₀, H₀⟩ := exists_forall_keepsPairs P hP
  refine ⟨C₀, hC₀, ?_⟩
  intro s Λ A lab l R E₀ h a ε E C v α v' S φ ξ hC H α₀ hα₀ X X' hX hX' hXa hXa' S' hSS' hS'
  have he := P.isLocalFrameOn s
  let w (t : ℝ) : Y → Fin 3 → ℝ := exactForm (Y := Y) he (ξ t)
  have H' := H.mono hSS'
  have hw : IsSmoothFunctionFamily w :=
    SeibergWitten.LargeField.isSmoothFunctionFamily_frameCurl H.isSmooth
  have hwl (t) (ht : t ≤ -S') : w t = w (-S') := congrArg (exactForm he) (H'.eq_left ht)
  have hwr (t) (ht : t ≥ S') : w t = w S' := congrArg (exactForm he) (H'.eq_right ht)
  replace hX : (P.datum s).TendsToForm (fun n => (X n).perturbation) (w (-S')) := by
    rwa [show w (-S') = exactForm he (ξ (-S)) from
      congrArg (exactForm he) (H.eq_left (neg_le_neg hSS'))]
  replace hX' : (P.datum s).TendsToForm (fun n => (X' n).perturbation) (w S') := by
    rwa [show w S' = exactForm he (ξ S) from congrArg (exactForm he) (H.eq_right hSS')]
  let ν (n : ℕ) : ℝ := 1 / (n + 1)
  have hν (n : ℕ) : 0 < ν n := Nat.one_div_pos_of_nat
  have hν0 : Tendsto ν atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h0 (n : ℕ) : IsSmallForm (P.frame s) (ν n) (fun _ : Fin 1 => 0) 0 := by
    have h1 := (eventually_isSmallForm_smul he (c := fun _ : Fin 1 => 0) (w := 0) contMDiff_const
      (fun _ _ => rfl) (hν n)).self_of_nhds
    rwa [smul_zero] at h1
  have hζS {n : ℕ} {ζ : ℝ → Y → Fin 3 → ℝ}
      (hζ : IsSmallForm (P.frame s) (ν n) (fun _ : Fin 1 => 0) ζ) {t : ℝ} (ht : S' ≤ |t|) :
      ζ t = 0 := by
    have h1 (r : ℝ) (hr : 1 < r ∨ r < 0) : ζ r = 0 := hζ.eq_zero fun _ h => by
      rcases hr with hr | hr <;> linarith [h.1, h.2]
    rcases le_abs.1 ht with ht | ht
    · refine funext fun y => tendsto_nhds_unique (f := fun r => ζ r y) (l := 𝓝[>] t)
        ((hζ.contMDiff.continuous.comp (by fun_prop : Continuous fun r : ℝ => (r, y))).tendsto t
          |>.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (congrFun (h1 r (.inl ((hS'.trans ht).trans_lt hr))) y).symm
    · exact h1 t (.inr (by linarith))
  have hline {ζ : ℕ → ℝ → Y → Fin 3 → ℝ}
      (hζ : ∀ n, IsSmallForm (P.frame s) (ν n) (fun _ : Fin 1 => 0) (ζ n)) :
      IsLineSequence X X' w S' fun n =>
        linePerturbation w (ζ n) S' (X n).perturbation (X' n).perturbation :=
    ⟨hX, hX', ζ, fun n => ⟨(hζ n).contMDiff, fun t ht => hζS (hζ n) ht⟩,
      tendsToPath_of_isSmallForm he hν0 (fun n => (hν n).le) hζ, fun _ _ _ => rfl⟩
  have hplace := (hline h0).isPlaceSequence (by linarith) hw hwl hwr
    (c := fun n => (n : ℝ)) tendsto_natCast_atTop_atTop (fun n => n.cast_nonneg) le_rfl
  obtain ⟨K, hK⟩ := exists_forall_abs_le hw (by linarith) hwl hwr
  obtain ⟨N, hN⟩ := exists_forall_isNearPath_mixedPath (P := P) (s := s) (Ξ := fun _ => ξ)
    (H.isSmooth.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) H'.nonneg
      (fun _ _ => H'.eq_left) (fun _ _ _ => H'.eq_right) (le_add_of_nonneg_right zero_le_one)
  obtain ⟨ρ, hρ, H₁⟩ := H₀ s K N (sub_pos.2 hα₀)
  obtain ⟨δ, hδ, H₂⟩ := hN 0 hρ
  have h1 := H₂ 0 (by simp) 0 (by simp) (by simpa using hδ.le) (by simpa using hδ.le) hplace hplace
    hν0 hν
  let q (n : ℕ) (ζ : ℝ → Y → Fin 3 → ℝ) :=
    linePerturbation w ζ S' (X n).perturbation (X' n).perturbation
  have hq (n : ℕ) (ζ : ℝ → Y → Fin 3 → ℝ) : (fun t x => q n 0 t x + (ζ t, 0)) = q n ζ := by
    funext t x
    refine (add_right_comm _ _ _).trans (congrArg (· + _) (Prod.ext ?_ (add_zero _)))
    exact congrArg (· + ζ t) (add_zero (w t))
  have hkeep : ∀ᶠ n in atTop, ∀ ζ, IsSmallForm (P.frame s) (ν n) (fun _ : Fin 1 => 0) ζ →
      KeepsPairs (X n) (X' n) (q n ζ) := by
    filter_upwards [h1] with n hn ζ hζ
    refine H₁ H'.isSmooth (fun _ => H'.eq_left) (fun _ => H'.eq_right) hC hK ?_ (hXa n) (hXa' n) ?_
      ?_ fun hf => ?_
    · have h3 : familyCorrection P s (fun _ => ξ) S' n 0 0 0 = 0 :=
        funext fun t => by simp [familyCorrection]
      have h4 (p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y) :
          mixedPath p p 0 ζ = fun t x => p t x + (ζ t, 0) := by
        funext t x
        simp [mixedPath]
      have h5 := hn 0 (by simp) ζ hζ
      rw [h3, zero_add] at h5
      exact (congrArg ((P.datum s).IsNearPath _ ρ N) ((h4 (q n 0)).trans (hq n ζ))).mp h5
    · filter_upwards [eventually_le_atBot (-(S' + 1))] with t ht
      exact linePerturbation_eq_left (by linarith) (fun t ht => hζS hζ ht) hwl ht
    · filter_upwards [eventually_ge_atTop (S' + 1)] with t ht
      exact linePerturbation_eq_right (by linarith) (fun t ht => hζS hζ ht) hwr ht
    · have h3 := H'.add_integral_lt hf
      dsimp only at h3 ⊢
      linarith
  have h2 (n : ℕ) : ∃ ζ r, IsSmallForm (P.frame s) (ν n) (fun _ : Fin 1 => 0) ζ ∧ |r| < ν n ∧
      ((∀ ζ, IsSmallForm (P.frame s) (ν n) (fun _ : Fin 1 => 0) ζ →
        KeepsPairs (X n) (X' n) (q n ζ)) →
          ∃ f, IsRegionMap (X n) (X' n) (q n ζ) (fluxBorder P s ξ φ R r) f) := by
    by_cases hn : ∀ ζ, IsSmallForm (P.frame s) (ν n) (fun _ : Fin 1 => 0) ζ →
        KeepsPairs (X n) (X' n) (q n ζ)
    · let W := stillEnds (X n) (X' n) le_rfl
      have hW : HasTimes W (1 + 20) (1 + 20) := hasTimes_stillEnds le_rfl
      obtain ⟨ζ, hζ, F, hF, hreg⟩ := (isWeightedPath_linePerturbation (X := X n) (X' := X' n) hw
        (h0 n).contMDiff hS' hwl hwr fun _ _ => rfl).exists_isRegularOver hW (hν n)
          fun {ζ} hζ {F} hF => hn ζ hζ hW ((congrArg (IsEquationOf F ()) (hq n ζ)).mp hF)
      have hb := (isCondition_fluxBorder (P := P) (s := s) (Ξ := fun _ => ξ)
        (H.isSmooth.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
          (fun _ => ⟨fun _ => H.eq_left, fun _ => H.eq_right⟩) (φ := fun _ => φ) (β := fun _ => 0)
            contDiff_const contDiff_const R).precomp (f := fun _ : Unit => 0) contDiff_const
      obtain ⟨r, hr, hFr⟩ := SpincBundle.Continuation.exists_isRegion (V := W) (by simp) hreg hb
        ⟨-R ^ 2 - 1, fun v => by
          simp only [fluxBorder]
          nlinarith [sq_nonneg ((P.datum s).velocityFlux ξ ((P.datum s).pathEquiv.symm v).2 - φ)]⟩
            0 (hν n)
      obtain ⟨θ, hθ⟩ := W.exists_isComplexSign fun u hu =>
        SpincBundle.isSmooth_pairs_stretch.2
          (SliceDatum.isSmooth_pairI (SpincBundle.isSmooth_pairs_stretch.1 hu))
      refine ⟨ζ, r, hζ, by simpa using hr, fun _ => ?_⟩
      exact ⟨_, _, _, W, F, (congrArg (W.IsRegion F) (funext fun v => congrArg (· - r)
        (sub_zero _))).mp hFr, θ, hW, hθ, (congrArg (IsEquationOf F ()) (hq n ζ)).mp hF, rfl⟩
    · exact ⟨0, 0, h0 n, by simpa using hν n, fun h => (hn h).elim⟩
  choose ζ β hζ hβ hf using h2
  exact ⟨fun n => q n (ζ n), β, hline hζ, squeeze_zero_norm (fun n => (hβ n).le) hν0,
    hkeep.mono fun n hn => hf n hn⟩

end FurtherProofs.MonopoleKnot.DataPath
