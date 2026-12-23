/-
Region maps before short steps.
-/
import Canon.Lemmas.MonopoleFloer.Lines.JoinedLines
import Canon.Lemmas.MonopoleFloer.Lines.RestrictedCounts
import Canon.Lemmas.MonopoleFloer.Lines.StillComposites
import Canon.Lemmas.MonopoleFloer.Lines.StillSteps
import Canon.Lemmas.SeibergWitten.VortexSurface.KeptRegions
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionCounts

/-!
# Regions and short steps

The solutions in the region of a line are counted by a map into the complex of the last datum.  A
short step leads on to a datum near the end of another line.  If both lines are near members of one
family of lines with regions, then the composite counts the solutions in the region of the other
line, up to a boundary: joined lines count the composite, and they are compared with the other line.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.AreForms.exists_isLineSequence`: short steps count the
  solutions of a sequence of lines.
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_isLabelledStep_comp`: **composites** of
  region maps and short steps.
-/

open Filter Finsupp Manifold MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
/-- The one-form zero is small. -/
private theorem isSmallForm_zero [MeasurableSpace Y] [BorelSpace Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {ρ : ℝ} (hρ : 0 ≤ ρ) {n : ℕ} (c : Fin n → ℝ) :
    IsSmallForm e ρ c 0 where
  contMDiff := contMDiff_const
  fieldNorm_timeDeriv_le j k t _ := by
    have h1 : timeDeriv j (fun s => ((0 : ℝ → Y → Fin 3 → ℝ) s, 0)) t =
        (0 : MonopoleFloer.Field Y) := timeDeriv_eq_zero (.of_forall fun _ => rfl) j
    rw [h1, fieldNorm_zero_right]
    exact hρ
  eq_zero _ := rfl

omit [ConnectedSpace Y] in
/-- Late times and small one-forms with the property `Q n`, if there are any. -/
private theorem exists_seq [MeasurableSpace Y] [BorelSpace Y] (P : DataPath Y) (s : ℝ)
    (Q : ℕ → ℝ → (ℝ → Y → Fin 3 → ℝ) → Prop) (K : ℝ) :
    ∃ (c : ℕ → ℝ) (ζ : ℕ → ℝ → Y → Fin 3 → ℝ), (∀ n, K + n < c n) ∧
      (∀ n : ℕ, IsSmallForm (P.frame s) (1 / ((n : ℝ) + 1)) (fun _ : Fin 1 => 0) (ζ n)) ∧
      ∀ n : ℕ, (∃ᶠ c in atTop, ∃ ζ, IsSmallForm (P.frame s) (1 / ((n : ℝ) + 1))
        (fun _ : Fin 1 => 0) ζ ∧ Q n c ζ) → Q n (c n) (ζ n) := by
  have h1 (n : ℕ) : ∃ (c : ℝ) (ζ : ℝ → Y → Fin 3 → ℝ), K + n < c ∧
      IsSmallForm (P.frame s) (1 / ((n : ℝ) + 1)) (fun _ : Fin 1 => 0) ζ ∧
      ((∃ᶠ c in atTop, ∃ ζ, IsSmallForm (P.frame s) (1 / ((n : ℝ) + 1)) (fun _ : Fin 1 => 0) ζ ∧
        Q n c ζ) → Q n c ζ) := by
    by_cases h : ∃ᶠ c in atTop, ∃ ζ, IsSmallForm (P.frame s) (1 / ((n : ℝ) + 1))
        (fun _ : Fin 1 => 0) ζ ∧ Q n c ζ
    · obtain ⟨c, ⟨ζ, hζ, hc⟩, hcK⟩ := (h.and_eventually (eventually_gt_atTop (K + n))).exists
      exact ⟨c, ζ, hcK, hζ, fun _ => hc⟩
    · exact ⟨K + n + 1, 0, lt_add_one _, isSmallForm_zero (by positivity) _, fun h1 => (h h1).elim⟩
  choose c ζ h1 h2 h3 using h1
  exact ⟨c, ζ, h1, h2, h3⟩

/-- Other late data with the same perturbations. -/
private theorem isPlaceSequence_congr {X X' Z' : ℕ → (P.datum s).LabelledDatum lab a}
    {w w' : ℝ → Y → Fin 3 → ℝ} {S : ℝ} {c : ℕ → ℝ}
    {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (h : IsPlaceSequence X X' w w' S c p) (hZ' : ∀ n, (Z' n).perturbation = (X' n).perturbation) :
    IsPlaceSequence X Z' w w' S c p where
  __ := h
  tendsToForm_right := by simpa only [hZ'] using h.tendsToForm_right
  eq_right n t ht := (h.eq_right n t ht).trans (hZ' n).symm

/-- More pairs are allowed if their values may be larger. -/
private theorem allowed_subset {D : SliceDatum}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {X Z : D.LabelledDatum lab a}
    (h : X.IsVariant Z) {α β : ℝ} (hαβ : α ≤ β) :
    (D.lowChange X.isTame α).allowed ⊆ (D.lowChange Z.isTame β).allowed := by
  obtain ⟨S, hS, hr, l, deg, hc, hm, rfl⟩ := h
  exact fun x hx hf => (hx hf).imp fun _ h => ⟨h.1, h.2.trans_le hαβ⟩

/-- **Short steps between late data** are the regular equations of a sequence of lines. -/
theorem AreForms.exists_isLineSequence [MeasurableSpace Y] [BorelSpace Y] {w : ℝ → Y → Fin 3 → ℝ}
    (hw : P.AreForms s w) {κ γ η E α : ℝ} {b : ℝ → ℝ}
    (h : hw.toPath.HasClusters (Icc 0 1) lab a κ b γ η E α) {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    {ρ : ℝ} (hρ : 0 < ρ) : ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, |u - u₀| ≤ δ →
      |u' - u₀| ≤ δ → ∀ {X X' : ℕ → (P.datum s).LabelledDatum lab a},
      (P.datum s).TendsToForm (fun n => (X n).perturbation) (w u) →
      (P.datum s).TendsToForm (fun n => (X' n).perturbation) (w u') →
      (∀ n, (X n).toChange = (P.datum s).lowChange (X n).isTame α) →
      (∀ n, (X' n).toChange = (P.datum s).lowChange (X' n).isTame α) →
      ∃ (Z : ℕ → (P.datum s).LabelledDatum lab a) (E : ∀ _, _) (G : ∀ _, _) (p : _),
        (∀ n, (Z n).IsRestriction (X' n) (E n)) ∧
        (∀ n, ((P.datum s).lowChange (Z n).isTame α).allowed ⊆ (Z n).allowed) ∧
        IsLineSequence X Z (fun t => w ((TimeLine.step u u').toFun t)) 22 p ∧
        ∀ᶠ n in atTop, IsRegionMap (X n) (Z n) (p n) (fun _ => -1) (G n) ∧
          hw.toPath.IsLabelledStep ρ α (2 * α) ((X n).on hw u) ((X' n).on hw u') (E n ∘ₗ G n) ∧
          (X n).IsEquiv (X' n) (E n ∘ₗ G n) := by
  borelize Y
  have hα := h.pos
  obtain ⟨δ, hδ, h⟩ := hw.exists_forall_isLabelledStep h hu₀ hρ
  refine ⟨δ, hδ, fun u hu u' hu' hδu hδu' {X X'} hX hX' hXα hXα' => ?_⟩
  have hε0 (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h u hu u' hu' hδu hδu' hX hX' hXα)
  have key (n : ℕ) : ∃ (Z : (P.datum s).LabelledDatum lab a) (E : _) (G : _)
      (ζ : ℝ → Y → Fin 3 → ℝ), Z.IsRestriction (X' n) E ∧
      ((P.datum s).lowChange Z.isTame α).allowed ⊆ Z.allowed ∧
      IsSmallForm (P.frame s) (1 / ((n : ℝ) + 1)) ![-1, 0] ζ ∧ (N ≤ n →
        IsRegionMap (X n) Z (linePerturbation (fun t => w ((TimeLine.step u u').toFun t)) ζ 22
          (X n).perturbation Z.perturbation) (fun _ => -1) G ∧
        hw.toPath.IsLabelledStep ρ α (2 * α) ((X n).on hw u) ((X' n).on hw u') (E ∘ₗ G) ∧
          (X n).IsEquiv (X' n) (E ∘ₗ G)) := by
    rcases le_or_gt N n with h1 | h1
    · obtain ⟨Z, E, G, ζ, h2, h3, h4, h5⟩ := hN n h1 (hε0 n)
      refine ⟨Z, E, G, ζ, h2, ?_, h4, fun _ => h5⟩
      rw [show Z.allowed = _ from congrArg (·.allowed) h3]
      exact allowed_subset Z.isRestriction_id.1 (by linarith)
    · exact ⟨X' n, .id, 0, 0, (X' n).isRestriction_id, (congrArg (·.allowed) (hXα' n)).ge,
        isSmallForm_zero (hε0 n).le _, fun h2 => (h1.not_ge h2).elim⟩
  choose Z E G ζ hZ hZα hζ hG using key
  refine ⟨Z, E, G, fun n => linePerturbation (fun t => w ((TimeLine.step u u').toFun t)) (ζ n) 22
    (X n).perturbation (Z n).perturbation, hZ, hZα, ⟨?_, ?_, ζ, fun n => ⟨(hζ n).contMDiff,
      fun t ht => (hζ n).eq_zero ?_⟩, tendsToPath_of_isSmallForm (P.isLocalFrameOn s)
        tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hε0 n).le) hζ, fun _ _ _ => rfl⟩,
    eventually_atTop.2 ⟨N, hG⟩⟩
  · rwa [(TimeLine.step u u').eq_left _ (by norm_num [TimeLine.step])]
  · simp only [(hZ _).1.perturbation_eq]
    rwa [(TimeLine.step u u').eq_right _ (by norm_num [TimeLine.step])]
  · rw [Fin.forall_fin_two]
    constructor <;> intro h <;> norm_num at h <;> cases le_abs.1 ht <;> linarith

/-- **Region maps and short steps.**  The region map of a line of the family, and then a short step,
count the solutions in the region of a near line of the family, up to a boundary. -/
theorem exists_forall_isLabelledStep_comp (hP : ∀ t, P.frame t = P.frame 0) : ∃ C₀ > 0, ∀ {s : ℝ}
    {Λ : Type} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : GradedLabel A}
    {R E₀ h a ε E C v α v' S : ℝ} {Ξ : ℝ → ℝ → Y → Fin 3 → ℝ} {φ : ℝ → ℝ}, C₀ ≤ C →
    (P.datum s).IsRegionFamily lab l R E₀ h a ε E C v α v' S Ξ φ → ContDiff ℝ ∞ φ → 0 < h →
    ε ≤ 1 / 2 → 0 < R → 0 ≤ E₀ → 5 * (E₀ + (a + 5) / h + R + 20) + 2 ≤ E → A l.label ≤ a →
    ∀ {α₀ : ℝ}, α₀ < v →
    ∀ {w : ℝ → Y → Fin 3 → ℝ} (hw : P.AreForms s w),
    (∀ u, w u = exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u S)) → ∀ {κ γ η E' : ℝ} {b : ℝ → ℝ},
    hw.toPath.HasClusters (Icc 0 1) lab a κ b γ η E' α → ∀ {ρ : ℝ},
    0 < ρ → ∀ {S' : ℝ}, S ≤ S' → 1 ≤ S' → ∀ u₀ ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1,
    ∀ u' ∈ Icc (0 : ℝ) 1, |u - u₀| ≤ δ → |u' - u₀| ≤ δ →
    ∀ {X X' X'' : ℕ → (P.datum s).LabelledDatum lab a},
      (∀ n, (X n).allowed ⊆ ((P.datum s).lowChange (X n).isTame α₀).allowed) →
      (∀ n, (X' n).toChange = (P.datum s).lowChange (X' n).isTame α) →
      (∀ n, (X'' n).toChange = (P.datum s).lowChange (X'' n).isTame α) →
      ∀ {p p'' : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {β β'' : ℕ → ℝ},
      IsLineSequence X X' (fun t => exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u t)) S' p →
      IsLineSequence X X'' (fun t => exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u' t)) S' p'' →
      Tendsto β atTop (𝓝 0) → Tendsto β'' atTop (𝓝 0) → ∀ᶠ n in atTop,
        ∀ {σ : (X n).toChange.datum.CriticalClass}, (∃ y ∈ lab l, σ.IsRepresentedBy y) →
          (∀ g, (X n).label g = l.label → g = σ) → ∀ {f f''},
          IsRegionMap (X n) (X' n) (p n) (fluxBorder P s (Ξ u) (φ u) R (β n)) f →
          IsCountMap (X n) (X'' n) (p'' n) (fluxBorder P s (Ξ u') (φ u') R (β'' n)) f'' →
          ∃ G, hw.toPath.IsLabelledStep ρ α (2 * α) ((X' n).on hw u) ((X'' n).on hw u') G ∧
            (X' n).IsEquiv (X'' n) G ∧
            ∃ z : (X'' n).toChange.datum.CriticalClass →₀ ℤ,
              (∀ g, z g ≠ 0 → (X'' n).label g = l.label) ∧ ∀ g, (X'' n).label g = l.label →
                f'' (single σ 1) g = G (f (single σ 1)) g + (X'' n).counted.differential z g := by
  borelize Y
  obtain ⟨C₀, hC₀, hlate⟩ := exists_forall_eventually_keepsRegion hP
  refine ⟨C₀, hC₀, fun {s Λ A lab l R E₀ h a ε E C v α v' S Ξ φ} hC hΞ hφ hh hε hR hE₀ hE hl {α₀}
    hα₀ {w} hw hw₀ {κ γ η E' b} hcl {ρ} hρ {S'} hS hS1 u₀ hu₀ => ?_⟩
  obtain rfl := funext hw₀
  obtain ⟨δ, hδ, hlate⟩ := hlate hC hΞ hh hε hR hE₀ hE hl hα₀ (S' := S' + 23) (by linarith) u₀ hu₀
  obtain ⟨δ', hδ', hstep⟩ := hw.exists_isLineSequence hcl hu₀ hρ
  refine ⟨min δ δ', lt_min hδ hδ', fun u hu u' hu' hδu hδu' {X X' X''} hX hX' hX''
    {p p'' β β''} hp hp'' hβ hβ'' => ?_⟩
  let w (u t : ℝ) : Y → Fin 3 → ℝ := exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u t)
  have hw1 : IsSmoothFunctionFamily fun x : ℝ × ℝ => w x.1 x.2 :=
    isSmoothFunctionFamily_exactForm (P.isLocalFrameOn s) hΞ.isSmooth
  have hS0 : 0 ≤ S := (hΞ.isRegionLine hu).nonneg
  have hwl (u) {t : ℝ} (ht : t ≤ -S) : w u t = w 0 (-S) :=
    congrArg (exactForm (Y := Y) (P.isLocalFrameOn s)) (hΞ.eq_left u ht)
  have hwr (u) {t : ℝ} (ht : S ≤ t) : w u t = w u S :=
    congrArg (exactForm (Y := Y) (P.isLocalFrameOn s)) (hΞ.eq_right u ht)
  have hw2 (u : ℝ) : IsSmoothFunctionFamily (w u) :=
    hw1.comp ((contMDiff_const.prodMk_space contMDiff_fst).prodMk contMDiff_snd)
  have hl' (u t : ℝ) (ht : t ≤ -S') : w u t = w u (-S') :=
    (hwl u (by linarith)).trans (hwl u (by linarith)).symm
  have hr' (u t : ℝ) (ht : t ≥ S') : w u t = w u S' := (hwr u (hS.trans ht)).trans (hwr u hS).symm
  have hε0 (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hεt : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let step (t : ℝ) : Y → Fin 3 → ℝ := w ((TimeLine.step u u').toFun t) S
  have hs1 : IsSmoothFunctionFamily step := hw1.comp
    ((((TimeLine.step u u').contDiff.contMDiff.comp contMDiff_fst).prodMk_space
      contMDiff_const).prodMk contMDiff_snd)
  have hsl {t : ℝ} (ht : t ≤ -22) : step t = w u S :=
    congrArg (w · S) ((TimeLine.step u u').eq_left t (ht.trans_lt (by norm_num [TimeLine.step])))
  have hsr {t : ℝ} (ht : 22 ≤ t) : step t = w u' S :=
    congrArg (w · S) ((TimeLine.step u u').eq_right t (ht.trans_lt' (by norm_num [TimeLine.step])))
  have hX1 : (P.datum s).TendsToForm (fun n => (X' n).perturbation) (w u S) := by
    rw [← hwr u hS]
    exact hp.tendsToForm_right
  have hX2 : (P.datum s).TendsToForm (fun n => (X'' n).perturbation) (w u' S) := by
    rw [← hwr u' hS]
    exact hp''.tendsToForm_right
  obtain ⟨Z, E₁, G, p', hZ, hZα, hp', hG⟩ := hstep u hu u' hu' (hδu.trans (min_le_right _ _))
    (hδu'.trans (min_le_right _ _)) hX1 hX2 hX' hX''
  have hZp (n : ℕ) : (Z n).perturbation = (X'' n).perturbation := (hZ n).1.perturbation_eq
  have hXZ (n : ℕ) : (X'' n).allowed ⊆ (Z n).allowed := by
    rw [show (X'' n).allowed = _ from congrArg (·.allowed) (hX'' n)]
    exact (allowed_subset (hZ n).1.symm le_rfl).trans (hZα n)
  let q (c : ℝ) (ζ : ℝ → Y → Fin 3 → ℝ) (n : ℕ) (t : ℝ) (x : MonopoleFloer.Field Y) :
      MonopoleFloer.Field Y := joinPath (p n) (p' n) (S' + 1 + 1) c t x + (ζ t, 0)
  have late {W : ℕ → (P.datum s).LabelledDatum lab a}
      (hW : ∀ n, (W n).perturbation = (X'' n).perturbation)
      (hWα : ∀ n, ((P.datum s).lowChange (W n).isTame α).allowed ⊆ (W n).allowed) {c : ℕ → ℝ}
      {ζ : ℕ → ℝ → Y → Fin 3 → ℝ} (hc : ∀ n, S' + 46 + n < c n)
      (hζ : ∀ n : ℕ, IsSmallForm (P.frame s) (1 / ((n : ℝ) + 1)) (fun _ : Fin 1 => 0) (ζ n)) :
      ∀ᶠ n in atTop, (X n).HasFallingLabels l ∧ (W n).HasFallingLabels l ∧
        ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ, IsSmallForm (P.frame s) (1 / ((n : ℝ) + 1))
          (fun _ : Fin 1 => 0) θ →
            let q := mixedPath (q (c n) (ζ n) n) (p'' n) r
              (familyCorrection P s Ξ S (c n) u u' r + θ)
            KeepsPairs (X n) (W n) q ∧ KeepsRegion (X n) (W n) l q (fluxBorder P s
              (Ξ (AffineMap.lineMap u u' r)) (φ (AffineMap.lineMap u u' r)) R
                (AffineMap.lineMap (β n) (β'' n) r)) := by
    have hct : Tendsto c atTop atTop := tendsto_atTop_mono (fun n => by linarith [hc n])
      tendsto_natCast_atTop_atTop
    refine hlate u hu u' hu' (hδu.trans (min_le_left _ _)) (hδu'.trans (min_le_left _ _)) hX hWα
      (isPlaceSequence_congr (X' := Z) ?_ fun n => (hW n).trans (hZp n).symm)
      (isPlaceSequence_congr (X' := X'') ?_ hW) hβ hβ'' hεt hε0
    · exact hp.isPlaceSequence_joinPath hp' (by linarith) (by norm_num) (hw2 u) (hl' u) (hr' u) hs1
        (fun t ht => (hsl ht).trans (hsl le_rfl).symm)
        (fun t ht => (hsr ht).trans (hsr le_rfl).symm) hct (lt_add_one _)
        (fun n => by linarith [hc n, n.cast_nonneg (α := ℝ)])
        (fun n => ⟨hε0 n, (div_le_one (by positivity)).2 (by simp)⟩) hεt hζ (by linarith)
        fun n => by linarith [hc n, n.cast_nonneg (α := ℝ)]
    · exact (congrArg (fun v => IsPlaceSequence X X'' (w u') v (S' + 23) c p'')
        (funext fun _ => hwr u' hS)).mp (hp''.isPlaceSequence (by linarith) (hw2 u') (hl' u')
          (hr' u') hct (fun n => by linarith [hc n, n.cast_nonneg (α := ℝ)]) (by linarith))
  have hcorr (n : ℕ) {c : ℕ → ℝ} (hc : ∀ n : ℕ, S' + 46 + n < c n) :=
    familyCorrection_eq_zero (P := P) (s := s) (Ξ := Ξ) (S := S) (c := c n) u u'
      (fun u t ht => hΞ.eq_left u ht) (fun u t ht => hΞ.eq_right u ht)
      (by linarith [hc n, n.cast_nonneg (α := ℝ)]) hS0
  -- the joined lines keep the allowed pairs
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ᶠ c in atTop, ∀ ζ,
      IsSmallForm (P.frame s) (1 / ((n : ℝ) + 1)) (fun _ : Fin 1 => 0) ζ →
        KeepsPairs (X n) (Z n) (q c ζ n) := by
    obtain ⟨c, ζ, hc, hζ, h⟩ := exists_seq P s (fun n c ζ => ¬KeepsPairs (X n) (Z n) (q c ζ n))
      (S' + 46)
    filter_upwards [late hZp hZα hc hζ] with n hn
    by_contra h1
    refine h n ((not_eventually.1 h1).mono fun c hc => by simpa using hc) ?_
    obtain ⟨h2, -⟩ := hn.2.2 0 ⟨le_rfl, zero_le_one⟩ 0 (isSmallForm_zero (hε0 n).le _)
    rw [(hcorr n hc).2.1] at h2
    refine (congrArg (KeepsPairs (X n) (Z n)) (funext₂ fun t x => ?_)).mp h2
    simp [mixedPath]
  -- the joined lines count the composites
  have hb (n : ℕ) : ∃ T, ∀ v w : ℝ → MonopoleFloer.Field Y, (∀ t ≤ T, v t = w t) →
      fluxBorder P s (Ξ u) (φ u) R (β n) v = fluxBorder P s (Ξ u) (φ u) R (β n) w :=
    ⟨S, fun _ _ => fluxBorder_congr (ξ := Ξ u) (S := S) fun _ ht => hΞ.eq_right u ht⟩
  obtain ⟨c, ζ, hc, hζ, h2⟩ := exists_seq P s (fun n c ζ => ∃ f,
    IsRegionMap (X n) (X' n) (p n) (fluxBorder P s (Ξ u) (φ u) R (β n)) f ∧
      IsCountMap (X n) (Z n) (q c ζ n) (fluxBorder P s (Ξ u) (φ u) R (β n)) (G n ∘ₗ f)) (S' + 46)
  filter_upwards [h1, late (fun _ => rfl) (fun n => (congrArg (·.allowed) (hX'' n)).ge) hc hζ,
    hG] with n h1 h3 ⟨hG1, hG2, hG3⟩ σ hσ hσ' f f'' hf hf''
  refine ⟨E₁ n ∘ₗ G n, hG2, hG3, ?_⟩
  have hw3 := hp.isWeightedPath (hw2 u) hS1 (hl' u) (hr' u) n
  have hw4 : IsWeightedPath (X' n) (Z n) (22 + 1) (p' n) := hp'.isWeightedPath hs1 (by norm_num)
    (fun t ht => (hsl ht).trans (hsl le_rfl).symm) (fun t ht => (hsr ht).trans (hsr le_rfl).symm) n
  have h4 : IsCountMap (X n) (Z n) (q (c n) (ζ n) n) (fluxBorder P s (Ξ u) (φ u) R (β n))
      (G n ∘ₗ f) := by
    obtain ⟨f₁, hf₁, h4⟩ := h2 n ((hf.frequently_isCountMap hw3 hw4 hG1 (hb n) (hε0 n) h1).mono
      fun c ⟨ζ, hζ, h⟩ => ⟨ζ, hζ, f, hf, h⟩)
    rwa [hf.isCountMap.eq hf₁.isCountMap]
  replace h4 := h4.comp_isRestriction (hZ n) (hXZ n)
  have hw5 := ((hw3.join ((hp'.congr (fun _ => rfl) fun n => (hZp n).symm).isWeightedPath hs1
    (by norm_num) (fun t ht => (hsl ht).trans (hsl le_rfl).symm)
      (fun t ht => (hsr ht).trans (hsr le_rfl).symm) n) (lt_add_one _)
        (c := c n) (by linarith [hc n, n.cast_nonneg (α := ℝ)])).add_form (w := ζ n)
          (hζ n).contMDiff fun t ht => (hζ n).eq_zero fun _ h => by
            have := abs_le.2 ⟨by linarith [h.1], h.2⟩
            linarith [hc n, n.cast_nonneg (α := ℝ)])
  exact hΞ.exists_countMap_eq_add hφ hw5 (hp''.isWeightedPath (hw2 u') hS1 (hl' u') (hr' u') n)
    (by linarith [hc n, n.cast_nonneg (α := ℝ)]) (hε0 n) h3.1 h3.2.1 h3.2.2 hσ hσ' h4 hf''

end FurtherProofs.MonopoleKnot.DataPath
