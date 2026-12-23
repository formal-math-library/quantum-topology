/-
Counted solutions in the region of a line.
-/
import Canon.Lemmas.MonopoleFloer.Lines.CountedTrajectories
import Canon.Lemmas.MonopoleFloer.Lines.LineSequences
import Canon.Lemmas.MonopoleFloer.Lines.NearGenerators
import Canon.Lemmas.MonopoleFloer.Lines.NearMixtures
import Canon.Lemmas.SeibergWitten.VortexSurface.FluxBorder
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionEnergy
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionLimits

/-!
# Counted solutions in the region of a line

Let the solutions of the Seiberg-Witten equations for moving one-forms whose flux is near a given
number form a region. The solutions in this region are counted for near perturbations. If these
numbers do not vanish between the only monopoles with a label, for infinitely many perturbations of
a sequence that tends to the moving one-forms, then there is a solution in the region for the
one-forms themselves.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegionFamily.exists_isMovingLine`
-/

open Filter Finsupp Manifold MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

open DataPath

namespace SliceDatum

variable {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {l : GradedLabel A}
  {R E₀ h a ε E C v α v' S : ℝ}

/-- The bound of the energy may be any smaller one. -/
theorem IsRegionLine.of_energy_le {ξ : ℝ → D.Slice → Fin 3 → ℝ} {φ : ℝ}
    (H : D.IsRegionLine lab l R E₀ h a ε E C v α v' S ξ φ) {E' : ℝ} (hE : E' ≤ E) :
    D.IsRegionLine lab l R E₀ h a ε E' C v α v' S ξ φ where
  __ := H
  exists_isLevelEnd := by
    obtain ⟨b, b', h1, h2, h3⟩ := H.exists_isLevelEnd
    exact ⟨b, b', ⟨h1.1.mono le_rfl le_rfl hE, h1.2⟩, ⟨h2.1.mono le_rfl le_rfl hE, h2.2⟩, h3⟩
  exists_le hz hz' := H.exists_le hz fun a b hab => (hz' a b hab).trans hE
  abs_sub_lt hz hz' := H.abs_sub_lt hz fun a b hab => (hz' a b hab).trans hE

/-- The bound of the energy may be any smaller one. -/
theorem IsRegionFamily.of_energy_le {Ξ : ℝ → ℝ → D.Slice → Fin 3 → ℝ} {φ : ℝ → ℝ}
    (H : D.IsRegionFamily lab l R E₀ h a ε E C v α v' S Ξ φ) {E' : ℝ} (hE : E' ≤ E) :
    D.IsRegionFamily lab l R E₀ h a ε E' C v α v' S Ξ φ where
  __ := H
  isRegionLine hs := (H.isRegionLine hs).of_energy_le hE

end SliceDatum

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}
  {X X' : ℕ → (P.datum s).LabelledDatum lab a}
  {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- The perturbations of the lines of a sequence are near the moving one-forms in the end. -/
private theorem exists_forall_isNearPath {Ξ : ℝ → ℝ → Y → Fin 3 → ℝ}
    (hΞ : IsSmoothFunctionFamily fun x : ℝ × ℝ => Ξ x.1 x.2) {S : ℝ} (hS : 0 ≤ S)
    (hl : ∀ u, ∀ t ≤ -S, Ξ u t = Ξ u (-S)) (hr : ∀ u, ∀ t ≥ S, Ξ u t = Ξ u S) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) {c : ℕ → ℝ} {T : ℝ} (hT : S ≤ T)
    (hp : IsPlaceSequence X X' (fun t => exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u t))
      (fun _ => exactForm (P.isLocalFrameOn s) (Ξ u S)) T c p) : ∃ N : ℕ, ∀ ρ > 0,
    letI : MeasurableSpace Y := borel Y
    haveI : BorelSpace Y := ⟨rfl⟩
    ∀ᶠ n in atTop, (P.datum s).IsNearPath (fun t => exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u t))
      ρ N (p n) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨N, hN⟩ := exists_forall_isNearPath_mixedPath (P := P) (s := s) hΞ hS hl (fun u _ => hr u)
    hT
  refine ⟨N, fun ρ hρ => ?_⟩
  obtain ⟨δ, hδ, hN⟩ := hN u hρ
  filter_upwards [hN u hu u hu (by simpa using hδ.le) (by simpa using hδ.le)
    (by simpa only [TimeLine.step, sub_self, smul_zero, add_zero] using hp) hp
    tendsto_one_div_add_atTop_nhds_zero_nat fun n => by positivity] with n hn
  have h1 : mixedPath (p n) (p n) 0 (familyCorrection P s Ξ S (c n) u u 0 + 0) = p n := by
    funext t x
    simp [mixedPath, familyCorrection]
  rw [← h1]
  have h2 := hn 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨contMDiff_const, fun i j t _ => ?_, fun _ => rfl⟩
  · rwa [AffineMap.lineMap_same_apply] at h2
  · refine le_of_eq_of_le ?_ (show 0 ≤ 1 / ((n : ℝ) + 1) by positivity)
    exact (congrArg _ (Prod.ext (funext fun y => by simp [timeDeriv]) (funext fun y => by
      simp [timeDeriv]))).trans (fieldNorm_zero_right j)

/-- Solutions for the lines of a sequence are solutions for near perturbations. -/
private theorem isNearSequence {w : ℝ → Y → Fin 3 → ℝ} {T : ℝ} (hp : IsLineSequence X X' w T p)
    (hT : 0 ≤ T) (hw : IsSmoothFunctionFamily w) (hwl : ∀ t ≤ -T, w t = w (-T))
    (hwr : ∀ t ≥ T, w t = w T) {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    {B : (ℝ → MonopoleFloer.Field Y) → ℝ} {β : ℕ → ℝ} (hβ : Tendsto β atTop (𝓝 0)) {E : ℝ}
    {z : ℕ → ℝ → MonopoleFloer.Field Y} (hz : ∀ n,
      letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      IsFlowOn (P.datum s).isLocalFrameOn (P.datum s).field (p (ψ n)) univ (z n) ∧
        (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm (P.datum s).frame 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E) ∧
        B (z n) ≤ β (ψ n)) :
    (P.datum s).IsNearSequence B (fun n => β (ψ n)) w (T + 1) E (fun n => p (ψ n)) z := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have hps := hp.isPlaceSequence hT hw hwl hwr tendsto_natCast_atTop_atTop Nat.cast_nonneg le_rfl
  obtain ⟨θ, hθ, -, hpθ⟩ := hp.exists_eq
  have hr (n : ℕ) {t : ℝ} (ht : T + 1 ≤ t) : p n t = (X' n).perturbation :=
    (funext (hpθ n t)).trans (linePerturbation_eq_right hT (hθ n).2 hwr ht)
  exact {
    isTameFamily := hps.isTameFamily.comp hψ.tendsto_atTop
    tendsto := fun t x hx => by
      refine tendsto_order.2 ⟨fun c hc => .of_forall fun n => hc.trans_le (Real.sqrt_nonneg _),
        fun c hc => ?_⟩
      have h1 : 0 < √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (P.datum s).frame) + 1 := by positivity
      filter_upwards [hψ.tendsto_atTop.eventually (hps.eventually_le (half_pos (div_pos hc h1)))]
        with n hn
      have h2 := hn t x hx
      rw [add_sub_cancel_right, div_right_comm, div_mul_cancel₀ _ h1.ne'] at h2
      exact h2.trans_lt (half_lt_self hc)
    eq_of_le := by
      rintro σ (rfl | rfl) n t ht
      · rw [hps.eq_left _ _ (by linarith), hps.eq_left _ _ (by linarith)]
      · rw [hr _ (by linarith), hr _ (by linarith)]
    isFlowOn := fun n => (hz n).1
    energy_le := fun n => (hz n).2.1
    apply_le := fun n => (hz n).2.2
    tendsto_level := hβ.comp hψ.tendsto_atTop }

/-- **Counted solutions.**  Let the numbers of solutions between the only monopoles with a label not
vanish, in the region of a line, for infinitely many near perturbations. Then there is a solution in
the region for the line itself. -/
theorem SliceDatum.IsRegionFamily.exists_isMovingLine {l l' : GradedLabel A}
    {R E₀ h ε E C v α v' S : ℝ} {Ξ : ℝ → ℝ → Y → Fin 3 → ℝ} {φ : ℝ → ℝ}
    (H : (P.datum s).IsRegionFamily lab l R E₀ h a ε E C v α v' S Ξ φ) (h0 : 0 < h)
    (hε : ε ≤ 1 / 2) (hR : 0 < R) (hE : 5 * (E₀ + (a + 5) / h + R + 20) + 2 ≤ E)
    (hla : A l.label ≤ a) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {x y : MonopoleFloer.Field Y}
    (hx : (P.datum s).IsOnlyPair lab l (Ξ u (-S)) x) (hl : l'.label = l.label)
    (hy : (P.datum s).IsOnlyPair lab l' (Ξ u S) y)
    {hS : IsTame (P.datum s).isLocalFrameOn (P.datum s).field
      (exactPerturbation (P.datum s).isLocalFrameOn (Ξ u (-S)))}
    (hxN : ((P.datum s).perturb hS).IsNondegenerate x)
    {hS' : IsTame (P.datum s).isLocalFrameOn (P.datum s).field
      (exactPerturbation (P.datum s).isLocalFrameOn (Ξ u S))}
    (hyN : ((P.datum s).perturb hS').IsNondegenerate y) {T : ℝ} (hT : S ≤ T)
    (hp : IsLineSequence X X' (fun t => exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u t)) T p)
    {β : ℕ → ℝ} (hβ : Tendsto β atTop (𝓝 0))
    (hf : ∃ᶠ n in atTop, ∃ f, IsCountMap (X n) (X' n) (p n)
      (fluxBorder P s (Ξ u) (φ u) R (β n)) f ∧ ∀ σ g, (∃ x ∈ lab l, σ.IsRepresentedBy x) →
        (∀ i, (X n).label i = l.label ↔ i = σ) → (∀ i, (X' n).label i = l.label ↔ i = g) →
          f (single σ 1) g ≠ 0) :
    ∃ x' y' w, IsMovingLine (P.datum s).isLocalFrameOn (P.datum s).field
        (fun t => exactForm (P.datum s).isLocalFrameOn (Ξ u t)) x' y' w ∧
      (∃ g ∈ gaugeGroup Y, gaugeField (P.datum s).isLocalFrameOn (P.datum s).field g x' = x) ∧
      (∃ g ∈ gaugeGroup Y, gaugeField (P.datum s).isLocalFrameOn (P.datum s).field g y' = y) ∧
      |(P.datum s).velocityFlux (Ξ u) w - φ u| < R ∧
      ∀ t t', t ≤ t' → ∫ τ in t..t', fieldNorm (P.datum s).frame 0 (timeDeriv 1 w τ) ^ 2 ≤
        5 * (E₀ + (a + 5) / h + R + 20) + 2 := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have HK := H.of_energy_le hE
  have HL := HK.isRegionLine hu
  have hT0 := HL.nonneg.trans hT
  have hw : IsSmoothFunctionFamily fun t => exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u t) :=
    SeibergWitten.LargeField.isSmoothFunctionFamily_frameCurl HL.isSmooth
  have hwl (t : ℝ) (ht : t ≤ -T) : exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u t) =
      exactForm (P.isLocalFrameOn s) (Ξ u (-T)) := by
    rw [HL.eq_left (ht.trans (neg_le_neg hT)), HL.eq_left (neg_le_neg hT)]
  have hwr (t : ℝ) (ht : t ≥ T) : exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u t) =
      exactForm (P.isLocalFrameOn s) (Ξ u T) := by
    rw [HL.eq_right (hT.trans ht), HL.eq_right hT]
  have hp1 : (P.datum s).TendsToForm (fun n => (X n).perturbation)
      (exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u (-S))) :=
    HL.eq_left (neg_le_neg hT) ▸ hp.tendsToForm_left
  have hp2 : (P.datum s).TendsToForm (fun n => (X' n).perturbation)
      (exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u S)) := HL.eq_right hT ▸ hp.tendsToForm_right
  -- the only generators with the label
  obtain ⟨b, b', h₁, h₂, -⟩ := HL.exists_isLevelEnd
  have hlab := h₁.isClusterLabelling.isLabelling
  obtain ⟨x', hx's, hx'x, hx'⟩ := h₁.isClusterLabelling.exists_tendsto_isRepresentedBy (t := 0)
    (by simp) hp1 hxN hx.mem hla hx.exists_eq
  obtain ⟨k, r, hr, hxl⟩ := hlab.exists_forall_mem hx.mem hxN.1.smooth
  obtain ⟨y', hy's, hy'y, hy'⟩ := h₂.isClusterLabelling.exists_tendsto_isRepresentedBy (t := 0)
    (by simp) hp2 hyN hy.mem (hl ▸ hla) hy.exists_eq
  -- the energy
  have hps := hp.isPlaceSequence hT0 hw hwl hwr tendsto_natCast_atTop_atTop Nat.cast_nonneg le_rfl
  rw [HL.eq_right hT] at hps
  have hΞl (u t : ℝ) (ht : t ≤ -S) : Ξ u t = Ξ u (-S) :=
    (H.eq_left u ht).trans (H.eq_left u le_rfl).symm
  have hΞr (u t : ℝ) (ht : t ≥ S) : Ξ u t = Ξ u S := H.eq_right u ht
  obtain ⟨N, hN⟩ := exists_forall_isNearPath H.isSmooth HL.nonneg hΞl hΞr hu (by linarith) hps
  obtain ⟨ρ, hρ, hK⟩ := HK.exists_forall_integral_sq_le rfl h0 hε hR le_rfl hla N u
  have h1 := hK u hu (by simpa using hρ.le) (H.eq_left u le_rfl ▸ hp1) hp2
  have hb (n : ℕ) : (P.still s).theory.IsCondition fun (_ : Unit) v =>
      fluxBorder P s (Ξ u) (φ u) R (β n) ((P.datum s).pathEquiv.symm v).2 :=
    (isCondition_fluxBorder (P := P) (s := s) H.isSmooth (fun u => ⟨hΞl u, hΞr u⟩)
      (φ := fun _ => φ u) (β := fun _ => β n) contDiff_const contDiff_const R).precomp
        (f := fun _ : Unit => u) contDiff_const
  -- the trajectories
  obtain ⟨ψ, hψ, h2⟩ := extraction_of_frequently_atTop (hf.and_eventually ((hN ρ hρ).and (h1.and
    (hx'.and (hy'.and (((hx'x k).eventually_lt_const hr).and (hβ.eventually_le_const one_pos)))))))
  have h3 (n : ℕ) : ∃ z, (IsFlowOn (P.datum s).isLocalFrameOn (P.datum s).field (p (ψ n)) univ z ∧
      (∀ t t', t ≤ t' → ∫ τ in t..t', fieldNorm (P.datum s).frame 0 (timeDeriv 1 z τ) ^ 2 ≤
        5 * (E₀ + (a + 5) / h + R + 20) + 2) ∧
      ((P.datum s).velocityFlux (Ξ u) z - φ u) ^ 2 - R ^ 2 ≤ β (ψ n)) ∧
      (∀ᶠ t in atBot, z t ∈ lab l) ∧ ∃ m, m.label = l.label ∧ ∀ᶠ t in atTop, z t ∈ lab m := by
    obtain ⟨⟨f, hf, hfσ⟩, hn, hK, hx', hy', hxr, hβ1⟩ := h2 n
    obtain ⟨σ, hσ, hxσ⟩ := hx' (X (ψ n)) rfl
    obtain ⟨g, hg, hyg⟩ := hy' (X' (ψ n)) rfl
    have hxl' := hxl _ (hx's (ψ n)) hxr
    obtain ⟨z, y₁, hz, hzx, hzy, hgy, hbz, hd⟩ := hf.exists_isFlowOn (hb (ψ n))
      (hfσ σ g ⟨_, hxl', hxσ⟩ hσ fun i => hl ▸ hg i) hxσ
    have hbz' : ((P.datum s).velocityFlux (Ξ u) z - φ u) ^ 2 - R ^ 2 - β (ψ n) < 0 := hbz
    have hxs := hxσ.isMonopole.toIsStationary
    have hys := hgy.isMonopole.toIsStationary
    obtain ⟨i, hi⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := (X (ψ n)).toChange.datum)
      (hx's (ψ n)))
    refine ⟨z, ⟨hz, hK rfl rfl u hu (by simpa using hρ.le) hn hz hzx hzy hxs hys hxs hys le_rfl
      le_rfl hi (hd hi) (by omega) le_rfl hxl' (abs_le_of_sq_le_sq (by nlinarith) (by linarith)),
        by linarith⟩, hlab.eventually_mem hz.1 (hx's _) hzx hxl', ?_⟩
    have hgl := ((hg g).2 rfl).trans hl
    obtain ⟨y₀, hy₀, m, hm⟩ := (X' (ψ n)).hasClusters.exists_mem (hgl ▸ hla)
    obtain ⟨γ, hγ, rfl⟩ := hy₀.iff.1 hgy
    have h4 := hlab.gaugeField_mem hγ hm hy₀.isMonopole.smooth
    exact ⟨_, ((X' (ψ n)).hasClusters.eq_of_mem hgy (hd hi) h4).1.symm.trans hgl,
      hlab.eventually_mem hz.1 hys.smooth hzy h4⟩
  choose z hz hzl hzl' using h3
  exact HL.exists_isMovingLine hR.le hx hl hy hxN.isMorseAt hyN.isMorseAt
    (isNearSequence hp hT0 hw hwl hwr hψ hβ hz) (by linarith) le_rfl hzl hzl'

end FurtherProofs.MonopoleKnot
