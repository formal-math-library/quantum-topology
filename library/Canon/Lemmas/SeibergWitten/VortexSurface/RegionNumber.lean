/-
The numbers of solutions for lines with one solution.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ComplexPairs
import Canon.Lemmas.MonopoleFloer.Lines.StillTrajectories
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TrivialSign
import Canon.Lemmas.SeibergWitten.VortexSurface.FluxBorder
import Canon.Lemmas.SeibergWitten.VortexSurface.LineSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingCounts
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The number of solutions for a line with one solution

Exact one-forms move for a bounded time.  Let a rigid solution be the only one with a given flux.
Maps that count the solutions for near perturbations, with nearly this flux, have the sign of this
solution as an entry, times the signs of its ends.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_isCountMap_apply`
-/

open Filter Finsupp Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.AdmissibleFloer (mapOfMatrix mapOfMatrix_single_apply)
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}
  {ξ : ℝ → Y → Fin 3 → ℝ} (hξ : IsSmoothFunctionFamily ξ)

include hξ in
/-- **The number of solutions for a line with one solution** is its sign, times the signs of the two
generators. -/
theorem exists_forall_isCountMap_apply {S φ R : ℝ} (hS : 0 ≤ S) (hl : ∀ t ≤ -S, ξ t = ξ (-S))
    (hr : ∀ t ≥ S, ξ t = ξ S) {b : Fin 0 → ℝ → ℝ} {η : Fin 0 → Y → Fin 3 → ℝ}
    {x y : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y}
    (hz : (P.datum s).IsRigidLine (fun t => exactForm (P.datum s).isLocalFrameOn (ξ t)) (S + 22) b η
      x y z)
    (hzB : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (Q : TameFamily (P.datum s).isLocalFrameOn (P.datum s).field E),
        hz.IsOnlyIn Q fun w => ((P.datum s).velocityFlux ξ w - φ) ^ 2 - R ^ 2)
    (hφ : |(P.datum s).velocityFlux ξ z - φ| < R)
    {ς : (P.datum s).Limit → (P.datum s).Limit → BorderFunction (P.datum s).spinc.pairs.jets
      (Lp PairSpace 2 (P.datum s).metric.cylinder.volume)} (hς : (P.datum s).IsLimitLine ς)
    {κ : (P.datum s).LimitPath → ℤ} (hκ : SliceDatum.IsPathSign ς κ)
    {s₀ s₁ : (P.datum s).Limit} {n₀ : ℤ} (hn : (P.datum s).HasClockSign ς b η s₀ s₁ z n₀)
    (h₀ : (P.datum s).IsLimitAt (exactForm (P.datum s).isLocalFrameOn (ξ (-S))) x s₀)
    (h₁ : (P.datum s).IsLimitAt (exactForm (P.datum s).isLocalFrameOn (ξ S)) y s₁) : ∃ r₁ > 0,
    ∀ {X X' : ℕ → (P.datum s).LabelledDatum lab a}
      {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {β : ℕ → ℝ},
    IsLineSequence X X' (fun t => exactForm (Y := Y) (P.isLocalFrameOn s) (ξ t)) (S + 22) p →
    Tendsto β atTop (𝓝 0) → ∀ {g : ∀ n, (X n).toChange.datum.CriticalClass}
      {g' : ∀ n, (X' n).toChange.datum.CriticalClass},
    (∀ r > 0, ∀ᶠ n in atTop, (∃ x', (g n).IsRepresentedBy x' ∧
      IsNearPair (P.datum s).isLocalFrameOn (P.datum s).field 0 r x' x) ∧
        ∃ y', (g' n).IsRepresentedBy y' ∧
          IsNearPair (P.datum s).isLocalFrameOn (P.datum s).field 0 r y' y) →
    ∀ᶠ n in atTop, ∀ {f e e' E₀ E₁},
      IsCountMap (X n) (X' n) (p n) (fluxBorder P s ξ φ R (β n)) f →
      (X n).toChange.IsLimitSign (X n).isRegular.hasRegularLines ς
        (X n).counted.normalSigns.line e →
      (X' n).toChange.IsLimitSign (X' n).isRegular.hasRegularLines ς
        (X' n).counted.normalSigns.line e' →
      (X n).toChange.HasEndSign (X n).isRegular.hasRegularLines κ e r₁ s₀ (g n) E₀ →
      (X' n).toChange.HasEndSign (X' n).isRegular.hasRegularLines κ e' r₁ s₁ (g' n) E₁ →
        f (single (g n) 1) (g' n) = E₀ * E₁ * n₀ := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  let L := TimeLine.stopped hS
  have hf : (fun t => (P.exactPath s hξ).form (L.toFun t)) =
      fun t => exactForm (P.datum s).isLocalFrameOn (ξ t) :=
    funext fun t => congrArg (exactForm (P.datum s).isLocalFrameOn)
      (TimeLine.apply_stopped (f := ξ) hS hl hr t)
  have hb : L.bound + 21 = S + 22 := show S + 1 + 21 = S + 22 by ring
  have hw : (P.exactPath s hξ).form (-(S + 1)) = exactForm (P.datum s).isLocalFrameOn (ξ (-S)) :=
    congrArg (exactForm (P.datum s).isLocalFrameOn) (hl _ (by linarith))
  have hw' : (P.exactPath s hξ).form (S + 1) = exactForm (P.datum s).isLocalFrameOn (ξ S) :=
    congrArg (exactForm (P.datum s).isLocalFrameOn) (hr _ (by linarith))
  obtain ⟨h', hzB'⟩ : ∃ h' : (P.datum s).IsRigidLine (fun t => (P.exactPath s hξ).form (L.toFun t))
      (L.bound + 21) b η x y z, ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] (Q : TameFamily (P.datum s).isLocalFrameOn (P.datum s).field E),
        h'.IsOnlyIn Q fun w => ((P.datum s).velocityFlux ξ w - φ) ^ 2 - R ^ 2 := by
    rw [hf, hb]
    exact ⟨hz, hzB⟩
  let T : (Fin 0 → ℝ) ≃L[ℝ] Unit := {
    toFun _ := ()
    invFun _ := 0
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    left_inv _ := Subsingleton.elim _ _ }
  obtain ⟨r₁, hr₁, h1⟩ := exists_forall_clockEntries_eq (P := P) (L := L) hς hκ hn h' (hw ▸ h₀)
    (hw' ▸ h₁) T
  refine ⟨r₁, hr₁, fun {X X' p β} hp hβ {g g'} hg => ?_⟩
  by_contra hc
  obtain ⟨ψ, hψ, h2⟩ := extraction_of_frequently_atTop (not_eventually.1 hc)
  simp only [not_forall, exists_prop] at h2
  choose f e e' E₀ E₁ hf' he he' hE₀ hE₁ hne using h2
  choose t t' W F hF η₁ hW hη₁ hFp hFr hfe using hf'
  obtain ⟨θ, hθ, hθ0, hpθ⟩ := hp.exists_eq
  obtain ⟨G₁, _, _, _, Q₁, ε₁, hε₁, hq₁⟩ := hp.tendsToForm_left
  obtain ⟨G₂, _, _, _, Q₂, ε₂, hε₂, hq₂⟩ := hp.tendsToForm_right
  have hψ' := hψ.tendsto_atTop
  let Q := Q₁.prod (P.datum s).contMDiff_field (P.datum s).field_ne_zero Q₂
  let ε (n : ℕ) : (G₁ × G₂) × (G₁ × G₂) := ((ε₁ (ψ n), 0), (0, ε₂ (ψ n)))
  have hε : Tendsto ε atTop (𝓝 0) := ((hε₁.comp hψ').prodMk_nhds tendsto_const_nhds).prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds (hε₂.comp hψ'))
  have hQ₁ (n : ℕ) (x : MonopoleFloer.Field (P.datum s).Slice) : (X (ψ n)).perturbation x =
      ((exactForm (P.datum s).isLocalFrameOn (ξ (-(S + 22))), 0) :
        MonopoleFloer.Field (P.datum s).Slice) + Q.map (ε n).1 x := by
    refine (hq₁ (ψ n) x).trans (congrArg (_ + ·) ?_)
    simp [Q, ε, TameFamily.prod]
  have hQ₂ (n : ℕ) (x : MonopoleFloer.Field (P.datum s).Slice) : (X' (ψ n)).perturbation x =
      ((exactForm (P.datum s).isLocalFrameOn (ξ (S + 22)), 0) :
        MonopoleFloer.Field (P.datum s).Slice) + Q.map (ε n).2 x := by
    refine (hq₂ (ψ n) x).trans (congrArg (_ + ·) ?_)
    simp [Q, ε, TameFamily.prod]
  let V (n : ℕ) := exactEnds hξ L (X (ψ n)) (X' (ψ n))
  have hV (n : ℕ) := hasTimes_exactEnds hξ L (X (ψ n)) (X' (ψ n))
  have hFV (n : ℕ) : (F n).IsCylindrical (V n) := ((hW n).isShift (hV n)).isCylindrical (hF n)
  have hFs (n : ℕ) : IsSmallChange (P.exactPath s hξ) L Q (ε n) (θ (ψ n)) (F n) := by
    have h3 : p (ψ n) = linePerturbation (fun t => exactForm (P.datum s).isLocalFrameOn (ξ t))
        (θ (ψ n)) (L.bound + 21) (X (ψ n)).perturbation (X' (ψ n)).perturbation := by
      rw [hb]
      exact funext₂ (hpθ (ψ n))
    refine ⟨(hFp n).metric_eq_one, fun v _ => ?_⟩
    rw [hf]
    refine ((h3 ▸ hFp n).term_eq v).trans (congrArg (fun z => (P.datum s).pathEquiv (0, z))
      (funext fun t => (SliceDatum.smallChange_eq (D := P.datum s) (S := L.bound + 21)
        (w := fun t => exactForm (P.datum s).isLocalFrameOn (ξ t)) (fun x => ?_) (fun x => ?_)
          t _).symm))
    · rw [hb]
      exact hQ₁ n x
    · rw [hb]
      exact hQ₂ n x
  have hα (t : ℝ) (ht : S + 1 ≤ |t|) : (fun y => deriv (fun t => ξ t y) t) = 0 := by
    have h2 {c : Y → Fin 3 → ℝ} (h : ξ =ᶠ[𝓝 t] fun _ => c) :
        (fun y => deriv (fun t => ξ t y) t) = 0 :=
      funext fun y => (h.fun_comp (· y)).deriv_eq.trans (deriv_const t _)
    rcases le_abs.1 ht with ht | ht
    · exact h2 ((eventually_gt_nhds (show S < t by linarith)).mono fun r h => hr r h.le)
    · exact h2 ((eventually_lt_nhds (show t < -S by linarith)).mono fun r h => hl r h.le)
  have hB : (P.datum s).IsPathCondition ((P.datum s).velocityFlux ξ) :=
    SliceDatum.isPathCondition_curvatureFlux (D := P.datum s) hξ.deriv hα
  have hC : ((P.exactPath s hξ).line L).theory.IsCondition fun (_ : Unit) v =>
      ((P.datum s).velocityFlux ξ ((P.datum s).pathEquiv.symm v).2 - φ) ^ 2 - R ^ 2 :=
    (isCondition_curvatureFlux (P := P.exactPath s hξ) (fun _ => rfl) (L := L) (Λ := Unit)
      (α := fun _ t y => deriv (fun t => ξ t y) t)
      (hξ.deriv.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
      fun _ => hα).comp (f := fun y => (y.2 - φ) ^ 2 - R ^ 2) (by fun_prop)
  have h3 := h1 Q (c := fun n => (X (ψ n)).toChange) (c' := fun n => (X' (ψ n)).toChange)
    (hr := fun n => (X (ψ n)).isRegular) (d := fun n => (X (ψ n)).orientation)
    (hr' := fun n => (X' (ψ n)).isRegular) (d' := fun n => (X' (ψ n)).orientation)
    (a := fun n => g (ψ n)) (a' := fun n => g' (ψ n)) (β := fun n => β (ψ n)) hFV hε
    (fun n => ⟨(hθ _).1, fun t ht => (hθ _).2 t (hb ▸ ht)⟩)
    (fun a ha b hb k => (hθ0 a ha b hb k).comp hψ')
    (fun n x => ⟨by rw [hw, ← hl (-(S + 22)) (by linarith)]; exact hQ₁ n x,
      by rw [hw', ← hr (S + 22) (by linarith)]; exact hQ₂ n x⟩) hFs
    (fun r hr => hψ'.eventually (hg r hr)) hC
    (fun y y₀ g h1 h2 h3 => (((hB y y₀ g h1 h2 h3).sub_const φ).pow 2).sub_const _) (hzB' Q)
    (sub_neg.2 (sq_lt_sq.2 (hφ.trans_le (le_abs_self R)))) (hβ.comp hψ')
  obtain ⟨n, h4⟩ := h3.exists
  obtain ⟨η₀, hη₀⟩ := (P.exactPath s hξ).exists_isComplexSign (L := L)
    (c := P.onPath hξ _ (X (ψ n)).toChange) (c' := P.onPath hξ _ (X' (ψ n)).toChange)
    (hr := (X (ψ n)).isRegular) (d := (X (ψ n)).orientation) (hr' := (X' (ψ n)).isRegular)
    (d' := (X' (ψ n)).orientation)
  have h5 := h4 hη₀ (he n) (he' n) (hE₀ n) (hE₁ n)
  have h6 := (hW n).smul_clockEntries_eq (hV n) (hη₁ n) hη₀ (hF n) (hFV n) (hFp n).metric_eq_one
    (hFp n).metric_eq_one (fun _ _ => rfl)
    (b := fun v => fluxBorder P s ξ φ R (β (ψ n)) ((P.datum s).pathEquiv.symm v).2)
    (fun _ _ => rfl) (g (ψ n)) (g' (ψ n))
  refine hne n ?_
  have : Finite (X' (ψ n)).datum.CriticalClass := (X' (ψ n)).isRegular.finite_criticalClass
  rw [hfe n]
  refine (congrArg (η₁ n • ·) ((mapOfMatrix_single_apply _ (g (ψ n)) (1 : ℤ) (g' (ψ n))).trans
    (one_mul _))).trans (h6.trans ((congrArg ((η₀ : ℤ) * ·) h5).trans ?_))
  rw [basisSign_of_subsingleton, one_mul]
  linear_combination (E₀ n * E₁ n * n₀) * Int.units_coe_mul_self η₀

end FurtherProofs.MonopoleKnot.DataPath
