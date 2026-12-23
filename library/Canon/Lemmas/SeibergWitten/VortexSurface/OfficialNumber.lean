/-
The counted solution for a moving one-form near a rigid one.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.SmallerDimension
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.OneSolution
import Canon.Lemmas.SeibergWitten.VortexSurface.OfficialEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.OfficialLines
import Canon.Lemmas.SeibergWitten.VortexSurface.OfficialPaths
import Canon.Lemmas.SeibergWitten.VortexSurface.OfficialSequence
import Canon.Lemmas.SeibergWitten.VortexSurface.PersistentRigid
import Canon.Lemmas.SeibergWitten.VortexSurface.UniqueNear

/-!
# The solution near a rigid one

The one-form of a path of data may move while the metric does not change. Let the monopole equations
on this moving cylinder have an exact solution that is isolated for some clocks, and the only one
in a region. The solutions of monopole Floer theory are counted for equations with small further
terms. These have exactly one solution in this region with the same clocks.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.eventually_isGaugeEquivalent`: there is only one solution.
* `FurtherProofs.MonopoleKnot.DataPath.exists_eventually_isOnlySolution`: **the solution**.
-/

open Filter Manifold MeasureTheory Module MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {s s' : ℝ} {L : TimeLine s s'} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] (hP : ∀ t, P.frame t = P.frame 0)

include hP in
/-- A solution near a path is near it as a section, in some gauge. -/
private theorem exists_isGaugeEquivalent {r : ℝ} {z z' : ℝ → MonopoleFloer.Field Y}
    (hz' : IsSmoothFamily z') (h : IsNearWithin (P.datum 0).isLocalFrameOn (P.datum 0).field
      (fun _ _ => r) z' z) :
    ∃ v, (P.line L).pairs.IsSmooth v ∧
      (P.line L).theory.IsGaugeEquivalent ((P.datum 0).pathEquiv (0, z')) v ∧
      ∀ p, ‖v p - (P.datum 0).pathEquiv (0, z) p‖ ≤ 2 * r := by
  obtain ⟨g, hg, hg1, h⟩ := (P.datum 0).exists_norm_gauge_sub_le h
  exact ⟨_, gauge_line hP g ((P.datum 0).pathEquiv (0, z')) ▸ SpincBundle.isSmooth_gauge
    ((isSmooth_line hP).2 (SliceDatum.isSmooth_pathEquiv.2
      (contMDiff_const.prodMk_space (hz'.1.prodMk_space hz'.2)))) hg hg1,
    ⟨g, hg, hg1, gauge_line hP g _⟩, h⟩

variable (Q : TameFamily (P.datum 0).isLocalFrameOn (P.datum 0).field E) {m : ℕ}
  {b : Fin m → ℝ → ℝ} {η : Fin m → Y → Fin 3 → ℝ} {x y : MonopoleFloer.Field Y}
  {z : ℝ → MonopoleFloer.Field Y}
  (h : (P.datum 0).IsRigidLine (fun t => P.form (L.toFun t)) (L.bound + 21) b η x y z)
  {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]
  (Λ : (Fin m → ℝ) ≃L[ℝ] Φ)
include hP h

variable {ε : ℕ → E × E} (hε : Tendsto ε atTop (𝓝 0)) {θ : ℕ → ℝ → Y → Fin 3 → ℝ}
  {c : ℕ → (P.datum s).Change} {c' : ℕ → (P.datum s').Change} {hr : ∀ n, (c n).datum.IsRegular}
  {d : ∀ n, (c n).datum.OrientationData} {hr' : ∀ n, (c' n).datum.IsRegular}
  {d' : ∀ n, (c' n).datum.OrientationData} {F : ℕ → (P.line L).Family Unit}
  (hF : ∀ n, (F n).IsCylindrical ((P.toLine L).change (c n) (c' n)).ends)
  (hs : ∀ n, IsSmallChange P L Q (ε n) (θ n) (F n))
  (hθS : ∀ n t, L.bound + 21 ≤ |t| → θ n t = 0)

include hε hF hs hθS

variable {a : ∀ n, (c n).datum.CriticalClass} {a' : ∀ n, (c' n).datum.CriticalClass}
  (hac : letI : MeasurableSpace Y := borel Y
    haveI : BorelSpace Y := ⟨rfl⟩
    ∀ r > 0, ∀ᶠ n in atTop, (∃ x', (a n).IsRepresentedBy x' ∧
      IsNearPair (P.datum 0).isLocalFrameOn (P.datum 0).field 0 r x' x) ∧
        ∃ y', (a' n).IsRepresentedBy y' ∧
          IsNearPair (P.datum 0).isLocalFrameOn (P.datum 0).field 0 r y' y)

include hac

variable (hθ : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => θ n p.1 p.2)
  (hθ0 : letI : MeasurableSpace Y := borel Y
    haveI : BorelSpace Y := ⟨rfl⟩
    TendsToPath (P.frame 0) univ (fun n t => (θ n t, 0)) 0)

include hθ hθ0

/-- There is only one solution of dimension zero in the region. -/
theorem eventually_isGaugeEquivalent {B : (ℝ → MonopoleFloer.Field Y) → ℝ}
    (hB : (P.line L).theory.IsCondition fun (_ : Unit) v => B ((P.datum 0).pathEquiv.symm v).2)
    (hB' : (P.datum 0).IsPathCondition B) (hzB : h.IsOnlyIn Q B) {β : ℕ → ℝ}
    (hβ : Tendsto β atTop (𝓝 0)) {z' : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ n, ∃ x' y', IsPerturbedLine (P.datum 0).isLocalFrameOn (P.datum 0).field
      (SliceDatum.smallChange Q (fun t => P.form (L.toFun t)) (θ n) (L.bound + 21) (ε n)) x' y'
        (z' n))
    (hzz : ∀ r > 0, ∀ᶠ n in atTop, IsNearWithin (P.datum 0).isLocalFrameOn (P.datum 0).field
      (fun _ _ => r) (z' n) z)
    (hzc : ∀ n, P.clock b η z ((P.datum 0).pathEquiv (0, z' n)) = 0) :
    ∀ᶠ n in atTop,
      let V : (P.line L).Continuation ((hr n).counted (d n)) ((hr' n).counted (d' n)) :=
        ((P.toLine L).change (c n) (c' n)).ends
      let Q := (F n).problem fun _ v => Λ (P.clock b η z v)
      ∀ v, ((), v) ∈ Q.solutions (SpincBundle.Ends.ofDimension V Q
        (SpincBundle.Continuation.limits (a n) (a' n)) 0) →
          B ((P.datum 0).pathEquiv.symm v).2 < β n →
            (P.line L).theory.IsGaugeEquivalent ((P.datum 0).pathEquiv (0, z' n)) v := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have hC := isCondition_apply_clock hP h Λ
  by_contra h1
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop (not_eventually.1 h1)
  dsimp only at h1
  push Not at h1
  choose v hv hBv h1 using h1
  have hvs (n : ℕ) := (hv n).1
  let V (n : ℕ) : (P.line L).Continuation ((hr n).counted (d n)) ((hr' n).counted (d' n)) :=
    ((P.toLine L).change (c n) (c' n)).ends
  have hV (n : ℕ) : ((P.toLine L).change (c n) (c' n)).cylinders.IsShift (V n) :=
    SpincBundle.Ends.isShift_late _ _
  -- the solutions as paths
  have h2 (n : ℕ) := exists_isPerturbedLine_of_mem_solutions hP (hV (φ n)) (hF (φ n)) (hs (φ n))
    (v := v n) (a := a (φ n)) (a' := a' (φ n))
      ⟨⟨(hvs n).isField, (hvs n).equation_eq_zero, rfl⟩, (hv n).2.1⟩
  choose x' y' w hx' hy' hw hwy hvw using h2
  have h0 := (P.line L).theory.isCondition_of_contDiff (Λ := Unit) (f := fun _ => ()) contDiff_const
  have h3 {w : ℝ → MonopoleFloer.Field Y} (hw : P.clock b η z ((P.datum 0).pathEquiv (0, w)) = 0)
      (i : Fin m) : curvatureMean (P.datum 0).isLocalFrameOn (P.datum 0).field (b i) (η i) w =
        curvatureMean (P.datum 0).isLocalFrameOn (P.datum 0).field (b i) (η i) z := by
    have h7 := sub_eq_zero.1 (congrFun hw i)
    rwa [Equiv.symm_apply_apply] at h7
  have h4 (n : ℕ) := h3 ((map_eq_zero_iff Λ Λ.injective).1
    ((hC.eq_of_isGaugeEquivalent () (hvs n).isField (hvw n)).symm.trans (hvs n).condition_eq_zero))
  -- their ends are near those of `z`
  have h5 : ∀ r > 0, ∀ᶠ n in atTop,
      IsNearPair (P.datum 0).isLocalFrameOn (P.datum 0).field 0 r (x' n) x ∧
        IsNearPair (P.datum 0).isLocalFrameOn (P.datum 0).field 0 r (y' n) y := by
    intro r h0
    filter_upwards [hφ.tendsto_atTop.eventually (hac r h0)] with n ⟨⟨x₀, hx₀, h5⟩, y₀, hy₀, h6⟩
    obtain ⟨g, hg, hgx⟩ := (SliceDatum.CriticalClass.IsRepresentedBy.iff hx₀).1 (hx' n)
    obtain ⟨k, hk, hky⟩ := (SliceDatum.CriticalClass.IsRepresentedBy.iff hy₀).1 (hy' n)
    have h7 := h5.gaugeField (P.datum 0).field_ne_zero hg
    have h8 := h6.gaugeField (P.datum 0).field_ne_zero hk
    rw [← gaugeField_datum hP s] at h7
    rw [← gaugeField_datum hP s'] at h8
    exact ⟨hgx ▸ h7, hky ▸ h8⟩
  have h6 := isNearbySequence hP h (hε.comp hφ.tendsto_atTop) (fun n => hθ (φ n))
    (fun n => hθS (φ n)) (fun a ha b hb k => (hθ0 a ha b hb k).comp hφ.tendsto_atTop)
    (fun n => hV (φ n)) (fun n => hF (φ n)) (fun n => hs (φ n)) (fun n => ⟨hx' n, hy' n⟩) h5
      fun n => ⟨hw n, hwy n, ?_⟩
  -- so they are near `z` and equivalent to `z' n`
  · have h7 {r : ℝ} := h.eventually_isNearWithin (r := r) h6 hB' hzB (hβ.comp hφ.tendsto_atTop)
      fun n => ⟨h4 n, by simpa using
        (hB.eq_of_isGaugeEquivalent () (hvs n).isField (hvw n)).symm.trans_le (hBv n).le⟩
    obtain ⟨n, g, hg, hn⟩ := (h.eventually_exists_gaugeField_eq Q (hε.comp hφ.tendsto_atTop)
      (fun n => hθ (φ n)) (fun n => hθS (φ n))
        (fun a ha b hb k => (hθ0 a ha b hb k).comp hφ.tendsto_atTop)
          (z' := ![fun n => z' (φ n), w]) (Fin.forall_fin_two.2 ⟨fun n => hz (φ n),
            fun n => ⟨_, _, hw n⟩⟩) (Fin.forall_fin_two.2 ⟨fun r hr =>
              hφ.tendsto_atTop.eventually (hzz r hr), fun r hr => h7 hr⟩) fun n i =>
                (h3 (hzc (φ n)) i).trans (h4 n i).symm).exists
    refine h1 n ((P.line L).theory.equivalence.trans ?_
      ((P.line L).theory.equivalence.symm (hvw n)))
    obtain ⟨k, hk, hk1, hkz⟩ := (P.datum 0).isGaugeEquivalent_pathEquiv_iff.2 ⟨g, hg, hn⟩
    exact ⟨k, hk, hk1, (gauge_line hP k _).trans hkz⟩
  · have h7 := (hF (φ n)).hasDimension (hF (φ n)) (Sum.rec (fun _ => hr _) fun _ => hr' _) hC h0
      (hvs n) (hv n).2.1 (d := m) (by simpa [finrank_zero_of_subsingleton,
        ← Λ.toLinearEquiv.finrank_eq] using (hv n).2.2) ()
    exact ((F (φ n)).isGaugeInvariant_problem h0).hasDimension (hvs n).isField
      (mem_solutions_of_isPerturbedLine hP (hV _) (hF _) (hs _) (hw n) (hx' n) (hy' n)).1.isField
        (hvw n)
        (by simpa [finrank_zero_of_subsingleton] using h7)

/-- **The solution near a rigid one.** The exact solution `z` on the moving cylinder is isolated for
its clocks, and the only one in the region `B < 0`. For small changes of the equations all solutions
in this region, or in regions that tend to it, with the same clocks and between monopoles near the
ends of `z` are regular, and equivalent to a solution `z' n` near `z`. -/
theorem exists_eventually_isOnlySolution {B : (ℝ → MonopoleFloer.Field Y) → ℝ}
    (hB : (P.line L).theory.IsCondition fun (_ : Unit) v => B ((P.datum 0).pathEquiv.symm v).2)
    (hB' : (P.datum 0).IsPathCondition B) (hzB : h.IsOnlyIn Q B) (hBz : B z < 0) {β : ℕ → ℝ}
    (hβ : Tendsto β atTop (𝓝 0)) :
    ∃ z' : ℕ → ℝ → MonopoleFloer.Field Y,
    (∀ r > 0, ∀ᶠ n in atTop, IsNearWithin (P.datum 0).isLocalFrameOn (P.datum 0).field
      (fun _ _ => r) (z' n) z) ∧ ∀ᶠ n in atTop,
      let V : (P.line L).Continuation ((hr n).counted (d n)) ((hr' n).counted (d' n)) :=
        ((P.toLine L).change (c n) (c' n)).ends
      let C v := Λ (P.clock b η z v)
      (∃ x' y', (a n).IsRepresentedBy x' ∧ (a' n).IsRepresentedBy y' ∧
        TendsToField (P.frame 0) atTop (z' n) y' ∧
          IsPerturbedLine (P.datum 0).isLocalFrameOn (P.datum 0).field (SliceDatum.smallChange Q
            (fun t => P.form (L.toFun t)) (θ n) (L.bound + 21) (ε n)) x' y' (z' n)) ∧
      (∀ v, ((), v) ∈ ((F n).problem fun _ => C).solutions (SpincBundle.Ends.ofDimension V
        ((F n).problem fun _ => C) (SpincBundle.Continuation.limits (a n) (a' n)) 0) →
          B ((P.datum 0).pathEquiv.symm v).2 < β n →
            ((F n).problem fun _ => C).IsRegular ((), v)) ∧
      (F n).IsOnlySolution (withLimits (SpincBundle.Ends.toEnd V)
        (SpincBundle.Continuation.limits (a n) (a' n))) C
          (fun v => B ((P.datum 0).pathEquiv.symm v).2 - β n)
            ((P.datum 0).pathEquiv (0, z' n)) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have hC := isCondition_apply_clock hP h Λ
  obtain ⟨z', hzz, hz⟩ := h.exists_isPerturbedLine Q hε hθ hθS hθ0
  refine ⟨z', hzz, ?_⟩
  by_contra h1
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop ((not_eventually.1 h1).and_eventually hz)
  choose h1 h2 x' y₀ hz₀ using h1
  choose g hg hgy using fun n => (hz₀ n).exists_tendsto_atTop
  obtain ⟨y', hzy⟩ : ∃ y' : ℕ → MonopoleFloer.Field Y,
      ∀ n, TendsToField (P.frame 0) atTop (z' (φ n)) (y' n) := ⟨_, hgy⟩
  have hz (n : ℕ) : IsPerturbedLine (P.datum 0).isLocalFrameOn (P.datum 0).field
      (SliceDatum.smallChange Q (fun t => P.form (L.toFun t)) (θ (φ n)) (L.bound + 21) (ε (φ n)))
        (x' n) (y' n) (z' (φ n)) :=
    ⟨(hz₀ n).smooth, (hz₀ n).flow, (hz₀ n).tendsto_atBot, _, const_mem_gaugeGroup norm_one,
      (congrArg (TendsToField _ _ _) (gaugeField_one _)).mpr (hzy n)⟩
  have hφ' := hφ.tendsto_atTop
  have hε' := hε.comp hφ'
  have hθ0' : TendsToPath (P.frame 0) univ (fun n t => (θ (φ n) t, 0)) 0 :=
    fun a ha b hb k => (hθ0 a ha b hb k).comp hφ'
  have hac' := fun r hr => hφ'.eventually (hac r hr)
  have hzz' := fun r hr => hφ'.eventually (hzz r hr)
  have hzc (n : ℕ) : P.clock b η z ((P.datum 0).pathEquiv (0, z' (φ n))) = 0 := by
    refine funext fun i => sub_eq_zero.2 ?_
    rw [Equiv.symm_apply_apply]
    exact h2 n i
  let V (n : ℕ) : (P.line L).Continuation ((hr n).counted (d n)) ((hr' n).counted (d' n)) :=
    ((P.toLine L).change (c n) (c' n)).ends
  have hV (n : ℕ) : ((P.toLine L).change (c n) (c' n)).cylinders.IsShift (V n) :=
    SpincBundle.Ends.isShift_late _ _
  have h3 := eventually_isRepresentedBy hP Q h hε' (fun n => hV (φ n)) (fun n => hF (φ n))
    (fun n => hs (φ n)) (fun n => hθS (φ n)) hac' hz hzz'
  have h4 := eventually_isRegular hP Q h Λ hε' (fun n => hs (φ n)) (fun n => hθ (φ n))
    (fun n => hθS (φ n)) hθ0' (.of_forall fun n => ⟨_, _, hz n⟩) hzz'
  have h5 := eventually_isGaugeEquivalent (hr := fun n => hr (φ n)) (d := fun n => d (φ n))
    (hr' := fun n => hr' (φ n)) (d' := fun n => d' (φ n)) hP Q h Λ hε' (fun n => hF (φ n))
    (fun n => hs (φ n)) (fun n => hθS (φ n)) hac' (fun n => hθ (φ n)) hθ0' hB hB' hzB
    (hβ.comp hφ') (fun n => ⟨_, _, hz n⟩) hzz' hzc
  have h6 : ∀ᶠ n in atTop,
      B ((P.datum 0).pathEquiv.symm ((P.datum 0).pathEquiv (0, z' (φ n)))).2 < β (φ n) := by
    have hzf := isField_pathEquiv (L := L) hP h.isMovingLine.smooth h.isMovingLine.tendsto_atBot
      h.tendsto_atTop
    obtain ⟨C, hC⟩ := hzf.2
    obtain ⟨K, -, h6⟩ := hB.exists_isCompact
    obtain ⟨δ, hδ, h6⟩ := h6 () _ hzf _ (half_pos (neg_pos.2 hBz))
    filter_upwards [hzz' (δ / 4) (by positivity),
      (hβ.comp hφ').eventually_const_lt (div_neg_of_neg_of_pos hBz two_pos)] with n hn hn'
    obtain ⟨v, hv, hvz, h7⟩ := exists_isGaugeEquivalent (L := L) hP (hz n).smooth hn
    have hvf : (P.line L).theory.IsField v := ⟨hv, 2 * (δ / 4) + C, fun p =>
      (norm_le_norm_sub_add _ _).trans (add_le_add (h7 p) (hC p))⟩
    have h8 := h6 () v hvf (by simpa using hδ) fun p _ => (h7 p).trans_lt (by linarith)
    rw [Equiv.symm_apply_apply] at h8
    rw [← hB.eq_of_isGaugeEquivalent () hvf ((P.line L).theory.equivalence.symm hvz)]
    linarith [(abs_lt.1 h8).2, show B z / 2 < β (φ n) from hn']
  obtain ⟨n, ⟨h3, h3'⟩, h4, h5, h6⟩ := (h3.and (h4.and (h5.and h6))).exists
  have h7 := mem_solutions_of_isPerturbedLine hP (hV _) (hF (φ n)) (hs (φ n)) (hz n) h3 h3'
  have h8 : ((F (φ n)).problem fun _ v => Λ (P.clock b η z v)).IsSolution
      ((), (P.datum 0).pathEquiv (0, z' (φ n))) :=
    ⟨h7.1.isField, h7.1.equation_eq_zero, (congrArg Λ (hzc n)).trans (map_zero Λ)⟩
  have h9 v hv hBv (hvs : ((F (φ n)).problem fun _ v => Λ (P.clock b η z v)).IsSolution ((), v))
      (hvr : ((F (φ n)).problem fun _ v => Λ (P.clock b η z v)).IsRegular ((), v)) :=
    h5 v ⟨hvs, hv, by simpa [finrank_zero_of_subsingleton] using hvr.hasDimension⟩ (sub_neg.1 hBv)
  exact h1 n ⟨⟨_, _, h3, h3', hzy n, hz n⟩, fun v hv hBv =>
    ((F (φ n)).isGaugeInvariant_problem hC).isRegular h7.1.isField hv.1.isField (h5 v hv hBv) h4,
      h8, h7.2, sub_neg.2 h6, h4, h9⟩

end FurtherProofs.MonopoleKnot.DataPath
