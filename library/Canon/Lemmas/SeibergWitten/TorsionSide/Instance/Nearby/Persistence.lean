/-
The zeros below a level persist to nearby classes.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.Hypotheses
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.SpinorBound
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.Representative
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.Covering
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.LimitZero
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.PersistedMonopole
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.PieceSign
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.RegularShift
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.Separation
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.Sequence
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.Series

/-!
# The zeros below a level persist

Along classes tending to that of a datum take regular data moved to them.  The finitely many zeros
below a level are non-degenerate, so they persist as monopoles with the same directions and signs,
distinct zeros stay apart, and a sequence of other zeros of lower level would have a subsequence of
conjugates tending to a zero of the datum below the level, so would be among the persisting ones.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.eventually_exists_persisted`: persistence.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal Matrix
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.TorsionSide.TorusManifold.Data

open Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.Data b)

/-- A representative is adapted when its field is that of the ends beyond distance one and it
tends to the reference. -/
private abbrev IsAdapted (p : EndSolution d.isFrame d.endField d.form d.reference) : Prop :=
  (∀ x, 1 < d.exhaustion x → direction d.isFrame p.1.1 x = direction d.isFrame d.endField x) ∧
    Tendsto (fun x => p.1.2 x - d.reference x) (comap d.exhaustion atTop) (𝓝 0)

/-- The moved data are the regular data. -/
private def movedData {hE : P.numEnds ≠ 0} (T : d.toPreData.Shift)
    (h : ∃ d' : P.Data b, d'.toPreData = T.preData hE) : P.Data b where
  toPreData := T.preData hE
  regular := by
    obtain ⟨d', hd'⟩ := h
    exact hd' ▸ d'.regular

/-- The level is continuous in the class. -/
private theorem continuous_level (h : P.H) :
    Continuous fun x : Fin n → ℝ => b.constr ℤ x h := by
  simp only [Basis.constr_apply_fintype, zsmul_eq_mul]
  fun_prop

/-- The constant solution is the limit of a configuration tending to the reference. -/
private theorem tendsto_constant {f : P.carrier → C₇}
    (hf : Tendsto (fun x => f x - d.reference x) (comap d.exhaustion atTop) (𝓝 0)) :
    Tendsto f (comap d.exhaustion atTop)
      (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)) :=
  tendsto_sub_nhds_zero_iff.1 (hf.congr' (((eventually_gt_atTop (0 : ℝ)).comap d.exhaustion).mono
    fun x hx => by rw [d.reference_eq hx]))

/-- The operator at an adapted representative is defined and injective. -/
private theorem exists_injective_adapted
    {p : EndSolution d.isFrame d.endField d.form d.reference} (hp : d.IsAdapted p) :
    ∃ hm : MemLp (linearizationField d.isFrame p.1.1 p.1.2) ∞ (frameVolume d.frame),
      Function.Injective (boundedLinearization d.isFrame p.1.1 p.1.2 hm) :=
  ⟨d.memLp_top_linearizationField_of_tendsto hp.1 p.2.1 p.2.2.contMDiff.continuous
    (d.tendsto_constant hp.2), d.injective_boundedLinearization p.2.1 p.2.2 _⟩

/-- The spinors of the monopoles of controlled moved data have one bound. -/
private theorem norm_fst_le_of_isControlled {hE : P.numEnds ≠ 0} {T : d.toPreData.Shift}
    {𝓛 : Fin P.numEnds → Set (Set (Fin 3 → ℝ))} {B : ℝ}
    (hc : (T.preData hE).IsControlled d.strength 𝓛 B) {u : P.Field} {f : P.carrier → C₇}
    (hu : IsEndField T.isFrame d.endField u)
    (hf : IsEndMonopole T.isFrame u T.form d.reference f) (y : P.carrier) :
    ‖(f y).1‖ ≤ max 1 (16 * d.strength ^ 2 + (128 * (3 * B + 14 * B ^ 2) ^ 2 + 96 * B ^ 2)) := by
  rcases le_or_gt ‖(f y).1‖ 1 with h1 | h1
  · exact h1.trans (le_max_left _ _)
  · exact ((le_self_pow₀ h1.le four_ne_zero).trans (hc.norm_pow_four_le hE hu hf y)).trans
      (le_max_right _ _)

/-- The signs of persisting monopoles are those of the zeros. -/
private theorem eventually_pieceSign_eq (hE : P.numEnds ≠ 0) (Q : P.OutwardField)
    {S : ℕ → d.toPreData.Shift}
    (hw : ∀ ε > 0, ∀ᶠ s in atTop, ∀ x i, |(S s).weight x i| ≤ ε ∧
      ∀ j, |frameDeriv d.frame j (fun y => (S s).weight y i) x| ≤ ε)
    {p : EndSolution d.isFrame d.endField d.form d.reference} (hp : d.IsAdapted p)
    {u' : ℕ → P.Field} {g : ℕ → P.carrier → C₇}
    (hg : ∀ᶠ s in atTop, IsEndField (S s).isFrame d.endField (u' s) ∧
      direction (S s).isFrame (u' s) = direction d.isFrame p.1.1 ∧
      IsEndMonopole (S s).isFrame (u' s) (S s).form d.reference (g s) ∧
      Tendsto (fun x => g s x - d.reference x) (comap d.exhaustion atTop) (𝓝 0))
    (hg₄ : Tendsto (fun s => eLpNorm (fun x => g s x -
      ((p.1.2 x).1, frameMatrix d.isFrame (S s).frame x *ᵥ (p.1.2 x).2)) 4
      (frameVolume (S s).frame)) atTop (𝓝 0)) :
    ∀ᶠ s in atTop, ((S s).preData hE).pieceSign Q (u' s) (g s) =
      d.toPreData.pieceSign Q p.1.1 p.1.2 := by
  obtain ⟨hm, hinj⟩ := d.exists_injective_adapted hp
  obtain ⟨δ', hδ', hev'⟩ := d.toPreData.exists_pieceSign_eq_of_near hw p.2.1 hp.1 hE Q
    p.2.2.contMDiff.continuous hp.2 hm hinj
  filter_upwards [hev', hg,
    hg₄.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hδ'))] with s hs h1 h2
  exact (hs _ _ h1.1 h1.2.1 h1.2.2.1.contMDiff.continuous h1.2.2.2 h2).1

variable [ConnectedSpace P.carrier]

/-- **A sequence of monopoles of lower level meets the persisting ones**: monopoles of moved data
with degrees below a bound, whose classes have a bounded level, are infinitely often conjugate
to a persisting monopole of a zero with the level. -/
private theorem exists_isConjugate_persisting (hE : P.numEnds ≠ 0) (m₀ : P.H) {k : ℝ}
    {S : ℕ → d.toPreData.Shift}
    (hw : ∀ ε > 0, ∀ᶠ s in atTop, ∀ x i, |(S s).weight x i| ≤ ε ∧
      ∀ j, |frameDeriv d.frame j (fun y => (S s).weight y i) x| ≤ ε)
    (hη : ∀ ε > 0, ∀ᶠ s in atTop, ∀ y (j : Fin 3),
      |(S s).form y ![d.frame (j + 1) y, d.frame (j + 2) y] -
        d.form d.endField y ![d.frame (j + 1) y, d.frame (j + 2) y]| ≤ ε)
    (hx : Tendsto (fun s => (S s).periods) atTop (𝓝 d.periods))
    {𝓛 : Fin P.numEnds → Set (Set (Fin 3 → ℝ))} (h𝓛 : ∀ i, HasSliceNets (𝓛 i)) {B : ℝ}
    (hctrl : ∀ s, ((S s).preData hE).IsControlled d.strength 𝓛 B) {c : ℝ}
    {w : ℕ → P.Field} {kk : ℕ → P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hwf : ∀ s, IsEndField (S s).isFrame d.endField (w s))
    (hwm : ∀ s, IsEndMonopole (S s).isFrame (w s) (S s).form d.reference (kk s))
    (hc : ∀ s, ∑ i, (S s).periods i *
      IsTuraevClass.degree P.orientation (S s).isFrame (d.circleMap i) (w s) ≤ c)
    (hlev : ∀ s, b.constr ℤ (S s).periods (∑ j, round (IsTuraevClass.degree P.orientation
      (S s).isFrame (d.circleMap j) (w s) - (b.coord j m₀ : ℝ) / 2) • b j) ≤ k)
    {p : {z : d.Zero // b.constr ℤ d.periods (d.relClass m₀ z) ≤ k + 1} →
      EndSolution d.isFrame d.endField d.form d.reference}
    (hp : ∀ i, Quot.mk _ (p i) = i.1 ∧ d.IsAdapted (p i))
    {u' : {z : d.Zero // b.constr ℤ d.periods (d.relClass m₀ z) ≤ k + 1} → ℕ → P.Field}
    {g : {z : d.Zero // b.constr ℤ d.periods (d.relClass m₀ z) ≤ k + 1} → ℕ →
      P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hg : ∀ i, ∀ᶠ s in atTop, IsEndField (S s).isFrame d.endField (u' i s) ∧
      direction (S s).isFrame (u' i s) = direction d.isFrame (p i).1.1 ∧
      IsEndMonopole (S s).isFrame (u' i s) (S s).form d.reference (g i s) ∧
      Tendsto (fun x => g i s x - d.reference x) (comap d.exhaustion atTop) (𝓝 0))
    (hg₂ : ∀ i, Tendsto (fun s => eLpNorm (fun x => g i s x -
      (((p i).1.2 x).1, frameMatrix d.isFrame (S s).frame x *ᵥ ((p i).1.2 x).2)) 2
      (frameVolume (S s).frame)) atTop (𝓝 0))
    (hg₄ : ∀ i, Tendsto (fun s => eLpNorm (fun x => g i s x -
      (((p i).1.2 x).1, frameMatrix d.isFrame (S s).frame x *ᵥ ((p i).1.2 x).2)) 4
      (frameVolume (S s).frame)) atTop (𝓝 0)) :
    ∃ s i, IsEndField (S s).isFrame d.endField (u' i s) ∧
      IsEndMonopole (S s).isFrame (u' i s) (S s).form d.reference (g i s) ∧
      IsConjugate (S s).isFrame (w s, kk s) (u' i s, g i s) := by
  obtain ⟨φ, hφ, v, v', w', T, M, C, ρ, ε, hv, hdir, hρ, hε, hall⟩ :=
    d.toPreData.exists_subseq_nearby hE hw hη h𝓛 (Eventually.of_forall hctrl) c hwf hwm hc
  choose hv' hv'dir hconj hw'm hdeg hsm hM h2 hd2 hC hρ' hres using hall
  obtain ⟨φ', hφ', z, hz, hreps⟩ := d.exists_limit_zero hE hv hdir hsm hd2 hM hC hρ (fun j l =>
    (eLpNorm_mono_measure _ (Measure.restrict_mono
      (fun x (hx : (l : ℝ) < d.exhaustion x - max T 0) =>
        show (l : ℝ) < d.exhaustion x by linarith [le_max_right T 0]) le_rfl)).trans (hρ' j l))
    hε hres
  have hle : b.constr ℤ d.periods (d.relClass m₀ z) ≤ k + 1 := by
    refine le_trans (le_of_tendsto (((continuous_level (b := b) (d.relClass m₀ z)).tendsto
      d.periods).comp (hx.comp hφ.tendsto_atTop)) (Eventually.of_forall fun s => ?_))
      (le_add_of_nonneg_right zero_le_one)
    refine le_of_eq_of_le ?_ (hlev (φ s))
    rw [hz]
    simp only [Function.comp_apply, fieldClass, ← hdeg s]
    rfl
  set i : {z : d.Zero // b.constr ℤ d.periods (d.relClass m₀ z) ≤ k + 1} := ⟨z, hle⟩
  obtain ⟨h, hh, hhlim⟩ := hreps (p i) (hp i).1 (hp i).2.1 (hp i).2.2
  obtain ⟨hm, hinj⟩ := d.exists_injective_adapted (hp i).2
  obtain ⟨C', -, δ, hδ, hC'⟩ := d.toPreData.exists_norm_le_of_near hw (p i).2.1 (hp i).2.1 hE
    (p i).2.2.contMDiff.continuous (hp i).2.2 hm hinj
  set K := max 1 (16 * d.strength ^ 2 + (128 * (3 * B + 14 * B ^ 2) ^ 2 + 96 * B ^ 2))
  have hψ := (hφ.comp hφ').tendsto_atTop
  have hpers : ∀ᶠ s in atTop,
      IsEndMonopole (S s).isFrame (u' i s) (S s).form d.reference (g i s) ∧
      Tendsto (fun x => g i s x - d.reference x) (comap d.exhaustion atTop) (𝓝 0) ∧
      (∀ x, ‖(g i s x).1‖ ≤ max K M) ∧
      ∀ hgm : MemLp (linearizationField (S s).isFrame (u' i s) (g i s)) ∞
          (frameVolume (S s).frame),
        (∀ J, ‖J‖ ≤ C' * ‖boundedLinearization (S s).isFrame (u' i s) (g i s) hgm J‖) ∧
        ∀ q, ‖q‖ ≤ C' * ‖gaugeImage (S s).isFrame (u' i s) (g i s) hgm q‖ := by
    filter_upwards [hg i, hC',
      (hg₄ i).eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hδ))] with s hs hs' hs₄
    exact ⟨hs.2.2.1, hs.2.2.2, fun y =>
      (d.norm_fst_le_of_isControlled (hctrl s) hs.1 hs.2.2.1 y).trans (le_max_left _ _),
      hs' _ _ hs.1 hs.2.1 hs.2.2.1.contMDiff.continuous hs.2.2.2 hs₄⟩
  have hu's : ∀ᶠ s in atTop, IsEndField (S s).isFrame d.endField (u' i s) ∧
      direction (S s).isFrame (u' i s) = direction d.isFrame (p i).1.1 :=
    (hg i).mono fun s hs => ⟨hs.1, hs.2.1⟩
  have hev := d.toPreData.eventually_isConjugate_of_tendsto hE (S := fun s => S (φ (φ' s)))
    (v := v) (u' := fun s => u' i (φ (φ' s))) (w := fun s => v' (φ' s))
    (g := fun s => g i (φ (φ' s))) (k := fun s => w' (φ' s)) (h := h)
    (fun ε hε => hψ.eventually (hw ε hε)) (hp i).2.1 (p i).2.2
    (hψ.eventually hu's) (hψ.eventually hpers)
    ((hg₂ i).comp hψ)
    (Eventually.of_forall fun s => ⟨hv' (φ' s), hv'dir (φ' s), hw'm (φ' s)⟩)
    (Eventually.of_forall fun s => ⟨(hh s).2.1, (hh s).1,
      fun y => ((hh s).2.2.1 y).trans (le_max_right _ _), (hh s).2.2.2⟩) hhlim
  obtain ⟨s, hs, hs'⟩ := (hev.and (hψ.eventually (hg i))).exists
  exact ⟨φ (φ' s), i, hs'.1, hs'.2.2.1, (hconj (φ' s)).trans hs⟩

/-- Eventually every zero of lower level of the moved data is a persisting monopole. -/
private theorem eventually_forall_exists_mk_eq (hE : P.numEnds ≠ 0) (m₀ : P.H) (k : ℝ)
    {S : ℕ → d.toPreData.Shift}
    (hw : ∀ ε > 0, ∀ᶠ s in atTop, ∀ x i, |(S s).weight x i| ≤ ε ∧
      ∀ j, |frameDeriv d.frame j (fun y => (S s).weight y i) x| ≤ ε)
    (hη : ∀ ε > 0, ∀ᶠ s in atTop, ∀ y (j : Fin 3),
      |(S s).form y ![d.frame (j + 1) y, d.frame (j + 2) y] -
        d.form d.endField y ![d.frame (j + 1) y, d.frame (j + 2) y]| ≤ ε)
    {x : ℕ → Fin n → ℝ} (hx : Tendsto x atTop (𝓝 d.periods))
    {𝓛 : Fin P.numEnds → Set (Set (Fin 3 → ℝ))} (h𝓛 : ∀ i, HasSliceNets (𝓛 i)) {B : ℝ}
    (hev : ∀ᶠ s in atTop, (S s).periods = x s ∧
      ((S s).preData hE).IsControlled d.strength 𝓛 B ∧
        ∃ d' : P.Data b, d'.toPreData = (S s).preData hE)
    {p : {z : d.Zero // b.constr ℤ d.periods (d.relClass m₀ z) ≤ k + 1} →
      EndSolution d.isFrame d.endField d.form d.reference}
    (hp : ∀ i, Quot.mk _ (p i) = i.1 ∧ d.IsAdapted (p i))
    {u' : {z : d.Zero // b.constr ℤ d.periods (d.relClass m₀ z) ≤ k + 1} → ℕ → P.Field}
    {g : {z : d.Zero // b.constr ℤ d.periods (d.relClass m₀ z) ≤ k + 1} → ℕ →
      P.carrier → C₇}
    (hg : ∀ i, ∀ᶠ s in atTop, IsEndField (S s).isFrame d.endField (u' i s) ∧
      direction (S s).isFrame (u' i s) = direction d.isFrame (p i).1.1 ∧
      IsEndMonopole (S s).isFrame (u' i s) (S s).form d.reference (g i s) ∧
      Tendsto (fun x => g i s x - d.reference x) (comap d.exhaustion atTop) (𝓝 0))
    (hg₂ : ∀ i, Tendsto (fun s => eLpNorm (fun x => g i s x -
      (((p i).1.2 x).1, frameMatrix d.isFrame (S s).frame x *ᵥ ((p i).1.2 x).2)) 2
      (frameVolume (S s).frame)) atTop (𝓝 0))
    (hg₄ : ∀ i, Tendsto (fun s => eLpNorm (fun x => g i s x -
      (((p i).1.2 x).1, frameMatrix d.isFrame (S s).frame x *ᵥ ((p i).1.2 x).2)) 4
      (frameVolume (S s).frame)) atTop (𝓝 0)) :
    ∀ᶠ s in atTop, ∀ (h : ∃ d' : P.Data b, d'.toPreData = (S s).preData hE)
      (z : (d.movedData (S s) h).Zero),
      b.constr ℤ (x s) ((d.movedData (S s) h).relClass m₀ z) ≤ k →
      ∃ i hu hf, Quot.mk _ ⟨(u' i s, g i s), hu, hf⟩ = z := by
  by_contra hnot
  set lev := fun y : Fin n → ℝ => ∑ j, (|y j| / 2 + y j * ((b.coord j m₀ : ℝ) / 2))
  have hlev : Tendsto (fun s => lev (x s)) atTop (𝓝 (lev d.periods)) :=
    ((continuous_finsetSum _ fun j _ => by fun_prop : Continuous lev).tendsto _).comp hx
  obtain ⟨ψ, hψ, hψp⟩ := extraction_of_frequently_atTop ((not_eventually.1 hnot).and_eventually
    (hev.and (hlev.eventually (ge_mem_nhds (lt_add_one (lev d.periods))))))
  choose hN hrest using fun s => hψp s
  simp only [not_forall, not_exists] at hN
  choose hd zs hzlev hzbad using hN
  choose q hq using fun s => Quot.exists_rep (zs s)
  have hψt := hψ.tendsto_atTop
  have hq' : ∀ s, b.constr ℤ (x (ψ s)) ((d.movedData (S (ψ s)) (hd s)).fieldClass m₀
      (q s).1.1) ≤ k := fun s => by
    rw [← relClass_mk, hq s]
    exact hzlev s
  obtain ⟨s, i, hu, hf, hconj⟩ := d.exists_isConjugate_persisting hE m₀ (k := k) (S := S ∘ ψ)
    (fun ε hε => hψt.eventually (hw ε hε)) (fun ε hε => hψt.eventually (hη ε hε))
    ((hx.comp hψt).congr fun s => ((hrest s).1.1).symm) h𝓛 (fun s => (hrest s).1.2.1)
    (c := k + (lev d.periods + 1)) (w := fun s => (q s).1.1) (kk := fun s => (q s).1.2)
    (fun s => (q s).2.1) (fun s => (q s).2.2) (fun s => by
      refine ((d.movedData (S (ψ s)) (hd s)).sum_periods_mul_degree_le m₀ (q s).1.1).trans
        (add_le_add ?_ ?_)
      · show b.constr ℤ (S (ψ s)).periods _ ≤ k
        rw [(hrest s).1.1]
        exact hq' s
      · show lev (S (ψ s)).periods ≤ _
        rw [(hrest s).1.1]
        exact (hrest s).2)
    (fun s => by
      show b.constr ℤ (S (ψ s)).periods _ ≤ k
      rw [(hrest s).1.1]
      exact hq' s)
    hp (u' := fun i s => u' i (ψ s)) (g := fun i s => g i (ψ s))
    (fun i => hψt.eventually (hg i)) (fun i => (hg₂ i).comp hψt) (fun i => (hg₄ i).comp hψt)
  exact hzbad s i hu hf (((endZero_mk_eq_iff (q s) ⟨(u' i (ψ s), g i (ψ s)), hu, hf⟩).2
    hconj).symm.trans (hq s))

/-- **The zeros below a level persist** to the nearby classes, with their directions and signs, and
nothing else appears below the level. -/
theorem eventually_exists_persisted (hE : P.numEnds ≠ 0) (m₀ : P.H) (k : ℝ) :
    ∀ᶠ x in 𝓝 d.periods, ∃ (d' : P.Data b)
      (g : {z : d.Zero // b.constr ℤ d.periods (d.relClass m₀ z) ≤ k + 1} →
        EndSolution d'.isFrame d'.endField d'.form d'.reference),
      d'.periods = x ∧ Function.Injective (fun z => (Quot.mk _ (g z) : d'.Zero)) ∧
        (∀ z : d'.Zero, b.constr ℤ x (d'.relClass m₀ z) ≤ k → ∃ i, Quot.mk _ (g i) = z) ∧
        ∀ i, (∃ p, Quot.mk _ p = i.1 ∧ direction d'.isFrame (g i).1.1 =
            direction d.isFrame p.1.1) ∧
          d'.chosenSign (Quot.mk _ (g i)) = d.chosenSign i.1 := by
  classical
  by_contra hcon
  obtain ⟨x, hx, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  obtain ⟨S, 𝓛, B, h𝓛, hw, hη, hev⟩ := d.exists_regularShifts hE hx
  have : Finite {z : d.Zero // b.constr ℤ d.periods (d.relClass m₀ z) ≤ k + 1} :=
    (d.finite_relClass_le m₀ (k + 1)).to_subtype
  choose p hp using fun i : {z : d.Zero //
    b.constr ℤ d.periods (d.relClass m₀ z) ≤ k + 1} => d.exists_representative i.1
  choose u' g hg hg₂ hg₄ using fun i =>
    d.toPreData.exists_persisted_monopoles hE hw hη (p i).2.1 (hp i).2.1 (p i).2.2 (hp i).2.2 _
      (d.exists_injective_adapted (hp i).2).choose_spec
  set Q := (exists_outwardField_bound_le d.isFrame (-1)).choose
  have hne : ∀ i j, i ≠ j → ∀ᶠ s in atTop,
      ¬ IsConjugate (S s).isFrame (u' i s, g i s) (u' j s, g j s) := fun i j hij =>
    d.eventually_not_isConjugate hE hw (p i).2.1 (p j).2.1 (hp i).2.1 (hp j).2.1
      (p i).2.2 (hp i).2.2 (p j).2.2 (hp j).2.2
      (fun h => hij (Subtype.ext ((hp i).1.symm.trans
        (((endZero_mk_eq_iff (p i) (p j)).2 h).trans (hp j).1))))
      ((hg i).mono fun s hs => hs.2.1) ((hg j).mono fun s hs => hs.2.1)
      ((hg i).mono fun s hs => hs.2.2.1) ((hg j).mono fun s hs => hs.2.2.1)
      ((hev.and (hg i)).mono fun s hs y =>
        d.norm_fst_le_of_isControlled hs.1.2.1 hs.2.1 hs.2.2.2.1 y)
      (hg₂ i) (hg₂ j)
  have hsurj := d.eventually_forall_exists_mk_eq hE m₀ k hw hη hx h𝓛 hev hp hg hg₂ hg₄
  -- so the body holds at some stage
  have hne' : ∀ᶠ s in atTop, ∀ i j, i ≠ j →
      ¬ IsConjugate (S s).isFrame (u' i s, g i s) (u' j s, g j s) :=
    eventually_all.2 fun i => eventually_all.2 fun j => if h : i = j then
      Eventually.of_forall fun _ h' => absurd h h' else (hne i j h).mono fun _ hs _ => hs
  have hsign : ∀ᶠ s in atTop, ∀ i, ((S s).preData hE).pieceSign Q (u' i s) (g i s) =
      d.toPreData.pieceSign Q (p i).1.1 (p i).1.2 :=
    eventually_all.2 fun i => d.eventually_pieceSign_eq hE Q hw (hp i).2 (hg i) (hg₄ i)
  have hall := ((hev.and (eventually_all.2 hg)).and hne').and (hsign.and hsurj)
  obtain ⟨s, ⟨⟨⟨hsp, -, hd⟩, hgs⟩, hns⟩, hss, hsj⟩ := hall.exists
  let d' := d.movedData (S s) hd
  let q : {z : d.Zero // b.constr ℤ d.periods (d.relClass m₀ z) ≤ k + 1} →
      EndSolution d'.isFrame d'.endField d'.form d'.reference := fun i =>
    ⟨(u' i s, g i s), (hgs i).1, (hgs i).2.2.1⟩
  refine hbad s ⟨d', q, hsp, fun i j hij => ?_, fun z hz => ?_,
    fun i => ⟨⟨p i, (hp i).1, (hgs i).2.1⟩, ?_⟩⟩
  · by_contra h
    exact hns i j h ((endZero_mk_eq_iff (q i) (q j)).1 hij)
  · obtain ⟨i, _, _, hi⟩ := hsj hd z hz
    exact ⟨i, hi⟩
  · rw [← (hp i).1]
    show d'.zeroSign Q (Quot.mk _ (q i)) = d.zeroSign Q (Quot.mk _ (p i))
    rw [zeroSign_mk d' Q (q i) (fun y hy => ?_) (hgs i).2.2.2,
      zeroSign_mk d Q (p i) (hp i).2.1 (hp i).2.2]
    · exact congrArg (Units.val) (hss i)
    · show direction (S s).isFrame (u' i s) y = direction (S s).isFrame d.endField y
      rw [(hgs i).2.1, (S s).direction_eq]
      exact (hp i).2.1 y hy

end SeibergWitten.TorsionSide.TorusManifold.Data
