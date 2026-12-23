/-
A colouring is determined by the colours of the points of the surface.
-/
import Canon.Lemmas.SurfaceKnot.ColumnOver
import Canon.Lemmas.SurfaceKnot.GermTransport
import Canon.Lemmas.SurfaceKnot.ShortLeg
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Subpath

/-!
# Colours determine the colouring

Two colourings with the same colours of points are compared along a leg: at each of its points
they are compared on the legs that follow it that far, step aside to a point with uncovered
vertical and go straight up.  Near any point these comparisons all have the same outcome, and
next to the start of the leg the two colourings agree.

## Main definitions

* `SurfaceKnot.Family.Colouring.AgreeUp`, `SurfaceKnot.Family.Colouring.AgreeNear`: agreement
  beyond a stem.

## Main results

* `SurfaceKnot.Family.IsRegularAt.colouring_ext`: colourings with equal colours are equal.
-/

noncomputable section

open scoped RealInnerProductSpace
open Set Filter Topology unitInterval Quandles

namespace SurfaceKnot

/-- Paths in a convex set that misses a set are homotopic off it. -/
theorem homotopic_of_convex {S B : Set E4} (hB : Convex ℝ B) (hBS : ∀ z ∈ B, z ∉ S) {x y : E4}
    {P Q : Path x y} (hP : ∀ s, P s ∈ B) (hQ : ∀ s, Q s ∈ B) :
    (offPath P fun s => hBS _ (hP s)).Homotopic (offPath Q fun s => hBS _ (hQ s)) := by
  refine ⟨{
    toFun := fun z => ⟨(1 - (z.1 : ℝ)) • P z.2 + (z.1 : ℝ) • Q z.2,
      hBS _ (hB (hP _) (hQ _) (by linarith [z.1.2.2]) z.1.2.1 (by ring))⟩
    continuous_toFun := Continuous.subtype_mk (by fun_prop) _
    map_zero_left := fun s => Subtype.ext (by simp)
    map_one_left := fun s => Subtype.ext (by simp)
    prop' := fun r s hs => Subtype.ext ?_ }⟩
  show (1 - (r : ℝ)) • P s + (r : ℝ) • Q s = P s
  rcases hs with rfl | rfl <;> simp [← add_smul]

/-- A final piece above all of the surface may be cut off a leg. -/
theorem Leg.joined_trim {S : Set E4} {R : ℝ} {p y q : E4} {α : Path p y} {β : Path y q}
    (hα : IsLeg S R α.toContinuousMap) (h : IsLeg S R (α.trans β).toContinuousMap)
    (hβ : ∀ s, R < lastCoord (β s)) : Joined (⟨_, h⟩ : Leg S R) ⟨_, hα⟩ := by
  obtain ⟨hp, -, hαoff, hβoff⟩ := h.trans_parts
  let F : ∀ r : I, Path (β 0) (β r) := fun r => β.subpath 0 r
  have hF : Continuous ↿F :=
    β.subpath_continuous_family.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
  let α' : Path p (β 0) := α.cast rfl β.source
  have hleg : ∀ r, IsLeg S R (α'.trans (F r)).toContinuousMap := fun r =>
    IsLeg.of_parts hp (hβ r) hαoff fun s => hβoff _
  let f : C(I, I) := ⟨fun s => ⟨min (2 * (s : ℝ)) 1, le_min (by linarith [s.2.1]) zero_le_one,
    min_le_right _ _⟩, by fun_prop⟩
  obtain ⟨hf, hj⟩ := Leg.joined_reparam hα f (Subtype.ext (by simp [f]))
    (Subtype.ext (by norm_num [f])) fun s hs => Subtype.ext (by
      have h0 := congrArg Subtype.val hs
      simp only [f, ContinuousMap.coe_mk, Icc.coe_zero] at h0
      rcases min_choice (2 * (s : ℝ)) 1 with h1 | h1 <;> rw [h1] at h0
      · rw [Icc.coe_zero]; linarith
      · exact absurd h0 one_ne_zero)
  refine (Joined.trans (y := (⟨_, hleg 0⟩ : Leg S R)) ?_ ?_).trans hj
  · exact (Leg.joined_of_family (fun r => α'.trans (F r))
      (Path.trans_continuous_family (fun _ => α') (α'.continuous.comp continuous_snd) F hF)
      hleg (γ := ⟨_, hleg 0⟩) (γ' := ⟨_, h⟩) (fun _ => rfl) fun s => by
        show α'.trans (F 1) s = α.trans β s
        simp only [Path.trans_apply]
        split_ifs
        · rfl
        · show β.subpath 0 1 _ = β _
          rw [Path.subpath_zero_one]
          rfl).symm
  · suffices hs : (⟨_, hleg 0⟩ : Leg S R) = ⟨_, hf⟩ by rw [hs]
    refine Subtype.ext (ContinuousMap.ext fun s => ?_)
    show α'.trans (F 0) s = α (f s)
    rw [Path.trans_apply]
    split_ifs with hs
    · exact congrArg α (Subtype.ext (min_eq_left (by linarith)).symm)
    · rw [show f s = 1 from Subtype.ext (min_eq_right (by linarith [not_le.1 hs])), α.target]
      show β.subpath 0 0 _ = y
      rw [Path.subpath_self]
      exact β.source

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} {e : Family A} {t R : ℝ}
  {X : Type*} [Quandle X]

namespace Colouring

/-- Two colourings agree on the leg that goes straight up from the end of a stem. -/
def AgreeUp (K K' : e.Colouring t R X) {p y : E4} (stem : Path p y) : Prop :=
  ∀ h : IsLeg (e.surface t) R (stem.trans (upPath R y)).toContinuousMap,
    K.toFun ⟨_, h⟩ = K'.toFun ⟨_, h⟩

/-- Two colourings agree behind a stem on all nearby uncovered verticals. -/
def AgreeNear (K K' : e.Colouring t R X) {p y : E4} (stem : Path p y) : Prop :=
  ∀ᶠ z in 𝓝 y, e.IsUncovered t R z → AgreeUp K K' (stem.trans (Path.segment y z))

variable {K K' : e.Colouring t R X}

/-- Agreement depends on the leg up to homotopy. -/
theorem agreeUp_iff_of_joined {p p' y y' : E4} {σ₁ : Path p y} {σ₂ : Path p' y'}
    (h₁ : IsLeg (e.surface t) R (σ₁.trans (upPath R y)).toContinuousMap)
    (h₂ : IsLeg (e.surface t) R (σ₂.trans (upPath R y')).toContinuousMap)
    (hj : Joined (⟨_, h₁⟩ : Leg (e.surface t) R) ⟨_, h₂⟩) :
    AgreeUp K K' σ₁ ↔ AgreeUp K K' σ₂ :=
  ⟨fun h _ => (K.joined _ _ hj).symm.trans ((h h₁).trans (K'.joined _ _ hj)),
    fun h _ => (K.joined _ _ hj).trans ((h h₂).trans (K'.joined _ _ hj).symm)⟩

/-- In a convex set off the surface only the ends of the last piece of a stem matter. -/
theorem agreeUp_assoc_iff {B : Set E4} (hB : Convex ℝ B) (hBS : ∀ z ∈ B, z ∉ e.surface t)
    {p x y z : E4} {stem : Path p x} (hp : p ∈ e.surface t)
    (hstem : ∀ s, s ≠ 0 → stem s ∉ e.surface t) (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
    (hup : e.IsUncovered t R z) :
    AgreeUp K K' ((stem.trans (Path.segment x y)).trans (Path.segment y z)) ↔
      AgreeUp K K' (stem.trans (Path.segment x z)) := by
  have hseg : ∀ {u v : E4}, u ∈ B → v ∈ B → ∀ s, Path.segment u v s ∈ B := fun hu hv s =>
    hB.segment_subset hu hv (Path.range_segment (E := E4) _ _ ▸ Set.mem_range_self s)
  have hA : ∀ s, Path.segment x y s ∉ e.surface t := fun s => hBS _ (hseg hx hy s)
  have hC : ∀ s, Path.segment y z s ∉ e.surface t := fun s => hBS _ (hseg hy hz s)
  have hD : ∀ s, Path.segment x z s ∉ e.surface t := fun s => hBS _ (hseg hx hz s)
  have hq : R < lastCoord (lift (proj z) (R + 1)) := by rw [lastCoord_lift]; linarith
  have hU : ∀ s, upPath R z s ∉ e.surface t := hup
  have hAC : ∀ s, (Path.segment x y).trans (Path.segment y z) s ∈ B := fun s => by
    rw [Path.trans_apply]
    split_ifs
    exacts [hseg hx hy _, hseg hy hz _]
  have hom : (offPath _ (trans_notMem hA (trans_notMem hC hU))).Homotopic
      (offPath _ (trans_notMem hD hU)) := by
    refine Path.Homotopic.Quotient.eq.1 ?_
    have h1 : Path.Homotopic.Quotient.mk (offPath _ (trans_notMem hA hC)) =
        Path.Homotopic.Quotient.mk (offPath _ hD) :=
      Path.Homotopic.Quotient.eq.2 (homotopic_of_convex hB hBS hAC (hseg hx hz))
    rw [offPath_trans _ _ hA (trans_notMem hC hU), offPath_trans _ _ hC hU,
      offPath_trans _ _ hD hU, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, ← h1,
      offPath_trans _ _ hA hC, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc]
  refine agreeUp_iff_of_joined
    (IsLeg.of_parts hp hq (fun s hs => trans_notMem_of_ne_zero
      (fun _ hs => trans_notMem_of_ne_zero hstem hA hs) hC hs) hU)
    (IsLeg.of_parts hp hq (fun s hs => trans_notMem_of_ne_zero hstem hD hs) hU) ?_
  refine (Leg.joined_trans_assoc _ (IsLeg.of_parts hp hq
      (fun _ hs => trans_notMem_of_ne_zero hstem hA hs) (trans_notMem hC hU))).trans ?_
  refine (Leg.joined_trans_assoc _ (IsLeg.of_parts hp hq hstem
      (trans_notMem hA (trans_notMem hC hU)))).trans ?_
  exact (Leg.joined_trans_of_homotopic stem hp hq hstem _ _ hom).trans
    (Leg.joined_trans_assoc (IsLeg.of_parts hp hq
      (fun _ hs => trans_notMem_of_ne_zero hstem hD hs) hU) _).symm

end Colouring

open Colouring

variable [CompactSpace M] [T2Space M] [Nonempty X] {K K' : e.Colouring t R X}
  (h : e.IsRegularAt t) (hR : ∀ d, e.level t d ≤ R) (hfin : {b | ¬ e.IsImmersedAt t b}.Finite)
  (hsame : ∀ a, K.colour a = K'.colour a)

omit [T2Space M] in
include hR hsame in
/-- Behind a stem to a column the comparison is that of the climbs on the negative sides. -/
theorem Column.IsSmall.eventually_agreeUp_iff {ι : Type*} [Fintype ι] {C : e.Column t ι}
    {δ ρ β h₀ : ℝ} (hS : C.IsSmall δ ρ) (htop : C.top = R + 1) (hβ : 0 < β)
    (hβρ : ∀ i, β * ‖C.dir i‖ < ρ) (hgap : ∀ i, h₀ + δ < C.height₀ i) (hb : C.bottom < h₀)
    (hh : h₀ < R + 1) (hY : lift C.base h₀ ∉ e.surface t) (l : List ι)
    (hl : l.Pairwise fun i k => C.height₀ i < C.height₀ k) (hall : ∀ i, i ∈ l) {p : E4}
    {stem : Path p (lift C.base h₀)} (hp : p ∈ e.surface t)
    (hstem : ∀ s, s ≠ 0 → stem s ∉ e.surface t) :
    ∃ hleg : IsLeg (e.surface t) R ((stem.trans (Path.segment (lift C.base h₀) (lift C.base h₀))
        ).trans (hS.climb htop (fun i => (hgap i).le) β fun _ => false)).toContinuousMap,
      ∀ᶠ z in 𝓝 (lift C.base h₀), e.IsUncovered t R z →
        (AgreeUp K K' (stem.trans (Path.segment (lift C.base h₀) z)) ↔
          K.toFun ⟨_, hleg⟩ = K'.toFun ⟨_, hleg⟩) := by
  have hstem' : ∀ s, s ≠ 0 →
      stem.trans (Path.segment (lift C.base h₀) (lift C.base h₀)) s ∉ e.surface t :=
    fun s hs => trans_notMem_of_ne_zero hstem (fun _ => by simpa using hY) hs
  refine ⟨hS.isLeg_climb htop hR hβ hβρ _ hb.le hh.le hp hstem' _, ?_⟩
  filter_upwards [hS.eventually_colour_upPath htop hR hβ hβρ hp hstem K hgap hb hh hY,
    hS.eventually_colour_upPath htop hR hβ hβρ hp hstem K' hgap hb hh hY] with z hz hz' hup
  obtain ⟨hleg, hK⟩ := hz hup
  obtain ⟨_, hK'⟩ := hz' hup
  rw [hS.colour_climb htop hR hβ hβρ _ hb.le hh.le hp hstem' K _ l hl
    fun k hk => absurd (hall k) hk] at hK
  rw [hS.colour_climb htop hR hβ hβρ _ hb.le hh.le hp hstem' K' _ l hl
    fun k hk => absurd (hall k) hk] at hK'
  simp only [← hsame] at hK'
  refine ⟨fun hag => ?_, fun heq _ => hK.trans ((congrArg _ heq).trans hK'.symm)⟩
  exact (Equiv.injective _) (hK.symm.trans ((hag hleg).trans hK'))

include h hR hfin hsame in
/-- **Near any point off the surface all comparisons agree.** -/
theorem IsRegularAt.exists_agreeUp_iff {y : E4} (hy : y ∉ e.surface t) {p : E4} {stem : Path p y}
    (hp : p ∈ e.surface t) (hstem : ∀ s, s ≠ 0 → stem s ∉ e.surface t) :
    ∃ P : Prop, ∀ᶠ z in 𝓝 y, e.IsUncovered t R z →
      (AgreeUp K K' (stem.trans (Path.segment y z)) ↔ P) := by
  -- off the lines below the branch points
  have regular : ∀ {y : E4} (hy : y ∉ e.surface t),
      (⟨y, hy⟩ : ↥(e.surface t)ᶜ) ∉ e.belowBranch t → ∀ {p : E4} {stem : Path p y},
        p ∈ e.surface t → (∀ s, s ≠ 0 → stem s ∉ e.surface t) →
        ∃ P : Prop, ∀ᶠ z in 𝓝 y, e.IsUncovered t R z →
          (AgreeUp K K' (stem.trans (Path.segment y z)) ↔ P) := by
    intro y hy hyb p stem hp hstem
    rcases lt_or_ge R (lastCoord y) with hhigh | hlow
    · refine ⟨AgreeUp K K' (stem.trans (Path.segment y y)), ?_⟩
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
        ((lastCoord.continuous.tendsto y).eventually_const_lt hhigh)
      refine Metric.eventually_nhds_iff.2 ⟨r, hr, fun z hz _ => ?_⟩
      let m : I → E4 := fun u => (1 - (u : ℝ)) • z + (u : ℝ) • y
      have hm : ∀ u, R < lastCoord (m u) := fun u => hball
        (convex_ball y r (Metric.mem_ball.2 hz) (Metric.mem_ball_self hr) (by linarith [u.2.2])
          u.2.1 (by ring))
      have hoff : ∀ w, R < lastCoord w → w ∉ e.surface t := fun w hw ⟨d, hd⟩ => by
        have := hR d
        rw [Family.level, hd] at this
        linarith
      let P : ∀ u : I, Path p (lift (proj (m u)) (R + 1)) := fun u =>
        (stem.trans (Path.segment y (m u))).trans (upPath R (m u))
      have hleg : ∀ u, IsLeg (e.surface t) R (P u).toContinuousMap := fun u =>
        IsLeg.of_parts hp (by rw [lastCoord_lift]; linarith)
          (fun s hs => trans_notMem_of_ne_zero hstem (fun s' => hoff _ (by
            rw [Path.segment_apply, AffineMap.lineMap_apply_module]
            simp only [map_add, map_smul, smul_eq_mul]
            exact (convex_Ioi R) (mem_Ioi.2 hhigh) (mem_Ioi.2 (hm u)) (by linarith [s'.2.2])
              s'.2.1 (by ring))) hs)
          (isUncovered_of_high hR (hm u))
      have h0 : m 0 = z := by simp [m]
      have h1 : m 1 = y := by simp [m]
      have hj : Joined (⟨_, hleg 0⟩ : Leg (e.surface t) R) ⟨_, hleg 1⟩ :=
        Leg.joined_of_family (fun u => P u)
          (Path.trans_continuous_family _ (Path.trans_continuous_family (fun _ => stem)
            (stem.continuous.comp continuous_snd) (fun u => Path.segment y (m u)) (by
              show Continuous fun q : I × I => Path.segment y (m q.1) q.2
              simp only [Path.segment_apply, AffineMap.lineMap_apply_module, m]
              fun_prop)) (fun u => upPath R (m u)) (by
              show Continuous fun q : I × I => upPath R (m q.1) q.2
              simp only [upPath_apply, m]
              fun_prop))
          hleg (fun _ => rfl) fun _ => rfl
      have := agreeUp_iff_of_joined (K := K) (K' := K') _ _ hj
      rwa [h0, h1] at this
    · have hfree : ∀ d, e.shadow t d = proj y → e.level t d ≠ lastCoord y := fun d hd hl =>
        hy ⟨d, eq_of_proj_lastCoord hd hl⟩
      obtain ⟨b, hb, hby⟩ := ((eventually_gap (h.fibre_finite (proj y)) (e.level t)
        (lastCoord y)).2.and eventually_mem_nhdsWithin).exists
      have hby' : b < lastCoord y := hby
      obtain ⟨S, _, C, δ, ρ, β, hS, htop, hβ, hβρ, hbase, hbot, hgap, l, hl, hall⟩ :=
        h.exists_column_over hR hby'.le
          (fun d hd hI => by
            rcases hI.2.eq_or_lt with heq | hlt
            exacts [hfree d hd heq, (hb d hd hlt).not_ge hI.1])
          fun d hd hlt => by
            by_contra hn
            exact hyb ⟨d, hn, hd.symm, hlt⟩
      have hY : y = lift C.base (lastCoord y) := by rw [hbase, lift_proj_lastCoord]
      obtain ⟨_, hev⟩ := hS.eventually_agreeUp_iff hR hsame htop hβ hβρ hgap (hbot ▸ hby')
        (by linarith) (hY ▸ hy) l hl hall hp (stem := stem.cast rfl hY.symm)
        (fun s hs => hstem s hs)
      have hcast : ∀ y' (hY : y = y') (P : Prop), (∀ᶠ z in 𝓝 y', e.IsUncovered t R z →
          (AgreeUp K K' ((stem.cast rfl hY.symm).trans (Path.segment y' z)) ↔ P)) →
          ∀ᶠ z in 𝓝 y, e.IsUncovered t R z →
            (AgreeUp K K' (stem.trans (Path.segment y z)) ↔ P) := by
        rintro _ rfl P hP
        exact hP
      exact ⟨_, hcast _ hY _ hev⟩
  by_cases hyb : (⟨y, hy⟩ : ↥(e.surface t)ᶜ) ∈ e.belowBranch t
  swap
  · exact regular hy hyb hp hstem
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    ((e.isClosed_surface (t := t)).isOpen_compl.mem_nhds hy)
  obtain ⟨W, hWN, hWo, hyW, hsc, -⟩ := exists_nhds_belowBranch hfin hyb
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds y hr))
  set T := W \ e.belowBranch t
  have hTc : IsPreconnected T :=
    isPreconnected_iff_preconnectedSpace.2 inferInstance
  let Q : Prop → ↥(e.surface t)ᶜ → Prop := fun P w => ∀ᶠ z in 𝓝 w.1, e.IsUncovered t R z →
    (AgreeUp K K' (stem.trans (Path.segment y z)) ↔ P)
  have hQo : ∀ P, IsOpen {w | Q P w} := fun P =>
    isOpen_setOfPred_eventually_nhds.preimage continuous_subtype_val
  have hcover : T ⊆ {w | Q True w} ∪ {w | Q False w} := by
    rintro w ⟨hwW, hwb⟩
    have hwB : w.1 ∈ Metric.ball y r := hWN hwW
    obtain ⟨P, hP⟩ := regular w.2 hwb (stem := stem.trans (Path.segment y w.1)) hp fun s hs =>
      trans_notMem_of_ne_zero hstem (fun s' => hball
        ((convex_ball y r).segment_subset (Metric.mem_ball_self hr) hwB
          (Path.range_segment y w.1 ▸ ⟨s', rfl⟩))) hs
    have hw' : Q P w := by
      filter_upwards [hP, Metric.isOpen_ball.mem_nhds hwB] with z hz hzB hup
      rw [← hz hup]
      exact (agreeUp_assoc_iff (convex_ball y r) (fun v hv => hball hv) hp hstem
        (Metric.mem_ball_self hr) hwB hzB hup).symm
    by_cases hPt : P
    · exact Or.inl (hw'.mono fun z hz hup => (hz hup).trans (iff_true_intro hPt))
    · exact Or.inr (hw'.mono fun z hz hup => (hz hup).trans (iff_false_intro hPt))
  have hdisj : Disjoint {w | Q True w} {w | Q False w} := by
    refine Set.disjoint_left.2 fun w h1 h2 => ?_
    obtain ⟨z, hz, -, hup⟩ := h.exists_isUncovered hR hfin w.2 (h1.and h2)
    exact (hz.2 hup).1 ((hz.1 hup).2 trivial)
  obtain ⟨O, hO, hOW⟩ := mem_nhds_subtype _ (⟨y, hy⟩ : ↥(e.surface t)ᶜ) W |>.1
    (hWo.mem_nhds hyW)
  have hconcl : ∀ P, T ⊆ {w | Q P w} → ∀ᶠ z in 𝓝 y, e.IsUncovered t R z →
      (AgreeUp K K' (stem.trans (Path.segment y z)) ↔ P) := by
    intro P hP
    filter_upwards [hO, Metric.ball_mem_nhds y hr] with z hzO hzB hup
    exact (hP ⟨hOW (show (⟨z, hball hzB⟩ : ↥(e.surface t)ᶜ).1 ∈ O from hzO),
      hup.notMem_belowBranch (y := ⟨z, hball hzB⟩) hR⟩).self_of_nhds hup
  rcases hTc.subset_or_subset (hQo True) (hQo False) hdisj hcover with hT | hT
  exacts [⟨True, hconcl True hT⟩, ⟨False, hconcl False hT⟩]

include h hR hfin hsame in
/-- **The agreement does not change along a leg.** -/
theorem IsRegularAt.agreeNear_subpath {p q : E4} (g : Path p q) (hp : p ∈ e.surface t)
    (hg : ∀ s, s ≠ 0 → g s ∉ e.surface t) {s₁ s₂ : I} (h₁ : s₁ ≠ 0) (h₂ : s₂ ≠ 0) :
    AgreeNear K K' (g.subpath 0 s₁) ↔ AgreeNear K K' (g.subpath 0 s₂) := by
  have hsub : ∀ c : I, c ≠ 0 → ∀ s, s ≠ 0 → g.subpath 0 c s ∉ e.surface t := fun c hc s hs => by
    refine hg _ fun h0 => ?_
    have h' : (1 - (s : ℝ)) * ((0 : I) : ℝ) + (s : ℝ) * (c : ℝ) = 0 := congrArg Subtype.val h0
    rw [Icc.coe_zero, mul_zero, zero_add, mul_eq_zero] at h'
    rcases h' with h' | h'
    exacts [hs (Subtype.ext h'), hc (Subtype.ext h')]
  have hp0 : g 0 ∈ e.surface t := g.source.symm ▸ hp
  have hlc : IsLocallyConstant fun c : {c : I // c ≠ 0} => AgreeNear K K' (g.subpath 0 c.1) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun c₀ => ?_
    obtain ⟨P, hP⟩ := h.exists_agreeUp_iff hR hfin hsame (hg _ c₀.2) hp0 (hsub _ c₀.2)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
      (hP.and ((e.isClosed_surface (t := t)).isOpen_compl.mem_nhds (hg _ c₀.2)))
    obtain ⟨η, hη, hgη⟩ := Metric.continuousAt_iff.1
      ((g.continuous.continuousAt : ContinuousAt g c₀.1)) r hr
    have key : ∀ c : {c : I // c ≠ 0}, dist c.1 c₀.1 < η →
        (AgreeNear K K' (g.subpath 0 c.1) ↔ P) := by
      intro c hc
      let m : I → I := fun u => Icc.convexComb c.1 c₀.1 u
      have hm : ∀ u, dist (m u) c₀.1 < η := fun u => by
        rw [Subtype.dist_eq, Real.dist_eq] at hc ⊢
        have hval : ((m u : I) : ℝ) - c₀.1 = (1 - (u : ℝ)) * ((c.1 : ℝ) - c₀.1) := by
          simp only [m, Icc.coe_convexComb]; ring
        rw [hval, abs_mul, abs_of_nonneg (by linarith [u.2.2])]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (by linarith [u.2.1])) hc
      have hm0 : ∀ u, m u ≠ 0 := fun u hu => by
        have h' : (1 - (u : ℝ)) * (c.1 : ℝ) + (u : ℝ) * (c₀.1 : ℝ) = 0 := congrArg Subtype.val hu
        have hpc : 0 < (c.1 : ℝ) := lt_of_le_of_ne c.1.2.1 fun h => c.2 (Subtype.ext h.symm)
        have hpc₀ : 0 < (c₀.1 : ℝ) := lt_of_le_of_ne c₀.1.2.1 fun h => c₀.2 (Subtype.ext h.symm)
        have := (convex_Ioi (0 : ℝ)) hpc hpc₀ (sub_nonneg.2 u.2.2) u.2.1 (by ring)
        simp only [smul_eq_mul, mem_Ioi] at this
        linarith
      have hiff : ∀ z, dist z (g c₀.1) < r → e.IsUncovered t R z →
          (AgreeUp K K' ((g.subpath 0 c.1).trans (Path.segment (g c.1) z)) ↔ P) := by
        intro z hz hup
        rw [← (hball hz).1 hup]
        let P' : ∀ u : I, Path (g 0) (lift (proj z) (R + 1)) := fun u =>
          ((g.subpath 0 (m u)).trans (Path.segment (g (m u)) z)).trans (upPath R z)
        have hleg : ∀ u, IsLeg (e.surface t) R (P' u).toContinuousMap := fun u =>
          IsLeg.of_parts hp0 (by rw [lastCoord_lift]; linarith)
            (fun s hs => trans_notMem_of_ne_zero (hsub _ (hm0 u)) (fun s' => (hball
              ((convex_ball (g c₀.1) r).segment_subset (hgη (hm u)) hz
                (Path.range_segment _ z ▸ ⟨s', rfl⟩))).2) hs) hup
        have hmc : Continuous m := Icc.continuous_convexComb _ _
        have hj : Joined (⟨_, hleg 0⟩ : Leg (e.surface t) R) ⟨_, hleg 1⟩ :=
          Leg.joined_of_family (fun u => P' u)
            (Path.trans_continuous_family _ (Path.trans_continuous_family
              (fun u => g.subpath 0 (m u)) (g.subpath_continuous_family.comp
                (continuous_const.prodMk ((hmc.comp continuous_fst).prodMk continuous_snd)))
              (fun u => Path.segment (g (m u)) z) (by
                show Continuous fun q : I × I => Path.segment (g (m q.1)) z q.2
                simp only [Path.segment_apply, AffineMap.lineMap_apply_module]
                fun_prop)) (fun _ => upPath R z) ((upPath R z).continuous.comp continuous_snd))
            hleg (fun _ => rfl) fun _ => rfl
        have hjj := agreeUp_iff_of_joined (K := K) (K' := K') _ _ hj
        rwa [show m 0 = c.1 from Icc.convexComb_zero _ _,
          show m 1 = c₀.1 from Icc.convexComb_one _ _] at hjj
      have hN : Metric.ball (g c₀.1) r ∈ 𝓝 (g c.1) := Metric.isOpen_ball.mem_nhds (hgη hc)
      refine ⟨fun hn => ?_, fun hPt => ?_⟩
      · obtain ⟨z, ⟨hz1, hz2⟩, -, hup⟩ :=
          h.exists_isUncovered hR hfin (hg _ c.2) (hn.and hN)
        exact (hiff z hz2 hup).1 (hz1 hup)
      · exact mem_of_superset hN fun z hz hup => (hiff z hz hup).2 hPt
    refine Metric.eventually_nhds_iff.2 ⟨η, hη, fun c hc => propext ?_⟩
    exact (key c hc).trans (key c₀ (by rwa [dist_self])).symm
  have hne : ∀ u, Icc.convexComb s₁ s₂ u ≠ 0 := fun u hu => by
    have h' : (1 - (u : ℝ)) * (s₁ : ℝ) + (u : ℝ) * (s₂ : ℝ) = 0 := congrArg Subtype.val hu
    have hp₁ : 0 < (s₁ : ℝ) := lt_of_le_of_ne s₁.2.1 fun h => h₁ (Subtype.ext h.symm)
    have hp₂ : 0 < (s₂ : ℝ) := lt_of_le_of_ne s₂.2.1 fun h => h₂ (Subtype.ext h.symm)
    have := (convex_Ioi (0 : ℝ)) hp₁ hp₂ (sub_nonneg.2 u.2.2) u.2.1 (by ring)
    simp only [smul_eq_mul, mem_Ioi] at this
    linarith
  have hconst := (hlc.comp_continuous (f := fun u : I =>
    (⟨Icc.convexComb s₁ s₂ u, hne u⟩ : {c : I // c ≠ 0}))
    ((Icc.continuous_convexComb _ _).subtype_mk _)).apply_eq_of_preconnectedSpace 0 1
  simp only [Function.comp_apply] at hconst
  rw [show Icc.convexComb s₁ s₂ 0 = s₁ from Icc.convexComb_zero _ _,
    show Icc.convexComb s₁ s₂ 1 = s₂ from Icc.convexComb_one _ _] at hconst
  exact iff_of_eq hconst

omit [T2Space M] [CompactSpace M] [Nonempty X] in
/-- Stems in a short domain with one end give the same agreement. -/
theorem IsShortDomain.agreeNear_iff {a : M} {W : Set E4} (hW : e.IsShortDomain t a W)
    {p p' y y' : E4} {σ₁ : Path p y} {σ₂ : Path p' y'} (hy : y = y')
    (hp : p ∈ e.surface t) (hp' : p' ∈ e.surface t)
    (h₁ : ∀ s, s ≠ 0 → σ₁ s ∉ e.surface t) (h₂ : ∀ s, s ≠ 0 → σ₂ s ∉ e.surface t)
    (hW₁ : ∀ s, σ₁ s ∈ W) (hW₂ : ∀ s, σ₂ s ∈ W) (hys : y ∈ (e.surface t)ᶜ)
    (hclosed : IsClosed (e.surface t)) :
    AgreeNear K K' σ₁ ↔ AgreeNear K K' σ₂ := by
  subst hy
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (Filter.inter_mem (hW.isOpen.mem_nhds (show y ∈ W from σ₁.target ▸ hW₁ 1))
      (hclosed.isOpen_compl.mem_nhds hys))
  refine eventually_congr (Metric.eventually_nhds_iff.2 ⟨r, hr, fun z hz => ?_⟩)
  refine imp_congr_right fun hup => ?_
  have hseg : ∀ s, Path.segment y z s ∈ W ∧ Path.segment y z s ∈ (e.surface t)ᶜ := fun s =>
    hball ((convex_ball y r).segment_subset (Metric.mem_ball_self hr) hz
      (Path.range_segment y z ▸ ⟨s, rfl⟩))
  have hstems : ∀ {p : E4} (st : Path p y), (∀ s, st s ∈ W) →
      ∀ s, st.trans (Path.segment y z) s ∈ W := fun st hst s => by
    rw [Path.trans_apply]
    split_ifs
    exacts [hst _, (hseg _).1]
  have hq : R < lastCoord (lift (proj z) (R + 1)) := by rw [lastCoord_lift]; linarith
  exact agreeUp_iff_of_joined
    (IsLeg.of_parts hp hq (fun s hs => trans_notMem_of_ne_zero h₁ (fun s => (hseg s).2) hs) hup)
    (IsLeg.of_parts hp' hq (fun s hs => trans_notMem_of_ne_zero h₂ (fun s => (hseg s).2) hs) hup)
    (hW.joined _ _ _ _ _ (hstems σ₁ hW₁) (hstems σ₂ hW₂))

include h hR hfin hsame in
/-- **Colours determine the colouring.** -/
theorem IsRegularAt.colouring_ext : K = K' := by
  refine Colouring.ext (funext fun γ => ?_)
  let g : Path (γ.1 0) (γ.1 1) := ⟨γ.1, rfl, rfl⟩
  obtain ⟨a, ha⟩ := γ.2.1
  obtain ⟨W, -, hW⟩ := e.exists_isShortDomain (t := t) a (N := univ) univ_mem
  obtain ⟨s₀, hs₀, hs₀W⟩ := exists_ne_zero_forall_le
    ((γ.1.continuous.tendsto 0).eventually (hW.isOpen.mem_nhds (ha ▸ hW.mem)))
  -- a short vertical start
  have hla : e.level t a < R + 1 := by linarith [hR a]
  have hvW : ∀ᶠ h' in 𝓝[>] e.level t a, h' < R + 1 ∧ ∀ u ∈ Icc (e.level t a) h',
      lift (e.shadow t a) u ∈ W := by
    have hc : Continuous fun u : ℝ => lift (e.shadow t a) u := by fun_prop
    obtain ⟨η, hη, hW'⟩ := Metric.eventually_nhds_iff.1 ((hc.tendsto _).eventually
      (hW.isOpen.mem_nhds (show lift (e.shadow t a) (e.level t a) ∈ W from
        (lift_proj_lastCoord (e.toFun t a)).symm ▸ hW.mem)))
    filter_upwards [(eventually_lt_nhds hla).filter_mono nhdsWithin_le_nhds,
      Ioo_mem_nhdsGT (lt_add_of_pos_right _ hη)] with h' h1 h2
    refine ⟨h1, fun u hu => hW' ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
    linarith [hu.2, h2.2]
  obtain ⟨h₀, ⟨hhR, hhW⟩, hgap₀, hah⟩ := (hvW.and ((eventually_gap (h.fibre_finite (e.shadow t a))
    (e.level t) (e.level t a)).1.and eventually_mem_nhdsWithin)).exists
  have hah' : e.level t a < h₀ := hah
  set b := (e.level t a + h₀) / 2 with hbdef
  have hab : e.level t a < b ∧ b < h₀ := ⟨by linarith, by linarith⟩
  have hfree : ∀ d, e.shadow t d = e.shadow t a → e.level t d ∉ Ioc (e.level t a) h₀ :=
    fun d hd hI => (hgap₀ d hd hI.1).not_ge hI.2
  obtain ⟨S, _, C, δ, ρ, β, hS, htop, hβ, hβρ, hbase, hbot, hgap, l, hl, hall⟩ :=
    h.exists_column_over hR hab.2.le
      (fun d hd hI => hfree d hd ⟨hab.1.trans_le hI.1, hI.2⟩)
      (fun d hd hlt => by
        by_contra hn
        obtain rfl : a = d := h.branch_alone d a hn hd.symm
        exact hah'.not_gt hlt)
  set y₀ := lift C.base h₀ with hy₀
  have hI : ∀ s : I, (1 - (s : ℝ)) * e.level t a + (s : ℝ) * h₀ ∈ Icc (e.level t a) h₀ := fun s =>
    convex_Icc _ _ ⟨le_rfl, hah'.le⟩ ⟨hah'.le, le_rfl⟩ (by linarith [s.2.2]) s.2.1 (by ring)
  let v : Path (e.toFun t a) y₀ :=
    { toFun := fun s => lift C.base ((1 - (s : ℝ)) * e.level t a + (s : ℝ) * h₀)
      continuous_toFun := by fun_prop
      source' := by
        rw [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, hbase]
        exact lift_proj_lastCoord _
      target' := by simp [hy₀] }
  have hoff : ∀ u ∈ Ioc (e.level t a) h₀, lift C.base u ∉ e.surface t := by
    rintro u hu ⟨d, hd⟩
    refine hfree d (by rw [Family.shadow, hd, proj_lift, hbase]) ?_
    rw [show e.level t d = u by rw [Family.level, hd, lastCoord_lift]]
    exact hu
  have hv : ∀ s, s ≠ 0 → v s ∉ e.surface t := fun s hs => hoff _ ⟨by
    have hs' : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h => hs (Subtype.ext h.symm)
    nlinarith, (hI s).2⟩
  have hvW' : ∀ s, v s ∈ W := fun s => by
    show lift C.base _ ∈ W
    rw [hbase]
    exact hhW _ (hI s)
  have hy₀S : y₀ ∉ e.surface t := hoff _ ⟨hah', le_rfl⟩
  have ha0 : e.toFun t a ∈ e.surface t := ⟨a, rfl⟩
  have hfoot : C.IsFoot a := ⟨hbase.symm, Or.inl ⟨by rw [hbot]; exact hab.1, fun u hu => by
    rw [← hbase]; exact hoff u ⟨hu.1, (hbot ▸ hu.2).trans hab.2.le⟩⟩⟩
  have hlow : ∀ i, e.level t a < C.height₀ i := fun i =>
    hah'.trans (by linarith [hgap i, hS.separated.1])
  -- the agreement at the short vertical start
  have hstart : AgreeNear K K' v := by
    obtain ⟨hleg, hev⟩ := hS.eventually_agreeUp_iff hR hsame htop hβ hβρ hgap (hbot ▸ hab.2) hhR
      hy₀S l hl hall ha0 hv
    refine hev.mono fun z hz hup => (hz hup).2 ?_
    have hcol : ∀ L : e.Colouring t R X, L.toFun ⟨_, hleg⟩ = L.colour a := fun L => by
      rw [Colouring.colour_eq (hS.hasColour_foot htop hR hβ hβρ L hfoot)]
      let hts : Path (e.level t a) (R + 1) := ((Path.segment (e.level t a) h₀).trans
        (Path.segment h₀ h₀)).trans (Path.segment h₀ (R + 1))
      obtain ⟨h', _, hjn⟩ := hS.joined_shift htop hR hfoot
        (lam := C.footShift β (fun _ => false) a) (Column.abs_footShift_lt hS hβ hβρ _ _)
        (fun i hi => Column.footShift_ne_zero hβ _ hi) (fun i hi => if_neg hi)
        hts.toContinuousMap hts.source hts.target (fun s hs => by
          simp only [hts, Path.coe_toContinuousMap, Path.trans_apply, Path.segment_apply,
            AffineMap.lineMap_apply_ring]
          have hs' : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h => hs (Subtype.ext h.symm)
          have := s.2.2
          split_ifs <;> constructor <;> nlinarith)
      refine (congrArg L.toFun (Subtype.ext ?_)).trans (L.joined _ _ hjn)
      have hlam : (fun i => sideSign ((fun _ => false : S → Bool) i) * β) =
          C.footShift β (fun _ => false) a :=
        funext fun i => (if_pos (hlow i)).symm
      have hlo : ∀ u, u ≤ h₀ →
          C.shiftPoint δ (C.footShift β (fun _ => false) a) u = lift C.base u := fun u hu =>
        C.shiftPoint_eq_lift hS.separated.1 fun i hi => by linarith [hgap i, (abs_lt.1 hi).1]
      refine ContinuousMap.ext fun u => ?_
      show (_ : Path _ _) u = C.shiftPoint δ (C.footShift β (fun _ => false) a) (hts u)
      refine trans_eq_curve _ (fun s => trans_eq_curve _ (fun s' => ?_) (fun s' => ?_) s)
        (fun s => ?_) u
      · rw [Path.segment_apply, AffineMap.lineMap_apply_ring, hlo _ (hI s').2]
        rfl
      · simp [hlo h₀ le_rfl]
      · rw [Path.segment_apply, AffineMap.lineMap_apply_ring, ← hlam]
        rfl
    rw [hcol K, hcol K', hsame]
  -- along a short path to the leg
  have hs₀S : γ.1 s₀ ∉ e.surface t := γ.2.2.2 _ hs₀
  obtain ⟨κ, hκ⟩ := hW.isPathConnected.joinedIn y₀ ⟨by simpa using hvW' 1, hy₀S⟩ (γ.1 s₀)
    ⟨hs₀W _ le_rfl, hs₀S⟩
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hhalf : half ≠ 0 := fun h0 => by simpa [half] using congrArg Subtype.val h0
  set ω := v.trans κ with hω
  have hωoff : ∀ s, s ≠ 0 → ω s ∉ e.surface t :=
    fun s hs => trans_notMem_of_ne_zero hv (fun s => (hκ s).2) hs
  have hωW : ∀ s, ω s ∈ W := fun s => by
    rw [hω, Path.trans_apply]
    split_ifs
    exacts [hvW' _, (hκ _).1]
  have hsub : ∀ {p q : E4} (f : Path p q) (c : I), c ≠ 0 → (∀ s, s ≠ 0 → f s ∉ e.surface t) →
      ∀ s, s ≠ 0 → f.subpath 0 c s ∉ e.surface t := fun f c hc hf s hs => by
    refine hf _ fun h0 => ?_
    have h' : (1 - (s : ℝ)) * ((0 : I) : ℝ) + (s : ℝ) * (c : ℝ) = 0 := congrArg Subtype.val h0
    rw [Icc.coe_zero, mul_zero, zero_add, mul_eq_zero] at h'
    rcases h' with h' | h'
    exacts [hs (Subtype.ext h'), hc (Subtype.ext h')]
  have hω0 : ω 0 ∈ e.surface t := by rw [ω.source]; exact ha0
  have hωhalf : ω half = y₀ := by
    rw [hω, Path.trans_apply, dif_pos (le_refl (1 / 2 : ℝ))]
    exact (congrArg v (Subtype.ext (by simp [half]))).trans v.target
  have step₁ : AgreeNear K K' (ω.subpath 0 half) :=
    (hW.agreeNear_iff hωhalf hω0 ha0 (hsub _ _ hhalf hωoff) hv (fun s => hωW _) hvW'
      (hωoff _ hhalf) isClosed_surface).2 hstart
  have step₂ : AgreeNear K K' (ω.subpath 0 1) :=
    (h.agreeNear_subpath hR hfin hsame ω ha0 hωoff hhalf one_ne_zero).1 step₁
  have step₃ : AgreeNear K K' (g.subpath 0 s₀) :=
    (hW.agreeNear_iff ω.target hω0 γ.2.1 (hsub _ _ one_ne_zero hωoff)
      (hsub g _ hs₀ γ.2.2.2) (fun s => hωW _) (fun s => hs₀W _ (by
        show ((1 - (s : ℝ)) * ((0 : I) : ℝ) + (s : ℝ) * (s₀ : ℝ)) ≤ (s₀ : ℝ)
        rw [Icc.coe_zero, mul_zero, zero_add]
        exact mul_le_of_le_one_left s₀.2.1 s.2.2))
      (hωoff _ one_ne_zero) isClosed_surface).1 step₂
  have step₄ : AgreeNear K K' (g.subpath 0 1) :=
    (h.agreeNear_subpath hR hfin hsame g γ.2.1 γ.2.2.2 hs₀ one_ne_zero).1 step₃
  -- at the end
  have hhigh : R < lastCoord (γ.1 1) := γ.2.2.1
  have hfinal := step₄.self_of_nhds (isUncovered_of_high hR hhigh)
  set T := g.subpath 0 1 with hT
  have hTγ : T.toContinuousMap = γ.1 := ContinuousMap.ext fun s => by
    show g (Icc.convexComb 0 1 s) = _
    rw [Icc.convexComb_zero_one]
    rfl
  have hTleg : IsLeg (e.surface t) R T.toContinuousMap := by rw [hTγ]; exact γ.2
  have hhighup : ∀ s, R < lastCoord (upPath R (g 1) s) := fun s => by
    rw [upPath_apply, lastCoord_lift]
    exact (convex_Ioi R) (mem_Ioi.2 hhigh) (mem_Ioi.2 (lt_add_one R)) (by linarith [s.2.2]) s.2.1
      (by ring)
  have hsegy : ∀ s, Path.segment (g 1) (g 1) s = g 1 := fun s => by simp
  have h₁ : IsLeg (e.surface t) R (T.trans (Path.segment (g 1) (g 1))).toContinuousMap :=
    IsLeg.of_parts (p := g 0) γ.2.1 hhigh (hsub g 1 one_ne_zero γ.2.2.2)
      fun s => by rw [hsegy]; exact γ.2.2.2 _ one_ne_zero
  have h₂ : IsLeg (e.surface t) R
      ((T.trans (Path.segment (g 1) (g 1))).trans (upPath R (g 1))).toContinuousMap :=
    IsLeg.of_parts (p := g 0) γ.2.1 (by rw [lastCoord_lift]; linarith)
      (fun s hs => trans_notMem_of_ne_zero (hsub g 1 one_ne_zero γ.2.2.2)
        (fun s => by rw [hsegy]; exact γ.2.2.2 _ one_ne_zero) hs)
      (isUncovered_of_high hR hhigh)
  have hj : Joined (⟨_, h₂⟩ : Leg (e.surface t) R) γ :=
    ((Leg.joined_trim h₁ h₂ hhighup).trans (Leg.joined_trim hTleg h₁ fun s => by
      rw [hsegy]; exact hhigh)).trans (by
        rw [show (⟨_, hTleg⟩ : Leg (e.surface t) R) = γ from Subtype.ext hTγ]
        exact Joined.refl _)
  exact ((K.joined _ _ hj).symm.trans (hfinal h₂)).trans (K'.joined _ _ hj)

end Family

end SurfaceKnot
