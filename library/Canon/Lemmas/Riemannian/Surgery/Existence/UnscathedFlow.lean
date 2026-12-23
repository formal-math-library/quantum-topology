/-
The Ricci flow on an open set of unscathed points of a history.
-/
import Canon.Lemmas.Riemannian.Global.LocalIsometry
import Canon.Lemmas.Riemannian.Surgery.Compactness.LimitFlow
import Canon.Lemmas.Riemannian.Surgery.Existence.FamilyFlow
import Canon.Lemmas.Riemannian.Surgery.Existence.NewPoints
import Canon.Lemmas.Riemannian.Surgery.Existence.Trajectory

/-!
# The flow on an open set of unscathed points

At a time `t` after `s` the points that no surgery touched back to `s` lie in one stage, the slice
at `t`, by the composite of the identifications at the surgeries in between.  On an open set of
such points the metrics of the slices form a Ricci flow.

* `Riemannian.Surgery.History.ForallTimes.last`, `ForallBack.last`: conditions at the last stage.
* `Riemannian.Surgery.History.IsSlice`: a stage seen from the last one at a time.
* `Riemannian.Surgery.History.IsBubblingOff.exists_isSlice`: the slices, and the scalar curvature
  along trajectories read in them.
* `Riemannian.Surgery.History.IsBubblingOff.exists_isRicciFlowOn_opens`: the flow.
* `Riemannian.Surgery.History.IsBubblingOff.exists_isRicciFlowOn_opens_family`: the same, with
  the family of a parametrisation of the open set read in the flow.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter
open TopologicalSpace (Opens)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery

open Coord (Space)

universe u

/-- The inclusion of an open set has injective derivatives. -/
theorem injective_mfderiv_subtypeVal {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M] {U : Opens M} (x : U) :
    Function.Injective (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have he : chartAt (Space n) x ∈ atlas (Space n) U := chart_mem_atlas _ _
  have hm := (mdifferentiable_of_mem_atlas (I := 𝓡 n) he).mfderiv_injective
    (mem_chart_source (Space n) x)
  have hfun : ⇑(chartAt (Space n) x) =
      ⇑(chartAt (Space n) (x : M)) ∘ (Subtype.val : U → M) := rfl
  rw [hfun, mfderiv_comp x
    (mdifferentiableAt_atlas (chart_mem_atlas (Space n) (x : M)) (mem_chart_source _ _))
    ((contMDiff_subtype_val (n := ∞) x).mdifferentiableAt hne)] at hm
  exact fun v w hvw => hm (congrArg (mfderiv (𝓡 n) (𝓡 n) (chartAt (Space n) (x : M)) x) hvw)

/-- The pullback at a point depends only on the map near it. -/
theorem pullback_congr {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
    [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
    {φ₁ φ₂ : Space n → M} {z : Space n} (h : φ₁ =ᶠ[𝓝 z] φ₂) :
    pullback g φ₁ z = pullback g φ₂ z := by
  unfold pullback
  dsimp only
  rw [h.mfderiv_eq, h.eq_of_nhds]

/-- A map that pulls `g'` back to `g` at a point carries the pullbacks along parametrisations to
each other there. -/
theorem pullback_comp_eq {n : ℕ} {N M : Type*} [TopologicalSpace N] [ChartedSpace (Space n) N]
    [IsManifold (𝓡 n) ∞ N] [TopologicalSpace M] [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : N => TangentSpace (𝓡 n) x)}
    {g' : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
    {f : N → M} {ψ : Space n → N} {z : Space n}
    (hf : MDifferentiableAt (𝓡 n) (𝓡 n) f (ψ z)) (hψ : MDifferentiableAt (𝓡 n) (𝓡 n) ψ z)
    (h : ∀ v w, g'.inner (f (ψ z)) (mfderiv (𝓡 n) (𝓡 n) f (ψ z) v)
      (mfderiv (𝓡 n) (𝓡 n) f (ψ z) w) = g.inner (ψ z) v w) :
    pullback g' (f ∘ ψ) z = pullback g ψ z := by
  ext v w
  show g'.inner (f (ψ z)) (mfderiv (𝓡 n) (𝓡 n) (f ∘ ψ) z v)
    (mfderiv (𝓡 n) (𝓡 n) (f ∘ ψ) z w) = g.inner (ψ z) _ _
  rw [mfderiv_comp z hf hψ]
  exact h _ _

namespace History

/-- A condition at all times holds at the times of the last stage. -/
theorem ForallTimes.last {p : Stage.{u} → ℝ → Prop} {S : Stage.{u}} {H : History S}
    (h : H.ForallTimes p) {t : ℝ} (ht : t ∈ Icc S.start S.finish) : p S t := by
  cases H with
  | start S => exact h t ht
  | surgery H B old => exact h.2 t ht

/-- A condition along a trajectory holds at the times of the last stage. -/
theorem ForallBack.last {q : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop} {S : Stage.{u}}
    {H : History S} {s : ℝ} {x : S.space.carrier} (h : H.ForallBack q s x) {t : ℝ} (hst : s ≤ t)
    (ht : t ∈ Icc S.start S.finish) : q S t x := by
  cases H with
  | start S => exact h t ⟨max_le hst ht.1, ht.2⟩
  | surgery H B old => exact h.1 t ⟨max_le hst ht.1, ht.2⟩

/-- A bound on the stage that a surgery starts, extended below it along the point before. -/
theorem scalLEBack_surgery_of_old {P : SurgeryParams} {A B : Stage.{u}} {H : History A}
    {old : OpenPartialHomeomorph B.space.carrier A.space.carrier} (hs : IsSurgery P A B old)
    {r t : ℝ} (ht : t ≤ B.start) {C : ℝ → ℝ} {x : B.space.carrier} (hx : x ∈ old.source)
    (h : (History.surgery H B old).ScalLEBack t C x)
    (hold : H.ScalLEBack t C (old x) → H.ScalLEBack r C (old x)) :
    (History.surgery H B old).ScalLEBack r C x := by
  refine ⟨fun u hu => h.1 u ⟨max_le (ht.trans ((le_max_right _ _).trans hu.1))
    ((le_max_right _ _).trans hu.1), hu.2⟩, .inr ⟨hx, hold ?_⟩⟩
  rcases h.2 with hB | ⟨-, h2⟩
  · obtain rfl : t = A.finish := (le_antisymm ht hB).trans hs.time_eq
    have h1 : Global.scal (A.metric A.finish) (old x) ≤ C A.finish := by
      have heq : Global.scal (B.metric B.start) x = Global.scal (A.metric A.finish) (old x) :=
        Global.scal_comp_eq hs.contMDiffOn_old hs.isometry hx
      have := h.1 B.start ⟨max_le ht le_rfl, B.start_lt_finish.le⟩
      rwa [heq, hs.time_eq] at this
    cases H with
    | start A => exact ⟨A.start_lt_finish.le, fun u hu => by rwa [le_antisymm hu.2 hu.1]⟩
    | surgery H A old =>
      exact ⟨fun u hu => by rwa [le_antisymm hu.2 ((le_max_left _ _).trans hu.1)],
        .inl A.start_lt_finish.le⟩
  · exact h2

/-- The stage `A` with `Φ` is the slice at the time `t` of the history over the points `U`, which
exist back to `s`: `Φ` identifies them with points of `A`, which begins before `t` unless `t` is
`s`, the metrics of the history are those of `A` there, and `A` has a history with the properties
of the given one. -/
structure IsSlice {S : Stage.{u}} (H : History S) (U : Set S.space.carrier) (s t : ℝ)
    (A : Stage.{u}) (Φ : OpenPartialHomeomorph S.space.carrier A.space.carrier) : Prop where
  /-- The points are identified. -/
  subset_source : U ⊆ Φ.source
  /-- The identification is smooth. -/
  contMDiffOn : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source
  /-- So is its inverse. -/
  contMDiffOn_symm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target
  /-- The time is one of the stage. -/
  mem : t ∈ Icc A.start A.finish
  /-- The stage begins before the time. -/
  start_lt : s < t → A.start < t
  /-- The metrics of the history are those of the stage. -/
  family_eq : ∀ (φ : Space 3 → S.space.carrier) (y : Space 3),
    MDifferentiableAt (𝓡 3) (𝓡 3) φ y → φ y ∈ U →
      H.family φ t y = pullback (A.metric t) (Φ ∘ φ) y
  /-- The stage has a history with the same properties. -/
  exists_history : ∃ H' : History A, (∀ P, H.IsBubblingOff P → H'.IsBubblingOff P) ∧
    (∀ p : Stage.{u} → ℝ → Prop, H.ForallTimes p → H'.ForallTimes p) ∧
    (∀ q : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop, ∀ x ∈ U, ∀ r < t,
      H.ForallBack q r x → H'.ForallBack q r (Φ x)) ∧
    (∀ B : ℝ → ℝ, ∀ x ∈ U, ∀ r < t, H.ScalLEBack r B x → H'.ScalLEBack r B (Φ x)) ∧
    ∀ x ∈ U, ∀ r < t, (H'.IsNewAt r (Φ x) → H.IsNewAt r x) ∧
      ∀ B : ℝ → ℝ, H.ScalLEBack t B x → H'.ScalLEBack r B (Φ x) → H.ScalLEBack r B x

/-- During the last stage the slice is that stage. -/
theorem isSlice_refl {S : Stage.{u}} {H : History S} (U : Set S.space.carrier) {s t : ℝ}
    (ht : t ∈ Icc S.start S.finish) (hst : s < t → S.start < t) :
    H.IsSlice U s t S (OpenPartialHomeomorph.refl _) where
  subset_source := subset_univ _
  contMDiffOn := contMDiffOn_id
  contMDiffOn_symm := contMDiffOn_id
  mem := ht
  start_lt := hst
  family_eq φ y _ _ := congrFun (H.family_eq_of_start_le ht.1 φ) y
  exists_history := ⟨H, fun _ h => h, fun _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h,
    fun _ _ _ _ => ⟨fun h => h, fun _ _ h => h⟩⟩

/-- **The slices.** The points of a set that no surgery touched back to the time `s` have a slice
at every time from `s` on, and the scalar curvature along the trajectories is that of the
slices. -/
theorem IsBubblingOff.exists_isSlice {P : SurgeryParams} {S : Stage.{u}} {H : History S}
    (h : H.IsBubblingOff P) {U : Set S.space.carrier} {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ S.finish)
    (hU : ∀ x ∈ U, H.IsUnscathed s x) :
    ∃ σ : ℝ → (A : Stage.{u}) × OpenPartialHomeomorph S.space.carrier A.space.carrier,
      (∀ t ∈ Icc s S.finish, H.IsSlice U s t (σ t).1 (σ t).2) ∧
      (∀ t, S.start < t → σ t = ⟨S, OpenPartialHomeomorph.refl _⟩) ∧
      ∀ x ∈ U, ∀ B : ℝ → ℝ, H.ScalLEBack s B x ↔
        ∀ t ∈ Icc s S.finish, Global.scal ((σ t).1.metric t) ((σ t).2 x) ≤ B t := by
  induction H with
  | start S =>
    exact ⟨fun _ => ⟨S, OpenPartialHomeomorph.refl _⟩,
      fun t ht => isSlice_refl _ ⟨by linarith [h.1, ht.1], ht.2⟩ fun _ => by linarith [h.1],
      fun _ _ => rfl, fun x hx B => ⟨fun hB => hB.2, fun hB => ⟨hU x hx, hB⟩⟩⟩
  | @surgery A H B old ih =>
    obtain ⟨hH, hsurg, hB⟩ := h
    rcases le_or_gt B.start s with hBs | hBs
    · refine ⟨fun _ => ⟨B, OpenPartialHomeomorph.refl _⟩,
        fun t ht => isSlice_refl _ ⟨hBs.trans ht.1, ht.2⟩ hBs.trans_lt, fun _ _ => rfl,
        fun x _ C => ?_⟩
      exact ⟨fun hC t ht => hC.1 t ⟨max_le ht.1 (hBs.trans ht.1), ht.2⟩,
        fun hC => ⟨fun t ht => hC t ⟨(le_max_left _ _).trans ht.1, ht.2⟩, Or.inl hBs⟩⟩
    have hmem : ∀ x ∈ U, x ∈ old.source ∧ H.IsUnscathed s (old x) := fun x hx =>
      (hU x hx).resolve_left hBs.not_ge
    obtain ⟨σ, hσ, hlast, hscal⟩ := ih hH (U := old '' U) (hsurg.time_eq ▸ hBs.le)
      (by rintro _ ⟨x, hx, rfl⟩; exact (hmem x hx).2)
    obtain ⟨τ, hpos, hneg⟩ : ∃ τ : ℝ → (A : Stage.{u}) ×
        OpenPartialHomeomorph B.space.carrier A.space.carrier,
        (∀ t, B.start < t → τ t = ⟨B, OpenPartialHomeomorph.refl _⟩) ∧
          ∀ t, t ≤ B.start → τ t = ⟨(σ t).1, old.trans (σ t).2⟩ :=
      ⟨fun t => if B.start < t then ⟨B, OpenPartialHomeomorph.refl _⟩
        else ⟨(σ t).1, old.trans (σ t).2⟩, fun t ht => if_pos ht, fun t ht => if_neg ht.not_gt⟩
    have hA : σ A.finish = ⟨A, OpenPartialHomeomorph.refl _⟩ := hlast _ A.start_lt_finish
    refine ⟨τ, fun t ht => ?_, hpos, fun x hx C => ?_⟩
    · rcases lt_or_ge B.start t with hBt | hBt
      · rw [hpos t hBt]
        exact isSlice_refl _ ⟨hBt.le, ht.2⟩ fun _ => hBt
      rw [hneg t hBt]
      have hσt := hσ t ⟨ht.1, hsurg.time_eq ▸ hBt⟩
      obtain ⟨H', hH'1, hH'2, hH'3, hH'4, hH'5⟩ := hσt.exists_history
      refine ⟨fun x hx => ⟨(hmem x hx).1, hσt.subset_source ⟨x, hx, rfl⟩⟩,
        hσt.contMDiffOn.comp (hsurg.contMDiffOn_old.mono inter_subset_left) fun z hz => hz.2,
        hsurg.contMDiffOn_old_symm.comp (hσt.contMDiffOn_symm.mono inter_subset_left)
          fun z hz => hz.2, hσt.mem, hσt.start_lt, fun φ y hφ hφy => ?_,
        H', fun P hb => hH'1 P hb.1, fun p hp => hH'2 p hp.1, fun q x hx r hr hq => ?_,
        fun C x hx r hr hC => ?_, fun x hx r hr => ⟨fun hn =>
          Or.inr ⟨hr.trans_le hBt, (hmem x hx).1, (hH'5 (old x) ⟨x, hx, rfl⟩ r hr).1 hn⟩,
          fun C hC hC' => ?_⟩⟩
      · have hd : MDifferentiableAt (𝓡 3) (𝓡 3) old (φ y) :=
          (hsurg.contMDiffOn_old.contMDiffAt (old.open_source.mem_nhds (hmem _ hφy).1)).mdifferentiableAt
            (by simp)
        have hrec := hσt.family_eq (old ∘ φ) y (hd.comp y hφ) ⟨φ y, hφy, rfl⟩
        rcases hBt.lt_or_eq with hlt | heq
        · rw [show (History.surgery H B old).family φ t = H.family (old ∘ φ) t from
            if_neg hlt.not_ge, hrec]
          rfl
        · rw [show (History.surgery H B old).family φ t = pullback (B.metric t) φ from
            if_pos heq.ge]
          obtain rfl : t = A.finish := heq.trans hsurg.time_eq
          rw [hA]
          have hD : mfderiv (𝓡 3) (𝓡 3) (old ∘ φ) y =
              (mfderiv (𝓡 3) (𝓡 3) old (φ y)).comp (mfderiv (𝓡 3) (𝓡 3) φ y) :=
            mfderiv_comp y hd hφ
          ext v w
          show (B.metric A.finish).inner (φ y) _ _ = (A.metric A.finish).inner (old (φ y))
            (mfderiv (𝓡 3) (𝓡 3) (old ∘ φ) y v) (mfderiv (𝓡 3) (𝓡 3) (old ∘ φ) y w)
          rw [hD]
          have hiso := hsurg.isometry (φ y) (hmem _ hφy).1
          rw [hsurg.time_eq] at hiso
          exact (hiso _ _).symm
      · exact hH'3 q (old x) ⟨x, hx, rfl⟩ r hr (hq.2 (hr.trans_le hBt) (hmem x hx).1)
      · exact hH'4 C (old x) ⟨x, hx, rfl⟩ r hr (hC.2.resolve_left (hr.trans_le hBt).not_ge).2
      · refine scalLEBack_surgery_of_old hsurg hBt (hmem x hx).1 hC fun h => ?_
        exact (hH'5 (old x) ⟨x, hx, rfl⟩ r hr).2 C h hC'
    · have hscal' := hscal (old x) ⟨x, hx, rfl⟩ C
      constructor
      · intro hC t ht
        rcases lt_or_ge B.start t with hBt | hBt
        · rw [hpos t hBt]
          exact hC.1 t ⟨max_le ht.1 hBt.le, ht.2⟩
        · rw [hneg t hBt]
          exact hscal'.1 (hC.2.resolve_left hBs.not_ge).2 t ⟨ht.1, hsurg.time_eq ▸ hBt⟩
      · intro hC
        refine ⟨fun t ht => ?_, Or.inr ⟨(hmem x hx).1, hscal'.2 fun t ht => ?_⟩⟩
        · have hh := hC t ⟨(le_max_left _ _).trans ht.1, ht.2⟩
          rcases ((le_max_right _ _).trans ht.1).lt_or_eq with hlt | heq
          · rwa [hpos t hlt] at hh
          · rw [hneg t heq.ge] at hh
            obtain rfl : t = A.finish := heq.symm.trans hsurg.time_eq
            rw [hA] at hh
            rw [← hsurg.time_eq] at hh ⊢
            refine le_of_eq_of_le ?_ hh
            exact (Global.scal_comp_eq hsurg.contMDiffOn_old hsurg.isometry (hmem x hx).1).trans
              (by rw [hsurg.time_eq]; rfl)
        · have hle : t ≤ B.start := ht.2.trans hsurg.time_eq.ge
          have hh := hC t ⟨ht.1, hle.trans B.start_lt_finish.le⟩
          rwa [hneg t hle] at hh

/-- **The flow on an open set of unscathed points**, with the family of every parametrisation read
in it. -/
theorem IsBubblingOff.exists_isRicciFlowOn_opens_family {P : SurgeryParams} {S : Stage.{u}}
    {H : History S} (h : H.IsBubblingOff P) (U : Opens S.space.carrier) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < S.finish) (hU : ∀ x ∈ U, H.IsUnscathed s x) :
    ∃ (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : U => TangentSpace (𝓡 3) x))
      (A : ℝ → Stage.{u}) (Φ : ∀ t, OpenPartialHomeomorph S.space.carrier (A t).space.carrier),
      IsRicciFlowOn g (Icc s S.finish) ∧
      (∀ t ∈ Icc s S.finish, t ∈ Icc (A t).start (A t).finish ∧ (s < t → (A t).start < t) ∧
        (∃ H' : History (A t), H'.IsBubblingOff P ∧
          (∀ p : Stage.{u} → ℝ → Prop, H.ForallTimes p → H'.ForallTimes p) ∧
          (∀ q : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop, ∀ (x : U), ∀ r < t,
            H.ForallBack q r x → H'.ForallBack q r (Φ t x)) ∧
          (∀ (B : ℝ → ℝ) (x : U), ∀ r < t, H.ScalLEBack r B x → H'.ScalLEBack r B (Φ t x)) ∧
          ∀ (x : U), ∀ r < t, (H'.IsNewAt r (Φ t x) → H.IsNewAt r x) ∧
            ∀ B : ℝ → ℝ, H.ScalLEBack t B x → H'.ScalLEBack r B (Φ t x) →
              H.ScalLEBack r B x) ∧
        Topology.IsOpenEmbedding (fun x : U => Φ t x) ∧
        ContMDiff (𝓡 3) (𝓡 3) ∞ (fun x : U => Φ t x) ∧
        ∀ (x : U) v w, ((A t).metric t).inner (Φ t x)
          (mfderiv (𝓡 3) (𝓡 3) (fun x : U => Φ t x) x v)
          (mfderiv (𝓡 3) (𝓡 3) (fun x : U => Φ t x) x w) = (g t).inner x v w) ∧
      (∀ (x : U) v w, (S.metric S.finish).inner x
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → S.space.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → S.space.carrier) x w) =
          (g S.finish).inner x v w) ∧
      (∀ (x : U) (B : ℝ → ℝ), H.ScalLEBack s B x ↔
        ∀ t ∈ Icc s S.finish, Global.scal (g t) x ≤ B t) ∧
      ∀ t ∈ Icc s S.finish, ∀ (φ : Space 3 → S.space.carrier) (ψ : Space 3 → U) (z : Space 3),
        φ =ᶠ[𝓝 z] Subtype.val ∘ ψ → MDifferentiableAt (𝓡 3) (𝓡 3) ψ z →
        H.family φ t z = pullback (g t) ψ z := by
  obtain ⟨σ, hσ, hlast, hscal⟩ := h.exists_isSlice hs0 hs.le (U := (U : Set S.space.carrier)) hU
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set ι : ∀ t, U → (σ t).1.space.carrier := fun t => (σ t).2 ∘ Subtype.val with hι
  have hιs : ∀ t ∈ Icc s S.finish, ContMDiff (𝓡 3) (𝓡 3) ∞ (ι t) := fun t ht =>
    (hσ t ht).contMDiffOn.comp_contMDiff contMDiff_subtype_val fun x => (hσ t ht).subset_source x.2
  have hιi : ∀ t ∈ Icc s S.finish, ∀ x : U,
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) (ι t) x) := fun t ht x => by
    have hm : (σ t).2.MDifferentiable (𝓡 3) (𝓡 3) := ⟨(hσ t ht).contMDiffOn.mdifferentiableOn hne,
      (hσ t ht).contMDiffOn_symm.mdifferentiableOn hne⟩
    have hx := (hσ t ht).subset_source x.2
    rw [hι, mfderiv_comp x (hm.mdifferentiableAt hx)
      ((contMDiff_subtype_val (n := ∞) x).mdifferentiableAt hne)]
    exact (hm.mfderiv_injective hx).comp (injective_mfderiv_subtypeVal x)
  choose hm hhm using fun t (ht : t ∈ Icc s S.finish) =>
    exists_metric_comap ((σ t).1.metric t) (hιs t ht) (hιi t ht)
  -- the flows in the charts
  set e : U → OpenPartialHomeomorph U (Space 3) := fun a => chartAt (Space 3) a
  have he : ∀ a, e a ∈ atlas (Space 3) U := fun a => chart_mem_atlas _ _
  set φ : U → Space 3 → S.space.carrier := fun a => Subtype.val ∘ (e a).symm
  have hφ : ∀ a, ContMDiffOn (𝓡 3) (𝓡 3) ∞ (φ a) (e a).target := fun a =>
    contMDiff_subtype_val.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (he a)))
  have hinj : ∀ a, ∀ y ∈ (e a).target, Function.Injective (mfderiv (𝓡 3) (𝓡 3) (φ a) y) :=
    fun a y hy => by
      have hd := mdifferentiable_of_mem_atlas (I := 𝓡 3) (he a)
      rw [mfderiv_comp y ((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt hne)
        (hd.mdifferentiableAt_symm hy)]
      exact (injective_mfderiv_subtypeVal _).comp (hd.symm.mfderiv_injective hy)
  have hG : ∀ a, Coord.IsFlowOn (fun t => H.family (φ a) (max s t)) (Icc s S.finish)
      (e a).target := fun a =>
    h.isFlowOn_family (e a).open_target (hφ a) (hinj a) fun y _ => hU _ ((e a).symm y).2
  have hread : ∀ t (ht : t ∈ Icc s S.finish), ∀ a, ∀ y ∈ (e a).target,
      chartMetric (hm t ht).inner (e a) y = H.family (φ a) (max s t) y := fun t ht a y hy => by
    have hd := mdifferentiable_of_mem_atlas (I := 𝓡 3) (he a)
    rw [max_eq_right ht.1, (hσ t ht).family_eq (φ a) y
      (((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt hne).comp y
        (hd.mdifferentiableAt_symm hy)) ((e a).symm y).2]
    have hchain : mfderiv (𝓡 3) (𝓡 3) ((σ t).2 ∘ φ a) y =
        (mfderiv (𝓡 3) (𝓡 3) (ι t) ((e a).symm y)).comp
          (mfderiv (𝓡 3) (𝓡 3) (e a).symm y) :=
      mfderiv_comp y ((hιs t ht _).mdifferentiableAt hne) (hd.mdifferentiableAt_symm hy)
    ext v w
    show (hm t ht).inner ((e a).symm y) _ _ =
      ((σ t).1.metric t).inner (((σ t).2 ∘ φ a) y)
        (mfderiv (𝓡 3) (𝓡 3) ((σ t).2 ∘ φ a) y v) (mfderiv (𝓡 3) (𝓡 3) ((σ t).2 ∘ φ a) y w)
    rw [hchain]
    exact hhm t ht _ _ _
  obtain ⟨g, hg, hgG⟩ := exists_isRicciFlowOn_of_charts (P := fun a => (e a).symm)
    (fun a => by rw [OpenPartialHomeomorph.symm_symm]; exact he a)
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, mem_chart_source (Space 3) x⟩)
    (fun a t => H.family (φ a) (max s t)) ordConnected_Icc
    (nontrivial_of_mem_mem_ne (left_mem_Icc.2 hs.le) (right_mem_Icc.2 hs.le) hs.ne) hG
    fun t ht a b y hy hyb => by
      filter_upwards [pullsBackNear_chartMetric (hm t ht) (he a) (he b) hy hyb,
        (e a).open_target.mem_nhds hy,
        ((e b).continuousAt hyb).comp ((e a).symm.continuousAt hy)
          |>.preimage_mem_nhds ((e b).open_target.mem_nhds ((e b).map_source hyb))]
        with z hz hza hzb u v
      simp only [OpenPartialHomeomorph.symm_symm]
      rw [← hread t ht a z hza, ← hread t ht b _ hzb]
      exact hz u v
  have hgm : ∀ t ∈ Icc s S.finish, ∀ (x : U) v w,
      (g t).inner x v w = Global.comapForm ((σ t).1.metric t) (ι t) x v w := fun t ht x v w => by
    have hx : x ∈ (e x).source := mem_chart_source _ x
    have key : chartMetric (g t).inner (e x) (e x x) =
        chartMetric (hm t ht).inner (e x) (e x x) := by
      have := hgG t ht x (e x x) ((e x).map_source hx)
      rw [OpenPartialHomeomorph.symm_symm] at this
      rw [this, hread t ht x _ ((e x).map_source hx)]
    rw [← chartMetric_form_mfderiv (g t).inner (he x) hx v w, key,
      chartMetric_form_mfderiv (hm t ht).inner (he x) hx v w, hhm t ht]
    rfl
  have hfin : S.finish ∈ Icc s S.finish := right_mem_Icc.2 hs.le
  refine ⟨g, fun t => (σ t).1, fun t => (σ t).2, hg, fun t ht => ⟨(hσ t ht).mem, (hσ t ht).start_lt,
    ((hσ t ht).exists_history.imp fun H' hH' => ⟨hH'.1 P h, hH'.2.1,
      fun q x => hH'.2.2.1 q x x.2, fun B x => hH'.2.2.2.1 B x x.2,
      fun x => hH'.2.2.2.2 x x.2⟩), ?_, hιs t ht, fun x v w => (hgm t ht x v w).symm⟩,
    fun x v w => ?_, fun x B => ?_,
    fun t ht φ' ψ z heq hψ => ?_⟩
  · refine .of_continuous_injective_isOpenMap (hιs t ht).continuous
      (fun a b hab => Subtype.ext ((σ t).2.injOn ((hσ t ht).subset_source a.2)
        ((hσ t ht).subset_source b.2) hab)) fun W hW => ?_
    rw [show (fun x : U => (σ t).2 x) = (σ t).2 ∘ Subtype.val from rfl, image_comp]
    exact (σ t).2.isOpen_image_of_subset_source (U.2.isOpenMap_subtype_val W hW)
      ((image_subset_iff.2 fun x _ => x.2).trans (hσ t ht).subset_source)
  · rw [hgm _ hfin]
    symm
    simp only [hι]
    rw [hlast S.finish S.start_lt_finish]
    rfl
  · rw [hscal x x.2 B]
    refine forall₂_congr fun t ht => ?_
    have : Nonempty U := ⟨x⟩
    set Φ := (U.openPartialHomeomorphSubtypeCoe this).trans (σ t).2 with hΦ
    have hΦs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source :=
      (hιs t ht).contMDiffOn
    have hxs : x ∈ Φ.source := ⟨mem_univ _, (hσ t ht).subset_source x.2⟩
    have heq := Global.scal_comp_eq (g := g t) (h := (σ t).1.metric t) (Φ := Φ) hΦs
      (fun z _ v w => (hgm t ht z v w).symm) hxs
    rw [heq]
    rfl
  · have hφ' : MDifferentiableAt (𝓡 3) (𝓡 3) φ' z :=
      (((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt hne).comp z hψ).congr_of_eventuallyEq
        heq
    refine (((hσ t ht).family_eq φ' z hφ' (heq.eq_of_nhds ▸ (ψ z).2)).trans
      (pullback_congr ((σ t).1.metric t) (φ₂ := ι t ∘ ψ) (heq.fun_comp (σ t).2))).trans ?_
    exact pullback_comp_eq (g := g t) (g' := (σ t).1.metric t) (f := ι t)
      (hf := (hιs t ht (ψ z)).mdifferentiableAt hne) (hψ := hψ)
      (h := fun v w => (hgm t ht (ψ z) v w).symm)

/-- **The flow on an open set of unscathed points.** On an open set of points that no surgery
touched back to the time `s` the history gives a Ricci flow from `s` to the present, which at
each time is the pullback of the metric of a stage by an open embedding, and whose scalar
curvature is that along the trajectories. -/
theorem IsBubblingOff.exists_isRicciFlowOn_opens {P : SurgeryParams} {S : Stage.{u}}
    {H : History S} (h : H.IsBubblingOff P) (U : Opens S.space.carrier) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < S.finish) (hU : ∀ x ∈ U, H.IsUnscathed s x) :
    ∃ (g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : U => TangentSpace (𝓡 3) x))
      (A : ℝ → Stage.{u}) (Φ : ∀ t, OpenPartialHomeomorph S.space.carrier (A t).space.carrier),
      IsRicciFlowOn g (Icc s S.finish) ∧
      (∀ t ∈ Icc s S.finish, t ∈ Icc (A t).start (A t).finish ∧ (s < t → (A t).start < t) ∧
        (∃ H' : History (A t), H'.IsBubblingOff P ∧
          (∀ p : Stage.{u} → ℝ → Prop, H.ForallTimes p → H'.ForallTimes p) ∧
          (∀ q : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop, ∀ (x : U), ∀ r < t,
            H.ForallBack q r x → H'.ForallBack q r (Φ t x)) ∧
          (∀ (B : ℝ → ℝ) (x : U), ∀ r < t, H.ScalLEBack r B x → H'.ScalLEBack r B (Φ t x)) ∧
          ∀ (x : U), ∀ r < t, (H'.IsNewAt r (Φ t x) → H.IsNewAt r x) ∧
            ∀ B : ℝ → ℝ, H.ScalLEBack t B x → H'.ScalLEBack r B (Φ t x) →
              H.ScalLEBack r B x) ∧
        Topology.IsOpenEmbedding (fun x : U => Φ t x) ∧
        ContMDiff (𝓡 3) (𝓡 3) ∞ (fun x : U => Φ t x) ∧
        ∀ (x : U) v w, ((A t).metric t).inner (Φ t x)
          (mfderiv (𝓡 3) (𝓡 3) (fun x : U => Φ t x) x v)
          (mfderiv (𝓡 3) (𝓡 3) (fun x : U => Φ t x) x w) = (g t).inner x v w) ∧
      (∀ (x : U) v w, (S.metric S.finish).inner x
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → S.space.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → S.space.carrier) x w) =
          (g S.finish).inner x v w) ∧
      ∀ (x : U) (B : ℝ → ℝ), H.ScalLEBack s B x ↔
        ∀ t ∈ Icc s S.finish, Global.scal (g t) x ≤ B t := by
  obtain ⟨g, A, Φ, h₁, h₂, h₃, h₄, -⟩ := h.exists_isRicciFlowOn_opens_family U hs0 hs hU
  exact ⟨g, A, Φ, h₁, h₂, h₃, h₄⟩

end History

end Riemannian.Surgery
