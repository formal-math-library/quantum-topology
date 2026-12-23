import Canon.Lemmas.Skein.SLnCut.VertexFraming
import Mathlib.Topology.Connected.Clopen

/-!
# Moving a vertex along a path of configurations

By bends and tilts, which are steps of a sweep, a vertex in a window follows any continuous path
of framings and velocities in general position.

## Main definitions

* `Skein.SLnCut.IsVertexChange ψ q e e'`: the edges `e'` differ from `e` only at the vertex.
* `Skein.SLnCut.HasConfig ψ q e P`: the framing and the velocities at the vertex are given by `P`.

## Main results

* `Skein.SLnCut.IsSweepWindow.exists_sweepSteps_path`: the vertex follows paths.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Relation

noncomputable section

namespace Skein.SLnCut

open KRel Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e e' e'' : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- The ends of the edges `e'` are at the places of those of `e` and, away from the point with the
coordinates `q`, have the same framings and velocities. -/
structure IsVertexChange (ψ : Coords → S × ℝ) (q : Coords)
    (e e' : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Prop where
  /-- The places of the ends. -/
  proj : ∀ y, (endFrame e' y).proj = (endFrame e y).proj
  /-- The framings at the other ends. -/
  frame : ∀ y ∉ endsAt e (ψ q), endFrame e' y = endFrame e y
  /-- The velocities at the other ends. -/
  velocity : ∀ y ∉ endsAt e (ψ q), endCoord ψ e' y = endCoord ψ e y

/-- At the ends at the point with the coordinates `q` the framing has the coordinates `P.1` and
the velocity of `y` has the coordinates `P.2 y`. -/
def HasConfig (ψ : Coords → S × ℝ) (q : Coords)
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (P : Coords × (Fin nE × Bool → Coords)) : Prop :=
  ∀ y ∈ endsAt e (ψ q), fibreCoord ψ (endFrame e y).proj (endFrame e y).2 = P.1 ∧
    endCoord ψ e y = P.2 y

variable {ψ : Coords → S × ℝ} {q₀ : Coords}

omit [IsManifold I ∞ S] in
/-- Edges differ from themselves only at the vertex. -/
theorem IsVertexChange.refl : IsVertexChange ψ q₀ e e :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

omit [IsManifold I ∞ S] in
/-- A change at a vertex keeps the ends at each point. -/
theorem IsVertexChange.endsAt_eq (h : IsVertexChange ψ q₀ e e') (p : S × ℝ) :
    endsAt e' p = endsAt e p := by
  ext y
  simp only [endsAt, mem_ofPred_eq, h.proj]

omit [IsManifold I ∞ S] in
/-- Two changes at one vertex compose. -/
theorem IsVertexChange.trans (h : IsVertexChange ψ q₀ e e') (h' : IsVertexChange ψ q₀ e' e'') :
    IsVertexChange ψ q₀ e e'' :=
  ⟨fun y => (h'.proj y).trans (h.proj y),
    fun y hy => (h'.frame y (by rwa [h.endsAt_eq])).trans (h.frame y hy),
    fun y hy => (h'.velocity y (by rwa [h.endsAt_eq])).trans (h.velocity y hy)⟩

variable [FiniteDimensional ℝ E] {o : Manifold.Orientation I S} {A : Set S}
  {ech : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {χ : Coords → ℝ} {U : Set Coords} {K : Set (S × ℝ)} {T : Set (ℝ × ℝ)} [T2Space S]
  (hw : IsSweepWindow o A ech ψ χ U K) (hT : T.Finite)
include hw hT

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] hw hT in
/-- A point displaced by a bounded multiple of a short vector stays nearby. -/
theorem dist_add_smul_le {p p₀ D : Coords} {C ρ s : ℝ} (hp : dist p p₀ ≤ ρ) (hs : |s| ≤ C)
    (hD : C * ‖D‖ ≤ 2 * (C * ρ)) : dist (p + s • D) p₀ ≤ ρ + 2 * (C * ρ) := by
  rw [dist_eq_norm] at hp ⊢
  rw [show p + s • D - p₀ = (p - p₀) + s • D by abel]
  refine (norm_add_le _ _).trans (add_le_add hp ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right hs (norm_nonneg D)).trans hD

/-- Around a configuration in general position any velocities are reached by bends. -/
theorem IsSweepWindow.exists_nhds_reach_velocity (hq₀ : q₀ ∈ U) {Y : Set (Fin nE × Bool)}
    {P₀ : Coords × (Fin nE × Bool → Coords)} (hP₀ : IsVertexConfig Y P₀.1 P₀.2) :
    ∃ W ∈ 𝓝 P₀, ∀ P ∈ W, ∀ Q ∈ W, ∀ (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      IsSweepGood n A ψ χ K T c e → endsAt e (ψ q₀) = Y → HasConfig ψ q₀ e P →
      ∃ e', ReflTransGen (SweepStep n A ψ χ K T) (c, e) (c, e') ∧
        IsSweepGood n A ψ χ K T c e' ∧ IsVertexChange ψ q₀ e e' ∧
        HasConfig ψ q₀ e' (P.1, Q.2) := by
  classical
  obtain ⟨C, hC, hbend⟩ := hw.exists_pos_forall_sweepStep_bend
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (isOpen_setOf_isVertexConfig.mem_nhds hP₀)
  set ρ := r / (4 * C)
  have hρ : 0 < ρ := by positivity
  have hρr : ρ ≤ r / 4 := div_le_div_of_nonneg_left hr.le (by norm_num) (by linarith)
  have hρC : C * ρ = r / 4 := by
    simp only [ρ]
    field_simp
  have hconf : ∀ F v, dist F P₀.1 ≤ r → (∀ y, dist (v y) (P₀.2 y) ≤ r) → IsVertexConfig Y F v :=
    fun F v hF hv => by
      have h : (F, v) ∈ Metric.closedBall P₀ r := by
        rw [Metric.mem_closedBall, Prod.dist_eq]
        exact max_le hF ((dist_pi_le_iff hr.le).2 hv)
      have h' := hball h
      exact h'
  refine ⟨Metric.ball P₀ ρ, Metric.ball_mem_nhds _ hρ, fun P hP Q hQ c e hgood hY hcfg => ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hρ] at hP hQ
  suffices key : ∀ Z : Finset (Fin nE × Bool), (∀ y ∈ Z, y ∈ Y) →
      ∃ e', ReflTransGen (SweepStep n A ψ χ K T) (c, e) (c, e') ∧
        IsSweepGood n A ψ χ K T c e' ∧ IsVertexChange ψ q₀ e e' ∧
        HasConfig ψ q₀ e' (P.1, Z.piecewise Q.2 P.2) by
    obtain ⟨e₁, hr₁, hg₁, hch₁, hcf₁⟩ := key (Finset.univ.filter fun y => y ∈ Y) (by simp)
    refine ⟨e₁, hr₁, hg₁, hch₁, fun y hy => ?_⟩
    have hy' : y ∈ Y := by rwa [hch₁.endsAt_eq, hY] at hy
    obtain ⟨h1, h2⟩ := hcf₁ y hy
    refine ⟨h1, h2.trans ?_⟩
    show (Finset.univ.filter fun y => y ∈ Y).piecewise Q.2 P.2 y = Q.2 y
    simp [Finset.piecewise, hy']
  intro Z hZ
  induction Z using Finset.induction_on with
  | empty => exact ⟨e, .refl, hgood, .refl, by simpa using hcfg⟩
  | insert z Z hzZ ih =>
    obtain ⟨e₁, hr₁, hg₁, hch₁, hcf₁⟩ := ih fun y hy => hZ y (Finset.mem_insert_of_mem hy)
    have hY₁ : endsAt e₁ (ψ q₀) = Y := (hch₁.endsAt_eq _).trans hY
    have hz₁ : (endFrame e₁ z).proj = ψ q₀ := hY₁.ge (hZ z (Finset.mem_insert_self z Z))
    have hvz : endCoord ψ e₁ z = P.2 z :=
      (hcf₁ z hz₁).2.trans (Finset.piecewise_eq_of_notMem _ _ _ hzZ)
    set D := Q.2 z - P.2 z
    have hD : ‖D‖ ≤ 2 * ρ := by
      have h := dist_triangle_right (Q.2 z) (P.2 z) (P₀.2 z)
      rw [dist_eq_norm] at h
      linarith [hP.2 z, hQ.2 z]
    have hCD : C * ‖D‖ ≤ 2 * (C * ρ) :=
      (mul_le_mul_of_nonneg_left hD (zero_le_one.trans hC)).trans_eq (mul_left_comm C 2 ρ)
    have hnorm : C * ‖D‖ < ‖endCoord ψ e₁ z‖ := by
      have h0 : r < ‖P₀.2 z‖ := lt_of_not_ge fun h => by
        refine (hconf P₀.1 (update P₀.2 z 0) (by rw [dist_self]; exact hr.le) fun y => ?_).ne_zero
          (hZ z (Finset.mem_insert_self z Z)) (by rw [update_self])
        rcases eq_or_ne y z with rfl | hy
        · rwa [update_self, dist_zero_left]
        · rw [update_of_ne hy, dist_self]; exact hr.le
      have h1 := norm_le_norm_add_norm_sub' (P₀.2 z) (P.2 z)
      rw [← dist_eq_norm, dist_comm] at h1
      rw [hvz]
      linarith [hP.2 z]
    obtain ⟨e₂, hs, hfr, hv⟩ := hbend n nC nE c e₁ T hT hg₁ z q₀ hq₀ hz₁ D hnorm fun s hs => by
      rw [hY₁, (hcf₁ z hz₁).1]
      refine IsVertexConfig.congr (hconf P.1
        (update (fun y => if y ∈ Y then endCoord ψ e₁ y else P₀.2 y) z
          (endCoord ψ e₁ z + s • D)) ((le_of_lt hP.1).trans (by linarith)) fun y => ?_)
        fun y hy => ?_
      · rcases eq_or_ne y z with rfl | hyz
        · rw [update_self, hvz]
          exact (dist_add_smul_le (hP.2 y).le (abs_le.2 hs) hCD).trans (by linarith)
        · rw [update_of_ne hyz]
          split
          · next hy =>
            rw [(hcf₁ y (hY₁.ge hy)).2]
            simp only [Finset.piecewise]
            split
            exacts [(hQ.2 y).le.trans (by linarith), (hP.2 y).le.trans (by linarith)]
          · rw [dist_self]; exact hr.le
      · rcases eq_or_ne y z with rfl | hyz
        · rw [update_self, update_self]
        · rw [update_of_ne hyz, update_of_ne hyz, if_pos hy]
    refine ⟨e₂, hr₁.tail hs, hs.isSweepGood, hch₁.trans ⟨fun y => by rw [hfr], fun y _ => hfr y,
      fun y hy => ?_⟩, fun y hy => ⟨?_, ?_⟩⟩
    · rw [congrFun hv y, update_of_ne fun h => hy (by subst h; exact hz₁)]
    · rw [hfr y]
      exact (hcf₁ y (show (endFrame e₁ y).proj = ψ q₀ by rw [← hfr y]; exact hy)).1
    · rw [congrFun hv y]
      rcases eq_or_ne y z with rfl | hyz
      · rw [update_self, hvz]
        show P.2 y + D = (insert y Z).piecewise Q.2 P.2 y
        rw [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_insert_self _ _)]
        simp [D]
      · have hy₁ : y ∈ endsAt e₁ (ψ q₀) := by
          show (endFrame e₁ y).proj = _
          rw [← hfr y]
          exact hy
        rw [update_of_ne hyz, (hcf₁ y hy₁).2]
        simp [Finset.piecewise, Finset.mem_insert, hyz]

/-- **The vertex moves to nearby configurations.**  Around a configuration in general position
any two configurations are joined by steps. -/
theorem IsSweepWindow.exists_nhds_reach (hq₀ : q₀ ∈ U) {Y : Set (Fin nE × Bool)}
    {P₀ : Coords × (Fin nE × Bool → Coords)} (hP₀ : IsVertexConfig Y P₀.1 P₀.2) :
    ∃ W ∈ 𝓝 P₀, ∀ P ∈ W, ∀ Q ∈ W, ∀ (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      IsSweepGood n A ψ χ K T c e → endsAt e (ψ q₀) = Y → HasConfig ψ q₀ e P →
      ∃ c' e', ReflTransGen (SweepStep n A ψ χ K T) (c, e) (c', e') ∧
        IsSweepGood n A ψ χ K T c' e' ∧ IsVertexChange ψ q₀ e e' ∧ HasConfig ψ q₀ e' Q := by
  obtain ⟨W, hW, hreach⟩ := hw.exists_nhds_reach_velocity hT (n := n) (nC := nC) hq₀ hP₀
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.1
    (Filter.inter_mem hW (isOpen_setOf_isVertexConfig.mem_nhds hP₀))
  refine ⟨Metric.ball P₀ r, Metric.ball_mem_nhds _ hr, fun P hP Q hQ c e hgood hY hcfg => ?_⟩
  rcases eq_empty_or_nonempty Y with hY0 | ⟨x, hxY⟩
  · exact ⟨c, e, .refl, hgood, .refl, fun y hy => by rw [hY, hY0] at hy; exact hy.elim⟩
  obtain ⟨e₁, hr₁, hg₁, hch₁, hcf₁⟩ := hreach P (hball hP).1 Q (hball hQ).1 c e hgood hY hcfg
  have hY₁ : endsAt e₁ (ψ q₀) = Y := (hch₁.endsAt_eq _).trans hY
  have hx₁ : (endFrame e₁ x).proj = ψ q₀ := hY₁.ge hxY
  obtain ⟨c₂, e₂, hs, hproj, hfr, hF₂, hv₂⟩ := hw.exists_sweepStep_tilt hT hg₁ x hq₀ hx₁ Q.1
    fun u hu => by
      rw [hY₁, (hcf₁ x hx₁).1]
      have hmem : ((1 - u) • P.1 + u • Q.1, Q.2) ∈ Metric.ball P₀ r := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hP hQ ⊢
        exact ⟨(convex_ball P₀.1 r) hP.1 hQ.1 (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel _ _), hQ.2⟩
      have h : IsVertexConfig Y ((1 - u) • P.1 + u • Q.1) Q.2 := (hball hmem).2
      exact h.congr fun y hy => ((hcf₁ y (hY₁.ge hy)).2).symm
  refine ⟨c₂, e₂, hr₁.tail hs, hs.isSweepGood, hch₁.trans ⟨hproj, hfr, fun y _ =>
    congrFun hv₂ y⟩, fun y hy => ⟨?_, ?_⟩⟩
  · rw [(hw.eq_of_mem_endsAt hs.isSweepGood.1 ((hproj x).trans hx₁) hy).2]
    exact hF₂
  · rw [congrFun hv₂ y]
    exact (hcf₁ y (Eq.trans (hproj y).symm hy)).2

/-- **The vertex follows a path.**  Along a continuous path of configurations in general position
steps lead from the configuration at the start to that at the end. -/
theorem IsSweepWindow.exists_sweepSteps_path (hq₀ : q₀ ∈ U)
    (hgood : IsSweepGood n A ψ χ K T c e)
    {p : ℝ → Coords × (Fin nE × Bool → Coords)} (hp : ContinuousOn p (Icc 0 1))
    (hconf : ∀ u ∈ Icc (0 : ℝ) 1, IsVertexConfig (endsAt e (ψ q₀)) (p u).1 (p u).2)
    (h0 : HasConfig ψ q₀ e (p 0)) :
    ∃ c' e', ReflTransGen (SweepStep n A ψ χ K T) (c, e) (c', e') ∧
      IsSweepGood n A ψ χ K T c' e' ∧ IsVertexChange ψ q₀ e e' ∧ HasConfig ψ q₀ e' (p 1) := by
  set Y := endsAt e (ψ q₀)
  let R : ℝ → ℝ → Prop := fun u u' => ∀
    (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)),
    IsSweepGood n A ψ χ K T c e → endsAt e (ψ q₀) = Y → HasConfig ψ q₀ e (p u) →
    ∃ c' e', ReflTransGen (SweepStep n A ψ χ K T) (c, e) (c', e') ∧
      IsSweepGood n A ψ χ K T c' e' ∧ IsVertexChange ψ q₀ e e' ∧ HasConfig ψ q₀ e' (p u')
  refine (isPreconnected_Icc.induction₂' R (fun u hu => ?_)
    (fun a b d _ _ _ hab hbd c e hg hY hcf => ?_) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)) c e hgood rfl h0
  · obtain ⟨W, hW, hWr⟩ := hw.exists_nhds_reach hT (n := n) (nC := nC) hq₀ (hconf u hu)
    filter_upwards [(hp u hu).preimage_mem_nhdsWithin hW] with u' hu'
    exact ⟨hWr _ (mem_of_mem_nhds hW) _ hu', hWr _ hu' _ (mem_of_mem_nhds hW)⟩
  · obtain ⟨c₁, e₁, hr₁, hg₁, hch₁, hcf₁⟩ := hab c e hg hY hcf
    obtain ⟨c₂, e₂, hr₂, hg₂, hch₂, hcf₂⟩ := hbd c₁ e₁ hg₁ ((hch₁.endsAt_eq _).trans hY) hcf₁
    exact ⟨c₂, e₂, hr₁.trans hr₂, hg₂, hch₁.trans hch₂, hcf₂⟩

end Skein.SLnCut
