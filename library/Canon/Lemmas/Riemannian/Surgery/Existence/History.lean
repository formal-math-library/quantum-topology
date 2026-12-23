/-
Histories of bubbling-off solutions.
-/
import Canon.Lemmas.Riemannian.HamiltonIvey.Pinching
import Canon.Lemmas.Riemannian.Surgery.Existence.CanonicalNeighbourhood
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.CapMetric
import Canon.Manifold.Orientation

/-!
# Histories of bubbling-off solutions

A bubbling-off solution is a finite sequence of Ricci flows on closed orientable three-manifolds,
each on a closed interval of times, where at the end of each interval a surgery removes part of
the region of large curvature: the manifold after the surgery shares an open set, isometrically,
with the one before, and the rest of it is covered by the cores of caps close to the standard one,
put in at necks of scale about `h⁻²`.

A history is such a sequence seen from its last stage, so that points are followed backwards in
time. What a surgery does to the topology is not part of it.

* `Riemannian.Surgery.ClosedThree`, `Stage`, `History`: the sequence.
* `Riemannian.Surgery.IsSurgeryCap`: a cap put in by a surgery.
* `Riemannian.Surgery.SurgeryParams`, `IsSurgery`, `History.IsBubblingOff`: the conditions.
* `Riemannian.Surgery.History.ForallTimes`, `History.first`: conditions on all times, first stage.
* `Riemannian.Surgery.History.CanonicalBefore`: canonical neighbourhoods before a time.
* `Riemannian.Surgery.History.IsNoncollapsed`: non-collapsing at all times.
* `Riemannian.Surgery.History.ForallBack`: a condition along the trajectory of a point.
* `Riemannian.Surgery.History.IsUnscathed`, `History.family`: a point that no surgery removed back
  to a time, and the metrics seen from a parametrisation of such points.
-/

open scoped Manifold ContDiff
open Bundle Set Metric

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

open Coord (Space)

universe u

/-- A closed orientable smooth three-manifold, possibly empty or disconnected. -/
structure ClosedThree : Type (u + 1) where
  /-- The points. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [chartedSpace : ChartedSpace (Space 3) carrier]
  [isManifold : IsManifold (𝓡 3) ∞ carrier]
  /-- The manifold is orientable. -/
  orientable : Nonempty (Manifold.Orientation (𝓡 3) carrier)

instance (M : ClosedThree) : TopologicalSpace M.carrier := M.topologicalSpace

instance (M : ClosedThree) : T2Space M.carrier := M.t2Space

instance (M : ClosedThree) : CompactSpace M.carrier := M.compactSpace

instance (M : ClosedThree) : ChartedSpace (Space 3) M.carrier := M.chartedSpace

instance (M : ClosedThree) : IsManifold (𝓡 3) ∞ M.carrier := M.isManifold

/-- A smooth metric on a closed three-manifold. -/
abbrev ClosedThree.Metric (X : ClosedThree.{u}) : Type u :=
  ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : X.carrier => TangentSpace (𝓡 3) x)

/-- One smooth piece of a bubbling-off solution. -/
structure Stage : Type (u + 1) where
  /-- The manifold of the stage. -/
  space : ClosedThree.{u}
  /-- The time at which it starts. -/
  start : ℝ
  /-- The time at which it ends. -/
  finish : ℝ
  /-- The metrics. -/
  metric : ℝ → space.Metric
  /-- They are a Ricci flow. -/
  flow : IsRicciFlowOn metric (Icc start finish)

/-- A sequence of stages with the identifications at the surgeries, seen from the last stage: the
identification is defined on the part of the new manifold that was already there. -/
inductive History : Stage.{u} → Type (u + 1)
  | start (S : Stage.{u}) : History S
  | surgery {A : Stage.{u}} (H : History A) (B : Stage.{u})
      (old : OpenPartialHomeomorph B.space.carrier A.space.carrier) : History B

/-- A cap put in by surgery: a parametrisation of the ball of radius `exp (1/δ)` that pulls `Q g`
back to within `δ` of the standard cap, measured like necks where `|x|` is large. -/
structure IsSurgeryCap {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    [IsManifold (𝓡 3) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
    (δ Q : ℝ) (ψ : Space 3 → M) : Prop where
  /-- The parametrisation is smooth. -/
  contMDiffOn : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ (Metric.ball 0 (Real.exp δ⁻¹))
  /-- The parametrisation is injective. -/
  injOn : InjOn ψ (Metric.ball 0 (Real.exp δ⁻¹))
  /-- The rescaled pullback is close to the standard cap. -/
  close : ∀ j : ℕ, (j : ℝ) ≤ δ⁻¹ → ∀ x ∈ Metric.ball (0 : Space 3) (Real.exp δ⁻¹),
    (1 + ‖x‖) ^ (2 + j) *
      ‖iteratedFDeriv ℝ j (fun z => Q • pullback g ψ z - StandardCap.capCoord z) x‖ ≤ δ

/-- The parameters of bubbling-off: `ε`, `C` of the canonical neighbourhoods and their scale `r`,
the quality `δ` and the scale `h` of the surgery necks, the threshold `Θ` and the horizon `T`. -/
structure SurgeryParams where
  /-- The quality of canonical neighbourhoods. -/
  ε : ℝ
  /-- The constant of canonical neighbourhoods. -/
  C : ℝ
  /-- The scale below which there are canonical neighbourhoods. -/
  r : ℝ
  /-- The quality of the surgery necks. -/
  δ : ℝ
  /-- The scale of the surgery necks. -/
  h : ℝ
  /-- The value of the scalar curvature at which surgery is done. -/
  Θ : ℝ
  /-- The horizon. -/
  T : ℝ

/-- A stage lasts for a positive time. -/
theorem Stage.start_lt_finish (S : Stage.{u}) : S.start < S.finish := by
  obtain ⟨t, ht, t', ht', hlt⟩ := S.flow.nontrivial.exists_lt
  exact (ht.1.trans_lt hlt).trans_le ht'.2

/-- At the time `t` the ball of radius `s` about `x` has volume at least `κ s³` if `|Rm| ≤ s⁻²`
on it. -/
def Stage.IsNoncollapsedAt (S : Stage.{u}) (κ t : ℝ) (x : S.space.carrier) (s : ℝ) : Prop :=
  (∀ y ∈ Riemannian.ball (S.metric t) x s, curvatureNorm (S.metric t) y ≤ (s ^ 2)⁻¹) →
    ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier],
      ENNReal.ofReal (κ * s ^ 3) ≤
        Riemannian.volumeMeasure (S.metric t) (Riemannian.ball (S.metric t) x s)

/-- The conditions on one stage: times in `[0, T]`, pinching, scalar curvature at most `Θ`. -/
structure Stage.IsValid (P : SurgeryParams) (S : Stage.{u}) : Prop where
  /-- The times are non-negative. -/
  start_nonneg : 0 ≤ S.start
  /-- The times are within the horizon. -/
  finish_le : S.finish ≤ P.T
  /-- The curvature is pinched. -/
  pinched : ∀ t ∈ Icc S.start S.finish, HamiltonIvey.IsPinched (S.metric t) t
  /-- The scalar curvature does not pass the threshold. -/
  scal_le : ∀ t ∈ Icc S.start S.finish, ∀ x, Global.scal (S.metric t) x ≤ P.Θ

/-- **A surgery** between the stages `A` and `B`: at the threshold, the common part is isometric,
what is new lies in the cores of standard caps attached at `δ`-necks of scale within the factor `2`
of `h⁻²`, every component reaches `R ≤ 2 r⁻²`, the new maximum of `R` is at most `Θ / 2`, and the
volume does not grow. The open cores
are new, so the boundary of the common part lies on the middle spheres of those necks. -/
structure IsSurgery (P : SurgeryParams) (A B : Stage.{u})
    (old : OpenPartialHomeomorph B.space.carrier A.space.carrier) : Prop where
  /-- The new stage starts when the old one ends. -/
  time_eq : B.start = A.finish
  /-- The threshold has been reached. -/
  exists_scal_eq : ∃ x, Global.scal (A.metric A.finish) x = P.Θ
  /-- The new curvature is at most half of the threshold. -/
  scal_le_half : ∀ x, Global.scal (B.metric B.start) x ≤ P.Θ / 2
  /-- The identification is smooth. -/
  contMDiffOn_old : ContMDiffOn (𝓡 3) (𝓡 3) ∞ old old.source
  /-- So is its inverse. -/
  contMDiffOn_old_symm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ old.symm old.target
  /-- It is an isometry. -/
  isometry : ∀ x ∈ old.source, ∀ v w, (A.metric A.finish).inner (old x)
    (mfderiv (𝓡 3) (𝓡 3) old x v) (mfderiv (𝓡 3) (𝓡 3) old x w) = (B.metric B.start).inner x v w
  /-- The new part lies in the cores of standard caps attached at necks of the old manifold. -/
  exists_cap : ∀ x ∉ old.source, ∃ (Q : ℝ) (ψ : Space 3 → B.space.carrier)
      (φ : Space 3 → A.space.carrier),
    (P.h ^ 2)⁻¹ / 2 ≤ Q ∧ Q ≤ 2 * (P.h ^ 2)⁻¹ ∧
    IsSurgeryCap (B.metric B.start) P.δ Q ψ ∧ x ∈ ψ '' closedBall 0 1 ∧
    Disjoint (ψ '' Metric.ball 0 1) old.source ∧
    IsNeck (A.metric A.finish) P.δ Q φ ∧
    ∀ z ∈ shell 3 P.δ⁻¹, 1 < ‖z‖ → ψ z ∈ old.source ∧ old (ψ z) = φ z
  /-- No component consists of large curvature alone. -/
  exists_scal_le : ∀ x : B.space.carrier,
    ∃ y ∈ connectedComponent x, Global.scal (B.metric B.start) y ≤ 2 * (P.r ^ 2)⁻¹
  /-- The volume does not grow. -/
  volume_le : ∀ [MeasurableSpace A.space.carrier] [BorelSpace A.space.carrier]
    [MeasurableSpace B.space.carrier] [BorelSpace B.space.carrier],
    (Riemannian.volumeMeasure (B.metric B.start)).real univ ≤
      (Riemannian.volumeMeasure (A.metric A.finish)).real univ

namespace History

/-- The history is a bubbling-off solution with parameters `P` from a normalised metric: at time
`0` the curvature is at most `1`. -/
def IsBubblingOff (P : SurgeryParams) : {S : Stage.{u}} → History S → Prop
  | _, .start S => S.start = 0 ∧ S.IsValid P ∧ ∀ x, curvatureNorm (S.metric 0) x ≤ 1
  | _, .surgery (A := A) H B old => H.IsBubblingOff P ∧ IsSurgery P A B old ∧ B.IsValid P

/-- A condition at all times of all stages of the history. -/
def ForallTimes (p : Stage.{u} → ℝ → Prop) : {S : Stage.{u}} → History S → Prop
  | _, .start S => ∀ t ∈ Icc S.start S.finish, p S t
  | _, .surgery H B _ => H.ForallTimes p ∧ ∀ t ∈ Icc B.start B.finish, p B t

/-- The first stage of the history. -/
def first : {S : Stage.{u}} → History S → Stage.{u}
  | _, .start S => S
  | _, .surgery H _ _ => H.first

/-- All times of the history before `b` have canonical neighbourhoods. -/
def CanonicalBefore (P : SurgeryParams) (b : ℝ) {S : Stage.{u}} (H : History S) : Prop :=
  H.ForallTimes fun S t => t < b → HasCanonicalNeighbourhoods (S.metric t) P.ε P.C P.r

/-- At all times of the history, a ball of radius `s ≤ ρ` on which `|Rm| ≤ s⁻²` has volume at
least `κ s³`. -/
def IsNoncollapsed (κ ρ : ℝ) {S : Stage.{u}} (H : History S) : Prop :=
  H.ForallTimes fun S t => ∀ x s, 0 < s → s ≤ ρ → S.IsNoncollapsedAt κ t x s

/-- A condition along the trajectory of a point of the last stage, at the times back to `s` at
which it exists. -/
def ForallBack (p : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop) (s : ℝ) :
    {S : Stage.{u}} → History S → S.space.carrier → Prop
  | _, .start S, x => ∀ t ∈ Icc (max s S.start) S.finish, p S t x
  | _, .surgery H B old, x => (∀ t ∈ Icc (max s B.start) B.finish, p B t x) ∧
      (s < B.start → x ∈ old.source → H.ForallBack p s (old x))

/-- No surgery removed or made the point of the last stage after the time `s`. -/
def IsUnscathed (s : ℝ) : {S : Stage.{u}} → History S → S.space.carrier → Prop
  | _, .start S, _ => S.start ≤ s
  | _, .surgery H B old, x => B.start ≤ s ∨ x ∈ old.source ∧ H.IsUnscathed s (old x)

/-- The metrics of the history seen through a parametrisation `φ` of unscathed points of its last
stage. -/
def family : {S : Stage.{u}} → History S → (Space 3 → S.space.carrier) → ℝ → Space 3 →
    Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ
  | _, .start S, φ, t => pullback (S.metric t) φ
  | _, .surgery H B old, φ, t =>
      if B.start ≤ t then pullback (B.metric t) φ else H.family (old ∘ φ) t

variable {P : SurgeryParams} {S : Stage.{u}} {H : History S}

/-- The last stage of a bubbling-off solution is valid. -/
theorem IsBubblingOff.isValid (h : H.IsBubblingOff P) : S.IsValid P := by
  cases H with
  | start S => exact h.2.1
  | surgery H B old => exact h.2.2

/-- A weaker condition holds at all times as well. -/
theorem ForallTimes.imp {p q : Stage.{u} → ℝ → Prop} (hpq : ∀ S t, p S t → q S t) :
    ∀ {S : Stage.{u}} {H : History S}, H.ForallTimes p → H.ForallTimes q
  | _, .start S, h => fun t ht => hpq S t (h t ht)
  | _, .surgery _ B _, h => ⟨ForallTimes.imp hpq h.1, fun t ht => hpq B t (h.2 t ht)⟩

/-- A condition at all times gives one along every trajectory. -/
theorem ForallTimes.forallBack {p : Stage.{u} → ℝ → Prop}
    {q : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop} (hpq : ∀ S t, p S t → ∀ x, q S t x)
    {s : ℝ} :
    ∀ {S : Stage.{u}} {H : History S}, H.ForallTimes p → ∀ x, H.ForallBack q s x
  | _, .start S, h, x => fun t ht => hpq S t (h t ⟨(le_max_right _ _).trans ht.1, ht.2⟩) x
  | _, .surgery _ B _, h, x => ⟨fun t ht => hpq B t (h.2 t ⟨(le_max_right _ _).trans ht.1, ht.2⟩) x,
      fun _ _ => ForallTimes.forallBack hpq h.1 _⟩

/-- Canonical neighbourhoods before a later time give those before an earlier one. -/
theorem CanonicalBefore.mono {b b' : ℝ} (hb : b' ≤ b) (h : H.CanonicalBefore P b) :
    H.CanonicalBefore P b' :=
  ForallTimes.imp (fun _ _ hp hlt => hp (hlt.trans_le hb)) h

/-- A point unscathed back to a time is unscathed back to every later time. -/
theorem IsUnscathed.mono {s s' : ℝ} (hs : s ≤ s') :
    ∀ {S : Stage.{u}} {H : History S} {x : S.space.carrier},
      H.IsUnscathed s x → H.IsUnscathed s' x
  | _, .start _, _, h => h.trans hs
  | _, .surgery _ _ _, _, h => h.imp (fun h1 => h1.trans hs)
      fun h1 => ⟨h1.1, IsUnscathed.mono hs h1.2⟩

/-- During the last stage the family is the pullback of its metrics. -/
theorem family_eq_of_start_le {t : ℝ} (ht : S.start ≤ t) (φ : Space 3 → S.space.carrier) :
    H.family φ t = pullback (S.metric t) φ := by
  cases H with
  | start S => rfl
  | surgery H B old => exact if_pos ht

end History

end Riemannian.Surgery
