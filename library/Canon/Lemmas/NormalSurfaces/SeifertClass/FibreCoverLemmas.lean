/-
The deck group of a cover by the plane times the circle.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.Cover
import Canon.Lemmas.Topology.CircleLog
import Canon.Lemmas.Topology.ProperlyDiscontinuous

/-!
# The deck group of a cover by the plane times the circle

The deck transformations move the circles as the induced homeomorphisms of the plane move their
points, and of the plane as well they move a compact set onto one meeting another only finitely
often.  So all but finitely many translates of a closed disc avoid a given point and carry an
angle about it.

## Main results

* `NormalSurfaces.SeifertClass.FibreCover.finite_planeMap_image_inter`: finitely many translates
  of a compact set of the plane meet another.
* `NormalSurfaces.SeifertClass.FibreCover.eventually_exists_angle`: angles on translates of discs.
-/

open Manifold3 Filter Topology
open scoped unitInterval

universe u

noncomputable section

namespace NormalSurfaces.SeifertClass

namespace FibreCover

variable {M : Type u} [TopologicalSpace M] {S : SeifertFibration M} {G : Type*} [Group G]
  (P : FibreCover S G)

/-- The projection is a covering map. -/
theorem isCoveringMap : IsCoveringMap P.proj :=
  let := P.action
  P.isQuotientCoveringMap.isCoveringMap

/-- The deck transformations lie over the identity. -/
theorem proj_deck (q : G) (a : ℂ × Circle) : P.proj (P.deck q a) = P.proj a :=
  let := P.action
  P.isQuotientCoveringMap.map_smul q

/-- Points over one point are translates of each other. -/
theorem exists_deck_eq {a b : ℂ × Circle} (h : P.proj a = P.proj b) : ∃ q, P.deck q b = a :=
  let := P.action
  P.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 h

/-- The deck transformations are continuous. -/
theorem continuous_deck (q : G) : Continuous (P.deck q) :=
  let := P.action
  P.isQuotientCoveringMap.continuous_const_smul q

/-- The identity of the deck group. -/
@[simp] theorem deck_one (a : ℂ × Circle) : P.deck 1 a = a :=
  let := P.action
  one_smul G a

/-- Products in the deck group. -/
theorem deck_mul (q q' : G) (a : ℂ × Circle) : P.deck (q * q') a = P.deck q (P.deck q' a) :=
  let := P.action
  mul_smul q q' a

/-- The deck group acts freely. -/
theorem deck_left_injective (a : ℂ × Circle) : Function.Injective fun q => P.deck q a := by
  let := P.action
  have := P.isQuotientCoveringMap.isCancelSMul
  exact fun q q' h => IsCancelSMul.right_cancel q q' a h

/-- The planar part of a translate. -/
theorem fst_deck (q : G) (a : ℂ × Circle) : (P.deck q a).1 = P.planeMap q a.1 :=
  P.fst_smul q a.1 a.2 1

/-- The identity on the plane. -/
@[simp] theorem planeMap_one (z : ℂ) : P.planeMap 1 z = z := by
  rw [planeMap, deck_one]

/-- Products on the plane. -/
theorem planeMap_mul (q q' : G) (z : ℂ) :
    P.planeMap (q * q') z = P.planeMap q (P.planeMap q' z) := by
  rw [planeMap, deck_mul, fst_deck]
  rfl

/-- The maps of the plane are continuous. -/
@[fun_prop] theorem continuous_planeMap (q : G) : Continuous (P.planeMap q) :=
  continuous_fst.comp ((P.continuous_deck q).comp (by fun_prop))

/-- Only finitely many translates of a compact set meet a compact set. -/
theorem finite_deck_image_inter {K L : Set (ℂ × Circle)} (hK : IsCompact K) (hL : IsCompact L) :
    {q | (P.deck q '' K ∩ L).Nonempty}.Finite := by
  let := P.action
  have hP := P.isQuotientCoveringMap
  have := hP.toContinuousConstSMul
  have := S.isOrientableManifold.1
  have : T2Space (MulAction.orbitRel.Quotient G (ℂ × Circle)) :=
    .of_injective_continuous
      (f := Quotient.lift P.proj fun _ _ h => hP.apply_eq_iff_mem_orbit.2 h)
      (fun x y => Quotient.inductionOn₂ x y fun _ _ h =>
        Quotient.sound (hP.apply_eq_iff_mem_orbit.1 h))
      (hP.continuous.quotient_lift _)
  refine (finite_setOf_image_inter_nonempty_of_isCompact hP.disjoint (hK.union hL)).subset ?_
  rintro q ⟨_, ⟨a, ha, rfl⟩, hq⟩
  exact ⟨_, ⟨a, Or.inl ha, rfl⟩, Or.inr hq⟩

/-- Only finitely many translates of a compact set of the plane meet a compact set. -/
theorem finite_planeMap_image_inter {A B : Set ℂ} (hA : IsCompact A) (hB : IsCompact B) :
    {q | (P.planeMap q '' A ∩ B).Nonempty}.Finite := by
  refine (P.finite_deck_image_inter (hA.prod isCompact_univ) (hB.prod isCompact_univ)).subset ?_
  rintro q ⟨_, ⟨z, hz, rfl⟩, hq⟩
  exact ⟨_, ⟨(z, 1), ⟨hz, trivial⟩, rfl⟩, hq, trivial⟩

/-- An angle about `y` on the translate by `q` of a disc: the turning of a translated path in it
is the difference of the values at its ends. -/
def IsAngle (y : ℂ) (q : G) (R : ℝ) (u : ℂ → ℝ) : Prop :=
  ∀ δ : I → ℂ, Continuous δ → (∀ t, δ t ∈ Metric.closedBall 0 R) →
    turning y (fun t => P.planeMap q (δ t)) = u (δ 1) - u (δ 0)

/-- All but finitely many translates of a disc have angles about a point. -/
theorem eventually_exists_angle (y : ℂ) (R : ℝ) :
    ∀ᶠ q in cofinite, ∃ u, P.IsAngle y q R u := by
  refine eventually_cofinite.2 ((P.finite_planeMap_image_inter
    (isCompact_closedBall 0 (max R 1)) (isCompact_singleton (x := y))).subset fun q hq => ?_)
  by_contra hne
  have h1 : 0 < max R 1 := lt_max_of_lt_right one_pos
  have hmem : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      (max R 1 : ℝ) • z ∈ Metric.closedBall (0 : ℂ) (max R 1) := fun z hz => by
    simpa [norm_smul, abs_of_pos h1] using
      mul_le_of_le_one_right h1.le (mem_closedBall_zero_iff.1 hz)
  obtain ⟨l, hl, hexp⟩ := CircleLog.exists_continuousOn_log_closedBall
    (fun z => P.planeMap q ((max R 1 : ℝ) • z) - y) (by fun_prop) fun z hz h =>
      hne ⟨_, ⟨_, hmem z hz, rfl⟩, sub_eq_zero.1 h⟩
  refine hq ⟨fun z => (l ((max R 1)⁻¹ • z)).im / (2 * Real.pi), fun δ hδ hs => ?_⟩
  have hball : ∀ t, (max R 1)⁻¹ • δ t ∈ Metric.closedBall (0 : ℂ) 1 := fun t => by
    have h2 := (mem_closedBall_zero_iff.1 (hs t)).trans (le_max_left R 1)
    simpa [norm_smul, abs_of_pos h1, inv_mul_le_iff₀ h1] using h2
  rw [turning_eq ⟨fun t => l ((max R 1)⁻¹ • δ t), hl.comp (by fun_prop)⟩ fun t => ?_]
  · exact sub_div _ _ _
  · simp only [ContinuousMap.coe_mk]
    rw [hexp _ (hball t), smul_inv_smul₀ h1.ne']

end FibreCover

end NormalSurfaces.SeifertClass
