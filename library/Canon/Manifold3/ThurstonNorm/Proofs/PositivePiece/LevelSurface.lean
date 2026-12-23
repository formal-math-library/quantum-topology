/-
The lifted levels of the fibre as surfaces, with their translations.
-/
import Canon.Other.Proofs.Lemmas.Topology.DeckGroup
import Canon.Manifold3.ThurstonNorm.Proofs.PositivePiece.LevelCharts
import Canon.Manifold3.ThurstonNorm.Proofs.PositivePiece.LiftedLevel

/-!
# Lifted levels as surfaces

On a simply connected covering space the levels over the integers of the lift of a forward map are
surfaces with their boundary over the boundary. Two points of one level with one image differ by a
deck transformation that keeps the lift. The flow carries the boundary into that of each level.

## Main results

* `Circle.eq_of_int_values`, `Circle.eq_one_iff_exists_int`
* `IsLocalHomeomorph.mem_manifoldBoundary_iff`
* `Circle.IsTransversePair.isManifold_liftedLevel`
* `Circle.exists_deck_level`
* `Circle.exists_boundary_retraction_liftedLevel`
-/

open scoped Topology Manifold ContDiff Real
open Set Filter Function

/-- A local homeomorphism keeps the boundary of manifolds. -/
theorem IsLocalHomeomorph.mem_manifoldBoundary_iff {n : ℕ} {X W : Type*} [TopologicalSpace X]
    [TopologicalSpace W] {p : X → W} (hp : IsLocalHomeomorph p) (x : X) :
    x ∈ Canon.manifoldBoundary n X ↔ p x ∈ Canon.manifoldBoundary n W := by
  obtain ⟨φ, hx, rfl⟩ := hp x
  exact Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff φ hx

namespace Circle

/-- A continuous function with integer values is constant on a preconnected set. -/
theorem eq_of_int_values {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {q : X → ℝ} (hq : ContinuousOn q S)
    (hint : ∀ y ∈ S, ∃ k : ℤ, q y = k) {a b : X} (ha : a ∈ S) (hb : b ∈ S) : q a = q b := by
  have key : ∀ {a b : X}, a ∈ S → b ∈ S → q a ≤ q b → q a = q b := fun {a b} ha hb hle => by
    obtain ⟨i, hi⟩ := hint a ha
    obtain ⟨j, hj⟩ := hint b hb
    rcases hle.eq_or_lt with h | h
    · exact h
    exfalso
    have hij : i < j := by exact_mod_cast hi ▸ hj ▸ h
    have hle' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    obtain ⟨c, hc, hcq⟩ := (hS.image q hq).ordConnected.out (mem_image_of_mem q ha)
      (mem_image_of_mem q hb)
      (show (i : ℝ) + 1 / 2 ∈ Icc (q a) (q b) by rw [hi, hj]; constructor <;> linarith)
    obtain ⟨k, hk⟩ := hint c hc
    have h1 : ((2 * k : ℤ) : ℝ) = ((2 * i + 1 : ℤ) : ℝ) := by push_cast; linarith
    have h2 : 2 * k = 2 * i + 1 := by exact_mod_cast h1
    omega
  rcases le_total (q a) (q b) with h | h
  exacts [key ha hb h, (key hb ha h).symm]

/-- A point is one exactly when its turn is an integer. -/
theorem eq_one_iff_exists_int {t : ℝ} {z : Circle} (h : Circle.exp (2 * π * t) = z) :
    z = 1 ↔ ∃ k : ℤ, t = k := by
  rw [← h, Circle.exp_eq_one]
  refine exists_congr fun k => ⟨fun hk => ?_, fun hk => by rw [hk]; ring⟩
  exact mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) (hk.trans (by ring))

variable {X W : Type*} [TopologicalSpace X] [TopologicalSpace W] {f : C(W, Circle)} {p : X → W}
  {u : C(X, ℝ)} (hu : ∀ x, Circle.exp (2 * π * u x) = f (p x))

include hu

/-- The points of a band about an integer over the fibre are those of its level. -/
theorem liftedBand_eq_level (k : ℤ) :
    {x | x ∈ u ⁻¹' Ioo ((k : ℝ) - 1 / 2) (k + 1 / 2) ∧ f (p x) = 1} = u ⁻¹' {(k : ℝ)} := by
  ext x
  refine ⟨fun ⟨hx, hx1⟩ => ?_, fun hx => ?_⟩
  · obtain ⟨m, hm⟩ := (eq_one_iff_exists_int (hu x)).1 hx1
    rw [mem_preimage, hm] at hx
    obtain rfl : m = k := by
      have h1 : |((m - k : ℤ) : ℝ)| < 1 := by
        push_cast
        exact abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have h2 : |m - k| < 1 := by exact_mod_cast h1
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h2)
    exact hm
  · have hx' : u x = k := hx
    exact ⟨by rw [mem_preimage, hx']; constructor <;> linarith,
      (eq_one_iff_exists_int (hu x)).2 ⟨k, hx'⟩⟩

/-- Two points of a level with one image differ by a deck transformation that keeps the lift. -/
theorem exists_deck_level [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hp : IsCoveringMap p) {a b : X} (hab : p a = p b) (huab : u a = u b) :
    ∃ d : X ≃ₜ X, d a = b ∧ (∀ y, p (d y) = p y) ∧ (∀ y, u (d y) = u y) ∧
      ∀ y, d y = y → a = b := by
  obtain ⟨d, hd⟩ := Canon.exists_deckTransformation_apply_eq hp (show p b = p a from hab.symm)
  replace hd : d.1 a = b := hd
  refine ⟨d.1, hd, d.2, fun y => sub_eq_zero.1 ?_, fun y hy => ?_⟩
  · rw [← show u (d.1 a) - u a = 0 by rw [hd, huab, sub_self]]
    refine eq_of_int_values isPreconnected_univ (q := fun y => u (d.1 y) - u y)
      (Continuous.continuousOn (by fun_prop)) (fun w _ => ?_) (mem_univ _) (mem_univ _)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hu (d.1 w)).trans ((congrArg f (d.2 w)).trans
      (hu w).symm))
    refine ⟨m, ?_⟩
    show u (d.1 w) - u w = m
    have : 2 * π * (u (d.1 w) - u w) = 2 * π * m := by rw [mul_sub, hm]; ring
    exact mul_left_cancel₀ (by positivity) this
  · rw [← hd]
    exact (congrFun (hp.eq_of_comp_eq d.1.continuous continuous_id (funext d.2) y hy) a).symm

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {f g : C(N, Circle)} {q : X → N} {u : C(X, ℝ)}

omit hu in
/-- **The lifted levels over integers are surfaces** with their boundary over the boundary. -/
theorem IsTransversePair.isManifold_liftedLevel [T2Space X] [SecondCountableTopology X]
    (h : IsTransversePair f g) (hq : IsLocalHomeomorph q)
    (hu : ∀ x, Circle.exp (2 * π * u x) = f (q x)) (k : ℤ) :
    Canon.IsTopologicalManifoldWithBoundary 2 (u ⁻¹' {(k : ℝ)}) ∧
      ∀ y : u ⁻¹' {(k : ℝ)}, y ∈ Canon.manifoldBoundary 2 (u ⁻¹' {(k : ℝ)}) ↔
        q y ∈ Canon.manifoldBoundary 3 N := by
  have := h.isManifold_fibre hq (O := u ⁻¹' Ioo ((k : ℝ) - 1 / 2) (k + 1 / 2))
    (isOpen_Ioo.preimage u.continuous)
  rwa [liftedBand_eq_level hu k] at this

end Circle

namespace Circle

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W] {f : C(W, Circle)}

/-- Each level is a retract of the covering space by a map that keeps the boundary. -/
theorem exists_boundary_retraction_liftedLevel
    (hf : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ))
    {v : (x : W) → TangentSpace (𝓡∂ n) x}
    (hv : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ n) W)))
    (htan : ∀ x, (𝓡∂ n).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin n)) (v x) 0 = 0)
    (hfv : ∀ x, 0 < angularSpeed (𝓡∂ n) f x (v x))
    {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {p : X → W} (hp : IsCoveringMap p) (u : C(X, ℝ))
    (hu : ∀ x, Circle.exp (2 * π * u x) = f (p x)) (t : ℝ) :
    ∃ r : C(X, X), (∀ x, u (r x) = t) ∧ (∀ x, u x = t → r x = x) ∧
      ∀ x, r x ∈ Canon.manifoldBoundary n X ↔ x ∈ Canon.manifoldBoundary n X := by
  obtain ⟨Φ, hΦ⟩ := exists_flow_hit hf hv htan hfv hp u hu
  obtain ⟨η, hη⟩ := hΦ t
  refine ⟨⟨fun x => Φ (η x) x, Φ.continuous η.continuous continuous_id⟩, fun x => (hη x).1,
    fun x hx => ?_, fun x => ?_⟩
  · show Φ (η x) x = x
    rw [← (hη x).2 0 ((congrArg u (Φ.map_zero_apply x)).trans hx)]
    exact Φ.map_zero_apply x
  · exact (Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff
      (Φ.toHomeomorph (η x)).toOpenPartialHomeomorph (mem_univ x)).symm

end Circle
