/-
The cone metric of a deformed hyperbolic structure.
-/
import Canon.Lemmas.RefinedNotions.DeformedVolume.ConeAtlas
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.ConeEnd

/-!
# The cone metric of a deformed structure

A deformed structure whose meridian is a rotation through `α` gives a cone metric of cone angle `α`
on the space that is closed up by a tube, if the tube is the twisted end.

## Main result

* `RefinedNotions.exists_isConeManifold_of_developingPair`
-/

open Set Topology Real
open Hyperbolic Canon.DeformedEnd
open scoped MatrixGroups

noncomputable section

namespace RefinedNotions

/-- **The cone metric of a deformed structure.** -/
theorem exists_isConeManifold_of_developingPair {M : Type*} [t : TopologicalSpace M]
    [CompactSpace M] [ConnectedSpace M] [T2Space M] {K : Set M} {α : ℝ} [hα : Fact (0 < α)]
    (hα' : α < 2 * π) {Γ : Subgroup (Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3)}
    (F : Canon.HyperbolicDevelopingPair Γ) {q : Canon.UpperHalfSpace3 → M}
    (hq : IsLocalHomeomorph q) (hqK : range q = Kᶜ)
    (hΓ : ∀ p p', q p = q p' ↔ ∃ γ : Γ, γ • p = p') {f : Circle × ℂ → M} (hf : IsOpenEmbedding f)
    (hfK : ∀ v, f v ∈ K ↔ v.2 = 0) (hK : K ⊆ range f) {τ T : ℂ} (hτ : τ.im ≠ 0) (hT : T.im ≠ 0)
    {g k : SL(2, ℂ)} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hdev : ∀ p, t₀ < p.height →
      F.developingMap (g • p) = k • endModel τ T (α * Complex.I) p)
    (hqf : ∀ (x y t : ℝ) (ht : t₀ < t),
      q (g • ⟨x + y * τ + endTwist α T t₀ t * (τ - T.re), t, ht₀.trans ht⟩) =
        f (Circle.exp (2 * π * y), Complex.exp ((2 * π * x : ℝ) * Complex.I) / t)) :
    ∃ m : MetricSpace M, m.toUniformSpace.toTopologicalSpace = t ∧
      @IsConeManifold M m K fun _ => α := by
  let P : ℝ × ℝ × ℝ → Canon.UpperHalfSpace3 := fun v =>
    g • ⟨v.1 + v.2.1 * τ + endTwist α T t₀ (max v.2.2 t₀) * (τ - T.re), max v.2.2 t₀,
      ht₀.trans_le (le_max_right _ _)⟩
  have hP : Continuous P := by
    have := continuous_endTwist α T t₀
    refine Continuous.const_smul (Canon.LatticeCusp.continuous_of_coordinates ?_ ?_) g
    · show Continuous fun v : ℝ × ℝ × ℝ =>
        (v.1 + v.2.1 * τ + endTwist α T t₀ (max v.2.2 t₀) * (τ - T.re) : ℂ)
      fun_prop
    · show Continuous fun v : ℝ × ℝ × ℝ => max v.2.2 t₀
      fun_prop
  have hPv : ∀ v : ℝ × ℝ × ℝ, ∀ hv : t₀ < v.2.2,
      P v = g • ⟨v.1 + v.2.1 * τ + endTwist α T t₀ v.2.2 * (τ - T.re), v.2.2, ht₀.trans hv⟩ :=
    fun v hv => by simp only [P, max_eq_left hv.le]
  refine exists_isConeManifold hα' hq hqK
    (D := fun p => Hyperbolic.UpperHalfSpace.toOther.symm (F.developingMap p))
    (Hyperbolic.UpperHalfSpace.toOther.symm.toHomeomorph.isLocalHomeomorph.comp
      F.isLocalHomeomorph) (fun p p' h => ?_) hf hfK hK hT ht₀ (P := P)
    (fun v hv => ⟨hP.continuousAt, (congrArg q (hPv v hv)).trans (hqf _ _ _ hv)⟩) fun v hv => ?_
  · obtain ⟨γ, rfl⟩ := (hΓ p p').1 h
    refine ⟨fun a => γ • a, γ.1.continuous, rfl, fun a => ⟨((hΓ _ _).2 ⟨γ, rfl⟩).symm, fun b => ?_⟩⟩
    rw [F.map_smul, F.map_smul, IsometryEquiv.dist_eq, IsometryEquiv.dist_eq, IsometryEquiv.dist_eq]
  · obtain ⟨U, hU, h⟩ := exists_nhds_dist_core hτ hT t₀ v (α := α)
    refine ⟨U ∩ {a | t₀ < a.2.2}, Filter.inter_mem hU ((isOpen_lt (by fun_prop)
      (by fun_prop)).mem_nhds hv), fun a ha b hb => ?_⟩
    have h1 : ∀ a : ℝ × ℝ × ℝ, ∀ ha : t₀ < a.2.2, F.developingMap (P a) =
        k • endModel τ T (α * Complex.I)
          ⟨a.1 + a.2.1 * τ + endTwist α T t₀ a.2.2 * (τ - T.re), a.2.2, ht₀.trans ha⟩ :=
      fun a ha => (congrArg _ (hPv a ha)).trans (hdev _ ha)
    rw [h a ha.1 b hb.1 (ht₀.trans ha.2) (ht₀.trans hb.2), h1 a ha.2, h1 b hb.2,
      IsometryEquiv.dist_eq, dist_smul]

end RefinedNotions
