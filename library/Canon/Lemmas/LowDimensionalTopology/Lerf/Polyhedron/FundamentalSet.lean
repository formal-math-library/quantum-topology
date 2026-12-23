/-
A compact fundamental set for the points near an orbit, with a generic centre.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.DefectArea
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Fundamental sets with a generic centre

For a countable group of isometries of hyperbolic 3-space, acting properly on the orbit of a
point, the points nearest to a centre in their orbits form a compact fundamental set of the points
within a given distance of the orbit. Bisectors have empty interior, so the centre can be chosen
such that each of countably many given orbits has exactly one nearest point.

## Main results

* `LowDimensionalTopology.Polyhedron.exists_compact_fundamentalSet`
-/

open Hyperbolic Hyperbolic.UpperHalfSpace Set Metric Real

noncomputable section

namespace LowDimensionalTopology.Polyhedron

/-- The bisector of two different points has empty interior. -/
theorem interior_bisector_eq_empty {a b : UpperHalfSpace} (h : a ≠ b) :
    interior {c | dist a c = dist b c} = ∅ := by
  by_contra hne
  obtain ⟨x, hxU, hli⟩ := exists_linearIndependent_toHyperboloid isOpen_interior
    (nonempty_iff_ne_empty.2 hne)
  refine h (toHyperboloid_injective (sub_eq_zero.1 (eq_zero_of_lorentz_eq_zero hli fun j => ?_)))
  have hj : x j ∈ {c | dist a c = dist b c} := interior_subset (hxU j)
  rw [mem_ofPred_eq] at hj
  rw [map_sub, LinearMap.sub_apply, lorentz_toHyperboloid, lorentz_toHyperboloid, hj, sub_self]

/-- **A compact fundamental set with a generic centre.** It meets the orbit of every point within
`R` of the orbit of `o`, and each orbit of a given finite set at most once as a set of points. -/
theorem exists_compact_fundamentalSet {G : Type*} [Group G] [Countable G]
    (ρ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (o : UpperHalfSpace)
    (hproper : ∀ r : ℝ, {g | dist o (ρ g o) ≤ r}.Finite)
    (V : Finset UpperHalfSpace) (R : ℝ) :
    ∃ F : Set UpperHalfSpace, IsCompact F ∧ (∀ p, (∃ g, dist p (ρ g o) ≤ R) → ∃ g, ρ g p ∈ F) ∧
      ∃ S : Finset UpperHalfSpace, S.card ≤ V.card ∧ ∀ v ∈ V, ∀ g, ρ g v ∈ F → ρ g v ∈ S := by
  classical
  let ι := {x : (UpperHalfSpace × G × G) // x.1 ∈ V ∧ ρ x.2.1 x.1 ≠ ρ x.2.2 x.1}
  have : Countable ι := by
    have : Countable {v // v ∈ V} := inferInstance
    refine (Function.Injective.countable
      (f := fun x : ι => ((⟨x.1.1, x.2.1⟩ : {v // v ∈ V}), x.1.2)) fun x y h => ?_)
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Subtype.ext (Prod.ext (congrArg Subtype.val h1) h2)
  let U : ι → Set UpperHalfSpace := fun x =>
    {c | dist (ρ x.1.2.1 x.1.1) c = dist (ρ x.1.2.2 x.1.1) c}ᶜ
  have hdense : Dense (⋂ x, U x) := dense_iInter_of_isOpen
    (fun x => (isClosed_eq (continuous_const.dist continuous_id)
      (continuous_const.dist continuous_id)).isOpen_compl)
    (fun x => interior_eq_empty_iff_dense_compl.1 (interior_bisector_eq_empty x.2.2))
  obtain ⟨c, hc, hco⟩ := Metric.dense_iff.1 hdense o 1 one_pos
  rw [mem_ball] at hc
  rw [mem_iInter] at hco
  set F := {p | ∀ g, dist p c ≤ dist (ρ g p) c} ∩ closedBall c (R + 1) with hF
  refine ⟨F, (isCompact_closedBall c (R + 1)).inter_left ?_, fun p ⟨g₁, hg₁⟩ => ?_, ?_⟩
  · simp only [ofPred_forall]
    exact isClosed_iInter fun g => isClosed_le (continuous_id.dist continuous_const)
      ((ρ g).continuous.dist continuous_const)
  · set A := {g | dist (ρ g p) c ≤ R + 1}
    have hA : A.Finite := by
      refine (hproper (R + 1 + dist p o + dist c o)).subset fun g hg => ?_
      have h1 := dist_triangle4 o c (ρ g p) (ρ g o)
      rw [(ρ g).dist_eq, dist_comm o c, dist_comm c (ρ g p)] at h1
      show dist o (ρ g o) ≤ _
      simp only [A, mem_ofPred_eq] at hg
      linarith
    have hA' : g₁⁻¹ ∈ A := by
      show dist (ρ g₁⁻¹ p) c ≤ R + 1
      refine (dist_triangle _ o _).trans (add_le_add (le_of_eq_of_le ?_ hg₁) ?_)
      · rw [← (ρ g₁).dist_eq, map_inv, IsometryEquiv.apply_inv_self]
      · rw [dist_comm]; exact hc.le
    obtain ⟨g₀, hg₀, hmin⟩ := hA.exists_minimalFor (fun g => dist (ρ g p) c) _ ⟨_, hA'⟩
    refine ⟨g₀, fun g => ?_, hg₀⟩
    have e : ρ (g * g₀) p = ρ g (ρ g₀ p) := by rw [map_mul, IsometryEquiv.mul_apply]
    rw [← e]
    rcases le_total (dist (ρ g₀ p) c) (dist (ρ (g * g₀) p) c) with h | h
    · exact h
    · exact hmin (show g * g₀ ∈ A from h.trans hg₀) h
  · let f : UpperHalfSpace → UpperHalfSpace := fun v =>
      if h : ∃ g, ρ g v ∈ F then ρ h.choose v else v
    refine ⟨V.image f, Finset.card_image_le, fun v hv g hg => Finset.mem_image.2 ⟨v, hv, ?_⟩⟩
    have hex : ∃ g, ρ g v ∈ F := ⟨g, hg⟩
    simp only [f, dif_pos hex]
    have h' := hex.choose_spec
    generalize hex.choose = k at h'
    by_contra hne
    refine hco ⟨(v, k, g), hv, hne⟩ ?_
    have e : ∀ a b : G, ρ (a * b⁻¹) (ρ b v) = ρ a v := fun a b => by
      rw [← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel_right]
    have h1 := h'.1 (g * k⁻¹)
    have h2 := hg.1 (k * g⁻¹)
    rw [e] at h1 h2
    exact le_antisymm h1 h2

end LowDimensionalTopology.Polyhedron
