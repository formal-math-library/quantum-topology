/-
Subfactor planar algebras are the operations computed in a subfactor calculus.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.CalculusSubfactor
import Canon.Lemmas.PlanarAlgebra.Embedding.GraphEmbedding

/-!
# Subfactor planar algebras and subfactor calculi

The library has subfactor planar algebras as the condition `ShadedPlanar.IsSubfactor` on the
operations of all shaded tangles, and as the structure `PlanarEmbedding.SubfactorCalculus`, which
lists cups, caps and insertions with their relations. The operations of shaded tangles form a
subfactor planar algebra exactly when they are the operations of a subfactor calculus, read off
its elements with an even number of points.

## Main results

* `SharedLemmasB.isSubfactor_iff_exists_subfactorCalculus`.
-/

namespace SharedLemmasB

open PlanarEmbedding ShadedPlanar

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]

/-- **The two forms of a subfactor planar algebra agree.**  Operations of shaded tangles on spaces
`P (s, n)` form a subfactor planar algebra with loop parameter `δ` exactly when there is a
subfactor calculus with loop parameter `δ` whose elements with shading `s` and `2 n` points are
the elements of `P (s, n)`, such that a tangle acts by its cups, caps and insertions and the
involution is the reflection of the calculus. -/
theorem isSubfactor_iff_exists_subfactorCalculus (O : Operations P) (δ : ℝ) :
    IsSubfactor O δ ↔
      ∃ (W : Bool → Type u) (_ : ∀ s, AddCommGroup (W s)) (_ : ∀ s, Module ℂ (W s))
        (K : SubfactorCalculus W) (e : ∀ c : Colour, P c ≃ₗ[ℂ] K.gr c.1 (2 * c.2)),
        K.δ = δ ∧
        (∀ {κ : Type} {Z : κ → Colour} {Y : Colour} (T : Picture Z Y) (z : ∀ i, P (Z i)),
          (e Y (O.act T z) : W Y.1) =
            K.eval (fun i => (e (Z i) (z i) : W (Z i).1)) T.word (K.unit Y.1)) ∧
        ∀ (c : Colour) (z : P c), (e c (O.star z) : W c.1) = K.adj (e c z : W c.1) := by
  constructor
  · intro h
    refine ⟨Tower P, inferInstance, inferInstance, subfactorCalculus h,
      fun c => LinearEquiv.ofBijective (towerSingle.codRestrict _ towerSingle_mem) ⟨?_, ?_⟩,
      rfl, fun T z => ?_, fun c z => ?_⟩
    · exact (LinearMap.injective_codRestrict_iff towerSingle_mem).2
        (Pi.single_injective (M := fun k => P (c.1, k)) c.2)
    · rintro ⟨y, hy⟩
      rcases tower_cases hy with rfl | ⟨k, a, hk, rfl⟩
      · exact ⟨0, Subtype.ext (map_zero _)⟩
      · obtain ⟨s, n⟩ := c
        obtain rfl : n = k := by simpa using hk
        exact ⟨a, rfl⟩
    · exact (single_act_eq_towerWord h.toIsPlanarAlgebra T z).trans
        (foldl_towerStep_eq_eval h z T.word _)
    · exact towerSingle_star h z
  · rintro ⟨W, _, _, K, e, rfl, hact, hstar⟩
    exact K.isSubfactor O (fun c => (K.gr c.1 (2 * c.2)).subtype ∘ₗ (e c).toLinearMap)
      (fun c => Subtype.val_injective.comp (e c).injective) (fun c x => (e c x).2)
      (fun T z => hact T z) fun c z => hstar c z

end SharedLemmasB
