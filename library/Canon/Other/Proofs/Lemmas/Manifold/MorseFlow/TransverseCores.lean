import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CutSystems
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Moves.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.TransverseIsotopy

/-!
# Transverse cores

An isotopy of the middle surface, fixing finitely many given points off the upper cores, changes
the flow in the collar so that the lower cores cross the upper cores transversely.

## Main results

* `HeegaardFlow.MiddleSurface.exists_isotopy_isTransverse_cores`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

/-- An isotopy of the middle surface that fixes finitely many points off the upper cores makes
the cores of the moved flow transverse. -/
theorem exists_isotopy_isTransverse_cores {P : Set m.surface.carrier} (hP : P.Finite)
    (hoff : ∀ p ∈ P, ∀ q ∈ H.reverse.zeros 1, p ∉ m.reverse.comingFrom q) :
    ∃ (Φ : ℝ → m.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier)
      (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × m.surface.carrier => Φ p.1 p.2)
      (hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        fun p : ℝ × m.surface.carrier => (Φ p.1).symm p.2)
      (h0 : ∀ x, Φ 0 x = x), (∀ p ∈ P, ∀ t, Φ t p = p) ∧
        ∃ (C : (m.isotopySurface hΦ hΦ' h0).SaddleBands)
          (C' : (m.isotopySurface hΦ hΦ' h0).reverse.SaddleBands),
          ∀ q q', (C.core q).IsTransverse (C'.core q') := by
  classical
  obtain ⟨B⟩ := m.nonempty_saddleBands
  obtain ⟨B'⟩ := m.reverse.nonempty_saddleBands
  let eq := Fintype.equivFin (H.reverse.zeros 1)
  obtain ⟨φ, hφ, ht⟩ := exists_isIsotopicToIdIn_isTransverse m.surface.orientation B.core
    (fun k => B'.core (eq.symm k))
    (fun i j hij => B'.disjoint_range_core (eq.symm.injective.ne hij))
    (hP.isClosed.isOpen_compl : IsOpen Pᶜ) fun k x hx hxP =>
      hoff x hxP _ (eq.symm k).2 ((B'.range_core _).le hx)
  obtain ⟨Φ, hΦ, hΦ', h0, hΦ1, S, -, hSU, hΦS⟩ := hφ
  obtain ⟨C⟩ := (m.isotopySurface hΦ hΦ' h0).nonempty_saddleBands
  obtain ⟨C'⟩ := (m.isotopySurface hΦ hΦ' h0).reverse.nonempty_saddleBands
  refine ⟨Φ, hΦ, hΦ', h0, fun p hp t => hΦS t _ fun hS => hSU hS hp, C, C', fun q q' => ?_⟩
  have hq : q.1 ∈ H.zeros 1 :=
    (Finset.ext_iff.1 (congrFun (m.isotopyFlow_zeros hΦ hΦ' h0) 1) q.1).1 q.2
  have hq' : q'.1 ∈ H.reverse.zeros 1 := by
    have e : (m.isotopyFlow hΦ hΦ' h0).reverse.zeros 1 = H.reverse.zeros 1 := by
      show (if 1 ≤ 3 then (m.isotopyFlow hΦ hΦ' h0).zeros (3 - 1) else ∅) =
        if 1 ≤ 3 then H.zeros (3 - 1) else ∅
      rw [m.isotopyFlow_zeros]
    exact e ▸ q'.2
  refine (ht ⟨q.1, hq⟩ (eq ⟨q'.1, hq'⟩)).of_range_eq ?_ ?_
  · exact (C.range_core q).trans
      ((m.comingFrom_isotopySurface hΦ hΦ' h0 q.1).trans (B.range_core ⟨q.1, hq⟩).symm)
  · refine (C'.range_core q').trans
      ((m.comingFrom_reverse_isotopySurface hΦ hΦ' h0 q'.1).trans ?_)
    rw [hΦ1, ← B'.range_core ⟨q'.1, hq'⟩, eq.symm_apply_apply]
    exact (SimpleClosedCurve.range_mapDiffeomorph _ _).symm

end Canon.HeegaardFlow.MiddleSurface
