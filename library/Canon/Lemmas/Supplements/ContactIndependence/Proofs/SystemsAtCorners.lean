/-
Systems of orientations of a triple around given systems of two pairs.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.PairSystems
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.TamedBridge
import Canon.Lemmas.StatementNotions.SignedTriangleMap.DataSystems

/-!
# Systems of a triple around two corners

In a triple of circles with one basepoint any systems of orientations of the first and the second
pair belong, at generators that are joined to each other, to systems of all three pairs that carry a
system of orientations of the triangles.

## Main results

* `Supplements.ContactIndependence.exists_systems_at`
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.Orientation
open FarFloer.Signs (exists_joiningPath_of_tamed)
open StatementNotions (HaveTamedTriangles exists_tamed_systems)
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.ContactIndependence

variable {n : ℕ} {N : MultiDiagram n}

/-- **Systems of a triple around two corners.**  At the joined generators `S` of the first pair and
at those joined to `y₀` they are the given systems of the first two pairs. -/
theorem exists_systems_at (hk : N.k = 1) {i j l : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (o₁ : TamedOrientations (N.pair i j hij)) (o₂ : TamedOrientations (N.pair j l hjl))
    {S : Set (N.Generator i j)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, Nonempty (Cls (N.curve i) (N.curve j) x y)) (y₀ : N.Generator j l) :
    ∃ (oab : TamedOrientations (N.pair i j hij)) (obc : TamedOrientations (N.pair j l hjl))
      (oac : TamedOrientations (N.pair i l hil)),
      (∀ ⦃x y : N.Generator i j⦄ (φ : Cls (N.curve i) (N.curve j) x y), y ∈ S →
        HasSignRatio o₁ oab φ 1) ∧
      (∀ ⦃x y : N.Generator j l⦄ (φ : Cls (N.curve j) (N.curve l) x y),
        Nonempty (Cls (N.curve j) (N.curve l) y₀ y) → HasSignRatio o₂ obc φ 1) ∧
      HaveTamedTriangles oab obc oac := by
  obtain ⟨Oab, Obc, Oac, hO⟩ := exists_tamed_systems N hij hjl hil
  rcases isEmpty_or_nonempty (N.Generator i j) with hE | hE
  · exact ⟨o₁, o₂, Oac, fun x => isEmptyElim x, fun _ _ _ _ _ _ _ _ _ _ => (one_mul _).symm,
      fun _ _ _ _ _ _ _ => ⟨⟨fun x => isEmptyElim x, ⟨fun x => isEmptyElim x,
        fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x,
        0, fun x => isEmptyElim x, fun x => isEmptyElim x⟩, fun x => isEmptyElim x⟩⟩⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : N.Generator i j, ∀ y ∈ S, Nonempty (Cls (N.curve i) (N.curve j) x₀ y) :=
    S.eq_empty_or_nonempty.elim
      (fun h => hE.elim fun x => ⟨x, fun y hy => absurd hy (h ▸ notMem_empty y)⟩)
      fun ⟨x, hx⟩ => ⟨x, hS x hx⟩
  have := NeZero.mk N.d_pos.ne'
  have hs : ∀ a k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => N.curve a k (Circle.exp t) :=
    fun a k => (N.curve_isSmoothEmbedding a k).contMDiff.comp contMDiff_circleExp
  have hc := N.isCurveFamily_curve
  have : Subsingleton (Fin N.k) := by rw [hk]; infer_instance
  have hconn : IsPreconnected (⋃ m, range (N.curve j m))ᶜ :=
    isPreconnected_of_forall (N.w ⟨0, by omega⟩) fun p hp => by
      obtain ⟨m, hm, -⟩ := N.component j p hp
      obtain rfl := Subsingleton.elim m ⟨0, by omega⟩
      exact ⟨_, connectedComponentIn_subset _ _, hm, mem_connectedComponentIn hp,
        isPreconnected_connectedComponentIn⟩
  obtain ⟨oab, obc, oac, hab, hbc, h⟩ := FarFloer.Signs.exists_system_forall_at
    (hc i) (hc j) (hc l) (N.transverse i j hij) (N.transverse j l hjl) (N.transverse i l hil)
    (hs i) (hs j) (hs l) hconn (fun _ h => h) (fun _ h₀ _ h₁ => exists_joiningPath_of_tamed h₀ h₁)
    (isTamedPath_complexPath (N.pair i j hij)) (fun _ _ _ => rfl)
    (fun _ h => h) (fun _ h₀ _ h₁ => exists_joiningPath_of_tamed h₀ h₁)
    (isTamedPath_complexPath (N.pair j l hjl)) (fun _ _ _ => rfl) (o₀ab := Oab) (o₀bc := Obc) Oac
    o₁ o₂ x₀ y₀
  refine ⟨oab, obc, oac, fun x y φ hy => hab φ (hx₀ y hy), hbc,
    fun Jab hJab Jbc hJbc Jac G hG => ?_⟩
  obtain ⟨O⟩ := hO Jab hJab Jbc hJbc Jac G hG
  exact h _ _ _ _ _ O

end Supplements.ContactIndependence

end
