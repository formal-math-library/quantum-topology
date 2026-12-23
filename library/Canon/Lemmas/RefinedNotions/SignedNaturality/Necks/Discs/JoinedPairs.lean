/-
The frames at pairs with a crossing of two circles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Discs.PairSection
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.JoinedFamilies

/-!
# Pairs with a crossing

Families of circles are joined to families with one more circle.  At the pairs of a point of two of
the tori and a crossing of the new circles the frames of the new families are those of the old ones
and two numbers, which differ by the angle of the crossing.

## Main results

* `RefinedNotions.SignedNecks.AreJoined.exists_isPairFrame`: the frames.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open RefinedNotions.SignedNaturality
open Supplements.ContactIndependence (scalarBlock_turned)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNecks

/-- A complex linear map of one variable multiplies by a number. -/
theorem exists_eq_scalarBlock (A : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)) :
    A.restrictScalars ℝ = scalarBlock (A 1 0) := by
  refine ContinuousLinearMap.ext fun w => funext fun i => ?_
  have hw : w = w 0 • (1 : Fin 1 → ℂ) := funext fun i => by simp [Subsingleton.elim i 0]
  rw [ContinuousLinearMap.coe_restrictScalars', hw, map_smul, scalarBlock_apply,
    Subsingleton.elim i 0]
  simp [mul_comm]

variable {S E S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace E] [ChartedSpace ℂ E] [RiemannSurface E] [Nonempty E]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d n : ℕ}
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ (SymmetricProductSpace E 1)]
  [IsManifold 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ (SymmetricProductSpace S' (d + 1))]
  {Φ : SymmetricProductSpace S d × SymmetricProductSpace E 1 → SymmetricProductSpace S' (d + 1)}
  {G : OpenPartialHomeomorph (SymmetricProductSpace S d × SymmetricProductSpace E 1)
    (SymmetricProductSpace S' (d + 1))} {e : S → S'} {e₂ : E → S'}
  {C : Fin n → Fin d → Circle → S} {δ : Fin n → Fin 1 → Circle → E}
  {C' : Fin n → Fin (d + 1) → Circle → S'}

/-- The framed tori of two joined families. -/
def AreJoined.tori (h : AreJoined e e₂ Φ C δ C') {i j : Fin n} (hij : i < j) :
    FramedTori (d := d + 1) (torus (range ∘ C' i)) (torus (range ∘ C' j)) :=
  (h.frame i).field.tori (h.frame j).field (h.joined.isSmoothFamily i) (h.joined.isSmoothFamily j)
    (h.joined.crosses i j hij) ⟨j, hij, rfl⟩ ⟨i, hij, rfl⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]
  [IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ (SymmetricProductSpace E 1)] in
/-- The frames extend smoothly near each point. -/
theorem AreJoined.extendsLocally_tori (h : AreJoined e e₂ Φ C δ C') {i j : Fin n} (hij : i < j) :
    (h.tori hij).ExtendsLocally :=
  (h.frame i).field.extendsLocally_tori (h.frame j).field (h.joined.isSmoothFamily i)
    (h.joined.isSmoothFamily j) (h.joined.crosses i j hij) ⟨j, hij, rfl⟩ ⟨i, hij, rfl⟩

/-- **The frames at the pairs with a crossing** of the new circles. -/
theorem AreJoined.exists_isPairFrame (h : AreJoined e e₂ G C δ C') {i j : Fin n} (hij : i < j)
    {q : SymmetricProductSpace E 1} (hq : q ∈ torus (range ∘ δ i) ∩ torus (range ∘ δ j)) :
    ∃ η, IsPairFrame G q ((crossingFrame (δ i) (δ j) q).1 0) η (h.old.tori hij) (h.tori hij) := by
  set R := h.new.tori hij
  set ϑ := (crossingFrame (δ i) (δ j) q).1 0
  have hϑ : R.angle q = fun _ => ϑ := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  have hα : (R.frameα q).restrictScalars ℝ =
      scalarBlock (Complex.exp (ϑ * Complex.I) * R.frameβ q 1 0) := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [← scalarBlock_turned, ← exists_eq_scalarBlock, ← hϑ]
    exact R.rotation q hq v
  refine ⟨R.frameβ q 1 0, fun h0 => ?_, hϑ ▸ R.isGeneric q hq, fun x hx _ =>
    (h.apply_mem hx hq.1).1, fun x hx _ => (h.apply_mem hx hq.2).1, fun x hx _ =>
    (h.crossingFrame_apply hx hq).1, fun x hx _ => ?_, fun x hx _ => ?_⟩
  · have h1 := exists_eq_scalarBlock (R.frameβ q)
    rw [h0] at h1
    have h2 : R.frameβ q 1 = R.frameβ q 0 :=
      (DFunLike.congr_fun h1 1).trans ((by simp : scalarBlock 0 (1 : Fin 1 → ℂ) =
        scalarBlock 0 0).trans (DFunLike.congr_fun h1 0).symm)
    exact one_ne_zero ((R.bijective_β q hq.2).1 h2)
  · rw [← hα]
    exact h.frame_apply hx hq.1
  · rw [← exists_eq_scalarBlock]
    exact h.frame_apply hx hq.2

end RefinedNotions.SignedNecks

end
