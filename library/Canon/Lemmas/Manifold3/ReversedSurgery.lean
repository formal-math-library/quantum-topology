/-
Surgery maps and the reversal of the link.
-/
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Manifold3.SurgeryMap

/-!
# Surgery on the reversed link

Surgery along a tube does not depend on the direction of the components: the reversed tube of the
reversed link has the same meridians and parallels, both run backwards.

## Main results

* `Manifold3.IsSurgeryMap.rev`: a surgery map along a tube is one along the reversed tube.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n}
  {T : Knot.Tube L} {p q : Fin n → ℤ} {oM : Manifold.Orientation I' M} {g : Y → M}

/-- **A surgery map along a tube is a surgery map along the reversed tube** of the reversed
link. -/
theorem IsSurgeryMap.rev (h : IsSurgeryMap oY T p q oM g) : IsSurgeryMap oY T.rev p q oM g := by
  obtain ⟨hM, ho, h, r, s, he, hes, ⟨oU, hoU⟩, hhs, hho, hcov, hdet, hglue, hinj, hcore⟩ := h
  have key : ∀ U : TopologicalSpace.Opens Y, U = L.complement →
      Topology.IsOpenEmbedding (fun y : U => g y) ∧ ContMDiff (𝓡 3) I' ∞ (fun y : U => g y) ∧
        (∃ oU : Manifold.Orientation (𝓡 3) U,
          oU.Preserves oY Subtype.val ∧ oU.Preserves oM fun y : U => g y) ∧
        range (fun y : U => g y) = range fun y : L.complement => g y := by
    rintro _ rfl
    exact ⟨he, hes, ⟨oU, hoU⟩, rfl⟩
  have hc : L.reverse.complement = L.complement :=
    TopologicalSpace.Opens.ext (congrArg compl L.carrier_reverse)
  obtain ⟨he', hes', ho', hrange⟩ := key _ hc
  have hconj : ∀ u θ : ℝ, (starRingEnd ℂ) (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
      Complex.exp ((u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I) := fun u θ => by
    rw [← Complex.exp_conj, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_neg, mul_neg, neg_mul]
  have hrangeh : ∀ i, range (fun x => h i (Knot.Tube.halfTurn x)) = range (h i) := fun i =>
    Knot.Tube.halfTurn.surjective.range_comp (h i)
  refine ⟨hM, fun i => Knot.Tube.rev_preserves (ho i), fun i x => h i (Knot.Tube.halfTurn x), r, s,
    he', hes', ho', fun i => ?_, fun i => ?_, ?_, hdet, fun i y t u θ hy => ?_,
    fun i j t t' w w' hh => ?_, fun i t => ?_⟩
  · exact (hhs i).comp Knot.Tube.halfTurn.contDiff.contMDiff
  · rw [show (fun i x => h i (Knot.Tube.halfTurn x)) i = h i ∘ angleChange (-1) 0 0 (-1) from
      funext fun x => (congrArg (h i) (angleChange_neg_one_neg_one x)).symm]
    exact fun x => (hho i _).comp (preservesAt_angleChange (by norm_num) x)
      ((hhs i).mdifferentiableAt (by simp))
      (angleChange (-1) 0 0 (-1)).differentiableAt.mdifferentiableAt
  · simp only [hrange, hrangeh, hcov]
  · have hy' : (y : Y) = T i ((q i : ℝ) * (-θ) + (s i : ℝ) * (-t), Complex.exp ((u : ℂ) +
        (((p i : ℝ) * (-θ) + (r i : ℝ) * (-t) : ℝ) : ℂ) * Complex.I)) := by
      rw [hy, Knot.Tube.rev_apply, hconj]
      congr 3 <;> push_cast <;> ring
    have h1 := hglue i ⟨y, hc ▸ y.2⟩ (-t) u (-θ) hy'
    refine h1.trans (congrArg (h i) (Prod.ext rfl ?_))
    exact (hconj u θ).symm
  · obtain ⟨hij, hw, k, hk⟩ := hinj i j (-t) (-t') ((starRingEnd ℂ) w) ((starRingEnd ℂ) w') hh
    exact ⟨hij, (starRingEnd ℂ).injective hw, -k, by push_cast; linarith⟩
  · rw [hrange]
    change h i (-t, (starRingEnd ℂ) 0) ∉ _
    rw [map_zero]
    exact hcore i _

end Manifold3
