/-
Labels of pairs with the same spinor.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Transfer
import Canon.Lemmas.SeibergWitten.HeegaardPlug.References

/-!
# Pairs with the same spinor

The label of a smooth pair depends only on its spinor.  So pairs keep their labels when they are
read in another frame.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.HasLabelDegrees.mem_gradedSet_iff`
* `SeibergWitten.HeegaardPlug.PlugField.HasLabelDegrees.transfer_mem_gradedSet_iff`: other frames.
-/

open HeegaardFloer Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot Set
open SymmetricProductSpace
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug.PlugField.HasLabelDegrees

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L ε r : ℝ}
  {F : PlugField o ι a b c thin T L} {Q : DataPath M} {K : Set S} {J : Type*}
  {y : J → SymmetricProductSpace S g} {v : J → M → Fin 3 → ℝ}
  {E : SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ}
  (h : F.HasLabelDegrees Q y v ε r K E) (hd1 : ∀ z, Q.direction z ⬝ᵥ Q.direction z = 1)
  (hF : F.IsThin) (hε : F.IsFine ε) (hK1 : Disjoint K (c.symm '' closedBall 0 1))
  (hK2 : ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint K (chartDisc p ε))
  (hyT : ∀ j, y j ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
include h hd1 hF hε hK1 hK2 hyT

/-- **Smooth pairs with the same spinor** have the same labels. -/
theorem mem_gradedSet_iff {x x' : MonopoleFloer.Field M} (hx : IsSmoothField x)
    (hx' : IsSmoothField x') (hxx : x'.2 = x.2) {c₀ : ℝ}
    (l : MonopoleFloer.GradedLabel fun q : J × ℕ => F.action (y q.1) + q.2) :
    x' ∈ F.gradedSet Q.direction ε r c₀ E y l ↔ x ∈ F.gradedSet Q.direction ε r c₀ E y l := by
  suffices h1 : ∀ {x x' : MonopoleFloer.Field M}, IsSmoothField x → x'.2 = x.2 →
      x ∈ F.gradedSet Q.direction ε r c₀ E y l → x' ∈ F.gradedSet Q.direction ε r c₀ E y l from
    ⟨h1 hx' hxx.symm, h1 hx hxx⟩
  rintro x x' hx hxx ⟨h1, ⟨z, hz, hzl, hxz⟩, h3⟩
  refine ⟨h1, ⟨z, hz, hzl, fun p => hxx ▸ hxz p⟩, ?_⟩
  have hx' : IsSmoothField (x.1, (√r)⁻¹ • x.2) :=
    ⟨hx.1, ((√r)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hx.2⟩
  have h4 := hzl.isClear Q.contMDiff_direction hd1 hε hK1 hK2 (hyT _) hx' fun p =>
    (hxz p).le.trans (by norm_num)
  rw [← h3]
  exact (h.apply_eq hd1 hF (fun h => disjoint_left.1 hK1 h ⟨0, by simp, rfl⟩) h4
    (congrArg ((√r)⁻¹ • ·) hxx) _).symm

/-- **Labels do not depend on the frame** in which a pair is read. -/
theorem transfer_mem_gradedSet_iff {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : DataPath M V) (s t : V) {x : MonopoleFloer.Field M} (hx : IsSmoothField x) {c₀ : ℝ}
    (l : MonopoleFloer.GradedLabel fun q : J × ℕ => F.action (y q.1) + q.2) :
    P.transfer s t x ∈ F.gradedSet Q.direction ε r c₀ E y l ↔
      x ∈ F.gradedSet Q.direction ε r c₀ E y l :=
  h.mem_gradedSet_iff hd1 hF hε hK1 hK2 hyT hx (P.isSmoothField_transfer hx) rfl l

end SeibergWitten.HeegaardPlug.PlugField.HasLabelDegrees
