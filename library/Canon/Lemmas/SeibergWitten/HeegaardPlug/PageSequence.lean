/-
Exact lines for larger and larger multiples of one field, as sequences of paths.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSlices
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LocalCurvature
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearbyPage
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OfficialPath
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageSolutions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedBounds
import Canon.Lemmas.SeibergWitten.LargeField.WindingFormExists
import Canon.Lemmas.SeibergWitten.MovingPath.LargeSequence
import Canon.Lemmas.SeibergWitten.VortexSurface.ReversedFlux

/-!
# Exact lines as sequences of paths

The solutions for larger and larger multiples of a field that does not move are a sequence of paths
that solve the equations of a plug, off the set where the field is not that of the plug. Exact lines
that pass a page outside the plug are such a sequence through a page.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.exists_pathSequence`: the sequence.
* `SeibergWitten.HeegaardPlug.PlugField.IsThin.exists_passesPage`: lines that pass a page.
-/

open Filter HeegaardFloer Manifold MeasureTheory MonopoleFloer Set SymmetricProductSpace Topology
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open SeibergWitten.MovingPath (scaledPath)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} (hA : IsClosed A) (hFA : F.handles ⊆ A)
  {d : M → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : M → Fin 3 → ℝ}
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
  (hs : ∀ x ∉ A, (∀ k, e k x = F.frame k x) ∧ v x = F.field x) {r : ℕ → ℝ}
  (hr : Tendsto r atTop atTop) {D : ℝ} {z : ℕ → ℝ → MonopoleFloer.Field M}
include hA hFA hd hd1 hv hs hr

/-- **Exact lines** for larger and larger multiples of the field `v` are a sequence of paths that
solve the equations of the plug off the set `A`. -/
theorem PlugField.exists_pathSequence
    (hz : ∀ i, IsFlowOn he (fun x => ∑ k, d x k • e k x) (fun _ _ => (r i • v, 0)) univ (z i))
    (hE : ∀ i s t, s ≤ t →
      ∫ t in s..t, fieldNorm e 0 (MonopoleFloer.timeDeriv 1 (z i) t) ^ 2 ≤ D * r i) :
    ∃ P : PathSequence o, (∀ i, P.field i = F.toExactField) ∧ P.direction = d ∧ P.strength = r ∧
      (∀ i, P.path i = scaledPath (r i) (z i)) ∧ ∀ᶠ i in atTop, ∀ S,
        LargeField.IsPathOn (P.field i).isFrame (fun x => (P.field i).vector (P.direction x) x)
          (P.field i).field 0 (P.strength i) D S Aᶜ (P.path i) := by
  have hdir := ExactField.direction_eq (G := F.toExactField) hd1
  have hsm (i : ℕ) : MonopoleFloer.IsSmoothFamily (scaledPath (r i) (z i)) :=
    ⟨(hz i).1.1, ((√(r i))⁻¹ • ContinuousLinearMap.id ℝ _).contMDiff.comp (hz i).1.2⟩
  choose τ hτ using fun i => LargeField.exists_isWindingForm (he := F.isFrame)
    (u := fun x => F.vector (d x) x) (v := F.field) (hdir.symm ▸ hd) (fun y => by rw [hdir, hd1])
      F.contMDiff (hsm i)
  refine ⟨⟨fun _ => F.toExactField, d, r, _, τ, hd, hd1, hr, hτ⟩, fun _ => rfl, rfl, rfl,
    fun _ => rfl, ?_⟩
  -- the lines read backwards
  have he' := FurtherProofs.PropertyP.isLocalFrameOn_neg_fun he
  have ho : AreOpposite e (fun k x => -e k x) (fun x => ∑ k, d x k • e k x)
      (fun x => ∑ k, d x k • -e k x) 0 0 :=
    ⟨rfl, funext fun x => by simp, fun _ => Prod.ext (neg_neg 0).symm neg_zero.symm⟩
  obtain ⟨κ, hκ⟩ := (hasBoundedDerivs_const he' hv).exists_derivSize_le he' 2
  filter_upwards [hr.eventually (F.eventually_isPathAt hA hFA hd hd1 he' κ D)] with i hi S
  obtain ⟨-, h2, h3⟩ := hi (fun _ => v) ⟨hv.comp contMDiff_snd, ⟨0, fun _ => rfl⟩, hκ,
    fun k x hx => congrArg Neg.neg ((hs x hx).1 k), fun _ x hx => (hs x hx).2⟩
    (reverseField (z i)) (isFlowOn_reverseField ho (hz i)) fun s t hst => by
      rw [integral_timeDeriv_reverseField (he := he) ho]
      exact hE i _ _ (neg_le_neg hst)
  have h4 : (fun t => (-(reverseField (z i) (-t)).1, (√(r i))⁻¹ • (reverseField (z i) (-t)).2)) =
      scaledPath (r i) (z i) := funext fun t => by simp [reverseField, oppositeField]
  rw [← h4]
  exact ⟨fun t _ y hy => (h2 t y hy).1, fun t _ y hy => (h2 t y hy).2, h3 S⟩

/-- **Lines that pass a page** as a sequence of paths. -/
theorem PlugField.IsThin.exists_passesPage [RiemannSurface S] (hF : F.IsThin)
    (hD : IsPlugDiagram a b c T) {ε : ℝ} (hε : F.IsFine ε) {x : SymmetricProductSpace S g}
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {k : ℕ} {R : ℝ}
    (hz : ∀ i, F.IsPageLine he (fun x => ∑ k, d x k • e k x) v ε D R (r i) x k (z i)) :
    ∃ P : PathSequence o, P.PassesPage F A d ε D (R + 1) x k ∧ P.strength = r ∧
      ∀ i, P.path i = scaledPath (r i) (z i) := by
  obtain ⟨P, hPF, rfl, rfl, hP, hon⟩ := PlugField.exists_pathSequence hA hFA hd hd1 hv hs hr
    (fun i => (hz i).isFlowOn) fun i _ _ => (hz i).integral_le
  have hdir : direction he (fun x => ∑ k, P.direction x k • e k x) = P.direction :=
    funext fun x => direction_sum_smul _ <| by simpa only [dotProduct, ← sq] using hd1 x
  have hlab {i : ℕ} {t : ℝ} {l : ℕ}
      (h : ∀ t', |t' - t| ≤ 1 → z i t' ∈ F.labelSet P.direction ε (P.strength i) x l) :
      IsNearLabel P F ε x l i t :=
    hF.isNearLabel_of_hasLabel hD hε hx (hPF i) (by
      rw [hP]
      exact ⟨(hz i).isFlowOn.1.1, ((√(P.strength i))⁻¹ •
        ContinuousLinearMap.id ℝ _).contMDiff.comp (hz i).isFlowOn.1.2⟩) fun t' ht' => by
      obtain ⟨w, hw, hwl, hwn⟩ := h t' ht'
      refine ⟨w, hw, hwl, fun y => ?_⟩
      rw [hP]
      exact (hwn y).le.trans (by norm_num)
  refine ⟨P, ⟨hPF, rfl, hon, .of_forall fun i t => ⟨fun ht => ?_, fun ht => ?_⟩,
    .of_forall fun i => ?_⟩, rfl, hP⟩
  · exact hlab fun t' ht' => hdir ▸ (hz i).mem_left (by linarith [(abs_le.1 ht').2])
  · exact hlab fun t' ht' => hdir ▸ (hz i).mem_right (by linarith [(abs_le.1 ht').1])
  · obtain ⟨t, y, hy, hy0, hyt⟩ := (hz i).exists_small
    refine ⟨t, y, hy, hy0, ?_⟩
    rw [PathSequence.smallSet_eq_of_field_eq (hPF i) rfl]
    change ‖LargeField.alphaPart _ _ _‖ ^ 2 < 3 / 4
    rw [hP, ExactField.direction_eq hd1]
    rwa [hdir] at hyt

end SeibergWitten.HeegaardPlug
