/-
The functionals at the ends of solutions near a given one for moving one-forms.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ConstantPerturbation
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.MonopoleFloer.Levels.RigidValue
import Canon.Lemmas.MonopoleFloer.Stable.Values
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidLine

/-!
# The drop of the functional

Along a solution for a moving one-form the functional drops by the difference of its values at the
ends, which change under gauge transformations.  The dimension of the solution is the difference of
the degrees of the ends, and these change in proportion.  So for small further terms the solutions
of the same dimension between monopoles near those of a given solution have nearly the same drop.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.IsNearbySequence.tendsto_drop`
-/

open Filter MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : TameFamily D.isLocalFrameOn D.field E} {w : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ}
  {l : ℕ} {b : Fin l → ℝ → ℝ} {η : Fin l → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
  {z : ℝ → MonopoleFloer.Field D.Slice} {h : D.IsRigidLine w S b η x y z} {ε : ℕ → E × E}
  {θ : ℕ → ℝ → D.Slice → Fin 3 → ℝ} {x' y' : ℕ → MonopoleFloer.Field D.Slice}
  {z' : ℕ → ℝ → MonopoleFloer.Field D.Slice}

/-- The same holds for subsequences. -/
theorem IsRigidLine.IsNearbySequence.comp (hz : h.IsNearbySequence Q ε θ x' y' z') {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : h.IsNearbySequence Q (fun n => ε (φ n)) (fun n => θ (φ n))
      (fun n => x' (φ n)) (fun n => y' (φ n)) fun n => z' (φ n) where
  tendsto_term := hz.tendsto_term.comp hφ
  contMDiff_form n := hz.contMDiff_form (φ n)
  form_eq_zero n := hz.form_eq_zero (φ n)
  tendsToPath_form a ha b hb k := (hz.tendsToPath_form a ha b hb k).comp hφ
  isStationary n := hz.isStationary (φ n)
  isNearPair r hr := hφ.eventually (hz.isNearPair r hr)
  isPerturbedLine n := hz.isPerturbedLine (φ n)
  tendsToField n := hz.tendsToField (φ n)
  exists_hasDegree n := hz.exists_hasDegree (φ n)

/-- **The drop of the functional** tends to that along the given solution. -/
theorem IsRigidLine.IsNearbySequence.tendsto_drop [CompleteSpace E]
    (hz : h.IsNearbySequence Q ε θ x' y' z') :
    Tendsto (fun n => h.drop (x' n) (y' n)) atTop (𝓝 (h.drop x y)) := by
  have hxs := h.isNondegenerate_left.1.smooth
  have hys := h.isNondegenerate_right.1.smooth
  obtain ⟨k₀, hk₀⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D.perturb (h.isTame (-S))) hxs)
  obtain ⟨m₀, hm₀⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D.perturb (h.isTame S)) hys)
  have h1 : k₀ = m₀ + l := by
    rw [← sub_eq_iff_eq_add', ← h.flow_eq]
    exact HasDegree.sub_eq_flow (D := D.perturb (h.isTame 0))
      ((hasDegree_iff_of_const (D := D.perturb (h.isTame (-S))) rfl (h.isTame 0) hxs).2 hk₀)
      ((hasDegree_iff_of_const (D := D.perturb (h.isTame S)) rfl (h.isTame 0) hys).2 hm₀) hxs hys
  choose m hk hm using hz.exists_hasDegree
  have h2 := IsNondegenerate.tendsto_value (D := D.perturb (h.isTame (-S))) (Q := Q)
    h.isNondegenerate_left hk₀ hz.tendsto_term.fst_nhds (fun n => (hz.isStationary n).1)
    (fun r hr => (hz.isNearPair r hr).mono fun _ => And.left) hk
  have h3 := IsNondegenerate.tendsto_value (D := D.perturb (h.isTame S)) (Q := Q)
    h.isNondegenerate_right hm₀ hz.tendsto_term.snd_nhds (fun n => (hz.isStationary n).2)
    (fun r hr => (hz.isNearPair r hr).mono fun _ => And.right) hm
  have h4 {x y : MonopoleFloer.Field D.Slice} {m : ℤ} : h.drop x y =
      (D.perturb (h.isTame (-S))).value x (m + l) - (D.perturb (h.isTame S)).value y m +
        ((D.perturb (h.isTame (-S))).functional 0 - (D.perturb (h.isTame S)).functional 0 -
          2 * Real.pi ^ 2 * l) := by
    simp only [IsRigidLine.drop, value]
    push_cast
    ring
  rw [h4, ← h1]
  exact ((h2.sub h3).add_const _).congr fun n => h4.symm

end FurtherProofs.MonopoleKnot.SliceDatum
