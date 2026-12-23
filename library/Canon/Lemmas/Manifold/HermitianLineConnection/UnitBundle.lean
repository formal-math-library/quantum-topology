/-
The circle bundle of the unit vectors of a Hermitian line bundle.
-/
import Canon.Lemmas.Manifold.ChernWeil.LineConnection
import Canon.Lemmas.Manifold.MobiusBand
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Direction

/-!
# The circle bundle of a Hermitian line bundle

The unit vectors in the lines of a `Manifold.HermitianLineConnection` form a smooth bundle with the
circle as its fibre, on which the circle acts by multiplication.

* `Manifold.HermitianLineConnection.UnitBundle`: the circle bundle.
* `Manifold.HermitianLineConnection.unitCoordinate`: the coordinate of a unit vector in a frame.
-/

open Bundle Module Set
open scoped Manifold ContDiff Topology ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.HermitianLineConnection

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (B : HermitianLineConnection I M) {i j k : B.Index} {x : M}

/-- The transition functions as functions to the circle. -/
def unitTransition (i j : B.Index) (x : M) : Circle :=
  Circle.exp (Complex.arg (B.transition i j x))

variable {B}

/-- The transition functions have norm one. -/
theorem norm_transition (hi : x ∈ B.domain i) (hj : x ∈ B.domain j) :
    ‖B.transition i j x‖ = 1 := by
  have h := congrArg norm (frame_eq_transition_smul (i := i) hj)
  rw [norm_smul, B.norm_frame i x hi, B.norm_frame j x hj, mul_one] at h
  exact h.symm

/-- The values of the transition functions. -/
theorem coe_unitTransition (hi : x ∈ B.domain i) (hj : x ∈ B.domain j) :
    (B.unitTransition i j x : ℂ) = B.transition i j x := by
  have h := Complex.norm_mul_exp_arg_mul_I (B.transition i j x)
  rwa [norm_transition hi hj, Complex.ofReal_one, one_mul] at h

/-- The transition functions are smooth functions to the circle. -/
theorem contMDiffOn_unitTransition :
    ContMDiffOn I (𝓡 1) ∞ (B.unitTransition i j) (B.domain i ∩ B.domain j) := fun x hx => by
  have h0 : B.transition i j x ≠ 0 := fun h => by simpa [h] using norm_transition hx.1 hx.2
  exact (FurtherProofs.PropertyP.contMDiffAt_exp_arg h0).comp_contMDiffWithinAt x
    ((B.contMDiffOn_transition j i).mono (inter_comm _ _).subset x hx)

variable (B)

/-- The bundle of the unit vectors, by its coordinate changes. -/
def circleCore : FiberBundleCore B.Index M Circle where
  baseSet := B.domain
  isOpen_baseSet := B.isOpen_domain
  indexAt := B.core.indexAt
  mem_baseSet_at := B.core.mem_baseSet_at
  coordChange i j x c := B.unitTransition i j x * c
  coordChange_self i x hx c := by simp [unitTransition, transition_self hx]
  continuousOn_coordChange i j := (contMDiffOn_unitTransition.continuousOn.comp
    continuousOn_fst fun _ hx => hx.1).mul continuousOn_snd
  coordChange_comp i j k x hx c := by
    rw [← mul_assoc]
    refine congrArg (· * c) (Circle.ext ?_)
    rw [Circle.coe_mul, coe_unitTransition hx.1.2 hx.2, coe_unitTransition hx.1.1 hx.1.2,
      coe_unitTransition hx.1.1 hx.2, transition_mul hx.1.2]

/-- The circle bundle of the unit vectors. -/
abbrev UnitBundle : Type := B.circleCore.TotalSpace

instance : ChartedSpace (ModelProd H (EuclideanSpace ℝ (Fin 1))) B.UnitBundle :=
  B.circleCore.totalSpaceChartedSpace

variable {B}

/-- The coordinate changes of the circle bundle are smooth. -/
theorem contMDiffOn_trivChange (i j : B.Index) :
    ContMDiffOn (I.prod (𝓡 1)) (I.prod (𝓡 1)) ∞ (B.circleCore.trivChange i j)
      (B.circleCore.trivChange i j).source := fun q hq => by
  have hq' := (B.circleCore.mem_trivChange_source i j q).1 hq
  have h1 : ContMDiffAt I (𝓡 1) ∞ (B.unitTransition i j) q.1 :=
    contMDiffOn_unitTransition.contMDiffAt
      (((B.isOpen_domain i).inter (B.isOpen_domain j)).mem_nhds hq')
  exact (contMDiffAt_fst.prodMk ((h1.comp q contMDiffAt_fst).mul
    contMDiffAt_snd)).contMDiffWithinAt

instance : IsManifold (I.prod (𝓡 1)) ∞ B.UnitBundle :=
  B.circleCore.isManifold_totalSpace I (𝓡 1) contMDiffOn_trivChange

variable {i j : B.Index} {x : M}

/-- The circle acts on the unit vectors by multiplication. -/
instance : MulAction Circle B.UnitBundle where
  smul c p := ⟨p.1, (c * show Circle from p.2 : Circle)⟩
  one_smul p := Bundle.TotalSpace.ext rfl (heq_of_eq (one_mul (show Circle from p.2)))
  mul_smul a b p := Bundle.TotalSpace.ext rfl (heq_of_eq (mul_assoc a b (show Circle from p.2)))

/-- The coordinate of a unit vector in a frame. -/
def unitCoordinate (i : B.Index) (p : B.UnitBundle) : Circle := (B.circleCore.localTriv i p).2

/-- The coordinates in two frames differ by the transition function. -/
theorem unitCoordinate_eq {p : B.UnitBundle} (hi : p.proj ∈ B.domain i)
    (hj : p.proj ∈ B.domain j) :
    unitCoordinate j p = B.unitTransition i j p.proj * unitCoordinate i p :=
  B.circleCore.localTriv_snd_eq i j hi hj

/-- The coordinate of a multiple. -/
theorem unitCoordinate_smul (c : Circle) (p : B.UnitBundle) :
    unitCoordinate i (c • p) = c * unitCoordinate i p :=
  mul_left_comm (B.unitTransition _ i p.proj) c (show Circle from p.2)

/-- The trivialisations are smooth. -/
theorem contMDiffAt_localTriv {p : B.UnitBundle} (hi : p.proj ∈ B.domain i) :
    ContMDiffAt (I.prod (𝓡 1)) (I.prod (𝓡 1)) ∞ (B.circleCore.localTriv i) p :=
  (B.circleCore.contMDiffOn_localTriv I (𝓡 1) contMDiffOn_trivChange i).contMDiffAt
    ((B.circleCore.localTriv i).open_source.mem_nhds hi)

/-- The coordinate of a unit vector is smooth. -/
theorem contMDiffAt_unitCoordinate {p : B.UnitBundle} (hi : p.proj ∈ B.domain i) :
    ContMDiffAt (I.prod (𝓡 1)) (𝓡 1) ∞ (unitCoordinate (B := B) i) p :=
  contMDiffAt_snd.comp p (contMDiffAt_localTriv hi)

variable (B) in
/-- The unit vectors with given coordinates in a frame. -/
def ofUnitCoordinate (i : B.Index) (q : M × Circle) : B.UnitBundle :=
  (B.circleCore.localTriv i).toOpenPartialHomeomorph.symm q

/-- The unit vector with the coordinates of a unit vector. -/
theorem ofUnitCoordinate_eq {p : B.UnitBundle} (hi : p.proj ∈ B.domain i) :
    B.ofUnitCoordinate i (p.proj, unitCoordinate i p) = p :=
  (B.circleCore.localTriv i).toOpenPartialHomeomorph.left_inv hi

/-- Unit vectors depend smoothly on their coordinates. -/
theorem contMDiffAt_ofUnitCoordinate {q : M × Circle} (hi : q.1 ∈ B.domain i) :
    ContMDiffAt (I.prod (𝓡 1)) (I.prod (𝓡 1)) ∞ (B.ofUnitCoordinate i) q :=
  (B.circleCore.contMDiffOn_localTriv_symm I (𝓡 1) contMDiffOn_trivChange i).contMDiffAt
    ((B.circleCore.localTriv i).open_target.mem_nhds ((B.circleCore.mem_localTriv_target i q).2 hi))

/-- The projection is smooth. -/
theorem contMDiff_proj_unitBundle :
    ContMDiff (I.prod (𝓡 1)) I ∞ (TotalSpace.proj : B.UnitBundle → M) := fun p =>
  contMDiffAt_fst.comp p (contMDiffAt_localTriv (B.core.mem_baseSet_at p.proj))

/-- The projection is a submersion. -/
theorem surjective_mfderiv_proj_unitBundle (p : B.UnitBundle) : Function.Surjective
    (mfderiv (I.prod (𝓡 1)) I (TotalSpace.proj : B.UnitBundle → M) p) := by
  set i := B.core.indexAt p.proj
  have hi : p.proj ∈ B.domain i := B.core.mem_baseSet_at p.proj
  let s (x : M) : B.UnitBundle := B.ofUnitCoordinate i (x, unitCoordinate i p)
  have hs : ContMDiffAt I (I.prod (𝓡 1)) ∞ s p.proj :=
    (contMDiffAt_ofUnitCoordinate (q := (p.proj, unitCoordinate i p)) hi).comp p.proj
      (contMDiffAt_id.prodMk contMDiffAt_const)
  have hsp : s p.proj = p := ofUnitCoordinate_eq hi
  have h1 := (contMDiff_proj_unitBundle.mdifferentiableAt (x := s p.proj)
    (by simp)).hasMFDerivAt.comp p.proj (hs.mdifferentiableAt (by simp)).hasMFDerivAt
  rw [hsp] at h1
  intro v
  refine ⟨mfderiv I (I.prod (𝓡 1)) s p.proj v, ?_⟩
  exact congrArg (fun T : E →L[ℝ] E => T v) (h1.mfderiv.symm.trans mfderiv_id)

/-- The rotations are smooth. -/
theorem contMDiff_rotation : ContMDiff (𝓘(ℝ).prod (I.prod (𝓡 1))) (I.prod (𝓡 1)) ∞
    fun q : ℝ × B.UnitBundle => Circle.exp q.1 • q.2 := fun q => by
  set i := B.core.indexAt q.2.proj
  have hi : q.2.proj ∈ B.domain i := B.core.mem_baseSet_at q.2.proj
  have h1 : ContMDiffAt (𝓘(ℝ).prod (I.prod (𝓡 1))) (I.prod (𝓡 1)) ∞
      (fun q : ℝ × B.UnitBundle => B.ofUnitCoordinate i
        (q.2.proj, Circle.exp q.1 * unitCoordinate i q.2)) q :=
    (contMDiffAt_ofUnitCoordinate
      (q := (q.2.proj, Circle.exp q.1 * unitCoordinate i q.2)) hi).comp q
      ((contMDiff_proj_unitBundle.contMDiffAt.comp q contMDiffAt_snd).prodMk
        (((contMDiff_circleExp (m := ∞)).contMDiffAt.comp q contMDiffAt_fst).mul
          ((contMDiffAt_unitCoordinate hi).comp q contMDiffAt_snd)))
  refine h1.congr_of_eventuallyEq ?_
  have h2 : ∀ᶠ q' : ℝ × B.UnitBundle in 𝓝 q, q'.2.proj ∈ B.domain i :=
    (contMDiff_proj_unitBundle.continuous.comp continuous_snd).continuousAt.eventually
      ((B.isOpen_domain i).mem_nhds hi)
  filter_upwards [h2] with q' hq'
  rw [← unitCoordinate_smul]
  exact (ofUnitCoordinate_eq (p := Circle.exp q'.1 • q'.2) hq').symm

end Manifold.HermitianLineConnection
