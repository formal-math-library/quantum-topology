import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Sphere
import Canon.Other.Proofs.LinkHomology.Spectrum.BoxMap
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# The cube modulo its boundary is a sphere

The cube `[0, 1]^N` with its boundary collapsed to a point is homeomorphic to the unit sphere of
`ℝ^(N + 1)`, and spheres are neither contractible nor homotopy equivalent in different dimensions.
-/

noncomputable section

namespace Canon

namespace LinkHomology

open scoped unitInterval
open Set Metric

/-- The open unit interval `(-1, 1)` as a line. -/
def lineHomeomorph : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph

/-- A point of `ℝ^N` in the interior of the unit cube. -/
def toCube {N : ℕ} (y : Fin N → ℝ) : Fin N → I := fun i =>
  ⟨((lineHomeomorph (y i) : ℝ) + 1) / 2,
    by have := (lineHomeomorph (y i)).2.1; linarith,
    by have := (lineHomeomorph (y i)).2.2; linarith⟩

theorem continuous_toCube {N : ℕ} : Continuous (toCube : (Fin N → ℝ) → _) :=
  continuous_pi fun i => ((((continuous_subtype_val.comp lineHomeomorph.continuous).comp
    (continuous_apply i)).add continuous_const).div_const 2).subtype_mk _

/-- The interior of the unit cube. -/
def cubeInterior (N : ℕ) : Set (Fin N → I) := {p | ∀ i, p i ≠ 0 ∧ p i ≠ 1}

theorem isOpen_cubeInterior (N : ℕ) : IsOpen (cubeInterior N) := by
  rw [show cubeInterior N = ⋂ i, (fun p : Fin N → I => p i) ⁻¹' ({0}ᶜ ∩ {1}ᶜ) from
    Set.ext fun p => by simp [cubeInterior]]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_compl_singleton.inter isOpen_compl_singleton).preimage (continuous_apply i)

theorem toCube_mem {N : ℕ} (y : Fin N → ℝ) : toCube y ∈ cubeInterior N := fun i => by
  have h := (lineHomeomorph (y i)).2
  constructor <;> intro he <;> have := congrArg Subtype.val he <;>
    simp only [toCube, Icc.coe_zero, Icc.coe_one] at this <;> linarith [h.1, h.2]

/-- A point of the interior of the unit cube in `ℝ^N`. -/
def ofCube {N : ℕ} (p : cubeInterior N) : Fin N → ℝ := fun i =>
  lineHomeomorph.symm ⟨2 * (p.1 i : ℝ) - 1, by
    have h₀ : (p.1 i : ℝ) ≠ 0 := fun h => (p.2 i).1 (Subtype.ext h)
    have := (p.1 i).2.1.lt_of_ne' h₀
    linarith, by
    have h₁ : (p.1 i : ℝ) ≠ 1 := fun h => (p.2 i).2 (Subtype.ext h)
    have := (p.1 i).2.2.lt_of_ne h₁
    linarith⟩

theorem continuous_ofCube {N : ℕ} : Continuous (ofCube : cubeInterior N → _) :=
  continuous_pi fun i => lineHomeomorph.symm.continuous.comp (((continuous_const.mul
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val))).sub
      continuous_const).subtype_mk _)

theorem ofCube_toCube {N : ℕ} (y : Fin N → ℝ) : ofCube ⟨toCube y, toCube_mem y⟩ = y := by
  funext i
  refine (congrArg lineHomeomorph.symm (Subtype.ext ?_)).trans (lineHomeomorph.symm_apply_apply _)
  simp only [toCube]
  ring

theorem toCube_ofCube {N : ℕ} (p : cubeInterior N) : toCube (ofCube p) = p.1 := by
  funext i
  refine Subtype.ext ?_
  simp only [toCube, ofCube, Homeomorph.apply_symm_apply]
  ring

open Classical in
/-- The cube in the one-point compactification of `ℝ^N`: the boundary goes to infinity. -/
def cubeToOnePoint {N : ℕ} (p : Fin N → I) : OnePoint (Fin N → ℝ) :=
  if h : p ∈ cubeInterior N then OnePoint.some (ofCube ⟨p, h⟩) else OnePoint.infty

theorem continuous_cubeToOnePoint {N : ℕ} :
    Continuous (cubeToOnePoint : (Fin N → I) → OnePoint (Fin N → ℝ)) := by
  refine continuous_def.2 fun U hU => ?_
  by_cases hinf : OnePoint.infty ∈ U
  · have hK := ((OnePoint.isOpen_iff_of_mem hinf).1 hU).2
    convert (hK.image continuous_toCube).isClosed.isOpen_compl using 1
    ext p
    simp only [mem_preimage, mem_compl_iff, mem_image, cubeToOnePoint]
    split_ifs with h
    · constructor
      · rintro hp ⟨y, hy, rfl⟩
        rw [ofCube_toCube] at hp
        exact hy hp
      · exact fun hp => by_contra fun hc => hp ⟨ofCube ⟨p, h⟩, hc, toCube_ofCube _⟩
    · exact ⟨fun _ ⟨y, _, hy⟩ => h (hy ▸ toCube_mem y), fun _ => hinf⟩
  · have hW := (OnePoint.isOpen_iff_of_notMem hinf).1 hU
    convert (isOpen_cubeInterior N).isOpenMap_subtype_val _ (hW.preimage continuous_ofCube) using 1
    ext p
    simp only [mem_preimage, mem_image, cubeToOnePoint]
    split_ifs with h
    · exact ⟨fun hp => ⟨⟨p, h⟩, hp, rfl⟩, fun ⟨q, hq, hqp⟩ => by subst hqp; exact hq⟩
    · exact ⟨fun hp => absurd hp hinf, fun ⟨q, _, hq⟩ => absurd (hq ▸ q.2) h⟩

/-- The cube modulo its boundary is the one-point compactification of `ℝ^N`. -/
def sphereWedgeHomeomorphOnePoint (N : ℕ) :
    SphereWedge N Unit ≃ₜ OnePoint (Fin N → ℝ) := by
  let f : SphereWedge N Unit → OnePoint (Fin N → ℝ) :=
    Quot.lift (Sum.elim (fun z => cubeToOnePoint z.2) fun _ => OnePoint.infty) (by
      rintro _ _ ⟨z, rfl, rfl, i, hi⟩
      exact dif_neg fun h => hi.elim (h i).1 (h i).2)
  have hf : Continuous f := continuous_quot_lift _ (continuous_sumElim.2
    ⟨continuous_sigma fun _ => continuous_cubeToOnePoint, continuous_const⟩)
  let g : OnePoint (Fin N → ℝ) → SphereWedge N Unit := fun y =>
    y.elim SphereWedge.base fun y => SphereWedge.mk () (toCube y)
  have hgf : ∀ z, g (f z) = z := by
    intro z
    induction z using Quot.ind with
    | mk z =>
      rcases z with ⟨u, p⟩ | u
      · show g (cubeToOnePoint p) = _
        unfold cubeToOnePoint
        split_ifs with h
        · exact congrArg (SphereWedge.mk ()) (toCube_ofCube ⟨p, h⟩)
        · obtain ⟨i, hi⟩ : ∃ i, p i = 0 ∨ p i = 1 := by
            by_contra hne
            push Not at hne
            exact h hne
          exact (SphereWedge.mk_eq_base ⟨i, hi⟩).symm
      · rfl
  have hfg : ∀ y, f (g y) = y := by
    intro y
    induction y using OnePoint.rec with
    | infty => rfl
    | coe y =>
      show cubeToOnePoint (toCube y) = _
      rw [cubeToOnePoint, dif_pos (toCube_mem y), ofCube_toCube]
  have : CompactSpace (SphereWedge N Unit) :=
    inferInstanceAs (CompactSpace (Quot (SphereWedge.Rel N Unit)))
  exact Continuous.homeoOfEquivCompactToT2 (f := ⟨f, g, hgf, hfg⟩) hf

/-- The cube modulo its boundary is the unit sphere one dimension up. -/
def sphereWedgeHomeomorphSphere (N : ℕ) :
    SphereWedge N Unit ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1 :=
  (sphereWedgeHomeomorphOnePoint N).trans (onePointEquivSphereOfFinrankEq (by simp))

/-- A sphere is not contractible. -/
theorem not_contractibleSpace_sphereWedge (N : ℕ) : ¬ ContractibleSpace (SphereWedge N Unit) := by
  intro h
  have := (sphereWedgeHomeomorphSphere N).symm.contractibleSpace
  obtain ⟨⟨e⟩, -⟩ := reducedHomology_sphere N (EuclideanSpace ℝ (Fin (N + 1))) (by simp)
  have := subsingleton_reducedHomology_of_contractible
    (X := sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) (n := N)
  exact absurd (e.symm.injective (Subsingleton.elim (e.symm 0) (e.symm 1))) (by norm_num)

/-- Spheres of different dimensions are not homotopy equivalent. -/
theorem eq_of_homotopyEquiv_sphereWedge {N M : ℕ}
    (h : Nonempty (ContinuousMap.HomotopyEquiv (SphereWedge N Unit) (SphereWedge M Unit))) :
    N = M := by
  by_contra hne
  obtain ⟨h⟩ := h
  obtain ⟨⟨e⟩, -⟩ := reducedHomology_sphere N (EuclideanSpace ℝ (Fin (N + 1))) (by simp)
  have := (reducedHomology_sphere M (EuclideanSpace ℝ (Fin (M + 1))) (by simp)).2 N hne
  let e' := reducedEquivOfHomotopyEquiv ((sphereWedgeHomeomorphSphere N).symm.toHomotopyEquiv.trans
    (h.trans (sphereWedgeHomeomorphSphere M).toHomotopyEquiv)) N
  exact absurd (e.symm.injective (e'.injective (Subsingleton.elim (e' (e.symm 0)) (e' (e.symm 1)))))
    (by norm_num)

end LinkHomology

end Canon

end
