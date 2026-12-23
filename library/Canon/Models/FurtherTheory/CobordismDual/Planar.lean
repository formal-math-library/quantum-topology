/-
Turning cobordisms upside down commutes with planar composition.
-/
import Canon.BarNatan.DottedOperation
import Canon.Lemmas.BarNatan.DottedPlanarMap
import Canon.Models.FurtherTheory.CobordismDual.Shifted

/-!
# Duality and planar composition

Cobordisms placed into the holes of a planar arc diagram and turned upside down are the cobordisms
turned upside down in the holes.  So duality commutes with the operation of a planar arc diagram
on shifted smoothings and their morphisms.

## Main results

* `FurtherTheory.CobordismDual.map_reflect`: for cobordisms.
* `FurtherTheory.CobordismDual.dualHom_dotlMap`: for morphisms of `Cob³•/l`.
-/

namespace FurtherTheory

namespace CobordismDual

open BarNatan BarNatan.ArcDiagram CategoryTheory

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {O O' : ∀ i, Smoothing (ks i)}

/-- The places of a glued surface turned upside down. -/
def swapVertex (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i)) :
    D.MapVertex O O' ≃ D.MapVertex O' O :=
  Equiv.sumCongr (swapPort (D.smoothing O) (D.smoothing O'))
    (Equiv.sigmaCongrRight fun i => swapPort (O i) (O' i))

variable (D : ArcDiagram ι ks k)

/-- Turning upside down takes the outer boundary to the outer boundary. -/
theorem swapVertex_outPort (x : Port (D.smoothing O) (D.smoothing O')) :
    swapVertex D O O' (D.outPort O O' x) = D.outPort O' O (swapPort _ _ x) := rfl

/-- Turning upside down keeps the vertical edges over the ends of the arcs. -/
theorem swapVertex_endVertex (x : ArcEnd ι ks k) :
    swapVertex D O O' (D.endVertex O O' x) = D.endVertex O' O x := by
  rcases x with q | ⟨i, p⟩ <;> rfl

/-- Turning upside down keeps the vertical edges over the ends of the seams. -/
theorem swapVertex_seamVertex (x : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    swapVertex D O O' (D.seamVertex O O' x) = D.seamVertex O' O x := by
  rcases x with x | ⟨i, p | y⟩
  · exact swapVertex_endVertex D x
  · rfl
  · exact y.1.elim0

/-- Turning upside down twice changes nothing. -/
theorem swapVertex_swapVertex (u : D.MapVertex O O') :
    swapVertex D O' O (swapVertex D O O' u) = u := by
  rcases u with x | ⟨i, p⟩
  · exact congrArg (D.outPort O O') (swapPort_swapPort x)
  · exact congrArg (D.holePort O O' i) (swapPort_swapPort p)

variable (C : ∀ i, Cobordism (O i) (O' i))

/-- Pieces that are glued along an edge are on one component upside down. -/
theorem eqvGen_swapVertex {u v : D.MapVertex O O'} (h : D.mapAdj C u v) :
    (D.mapGlue fun i => reflect (C i)).r (swapVertex D O O' u) (swapVertex D O O' v) := by
  rcases h with ⟨i, p, p', rfl, rfl, h⟩ | ⟨x, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨i, l, rfl, rfl⟩ |
    ⟨i, l, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩
  · refine Relation.EqvGen.rel _ _ (Or.inl ⟨i, _, _, rfl, rfl, ?_⟩)
    rwa [reflect_rel, swapPort_swapPort, swapPort_swapPort]
  · rw [swapVertex_endVertex, swapVertex_endVertex]
    exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨x, rfl, rfl⟩))
  · exact Relation.EqvGen.symm _ _
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inl ⟨l, rfl, rfl⟩))))
  · exact Relation.EqvGen.rel _ _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l, rfl, rfl⟩)))))
  · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l, rfl, rfl⟩))))
  · rw [swapVertex_seamVertex]
    exact Relation.EqvGen.rel _ _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨γ, z, hz, rfl, rfl⟩)))))))
  · rw [swapVertex_seamVertex]
    exact Relation.EqvGen.rel _ _
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨γ, z, hz, rfl, rfl⟩))))))
  · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨q, rfl, rfl⟩))))))))
  · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨q, rfl, rfl⟩))))))))

/-- Pieces on one component are on one component upside down. -/
theorem mapGlue_reflect_of {u v : D.MapVertex O O'} (h : (D.mapGlue C).r u v) :
    (D.mapGlue fun i => reflect (C i)).r (swapVertex D O O' u) (swapVertex D O O' v) := by
  induction h with
  | rel u v h => exact eqvGen_swapVertex D C h
  | refl u => exact (D.mapGlue _).refl _
  | symm u v _ ih => exact (D.mapGlue _).symm ih
  | trans u v w _ _ ih ih' => exact (D.mapGlue _).trans ih ih'

/-- The components of the glued surface are the same upside down. -/
theorem mapGlue_reflect (u v : D.MapVertex O O') :
    (D.mapGlue fun i => reflect (C i)).r (swapVertex D O O' u) (swapVertex D O O' v) ↔
      (D.mapGlue C).r u v := by
  refine ⟨fun h => ?_, mapGlue_reflect_of D C⟩
  have h' := mapGlue_reflect_of D (fun i => reflect (C i)) h
  rw [swapVertex_swapVertex, swapVertex_swapVertex] at h'
  rwa [show (fun i => reflect (reflect (C i))) = C from funext fun i => reflect_reflect (C i)] at h'

/-- A component of the glued surface upside down consists of the same pieces upside down. -/
theorem mapCls_reflect (u : D.MapVertex O O') :
    D.mapCls (fun i => reflect (C i)) (swapVertex D O O' u) =
      (D.mapCls C u).map (swapVertex D O O').toEmbedding := by
  ext v
  rw [Finset.mem_map_equiv, mapCls, mapCls, Finset.mem_filter, Finset.mem_filter]
  refine and_congr (by simp) ?_
  have h := mapGlue_reflect D C u ((swapVertex D O O').symm v)
  rwa [Equiv.apply_symm_apply] at h

/-- The outer boundary of a set of pieces upside down. -/
theorem filter_outPort (K : Finset (D.MapVertex O O')) :
    (Finset.univ.filter fun x => D.outPort O' O x ∈ K.map (swapVertex D O O').toEmbedding) =
      (Finset.univ.filter fun x => D.outPort O O' x ∈ K).map
        (swapPort (D.smoothing O) (D.smoothing O')).toEmbedding := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
  exact Iff.rfl

/-- The boundary in one hole of a set of pieces upside down. -/
theorem filter_holePort (K : Finset (D.MapVertex O O')) (i : ι) :
    (Finset.univ.filter fun p => D.holePort O' O i p ∈ K.map (swapVertex D O O').toEmbedding) =
      (Finset.univ.filter fun p => D.holePort O O' i p ∈ K).map
        (swapPort (O i) (O' i)).toEmbedding := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
  exact Iff.rfl

/-- The genus of a component of the glued surface does not change. -/
theorem mapGenus_reflect (K : Finset (D.MapVertex O O')) :
    D.mapGenus (fun i => reflect (C i)) (K.map (swapVertex D O O').toEmbedding) =
      D.mapGenus C K := by
  unfold mapGenus mapEuler mapWeight
  simp only [filter_outPort, filter_holePort, circleCount_swapPort, sum_partWeight_reflect]
  rw [swapPort, pointCount_map]

/-- **Placing cobordisms into holes commutes with turning them upside down.** -/
theorem map_reflect : (D.map fun i => reflect (C i)) = reflect (D.map C) := by
  refine Cobordism.ext' (fun x y => ?_) (fun x => ?_) rfl
  · have h := mapGlue_reflect D C (D.outPort O O' (swapPort _ _ x))
      (D.outPort O O' (swapPort _ _ y))
    rwa [swapVertex_outPort, swapVertex_outPort, swapPort_swapPort, swapPort_swapPort] at h
  · have h := mapGenus_reflect D C (D.mapCls C (D.outPort O O' (swapPort _ _ x)))
    rwa [← mapCls_reflect, swapVertex_outPort, swapPort_swapPort] at h

/-- The same for dotted cobordisms and planar arc diagrams. -/
theorem dotMap_reflectDot (hD : D.IsDrawable) (C : ∀ i, DottedCobordism (O i) (O' i)) :
    (D.dotMap fun i => reflectDot (C i)) = reflectDot (D.dotMap C) :=
  DottedCobordism.eq_of_weigh_eq fun N => by
    rw [weigh_dotMap D hD, weigh_reflectDot, weigh_dotMap D hD, ← map_reflect]
    rfl

variable {R : Type} [CommRing R]

/-- **Duality commutes with planar composition** of morphisms of `Cob³•/l`. -/
theorem dualHom_dotlMap (hD : D.IsDrawable)
    (f : ∀ i, Cob3Dotl.of R (O i) ⟶ Cob3Dotl.of R (O' i)) :
    dualHom (D.smoothing O) (D.smoothing O') (D.dotlMap R hD f) =
      D.dotlMap R hD fun i => dualHom (O i) (O' i) (f i) := by
  have key : (dualHom (D.smoothing O) (D.smoothing O')).compMultilinearMap
      (D.dotlMultilinear R hD (fun i => Cob3Dotl.of R (O i)) fun i => Cob3Dotl.of R (O' i)) =
      (D.dotlMultilinear R hD (fun i => Cob3Dotl.of R (O' i))
        fun i => Cob3Dotl.of R (O i)).compLinearMap fun i => dualHom (O i) (O' i) := by
    refine multilinearMap_ext_of_span _ _ (fun i => Set.range (Cob3Dotl.homMk R))
      (fun i => Cob3Dotl.span_range_homMk R (O i) (O' i)) fun s hs => ?_
    choose C hC using hs
    obtain rfl : (fun i => Cob3Dotl.homMk R (C i)) = s := funext hC
    refine (congrArg (dualHom _ _) (D.dotlMap_homMk R hD C)).trans ((dualHom_homMk _).trans
      ((congrArg (Cob3Dotl.homMk R) (dotMap_reflectDot D hD C).symm).trans
        ((D.dotlMap_homMk R hD _).symm.trans ?_)))
    exact congrArg (D.dotlMap R hD) (funext fun i => (dualHom_homMk (C i)).symm)
  exact DFunLike.congr_fun key f

end CobordismDual

end FurtherTheory
