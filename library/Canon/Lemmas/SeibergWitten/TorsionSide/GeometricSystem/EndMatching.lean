/-
Identifications of pieces which match the outer halves of their ends.
-/
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Reparam

/-!
# Pieces matched along their ends

An identification of two pieces need only match the outer halves of their ends, up to a change of
the coordinates of the tori: this is what isotopic links give, and all that regular data see.

## Main definitions

* `SeibergWitten.TorsionSide.EndMatching`: the identifications.
* `SeibergWitten.TorsionSide.EndMatching.homologyEquiv`: the isomorphism on homology.

## Main results

* `SeibergWitten.TorsionSide.EndMatching.isAdmissible_comp_iff`: admissible classes correspond.
-/

open scoped Manifold ContDiff
open Set SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

/-- An orientation preserving diffeomorphism of pieces which carries the outer half of each end to
that of an end, changing the coordinates of the tori. -/
structure EndMatching (E M : TorusManifold) where
  /-- The diffeomorphism. -/
  diffeo : E.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier
  /-- It preserves the orientation. -/
  preserves : E.orientation.Preserves M.orientation diffeo
  /-- The corresponding ends. -/
  ends : Fin M.numEnds ≃ Fin E.numEnds
  /-- The changes of coordinates. -/
  torusMap : Fin M.numEnds → TorusDiffeomorph
  /-- The outer halves correspond. -/
  diffeo_torusEnd : ∀ i q s, 0 ≤ s →
    diffeo (E.torusEnd (ends i) (torusMap i q, s)) = M.torusEnd i (q, s)

namespace EndMatching

variable {E M : TorusManifold} (F : EndMatching E M)

/-- The diffeomorphism, as a continuous map. -/
def map : C(E.carrier, M.carrier) :=
  ⟨F.diffeo, F.diffeo.continuous⟩

/-- The inverse, as a continuous map. -/
def invMap : C(M.carrier, E.carrier) :=
  ⟨F.diffeo.symm, F.diffeo.symm.continuous⟩

private theorem mapH_leftInverse {A B : TorusManifold} (f : C(A.carrier, B.carrier))
    (g : C(B.carrier, A.carrier)) (h : g.comp f = ContinuousMap.id _) :
    Function.LeftInverse (TorusManifold.mapH g) (TorusManifold.mapH f) := fun x => by
  obtain ⟨c, rfl⟩ := A.surjective_classMap x
  rw [TorusManifold.mapH_classMap, TorusManifold.mapH_classMap, ← integralH1.map_comp_apply, h,
    integralH1.map_id, LinearMap.id_apply]

/-- The inverse identification. -/
def symm : EndMatching M E where
  diffeo := F.diffeo.symm
  preserves := F.preserves.diffeomorph_symm
  ends := F.ends.symm
  torusMap j := (F.torusMap (F.ends.symm j)).symm
  diffeo_torusEnd j q s hs := by
    obtain ⟨i, rfl⟩ := F.ends.surjective j
    rw [Equiv.symm_apply_apply]
    refine (congrArg F.diffeo.symm ?_).trans (F.diffeo.symm_apply_apply _)
    rw [← F.diffeo_torusEnd i ((F.torusMap i).symm q) s hs, (F.torusMap i).apply_symm_apply]

/-- The isomorphism on homology modulo torsion. -/
def homologyEquiv : E.H ≃+ M.H where
  toFun := TorusManifold.mapH F.map
  invFun := TorusManifold.mapH F.invMap
  left_inv := mapH_leftInverse F.map F.invMap
    (ContinuousMap.ext fun x => F.diffeo.symm_apply_apply x)
  right_inv := mapH_leftInverse F.invMap F.map
    (ContinuousMap.ext fun x => F.diffeo.apply_symm_apply x)
  map_add' := map_add _

theorem toAddMonoidHom_homologyEquiv :
    F.homologyEquiv.toAddMonoidHom = TorusManifold.mapH F.map :=
  rfl

/-- The torus of an end goes to that of the corresponding end. -/
theorem map_comp_torus (i : Fin M.numEnds) :
    (F.map.comp (E.torus (F.ends i))).comp ⟨F.torusMap i, (F.torusMap i).continuous⟩ =
      M.torus i :=
  ContinuousMap.ext fun q => F.diffeo_torusEnd i q 0 le_rfl

/-- **Admissible classes correspond.** -/
theorem isAdmissible_comp_iff (α : M.H →+ ℤ) :
    E.IsAdmissible (α.comp (TorusManifold.mapH F.map)) ↔ M.IsAdmissible α := by
  have hne : α.comp (TorusManifold.mapH F.map) ≠ 0 ↔ α ≠ 0 := by
    refine not_congr ⟨fun h => AddMonoidHom.ext fun x => ?_, fun h => by rw [h]; rfl⟩
    obtain ⟨y, rfl⟩ := F.homologyEquiv.surjective x
    exact DFunLike.congr_fun h y
  refine and_congr hne ⟨fun h i => ?_, fun h j => ?_⟩
  · obtain ⟨c, hc⟩ := h (F.ends i)
    refine ⟨integralH1.map ⟨(F.torusMap i).symm, (F.torusMap i).symm.continuous⟩ c, ?_⟩
    rw [← F.map_comp_torus i, ← integralH1.map_comp_apply, ContinuousMap.comp_assoc,
      show ContinuousMap.comp (⟨F.torusMap i, (F.torusMap i).continuous⟩ : C(Torus, Torus))
          ⟨(F.torusMap i).symm, (F.torusMap i).symm.continuous⟩ = ContinuousMap.id Torus from
        ContinuousMap.ext fun q => (F.torusMap i).apply_symm_apply q,
      ContinuousMap.comp_id, integralH1.map_comp_apply]
    exact hc
  · obtain ⟨i, rfl⟩ := F.ends.surjective j
    obtain ⟨c, hc⟩ := h i
    refine ⟨integralH1.map ⟨F.torusMap i, (F.torusMap i).continuous⟩ c, ?_⟩
    rw [← F.map_comp_torus i, integralH1.map_comp_apply, integralH1.map_comp_apply] at hc
    exact hc

end EndMatching

end SeibergWitten.TorsionSide

end
