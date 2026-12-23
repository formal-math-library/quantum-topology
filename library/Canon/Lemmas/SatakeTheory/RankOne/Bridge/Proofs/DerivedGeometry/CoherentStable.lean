import Canon.Bridge.Proofs.DerivedGeometry.ModuleTStructure
import Canon.DerivedGeometry.QuasiCompactScheme
import Canon.DerivedGeometry.UnderlyingScheme
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.SupportedCoherentStable

/-!
# Coherent sheaves form a stable infinity-category

In a null pushout square of modules the homology of each of the outer corners vanishes where that
of the other two does in the same and the adjacent degree.  So one bound on the degrees for all
affine opens passes to cofibres and fibres of quasi-coherent sheaves, as finite generation does
over Noetherian rings: the coherent sheaves on a prestack locally almost of finite type form a
stable full subcategory.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

attribute [local instance 2000] Preorder.smallCategory

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

section

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- A property of the homology of modules holds of an object isomorphic to a module exactly when
it holds of that module. -/
theorem forall_tupleOf_iff_of_iso {x : (moduleCategory R) _⦋0⦌} {M : SemifreeModule R.1.obj}
    (e : hoObj x ≅ hoObj (moduleObject R M)) (P : ∀ {A : DGAlgCat.{u} k}, DGModule A → Prop)
    (hP : ∀ {A : DGAlgCat.{u} k} {M N : DGModule A} (g : M ⟶ N) (h : N ⟶ M),
      (∀ n, ∀ z ∈ M.cycles n, h.toLinearMap (g.toLinearMap z) - z ∈ M.boundaries n) →
        P N → P M) :
    (∀ a, P ((tupleOf ((moduleCategoryIncl R).app _ x)).obj a).toDGModule) ↔ P M.toDGModule := by
  constructor
  · intro h
    have h' := forall_tupleOf_of_retract (v := algebraVertex R) (x := moduleObject R M) (y := x)
      ⟨e.inv, e.hom, e.inv_hom_id⟩ P hP h
    rw [show tupleOf (moduleObject R M).1.1 = _ from tupleOf_moduleCategoryIncl R
      (moduleObject R M),
      moduleOf_moduleObject] at h'
    exact h' (⟨0, Nat.one_pos⟩ : Fin 1)
  · intro h
    refine forall_tupleOf_of_retract (v := algebraVertex R) (x := x) (y := moduleObject R M)
      ⟨e.hom, e.inv, e.hom_inv_id⟩ P hP ?_
    rw [show tupleOf (moduleObject R M).1.1 = _ from tupleOf_moduleCategoryIncl R
      (moduleObject R M),
      moduleOf_moduleObject]
    exact fun _ => h

end

section

variable {v : (DGAlgebra k) _⦋0⦌}

/-- The entries of a zero object have no homology and are coherent. -/
theorem homologyVanishes_and_isCoherent_of_isZeroVertex
    {x : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌}
    (hx : IsZeroVertex (underlying (modProj v) : SSet.{u + 1}) x) :
    (∀ a n, ((tupleOf x.1.1).obj a).toDGModule.HomologyVanishes n) ∧
      ∀ a, ((tupleOf x.1.1).obj a).toDGModule.IsCoherent := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  have := quasicategory_moduleCategory R
  let Z : SemifreeModule R.1.obj :=
    SemifreeModule.sigma fun j : PEmpty.{u + 1} => (j.elim : SemifreeModule R.1.obj)
  have : IsEmpty Z.basis := ⟨fun y => (y : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
  have hZ : IsZeroVertex (moduleCategory R) (moduleObject R Z) :=
    toModuleCategory_vertexOf Z ▸ isZeroVertex_app_iso (moduleNerveIso R)
      (isZeroVertex_of_isEmpty (Z := (Z : (semifreeModules R).Obj)) _ rfl)
  obtain ⟨e⟩ := nonempty_iso_of_isZeroVertex (C := moduleCategory R) hx hZ
  have : Subsingleton Z.toDGModule.carrier :=
    inferInstanceAs (Subsingleton (Z.basis →₀ R.1.obj.carrier))
  have hv : ∀ n, Z.toDGModule.HomologyVanishes n := fun n z _ =>
    Subsingleton.elim 0 z ▸ zero_mem _
  refine ⟨fun a n => (forall_tupleOf_iff_of_iso e (fun M => M.HomologyVanishes n)
      (fun g h hg hN => hN.of_maps g h hg)).2 (hv n) a,
    (forall_tupleOf_iff_of_iso e (fun M => M.IsCoherent)
      (fun g h hg hN => hN.of_maps g h hg)).2 ⟨⟨0, 0, fun n _ => hv n⟩, fun n => ?_⟩⟩
  exact ⟨∅, by simp, fun z _ => Subsingleton.elim 0 z ▸ zero_mem _⟩

end

end SatakeTheory.RankOne.DerivedGeometry
