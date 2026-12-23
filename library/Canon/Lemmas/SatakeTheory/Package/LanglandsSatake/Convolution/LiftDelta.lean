import Canon.LanglandsSatake.DeltaSystem
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.ModuleEquivalence
import Canon.Lemmas.LanglandsStatement.Satake.LoopPointCharts
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.OpenImmersion.PushforwardStructure
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftLevelZero
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.RetractionClass

/-!
# The lift of the delta module

At level zero the lift of the point module at the base point is the point module at the graph that
the lattice of a graph takes to it.

## Main results

* `LanglandsSatake.nonempty_pushforwardDModule_comp_iso`: `p_* g_* = (g ≫ p)_*` on modules.
* `LanglandsSatake.nonempty_graphLift_zero_delta_iso`: the lift of delta at level zero.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands LanglandsStatement TopologicalSpace DerivedCategory

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

/-- The sections over the empty open are a single one
(`ClassicalLanglands.RationalPoint.subsingleton_sections_bot`, without the modules on the point). -/
theorem subsingleton_sections_empty {T : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} (M : SheafOfModules.{u} R) :
    Subsingleton (M.val.obj (Opposite.op (⊥ : Opens T))) :=
  ⟨fun s t => TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf _).obj M)
    (fun i : PEmpty.{1} => i.elim) ⊥ (fun i => i.elim) bot_le s t fun i => i.elim⟩

section Composite

variable {k : Type u} [Field k] [CharZero k] {Z V W : Over (Spec (CommRingCat.of k))}
  [Smooth Z.hom] [Smooth V.hom] [Smooth W.hom] (g : Z ⟶ V) [IsClosedImmersion g.left] (p : V ⟶ W)
  [IsClosedImmersion p.left]

/-- On modules the pushforward along a composite of closed immersions is the composite of the
pushforwards. -/
theorem nonempty_pushforwardDModule_comp_iso :
    Nonempty (pushforwardDModule g ⋙ pushforwardDModule p ≅ pushforwardDModule (g ≫ p)) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Z))
  let := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf V))
  let := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf W))
  have : IsClosedImmersion (g ≫ p).left := inferInstanceAs (IsClosedImmersion (g.left ≫ p.left))
  obtain ⟨eg⟩ := nonempty_directImage_single_iso g
  obtain ⟨ep⟩ := nonempty_directImage_single_iso p
  obtain ⟨eh⟩ := nonempty_directImage_single_iso (g ≫ p)
  let C := SheafOfModules.{u} (differentialOperatorSheaf Z)
  obtain ⟨ec₀⟩ := nonempty_directImage_comp_iso g p
  let ec : singleFunctor C 0 ⋙ directImage g ⋙ directImage p ≅
      singleFunctor C 0 ⋙ directImage (g ≫ p) :=
    singleIsoOfMinus 0 ec₀
  let e : (pushforwardDModule g ⋙ pushforwardDModule p) ⋙ singleFunctor _ 0 ≅
      pushforwardDModule (g ≫ p) ⋙ singleFunctor _ 0 :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ ep.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eg.symm _ ≪≫
        Functor.associator _ _ _ ≪≫ ec ≪≫ eh
  exact ⟨(Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ (singleFunctorCompHomologyFunctorIso _ 0).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e (homologyFunctor _ 0) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (singleFunctorCompHomologyFunctorIso _ 0) ≪≫ Functor.rightUnitor _⟩

end Composite

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  LanglandsSatake.smooth_rationalPoint

/-- **The lift of delta at level zero** is the point module at the graph over the base point. -/
theorem nonempty_graphLift_zero_delta_iso {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) (b : ℕ)
    (e : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ graphAmbient ρ 0 b)
    [IsClosedImmersion e.left] (he : e ≫ graphLattice ρ 0 b = ρ.loopPoint b 1) :
    Nonempty ((graphLift ρ 0 b).obj ((pushforwardDModule (ρ.loopPoint (K := k) b 1)).obj
        (DModule.structureSheaf (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj) ≅
      (pushforwardDModule e).obj
        (DModule.structureSheaf (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj) :=
            by
  have := smooth_graphAmbient ρ 0 b
  let q := graphLattice ρ 0 b
  have := isIso_graphLattice_zero ρ b
  have : IsIso q.left := inferInstanceAs (IsIso ((Over.forget _).map q))
  have : IsClosedImmersion q.left := inferInstance
  have : IsOpenImmersion q.left := inferInstance
  let O := (DModule.structureSheaf (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj
  obtain ⟨c⟩ := nonempty_pushforwardDModule_comp_iso e q
  let M := (pushforwardDModule (e ≫ q)).obj O
  have hM : IsZeroOn M ⟨(closure (ρ.loopClosedPoint b '' {g | ρ.IsBounded b g}))ᶜ,
      isClosed_closure.isOpen_compl⟩ := by
    have : IsClosedImmersion (e ≫ q).left :=
      inferInstanceAs (IsClosedImmersion (e.left ≫ q.left))
    refine (isZeroOn_pushforwardDModule_iff (e ≫ q) O).2 fun U hU => ?_
    have hU' : U = ⊥ := eq_bot_iff.2 fun x hx => hU hx (subset_closure ⟨1, isBounded_one ρ b, ?_⟩)
    · subst hU'
      exact subsingleton_sections_empty _
    · rw [MatrixRealisation.loopClosedPoint, ← he]
      exact congrArg (e ≫ q).left.base (Subsingleton.elim (α := Spec (CommRingCat.of k)) _ _)
  obtain ⟨i⟩ := nonempty_graphLift_zero_iso ρ b (fun N => IsZeroOn N _) fun _ h => h
  rw [← he]
  exact ⟨i.app ⟨M, hM⟩ ≪≫ (sheafTensorTransferIso q).app M ≪≫
    (restrictDModules q).mapIso ((c.app O).symm ≪≫ (pushforwardDModuleOpenIso q).app _) ≪≫
    (@asIso _ _ _ _ (restrictDModulesAdjunction q).counit
      (isIso_counit_restrictDModulesAdjunction q)).app _⟩

end SatakePackage.LanglandsSatake

end
