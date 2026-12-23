import Canon.Lemmas.InfinityCat.PresentableAlgebras.Quasicategories
import Canon.Lemmas.InfinityCat.UniversalArrowInitial
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Monadicity.Free
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Monadicity.TransportMarked

/-!
# Universal arrows to the forgetful map of modules

An edge `η` from `x` to the underlying object of a module `m` over a monad `T` is universal as
soon as the image under `T` of its factor through the edge at the last vertex, followed by the
action, is invertible: the transport attached to `η` is then coCartesian at every interval, and
sections with such a transport extend over simplices (Lurie, *Higher algebra*, Proposition
4.2.4.2 and Corollary 4.2.4.8).

## Main results

* `InfinityCat.Monadicity.isUniversalArrow_monadModulesForget`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace SatakeTheory.RankOne.InfinityCat.Monadicity

open _root_.InfinityCat _root_.InfinityCat.Monadicity

noncomputable section

variable {C : SSet.{u}} [Quasicategory C] {T : (monads C) _⦋0⦌}

/-- The edge that forgets the mark is an inclusion of intervals. -/
theorem isInertEdge_homotopyAt_skipTop {Z : SSet.{u}}
    (k : (NDelta.{u} 1 ⊗ Z : SSet.{u}) _⦋0⦌) :
    NDelta.IsInertEdge (transportValue (homotopyAt (Z := Z) skipTop) k) := by
  obtain ⟨d, z⟩ := k
  obtain ⟨j, rfl⟩ := (nerveEquiv (C := (DeltaN.{u} 1)ᵒᵖ)).symm.surjective d
  have e : transportValue (homotopyAt (Z := Z) skipTop) (nerveEquiv.symm j, z) =
      ComposableArrows.mk₁ (skipTop.app j) := by
    refine Eq.trans ?_ (component_nerveHomotopy skipTop j)
    refine congrArg SSet.yonedaEquiv ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ InfinityCat.nerveHomotopy skipTop) ?_)
    ext d t <;> rfl
  refine (congrArg NDelta.IsInertEdge e).mpr ?_
  exact SectionKan.LastVertexStage.isInert_skipMarked j.unop

/-- A transport to a family of modules with invertible marked entry at the interval with one
vertex is coCartesian at every interval. -/
theorem isCoCartesianEdge_transportValue {Z : SSet.{u}} {x : Z ⟶ C}
    (g : Z ⟶ monadModules C T)
    (ρ : FamilyArrow (chartVertex (monadChart T) topOp (snd _ _ ≫ x))
      (NDelta.{u} 1 ◁ g ≫ modulesSection T))
    (hρ : ρ.map ≫ pullback.snd _ _ = homotopyAt skipTop) (z : Z _⦋0⦌)
    (h₀ : C.IsInvertibleEdge (markedOf (transportValue ρ.map (pointVertex, z))))
    (d : (NDelta.{u} 1) _⦋0⦌) :
    IsCoCartesianEdge (pullback.snd (evaluationAction C) (monadSection T))
      (transportValue ρ.map (d, z)) := by
  have hq : (pullback.snd (evaluationAction C) (monadSection T)).app (op ⦋1⦌)
      (transportValue ρ.map (d, z)) = transportValue (homotopyAt (Z := Z) skipTop) (d, z) :=
    (component_comp ρ.map (pullback.snd (evaluationAction C) (monadSection T)) (d, z)).symm.trans
      (congrArg (fun h : (NDelta.{u} 1 ⊗ Z) ⊗ Δ[1] ⟶ NDelta.{u} 1 => transportValue h (d, z)) hρ)
  refine isCoCartesianEdge_of_markedOf _ ?_ ?_
  · exact (congrArg NDelta.IsInertEdge hq).mpr (isInertEdge_homotopyAt_skipTop (Z := Z) (d, z))
  · obtain ⟨j, rfl⟩ := (nerveEquiv (C := (DeltaN.{u} 1)ᵒᵖ)).symm.surjective d
    let e : (NDelta.{u} 1) _⦋1⦌ := ComposableArrows.mk₁ (Quiver.Hom.op
      (show DeltaN.point.{u} ⟶ j.unop from
        fun k => SimplexCategory.const ⦋0⦌ (j.unop.shape k) (Fin.last _)) : j ⟶ op DeltaN.point)
    have he : NDelta.IsLastVertexEdge e := ⟨fun k i => by fin_cases i; rfl, rfl⟩
    have hs : (NDelta.{u} 1).δ 1 e = nerveEquiv.symm j := ComposableArrows.ext₀ rfl
    have ht : (NDelta.{u} 1).δ 0 e = pointVertex := ComposableArrows.ext₀ rfl
    rw [← hs]
    refine (isInvertibleEdge_transportValue_iff ρ hρ z he ?_).1 ?_
    · rw [ht]
      exact h₀
    · refine (congrArg (fun φ : NDelta.{u} 1 ⟶ monadAction T =>
        C.IsInvertibleEdge (markedOf (φ.app (op ⦋1⦌) e))) ?_).mpr
          (isInvertibleEdge_markedOf_modulesSection (g.app _ z) e he)
      rw [← Category.assoc, lift_whiskerLeft, const_comp]

/-- An edge to the underlying object of a module is universal when the image under the monad of
its factor through the edge at the last vertex, followed by the action, is invertible. -/
theorem isUniversalArrow_monadModulesForget {x : C _⦋0⦌} {m : (monadModules C T) _⦋0⦌}
    (η : Edge x ((monadModulesForget C T).app _ m)) (η₁ : Edge x (moduleInnerObject T m))
    (h : Edge.CompStruct η₁ (moduleLast T m) η)
    (hη : IsIso (Truncated.HomotopyCategory.homMk (η₁.map (monadEndofunctor C T)).toTruncated ≫
      Truncated.HomotopyCategory.homMk (moduleAction T m).toTruncated)) :
    IsUniversalArrow (monadModulesForget C T) η := by
  have := innerFibration_evaluationAction (C := C)
  have : Quasicategory (monadModules C T) := quasicategory_leftModulesOver _ T
  refine underObjects.isUniversalArrow_of_isStronglyInitial fun n σ hσ => ?_
  let U := monadModulesForget C T
  let g : (∂Δ[n + 1] : SSet.{u}) ⟶ monadModules C T := σ ≫ underObjects.base U x
  let M : NDelta.{u} 1 ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ monadAction T :=
    NDelta.{u} 1 ◁ g ≫ modulesSection T
  have hM : M ≫ pullback.snd _ _ = fst _ _ := by
    rw [Category.assoc, modulesSection_snd, whiskerLeft_fst]
  have hM₀ : moveTo pointOp ≫ M = chartVertex (monadChart T) baseOp (snd _ _ ≫ g ≫ U) := by
    rw [moveTo_whiskerLeft, moveTo_pointOp_modulesSection, whiskerLeft_chartVertex]
  let η' : FamilyArrow (∂Δ[n + 1].ι ≫ SSet.const x) (g ≫ U) :=
    ⟨underObjects.homotopy σ, (underObjects.homotopy_ends σ).1.trans (comp_const _ _).symm,
      (underObjects.homotopy_ends σ).2⟩
  let v := boundaryVertex n 0
  have hg : g.app _ v = m := by
    change (underObjects.base U x).app _ (σ.app _ v) = m
    rw [hσ, underObjects.base_ofEdge]
  have hcomp : transportValue η'.map v = η.edge := by
    have hc : (SSet.const v : Δ[0] ⟶ _) ≫ σ = SSet.const (underObjects.ofEdge η) := by
      rw [const_comp, hσ]
    have e := underObjects.homotopy_comp (SSet.const v : Δ[0] ⟶ _) σ
    rw [hc, underObjects.homotopy_const_ofEdge] at e
    change SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ underObjects.homotopy σ) = η.edge
    have h' : lift (SSet.const v) (𝟙 Δ[1]) ≫ underObjects.homotopy σ =
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
          (SSet.const v : Δ[0] ⟶ (∂Δ[n + 1] : SSet.{u})) ▷ Δ[1] ≫ underObjects.homotopy σ := by
      rw [lift_whiskerRight_assoc, comp_const]
    rw [h', ← e, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
  obtain ⟨M', M'₀, η'', hM', hM'₀, hMM', hη''⟩ := exists_extension_of_isCoCartesian_transport
    (isPullback_monadChart T) n (SSet.const x) M hM hM₀ η' fun ρ hρ hT a => by
      have key : ∀ (m' : (monadModules C T) _⦋0⦌), g.app _ v = m' → m' = m →
          C.IsInvertibleEdge (markedOf (transportValue ρ.map (pointVertex, v))) := by
        rintro _ rfl e
        have hx : (∂Δ[n + 1].ι ≫ SSet.const x).app _ v = x :=
          (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ C => φ.app _ v)
            (comp_const ∂Δ[n + 1].ι x)).trans
            (InfinityCat.const_app_vertex (X := (∂Δ[n + 1] : SSet.{u})) x v)
        have key₂ : ∀ (c : C _⦋0⦌) (d : (monadModules C T) _⦋0⦌)
            (ζ : Edge c (U.app _ d)) (ζ₁ : Edge c (moduleInnerObject T d)),
            c = (∂Δ[n + 1].ι ≫ SSet.const x).app _ v → d = g.app _ v →
            ζ.edge = transportValue η'.map v → Edge.CompStruct ζ₁ (moduleLast T d) ζ →
            IsIso (Truncated.HomotopyCategory.homMk (ζ₁.map (monadEndofunctor C T)).toTruncated ≫
              Truncated.HomotopyCategory.homMk (moduleAction T d).toTruncated) →
            C.IsInvertibleEdge (markedOf (transportValue ρ.map (pointVertex, v))) := by
          rintro _ _ ζ ζ₁ rfl rfl hζ hc hi
          exact isInvertibleEdge_transportValue_point g η' ρ hT v hζ hc hi
        exact key₂ x m η η₁ hx.symm e.symm hcomp.symm h hη
      exact isCoCartesianEdge_transportValue g ρ hρ v (key m hg rfl) a
  obtain ⟨g', hg'⟩ := exists_hom_monadModules M' hM' fun w e he => by
    obtain ⟨w, rfl⟩ : ∃ w' : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌, ∂Δ[n + 1].ι.app _ w' = w :=
      ⟨⟨w, by simp [boundary_obj_eq_univ]⟩, rfl⟩
    refine (congrArg (fun φ : NDelta.{u} 1 ⟶ monadAction T =>
      C.IsInvertibleEdge (markedOf (φ.app (op ⦋1⦌) e))) ?_).mpr
        (isInvertibleEdge_markedOf_modulesSection (g.app _ w) e he)
    have hw : lift (𝟙 (NDelta.{u} 1)) (SSet.const (∂Δ[n + 1].ι.app _ w)) =
        lift (𝟙 _) (SSet.const w) ≫ NDelta.{u} 1 ◁ ∂Δ[n + 1].ι := by
      rw [lift_whiskerLeft, const_comp]
    rw [hw, Category.assoc, hMM', ← Category.assoc, lift_whiskerLeft, const_comp]
  have hext : ∂Δ[n + 1].ι ≫ g' = g := by
    refine hom_ext_modules ?_
    rw [whiskerLeft_comp_assoc, hg', hMM']
  have hU : M'₀ = g' ≫ U := by
    refine eq_of_chartVertex_eq (isPullback_monadChart T) ?_
    rw [← hM'₀, ← hg', moveTo_whiskerLeft, moveTo_pointOp_modulesSection, whiskerLeft_chartVertex]
  refine ⟨underObjects.mk g' η''.map η''.src (η''.tgt.trans hU), underObjects.hom_ext ?_ ?_⟩
  · rw [Category.assoc, underObjects.mk_base]
    exact hext
  · rw [underObjects.homotopy_comp, underObjects.homotopy_mk]
    exact hη''

end

end SatakeTheory.RankOne.InfinityCat.Monadicity
