import Canon.Lemmas.InfinityCat.Monadicity.ModuleMarked
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Monadicity.Transport

/-!
# Families of modules over a monad

A family of modules over a monad `T` is a section of the action pulled back along `T` that at
each parameter sends the inclusions of intervals keeping the last vertex to edges with invertible
marked entries; its underlying objects are its part in the chart at the interval with one vertex.

## Main results

* `InfinityCat.Monadicity.modulesSection`: the family of all modules.
* `InfinityCat.Monadicity.moveTo_pointOp_modulesSection`: its underlying objects.
* `InfinityCat.Monadicity.exists_hom_monadModules`: a section is a family of modules.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits

namespace SatakeTheory.RankOne.InfinityCat.Monadicity

open _root_.InfinityCat _root_.InfinityCat.Monadicity

noncomputable section

variable {C K : SSet.{u}}

/-- The inclusion of the modules over a monad into the maps from `N(Δᵒᵖ)`. -/
abbrev monadModulesι (T : (monads C) _⦋0⦌) :
    monadModules C T ⟶ (ihom (NDelta.{u} 1)).obj (evaluationTotal C) :=
  (fibre (leftModulesToAlgebras (compositionMonoidal C) (evaluationAction C)) T).ι ≫
    (leftModules (compositionMonoidal C) (evaluationAction C)).ι

/-- The modules over a monad lie over it. -/
theorem uncurry_monadModulesι_comp (T : (monads C) _⦋0⦌) :
    uncurry (monadModulesι T) ≫ evaluationAction C = fst _ _ ≫ monadSection T := by
  rw [← uncurry_natural_right]
  refine curry_injective ?_
  rw [curry_uncurry, curry_fst_eq_const, monadSection, Equiv.apply_symm_apply]
  refine Eq.trans ?_ ((congrArg (· ≫ (DeltaAlg (𝟙 (NDelta.{u} 1)) (compositionMonoidal C)).ι)
    (fibre_ι_comp (leftModulesToAlgebras (compositionMonoidal C) (evaluationAction C)) T)).trans
      (SSet.const_comp _ _))
  simp only [leftModulesToAlgebras, Category.assoc, Subcomplex.lift_ι]
  rfl

/-- The family of all modules over a monad, as a section. -/
def modulesSection (T : (monads C) _⦋0⦌) : NDelta.{u} 1 ⊗ monadModules C T ⟶ monadAction T :=
  pullback.lift (uncurry (monadModulesι T)) (fst _ _) (uncurry_monadModulesι_comp T)

variable {T : (monads C) _⦋0⦌}

/-- The family of modules is a section. -/
theorem modulesSection_snd : modulesSection T ≫ pullback.snd _ _ = fst _ _ :=
  pullback.lift_snd _ _ _

/-- Its values are the values of the modules. -/
theorem modulesSection_fst : modulesSection T ≫ pullback.fst _ _ = uncurry (monadModulesι T) :=
  pullback.lift_fst _ _ _

/-- The value of the family of modules at a module is the module. -/
theorem modulesSection_app (m : (monadModules C T) _⦋0⦌) :
    (lift (𝟙 (NDelta.{u} 1)) (SSet.const m) ≫ modulesSection T) ≫ pullback.fst _ _ =
      (homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).symm m.1.1 := by
  rw [Category.assoc, modulesSection_fst, ← homVertexEquiv_symm_curry_app, curry_uncurry]
  rfl

/-- The underlying objects of the modules are their part in the chart at the interval with one
vertex. -/
theorem moveTo_pointOp_modulesSection :
    moveTo pointOp ≫ modulesSection T =
      chartVertex (monadChart T) baseOp (snd _ _ ≫ monadModulesForget C T) := by
  obtain ⟨b, hb⟩ := exists_eq_chartVertex (isPullback_monadChart T) baseOp
    (moveTo pointOp ≫ modulesSection T) (moveTo_section pointOp _ modulesSection_snd)
  refine hb.trans (congrArg (chartVertex (monadChart T) baseOp) ?_)
  ext ⟨⟨n⟩⟩ ⟨d, x⟩
  let z : (NDelta.{u} 1 ⊗ monadModules C T : SSet.{u}) _⦋n⦌ := (d, x)
  let A : NDelta.{u} 1 ⊗ monadModules C T ⟶ monadAction T := moveTo pointOp ≫ modulesSection T
  have h₁ : markedOf (A.app (op ⦋n⦌) z) = b.app (op ⦋n⦌) z :=
    (congrArg (fun φ : NDelta.{u} 1 ⊗ monadModules C T ⟶ monadAction T =>
      markedOf (φ.app (op ⦋n⦌) z)) hb).trans (markedOf_monadChart _ _)
  refine h₁.symm.trans ?_
  change markedEntry ((moveTo pointOp ≫ modulesSection T ≫ pullback.fst _ _).app (op ⦋n⦌) z) = _
  rw [modulesSection_fst, ← snd_atPoint]
  refine Eq.trans ?_ (monadModulesForget_app T (k := op ⦋n⦌) x).symm
  refine congrArg markedEntry ?_
  have e : atPoint (monadModules C T) ≫ uncurry (monadModulesι T) =
      monadModulesι T ≫ evalVertex (evaluationTotal C) (NDelta.pt fun _ => ⦋0⦌) := by
    rw [evalVertex, comp_lift_assoc, comp_const, Category.comp_id, uncurry_eq,
      ← Category.id_comp (monadModulesι T), ← lift_whiskerLeft_assoc]
    rfl
  exact congrArg (fun φ : monadModules C T ⟶ evaluationTotal C => φ.app (op ⦋n⦌) x) e

/-- A map to the modules is determined by its family. -/
theorem hom_ext_modules {g g' : K ⟶ monadModules C T}
    (h : NDelta.{u} 1 ◁ g ≫ modulesSection T = NDelta.{u} 1 ◁ g' ≫ modulesSection T) : g = g' := by
  have h' := congrArg (· ≫ pullback.fst _ _) h
  simp only [Category.assoc, modulesSection_fst, ← uncurry_natural_left] at h'
  exact (cancel_mono (monadModulesι T)).1 (uncurry_injective h')

variable [Quasicategory C]

/-- A module sends an inclusion keeping the last vertex to an edge with invertible marked
entry. -/
theorem isInvertibleEdge_markedOf_modulesSection (m : (monadModules C T) _⦋0⦌)
    (e : (NDelta.{u} 1) _⦋1⦌) (he : NDelta.IsLastVertexEdge e) :
    C.IsInvertibleEdge (markedOf ((lift (𝟙 (NDelta.{u} 1)) (SSet.const m) ≫
      modulesSection T).app _ e)) := by
  refine isInvertibleEdge_markedOf_of_fst _ ?_
  have h := ((vertex_mem_fullSubcomplex_iff _).1 m.1.2.2).isCoCartesianEdge e he
  exact (congrArg (fun φ : NDelta.{u} 1 ⟶ evaluationTotal C =>
    IsCoCartesianEdge (evaluationAction C ≫ compositionMonoidal C) (φ.app _ e))
      (modulesSection_app m)).mpr h

/-- A section that at each parameter sends the inclusions keeping the last vertex to edges with
invertible marked entries is a family of modules. -/
theorem exists_hom_monadModules (M : NDelta.{u} 1 ⊗ K ⟶ monadAction T)
    (hM : M ≫ pullback.snd _ _ = fst _ _)
    (hmod : ∀ (v : K _⦋0⦌) (e : (NDelta.{u} 1) _⦋1⦌), NDelta.IsLastVertexEdge e →
      C.IsInvertibleEdge (markedOf ((lift (𝟙 (NDelta.{u} 1)) (SSet.const v) ≫ M).app _ e))) :
    ∃ g : K ⟶ monadModules C T, NDelta.{u} 1 ◁ g ≫ modulesSection T = M := by
  let h : NDelta.{u} 1 ⊗ K ⟶ evaluationTotal C := M ≫ pullback.fst _ _
  have hh : h ≫ evaluationAction C = fst _ _ ≫ monadSection T := by
    rw [Category.assoc, pullback.condition, reassoc_of% hM]
  have hmem : Subcomplex.range (curry h) ≤
      leftModules (compositionMonoidal C) (evaluationAction C) := by
    refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun v => ?_)
    · rw [← curry_natural_right, ← Category.assoc, hh, Category.assoc, monadSection_comp,
        curry_fst_eq_const]
    · refine (congrArg (IsLeftModule _ _) (homVertexEquiv_symm_curry_app h v)).mpr ⟨?_, fun e he =>
        ?_⟩
      · rw [Category.assoc, hh, lift_fst_assoc, Category.id_comp]
        exact isDeltaAlg_monadSection T
      · let f : NDelta.{u} 1 ⟶ monadAction T := lift (𝟙 _) (SSet.const v) ≫ M
        refine isCoCartesianEdge_fst_of_markedOf (f.app _ e) ?_ (hmod v e he)
        have hf : f ≫ pullback.snd _ _ = 𝟙 _ := by
          rw [Category.assoc, hM, lift_fst]
        exact (congrArg (fun φ : NDelta.{u} 1 ⟶ NDelta.{u} 1 => NDelta.IsInertEdge (φ.app _ e))
          hf).mpr he.1
  let g₀ : K ⟶ (leftModules (compositionMonoidal C) (evaluationAction C) : SSet.{u}) :=
    Subcomplex.lift (curry h) hmem
  have hg₀ : g₀ ≫ leftModulesToAlgebras (compositionMonoidal C) (evaluationAction C) =
      SSet.const T := by
    refine (cancel_mono (DeltaAlg (𝟙 (NDelta.{u} 1)) (compositionMonoidal C)).ι).1 ?_
    refine ((Category.assoc _ _ _).trans (congrArg (g₀ ≫ ·) (Subcomplex.lift_ι _ _))).trans ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (ihom _).map (evaluationAction C))
      (Subcomplex.lift_ι (curry h) _))).trans ?_
    rw [← curry_natural_right, hh, curry_fst_eq_const, const_comp, monadSection,
      Equiv.apply_symm_apply]
    rfl
  refine ⟨Subcomplex.lift g₀ (range_le_fibre _ _ _ hg₀), pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, modulesSection_fst, ← uncurry_natural_left, ← Category.assoc,
      Subcomplex.lift_ι, Subcomplex.lift_ι, uncurry_curry]
  · rw [Category.assoc, modulesSection_snd, whiskerLeft_fst, hM]

end

end SatakeTheory.RankOne.InfinityCat.Monadicity
