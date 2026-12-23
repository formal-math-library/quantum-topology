import Canon.ChainFactorization.DeligneCentre
import Canon.Lemmas.ChainFactorization.CountingAlgebras
import Canon.Lemmas.ChainFactorization.JoinFamiliesMaps
import Canon.Lemmas.ChainFactorization.DeligneCentreProjection

/-!
# The centre of the algebra that counts points

In the natural numbers under addition the centre of the algebra over the little `0`-cubes that
counts points restricts to the algebra over the little intervals with all values zero.  So does
the centre of every algebra over the little cubes, and the counting actions depend functorially
on the algebra: higher Hochschild cohomology there is constant at the algebra of zeros.

## Main definitions and results

* `ChainFactorization.gridModules_countMap`, `ChainFactorization.gridModules_countAction`.
* `ChainFactorization.countActionMaps`: the counting actions as a map of the algebras.
-/

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  SSet InfinityCat FactorizationHomology

noncomputable section

namespace ChainFactorization

universe u

/-- On grids of intervals and families of cubes the centre action of an algebra is the zero
algebra on their products. -/
theorem gridModules_countMap {d : ℕ}
    (B : (FunTensor (cubeFamilies.proj.{0} d) (SumFam.proj ℕ) : SSet.{0}) _⦋0⦌) :
    (gridModules ▷ (cubeFamilies.{0} d : SSet.{0})) ≫ countMap B =
      gridProduct d ≫ zeroMap (cubeFamilies.proj.{0} (d + 1)) := by
  have hproj : ((gridModules ▷ (cubeFamilies.{0} d : SSet.{0})) ≫ countMap B) ≫ SumFam.proj ℕ =
      (gridProduct d ≫ zeroMap (cubeFamilies.proj.{0} (d + 1))) ≫ SumFam.proj ℕ := by
    rw [Category.assoc, countMap_comp_proj, gridModules_whiskerRight_smashProj, Category.assoc]
    rfl
  refine NerveOver.hom_ext (SumFam.index ℕ) hproj ?_
  rintro ⟨x, s⟩
  obtain ⟨g, rfl⟩ := ComposableArrows.mk₀_surjective x
  refine ComposableArrows.ext₀ ?_
  have gen : ∀ (P Q : SumFam ℕ), P.card = Q.card → (∀ i, P.mem i = 0) → (∀ i, Q.mem i = 0) →
      P = Q := by
    rintro ⟨n, x⟩ ⟨_, y⟩ rfl hx hy
    exact congrArg (SumFam.mk _) (funext fun i => (hx i).trans (hy i).symm)
  refine gen _ _ ?_ (fun z => ?_) (fun _ => rfl)
  · exact congrArg (fun y : ComposableArrows FinPtd.{0} 0 => (y.obj 0).card)
      (congrArg (fun φ => φ.app (op ⦋0⦌)
        ((ComposableArrows.mk₀ g : (nerve (CubeGrid.{0} 1)) _⦋0⦌), s)) hproj)
  · have h0 : ∀ c, ModuleFamily.markedCount (gridModulesFunctor.obj g) c = 0 := fun c =>
      (congrArg Set.ncard (Set.eq_empty_of_forall_notMem fun _ h => h.1.elim)).trans
        (Set.ncard_empty _)
    exact mul_eq_zero_of_left (h0 _) _

/-- The action that makes `zeroAlgebra 1` the centre of `pointAlgebra`. -/
theorem gridModules_countAction :
    IsCentre (cubeFamilies.proj.{0} 0) (SumFam.proj ℕ) pointAlgebra (countAction pointAlgebra) ∧
      (gridModules ▷ (cubeFamilies.{0} 0 : SSet.{0})) ≫
        (homVertexEquiv _ _).symm (countAction pointAlgebra).1 =
          gridProduct 0 ≫ (homVertexEquiv _ _).symm (zeroAlgebra 1).1 := by
  refine ⟨isCentre_countAction _ (isCoCartesianFibration_cubeFamilies.{0} 0).1, ?_⟩
  refine Eq.trans ?_ ((gridModules_countMap pointAlgebra).trans ?_)
  · exact congrArg ((gridModules ▷ _) ≫ ·) ((homVertexEquiv _ _).symm_apply_apply _)
  · exact congrArg (gridProduct 0 ≫ ·) ((homVertexEquiv _ _).symm_apply_apply _).symm

/-! ### The counting actions as a functor of the algebra -/

/-- A map to a simplicial set of maps, restricted to one vertex, stands for the vertex. -/
theorem lift_const_comp_uncurry {C T V : SSet.{u}} (K : T ⟶ (ihom C).obj V) (t : T _⦋0⦌) :
    lift (𝟙 C) (SSet.const t) ≫ MonoidalClosed.uncurry K =
      (homVertexEquiv C V).symm (K.app _ t) := by
  have hc : lift (𝟙 C) (SSet.const t) =
      lift (𝟙 C) (toUnit C) ≫ (C ◁ (unitHomEquiv T).symm t) := by
    rw [lift_whiskerLeft]
    refine congrArg (lift (𝟙 C)) ?_
    ext Δ x
    rfl
  rw [hc, Category.assoc]
  change _ = MonoidalClosed.uncurry' ((unitHomEquiv _).symm (K.app _ t))
  rw [unitHomEquiv_symm_app, MonoidalClosed.uncurry', MonoidalClosed.uncurry_natural_left,
    ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) (congrArg (· ≫ _) ?_)
  ext Δ x <;> rfl

variable (d : ℕ)

/-- The inclusion of the ∞-groupoid of algebras in the maps. -/
abbrev natAlgebrasIncl :
    natAlgebras d ⟶ (ihom (cubeFamilies.{0} d : SSet.{0})).obj (nerve (SumFam ℕ)) :=
  (core _).ι ≫ (FunTensor (cubeFamilies.proj.{0} d) (SumFam.proj ℕ)).ι

/-- The counting actions of the algebras, as one map. -/
def countActionMaps : natAlgebras d ⟶
    (ihom (nerve ModuleFamily.{0} ⊗ (cubeFamilies.{0} d : SSet.{0}))).obj (nerve (SumFam ℕ)) :=
  MonoidalClosed.curry ((α_ _ _ _).hom ≫
    (nerve ModuleFamily.{0} ◁ MonoidalClosed.uncurry (natAlgebrasIncl d)) ≫ countTensorMap)

/-- The algebras lie over the members of the families. -/
theorem uncurry_natAlgebrasIncl_comp_proj :
    MonoidalClosed.uncurry (natAlgebrasIncl d) ≫ SumFam.proj ℕ =
      fst (cubeFamilies.{0} d : SSet.{0}) (natAlgebras d) ≫ cubeFamilies.proj d :=
  (NerveOver.uncurry_comp_proj (SumFam.index ℕ) inf_le_left (core _).ι).trans
    (JoinFam.uncurry_const _)

/-- At an algebra it is the counting action. -/
theorem countActionMaps_app (B : natAlgebras d _⦋0⦌) :
    (countActionMaps d).app _ B = (countAction B.1).1 := by
  refine (homVertexEquiv _ _).symm.injective ?_
  refine (lift_const_comp_uncurry (countActionMaps d) B).symm.trans
    (Eq.trans ?_ ((homVertexEquiv _ _).symm_apply_apply _).symm)
  rw [countActionMaps, MonoidalClosed.uncurry_curry, countMap]
  rw [show countFunctor B.1 = _ from (lift_const_comp_uncurry (natAlgebrasIncl d) B).symm]
  ext Δ ⟨m, e⟩
  rfl

/-- The counting actions lie over the smash product. -/
theorem uncurry_countActionMaps_comp_proj :
    MonoidalClosed.uncurry (countActionMaps d) ≫ SumFam.proj ℕ =
      fst _ (natAlgebras d) ≫ smashProj moduleEnvelope (cubeFamilies.proj d) := by
  rw [countActionMaps, MonoidalClosed.uncurry_curry, Category.assoc, Category.assoc,
    show countTensorMap ≫ SumFam.proj ℕ = smashProj moduleEnvelope (SumFam.proj ℕ) from rfl]
  ext Δ ⟨⟨m, e⟩, t⟩
  exact congrArg (fun z => smashNFin.app Δ (moduleEnvelope.app Δ m, z))
    (congrArg (fun φ => φ.app Δ (e, t)) (uncurry_natAlgebrasIncl_comp_proj d))

/-- The counting actions are symmetric monoidal in both variables. -/
theorem range_countActionMaps_le :
    Subcomplex.range (countActionMaps d) ≤
      FunBitensor moduleEnvelope (cubeFamilies.proj.{0} d) (SumFam.proj ℕ) := by
  refine le_inf (range_le_fibre _ _ _ (MonoidalClosed.uncurry_injective ?_))
    (range_le_fullSubcomplex _ fun B => ?_)
  · rw [MonoidalClosed.uncurry_natural_right, uncurry_countActionMaps_comp_proj,
      JoinFam.uncurry_const]
  · rw [countActionMaps_app]
    exact (vertex_mem_fullSubcomplex_iff _).1 (countAction B.1).2.1.2

/-- The counting actions restrict to the algebras. -/
theorem countActionMaps_comp_pre :
    countActionMaps d ≫
        (MonoidalClosed.pre (moduleInclusion (cubeFamilies.{0} d : SSet.{0}))).app _ =
      natAlgebrasIncl d := by
  refine MonoidalClosed.uncurry_injective (NerveOver.hom_ext (SumFam.index ℕ) ?_ ?_)
  · change _ ≫ SumFam.proj ℕ = _ ≫ SumFam.proj ℕ
    rw [MonoidalClosed.uncurry_pre_app, Category.assoc, uncurry_countActionMaps_comp_proj,
      uncurry_natAlgebrasIncl_comp_proj, whiskerRight_fst_assoc, moduleInclusion_comp_smashProj]
  · rintro ⟨e, t⟩
    rw [MonoidalClosed.uncurry_pre_app]
    refine (symm_app_apply (countActionMaps d) _ t).symm.trans ?_
    rw [countActionMaps_app, ← symm_app_apply (natAlgebrasIncl d) e t]
    exact congrArg (fun φ => φ.app _ e)
      ((congrArg (moduleInclusion _ ≫ ·) ((homVertexEquiv _ _).symm_apply_apply _)).trans
        (moduleInclusion_comp_countMap t.1))

/-- Restricted to products of grids and families the counting actions are the algebras of
zeros. -/
theorem countActionMaps_comp_pre_gridModules :
    countActionMaps d ≫
        (MonoidalClosed.pre (gridModules ▷ (cubeFamilies.{0} d : SSet.{0}))).app _ =
      zeroHochschild d ≫ natAlgebrasIncl (d + 1) ≫
        (MonoidalClosed.pre (gridProduct d)).app _ := by
  have hc : zeroHochschild d ≫ natAlgebrasIncl (d + 1) =
      SSet.const (zeroAlgebra (d + 1)).1 := by
    ext Δ t
    rfl
  rw [← Category.assoc, hc]
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_pre_app,
    show (zeroAlgebra (d + 1)).1 = homVertexEquiv _ _ (zeroMap (cubeFamilies.proj.{0} (d + 1)))
      from rfl, JoinFam.uncurry_const, whiskerRight_fst_assoc]
  refine NerveOver.hom_ext (SumFam.index ℕ) ?_ ?_
  · change _ ≫ SumFam.proj ℕ = _ ≫ SumFam.proj ℕ
    rw [Category.assoc, uncurry_countActionMaps_comp_proj, whiskerRight_fst_assoc,
      gridModules_whiskerRight_smashProj, Category.assoc, Category.assoc,
      show zeroMap (cubeFamilies.proj.{0} (d + 1)) ≫ SumFam.proj ℕ = cubeFamilies.proj (d + 1)
        from rfl, gridProduct_comp_proj]
  · rintro ⟨z, t⟩
    refine (symm_app_apply (countActionMaps d) _ t).symm.trans ?_
    rw [countActionMaps_app]
    exact congrArg (fun φ => φ.app _ z)
      ((congrArg ((gridModules ▷ _) ≫ ·) ((homVertexEquiv _ _).symm_apply_apply _)).trans
        (gridModules_countMap t.1))

end ChainFactorization
