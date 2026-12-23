import Canon.Lemmas.DerivedGeometry.DGModule.ValueShift
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Tower.CrystalMaps
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Tower.ValuesBasis
import Canon.Lemmas.InfinityCat.Proofs.TowerSectionsLimit
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.Proofs.TowerValues
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Comparison.Tower.Models

/-!
# The values over the tower of principal parts

In coordinates the coefficients at the exponents of degree `i` map the maps out of the shifted
unit over the thickening of order `i` to a finite power of the values of the shifted module over
the algebra of the point.  Over the thickening of order `m` those of degree at most `m` identify
the maps with a finite power, and after precomposition with combinations of the generators with
cycles over the monomials they identify the maps out of the free module on all exponents at the
point with the power over all exponents.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.PointModels.towerTheta`: the coefficients.
* `DerivedGeometry.SmoothCrystals.PointModels.isWeakEquivalence_pi_towerTheta`: the stages.
* `DerivedGeometry.SmoothCrystals.PointModels.isWeakEquivalence_pi_freeValues`: the point.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial Limits

namespace SatakeTheory.RankOne.SSet

/-- A map into a power that lifts against monomorphisms does so into the power grouped along a
partition of the indices. -/
theorem rlp_pi_lift_sigma {α : Type} {β : α → Type} {X Y : SSet.{u}}
    (f : (Σ a, β a) → (X ⟶ Y))
    (hf : (MorphismProperty.monomorphisms SSet.{u}).rlp (Pi.lift f)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (Pi.lift fun a => Pi.lift fun b : β a => f ⟨a, b⟩) := by
  let F : (∏ᶜ fun _ : Σ a, β a => Y) ⟶ ∏ᶜ fun a => ∏ᶜ fun _ : β a => Y :=
    Pi.lift fun a => Pi.lift fun b => Pi.π (fun _ : Σ a, β a => Y) ⟨a, b⟩
  let G : (∏ᶜ fun a => ∏ᶜ fun _ : β a => Y) ⟶ ∏ᶜ fun _ : Σ a, β a => Y :=
    Pi.lift fun p => Pi.π (fun a => ∏ᶜ fun _ : β a => Y) p.1 ≫ Pi.π (fun _ : β p.1 => Y) p.2
  have : IsIso F := ⟨G, Pi.hom_ext _ _ fun p => by simp [F, G],
    Pi.hom_ext _ _ fun a => Pi.hom_ext _ _ fun b => by simp [F, G]⟩
  rw [show (Pi.lift fun a => Pi.lift fun b : β a => f ⟨a, b⟩) = Pi.lift f ≫ F from
    Pi.hom_ext _ _ fun a => Pi.hom_ext _ _ fun b => by simp [F]]
  exact MorphismProperty.comp_mem _ _ _ hf fun _ _ _ _ => inferInstance

end SatakeTheory.RankOne.SSet

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry

namespace DGModule

open _root_.DerivedGeometry.DGModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- Multiplication by one is the identity of values. -/
theorem valueScalar_one (M : SemifreeModule R.obj) (h₀ : (1 : R.obj.carrier) ∈ R.obj.deg 0)
    (hd : R.obj.d 1 = 0) {d : SimplexCategoryᵒᵖ}
    (g : LevelHom (SemifreeModule.unit R.obj) M d) :
    (valueScalar M 1 h₀ hd).app d g = g :=
  ext_of_valueOf ((valueOf_valueScalar 1 h₀ hd g).trans
    ((congrArg (· • valueOf g) (map_one _)).trans (one_smul _ _)))

/-- The base change along a map equal to the identity is onto on values. -/
theorem surjective_valuePush_of_eq_id (N : SemifreeModule R.obj) {f : R ⟶ R} (hf : f = 𝟙 R)
    (d : SimplexCategoryᵒᵖ) : Function.Surjective ((valuePush N f).app d) := by
  subst hf
  refine (bijective_valueTransform (pushLevel N (𝟙 R))
    (fun d {_} hx => pushLevel_mem (𝟙 R) d hx) (pushLevel_d (𝟙 R))
    (pushLevel_natural (𝟙 R)) (fun d => ?_) (fun d x hx => ?_) d).2
  all_goals
    have e : ∀ x, pushLevel N (𝟙 R) d x = x := fun x => Finsupp.ext fun i =>
      congrArg (fun h : (tensorForms R).obj d ⟶ (tensorForms R).obj d =>
        h.hom.toAlgHom ((show N.basis →₀ _ from x) i)) (CommDGAlgCat.tensorMap_id)
  · exact (funext e : (pushLevel N (𝟙 R) d : _ → _) = id) ▸ Function.bijective_id
  · exact e x ▸ hx

end DGModule

namespace SmoothCrystals.PointModels

open _root_.DerivedGeometry.SmoothCrystals _root_.DerivedGeometry.SmoothCrystals.PointModels

attribute [local instance] fintypeBoundedExponent

open _root_.DerivedGeometry.DGModule (mapSpace valueSpace valueSet theta levelHom)

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

namespace IsResolved

variable {Q : PointModels k R}

/-- The map to the algebra of a point is onto. -/
theorem surjective_aug (hQ : Q.IsResolved) (w : ClassicalPoint k R) :
    Function.Surjective (Q.aug w).toAlgHom := fun b =>
  (hQ.surjective w 0 b (CommDGAlgCat.mem_degreeZeroDeg_zero _)).imp fun _ h => h.2

/-- The cycles killed by the map to the algebra of a point bound in its kernel. -/
theorem exists_aug_primitive (hQ : Q.IsResolved) (w : ClassicalPoint k R)
    (a : (Q.alg.obj w).1.obj.carrier) (ha : (Q.aug w).toAlgHom a = 0)
    (hda : (Q.alg.obj w).1.obj.d a = 0) :
    ∃ c, (Q.aug w).toAlgHom c = 0 ∧ (Q.alg.obj w).1.obj.d c = a :=
  CommDGAlgCat.exists_kernel_primitive
    (ObjectProperty.homMk (Q.aug w) : (Q.alg.obj w).1 ⟶ CommDGAlgCat.ofAlgebra k w.alg)
    (fun m b hb h hd => hQ.acyclic_kernel w (m + 1) b (by rwa [add_sub_cancel_right]) h hd)
    a ha hda

end IsResolved

variable (Q : PointModels k R) (z : ClassicalPoint k R)

/-- The projection from the model of the point. -/
abbrev pointProj : (Q.alg.obj z).1 ⟶ CommDGAlgCat.ofAlgebra k z.alg :=
  ObjectProperty.homMk (Q.aug z)

/-- The projection from the model of the thickening of order `m`. -/
abbrev stageProj (m : ℕ) :
    ((z.towerDiagram ⋙ Q.alg).obj (towerStage (m + 1))).1 ⟶
      CommDGAlgCat.ofAlgebra k (z.thickening m).alg :=
  ObjectProperty.homMk (Q.aug (z.thickening m))

/-- The projection of a thickening is compatible with that of the point. -/
theorem towerStructureMap_stageProj (m : ℕ) :
    (Q.towerStructureMap z).app (towerStage (m + 1)) ≫ Q.stageProj z m =
      Q.pointProj z ≫ z.thickeningInclHom m :=
  ObjectProperty.hom_ext _ (Q.aug_natural (z.toThickening m))

/-- The structure map at the point followed by the projection is the projection. -/
theorem towerStructureMap_star_pointProj :
    (Q.towerStructureMap z).app WithInitial.star ≫ Q.pointProj z = Q.pointProj z :=
  (congrArg (· ≫ Q.pointProj z) (Q.towerStructureMap_star z)).trans (Category.id_comp _)

variable (σ : Type u) (n : ℤ) (M : SemifreeModule (Q.alg.obj z).1.obj)

theorem differential_exponentModule (l : (Q.exponentModule z σ n).basis) :
    (Q.exponentModule z σ n).differential l = 0 :=
  rfl

/-- The values of the shifted module over the algebra of the point. -/
abbrev pointValues : SSet.{u + 1} :=
  SSet.uliftFunctor.{u + 1, u}.obj
    (valueSpace ((M.shift (-n)).baseChange (Q.pointProj z).hom) ⋙ forget AddCommGrpCat.{u})

/-- The values over the algebra of the point form a Kan complex. -/
theorem kanComplex_pointValues : SSet.KanComplex (Q.pointValues z n M) :=
  (SSet.Ulift.kanComplex_iff _).2 DGModule.kanComplex_mapSpace

/-- Powers of the values over the algebra of the point are Kan complexes. -/
theorem kanComplex_pi_pointValues (J : Type) :
    SSet.KanComplex (∏ᶜ fun _ : J => Q.pointValues z n M) :=
  have := Q.kanComplex_pointValues z n M
  InfinityCat.TowerSections.kanComplex_pi J

variable [Finite σ] [Algebra (MvPolynomial σ k) R] [IsScalarTower k (MvPolynomial σ k) R]
  [Algebra.FormallyEtale (MvPolynomial σ k) R]

/-- A coefficient of the value of a map out of the shifted unit over a thickening. -/
abbrev stageTheta (m : ℕ) (p : ExponentIndex σ m) :
    mapSpace (StrictModels.moduleAt (Q.towerStructureMap z) (Q.shiftedUnitModule z n)
        (towerStage (m + 1)))
      (StrictModels.moduleAt (Q.towerStructureMap z) M (towerStage (m + 1))) ⟶
      valueSpace ((M.shift (-n)).baseChange (Q.pointProj z).hom) :=
  StrictModels.shiftUnitValue ((Q.towerStructureMap z).app (towerStage (m + 1))) n M ≫
    theta (M.shift (-n)) (Q.stageProj z m) (Q.towerStructureMap_stageProj z m)
      (z.thickeningBasis σ m) p

/-- The coefficients at the exponents of one degree. -/
def towerTheta (i : ℕ) :
    (StrictModels.valueDiagram (Q.towerStructureMap z) (Q.shiftedUnitModule z n) M).obj
        (towerStage (i + 1)) ⟶
      ∏ᶜ fun _ : Fin (exponentCount σ i) => Q.pointValues z n M :=
  Pi.lift fun l => SSet.uliftFunctor.{u + 1, u}.map
    (Functor.whiskerRight (Q.stageTheta z σ n M i ⟨Fin.last i, l⟩) (forget AddCommGrpCat.{u}))

/-- A transition of the tower. -/
abbrev valueTransition {i m : ℕ} (h : i ≤ m) :
    (towerStage m : ClassicalPoint.TowerIndex.{u}) ⟶ towerStage i :=
  WithInitial.incl.map (AsSmall.up.map (homOfLE h).op)

/-- A transition followed by a coefficient is a coefficient. -/
theorem valueDiagram_map_stageTheta {i m : ℕ} (h : i + 1 ≤ m + 1)
    (l : Fin (exponentCount σ i)) :
    (StrictModels.valueDiagram (Q.towerStructureMap z) (Q.shiftedUnitModule z n) M).map
          (valueTransition h) ≫
        SSet.uliftFunctor.{u + 1, u}.map (Functor.whiskerRight
          (Q.stageTheta z σ n M i ⟨Fin.last i, l⟩) (forget AddCommGrpCat.{u})) =
      SSet.uliftFunctor.{u + 1, u}.map (Functor.whiskerRight
        (Q.stageTheta z σ n M m ⟨Fin.castLE h (Fin.last i), l⟩) (forget AddCommGrpCat.{u})) := by
  have hle : i ≤ m := Nat.le_of_succ_le_succ h
  let g : z.towerObj m ⟶ z.towerObj i := z.lowerOrder hle
  let χ₀ := ((z.towerDiagram ⋙ Q.alg).map (valueTransition h)).hom
  have h₀ := StrictModels.app_comp_map (Q.towerStructureMap z) (valueTransition h)
  have e₁ := StrictModels.pushMapSpace_shiftUnitValue (M := M) n χ₀ h₀
  let χ : CommDGAlgCat.ofAlgebra k (z.thickening m).alg ⟶
      CommDGAlgCat.ofAlgebra k (z.thickening i).alg :=
    ObjectProperty.homMk (DGModule.degreeZeroHom g.right.right.toAlgHom)
  have hχ : z.thickeningInclHom m ≫ χ = z.thickeningInclHom i :=
    ObjectProperty.hom_ext _ ((DGModule.degreeZeroHom_comp _ _).symm.trans
      (congrArg DGModule.degreeZeroHom (congrArg ClassicalPoint.Hom.toAlgHom
        (StructuredArrow.w g))))
  have e₂ := DGModule.valueChange_theta (M.shift (-n)) (Q.stageProj z m)
    (Q.towerStructureMap_stageProj z m) (z.thickeningBasis σ m) (z.thickeningBasis σ i) χ
    (fun p => ⟨Fin.castLE (Nat.succ_le_succ hle) p.1, p.2⟩)
    (fun p x => z.thickeningBasis_coeff_map hle g p x)
    (Q.stageProj z i) (Q.towerStructureMap_stageProj z i) χ₀ h₀ hχ
    (ObjectProperty.hom_ext _ (Q.aug_natural g.right.right)) ⟨Fin.last i, l⟩
  refine ((SSet.uliftFunctor.{u + 1, u}).map_comp _ _).symm.trans ?_
  refine congrArg (SSet.uliftFunctor.{u + 1, u}).map
    ((Functor.whiskerRight_comp _ _ _).symm.trans ?_)
  refine congrArg (fun F => Functor.whiskerRight F (forget AddCommGrpCat.{u})) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (StrictModels.shiftUnitValue _ n M ≫ ·) e₂)

variable [Algebra ℚ k] (hQ : Q.IsResolved)

include hQ in
/-- **Over a stage the coefficients identify the maps with a finite power.** -/
theorem isWeakEquivalence_pi_towerTheta (m : ℕ) :
    HigherCat.IsWeakEquivalence (Pi.lift fun i : Fin (m + 1) =>
      (StrictModels.valueDiagram (Q.towerStructureMap z) (Q.shiftedUnitModule z n) M).map
          (valueTransition (i.2 : i.1 + 1 ≤ m + 1)) ≫ Q.towerTheta z σ n M i) := by
  refine HigherCat.isWeakEquivalence_of_rlp_monomorphisms ?_
  rw [show (fun i : Fin (m + 1) =>
      (StrictModels.valueDiagram (Q.towerStructureMap z) (Q.shiftedUnitModule z n) M).map
          (valueTransition (i.2 : i.1 + 1 ≤ m + 1)) ≫ Q.towerTheta z σ n M i) =
      fun i : Fin (m + 1) => Pi.lift fun l : Fin (exponentCount σ i) =>
        SSet.uliftFunctor.{u + 1, u}.map (Functor.whiskerRight
          (Q.stageTheta z σ n M m ⟨i, l⟩) (forget AddCommGrpCat.{u})) from
    funext fun i => Pi.hom_ext _ _ fun l => by
      rw [Category.assoc, towerTheta]
      refine Eq.trans ?_ (Pi.lift_π (f := fun _ => Q.pointValues z n M)
        (fun l => SSet.uliftFunctor.{u + 1, u}.map (Functor.whiskerRight
          (Q.stageTheta z σ n M m ⟨i, l⟩) (forget AddCommGrpCat.{u}))) l).symm
      exact (congrArg (_ ≫ ·) (Pi.lift_π _ l)).trans
        (valueDiagram_map_stageTheta Q z σ n M (i.2 : i.1 + 1 ≤ m + 1) l)]
  refine SSet.rlp_pi_lift_sigma (fun p : ExponentIndex σ m => SSet.uliftFunctor.{u + 1, u}.map
    (Functor.whiskerRight (Q.stageTheta z σ n M m p) (forget AddCommGrpCat.{u})))
    (SSet.Ulift.rlp_pi_lift_map _ ?_)
  let F := Functor.whiskerRight
    (StrictModels.shiftUnitValue ((Q.towerStructureMap z).app (towerStage (m + 1))) n M)
    (forget AddCommGrpCat.{u})
  have : ∀ d, IsIso (F.app d) := fun d =>
    (isIso_iff_bijective _).2 (StrictModels.bijective_shiftUnitValue _ n d)
  have := NatIso.isIso_of_isIso_app F
  rw [show (Pi.lift fun p => Functor.whiskerRight (Q.stageTheta z σ n M m p)
      (forget AddCommGrpCat.{u})) = F ≫ Pi.lift fun p => valueSet (theta (M.shift (-n))
        (Q.stageProj z m) (Q.towerStructureMap_stageProj z m) (z.thickeningBasis σ m) p) from
    Pi.hom_ext _ _ fun p => by
      rw [Pi.lift_π, Category.assoc, Pi.lift_π]
      rfl]
  exact MorphismProperty.comp_mem _ _ _ (fun _ _ _ _ => inferInstance)
    (DGModule.rlp_pi_theta (M.shift (-n)) (Q.stageProj z m) (Q.towerStructureMap_stageProj z m)
      (z.thickeningBasis σ m) (hQ.surjective_aug _) (hQ.exists_aug_primitive _))

/-- The value at an exponent of a map out of the free module, over the algebra of the point. -/
def freeValue (p : Σ i : ℕ, Fin (exponentCount σ i)) :
    mapSpace (StrictModels.moduleAt (Q.towerStructureMap z) (Q.exponentModule z σ n)
        WithInitial.star)
      (StrictModels.moduleAt (Q.towerStructureMap z) M WithInitial.star) ⟶
      valueSpace ((M.shift (-n)).baseChange (Q.pointProj z).hom) :=
  StrictModels.shiftValue ((Q.towerStructureMap z).app WithInitial.star) n M
      (Q.differential_exponentModule z σ n) (exponentEquiv σ p) rfl ≫
    DGModule.valueChange (M.shift (-n)) (f := (Q.towerStructureMap z).app WithInitial.star)
      (Q.pointProj z) (Q.towerStructureMap_star_pointProj z)

omit [Algebra (MvPolynomial σ k) R] [IsScalarTower k (MvPolynomial σ k) R]
    [Algebra.FormallyEtale (MvPolynomial σ k) R] in
include hQ in
/-- The values at all exponents together are a trivial fibration. -/
theorem rlp_pi_freeValue :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (Pi.lift fun p => Functor.whiskerRight (Q.freeValue z σ n M p)
        (forget AddCommGrpCat.{u})) := by
  let F (p : Σ i : ℕ, Fin (exponentCount σ i)) := Functor.whiskerRight
    (StrictModels.shiftValue ((Q.towerStructureMap z).app WithInitial.star) n M
      (Q.differential_exponentModule z σ n) (exponentEquiv σ p) rfl)
    (forget AddCommGrpCat.{u})
  let G (_ : Σ i : ℕ, Fin (exponentCount σ i)) := valueSet
    (DGModule.valueChange (M.shift (-n)) (f := (Q.towerStructureMap z).app WithInitial.star)
      (Q.pointProj z) (Q.towerStructureMap_star_pointProj z))
  rw [show (Pi.lift fun p => Functor.whiskerRight (Q.freeValue z σ n M p)
      (forget AddCommGrpCat.{u})) = Pi.lift F ≫ Limits.Pi.map G from
    Pi.hom_ext _ _ fun p => by
      rw [Pi.lift_π, Category.assoc, Pi.map_π, ← Category.assoc, Pi.lift_π]
      rfl]
  refine MorphismProperty.comp_mem _ _ _ (SSet.rlp_pi_lift_of_bijective F fun d => ?_)
    fun _ _ j hj => ?_
  · have h := StrictModels.bijective_shiftValue
      ((Q.towerStructureMap z).app WithInitial.star) n (M := M)
      (Q.differential_exponentModule z σ n) (fun _ => rfl) d
    exact ((Equiv.arrowCongr (exponentEquiv σ).symm (Equiv.refl _)).bijective).comp h
  · have : ∀ p, HasLiftingProperty j (G p) := fun _ =>
      DGModule.rlp_valueChange (hQ.surjective_aug z) (hQ.exists_aug_primitive z) (M.shift (-n))
        (Q.towerStructureMap_star_pointProj z) j hj
    exact @instHasLiftingPropertyMap _ _ _ _ _ _ _ G _ _ j this

variable (a : ∀ m, BoundedExponent σ m → (Q.alg.obj (z.thickening m)).1.obj.carrier)
  (ha₀ : ∀ m d, a m d ∈ (Q.alg.obj (z.thickening m)).1.obj.deg 0)
  (hda : ∀ m d, (Q.alg.obj (z.thickening m)).1.obj.d (a m d) = 0)
  (ha : ∀ m d, (Q.aug (z.thickening m)).toAlgHom (a m d) = z.thickeningMonomial σ m d.1)
  (g₀ : ∀ m, (StrictModels.moduleAt (Q.towerStructureMap z) (Q.shiftedUnitModule z n)
      (towerStage (m + 1))).toDGModule ⟶
    (StrictModels.moduleAt (Q.towerStructureMap z) (Q.exponentModule z σ n)
      (towerStage (m + 1))).toDGModule)
  (hg₀ : ∀ m, (g₀ m).toLinearMap ((StrictModels.moduleAt (Q.towerStructureMap z)
      (Q.shiftedUnitModule z n) (towerStage (m + 1))).gen PUnit.unit).val =
    ∑ d : BoundedExponent σ m, Finsupp.single d.1 (a m d))

omit [Algebra ℚ k] in
include ha₀ hda ha hg₀ in
/-- **The combination followed by a coefficient is the value at the exponent.** -/
theorem stageTheta_combination (i : ℕ) (l : Fin (exponentCount σ i)) {d : SimplexCategoryᵒᵖ}
    (x : DGModule.LevelHom
      (StrictModels.moduleAt (Q.towerStructureMap z) (Q.exponentModule z σ n) WithInitial.star)
      (StrictModels.moduleAt (Q.towerStructureMap z) M WithInitial.star) d) :
    (Q.stageTheta z σ n M i ⟨Fin.last i, l⟩).app d
        (levelHom (g₀ i) d ≫ StrictModels.pushLevelHom
          ((z.towerDiagram ⋙ Q.alg).map (WithInitial.starInitial.to (towerStage (i + 1)))).hom
          (StrictModels.app_comp_map (Q.towerStructureMap z) _) x) =
      (Q.freeValue z σ n M ⟨i, l⟩).app d x := by
  let φ₀ := (Q.towerStructureMap z).app WithInitial.star
  let φ := (Q.towerStructureMap z).app (towerStage (i + 1))
  let χ₀ := ((z.towerDiagram ⋙ Q.alg).map (WithInitial.starInitial.to (towerStage (i + 1)))).hom
  have h₀ : φ₀ ≫ χ₀ = φ := StrictModels.app_comp_map (Q.towerStructureMap z) _
  have hX := Q.differential_exponentModule z σ n
  choose τ hτ using fun p : ExponentIndex σ i => DGModule.surjective_valuePush_of_eq_id
    (M.shift (-n)) (Q.towerStructureMap_star z) d
    ((StrictModels.shiftValue φ₀ n M hX p.exponent rfl).app d x)
  have hpush : ∀ p : ExponentIndex σ i,
      (StrictModels.shiftValue φ n M hX p.exponent rfl).app d
          (StrictModels.pushLevelHom χ₀ h₀ x) =
        (DGModule.valuePush (M.shift (-n)) φ).app d (τ p) := fun p =>
    (congrArg (fun F => F.app d x) (StrictModels.pushMapSpace_shiftValue (M := M) n hX
      p.exponent rfl χ₀ h₀)).trans ((congrArg (fun v =>
        (DGModule.valueChange (M.shift (-n)) χ₀ h₀).app d v) (hτ p).symm).trans
          (congrArg (fun F => F.app d (τ p))
            (DGModule.valuePush_valueChange (M.shift (-n)) χ₀ h₀)))
  have hsum := StrictModels.shiftValue_levelHom_comp (M := M) φ n hX
    (X' := Q.shiftedUnitModule z n) (StrictModels.differential_unit_shift n) PUnit.unit
    (zero_add n) (g₀ i) (fun p : ExponentIndex σ i => p.exponent) (fun _ => rfl)
    (fun p => a i (boundedExponentEquiv σ i p)) (fun p => ha₀ i _) (fun p => hda i _)
    ((hg₀ i).trans (Equiv.sum_comp (boundedExponentEquiv σ i)
      fun b => Finsupp.single b.1 (a i b)).symm)
    (StrictModels.pushLevelHom χ₀ h₀ x)
  refine (congrArg (fun v => (theta (M.shift (-n)) (Q.stageProj z i)
      (Q.towerStructureMap_stageProj z i) (z.thickeningBasis σ i) ⟨Fin.last i, l⟩).app d v)
    (hsum.trans (Finset.sum_congr rfl fun p _ => congrArg _ (hpush p)))).trans ?_
  refine (DGModule.theta_sum_scalar_push (M.shift (-n)) (Q.stageProj z i)
    (Q.towerStructureMap_stageProj z i) (z.thickeningBasis σ i)
    (fun p => a i (boundedExponentEquiv σ i p)) (fun p => ha₀ i _) (fun p => hda i _)
    (fun _ => 1) (fun _ => CommDGAlgCat.mem_degreeZeroDeg_zero _) (fun _ => rfl)
    (fun p => (ha i _).trans ?_) τ ⟨Fin.last i, l⟩).trans ?_
  · rw [map_one, one_mul]
    exact (z.monomialBasis_apply i p).symm
  refine (DGModule.valueScalar_one _ _ _ _).trans ?_
  exact (congrArg (fun F => F.app d (τ ⟨Fin.last i, l⟩))
    (DGModule.valuePush_valueChange (M.shift (-n)) (Q.pointProj z)
      (Q.towerStructureMap_star_pointProj z))).symm.trans
    (congrArg (fun v => (DGModule.valueChange (M.shift (-n)) (Q.pointProj z)
      (Q.towerStructureMap_star_pointProj z)).app d v) (hτ ⟨Fin.last i, l⟩))

include hQ ha₀ hda ha hg₀ in
/-- **After the combinations the coefficients identify the maps out of the free module at the
point with the power over all exponents.** -/
theorem isWeakEquivalence_pi_freeValues
    (c : ∀ m, (StrictModels.valueDiagram (Q.towerStructureMap z) (Q.exponentModule z σ n) M).obj
        (towerStage m) ⟶
      (StrictModels.valueDiagram (Q.towerStructureMap z) (Q.shiftedUnitModule z n) M).obj
        (towerStage m))
    (hc : ∀ m (d : SimplexCategoryᵒᵖ) (x : ((StrictModels.valueDiagram (Q.towerStructureMap z)
        (Q.exponentModule z σ n) M).obj (towerStage (m + 1))).obj d),
      (((c (m + 1)).app d x).down : DGModule.LevelHom
          (StrictModels.moduleAt (Q.towerStructureMap z) (Q.shiftedUnitModule z n)
            (towerStage (m + 1)))
          (StrictModels.moduleAt (Q.towerStructureMap z) M (towerStage (m + 1))) d) =
        levelHom (g₀ m) d ≫ (show DGModule.LevelHom
          (StrictModels.moduleAt (Q.towerStructureMap z) (Q.exponentModule z σ n)
            (towerStage (m + 1)))
          (StrictModels.moduleAt (Q.towerStructureMap z) M (towerStage (m + 1))) d from
            x.down)) :
    HigherCat.IsWeakEquivalence (Pi.lift fun i : ℕ =>
      (StrictModels.valueDiagram (Q.towerStructureMap z) (Q.exponentModule z σ n) M).map
          (WithInitial.starInitial.to (towerStage (i + 1))) ≫ c (i + 1) ≫
        Q.towerTheta z σ n M i) := by
  refine HigherCat.isWeakEquivalence_of_rlp_monomorphisms ?_
  have e : ∀ i : ℕ,
      (StrictModels.valueDiagram (Q.towerStructureMap z) (Q.exponentModule z σ n) M).map
          (WithInitial.starInitial.to (towerStage (i + 1))) ≫ c (i + 1) ≫
        Q.towerTheta z σ n M i =
      Pi.lift fun l : Fin (exponentCount σ i) => SSet.uliftFunctor.{u + 1, u}.map
        (Functor.whiskerRight (Q.freeValue z σ n M ⟨i, l⟩) (forget AddCommGrpCat.{u})) :=
    fun i => Pi.hom_ext _ _ fun l => by
      rw [Category.assoc, Category.assoc, towerTheta]
      refine Eq.trans ?_ (Pi.lift_π (f := fun _ => Q.pointValues z n M)
        (fun l => SSet.uliftFunctor.{u + 1, u}.map (Functor.whiskerRight
          (Q.freeValue z σ n M ⟨i, l⟩) (forget AddCommGrpCat.{u}))) l).symm
      refine (congrArg (fun t => _ ≫ _ ≫ t) (Pi.lift_π _ l)).trans ?_
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
      refine congrArg ULift.up ?_
      refine (congrArg (fun v => (Q.stageTheta z σ n M i ⟨Fin.last i, l⟩).app d v)
        (hc i d _)).trans ?_
      exact stageTheta_combination Q z σ n M a ha₀ hda ha g₀ hg₀ i l x.down
  rw [funext e]
  exact SSet.rlp_pi_lift_sigma (fun p => SSet.uliftFunctor.{u + 1, u}.map
    (Functor.whiskerRight (Q.freeValue z σ n M p) (forget AddCommGrpCat.{u})))
    (SSet.Ulift.rlp_pi_lift_map _ (rlp_pi_freeValue Q z σ n M hQ))

end SmoothCrystals.PointModels

end SatakeTheory.RankOne.DerivedGeometry

end
