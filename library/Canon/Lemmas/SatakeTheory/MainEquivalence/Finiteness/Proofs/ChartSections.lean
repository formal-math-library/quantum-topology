import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.FiniteShifts
import Canon.Bridge.Proofs.DerivedGeometry.SupportedCoherentQuasiSmooth
import Canon.Lemmas.DerivedGeometry.ProperPushforward.FiniteHomologyTransfer
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FunctionScalars
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.NoetherianImages
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.BoundedSheaves

/-!
# Functions on smooth charts of quasi-smooth stacks

The functions on the affine over a smooth point of a quasi-smooth stack are of finite type, and the
cohomology of its structure sheaf is finitely generated over them.

## Main results

* `SatakeTheory.finite_unitObject_hom_shift`: affine prestacks with coherent functions.
* `SatakeTheory.exists_functions_pointSlice`: smooth charts of quasi-smooth stacks.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne MonoidalCategory
  InfinityFoundations
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

open CoarseFunctor

/-- If an object corepresents a functor to modules, the maps from it are finitely generated where
the values are. -/
theorem finite_hom_of_bijective {A : Type*} [CommRing A] {C : Type*} [Category* C] [Preadditive C]
    (V : C ⥤ ModuleCat A) [V.Additive] {O K : C} {x₀ : V.obj O}
    (hx : ∀ K, Function.Bijective fun x : O ⟶ K => V.map x x₀) [Module.Finite A (V.obj K)] :
    Module.Finite (End O)ᵐᵒᵖ (O ⟶ K) := by
  classical
  obtain ⟨s, hs⟩ := Module.finite_def.1 (inferInstance : Module.Finite A (V.obj K))
  choose g hg using (hx K).2
  let T := Submodule.span (End O)ᵐᵒᵖ (SetLike.coe (s.image g))
  refine Module.finite_def.2 ⟨s.image g, eq_top_iff.2 fun f _ => ?_⟩
  suffices h : ∀ y : V.obj K, g y ∈ T from (hx K).1 (hg (V.map f x₀)) ▸ h _
  intro y
  induction (hs ▸ Submodule.mem_top : y ∈ Submodule.span A (SetLike.coe s)) using
    Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (Finset.mem_image_of_mem _ hy)
  | zero =>
    have h : g 0 = 0 := (hx K).1 ((hg 0).trans (by simp))
    exact h ▸ zero_mem _
  | add x y _ _ h h' =>
    have e : g (x + y) = g x + g y := (hx K).1 ((hg _).trans (by
      change x + y = V.map (g x + g y) x₀
      rw [V.map_add]
      exact congrArg₂ (· + ·) (hg x).symm (hg y).symm))
    exact e ▸ add_mem h h'
  | smul a y _ h =>
    obtain ⟨α, hα⟩ := (hx O).2 (a • x₀)
    have e : g (a • y) = (show (End O)ᵐᵒᵖ from .op α) • g y := (hx K).1 ((hg _).trans (by
      change a • y = V.map (α ≫ g y) x₀
      have h2 : V.map (g y) x₀ = y := hg y
      rw [V.map_comp, ConcreteCategory.comp_apply]
      refine Eq.trans ?_ (congrArg (V.map (g y)) hα).symm
      exact (congrArg (a • ·) h2.symm).trans (map_smul _ _ _).symm))
    exact e ▸ Submodule.smul_mem _ _ h

/-- A ring with a bijective map to a commutative algebra that keeps scalars. -/
theorem exists_surjective_algHom_op {k E B : Type*} [Field k] [Ring E] [Algebra k E] [CommRing B]
    [Algebra k B] {f : E →+* B} (hf : Function.Bijective f)
    (h : ∀ r : k, f (r • 1) = algebraMap k B r) :
    ∃ β : B →ₐ[k] Eᵐᵒᵖ, Function.Surjective β := by
  let e : B ≃ₐ[k] E := (AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective f hf) fun r =>
    (congrArg f (Algebra.algebraMap_eq_smul_one r)).trans (h r)).symm
  exact ⟨e.toAlgHom.toOpposite fun a b => (Commute.all a b).map e, fun a =>
    ⟨e.symm a.unop, MulOpposite.unop_injective (e.apply_symm_apply a.unop)⟩⟩

variable {k : Type u} [Field k] [CharZero k] {U : Prestack k}
  {c : (dgPoints U : SSet.{u + 1}) _⦋0⦌}

/-- **The cohomology of the structure sheaf** of an affine prestack with coherent functions is
finitely generated. -/
theorem finite_unitObject_hom_shift (hc : IsStronglyInitial c)
    [IsNoetherianRing (algebraOf ((dgPoints.algebra U).app _ c)).1.zeroHomology]
    (hcoh : (DGModule.self (algebraOf ((dgPoints.algebra U).app _ c)).1.obj).IsCoherent) (m : ℤ) :
    Module.Finite (End (unitObject U))ᵐᵒᵖ (unitObject U ⟶ (unitObject U)⟦m⟧) := by
  let R := algebraOf ((dgPoints.algebra U).app _ c)
  have hR : (dgPoints.algebra U).app _ c = algebraVertex R := (algebraVertex_algebraOf _).symm
  have hC := isStableCategory_qcoh U
  obtain ⟨x₀, hx⟩ := exists_bijective_valueHomology hc hR
  let V : StableHomotopy hC ⥤ ModuleCat.{u} R.1.zeroHomology := valueHomology hR
  have hV : (V ⋙ forget₂ _ AddCommGrpCat).IsHomological := by
    let _ := suspensionHasShift hC
    let _ := hoPreadditive hC
    have := hC.quasicategory
    have := hasZeroObject_hoFunctor hC.exists_zero
    have := fun n => additive_shiftFunctor_hoFunctor hC n
    let _ := cofiberPretriangulated hC (suspensionShiftIso hC)
    exact isHomological_valueHomology hR (suspensionShiftIso hC) hC fun _ => Iff.rfl
  have : V.Additive := Functor.additive_of_comp_faithful V (forget₂ _ AddCommGrpCat)
  have hfin : Module.Finite R.1.zeroHomology (V.obj ((unitObject U)⟦m⟧)) := by
    have hO : moduleOf R ((pointValue hR).app _ (structureSheaf U)) =
        SemifreeModule.unit R.1.obj := by
      have h := (ofVertex_qcohSingle hR (structureSheaf U)).symm.trans (ofVertex_structureSheaf hR)
      exact eq_of_heq (SemifreePair.mk.inj h).2
    have h₀ : (moduleOf R ((pointValue hR).app _
        ((unitObject U)⟦m⟧).as.as)).toDGModule.HasFiniteHomology 0 := by
      let _ := suspensionHasShift hC
      refine (hasFiniteHomology_pointValue_shift_iff (suspensionShiftIso hC) hR m
        (hoObj (structureSheaf U)) 0).2 ?_
      refine (congrArg (fun M : SemifreeModule R.1.obj => M.toDGModule.HasFiniteHomology _)
        hO).mpr ((hasFiniteHomology_unit_iff _).2 (hcoh.2 _))
    have := (DGModule.hasFiniteHomology_iff_finite 0).1 h₀
    exact Module.Finite.equiv (valueHomologyObjIso hR ((unitObject U)⟦m⟧).as.as).symm.toLinearEquiv
  exact finite_hom_of_bijective V (x₀ := x₀) hx

/-- **The functions** on an affine prestack of finite type. -/
theorem exists_functions (hc : IsStronglyInitial c)
    [hft : Algebra.FiniteType k (algebraOf ((dgPoints.algebra U).app _ c)).1.zeroHomology] :
    ∃ (B : CommAlgCat.{u} k) (β : B →ₐ[k] (End (unitObject U))ᵐᵒᵖ),
      Algebra.FiniteType k B ∧ Function.Surjective β := by
  obtain ⟨β, hβ⟩ := exists_surjective_algHom_op (bijective_functionValue (unitObject U) hc)
    (functionValue_smul_one c)
  have hB : (sheafValue (unitObject U) c).ring =
      CommAlgCat.of k (algebraOf ((dgPoints.algebra U).app _ c)).1.zeroHomology :=
    congrArg (fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} => CommAlgCat.of k R.1.zeroHomology)
      (alg_sheafPair (unitObject U).as.as c)
  exact ⟨_, β, (congrArg (fun B : CommAlgCat.{u} k => Algebra.FiniteType k B) hB).mpr hft, hβ⟩

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

attribute [local instance] preadditiveColours hasShiftColours linearColours

/-- **The functions on a smooth chart** of a quasi-smooth stack are of finite type, and the
cohomology of the structure sheaf is finitely generated over them. -/
theorem exists_functions_pointSlice {Y : Prestack k} (hY : IsQuasiSmoothStack Y)
    {y : Y.points _⦋0⦌} (hy : IsSmoothPoint Y y) :
    ∃ (B : CommAlgCat.{u} k) (β : B →ₐ[k] (End (𝟙_ (ColoursQCoh hm (pointSlice Y y))))ᵐᵒᵖ),
      Algebra.FiniteType k B ∧ Function.Surjective β ∧ ∀ m : ℤ,
        Module.Finite (End (𝟙_ (ColoursQCoh hm (pointSlice Y y))))ᵐᵒᵖ
          (𝟙_ (ColoursQCoh hm (pointSlice Y y)) ⟶ (𝟙_ (ColoursQCoh hm (pointSlice Y y)))⟦m⟧) := by
  obtain ⟨c, hc, hcy⟩ := exists_dgPoint_smoothSlice hy
  let w : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌ := ⟨_, mem_smoothPoints_of_isSmoothPoint hcy⟩
  have hft := finiteType_zeroHomology_smoothPoints hY.2.1 w
  obtain ⟨hno, hcoh⟩ := noetherian_isCoherent_smoothPoints hY w
  obtain ⟨B, β, hB, hβ⟩ := exists_functions hc (hft := hft)
  let E := toColours hm (pointSlice Y y)
  let : E.CommShift ℤ := (chosenColours hm _).commShift
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso hm (pointSlice Y y)
  refine ⟨B, (mapEndAlg k E e).comp β, hB,
    (RingHomSurjective.is_surjective (σ := mapEndIso E e)).comp hβ, fun m => ?_⟩
  have : IsNoetherianRing
      (algebraOf ((dgPoints.algebra (pointSlice Y y)).app _ c)).1.zeroHomology := hno
  have := finite_unitObject_hom_shift hc hcoh m
  exact finite_hom_of_full E e ((E.commShiftIso m).app _ ≪≫ (shiftFunctor _ m).mapIso e)

end SatakeTheory

end
