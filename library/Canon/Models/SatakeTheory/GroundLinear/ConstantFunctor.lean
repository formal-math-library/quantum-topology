import Canon.Lemmas.InfinityCat.TensorUnitTransport
import Canon.Lemmas.InfinityCat.UnitObjectVertex
import Canon.Models.SatakeTheory.SemilinearFunctor

/-!
# Constant functors are not linear

Under a linear functor that is constant at a unit object the scalars would act on this object as
they act on the unit complex, and also trivially.

## Main results

* `SatakeTheory.not_isGroundLinear_const`
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Prestack Simplicial SSet
  MonoidalCategory CartesianMonoidalCategory

namespace SatakeTheory

/-- **The pointwise tensor product with a unit object** changes nothing. -/
theorem areNaturallyEquivalent_of_isPointwiseTensorOf_unit {K E : SSet.{u}} {q : E ⟶ NFin.{u}}
    (hq : IsSymmetricMonoidal q) {a : Fin 2 → (K ⟶ (underlying q : SSet.{u}))} {x : K ⟶ E}
    {r : Fin 2 → (K ⊗ Δ[1] ⟶ E)} {b : K ⟶ (underlying q : SSet.{u})} {t : K ⊗ Δ[1] ⟶ E}
    (h : IsPointwiseTensorOf q a x r b t) {z : (underlying q : SSet.{u}) _⦋0⦌}
    (hz : IsUnitVertex q z.1) (ha : AreNaturallyEquivalent (a 1) (SSet.const z)) :
    AreNaturallyEquivalent b (a 0) := by
  have hp := hq.isCoCartesianFibration
  have := hp.1
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨y, rfl, hy⟩ := exists_isTransport_of_isTupleOf h.1
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (NFin.fold.{u} 2)
  choose G hG using fun i => IsAssociatedFunctor.exists_of_isCoCartesianFibration hp
    (NFin.rho.{u} 2 i)
  have key : ∀ {f : SSet.Edge (NFin.pt.{u} 2) (NFin.pt.{u} 1)}
      {H : (fibre q (NFin.pt 2) : SSet.{u}) ⟶ fibre q (NFin.pt 1)} (_ : IsAssociatedFunctor q f H)
      {c : K ⟶ (underlying q : SSet.{u})} {s : K ⊗ Δ[1] ⟶ E} (_ : IsTransport q f y c s),
      AreNaturallyEquivalent (y ≫ H) c := fun {f H} hH {c s} hs => by
    obtain ⟨t, ht, t₀, t₁⟩ := hH
    refine IsTransport.areNaturallyEquivalent hp (h := y ▷ Δ[1] ≫ t)
      ⟨isCoCartesianTransformation_comp_left ht y, ?_, ?_⟩ hs
    · rw [ι₀_comp_assoc, t₀]
    · rw [ι₁_comp_assoc, t₁, Category.assoc]
  exact (key hF ⟨h.2.2, h.2.1.ι₀_eq, h.2.1.ι₁_eq⟩).symm.trans
    (hq.areNaturallyEquivalent_fold_unit hF (hG 0) (hG 1) hz (key (hG 0) (hy 0))
      ((key (hG 1) (hy 1)).trans ha))

namespace ActionTuple

attribute [local instance] uliftCategory

/-- The scalars on a semifree complex. -/
noncomputable def semifreeScalars {k : Type u} [CommRing k]
    (P : SemifreeModuleCat (groundAlgebra k).obj) : k →* End P where
  toFun c := InducedCategory.homMk (groundScale P.toDGModule c)
  map_one' := InducedCategory.hom_ext (groundScale_one _)
  map_mul' _ _ := InducedCategory.hom_ext (groundScale_mul _ _ _)

/-- The scalars on the unit complex, as a tuple with one position. -/
theorem orbit_semifreeScalars (k : Type u) [CommRing k] :
    orbit (semifreeScalars (unitComplex k)) ⋙ semifreeSingle (groundAlgebra k) =
      orbit (unitScalars (k := k)) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq
    (Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl))

/-- The unit complex has homology in degree zero. -/
theorem exists_unitComplex_class_ne_zero (k : Type u) [Field k] :
    ∃ z : (semifreeHomology (groundSemifree k)).obj (unitComplex k), z ≠ 0 := by
  let g := (unitComplex k).gen PUnit.unit
  refine ⟨QuotientAddGroup.mk ⟨g.val, g.mem, (unitComplex k).d_gen PUnit.unit⟩, fun h => ?_⟩
  obtain ⟨y, -, hy⟩ := (DGModule.mk_eq_zero_iff _).1 h
  exact one_ne_zero (coefficient_gen.symm.trans
    ((congrArg coefficient hy.symm).trans (coefficient_d y)))

end ActionTuple

open ActionTuple in
attribute [local instance] uliftCategory in
/-- **Constant functors are not linear.**  For every algebra, the functor that is constant at a unit
object of the sheaves on the point is not linear. -/
theorem not_isGroundLinear_const {k : Type u} [Field k] [CharZero k] {A : Type u} [Ring A]
    [Algebra k A] {h : IsSymmetricMonoidal (qcohProj (point k))}
    {x : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌}
    (hx : SymmetricMonoidalInfinityCategory.IsUnitObject ⟨_, qcohProj (point k), h⟩ x) :
    ¬ IsGroundLinear (SSet.const x : derivedInfinityCategory (ModuleCat.{u} A) ⟶ _) := fun hE => by
  obtain ⟨M, -⟩ := exists_faithful_cycle A
  obtain ⟨V, -, hV, -⟩ := id hE
  obtain ⟨a, y, r, b, t, hT, h₀, h₁, hb⟩ := exists_orbits hE M hV
  have hp := h.isCoCartesianFibration
  have := hp.1
  have : Quasicategory (QCoh (point k) : SSet.{u + 1}) := inferInstance
  have hm := DerivedGeometry.DeRhamLine.isCoCartesianFibration_modProj (k := k)
    (algebraVertex (groundSemifree k))
  have : InnerFibration (modProj ((dgPoints.algebra (point k)).app _ (groundPoint k))) := hm.1
  have h₂ : AreNaturallyEquivalentOver (qcohProj (point k)) (SSet.const x ≫ (QCoh (point k)).ι)
      (nerveMap (orbit (unitScalars (k := k))) ≫ V ≫ pullback (toPoint (point k))) :=
    CatTransfer.areNaturallyEquivalentOver_trans hp (hb.symm.trans
      (areNaturallyEquivalent_of_isPointwiseTensorOf_unit h hT hx.isUnitVertex h₁)).comp_fibre_ι h₀
  rw [show toPoint (point k) = 𝟙 _ from by ext1; ext1; rfl, pullback_id, Category.comp_id] at h₂
  have h₃ := CatTransfer.areNaturallyEquivalentOver_comp_right
    (evaluation (point k) (groundPoint k)) (evaluation_proj _ _) h₂
  rw [Category.assoc] at h₃
  have h₄ := CatTransfer.areNaturallyEquivalentOver_trans hm h₃
    (CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap (orbit (unitScalars (k := k)))) hV)
  rw [← orbit_semifreeScalars] at h₄
  let ev : (QCoh (point k) : SSet.{u + 1}) ⟶ moduleCategory (groundSemifree k) :=
    underlyingEvaluation (point k) (groundPoint k)
  have h₅ : AreNaturallyEquivalent (SSet.const x ≫ ev)
      (nerveMap (orbit (semifreeScalars (unitComplex k))) ≫ semifreeModule (groundSemifree k)) :=
    areNaturallyEquivalent_of_fibre_ι h₄
  have h₆ := h₅.comp_right (moduleHomology (groundSemifree k))
  rw [Category.assoc, Category.assoc, semifreeModule_moduleHomology, const_comp,
    ← nerveEquiv.symm_apply_apply ((ev ≫ moduleHomology (groundSemifree k)).app _ x),
    ← nerveMap_const] at h₆
  obtain ⟨θ⟩ := nonempty_iso_of_areNaturallyEquivalent_nerveMap
    (A' := orbit (semifreeScalars (unitComplex k)) ⋙ semifreeHomology (groundSemifree k)) h₆
  obtain ⟨z, hz⟩ := exists_unitComplex_class_ne_zero k
  let s : ULift.{u + 1} (SingleObj k) := ⟨SingleObj.star k⟩
  have h₇ : (semifreeHomology (groundSemifree k)).map (semifreeScalars (unitComplex k) 0) = 𝟙 _ :=
    (cancel_epi (θ.hom.app s)).1 ((θ.hom.naturality (X := s) (Y := s) (0 : k)).symm.trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  refine hz ((ConcreteCategory.congr_hom h₇ z).symm.trans
    ((semifreeHomology_groundScale (unitComplex k) 0 z).trans ?_))
  rw [map_zero, zero_smul]

end SatakeTheory
