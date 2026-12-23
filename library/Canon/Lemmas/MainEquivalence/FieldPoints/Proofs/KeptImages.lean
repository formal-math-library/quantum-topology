import Canon.Lemmas.MainEquivalence.FieldPoints.FiniteMaps
import Canon.Lemmas.MainEquivalence.FieldPoints.KeptMaps
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.DiagramImages
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.PointCoproducts

/-!
# Maps from a compact sheaf to the points over fields

Let `e` be an exact functor on the quasi-coherent sheaves of a prestack with a right adjoint `c`,
and `X` a compact sheaf such that the maps from `X` to `c (e N)` are those to `N`, naturally in `N`.
At a point over a field the maps from `X` to the direct image of the field form a vector space of
finite dimension, so `e` is bijective on them.

## Main results

* `SatakeTheory.MainEquivalence.noetherianMapsTo_freeModule`: the maps from a compact module to the
  shifts of an algebra with noetherian homology in degree zero alone.
* `SatakeTheory.IsResolvedLift.pointImages_le_of_keepsMapsFrom`: the points over fields.
-/

universe v u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat Pretriangulated

open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory

open DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- **The maps from a compact module** to the shifts of an algebra with noetherian homology in
degree zero alone form noetherian modules. -/
theorem noetherianMapsTo_freeModule [IsNoetherianRing (zeroHomology R.1)]
    (hR : ∀ n : ℤ, n ≠ 0 → ∀ f : (freeModule R)⟦n⟧ ⟶ freeModule R, f = 0) :
    factorsFiniteSums.{u} (StableHomotopy (isStableCategory_moduleCategory R)) ≤
      noetherianMapsTo (zeroHomology R.1) (freeModule R) := by
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_moduleCategory R)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
      (fun K hK p => moduleCategory_exists_isColimitCocone R K hK p)
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_moduleCategory R)) := by
    obtain ⟨_, hp⟩ := exists_isPresentable_moduleCategory R
    exact locallySmall_hoFunctor hp.2.1
  refine noetherianMapsTo_of_factorsFiniteSums ?_ (fun X hX => isZero_of_forall_hom_eq_zero hX)
    fun n => ?_
  · let := hoPreadditive (isStableCategory_moduleCategory R)
    have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
      inferInstanceAs (HasBinaryBiproducts (StableHomotopy (isStableCategory_moduleCategory R)))
    obtain ⟨i⟩ := nonempty_shift_freeModule_iso R 0
    exact (factorsFiniteSums.{u} (StableHomotopy (isStableCategory_moduleCategory R))).prop_of_iso
      (i.symm ≪≫ (shiftFunctorZero _ ℤ).app _) (factorsFiniteSums_shift_unit R 0)
  · by_cases hn : n = 0
    · subst hn
      let j : (freeModule R)⟦(0 : ℤ)⟧ ≅ freeModule R := (shiftFunctorZero _ ℤ).app _
      refine isNoetherian_of_surjective (LinearMap.toSpanSingleton (zeroHomology R.1) _ j.inv)
        (LinearMap.range_eq_top.2 fun f => ?_)
      obtain ⟨r, hr⟩ := bijective_smul_id_freeModule.2 (f ≫ j.hom)
      refine ⟨r, (cancel_mono j.hom).1 (Eq.trans ?_ hr)⟩
      rw [LinearMap.toSpanSingleton_apply, Linear.smul_comp, j.inv_hom_id]
    · have (f : freeModule R ⟶ (freeModule R)⟦n⟧) : f = 0 := by
        refine (shiftFunctor _ (-n)).map_injective ?_
        rw [Functor.map_zero]
        refine (cancel_mono ((shiftFunctorCompIsoId _ n (-n) (add_neg_cancel n)).hom.app _)).1 ?_
        rw [zero_comp]
        exact hR (-n) (neg_ne_zero.2 hn) _
      have : Subsingleton (freeModule R ⟶ (freeModule R)⟦n⟧) :=
        ⟨fun f g => (this f).trans (this g).symm⟩
      infer_instance

/-- **Homology in degree zero a field**: a left adjoint `e` of `c` is bijective on the maps from
`X` to the direct image of the algebra, if the value of `X` is compact and the maps from `X` to
`c (e N)` are those to `N`, naturally in `N`. -/
theorem homBijectiveFrom_freeModule (hA : IsField (zeroHomology R.1))
    (hR : ∀ n : ℤ, n ≠ 0 → ∀ f : (freeModule R)⟦n⟧ ⟶ freeModule R, f = 0) {B C : Type*}
    [Category.{v} B] [Category.{v} C] [Preadditive B] [HasShift B ℤ] [HasShift C ℤ]
    {V : B ⥤ StableHomotopy (isStableCategory_moduleCategory R)}
    {G : StableHomotopy (isStableCategory_moduleCategory R) ⥤ B} (a : V ⊣ G) [G.Additive]
    [G.CommShift ℤ] {e : B ⥤ C} [e.CommShift ℤ] {c : C ⥤ B} (adj : e ⊣ c) {X : B}
    (hX : factorsFiniteSums.{u} _ (V.obj X)) (hc : (e ⋙ c).keepsMapsFrom X) :
    e.homBijectiveFrom X (G.obj (freeModule R)) := by
  intro n
  refine e.map_bijective_of_iso (Iso.refl X) ((G.commShiftIso n).app (freeModule R)) ?_
  have : IsArtinianRing (zeroHomology R.1) :=
    let := hA.toField
    inferInstance
  have := noetherianMapsTo_freeModule hR _ hX n
  let := MainEquivalence.moduleHom (zeroHomology R.1) G X ((freeModule R)⟦n⟧)
  let t : (V.obj X ⟶ (freeModule R)⟦n⟧) →ₗ[zeroHomology R.1] (X ⟶ G.obj ((freeModule R)⟦n⟧)) :=
    { toFun := a.homEquiv _ _
      map_add' := fun f g => by simp [a.homEquiv_unit]
      map_smul' := fun r f => by
        refine (congrArg (a.homEquiv _ _) ?_).trans (a.homEquiv_naturality_right f _)
        rw [Linear.comp_smul, Category.comp_id, RingHom.id_apply] }
  have : IsNoetherian (zeroHomology R.1) (X ⟶ G.obj ((freeModule R)⟦n⟧)) :=
    isNoetherian_of_surjective t (LinearMap.range_eq_top.2 (a.homEquiv _ _).surjective)
  have : IsArtinian (zeroHomology R.1) (X ⟶ G.obj ((freeModule R)⟦n⟧)) := inferInstance
  exact Functor.bijective_map_of_keepsMapsFrom adj hc (N := G.obj ((freeModule R)⟦n⟧))
    (R := zeroHomology R.1) fun w r g => (Category.assoc _ _ _).symm

end MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {J : Type (u + 1)} [Category.{u} J]
  {D : J ⥤ CommAlgCat.{u} k} {Y : Prestack k} {x : (nerve J : SSet.{u + 1}) ⟶ Y.points}
  {s : (nerve J : SSet.{u + 1}) ⟶ (dgPoints Y : SSet.{u + 1})}
  (h : IsResolvedLift (nerveMap D) x s) (hY : IsPerfectArtinStack Y)
  {C : Type*} [Category.{u + 1} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {e : StableHomotopy (isStableCategory_qcoh Y) ⥤ C} [e.CommShift ℤ] [e.IsTriangulated]
  {c : C ⥤ StableHomotopy (isStableCategory_qcoh Y)} (adj : e ⊣ c)

include h hY adj

/-- **Points over fields**: a left adjoint `e` of `c` is bijective on the maps from a compact sheaf
`X` to direct images from a point over a field, if the maps from `X` to `c (e N)` are those to `N`,
naturally in `N`. -/
theorem IsResolvedLift.pointImages_le_of_keepsMapsFrom
    {X : StableHomotopy (isStableCategory_qcoh Y)} (hX : factorsFiniteSums.{u} _ X)
    [(e.homBijectiveFrom X).IsLocalizing.{u}] (hc : (e ⋙ c).keepsMapsFrom X) {j : J}
    (hj : IsField (D.obj j)) :
    pointImages Y (x.app (op ⦋0⦌) (nerveEquiv.symm j)) ≤ e.homBijectiveFrom X := by
  intro N hN
  obtain ⟨G, a, M, ⟨i⟩⟩ := (h.pointImages_iff j).1 hN
  refine (e.homBijectiveFrom _).prop_of_iso i.symm ?_
  let R := resolvedObj k (D.obj j)
  let V := h.value j
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh Y)
    (hD := isStableCategory_moduleCategory R) (preservesSmallColimits_pointValue (h.algebra_app j))
  let := a.rightAdjointCommShift ℤ
  have := a.commShift_of_leftAdjoint ℤ
  have := a.isTriangulated_rightAdjoint
  have hG := preservesCoproducts_of_pointValue hY (h.algebra_app j) a
  have : ((e.homBijectiveFrom X).inverseImage G).IsLocalizing.{u} :=
    { isClosedUnderCoproducts := fun _ => ⟨fun _ ⟨p⟩ => (e.homBijectiveFrom _).prop_of_isColimit
        (isColimitOfPreserves G p.isColimit) fun j => p.prop_diag_obj j⟩ }
  have hQ : SSet.IsCocomplete.{u} (QCoh Y : SSet.{u + 1}) := hY.2.1.2.1
  exact prop_of_freeModule ((e.homBijectiveFrom X).inverseImage G) (homBijectiveFrom_freeModule
    ((resolvedZeroHomologyEquiv (D.obj j)).isField hj)
    (fun n hn => hom_shift_freeModule_eq_zero (D.obj j) hn) a adj
    ((StableHomotopy.isCardinalCompact_iff
      (fun K hK p => moduleCategory_exists_isColimitCocone R K hK p) _).1
        (isCardinalCompact_pointValue hY (h.algebra_app j)
          ((StableHomotopy.isCardinalCompact_iff hQ _).2 hX))) hc) M

end SatakeTheory
