import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.LiftedCharacters
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.ImageSheaves
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.LeviImages
import Canon.Lemmas.MainEquivalence.Isogeny.SumsOfShifts
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.TensoredImages
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.UnitBaseChange

/-!
# Tensor products with the sheaf of a point

Let `N` be the direct image of the structure sheaf along a map from the spectrum of a field to a
perfect Artin stack.  By the projection formula, the tensor products of `N` are direct images, so
sums of shifts of `N`.

## Main results

* `SatakeTheory.MainEquivalence.exists_isColimit_tensorClass`: perfect stacks.
* `SatakeTheory.MainEquivalence.exists_isColimit_tensorClass_pointSheaf`: local systems.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory.CoarseFunctor
  _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Sheaves on the spectrum of a field** are sums of shifts of the structure sheaf. -/
theorem exists_isColimit_shifts_unitObject (K : StableHomotopy (isStableCategory_qcoh (point k))) :
    ∃ (J : Type u) (ν : J → ℤ) (i : ∀ j, (unitObject (point k))⟦ν j⟧ ⟶ K),
      Nonempty (IsColimit (Cofan.mk K i)) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨_, rfl, hs, ⟨ρ, hρ⟩, hc, hgen, hsh⟩ :=
    exists_scalars_structureSheaf_point (isCoCartesianFamily_moduleFamilyProj k)
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (point k))) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_qcoh (point k))) := hs
  exact exists_isColimit_shifts (C := StableHomotopy (isStableCategory_qcoh (point k))) hρ hc
    hgen hsh K

/-- **Tensor products with the sheaf of a point** are sums of its shifts. -/
theorem exists_isColimit_tensorClass {Y : Prestack k} (hY : IsPerfectArtinStack Y) {y : point k ⟶ Y}
    {N : StableHomotopy (isStableCategory_qcoh Y)} {w : (hoPull y).obj N ⟶ unitObject (point k)}
    (hw : ∀ V, Function.Bijective fun a : V ⟶ N => (hoPull y).map a ≫ w) (a : SheafClasses Y) :
    ∃ (J : Type u) (ν : J → ℤ) (i : ∀ j, N⟦ν j⟧ ⟶ (productWith a).obj N),
      Nonempty (IsColimit (Cofan.mk _ i)) := by
  have hk := isPerfectArtinStack_pointPrestack k
  obtain ⟨R, ⟨adj⟩⟩ := exists_hoPull_adjunction hY hk y
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh Y)
    (hD := isStableCategory_qcoh (point k)) (preservesSmallColimits_underlyingPullback_field y)
  let := adj.rightAdjointCommShift ℤ
  obtain ⟨e⟩ := nonempty_comp_tensorClass_iso hk hY adj a
  have : IsIso (adj.homEquiv _ _ w) := isIso_of_yoneda_map_bijective _ fun V => by
    simp_rw [← adj.homEquiv_naturality_left]
    exact (adj.homEquiv _ _).bijective.comp (hw V)
  let n : N ≅ R.obj (unitObject (point k)) := asIso (adj.homEquiv _ _ w)
  obtain ⟨J, ν, i, ⟨hi⟩⟩ := exists_isColimit_shifts_unitObject
    ((productWith (pullbackClass y a)).obj (unitObject (point k)))
  have := preservesCoproducts_of_underlyingPullback hk hY y adj J
  obtain ⟨h⟩ := nonempty_isColimit_cofan_of_iso (fun j => (shiftFunctor _ (ν j)).mapIso n ≪≫
    ((R.commShiftIso (ν j)).app _).symm) (isColimitCofanMkObjOfIsColimit R _ i hi)
  let e' := (productWith a).mapIso n ≪≫ e.app _
  exact ⟨J, ν, fun j => _ ≫ e'.inv, ⟨h.ofIsoColimit (Cofan.ext e'.symm fun _ => rfl)⟩⟩

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj} {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}
  {N : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}

/-- **Tensor products with the sheaf of a local system** over the ground field are sums of its
shifts, and the maps from the structure sheaf count these. -/
theorem exists_isColimit_tensorClass_pointSheaf (hGd : HopfAlgebra.IsReductive k Hd)
    (hη : IsClassifyingStack k Hd η) (hA : IsClosedPoint A)
    (hN : IsPointSheaf (localSystems X BG) (localSystemPoint f A).pt N)
    (a : SheafClasses (localSystems X BG)) :
    ∃ (J : Type u) (ν : J → ℤ) (i : ∀ j, N⟦ν j⟧ ⟶ (productWith a).obj N),
      Nonempty (IsColimit (Cofan.mk _ i)) ∧ ∀ p : ℤ, Nonempty
        ((unitObject (localSystems X BG) ⟶ ((productWith a).obj N)⟦p⟧) ≃ₗ[k]
          ({j // ν j = -p} →₀ k)) := by
  have : Algebra.Smooth k Hd := hGd.1
  have := quasicategory_dgAlgebra k
  have hY := isPerfectArtinStack_localSystems (X := X) hGd hη
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh (localSystems X BG))) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  obtain ⟨y, z, hz, hy⟩ := exists_point_hom (y := (localSystemPoint f A).pt)
    ((localSystemPoint f A).over ▸ isStronglyInitial_ofAlgebraFunctor hA)
  obtain ⟨w, hw⟩ := IsPointSheaf.exists_forall_bijective (p := y) (hy.symm ▸ hN) hz
  obtain ⟨J, ν, i, ⟨hi⟩⟩ := exists_isColimit_tensorClass hY hw a
  -- a section that is not zero
  obtain ⟨v, hv⟩ := (hw (unitObject _)).2 (eqToHom (hoPull_obj_unitObject y))
  have hv₀ : v ≠ 0 := fun h => by
    obtain ⟨_, rfl, -, ⟨ρ, hρ⟩, -⟩ :=
      exists_scalars_structureSheaf_point (isCoCartesianFamily_moduleFamilyProj k)
    have h₀ : IsZero (unitObject (point k)) := (IsZero.iff_id_eq_zero _).2
      ((cancel_epi (eqToHom (hoPull_obj_unitObject y))).1 ((Category.comp_id _).trans (hv.symm.trans
        ((congrArg ((hoPull y).map · ≫ w) h).trans (by simp)))))
    exact zero_ne_one (hρ.1 (h₀.eq_of_src (ρ 0) (ρ 1)))
  obtain ⟨s, hs⟩ := exists_isResolvedLift (D := nerveMap (localSystemAlgebras X Hd)) (Over.w f)
  exact ⟨J, ν, i, ⟨hi⟩, nonempty_linearEquiv_of_isColimit (factorsFiniteSums_structureSheaf hY) hv₀
    (fun w => hs.exists_eq_smul_of_isPointSheaf (j := ⟨A, trivial⟩) hN hA.2 hv₀ w)
    (fun n hn g => hs.eq_zero_of_isPointSheaf (j := ⟨A, trivial⟩) hY hN hn g) hi⟩

end SatakeTheory.MainEquivalence
