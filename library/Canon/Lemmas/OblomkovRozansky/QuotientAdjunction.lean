import Canon.Lemmas.OblomkovRozansky.QuotientCounit
import Canon.Lemmas.OblomkovRozansky.QuotientUnit

/-!
# Maps of equivariant modules and maps of sheaves on the quotient

The maps from a two-periodic complex of `B × T_sc`-equivariant modules to the pullback of a complex
of `T_sc`-equivariant sheaves on the free flag Hilbert scheme are the maps between the two complexes
of sheaves on the quotient.

## Main results

* `OblomkovRozansky.exists_quotientFunctor_adjunction`: the pullback is right adjoint to the
  quotient.
* `OblomkovRozansky.PeriodicComplex.Hom.exists_equiv_quotientHom`: the bijection of the maps.
-/

noncomputable section

open CategoryTheory MatrixFactorization

namespace OblomkovRozansky

open FreeTriple QuotientSheaf

variable {n : ℕ}

/-- On the quotient the map from an equivariant module to the pullback of its sheaf is the
identification of the sheaf with what its pullback gives. -/
theorem quotientFunctor_map_unit (P : PeriodicComplex n) :
    (quotientFunctor n).map P.unit = P.quotientComplex.toQuotientPullback :=
  QuotientComplex.Hom.ext <| funext fun J => LinearMap.ext fun x =>
    QuotientComplex.quotientSections_ext <| (P.pullbackLocal_unit x.1).trans <| Eq.symm <|
      (P.quotientComplex.pullbackLocal_fixedSection x).trans <|
        (LinearEquiv.eq_symm_apply (P.pullbackEquiv J)).2 <|
          (P.pullbackEquiv_mk 1 x).trans (one_smul _ _)

/-- The map from a pullback to the pullback of its sheaf on the quotient is the pullback of the
identification of the sheaves. -/
theorem unit_pullback (M : QuotientComplex n) :
    M.pullback.unit = (pullbackFunctor n).map M.toQuotientPullback := by
  have key (J : ChartSet n) (z : M.Pullback J) : M.pullback.pullbackEquiv J
      (pullbackMap M.toQuotientPullback.toHom J z) = (M.pullbackLocal J).symm z := by
    induction z using Pullback.induction with
    | zero => simp only [map_zero]
    | mk a m =>
      refine (M.pullback.pullbackEquiv_mk a _).trans ((M.pullbackLocal J).injective ?_)
      refine (QuotientComplex.pullbackLocal_locus_smul a _).trans ?_
      rw [LinearEquiv.apply_symm_apply]
      exact (congrArg (a • ·) ((M.pullbackLocal_fixedSection m).trans (M.toPullback_apply m))).trans
        (congrArg (Pullback.mk · m) (mul_one a))
    | add z z' hz hz' => simp only [map_add, hz, hz']
  refine PeriodicComplex.Hom.ext (LinearMap.ext fun x => Subtype.ext (funext fun i => ?_))
  refine (M.pullback.pullbackEquiv _).injective ((M.pullback.pullbackEquiv_unitAt x).trans ?_)
  refine Eq.trans ?_ (key _ (x.1 i)).symm
  exact (LinearEquiv.eq_symm_apply _).2 ((M.pullbackLocal_toLocal le_rfl x).trans
    (M.isSystem_pullbackRestrict.restrict_self _))

/-- **The pullback is right adjoint to the quotient**, and a complex of sheaves is what its pullback
gives on the quotient. -/
theorem exists_quotientFunctor_adjunction :
    ∃ a : quotientFunctor n ⊣ pullbackFunctor n, a.counit = (quotientPullbackIso n).inv :=
  ⟨{ unit := pullbackUnit n
     counit := (quotientPullbackIso n).inv
     left_triangle_components := fun P =>
       (congrArg (· ≫ _) (quotientFunctor_map_unit P)).trans
         ((quotientPullbackIso n).hom_inv_id_app P.quotientComplex)
     right_triangle_components := fun M =>
       (congrArg (· ≫ _) (unit_pullback M)).trans <|
         ((pullbackFunctor n).map_comp _ _).symm.trans <|
           (congrArg (pullbackFunctor n).map ((quotientPullbackIso n).hom_inv_id_app M)).trans <|
             (pullbackFunctor n).map_id M }, rfl⟩

/-- **Maps of equivariant modules are maps of sheaves on the quotient.** The maps from `P` to the
pullback of a complex of sheaves `M` on the free flag Hilbert scheme are the maps to `M` from the
complex of sheaves that `P` gives. -/
theorem PeriodicComplex.Hom.exists_equiv_quotientHom (P : PeriodicComplex n)
    (M : QuotientComplex n) :
    ∃ e : PeriodicComplex.Hom P M.pullback ≃ (P.quotientComplex ⟶ M),
      ∀ f : P ⟶ M.pullback, e f ≫ M.toQuotientPullback = (quotientFunctor n).map f := by
  obtain ⟨a, ha⟩ := exists_quotientFunctor_adjunction (n := n)
  refine ⟨(a.homEquiv P M).symm, fun f => ?_⟩
  refine (congrArg (· ≫ M.toQuotientPullback) (a.homEquiv_counit P M f)).trans ?_
  rw [ha, Category.assoc]
  exact (congrArg (_ ≫ ·) ((quotientPullbackIso n).inv_hom_id_app M)).trans (Category.comp_id _)

end OblomkovRozansky
