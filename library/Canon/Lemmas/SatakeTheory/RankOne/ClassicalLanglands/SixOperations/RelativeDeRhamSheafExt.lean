import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.SixOperations.RelativeDeRhamSheaf

/-!
# Ext out of the quotient of the free sheaf on an open by commuting sections

If the free sheaf on `U` has no higher extensions into `M` and the left multiplications by the
commuting sections `a` form a regular sequence on `M(U)`, then `Ext^q(R_U / ∑ R_U a_l, M)`
vanishes for `q ≠ d` and in degree `d` it is `M(U) / ∑ a_l M(U)`, naturally in `M`. For a product,
the relative derivations and a sheaf of induced form this is the fibrewise statement behind the
adjunction of the inverse image and the direct image along the projection.

## Main results

* `SheafRightQuotient.freeOnIso`, `SheafRightQuotient.sectionsEquiv`.
-/

noncomputable section

universe w u

open CategoryTheory CategoryTheory.Abelian Limits TopologicalSpace Opposite

namespace SatakeTheory.RankOne.ClassicalLanglands.SixOperations.SheafRightQuotient

open SatakeTheory.RankOne.ClassicalLanglands.SixOperations.RightQuotient

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) {U : Opens X}
  {d : ℕ} (a : Fin d → R.obj.obj (op U))

/-- The class of one, the universal section of the first presheaf. -/
def oneSection (V : Opens X) : Piece R a 0 V :=
  fun _ => Submodule.Quotient.mk 1

/-- The free presheaf on `U` maps to the first presheaf by the class of one. -/
def fromFree : (PresheafOfModules.free R.obj).obj (yoneda.obj U) ⟶ piece R a 0 :=
  PresheafOfModules.freeObjDesc
    { app := fun V => ↾fun _ => oneSection R a V.unop
      naturality := fun V W e => by
        ext i
        refine funext fun h => ?_
        change Submodule.Quotient.mk 1 = pieceRes R a 0 e.unop.le (oneSection R a V.unop) h
        rw [pieceRes_apply R a 0 _ (i : V.unop ⟶ U).le]
        exact congrArg Submodule.Quotient.mk (map_one (resRing R e.unop.le)).symm }

theorem fromFree_app_single (V : (Opens X)ᵒᵖ) (i : V.unop ⟶ U) (r : R.obj.obj V) :
    ((fromFree R a).app V).hom (Finsupp.single i r) = r • oneSection R a V.unop :=
  (Finsupp.lift_apply _ _ _ _ _).trans
    ((Finsupp.sum_single_index (zero_smul _ _)))

theorem bijective_fromFree_app (V : (Opens X)ᵒᵖ) :
    Function.Bijective ((fromFree R a).app V).hom := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun f => ?_⟩
  · change (V.unop ⟶ U) →₀ R.obj.obj V at x
    refine Finsupp.ext fun i => ?_
    have hx' : x = Finsupp.single i (x i) := by
      refine Finsupp.ext fun i' => ?_
      rw [Subsingleton.elim i' i, Finsupp.single_eq_same]
    rw [hx', fromFree_app_single] at hx
    have h := congrFun hx ⟨i.le⟩
    have h' : x i ∈ leftIdeal (resElts R a i.le) 0 := by
      refine (Submodule.Quotient.mk_eq_zero _).1 (Eq.trans ?_ h)
      exact congrArg Submodule.Quotient.mk (mul_one (x i)).symm
    rwa [leftIdeal_zero, Submodule.mem_bot] at h'
  · by_cases hV : V.unop ≤ U
    · obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ ((f : Piece R a 0 V.unop) ⟨hV⟩)
      refine ⟨Finsupp.single (homOfLE hV) r, ?_⟩
      rw [fromFree_app_single]
      refine funext fun h => ?_
      change r • Submodule.Quotient.mk 1 = (f : Piece R a 0 V.unop) ⟨hV⟩
      rw [← hr, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    · exact ⟨0, funext fun h => absurd h.down hV⟩

instance isIso_fromFree : IsIso (fromFree R a) := by
  have (V : (Opens X)ᵒᵖ) : IsIso
      (((PresheafOfModules.toPresheaf R.obj).map (fromFree R a)).app V) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_fromFree_app R a V)
  have : IsIso ((PresheafOfModules.toPresheaf R.obj).map (fromFree R a)) :=
    NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso (fromFree R a) (PresheafOfModules.toPresheaf R.obj)

/-- The first quotient is the free sheaf on `U`. -/
def freeOnIso : SheafOfModules.freeOn R U ≅ quot R a 0 :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).mapIso (asIso (fromFree R a))

/-- Maps out of the first quotient are the sections over `U`. -/
def sectionsEquiv (M : SheafOfModules.{u} R) : (quot R a 0 ⟶ M) ≃+ M.val.obj (op U) :=
  (AddEquiv.mk' ⟨fun f => (freeOnIso R a).hom ≫ f, fun f => (freeOnIso R a).inv ≫ f,
      fun f => (freeOnIso R a).inv_hom_id_assoc f, fun f => (freeOnIso R a).hom_inv_id_assoc f⟩
    fun f g => Preadditive.comp_add _ _ _ (freeOnIso R a).hom f g).trans
    (SheafOfModules.freeOnEquiv U M)

theorem sectionsEquiv_apply {M : SheafOfModules.{u} R} (f : quot R a 0 ⟶ M) :
    sectionsEquiv R a M f = (((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv
      _ M f).app (op U)).hom (oneSection R a U) := by
  change PresheafOfModules.freeYonedaEquiv
    ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ M
      ((PresheafOfModules.sheafification (𝟙 R.obj)).map (fromFree R a) ≫ f)) = _
  erw [Adjunction.homEquiv_naturality_left, PresheafOfModules.freeYonedaEquiv_comp]
  refine congrArg _ ?_
  exact (fromFree_app_single R a (op U) (𝟙 U) 1).trans (one_smul _ _)

variable {a} (hc : ∀ i i', Commute (a i) (a i')) (hreg : IsLocallyRightRegular R a)

theorem sectionsEquiv_endo {M : SheafOfModules.{u} R} (i : Fin d) (f : quot R a 0 ⟶ M) :
    sectionsEquiv R a M ((tower R hc hreg).endo i 0 ≫ f) = a i • sectionsEquiv R a M f := by
  change sectionsEquiv R a M
    ((PresheafOfModules.sheafification (𝟙 R.obj)).map (pieceEndo R a hc i 0) ≫ f) = _
  rw [sectionsEquiv_apply, sectionsEquiv_apply]
  erw [Adjunction.homEquiv_naturality_left]
  let ψ := ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv _ M f).app (op U)
  change ψ.hom (((pieceEndo R a hc i 0).app (op U)).hom (oneSection R a U)) = _
  refine Eq.trans (congrArg ψ.hom ?_) (ψ.hom.map_smul (a i) _)
  refine funext fun h => congrArg Submodule.Quotient.mk ?_
  change 1 * resRing R h.down (a i) = a i * 1
  rw [one_mul, mul_one]
  exact ConcreteCategory.congr_hom (R.obj.map_id (op U)) (a i)

variable (M : SheafOfModules.{u} R)

/-- Maps out of the bottom of the tower are the sections over `U`. -/
def towerSections : ((tower R hc hreg).obj 0 ⟶ M) ≃+ M.val.obj (op U) :=
  sectionsEquiv R a M

theorem towerSections_endo (i : Fin d) (f : (tower R hc hreg).obj 0 ⟶ M) :
    towerSections R hc hreg M ((tower R hc hreg).endo i 0 ≫ f) =
      a i • towerSections R hc hreg M f :=
  sectionsEquiv_endo R hc hreg i f

end SatakeTheory.RankOne.ClassicalLanglands.SixOperations.SheafRightQuotient

end
