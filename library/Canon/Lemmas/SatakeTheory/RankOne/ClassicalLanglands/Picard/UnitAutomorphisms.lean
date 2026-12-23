import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.Dual.CharacterBundle

/-!
# Automorphisms of trivial line bundles

The automorphisms of a module isomorphic to the structure sheaf are the invertible global
functions, for every choice of the isomorphism, and inverse image pulls back the functions.

## Main definitions and results

* `AlgebraicGeometry.Scheme.Modules.trivialisationScalar`.
* `AlgebraicGeometry.Scheme.Modules.trivialisationScalar_pullback`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}}

/-- The function that an endomorphism of the structure sheaf multiplies by. -/
def unitEndEval (φ : SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf) :
    Γ(X, ⊤) :=
  Modules.Hom.app φ ⊤ (1 : Γ(X, ⊤))

/-- An endomorphism of the structure sheaf multiplies by its value at one. -/
theorem unit_app_eq_mul
    (φ : SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf) (x : Γ(X, ⊤)) :
    (show Γ(X, ⊤) from Modules.Hom.app φ ⊤ x) = x * unitEndEval φ :=
  (congrArg (Modules.Hom.app φ ⊤) (mul_one x).symm).trans (Hom.app_smul φ x (1 : Γ(X, ⊤)))

/-- The value at one is multiplicative. -/
theorem unitEndEval_comp
    (φ ψ : SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf) :
    unitEndEval (φ ≫ ψ) = unitEndEval φ * unitEndEval ψ :=
  unit_app_eq_mul ψ (unitEndEval φ)

/-- The value at one determines an endomorphism of the structure sheaf. -/
theorem unitEndEval_injective : Function.Injective (unitEndEval (X := X)) := fun φ ψ h => by
  refine hom_ext _ _ fun V => ?_
  have h₁ : ∀ θ : SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf,
      Modules.Hom.app θ V (1 : Γ(X, V)) =
        X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (unitEndEval θ) := fun θ => by
    refine Eq.trans ?_
      (ConcreteCategory.congr_hom ((Hom.mapPresheaf θ).naturality (homOfLE (le_top : V ≤ ⊤)).op)
        (1 : Γ(X, ⊤)))
    exact congrArg (Modules.Hom.app θ V) (map_one
      (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom).symm
  ext x
  let x' : Γ(X, V) := x
  refine (congrArg (Modules.Hom.app φ V) (mul_one x').symm).trans (Eq.trans ?_
    (congrArg (Modules.Hom.app ψ V) (mul_one x')))
  refine (Hom.app_smul φ x' (1 : Γ(X, V))).trans (Eq.trans ?_
    (Hom.app_smul ψ x' (1 : Γ(X, V))).symm)
  rw [h₁, h₁, h]

/-- The automorphisms of the structure sheaf as invertible functions. -/
def unitAutEquiv : (SheafOfModules.unit X.ringCatSheaf ≅ SheafOfModules.unit X.ringCatSheaf) ≃
    Γ(X, ⊤)ˣ where
  toFun θ := ⟨unitEndEval θ.hom, unitEndEval θ.inv,
    (unitEndEval_comp θ.hom θ.inv).symm.trans (congrArg unitEndEval θ.hom_inv_id),
    (unitEndEval_comp θ.inv θ.hom).symm.trans (congrArg unitEndEval θ.inv_hom_id)⟩
  invFun c := unitMulIso c
  left_inv θ := Iso.ext (unitEndEval_injective (unit_mul_one (unitEndEval θ.hom)))
  right_inv c := Units.ext (unit_mul_one c.1)
where
  /-- Multiplication by a function has that value at one. -/
  unit_mul_one (c : Γ(X, ⊤)) : unitEndEval (unitMul c) = c :=
    ((mul_one _).trans (ConcreteCategory.congr_hom (X.presheaf.map_id (op ⊤)) c) :)

/-- The invertible function of an automorphism of a trivialised module. -/
def trivialisationScalar {M : X.Modules} (e : M ≅ SheafOfModules.unit X.ringCatSheaf) :
    (M ≅ M) ≃ Γ(X, ⊤)ˣ :=
  ({ toFun := fun g => e.symm ≪≫ g ≪≫ e
     invFun := fun θ => e ≪≫ θ ≪≫ e.symm
     left_inv := fun g => Iso.ext (by simp)
     right_inv := fun θ => Iso.ext (by simp) } :
    (M ≅ M) ≃ (SheafOfModules.unit X.ringCatSheaf ≅ SheafOfModules.unit X.ringCatSheaf)).trans
      unitAutEquiv

/-- The invertible function does not depend on the trivialisation. -/
theorem trivialisationScalar_eq {M : X.Modules}
    (e e' : M ≅ SheafOfModules.unit X.ringCatSheaf) (g : M ≅ M) :
    trivialisationScalar e' g = trivialisationScalar e g := by
  refine Units.ext ?_
  change unitEndEval (e'.inv ≫ g.hom ≫ e'.hom) = unitEndEval (e.inv ≫ g.hom ≫ e.hom)
  have h : e'.inv ≫ g.hom ≫ e'.hom =
      (e'.inv ≫ e.hom) ≫ (e.inv ≫ g.hom ≫ e.hom) ≫ (e.inv ≫ e'.hom) := by simp
  have h₁ : unitEndEval (e'.inv ≫ e.hom) * unitEndEval (e.inv ≫ e'.hom) = 1 := by
    rw [← unitEndEval_comp]
    exact (congrArg unitEndEval (by simp : (e'.inv ≫ e.hom) ≫ e.inv ≫ e'.hom = 𝟙 _)).trans rfl
  rw [h, unitEndEval_comp, unitEndEval_comp, mul_left_comm, h₁, mul_one]

/-- An inverse image of an endomorphism of the structure sheaf multiplies by the pulled back
function. -/
theorem unitEndEval_pullback (f : X ⟶ Y)
    (φ : SheafOfModules.unit Y.ringCatSheaf ⟶ SheafOfModules.unit Y.ringCatSheaf) :
    unitEndEval ((pullbackUnitIso f).inv ≫ (pullback f).map φ ≫ (pullbackUnitIso f).hom) =
      f.appTop (unitEndEval φ) := by
  have h : ∀ r : Γ(Y, ⊤), (pullbackUnitIso f).hom.app ⊤
      (pullbackSectionHom f (SheafOfModules.unit Y.ringCatSheaf) (U := ⊤) (V := ⊤) le_top r) =
        f.appTop r := fun r => by
    rw [pullbackUnitIso_app_pullbackSection]
    exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app (f := f) (U := ⊤)) r
  have h₁ : (pullbackUnitIso f).inv.app ⊤ (1 : Γ(X, ⊤)) =
      pullbackSectionHom f (SheafOfModules.unit Y.ringCatSheaf) (U := ⊤) (V := ⊤) le_top
        (1 : Γ(Y, ⊤)) := by
    refine (congrArg ((pullbackUnitIso f).inv.app ⊤)
      ((h 1).trans (map_one f.appTop.hom)).symm).trans ?_
    exact ConcreteCategory.congr_hom
      (congrArg (fun t => Modules.Hom.app t ⊤) (pullbackUnitIso f).hom_inv_id) _
  change (pullbackUnitIso f).hom.app ⊤
    (((pullback f).map φ).app ⊤ ((pullbackUnitIso f).inv.app ⊤ (1 : Γ(X, ⊤)))) = _
  rw [h₁, pullbackSection_naturality, h]
  rfl

/-- **Inverse image pulls back the function of an automorphism.** -/
theorem trivialisationScalar_pullback (f : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (e : M ≅ SheafOfModules.unit Y.ringCatSheaf) (e' : N ≅ SheafOfModules.unit X.ringCatSheaf)
    (u : (pullback f).obj M ≅ N) (g : M ≅ M) (g' : N ≅ N)
    (h : (pullback f).map g.hom ≫ u.hom = u.hom ≫ g'.hom) :
    trivialisationScalar e' g' = Units.map f.appTop.hom.toMonoidHom (trivialisationScalar e g) := by
  rw [trivialisationScalar_eq (u.symm ≪≫ (pullback f).mapIso e ≪≫ pullbackUnitIso f) e' g']
  refine Units.ext ?_
  refine (congrArg unitEndEval ?_).trans (unitEndEval_pullback f (e.inv ≫ g.hom ≫ e.hom))
  have hg : u.inv ≫ (pullback f).map g.hom ≫ u.hom = g'.hom := by rw [h, u.inv_hom_id_assoc]
  simp [← hg]

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

end
