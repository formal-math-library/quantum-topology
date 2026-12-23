import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.PoleFunctions

/-!
# Tensor products of D-modules of operators with poles

Let two affine opens `W₀`, `W₁` of a smooth separated scheme cover it and meet in the locus where a
function `s` on `W₁` is invertible.  A function on `W₁` gives a map from the D-module of operators
with poles along the zeros of `s` to the extension of the functions from `W₁`.  For a tensor product
of D-modules the products of the generators give maps from the operators with poles of order at most
`n + m` to the tensor product of those for `n` and for `m`, and products of functions correspond to
tensor products of maps.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.SectionProducts`: products of sections for a functor of two D-modules.
* `SatakeTheory.CoarseFunctor.poleFunctional`: a function as a map from the operators with poles.
* `SatakeTheory.CoarseFunctor.SectionProducts.exists_poleProduct`: the products.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace ClassicalLanglands
open DerivedGeometry DerivedGeometry.SmoothCrystals
open scoped CategoryTheory.Prod

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Products of sections for a functor of two D-modules: they are natural and bilinear over the
functions, and the product of two copies of the functions is the functions. -/
structure SectionProducts (T : DModule X × DModule X ⥤ DModule X) where
  /-- The product of two sections. -/
  mul (M N : DModule X) {U : X.left.Opens} (m : M.obj.val.obj (op U)) (n : N.obj.val.obj (op U)) :
    (T.obj (M, N)).obj.val.obj (op U)
  /-- Products are natural. -/
  map_mul {M N M' N' : DModule X} (f : M ⟶ M') (g : N ⟶ N') {U : X.left.Opens}
    (m : M.obj.val.obj (op U)) (n : N.obj.val.obj (op U)) :
    (T.map (f ×ₘ g)).hom.val.app (op U) (mul M N m n) =
      mul M' N' (f.hom.val.app (op U) m) (g.hom.val.app (op U) n)
  /-- Products commute with restriction. -/
  resHom_mul {M N : DModule X} {U V : X.left.Opens} (h : V ≤ U) (m : M.obj.val.obj (op U))
    (n : N.obj.val.obj (op U)) :
    resHom (T.obj (M, N)).obj h (mul M N m n) = mul M N (resHom M.obj h m) (resHom N.obj h n)
  /-- Products are bilinear over the functions. -/
  smul_mul_smul {M N : DModule X} {U : X.left.Opens} (a b : Γ(X.left, U))
    (m : M.obj.val.obj (op U)) (n : N.obj.val.obj (op U)) :
    mul M N (functionOperator U a • m) (functionOperator U b • n) =
      functionOperator U (a * b) • mul M N m n
  /-- The functions are the product of two copies of themselves. -/
  unit : DModule.structureSheaf X ≅ T.obj (DModule.structureSheaf X, DModule.structureSheaf X)
  /-- A function corresponds to its product with one. -/
  unit_app {U : X.left.Opens} (a : Γ(X.left, U)) : unit.hom.hom.val.app (op U) a =
    mul (DModule.structureSheaf X) (DModule.structureSheaf X) a (1 : Γ(X.left, U))

namespace SectionProducts

variable {T : DModule X × DModule X ⥤ DModule X} (t : SectionProducts T)

/-- The product of two functions as sections is their product as functions. -/
theorem unit_app_mul {U : X.left.Opens} (a b : Γ(X.left, U)) :
    t.unit.hom.hom.val.app (op U) (a * b : Γ(X.left, U)) =
      t.mul (DModule.structureSheaf X) (DModule.structureSheaf X) a b := by
  let O := DModule.structureSheaf X
  have h (c d e : Γ(X.left, U)) : t.mul O O (c * d : Γ(X.left, U)) (e * (1 : Γ(X.left, U))) =
      functionOperator U (c * e) • t.mul O O d (1 : Γ(X.left, U)) :=
    (congrArg₂ (t.mul O O) (functionOperator_smul c d).symm (functionOperator_smul e _).symm).trans
      (t.smul_mul_smul c e _ _)
  have h₁ := h b a 1
  have h₂ := h 1 a b
  rw [mul_one] at h₁ h₂
  rw [one_mul] at h₂
  rw [t.unit_app, mul_comm, h₁, mul_one, h₂, one_mul]

end SectionProducts

variable [CharZero k] [Smooth X.hom] [X.left.IsSeparated] {W₀ W₁ : X.left.Opens}
  {s : Γ(X.left, W₁)} (hs : W₀ ⊓ W₁ ≤ X.left.basicOpen s) (h₀ : IsAffineOpen W₀)
  (h₁ : IsAffineOpen W₁)

/-- A function on the second open as a map from the operators with poles to the functions. -/
def poleFunctional (n : ℤ) (f : Γ(X.left, W₁)) :
    (poleModules hs h₀ h₁).obj n ⟶ (extendAffine h₁).obj (DModule.structureSheaf X) :=
  gluedSnd h₀ h₁ _ ≫ timesSectionHom h₁ h₁ le_rfl (M := DModule.structureSheaf X) f

/-- The value on the generator over the second open. -/
theorem poleFunctional_app {n : ℤ} {g : ((poleModules hs h₀ h₁).obj n).obj.val.obj (op W₁)}
    (hg : (gluedSnd h₀ h₁ (polePower hs n)).hom.val.app (op W₁) g = (1 : OperatorsOn (W₁ ⊓ W₁)))
    (f : Γ(X.left, W₁)) : (poleFunctional hs h₀ h₁ n f).hom.val.app (op W₁) g =
      (extendUnit h₁ (DModule.structureSheaf X)).hom.val.app (op W₁) f := by
  refine (congrArg ((timesSectionHom h₁ h₁ le_rfl (M := DModule.structureSheaf X) f).hom.val.app
    (op W₁)) hg).trans ?_
  refine (timesSection_apply le_rfl _ (1 : OperatorsOn (W₁ ⊓ W₁))).trans ?_
  rw [map_one, one_smul]
  rfl

/-- **Products of operators with poles**: they correspond to products of functions. -/
theorem SectionProducts.exists_poleProduct {T : DModule X × DModule X ⥤ DModule X}
    (t : SectionProducts T) (hW : W₀ ⊔ W₁ = ⊤)
    (hT : HasSectionsOn W₁ (T.obj ((extendAffine h₁).obj (DModule.structureSheaf X),
      (extendAffine h₁).obj (DModule.structureSheaf X))).obj) :
    let ι := extendUnit h₁ (DModule.structureSheaf X)
    ∃ ω : (extendAffine h₁).obj (DModule.structureSheaf X) ⟶
        T.obj ((extendAffine h₁).obj (DModule.structureSheaf X),
          (extendAffine h₁).obj (DModule.structureSheaf X)),
      ι ≫ ω = t.unit.hom ≫ T.map (ι ×ₘ ι) ∧
      ∀ n m : ℤ, ∃ ν : (poleModules hs h₀ h₁).obj (n + m) ⟶
          T.obj ((poleModules hs h₀ h₁).obj n, (poleModules hs h₀ h₁).obj m),
        ∀ f g : Γ(X.left, W₁),
          ν ≫ T.map (poleFunctional hs h₀ h₁ n f ×ₘ poleFunctional hs h₀ h₁ m g) =
            poleFunctional hs h₀ h₁ (n + m) (f * g) ≫ ω := by
  intro ι
  have : IsIso ((operatorSections W₁).map ι) := isIso_operatorSections_extendUnit h₁ _ le_rfl
  have hb {M : DModule X} := bijective_operatorSections_map h₁ (M := M) hT
  obtain ⟨ω, hω⟩ := hb.2 (inv ((operatorSections W₁).map ι) ≫
    (operatorSections W₁).map (t.unit.hom ≫ T.map (ι ×ₘ ι)))
  have hω' : ι ≫ ω = t.unit.hom ≫ T.map (ι ×ₘ ι) :=
    hb.1 (by rw [Functor.map_comp, hω, IsIso.hom_inv_id_assoc])
  refine ⟨ω, hω', fun n m => ?_⟩
  have hu (n : ℤ) : IsUnit (polePower hs n) := Units.isUnit _
  choose e₀ he₀ b₀ using fun n => exists_bijective_smul h₀ _
    (isIso_operatorSections_gluedFst h₀ h₁ (polePower hs n))
  choose e₁ he₁ b₁ using fun n => exists_bijective_smul h₁ _
    (isIso_operatorSections_gluedSnd h₀ h₁ (hu n))
  have key : resHom _ (inf_le_left : W₀ ⊓ W₁ ≤ W₀) (t.mul _ _ (e₀ n) (e₀ m)) =
      polePower hs (n + m) • resHom _ inf_le_right (t.mul _ _ (e₁ n) (e₁ m)) := by
    have hr (n : ℤ) := (resHom_eq_smul_resHom h₀ h₁ (hu n) (he₀ n) (he₁ n)).trans
      (congrArg (· • _) (polePower_eq hs n))
    refine (t.resHom_mul _ _ _).trans ((congrArg₂ (t.mul _ _) (hr n) (hr m)).trans
      ((t.smul_mul_smul _ _ _ _).trans (congrArg₂ (· • ·) ?_ (t.resHom_mul _ _ _).symm)))
    rw [polePower_eq, zpow_add, Units.val_mul]
  obtain ⟨ν, ⟨-, hν⟩, -⟩ := existsUnique_glued_hom h₀ h₁ (hu (n + m)) (he₀ _) (he₁ _) hW key
  refine ⟨ν, fun f g => hb.1 (operatorSections_map_eq (b₁ (n + m)).2 ?_)⟩
  refine (congrArg ((T.map (poleFunctional hs h₀ h₁ n f ×ₘ poleFunctional hs h₀ h₁ m g)).hom.val.app
    (op W₁)) hν).trans ((t.map_mul _ _ _ _).trans ?_)
  rw [poleFunctional_app hs h₀ h₁ (he₁ n), poleFunctional_app hs h₀ h₁ (he₁ m)]
  refine (t.map_mul ι ι f g).symm.trans ?_
  refine (congrArg ((T.map (ι ×ₘ ι)).hom.val.app (op W₁)) (t.unit_app_mul f g).symm).trans ?_
  refine congr(($hω'.symm).hom.val.app (op W₁) (f * g : Γ(X.left, W₁))).trans ?_
  exact congrArg (ω.hom.val.app (op W₁)) (poleFunctional_app hs h₀ h₁ (he₁ (n + m)) (f * g)).symm

end SatakeTheory.CoarseFunctor

end
