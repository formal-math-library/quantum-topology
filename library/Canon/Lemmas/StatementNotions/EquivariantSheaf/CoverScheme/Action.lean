/-
The action of the multiplicative group on the scheme of a stable affine cover.
-/
import Canon.Lemmas.StatementNotions.EquivariantSheaf.CoverScheme.Functor
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The action of the multiplicative group on the scheme of a stable affine cover

The gradings of the rings of functions glue to an action of the multiplicative group on the glued
scheme. For a function `f` of weight `d`, a point `x` and an element `t` of the group,
`f (t⁻¹ x) = t ^ d f x`.

## Main definitions and results

* `FurtherTheory.EquivariantSheaf.multiplicativeGroup`: the group.
* `FurtherTheory.EquivariantSheaf.overScheme`: the glued scheme over the complex numbers.
* `FurtherTheory.EquivariantSheaf.smulHom`: the action, with the instance of `ModObj` and
  `lift_smulHom`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct
  LaurentPolynomial LaurentCoaction

noncomputable section

namespace FurtherTheory.EquivariantSheaf

open GradedRingDiagram

variable {P Q S : Type} [Preorder P] [Preorder Q] [Preorder S]

/-- The torus, with the trivial action. -/
def torus : GradedRingDiagram PUnit where
  ring _ := ℂ[T;T⁻¹]
  res _ := AlgHom.id ℂ _
  res_self _ _ := rfl
  res_trans _ _ _ := rfl
  coaction _ :=
    { toRingHom := C
      commutes' := fun r => by
        simp [LaurentPolynomial.algebraMap_apply] }
  isCoaction _ := ⟨fun r => by
    show eval₂ _ _ (C r) = r
    simp, fun r d => by
    show C ((C r).coeff d) = C ((C r).coeff d) * T d
    have h : (C r : ℂ[T;T⁻¹][T;T⁻¹]).coeff d = if d = 0 then r else 0 := by
      rw [← mul_one (C r), ← T_zero, coeff_C_mul_T]
    rw [h]
    split_ifs with h0 <;> simp [h0]⟩
  res_equivariant _ r := by
    show C r = eval₂ _ _ (C r)
    simp

instance : IsSmoothVariety torus where
  finite := inferInstance
  nonempty := inferInstance
  exists_isLUB _ _ := ⟨PUnit.unit, fun _ _ => le_rfl, fun _ _ => le_rfl⟩
  smooth _ := by
    have h1 : Algebra.Smooth ℂ (Polynomial ℂ) := {}
    have h3 : IsScalarTower ℂ (Polynomial ℂ) ℂ[T;T⁻¹] := IsScalarTower.of_algebraMap_eq fun r => by
      simp [LaurentPolynomial.algebraMap_apply, LaurentPolynomial.algebraMap_eq_toLaurent]
    have h2 : Algebra.Smooth (Polynomial ℂ) ℂ[T;T⁻¹] :=
      Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial ℂ)
    exact Algebra.Smooth.comp ℂ (Polynomial ℂ) ℂ[T;T⁻¹]
  exists_function _ := ⟨(1 : ℂ[T;T⁻¹]), fun _ _ _ => by
    show IsLocalization.Away (1 : ℂ[T;T⁻¹]) ℂ[T;T⁻¹]
    exact IsLocalization.away_of_isUnit_of_bijective ℂ[T;T⁻¹] isUnit_one Function.bijective_id⟩
  separated _ _ _ := eq_top_iff.2 fun x _ =>
    le_sup_left (α := Subalgebra ℂ ℂ[T;T⁻¹]) (a := AlgHom.range (AlgHom.id ℂ ℂ[T;T⁻¹])) ⟨x, rfl⟩

/-- A Laurent polynomial over `A` as an element of the tensor product, at the inverse of the
coordinate. -/
def laurentTensor (A : Type) [CommRing A] [Algebra ℂ A] : A[T;T⁻¹] →ₐ[ℂ] ℂ[T;T⁻¹] ⊗[ℂ] A where
  toRingHom := eval₂ (Algebra.TensorProduct.includeRight : A →ₐ[ℂ] ℂ[T;T⁻¹] ⊗[ℂ] A).toRingHom
    (Units.map (Algebra.TensorProduct.includeLeftRingHom : ℂ[T;T⁻¹] →+* ℂ[T;T⁻¹] ⊗[ℂ] A)
      (unitT ℂ)⁻¹)
  commutes' r := by
    simp [LaurentPolynomial.algebraMap_apply]

theorem laurentTensor_C_mul_T {A : Type} [CommRing A] [Algebra ℂ A] (a : A) (d : ℤ) :
    laurentTensor A (C a * T d) = T (-d) ⊗ₜ a := by
  show eval₂ _ _ (C a * T d) = _
  rw [eval₂_C_mul_T, ← map_zpow, inv_zpow', Units.coe_map, coe_unitT_zpow]
  show (1 : ℂ[T;T⁻¹]) ⊗ₜ[ℂ] a * T (-d) ⊗ₜ[ℂ] (1 : A) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

variable (X : GradedRingDiagram P)

/-- The pullback of functions along the action of the torus. -/
def actHom (U : P) : X.ring U →ₐ[ℂ] ℂ[T;T⁻¹] ⊗[ℂ] X.ring U :=
  (laurentTensor (X.ring U)).comp (X.coaction U)

variable {X}

theorem actHom_of_mem_piece {U : P} {d : ℤ} {f : X.ring U} (hf : f ∈ X.piece U d) :
    actHom X U f = T (-d) ⊗ₜ f := by
  rw [actHom, AlgHom.comp_apply, (mem_piece _).1 hf, laurentTensor_C_mul_T]

/-- The functions on the torus have weight zero. -/
theorem mem_piece_torus (f : torus.ring PUnit.unit) : f ∈ torus.piece PUnit.unit 0 := by
  refine (mem_piece _).2 ?_
  rw [T_zero, mul_one]
  rfl

theorem tmul_mem_piece_prod_torus {U : P} {d : ℤ} (a : torus.ring PUnit.unit) {f : X.ring U}
    (hf : f ∈ X.piece U d) :
    (show (torus.prod X).ring (PUnit.unit, U) from a ⊗ₜ[ℂ] f) ∈
      (torus.prod X).piece (PUnit.unit, U) d := by
  refine (mem_piece _).2 ?_
  have h := prodCoaction_tmul (X := torus) (Y := X) (U := (PUnit.unit, U)) (mem_piece_torus a) hf
  rw [zero_add] at h
  exact h

theorem map_actHom {U V : P} (h : U ≤ V) (f : X.ring U) :
    Algebra.TensorProduct.map (AlgHom.id ℂ ℂ[T;T⁻¹]) (X.res h) (actHom X U f) =
      actHom X V (X.res h f) := by
  induction f using piece_induction with
  | hpiece d f hf =>
    rw [actHom_of_mem_piece hf, actHom_of_mem_piece (res_mem_piece h hf)]
    rfl
  | hadd a b ha hb => simp only [map_add, ha, hb]

variable (X)

/-- The action of the torus, as a morphism from the product. -/
def actMap : Map (torus.prod X) X where
  base U := U.2
  base_monotone := fun _ _ h => h.2
  app U := actHom X U.2
  natural {_ _} h f := map_actHom h.2 f
  equivariant _ f := equivariant_of_piece (X := torus.prod X) (Y := X) _
    (fun d _ hf => (actHom_of_mem_piece hf).symm ▸ tmul_mem_piece_prod_torus (T (-d)) hf) f

open MonoidalCategory CartesianMonoidalCategory

open scoped MonObj

variable {X} {Y : GradedRingDiagram Q} {Z : GradedRingDiagram S} [hX : IsSmoothVariety X]
  [hY : IsSmoothVariety Y] [hZ : IsSmoothVariety Z]

variable (X) in
/-- The glued scheme over the complex numbers. -/
def overScheme : Over (Spec (.of ℂ)) :=
  Over.mk (toSpecComplex X)

/-- The morphism of the glued schemes over the complex numbers. -/
def overMap (φ : Map X Y) : overScheme X ⟶ overScheme Y :=
  Over.homMk (schemeMap φ) (schemeMap_toSpecComplex φ)

theorem overMap_comp (φ : Map X Y) (ψ : Map Y Z) : overMap (φ.comp ψ) = overMap φ ≫ overMap ψ :=
  Over.OverMorphism.ext (schemeMap_comp φ ψ)

theorem overMap_id : overMap (Map.id X) = 𝟙 _ :=
  Over.OverMorphism.ext schemeMap_id

/-- The scheme of a product is the product of the schemes. -/
instance : IsIso (lift (overMap (Map.fst X Y)) (overMap (Map.snd X Y))) := by
  have h : IsIso ((Over.forget (Spec (.of ℂ))).map
      (lift (overMap (Map.fst X Y)) (overMap (Map.snd X Y)))) := by
    show IsIso (lift (overMap (Map.fst X Y)) (overMap (Map.snd X Y))).left
    rw [Over.lift_left]
    exact inferInstanceAs (IsIso (prodHom X Y))
  exact isIso_of_reflects_iso _ (Over.forget (Spec (.of ℂ)))

/-- The multiplicative group over the complex numbers. -/
abbrev multiplicativeGroup : Over (Spec (.of ℂ)) :=
  (Spec (.of ℂ[T;T⁻¹])).asOver (Spec (.of ℂ))

theorem isIso_memberHom_torus : IsIso (memberHom torus PUnit.unit) :=
  isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by
    refine Eq.trans ?_ (iSup_member torus)
    exact (ciSup_unique (s := member torus)).symm)

/-- The torus as a group scheme. -/
def torusIso : multiplicativeGroup ≅ overScheme torus :=
  Over.isoMk (@asIso _ _ _ _ (memberHom torus PUnit.unit) isIso_memberHom_torus)
    (memberHom_toSpecComplex torus PUnit.unit)

omit hX hY in
/-- Morphisms with the same opens agree if they pull functions back alike. -/
theorem map_eq_of_app_eq {b : P → Q} {hb : Monotone b} {f g : ∀ U, Y.ring (b U) →ₐ[ℂ] X.ring U}
    {hf hf' hg hg'} (h : ∀ U x, f U x = g U x) :
    (⟨b, hb, f, hf, hf'⟩ : Map X Y) = ⟨b, hb, g, hg, hg'⟩ := by
  obtain rfl : f = g := funext fun U => AlgHom.ext (h U)
  rfl

omit hX hY in
/-- It is enough to compare them on homogeneous functions. -/
theorem map_eq_of_piece {b : P → Q} {hb : Monotone b} {f g : ∀ U, Y.ring (b U) →ₐ[ℂ] X.ring U}
    {hf hf' hg hg'} (h : ∀ U d, ∀ x ∈ Y.piece (b U) d, f U x = g U x) :
    (⟨b, hb, f, hf, hf'⟩ : Map X Y) = ⟨b, hb, g, hg, hg'⟩ :=
  map_eq_of_app_eq fun U x => by
    induction x using piece_induction with
    | hpiece d x hx => exact h U d x hx
    | hadd x y hx hy => rw [map_add, map_add, hx, hy]

omit hX hY hZ in
theorem lift_comp_fst (φ : Map X Y) (ψ : Map X Z) : (Map.lift φ ψ).comp (Map.fst Y Z) = φ :=
  map_eq_of_app_eq fun U x =>
    (Algebra.TensorProduct.lift_tmul (φ.app U) (ψ.app U) (fun _ _ => Commute.all _ _) x 1).trans
      (by rw [map_one, mul_one]; rfl)

omit hX hY hZ in
theorem lift_comp_snd (φ : Map X Y) (ψ : Map X Z) : (Map.lift φ ψ).comp (Map.snd Y Z) = ψ :=
  map_eq_of_app_eq fun U x =>
    (Algebra.TensorProduct.lift_tmul (φ.app U) (ψ.app U) (fun _ _ => Commute.all _ _) 1 x).trans
      (by rw [map_one, one_mul]; rfl)

/-- A morphism to the torus as a point of the multiplicative group. -/
def toGroup (a : Map Z torus) : overScheme Z ⟶ multiplicativeGroup :=
  overMap a ≫ torusIso.inv

variable (X) in
/-- The action of the multiplicative group on the glued scheme. -/
def smulHom : multiplicativeGroup ⊗ overScheme X ⟶ overScheme X :=
  torusIso.hom ▷ overScheme X ≫
    inv (lift (overMap (Map.fst torus X)) (overMap (Map.snd torus X))) ≫ overMap (actMap X)

/-- The action on points. -/
theorem lift_smulHom (a : Map Z torus) (x : Map Z X) :
    lift (toGroup a) (overMap x) ≫ smulHom X = overMap ((Map.lift a x).comp (actMap X)) := by
  have h : lift (toGroup a) (overMap x) ≫ torusIso.hom ▷ overScheme X =
      overMap (Map.lift a x) ≫ lift (overMap (Map.fst torus X)) (overMap (Map.snd torus X)) := by
    rw [lift_whiskerRight, comp_lift, ← overMap_comp, ← overMap_comp, lift_comp_fst, lift_comp_snd,
      toGroup, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [smulHom, ← Category.assoc, h, Category.assoc, IsIso.hom_inv_id_assoc, overMap_comp]

open WithConv

omit hZ in
/-- A morphism to the torus, on the functions of an open. -/
def torusApp (a : Map Z torus) (U : S) : WithConv (ℂ[T;T⁻¹] →ₐ[ℂ] Z.ring U) :=
  toConv (a.app U)

omit hZ in
theorem torusApp_mem_piece (a : Map Z torus) {U : S} (x : ℂ[T;T⁻¹]) :
    torusApp a U x ∈ Z.piece U 0 :=
  a.app_mem_piece (mem_piece_torus x)

omit hZ in
theorem res_comp_torusApp (a : Map Z torus) {U V : S} (h : U ≤ V) :
    (Z.res h).comp (torusApp a U).ofConv = (torusApp a V).ofConv :=
  AlgHom.ext fun x => a.natural h x

omit hZ in
theorem convMul_mem_piece {U : S} {a b : WithConv (ℂ[T;T⁻¹] →ₐ[ℂ] Z.ring U)}
    (ha : ∀ x, a x ∈ Z.piece U 0) (hb : ∀ x, b x ∈ Z.piece U 0) (x : ℂ[T;T⁻¹]) :
    (a * b) x ∈ Z.piece U 0 := by
  rw [AlgHom.convMul_apply]
  induction Coalgebra.comul (R := ℂ) x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul y z =>
    have h := mul_mem_piece (ha y) (hb z)
    rw [add_zero] at h
    rw [Algebra.TensorProduct.lift_tmul]
    exact h
  | add s t hs ht => rw [map_add]; exact add_mem hs ht

omit hZ in
/-- A map from the functions on the torus to functions of weight zero is equivariant. -/
theorem equivariant_of_mem_piece_zero {U : S} (a : ℂ[T;T⁻¹] →ₐ[ℂ] Z.ring U)
    (ha : ∀ x, a x ∈ Z.piece U 0) (x : ℂ[T;T⁻¹]) :
    Z.coaction U (a x) = eval₂ (C.comp a.toRingHom) (unitT (Z.ring U)) (C x) := by
  rw [(mem_piece _).1 (ha x), T_zero, mul_one, eval₂_C]
  rfl

/-- The product of two morphisms to the torus. -/
def mulPoint (a b : Map Z torus) : Map Z torus where
  base _ := PUnit.unit
  base_monotone := monotone_const
  app U := (torusApp a U * torusApp b U).ofConv
  natural {U V} h f := by
    have h1 := AlgHom.comp_convMul_distrib (Z.res h) (torusApp a U) (torusApp b U)
    rw [res_comp_torusApp, res_comp_torusApp] at h1
    exact DFunLike.congr_fun h1 f
  equivariant _ f := equivariant_of_mem_piece_zero _
    (convMul_mem_piece (torusApp_mem_piece a) (torusApp_mem_piece b)) f

/-- The constant morphism to the torus with value one. -/
def onePoint (Z : GradedRingDiagram S) : Map Z torus where
  base _ := PUnit.unit
  base_monotone := monotone_const
  app U := (1 : WithConv (ℂ[T;T⁻¹] →ₐ[ℂ] Z.ring U)).ofConv
  natural {U V} h f := (Z.res h).commutes _
  equivariant U f := equivariant_of_mem_piece_zero _ (fun x => by
    show algebraMap ℂ (Z.ring U) _ ∈ _
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (one_mem_piece U)) f

variable (Z) in
/-- A member of the cover, over the complex numbers. -/
def memberOver (U : S) :
    (Spec (.of (Z.ring U))).asOver (Spec (.of ℂ)) ⟶ overScheme Z :=
  Over.homMk (memberHom Z U) (memberHom_toSpecComplex Z U)

theorem hom_ext_memberOver {W : Over (Spec (.of ℂ))} {f g : overScheme Z ⟶ W}
    (h : ∀ U, memberOver Z U ≫ f = memberOver Z U ≫ g) : f = g :=
  Over.OverMorphism.ext (hom_ext_member fun U => congrArg (fun k => k.left) (h U))

theorem memberOver_toGroup (a : Map Z torus) (U : S) :
    memberOver Z U ≫ toGroup a = Spec.mapMulEquiv (torusApp a U) := by
  refine (cancel_mono torusIso.hom).1 ?_
  rw [toGroup, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact Over.OverMorphism.ext (memberHom_schemeMap a U)

theorem toGroup_mulPoint (a b : Map Z torus) : toGroup (mulPoint a b) = toGroup a * toGroup b :=
  hom_ext_memberOver fun U => by
    rw [MonObj.comp_mul, memberOver_toGroup, memberOver_toGroup, memberOver_toGroup, ← map_mul]
    rfl

theorem toGroup_onePoint : toGroup (onePoint Z) = 1 :=
  hom_ext_memberOver fun U => by
    rw [MonObj.comp_one, memberOver_toGroup, ← map_one Spec.mapMulEquiv]
    rfl

omit hX hZ in
/-- An element `t` of the group multiplies a function of weight `d` by `t ^ (-d)`. -/
theorem lift_comp_actMap_app (a : Map Z torus) (x : Map Z X) {U : S} {d : ℤ}
    {f : X.ring (x.base U)} (hf : f ∈ X.piece (x.base U) d) :
    ((Map.lift a x).comp (actMap X)).app U f = torusApp a U (T (-d)) * x.app U f := by
  show Algebra.TensorProduct.lift (a.app U) (x.app U) (fun _ _ => Commute.all _ _)
    (actHom X (x.base U) f) = _
  rw [actHom_of_mem_piece hf]
  exact Algebra.TensorProduct.lift_tmul _ _ _ _ _

omit hX in
theorem lift_onePoint_comp_actMap :
    (Map.lift (onePoint X) (Map.id X)).comp (actMap X) = Map.id X :=
  map_eq_of_piece fun U d f hf => by
    refine (lift_comp_actMap_app (onePoint X) (Map.id X) (U := U) hf).trans ?_
    have h : torusApp (onePoint X) U (T (-d)) = 1 := by
      show algebraMap ℂ (X.ring U) (Coalgebra.counit (T (-d) : ℂ[T;T⁻¹])) = 1
      rw [counit_T, map_one]
    rw [h, one_mul]
    rfl

omit hX hZ in
theorem lift_mulPoint_comp_actMap (a b : Map Z torus) (x : Map Z X) :
    (Map.lift (mulPoint a b) x).comp (actMap X) =
      (Map.lift a ((Map.lift b x).comp (actMap X))).comp (actMap X) :=
  map_eq_of_piece fun U d f hf => by
    refine (lift_comp_actMap_app (mulPoint a b) x (U := U) hf).trans (Eq.trans ?_
      (lift_comp_actMap_app a ((Map.lift b x).comp (actMap X)) (U := U) hf).symm)
    have h : torusApp (mulPoint a b) U (T (-d)) =
        torusApp a U (T (-d)) * torusApp b U (T (-d)) := by
      show (torusApp a U * torusApp b U) (T (-d)) = _
      rw [AlgHom.convMul_apply, comul_T]
      exact Algebra.TensorProduct.lift_tmul _ _ _ _ _
    rw [h, mul_assoc]
    exact congrArg (torusApp a U (T (-d)) * ·) (lift_comp_actMap_app b x hf).symm

theorem one_smulHom : η ▷ overScheme X ≫ smulHom X = (λ_ (overScheme X)).hom := by
  refine (cancel_epi (λ_ (overScheme X)).inv).1 ?_
  have h : (λ_ (overScheme X)).inv ≫ η[multiplicativeGroup] ▷ overScheme X =
      lift (toGroup (onePoint X)) (overMap (Map.id X)) := by
    have h1 : (λ_ (overScheme X)).inv = lift (toUnit (overScheme X)) (𝟙 (overScheme X)) :=
      CartesianMonoidalCategory.hom_ext _ _ (toUnit_unique _ _) (by simp)
    rw [toGroup_onePoint, overMap_id, Hom.one_def, h1, lift_whiskerRight]
  rw [Iso.inv_hom_id, ← Category.assoc, h, lift_smulHom, lift_onePoint_comp_actMap, overMap_id]

/-- Two factors of the torus and the glued scheme. -/
theorem isIso_lift_lift : IsIso (lift
    (lift (toGroup ((Map.fst (torus.prod torus) X).comp (Map.fst torus torus)))
      (toGroup ((Map.fst (torus.prod torus) X).comp (Map.snd torus torus))))
    (overMap (Map.snd (torus.prod torus) X))) := by
  have h : lift (lift (toGroup ((Map.fst (torus.prod torus) X).comp (Map.fst torus torus)))
      (toGroup ((Map.fst (torus.prod torus) X).comp (Map.snd torus torus))))
        (overMap (Map.snd (torus.prod torus) X)) =
      lift (overMap (Map.fst (torus.prod torus) X)) (overMap (Map.snd (torus.prod torus) X)) ≫
        (lift (overMap (Map.fst torus torus)) (overMap (Map.snd torus torus)) ≫
          (torusIso.inv ⊗ₘ torusIso.inv)) ▷ overScheme X := by
    rw [lift_whiskerRight, lift_map, comp_lift, toGroup, toGroup, overMap_comp, overMap_comp,
      Category.assoc, Category.assoc]
  rw [h]
  infer_instance

theorem mul_smulHom : μ ▷ overScheme X ≫ smulHom X =
    (α_ multiplicativeGroup multiplicativeGroup (overScheme X)).hom ≫
      multiplicativeGroup ◁ smulHom X ≫ smulHom X := by
  have := isIso_lift_lift (X := X)
  refine (cancel_epi (lift
    (lift (toGroup ((Map.fst (torus.prod torus) X).comp (Map.fst torus torus)))
      (toGroup ((Map.fst (torus.prod torus) X).comp (Map.snd torus torus))))
    (overMap (Map.snd (torus.prod torus) X)))).1 ?_
  rw [← Category.assoc, ← Category.assoc, lift_whiskerRight, lift_lift_associator_hom,
    ← Category.assoc, lift_whiskerLeft, lift_smulHom, lift_smulHom, ← Hom.mul_def,
    ← toGroup_mulPoint, lift_smulHom, lift_mulPoint_comp_actMap]

/-- **The multiplicative group acts on the glued scheme.** -/
instance : ModObj multiplicativeGroup (overScheme X) where
  smul := smulHom X
  one_smul := one_smulHom
  mul_smul := mul_smulHom

/-- A map of algebras as a morphism of affine schemes over the complex numbers. -/
def specOver {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (f : A →ₐ[ℂ] B) :
    (Spec (.of B)).asOver (Spec (.of ℂ)) ⟶ (Spec (.of A)).asOver (Spec (.of ℂ)) :=
  (Spec.map (CommRingCat.ofHom f.toRingHom)).asOver _

theorem specOver_comp {A B B' : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [CommRing B'] [Algebra ℂ B'] (f : A →ₐ[ℂ] B) (g : B →ₐ[ℂ] B') :
    specOver (g.comp f) = specOver g ≫ specOver f :=
  Over.OverMorphism.ext (show Spec.map (CommRingCat.ofHom (g.comp f).toRingHom) =
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.map (CommRingCat.ofHom f.toRingHom) by
      rw [← Spec.map_comp]; rfl)

theorem memberOver_overMap (φ : Map Z X) (U : S) :
    memberOver Z U ≫ overMap φ = specOver (φ.app U) ≫ memberOver X (φ.base U) :=
  Over.OverMorphism.ext (memberHom_schemeMap φ U)

omit hX in
theorem lift_fst_snd_comp_actMap :
    (Map.lift (Map.fst torus X) (Map.snd torus X)).comp (actMap X) = actMap X :=
  map_eq_of_piece fun U d f hf => by
    refine (lift_comp_actMap_app (Map.fst torus X) (Map.snd torus X) (U := U) hf).trans
      (Eq.trans ?_ (actHom_of_mem_piece hf).symm)
    exact (Algebra.TensorProduct.tmul_mul_tmul (R := ℂ) (T (-d) : ℂ[T;T⁻¹]) 1 1 f).trans
      (congrArg₂ (fun a b => a ⊗ₜ[ℂ] b) (mul_one _) (one_mul f))

/-- **The members are stable**: on a point of the member `U` with values in `A` an element `t` of
the group acts by the action on the functions. -/
theorem lift_specOver_smulHom {A : Type} [CommRing A] [Algebra ℂ A] (t : ℂ[T;T⁻¹] →ₐ[ℂ] A) {U : P}
    (x : X.ring U →ₐ[ℂ] A) :
    lift (specOver t) (specOver x ≫ memberOver X U) ≫ smulHom X =
      specOver ((Algebra.TensorProduct.productMap t x).comp (actHom X U)) ≫ memberOver X U := by
  let w := Algebra.TensorProduct.productMap t x
  let m : (Spec (.of (ℂ[T;T⁻¹] ⊗[ℂ] X.ring U))).asOver (Spec (.of ℂ)) ⟶
    overScheme (torus.prod X) := memberOver (torus.prod X) (PUnit.unit, U)
  have h1 : specOver t = (specOver w ≫ m) ≫ toGroup (Map.fst torus X) := by
    have h : m ≫ toGroup (Map.fst torus X) =
        specOver (Algebra.TensorProduct.includeLeft : ℂ[T;T⁻¹] →ₐ[ℂ] ℂ[T;T⁻¹] ⊗[ℂ] X.ring U) :=
      memberOver_toGroup (Map.fst torus X) (PUnit.unit, U)
    rw [Category.assoc, h, ← specOver_comp, Algebra.TensorProduct.productMap_left]
  have h2 : specOver x ≫ memberOver X U = (specOver w ≫ m) ≫ overMap (Map.snd torus X) := by
    have h : m ≫ overMap (Map.snd torus X) =
        specOver (Algebra.TensorProduct.includeRight : X.ring U →ₐ[ℂ] ℂ[T;T⁻¹] ⊗[ℂ] X.ring U) ≫
          memberOver X U := memberOver_overMap (Map.snd torus X) (PUnit.unit, U)
    rw [Category.assoc, h, ← Category.assoc, ← specOver_comp,
      Algebra.TensorProduct.productMap_right]
  have h3 : m ≫ overMap (actMap X) = specOver (actHom X U) ≫ memberOver X U :=
    memberOver_overMap (actMap X) (PUnit.unit, U)
  rw [h1, h2, ← comp_lift, Category.assoc, lift_smulHom, lift_fst_snd_comp_actMap, Category.assoc,
    h3, ← Category.assoc, ← specOver_comp]

end FurtherTheory.EquivariantSheaf

end
