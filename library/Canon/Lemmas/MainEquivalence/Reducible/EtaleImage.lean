import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.OperatorExtension

/-!
# Direct images of modules over the operators along étale maps

Differential operators extend along an étale map of algebras, so a module over the operators of the
larger algebra is one over those of the smaller algebra: its direct image. This functor is right
adjoint to inverse image.

## Main definitions

* `SatakeTheory.MainEquivalence.etaleImage`: the direct image.
* `SatakeTheory.MainEquivalence.inverseImageAdjunction`: the adjunction.

## Main results

* `SatakeTheory.MainEquivalence.isLocalizedModule_unit`: the unit of the adjunction is the map of a
  module to its fractions.
-/

universe u

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.SmoothCrystals
open SatakeTheory.CoarseFunctor.Spencer
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

attribute [local instance] functionsModule

variable {k A B : Type u} [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B] [Algebra.FormallyEtale A B]

variable (k A B) in
/-- The direct image of modules over the operators along an étale map of algebras. -/
abbrev etaleImage :
    ModuleCat.{u} (differentialOperators k B) ⥤ ModuleCat.{u} (differentialOperators k A) :=
  ModuleCat.restrictScalars (extendOperator k A B)

variable (A) in
/-- The elements of a direct image. -/
def etaleImageEquiv (N : ModuleCat.{u} (differentialOperators k B)) :
    (etaleImage k A B).obj N ≃+ N :=
  AddEquiv.refl N

/-- Operators act on a direct image through their extensions. -/
theorem etaleImageEquiv_smul (N : ModuleCat.{u} (differentialOperators k B))
    (P : differentialOperators k A) (x : (etaleImage k A B).obj N) :
    etaleImageEquiv A N (P • x) = extendOperator k A B P • etaleImageEquiv A N x :=
  rfl

/-- The extension of the multiplication with a function. -/
theorem extendOperator_mulOperator (a : A) :
    extendOperator k A B (mulOperator a) = mulOperator (algebraMap A B a) :=
  extendOperator_eq fun r => (map_mul (algebraMap A B) a r).symm

/-- Functions act on a direct image through the algebra. -/
theorem etaleImageEquiv_functions_smul (N : ModuleCat.{u} (differentialOperators k B)) (a : A)
    (x : (etaleImage k A B).obj N) :
    etaleImageEquiv A N (a • x) = algebraMap A B a • etaleImageEquiv A N x :=
  congrArg (· • etaleImageEquiv A N x) (extendOperator_mulOperator (k := k) (B := B) a)

variable [∀ n, Module.Finite A (PrincipalParts k A n)]
  [∀ n, Module.Projective A (PrincipalParts k A n)]
  {M : ModuleCat.{u} (differentialOperators k A)} {N : ModuleCat.{u} (differentialOperators k B)}

omit M N in
/-- Operators of an étale algebra are sums of multiples of extensions. -/
theorem operator_induction {p : differentialOperators k B → Prop}
    (add : ∀ θ θ', p θ → p θ' → p (θ + θ'))
    (mul : ∀ (b : B) P, p (mulOperator b * extendOperator k A B P)) (θ) : p θ := by
  have h (t : B ⊗[A] operators k A A) : ∃ η : differentialOperators k B,
      (∀ r, η.1 (algebraMap A B r) = contract k A B t r) ∧ p η := by
    induction t using TensorProduct.induction_on with
    | zero =>
      have h := mul 0 0
      rw [map_zero, zero_mul] at h
      exact ⟨0, fun r => rfl, h⟩
    | add t t' ht ht' =>
      obtain ⟨η, hη, h⟩ := ht
      obtain ⟨η', hη', h'⟩ := ht'
      exact ⟨η + η', fun r => (congrArg₂ (· + ·) (hη r) (hη' r)).trans
        (LinearMap.congr_fun (map_add (contract k A B) t t') r).symm, add _ _ h h'⟩
    | tmul b Q =>
      refine ⟨_, fun r => ?_, mul b ⟨Q.1, (mem_operators k A A).1 Q.2⟩⟩
      rw [contractOn_tmul, Algebra.smul_def, mul_comm]
      exact congrArg (b * ·) (extendOperator_algebraMap _ r)
  have hA := restrictOperator_bijOn_operators (k := k) (R := A) (S := B) (N := B)
  obtain ⟨t, ht⟩ := (contract_bijective k A B).2.ge (hA.mapsTo ((mem_operators k B B).2 θ.2))
  obtain ⟨η, hη, h⟩ := h t
  have hηθ : η = θ := Subtype.ext <| hA.injOn ((mem_operators k B B).2 η.2)
    ((mem_operators k B B).2 θ.2) (LinearMap.ext fun r => (hη r).trans (LinearMap.congr_fun ht r))
  exact hηθ ▸ h

omit [Algebra.FormallyEtale A B] in
/-- A multiple of a restriction is a pure tensor. -/
theorem mulOperator_smul_toInverseImage (b : B) (m : M) :
    (mulOperator b : differentialOperators k B) • toInverseImage B M m =
      (inverseImageFunctions M).symm (b ⊗ₜ[A] m) := by
  refine (inverseImageFunctions M).injective
    (((inverseImageFunctions M).map_smul b (toInverseImage B M m)).trans ?_)
  rw [LinearEquiv.apply_symm_apply]
  change b • ((1 : B) ⊗ₜ[A] m) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

omit [Algebra.FormallyEtale A B] in
/-- Elements of an inverse image are sums of multiples of restrictions. -/
theorem inverseImage_induction {p : (inverseImage k A B).obj M → Prop}
    (add : ∀ x y, p x → p y → p (x + y))
    (smul : ∀ (b : B) m, p ((mulOperator b : differentialOperators k B) • toInverseImage B M m))
    (x : (inverseImage k A B).obj M) : p x := by
  obtain ⟨y, rfl⟩ := (inverseImageFunctions M).symm.surjective x
  induction y using TensorProduct.induction_on with
  | zero =>
    have h := smul 0 0
    rwa [mulOperator_smul_toInverseImage, TensorProduct.zero_tmul] at h
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy
  | tmul b m => rw [← mulOperator_smul_toInverseImage]; exact smul b m

/-- The restriction of a map out of an inverse image. -/
def restrictMap (g : (inverseImage k A B).obj M ⟶ N) : M ⟶ (etaleImage k A B).obj N :=
  ModuleCat.ofHom (X := M) (Y := (etaleImage k A B).obj N)
    { toFun := fun m => g.hom (toInverseImage B M m)
      map_add' := fun x y => by rw [map_add]; exact map_add g.hom _ _
      map_smul' := fun P x => by
        rw [toInverseImage_smul]
        exact g.hom.map_smul _ _ }

/-- The extension of a map to the inverse image, as an additive map. -/
def extendAdd (g : M ⟶ (etaleImage k A B).obj N) : (inverseImage k A B).obj M →+ N :=
  (TensorProduct.liftAddHom (R := A) (M := B) (N := M) (P := N)
    (AddMonoidHom.mk' (fun b => AddMonoidHom.mk'
        (fun m => (mulOperator b : differentialOperators k B) • etaleImageEquiv A N (g.hom m))
        fun x y => by rw [map_add, map_add, smul_add]) fun b b' => by
      ext m
      exact (congrArg (· • etaleImageEquiv A N (g.hom m)) (map_add mulOperator b b')).trans
        (add_smul _ _ _)) fun a b m => by
    have h : g.hom (a • m) = (mulOperator a : differentialOperators k A) • g.hom m :=
      g.hom.map_smul (mulOperator a) m
    change (mulOperator (a • b) : differentialOperators k B) • etaleImageEquiv A N (g.hom m) =
      (mulOperator b : differentialOperators k B) • etaleImageEquiv A N (g.hom (a • m))
    rw [h, etaleImageEquiv_smul, extendOperator_mulOperator, ← mul_smul, ← map_mul, mul_comm,
      Algebra.smul_def]).comp (toTensor M)

/-- The extension on multiples of restrictions. -/
theorem extendAdd_smul (g : M ⟶ (etaleImage k A B).obj N) (b : B) (m : M) :
    extendAdd g ((mulOperator b : differentialOperators k B) • toInverseImage B M m) =
      (mulOperator b : differentialOperators k B) • etaleImageEquiv A N (g.hom m) := by
  rw [mulOperator_smul_toInverseImage]
  rfl

/-- The extension on restrictions. -/
theorem extendAdd_toInverseImage (g : M ⟶ (etaleImage k A B).obj N) (m : M) :
    extendAdd g (toInverseImage B M m) = etaleImageEquiv A N (g.hom m) := by
  have h := extendAdd_smul g 1 m
  rwa [map_one, one_smul, one_smul] at h

/-- The extension of a map to the inverse image is linear over the operators. -/
theorem extendAdd_operator_smul (g : M ⟶ (etaleImage k A B).obj N) (P : differentialOperators k B)
    (x : (inverseImage k A B).obj M) : extendAdd g (P • x) = P • extendAdd g x := by
  have key (θ : differentialOperators k B) (m : M) :
      extendAdd g (θ • toInverseImage B M m) = θ • etaleImageEquiv A N (g.hom m) := by
    refine operator_induction (A := A) (p := fun θ => extendAdd g (θ • toInverseImage B M m) =
      θ • etaleImageEquiv A N (g.hom m)) (fun θ θ' h h' => ?_) (fun b Q => ?_) θ
    · rw [add_smul, map_add, h, h', add_smul]
    · rw [mul_smul, ← toInverseImage_smul, extendAdd_smul, mul_smul, ← etaleImageEquiv_smul,
        map_smul]
  induction x using inverseImage_induction with
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | smul b m => rw [extendAdd_smul, ← mul_smul, ← mul_smul, key]

variable (k A B) in
/-- **Maps from an inverse image along an étale map** to a module over the operators are maps to the
direct image of this module. -/
def inverseImageAdjunction : inverseImage k A B ⊣ etaleImage k A B :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M N =>
        { toFun := restrictMap
          invFun := fun g => ModuleCat.ofHom (X := (inverseImage k A B).obj M) (Y := N)
            { extendAdd g with map_smul' := extendAdd_operator_smul g }
          left_inv := fun f => by
            refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
            change extendAdd (restrictMap f) x = f.hom x
            induction x using inverseImage_induction with
            | add x y hx hy => rw [map_add, map_add, hx, hy]
            | smul b m => rw [extendAdd_smul, map_smul]; rfl
          right_inv := fun g => ModuleCat.hom_ext (LinearMap.ext fun m =>
            extendAdd_toInverseImage g m) }
      homEquiv_naturality_left_symm := fun {M M' N} f g => by
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        change extendAdd (f ≫ g) x = extendAdd g (((inverseImage k A B).map f).hom x)
        induction x using inverseImage_induction with
        | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
        | smul b m =>
          rw [extendAdd_smul, map_smul]
          exact (extendAdd_smul g b (f.hom m)).symm
      homEquiv_naturality_right := fun _ _ => rfl }

variable (B M) in
/-- The direct image of an inverse image over functions. -/
def etaleImageInverseImage :
    (etaleImage k A B).obj ((inverseImage k A B).obj M) ≃ₗ[A] B ⊗[A] M :=
  { (etaleImageEquiv A _).trans (inverseImageFunctions M).toAddEquiv with
    map_smul' := fun a x => by
      change inverseImageFunctions M (etaleImageEquiv A _ (a • x)) =
        a • inverseImageFunctions M (etaleImageEquiv A _ x)
      rw [etaleImageEquiv_functions_smul, map_smul, algebraMap_smul] }

/-- Along a localisation the unit of the adjunction is the map of a module to its fractions. -/
theorem isLocalizedModule_unit (S : Submonoid A) [IsLocalization S B]
    (M : ModuleCat.{u} (differentialOperators k A)) :
    IsLocalizedModule S (functionsMap ((inverseImageAdjunction k A B).unit.app M)) := by
  have h := (isLocalizedModule_iff_isBaseChange S B (TensorProduct.mk A B M 1)).2
    (TensorProduct.isBaseChange A M B)
  exact IsLocalizedModule.of_linearEquiv S (TensorProduct.mk A B M 1)
    (etaleImageInverseImage B M).symm

/-- Along a localisation direct images are full: maps that are linear over the smaller ring of
operators are so over the larger one. -/
theorem full_etaleImage (S : Submonoid A) [IsLocalization S B] : (etaleImage k A B).Full where
  map_surjective {N N'} g := by
    let v : N →+ N' := g.hom.toAddMonoidHom
    have hv (P : differentialOperators k A) (x : N) :
        v (extendOperator k A B P • x) = extendOperator k A B P • v x := g.hom.map_smul P x
    have hB (b : B) (x : N) : v ((mulOperator b : differentialOperators k B) • x) =
        (mulOperator b : differentialOperators k B) • v x := by
      obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj S b
      refine (((IsLocalization.map_units B s).map (mulOperator (k := k))).smul_left_cancel).1 ?_
      rw [← mul_smul, ← map_mul, mul_comm, h, ← extendOperator_mulOperator, ← hv,
        extendOperator_mulOperator, ← mul_smul, ← map_mul, mul_comm, h,
        ← extendOperator_mulOperator, hv]
    refine ⟨ModuleCat.ofHom (X := N) (Y := N') { v with map_smul' := fun P x => ?_ }, rfl⟩
    refine operator_induction (A := A) (p := fun P => ∀ x, v (P • x) = P • v x)
      (fun P P' h h' x => ?_) (fun b P x => ?_) P x
    · rw [add_smul, map_add, h, h', add_smul]
    · rw [mul_smul, hB, hv, mul_smul]

end SatakeTheory.MainEquivalence

end
