import Canon.Lemmas.RefinedNotions.SatakeTorus.DirectImageToPoint
import Canon.Lemmas.StatementNotions.SatakeTorus.ConvolutionIdentity

/-!
# De Rham cohomology carries convolution to the tensor product

For equivariant D-modules `A` and `B` on the affine Grassmannian of a torus the de Rham cohomology
of the convolution `A ⋆ B` is the tensor product of those of `A` and `B`: the value `v` of `A` at a
rational point `a` and the value `w` of `B` at `b` give the value `v ⋆ w` of `A ⋆ B` at `a + b`.

## Main results

* `RefinedNotions.TorusDModule.existsUnique_rational_factor`: the convolutions of the values at the
  rational points are universal.
* `RefinedNotions.TorusDModule.faithful_deRhamCohomology` and
  `RefinedNotions.TorusDModule.reflectsIsomorphisms_deRhamCohomology`: de Rham cohomology is faithful
  and reflects isomorphisms.
* `RefinedNotions.TorusDModule.exists_monoidal_deRhamCohomology`: de Rham cohomology is a monoidal
  functor for every convolution.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory Limits LanglandsStatement
open StatementNotions.SatakeTorus
open scoped TensorProduct

namespace RefinedNotions.TorusDModule

section Coproducts

variable {R : Type u} [CommRing R] {ι κ : Type u} {X : ι → ModuleCat.{u} R}
  {Y : κ → ModuleCat.{u} R} {P : ModuleCat.{u} R}

/-- The element of a coproduct of modules given by an element of a summand. -/
abbrev inSummand (X : ι → ModuleCat.{u} R) (i : ι) : X i →ₗ[R] (∐ X : ModuleCat.{u} R) :=
  (Sigma.ι X i).hom

/-- The linear map out of a coproduct of modules given on the summands. -/
def sigmaLift {N : Type u} [AddCommGroup N] [Module R N] (f : ∀ i, X i →ₗ[R] N) :
    (∐ X : ModuleCat.{u} R) →ₗ[R] N :=
  (Sigma.desc fun i => ModuleCat.ofHom (f i)).hom

theorem sigmaLift_apply {N : Type u} [AddCommGroup N] [Module R N] (f : ∀ i, X i →ₗ[R] N) (i : ι)
    (x : X i) : sigmaLift f (inSummand X i x) = f i x :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (Sigma.ι_desc (fun i => ModuleCat.ofHom (f i)) i)) x

/-- Linear maps out of a coproduct of modules agree when they do on the summands. -/
theorem sigma_ext {N : Type u} [AddCommGroup N] [Module R N]
    {f g : (∐ X : ModuleCat.{u} R) →ₗ[R] N}
    (h : ∀ i x, f (inSummand X i x) = g (inSummand X i x)) : f = g :=
  congrArg ModuleCat.Hom.hom (Sigma.hom_ext (ModuleCat.ofHom f) (ModuleCat.ofHom g) fun i =>
    ModuleCat.hom_ext (LinearMap.ext (h i)))

/-- The bilinear map out of two coproducts of modules given on the summands. -/
def sigmaBilinear (q : ∀ i j, X i →ₗ[R] Y j →ₗ[R] P) :
    (∐ X : ModuleCat.{u} R) →ₗ[R] (∐ Y : ModuleCat.{u} R) →ₗ[R] P :=
  sigmaLift fun i => (sigmaLift fun j => (q i j).flip).flip

theorem sigmaBilinear_apply (q : ∀ i j, X i →ₗ[R] Y j →ₗ[R] P) (i : ι) (j : κ) (x : X i)
    (y : Y j) : sigmaBilinear q (inSummand X i x) (inSummand Y j y) = q i j x y :=
  (LinearMap.congr_fun (sigmaLift_apply _ i x) _).trans
    (LinearMap.congr_fun (sigmaLift_apply (fun j => (q i j).flip) j y) x)

open scoped Classical in
/-- The projection of a coproduct of modules to a summand. -/
def toSummand (X : ι → ModuleCat.{u} R) (i : ι) : (∐ X : ModuleCat.{u} R) →ₗ[R] X i :=
  sigmaLift fun j => if hj : j = i then hj ▸ LinearMap.id else 0

theorem toSummand_same (i : ι) (x : X i) : toSummand X i (inSummand X i x) = x :=
  (sigmaLift_apply _ i x).trans (by rw [dif_pos rfl]; rfl)

theorem toSummand_of_ne {i j : ι} (h : j ≠ i) (x : X j) : toSummand X i (inSummand X j x) = 0 :=
  (sigmaLift_apply _ j x).trans (by rw [dif_neg h]; rfl)

/-- A summand embeds into a coproduct of modules. -/
theorem injective_inSummand (i : ι) : Function.Injective (inSummand X i) :=
  Function.LeftInverse.injective (toSummand_same i)

/-- A coproduct of modules with one summand that is not zero is that summand. -/
theorem bijective_inSummand (i : ι) (h : ∀ j, j ≠ i → Subsingleton (X j)) :
    Function.Bijective (inSummand X i) := by
  refine ⟨injective_inSummand i, LinearMap.range_eq_top.1 ?_⟩
  rw [← Submodule.ker_mkQ (LinearMap.range (inSummand X i)), LinearMap.ker_eq_top]
  refine sigma_ext fun j x => (Submodule.Quotient.mk_eq_zero _).2 ?_
  by_cases hj : j = i
  · subst hj
    exact ⟨x, rfl⟩
  · have := h j hj
    rw [Subsingleton.elim x 0, map_zero]
    exact Submodule.zero_mem _

/-- Maps out of a tensor product of two coproducts of modules agree when they do on the tensors of
elements of summands. -/
theorem sigma_tensor_ext {f g : (∐ X : ModuleCat.{u} R) ⊗ (∐ Y : ModuleCat.{u} R) ⟶ P}
    (h : ∀ i j x y, f.hom (inSummand X i x ⊗ₜ[R] inSummand Y j y) =
      g.hom (inSummand X i x ⊗ₜ[R] inSummand Y j y)) : f = g :=
  ModuleCat.hom_ext <| TensorProduct.ext <| sigma_ext fun i x => sigma_ext fun j y => h i j x y

end Coproducts

section Universal

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The rational values of a map to an inverse image followed by a map of crystals. -/
theorem rationalOfMap_comp {A B C Y : Crystal (loopQuotient k (AddMonoidAlgebra k M))}
    (η : twistedCrystal A B ⟶ convolutionPullback C) (φ : C ⟶ Y) (a b : TorusGrassmannianPoints k M)
    (v : rationalValue A a) (w : rationalValue B b) :
    rationalOfMap (η ≫ (Crystal.inverseImage (convolutionMul k _)).map φ) a b v w =
      Crystal.valueMap φ (CommAlgCat.of k k) (constPoint _ (a + b)) (rationalOfMap η a b v w) := by
  have key : ∀ {z z' : DRPoint k M (CommAlgCat.of k k)} (hz : z = z')
      (c : C.value (CommAlgCat.of k k) z), Y.congr hz (Crystal.valueMap φ (CommAlgCat.of k k) z c) =
        Crystal.valueMap φ (CommAlgCat.of k k) z' (C.congr hz c) := by
    rintro z _ rfl c
    rfl
  exact key (totalPoint_rationalTwisted a b) _

variable [IsAlgClosed k] [CharZero k] {A B C : TorusDModule k M} (c : ConvolutionProduct A B C)

/-- Bilinear maps at the rational points factor through the convolution by a map of crystals. -/
theorem exists_rational_factor {Y : Crystal (loopQuotient k (AddMonoidAlgebra k M))}
    (q : RationalBilinear A.crystal B.crystal Y) :
    ∃ φ : C.crystal ⟶ Y, ∀ a b v w,
      Crystal.valueMap φ (CommAlgCat.of k k) (constPoint _ (a + b)) (c.rational a b v w) =
        q a b v w := by
  let T := twistedTensor A.crystal B.equivariance
  let φ : C.crystal ⟶ Y := c.directImage.homEquiv.symm (c.twisted.compare T ≫ rationalUnit q)
  have hφ : (T.compare c.twisted ≫ c.directImage.homEquiv (𝟙 C.crystal)) ≫
      (Crystal.inverseImage (convolutionMul k _)).map φ = rationalUnit q := by
    have h := c.directImage.homEquiv.apply_symm_apply (c.twisted.compare T ≫ rationalUnit q)
    rw [c.directImage.homEquiv_eq] at h
    exact (Category.assoc _ _ _).trans ((congrArg (T.compare c.twisted ≫ ·) h).trans
      ((T.comparison c.twisted).hom_inv_id_assoc _))
  refine ⟨φ, fun a b v w => (rationalOfMap_comp _ φ a b v w).symm.trans
    ((congrArg (fun η => rationalOfMap η a b v w) hφ).trans ?_)⟩
  have h := rationalOfMap_rationalUnit q (𝟙 Y) a b v w
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

/-- **The convolutions of the values at the rational points are universal** among the bilinear maps
from the values of `A` and `B` at `a` and `b` to spaces that depend on `a + b`. -/
theorem existsUnique_rational_factor (W : TorusGrassmannianPoints k M → ModuleCat.{u} k)
    (q : ∀ a b, rationalValue A.crystal a →ₗ[k] rationalValue B.crystal b →ₗ[k] W (a + b)) :
    ∃! f : ∀ y, rationalValue C.crystal y →ₗ[k] W y, ∀ a b v w,
      f (a + b) (c.rational a b v w) = q a b v w := by
  obtain ⟨φ, hφ⟩ := exists_rational_factor c (Y := crystalOfFamily W) fun a b =>
    (q a b).compr₂ (familyValueEquiv W (a + b)).toLinearMap
  refine ⟨fun y => (familyValueEquiv W y).symm.toLinearMap ∘ₗ
    (Crystal.valueMap φ (CommAlgCat.of k k) (constPoint _ y)).hom, fun a b v w =>
      (congrArg (familyValueEquiv W (a + b)).symm (hφ a b v w)).trans
        ((familyValueEquiv W (a + b)).symm_apply_apply (q a b v w)), fun f hf => funext fun y => ?_⟩
  exact LinearMap.eqLocus_eq_top.1 <| c.eq_top_of_rational_mem (fun y => LinearMap.eqLocus (f y)
    ((familyValueEquiv W y).symm.toLinearMap ∘ₗ
      (Crystal.valueMap φ (CommAlgCat.of k k) (constPoint _ y)).hom)) (fun a b v w =>
        (hf a b v w).trans ((congrArg (familyValueEquiv W (a + b)).symm (hφ a b v w)).trans
          ((familyValueEquiv W (a + b)).symm_apply_apply (q a b v w))).symm) y

end Universal

section Kuenneth

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M]
  [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The class in de Rham cohomology of an element of the value at a rational point. -/
def cohomologyClass (A : TorusDModule k M) (y : TorusGrassmannianPoints k M) :
    rationalValue A.crystal y →ₗ[k] (deRhamCohomology k M).obj A :=
  inSummand (fun y => (TorusDModule.fibre y).obj A) y

variable {A B C : TorusDModule k M}

/-- Maps act on the classes in de Rham cohomology by their values. -/
theorem map_cohomologyClass (φ : A ⟶ B) (y : TorusGrassmannianPoints k M)
    (v : rationalValue A.crystal y) :
    ((deRhamCohomology k M).map φ).hom (cohomologyClass A y v) =
      cohomologyClass B y (Crystal.valueMap φ.1 (CommAlgCat.of k k) (constPoint _ y) v) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Limits.Sigma.ι_map
    (fun y => (TorusDModule.fibre y).map φ) y)) v

/-- Linear maps out of de Rham cohomology agree when they do on the classes. -/
theorem cohomology_ext {N : Type u} [AddCommGroup N] [Module k N]
    {f g : (deRhamCohomology k M).obj A →ₗ[k] N}
    (h : ∀ y v, f (cohomologyClass A y v) = g (cohomologyClass A y v)) : f = g :=
  sigma_ext h

/-- The value at a rational point embeds into de Rham cohomology. -/
theorem injective_cohomologyClass (A : TorusDModule k M) (y : TorusGrassmannianPoints k M) :
    Function.Injective (cohomologyClass A y) :=
  injective_inSummand y

/-- **De Rham cohomology is a faithful functor.** -/
instance faithful_deRhamCohomology : (deRhamCohomology k M).Faithful where
  map_injective {A B φ ψ} h := (rationalValues k M).map_injective <| ObjectProperty.hom_ext _ <|
    funext fun y => ModuleCat.hom_ext <| LinearMap.ext fun v => injective_cohomologyClass B y <|
      (map_cohomologyClass φ y v).symm.trans <| (congrArg (fun f => f.hom (cohomologyClass A y v))
        h).trans (map_cohomologyClass ψ y v)

/-- The part of a class in de Rham cohomology at a rational point. -/
def cohomologyPart (A : TorusDModule k M) (y : TorusGrassmannianPoints k M) :
    (deRhamCohomology k M).obj A →ₗ[k] rationalValue A.crystal y :=
  toSummand (fun y => (TorusDModule.fibre y).obj A) y

theorem cohomologyPart_class (y : TorusGrassmannianPoints k M) (v : rationalValue A.crystal y) :
    cohomologyPart A y (cohomologyClass A y v) = v :=
  toSummand_same y v

/-- Maps commute with the parts of classes. -/
theorem cohomologyPart_map (φ : A ⟶ B) (y : TorusGrassmannianPoints k M)
    (x : (deRhamCohomology k M).obj A) :
    cohomologyPart B y (((deRhamCohomology k M).map φ).hom x) =
      Crystal.valueMap φ.1 (CommAlgCat.of k k) (constPoint _ y) (cohomologyPart A y x) := by
  refine LinearMap.congr_fun (f := cohomologyPart B y ∘ₗ ((deRhamCohomology k M).map φ).hom)
    (g := (Crystal.valueMap φ.1 (CommAlgCat.of k k) (constPoint _ y)).hom ∘ₗ cohomologyPart A y)
    (cohomology_ext fun z v => ?_) x
  refine (congrArg (cohomologyPart B y) (map_cohomologyClass φ z v)).trans ?_
  by_cases hz : z = y
  · subst hz
    exact (toSummand_same z _).trans (congrArg (Crystal.valueMap φ.1 _ (constPoint _ z))
      (toSummand_same z v).symm)
  · exact (toSummand_of_ne hz _).trans ((congrArg (Crystal.valueMap φ.1 _ (constPoint _ y))
      (toSummand_of_ne hz v)).trans (map_zero (Crystal.valueMap φ.1 _ (constPoint _ y)).hom)).symm

/-- A map of D-modules whose values at the rational points are isomorphisms is one. -/
theorem isIso_of_isIso_values (φ : A ⟶ B) (h : ∀ y, IsIso ((TorusDModule.fibre y).map φ)) :
    IsIso φ := by
  let f (y : TorusGrassmannianPoints k M) : (TorusDModule.fibre y).obj B ⟶
      (TorusDModule.fibre y).obj A := inv ((TorusDModule.fibre y).map φ)
  let ψ : B ⟶ A := homOfValues f
  have hψ (y : TorusGrassmannianPoints k M) :
      (TorusDModule.fibre y).map ψ = inv ((TorusDModule.fibre y).map φ) := map_homOfValues f y
  refine ⟨ψ, Subtype.ext (crystalHom_ext _ fun y => ?_), Subtype.ext (crystalHom_ext _ fun y => ?_)⟩
  · exact (congrArg ((TorusDModule.fibre y).map φ ≫ ·) (hψ y)).trans (IsIso.hom_inv_id _)
  · exact (congrArg (· ≫ (TorusDModule.fibre y).map φ) (hψ y)).trans (IsIso.inv_hom_id _)

/-- **De Rham cohomology reflects isomorphisms.** -/
instance reflectsIsomorphisms_deRhamCohomology :
    (deRhamCohomology k M).ReflectsIsomorphisms where
  reflects {A B} φ _ := by
    have h : Function.Bijective ((deRhamCohomology k M).map φ).hom :=
      ConcreteCategory.bijective_of_isIso ((deRhamCohomology k M).map φ)
    refine isIso_of_isIso_values φ fun y =>
      (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun v w hvw => ?_, fun w => ?_⟩
    · refine injective_cohomologyClass A y (h.1 ?_)
      exact (map_cohomologyClass φ y v).trans ((congrArg (cohomologyClass B y) hvw).trans
        (map_cohomologyClass φ y w).symm)
    · obtain ⟨x, hx⟩ := h.2 (cohomologyClass B y w)
      exact ⟨cohomologyPart A y x, (cohomologyPart_map φ y x).symm.trans
        ((congrArg (cohomologyPart B y) hx).trans (cohomologyPart_class y w))⟩

/-- Maps out of a tensor product of de Rham cohomologies agree when they do on the tensors of
classes. -/
theorem cohomology_tensor_ext {P : ModuleCat.{u} k}
    {f g : (deRhamCohomology k M).obj A ⊗ (deRhamCohomology k M).obj B ⟶ P}
    (h : ∀ a b v w, f.hom (cohomologyClass A a v ⊗ₜ[k] cohomologyClass B b w) =
      g.hom (cohomologyClass A a v ⊗ₜ[k] cohomologyClass B b w)) : f = g :=
  sigma_tensor_ext h

variable (c : ConvolutionProduct A B C)

/-- The product in de Rham cohomology given by convolution. -/
def cohomologyProduct : (deRhamCohomology k M).obj A →ₗ[k] (deRhamCohomology k M).obj B →ₗ[k]
    (deRhamCohomology k M).obj C :=
  sigmaBilinear (X := fun y => (TorusDModule.fibre y).obj A)
    (Y := fun y => (TorusDModule.fibre y).obj B) fun a b =>
      (c.rational a b).compr₂ (cohomologyClass C (a + b))

theorem cohomologyProduct_class (a b : TorusGrassmannianPoints k M) (v : rationalValue A.crystal a)
    (w : rationalValue B.crystal b) :
    cohomologyProduct c (cohomologyClass A a v) (cohomologyClass B b w) =
      cohomologyClass C (a + b) (c.rational a b v w) :=
  sigmaBilinear_apply _ a b v w

/-- **The Künneth isomorphism**: de Rham cohomology carries a convolution product to the tensor
product. -/
theorem exists_kuennethIso :
    ∃ i : (deRhamCohomology k M).obj A ⊗ (deRhamCohomology k M).obj B ≅
        (deRhamCohomology k M).obj C, ∀ x y, i.hom.hom (x ⊗ₜ y) = cohomologyProduct c x y := by
  let T : ModuleCat.{u} k := (deRhamCohomology k M).obj A ⊗ (deRhamCohomology k M).obj B
  obtain ⟨f, hf, -⟩ := existsUnique_rational_factor c (fun _ => T) fun a b =>
    (TensorProduct.mk k _ _).compl₁₂ (cohomologyClass A a) (cohomologyClass B b)
  let inv : (deRhamCohomology k M).obj C →ₗ[k] T :=
    sigmaLift (X := fun y => (TorusDModule.fibre y).obj C) f
  have hinv (y) (v : rationalValue C.crystal y) : inv (cohomologyClass C y v) = f y v :=
    sigmaLift_apply (X := fun y => (TorusDModule.fibre y).obj C) f y v
  refine ⟨⟨ModuleCat.ofHom (TensorProduct.lift (cohomologyProduct c)), ModuleCat.ofHom inv,
    cohomology_tensor_ext fun a b v w => ?_, ModuleCat.hom_ext (cohomology_ext fun y v => ?_)⟩,
    fun x y => rfl⟩
  · exact (congrArg inv (cohomologyProduct_class c a b v w)).trans
      ((hinv _ _).trans (hf a b v w))
  · have h := (existsUnique_rational_factor c (fun _ => (deRhamCohomology k M).obj C) fun a b =>
      (c.rational a b).compr₂ (cohomologyClass C (a + b))).unique
        (y₁ := fun y => (TensorProduct.lift (cohomologyProduct c)) ∘ₗ f y)
        (y₂ := fun y => cohomologyClass C y) (fun a b v w => ?_) fun _ _ _ _ => rfl
    · exact (congrArg (TensorProduct.lift (cohomologyProduct c)) (hinv y v)).trans
        (LinearMap.congr_fun (congrFun h y) v)
    · exact (congrArg (TensorProduct.lift (cohomologyProduct c)) (hf a b v w)).trans
        (cohomologyProduct_class c a b v w)

/-- The class does not depend on how the rational point is written. -/
theorem cohomologyClass_congr {y y' : TorusGrassmannianPoints k M} (h : y = y')
    (v : rationalValue A.crystal y) :
    cohomologyClass A y' (A.crystal.congr (congrArg (constPoint _) h) v) =
      cohomologyClass A y v := by
  subst h
  rfl

/-- **The product of two classes is the class of their convolution.** -/
theorem cohomologyClass_mul {a b y : TorusGrassmannianPoints k M} (hy : a + b = y)
    {g : LoopGroup k (AddMonoidAlgebra k M) (Red (CommAlgCat.of k k))}
    {p : TwistedDRPoint k M (CommAlgCat.of k k)}
    (h : IsTwistedClass g (constPoint _ a) (constPoint _ b) (constPoint _ y) p)
    (v : rationalValue A.crystal a) (w : rationalValue B.crystal b) :
    cohomologyClass C y (c.mul h v w) =
      cohomologyProduct c (cohomologyClass A a v) (cohomologyClass B b w) := by
  rw [c.mul_eq, cohomologyProduct_class, ← cohomologyClass_congr hy]
  exact congrArg (cohomologyClass C y)
    (pairAt_congr c.rational rfl rfl (congrArg (constPoint _) hy) v w)

variable (k M) in
omit [IsAlgClosed k] [CharZero k] in
/-- Loops and points with given values exist. -/
theorem exists_isTwistedClass_constPoint (a b : TorusGrassmannianPoints k M) :
    ∃ (g : LoopGroup k (AddMonoidAlgebra k M) (Red (CommAlgCat.of k k)))
      (p : TwistedDRPoint k M (CommAlgCat.of k k)),
      IsTwistedClass g (constPoint _ a) (constPoint _ b) (constPoint _ (a + b)) p := by
  obtain ⟨g, h⟩ := exists_isTwistedClass (rationalTwisted a b)
  rw [basePoint_rationalTwisted, fibrePoint_rationalTwisted, totalPoint_rationalTwisted] at h
  exact ⟨g, _, h⟩

variable (k) in
/-- **The de Rham cohomology of a delta module is the field.** -/
theorem nonempty_deRhamCohomology_delta (y : TorusGrassmannianPoints k M) :
    Nonempty ((deRhamCohomology k M).obj (delta y) ≅ 𝟙_ (ModuleCat.{u} k)) := by
  classical
  let V := (GradedObject.single y).obj (𝟙_ (ModuleCat.{u} k))
  have h : Function.Bijective (cohomologyClass (delta y) y) :=
    bijective_inSummand (X := fun μ => (TorusDModule.fibre μ).obj (delta y)) y fun μ hμ => by
      have : Subsingleton (V μ) := ModuleCat.subsingleton_of_isZero
        ((GradedObject.isInitialSingleObjApply y (𝟙_ (ModuleCat.{u} k)) μ hμ).isZero)
      exact (familyValueEquiv V μ).symm.toEquiv.subsingleton
  exact ⟨(LinearEquiv.ofBijective _ h).toModuleIso.symm ≪≫
    (familyValueEquiv V y).toModuleIso.symm ≪≫ GradedObject.singleObjApplyIso y _⟩

section Monoidal

variable (c : ConvolutionStructure k M)

/-- De Rham cohomology on the Satake category with a given convolution. -/
def convolvedCohomology : Convolved c ⥤ ModuleCat.{u} k :=
  deRhamCohomology k M

/-- The Künneth isomorphism of a convolution. -/
def kuennethIso (A B : Convolved c) :
    (convolvedCohomology c).obj A ⊗ (convolvedCohomology c).obj B ≅
      (convolvedCohomology c).obj (A ⊗ B) :=
  (exists_kuennethIso (c.product A B)).choose

/-- The product of classes for a given convolution. -/
def convolvedProduct (A B : Convolved c) :
    (convolvedCohomology c).obj A →ₗ[k] (convolvedCohomology c).obj B →ₗ[k]
      (convolvedCohomology c).obj (A ⊗ B) :=
  cohomologyProduct (c.product A B)

theorem kuennethIso_tmul (A B : Convolved c) (x : (convolvedCohomology c).obj A)
    (y : (convolvedCohomology c).obj B) :
    (kuennethIso c A B).hom.hom (x ⊗ₜ y) = convolvedProduct c A B x y :=
  (exists_kuennethIso (c.product A B)).choose_spec x y

/-- The product of classes commutes with maps. -/
theorem map_convolvedProduct {A A' B B' : Convolved c} (φ : A ⟶ A') (ψ : B ⟶ B')
    (x : (convolvedCohomology c).obj A) (y : (convolvedCohomology c).obj B) :
    ((convolvedCohomology c).map (φ ⊗ₘ ψ)).hom (convolvedProduct c A B x y) =
      convolvedProduct c A' B' (((convolvedCohomology c).map φ).hom x)
        (((convolvedCohomology c).map ψ).hom y) := by
  refine LinearMap.congr_fun₂ (f := (convolvedProduct c A B).compr₂
      ((convolvedCohomology c).map (φ ⊗ₘ ψ)).hom)
    (g := (convolvedProduct c A' B').compl₁₂ ((convolvedCohomology c).map φ).hom
      ((convolvedCohomology c).map ψ).hom)
    (cohomology_ext fun a v => cohomology_ext fun b w => ?_) x y
  obtain ⟨g, p, h⟩ := exists_isTwistedClass_constPoint k M a b
  refine (congrArg ((convolvedCohomology c).map (φ ⊗ₘ ψ)).hom
    (cohomologyClass_mul (c.product A B) rfl h v w).symm).trans ?_
  refine (map_cohomologyClass _ (a + b) _).trans ?_
  refine (congrArg (cohomologyClass _ (a + b)) (c.natural φ ψ h v w)).trans ?_
  refine (cohomologyClass_mul (c.product A' B') rfl h _ _).trans ?_
  exact congrArg₂ (fun x y => convolvedProduct c A' B' x y) (map_cohomologyClass φ a v).symm
    (map_cohomologyClass ψ b w).symm

/-- The product of classes is associative. -/
theorem convolvedProduct_assoc (A B C : Convolved c) (x : (convolvedCohomology c).obj A)
    (y : (convolvedCohomology c).obj B) (z : (convolvedCohomology c).obj C) :
    ((convolvedCohomology c).map (α_ A B C).hom).hom
        (convolvedProduct c (A ⊗ B) C (convolvedProduct c A B x y) z) =
      convolvedProduct c A (B ⊗ C) x (convolvedProduct c B C y z) := by
  let H := convolvedCohomology c
  have key : (convolvedProduct c A B).compr₂ ((convolvedProduct c (A ⊗ B) C).compr₂
        (H.map (α_ A B C).hom).hom) =
      (LinearMap.llcomp k (H.obj C) (H.obj (B ⊗ C)) (H.obj (A ⊗ (B ⊗ C)))).compl₁₂
        (convolvedProduct c A (B ⊗ C)) (convolvedProduct c B C) := by
    refine cohomology_ext fun a v => cohomology_ext fun b w => cohomology_ext fun d t => ?_
    obtain ⟨g, p, h⟩ := exists_isTwistedClass_constPoint k M a b
    obtain ⟨g', p', h'⟩ := exists_isTwistedClass_constPoint k M (a + b) d
    obtain ⟨g'', yw, q, q', i, j, j'⟩ := exists_threefold h h'
    obtain rfl : yw = constPoint _ (b + d) := eq_constPoint fun r => by
      rw [j.degree_eq, degree_constPoint, degree_constPoint]
    refine (congrArg (fun u => (H.map (α_ A B C).hom).hom (convolvedProduct c (A ⊗ B) C u
      (cohomologyClass C d t))) (cohomologyClass_mul (c.product A B) rfl h v w).symm).trans ?_
    refine (congrArg (H.map (α_ A B C).hom).hom
      (cohomologyClass_mul (c.product (A ⊗ B : Convolved c) C) rfl i _ t).symm).trans ?_
    refine (map_cohomologyClass _ (a + b + d) _).trans ?_
    refine (congrArg (cohomologyClass _ (a + b + d)) (c.mul_assoc A B C h i j j' v w t)).trans ?_
    refine (cohomologyClass_mul (c.product A (B ⊗ C : Convolved c)) (add_assoc a b d).symm j' v
      _).trans ?_
    exact congrArg (convolvedProduct c A (B ⊗ C) (cohomologyClass A a v))
      (cohomologyClass_mul (c.product B C) rfl j w t)
  exact LinearMap.congr_fun (LinearMap.congr_fun₂ key x y) z

/-- The de Rham cohomology of the unit of convolution is the field. -/
theorem nonempty_unit_iso_cohomology :
    Nonempty (𝟙_ (ModuleCat.{u} k) ≅ (convolvedCohomology c).obj (𝟙_ (Convolved c))) := by
  let D : Convolved c := delta (0 : TorusGrassmannianPoints k M)
  obtain ⟨i⟩ : Nonempty ((convolvedCohomology c).obj D ≅ 𝟙_ (ModuleCat.{u} k)) :=
    nonempty_deRhamCohomology_delta k (0 : TorusGrassmannianPoints k M)
  exact ⟨i.symm ≪≫ ((convolvedCohomology c).mapIso (λ_ D)).symm ≪≫
    (kuennethIso c (𝟙_ (Convolved c)) D).symm ≪≫ whiskerLeftIso _ i ≪≫ ρ_ _⟩

/-- The Künneth isomorphisms make de Rham cohomology a monoidal functor. -/
theorem exists_coreMonoidal_convolvedCohomology :
    ∃ m : (convolvedCohomology c).CoreMonoidal, m.μIso = kuennethIso c := by
  obtain ⟨i⟩ := nonempty_unit_iso_cohomology c
  refine (convolvedCohomology c).exists_coreMonoidal_of_tensorator (kuennethIso c)
    (fun {A A'} φ B => ?_) (fun A {B B'} ψ => ?_) (fun A B C => ?_) i
  · refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    refine (kuennethIso_tmul c A' B _ y).trans (Eq.symm ?_)
    refine (congrArg ((convolvedCohomology c).map (φ ▷ B)).hom
      (kuennethIso_tmul c A B x y)).trans ?_
    rw [← tensorHom_id, map_convolvedProduct, CategoryTheory.Functor.map_id]
    rfl
  · refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    refine (kuennethIso_tmul c A B' x _).trans (Eq.symm ?_)
    refine (congrArg ((convolvedCohomology c).map (A ◁ ψ)).hom
      (kuennethIso_tmul c A B x y)).trans ?_
    rw [← id_tensorHom, map_convolvedProduct, CategoryTheory.Functor.map_id]
    rfl
  · refine ModuleCat.hom_ext (TensorProduct.ext_threefold fun x y z => ?_)
    refine Eq.trans ?_ ((convolvedProduct_assoc c A B C x y z).trans (Eq.symm ?_))
    · exact congrArg ((convolvedCohomology c).map (α_ A B C).hom).hom
        ((congrArg (fun u => (kuennethIso c (A ⊗ B) C).hom.hom (u ⊗ₜ z))
          (kuennethIso_tmul c A B x y)).trans (kuennethIso_tmul c (A ⊗ B) C _ z))
    · exact (congrArg (fun u => (kuennethIso c A (B ⊗ C)).hom.hom (x ⊗ₜ u))
        (kuennethIso_tmul c B C y z)).trans (kuennethIso_tmul c A (B ⊗ C) x _)

/-- **De Rham cohomology is a monoidal functor** from the Satake category of a torus with
convolution to vector spaces with the tensor product: it carries the tensor of an element `v` of the
value of `A` at a rational point `a` and an element `w` of that of `B` at `b` to the element `v ⋆ w`
of the value of `A ⋆ B` at `a + b`. -/
theorem exists_monoidal_deRhamCohomology :
    letI := c.toMonoidalCategory
    ∃ _ : (deRhamCohomology k M).Monoidal, ∀ (A B : TorusDModule k M)
      (a b : TorusGrassmannianPoints k M)
      {g : LoopGroup k (AddMonoidAlgebra k M) (Red (CommAlgCat.of k k))}
      {p : TwistedDRPoint k M (CommAlgCat.of k k)}
      (h : IsTwistedClass g (constPoint _ a) (constPoint _ b) (constPoint _ (a + b)) p)
      (v : (TorusDModule.fibre a).obj A) (w : (TorusDModule.fibre b).obj B),
      (Functor.LaxMonoidal.μ (deRhamCohomology k M) A B).hom
          ((Sigma.ι (fun y => (TorusDModule.fibre y).obj A) a).hom v ⊗ₜ[k]
            (Sigma.ι (fun y => (TorusDModule.fibre y).obj B) b).hom w) =
        (Sigma.ι (fun y => (TorusDModule.fibre y).obj (A ⊗ B)) (a + b)).hom
          ((c.product A B).mul h v w) := by
  obtain ⟨m, hm⟩ := exists_coreMonoidal_convolvedCohomology c
  refine ⟨m.toMonoidal, fun A B a b g p h v w => ?_⟩
  refine (congrArg (fun i => i.hom.hom (cohomologyClass A a v ⊗ₜ cohomologyClass B b w))
    (congrFun₂ hm A B)).trans ?_
  exact (kuennethIso_tmul c A B _ _).trans (cohomologyClass_mul (c.product A B) rfl h v w).symm

end Monoidal

end Kuenneth

end RefinedNotions.TorusDModule

end
