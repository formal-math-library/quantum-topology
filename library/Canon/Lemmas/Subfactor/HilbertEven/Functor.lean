import Canon.Lemmas.Subfactor.HilbertEven.BoundedVectors
import Canon.Lemmas.Subfactor.HilbertEven.Linear
import Canon.Lemmas.Subfactor.HilbertGraph.Fusion
import Canon.Lemmas.Subfactor.HilbertGraph.Standard
import Canon.Subfactor.BimodCat
import Mathlib.CategoryTheory.Bicategory.End

/-!
# The bounded vectors as a monoidal functor

Let `S` be a standard form of the von Neumann algebra `N`. The `N`-`N` bimodules of Hilbert spaces
whose identity is a finite sum `∑ ξ ∘ η⋆` of bounded vectors are closed under the relative tensor
product. The bounded vectors of such a bimodule form an algebraic bimodule over `N`. This is a fully
faithful monoidal functor: the bounded vectors of `X ⊠ Y` are the algebraic tensor product of those
of `X` and `Y`, and those of `L²(N)` are `N`.

## Main definitions

* `VonNeumannAlgebra.Bimodule.IsFramed S`: the class of these bimodules.
* `VonNeumannAlgebra.Bimodule.vecFunctor S e`: the functor, for an algebra `A` with an isomorphism
  `e` to `N`.
* `VonNeumannAlgebra.Bimodule.vecTensor S e X Y`, `VonNeumannAlgebra.Bimodule.vecUnit S e`: its
  tensor and unit isomorphisms.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct MulOpposite
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra.Bimodule

open StandardForm Subfactor BimoduleBicategory

namespace Model

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
  {A B : Type u} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
  {f : A →ₐ[ℂ] M.toStarSubalgebra} {g : B →ₐ[ℂ] N.toStarSubalgebra} {S : StandardForm N}
  {V V' : ModuleCat.{u} (A ⊗[ℂ] Bᵐᵒᵖ)} {Y : Bimodule M N}
  (m : Model f g S V Y) (m' : Model f g S V' Y)

/-- Two algebraic bimodules of the bounded vectors of one bimodule are isomorphic. -/
def isoOf : V ≅ V' :=
  bimodTensor.isoOfPure (m.vec.trans m'.vec.symm) fun a b v => m'.vec.injective <|
    Subtype.ext <| by
      obtain ⟨b, rfl⟩ := op_surjective b
      rw [m'.vec_smul, AddEquiv.trans_apply, AddEquiv.apply_symm_apply, m.vec_smul,
        AddEquiv.trans_apply, AddEquiv.apply_symm_apply]

/-- The isomorphism keeps the bounded vectors. -/
theorem vec_isoOf (v : V) : m'.vec ((isoOf m m').hom.hom v) = m.vec v :=
  m'.vec.apply_symm_apply _

end Model

variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N : VonNeumannAlgebra K} (S : StandardForm N)

/-- The `N`-`N` bimodules whose identity is a finite sum `∑ ξ ∘ η⋆` of bounded vectors. -/
def IsFramed : ObjectProperty (of S ⟶ of S) := fun X => HasFrame S X

/-- The standard form has a frame. -/
theorem hasFrame_toBimodule : HasFrame S S.toBimodule :=
  (Model.ofStandard (AlgHom.id ℂ N.toStarSubalgebra) (AlgHom.id ℂ N.toStarSubalgebra) S
    (NormalStarAlgHom.id N) (V := regularBimod ℂ N.toStarSubalgebra)
    (regularBimod.equiv ℂ N.toStarSubalgebra).symm fun a b v =>
      regularBimod.equiv_symm_smul a (op b) v).exists_frame

instance : (IsFramed S).IsMonoidal where
  prop_unit := hasFrame_toBimodule S
  prop_tensor X Y hX hY := ((HasFrame.model (AlgHom.id ℂ N.toStarSubalgebra)
    (AlgHom.id ℂ N.toStarSubalgebra) hX).fusion (HasFrame.model (AlgHom.id ℂ N.toStarSubalgebra)
      (AlgHom.id ℂ N.toStarSubalgebra) hY) (fusion X Y) Function.surjective_id).exists_frame

variable {A : Type u} [Ring A] [Algebra ℂ A] (e : A ≃ₐ[ℂ] N.toStarSubalgebra)

variable {S} in
/-- The algebraic bimodule of the bounded vectors of a bimodule with a frame. -/
abbrev vecModel (X : (IsFramed S).FullSubcategory) :
    Model e.toAlgHom e.toAlgHom S (vecBimod e.toAlgHom e.toAlgHom S X.obj) X.obj :=
  HasFrame.model e.toAlgHom e.toAlgHom X.property

/-- The algebraic bimodule of the bounded vectors, as a functor. -/
def vecFunctor : (IsFramed S).FullSubcategory ⥤ BimodCatB ℂ A where
  obj X := vecBimod e.toAlgHom e.toAlgHom S X.obj
  map {X Y} F := Model.onVec (vecModel e X) (vecModel e Y) (homsEquiv _ _ F.hom)
  map_id X := ModuleCat.hom_ext <| LinearMap.ext fun v => (vecModel e X).vec.injective <|
    Subtype.ext <| (Model.vec_onVec _ _ _ v).trans (ContinuousLinearMap.id_comp _)
  map_comp {X Y Z} F G := ModuleCat.hom_ext <| LinearMap.ext fun v =>
    (vecModel e Z).vec.injective <| Subtype.ext <| (Model.vec_onVec _ _ _ v).trans <| by
      refine Eq.trans ?_ (Model.vec_onVec (vecModel e Y) (vecModel e Z) (homsEquiv _ _ G.hom)
        ((Model.onVec (vecModel e X) (vecModel e Y) (homsEquiv _ _ F.hom)).hom v)).symm
      rw [Model.vec_onVec]
      rfl

variable {S} in
/-- The bounded vector of an element of a value of the functor. -/
def toVec (X : (IsFramed S).FullSubcategory) :
    ((vecFunctor S e).obj X).toModuleCat ≃+ S.boundedVectors X.obj :=
  (vecModel e X).vec

variable {S} in
/-- The left action on the bounded vectors. -/
theorem toVec_lsmul (X : (IsFramed S).FullSubcategory) (a : A)
    (x : ((vecFunctor S e).obj X).toModuleCat) :
    (toVec e X ((a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • x)).1 = X.obj.left (e a) ∘L (toVec e X x).1 :=
  (vecModel e X).vec_left a x

variable {S} in
/-- The right action on the bounded vectors. -/
theorem toVec_rsmul (X : (IsFramed S).FullSubcategory) (a : A)
    (x : ((vecFunctor S e).obj X).toModuleCat) :
    (toVec e X (((1 : A) ⊗ₜ[ℂ] op a) • x)).1 = (toVec e X x).1 ∘L S.rep (e a) :=
  (vecModel e X).vec_right a x

variable {S e} in
/-- The functor composes with operators. -/
theorem toVec_map {X Y : (IsFramed S).FullSubcategory} (F : X ⟶ Y)
    (v : (vecFunctor S e).obj X) : (toVec e Y (((vecFunctor S e).map F).hom v)).1 =
      F.hom.toCLM ∘L (toVec e X v).1 :=
  Model.vec_onVec _ _ _ v

/-- The algebra itself is the bimodule of the bounded vectors of the standard form. -/
def unitModel : Model e.toAlgHom e.toAlgHom S (regularBimod ℂ A) S.toBimodule :=
  Model.ofStandard e.toAlgHom e.toAlgHom S (NormalStarAlgHom.id N)
    ((regularBimod.equiv ℂ A).symm.trans e.toAddEquiv) fun a b v => by
      refine (congrArg e (regularBimod.equiv_symm_smul a (op b) v)).trans ?_
      rw [map_mul, map_mul]
      rfl

/-- The unit isomorphism. -/
def vecUnit : 𝟙_ (BimodCatB ℂ A) ≅ (vecFunctor S e).obj (𝟙_ _) :=
  (unitModel S e).isoOf (vecModel e (𝟙_ _))

/-- The tensor isomorphism. -/
def vecTensor (X Y : (IsFramed S).FullSubcategory) :
    (vecFunctor S e).obj X ⊗ (vecFunctor S e).obj Y ≅ (vecFunctor S e).obj (X ⊗ Y) :=
  ((vecModel e X).fusion (vecModel e Y) (fusion X.obj Y.obj) e.surjective).isoOf
    (vecModel e (X ⊗ Y))

/-- The unit isomorphism on an element. -/
theorem toVec_vecUnit (a : A) :
    (toVec e (𝟙_ _) ((vecUnit S e).hom.hom (regularBimod.equiv ℂ A a))).1 = S.rep (e a) := by
  refine (congrArg Subtype.val (Model.vec_isoOf (unitModel S e) _ _)).trans ?_
  show S.rep (e ((regularBimod.equiv ℂ A).symm (regularBimod.equiv ℂ A a))) = _
  rw [AddEquiv.symm_apply_apply]

variable {S e} in
/-- The tensor isomorphism on a pure tensor. -/
theorem toVec_vecTensor {X Y : (IsFramed S).FullSubcategory} (x : (vecFunctor S e).obj X)
    (y : (vecFunctor S e).obj Y) :
    toVec e (X ⊗ Y) ((vecTensor S e X Y).hom.hom (bimodTensor.tmul x y)) =
      FieldTheoryResults.ConnesFusion.pairVector (fusion X.obj Y.obj) (toVec e X x) (toVec e Y y) :=
  (Model.vec_isoOf ((vecModel e X).fusion (vecModel e Y) (fusion X.obj Y.obj) e.surjective) _
    _).trans (Model.ofTensor_tmul _ _ _ x y)

variable {S e} in
/-- Maps from a tensor product are determined by the bounded vectors of pure tensors. -/
theorem hom_ext_toVec {X Y Z : (IsFramed S).FullSubcategory}
    {g h : (vecFunctor S e).obj X ⊗ (vecFunctor S e).obj Y ⟶ (vecFunctor S e).obj Z}
    (H : ∀ x y, toVec e Z (g.hom (bimodTensor.tmul x y)) =
      toVec e Z (h.hom (bimodTensor.tmul x y))) : g = h :=
  bimodTensor.hom_ext fun x y => (toVec e Z).injective (H x y)

variable {S e} in
/-- The tensor isomorphism is natural in the first variable. -/
theorem vecTensor_natural_left {X Y : (IsFramed S).FullSubcategory} (F : X ⟶ Y)
    (Z : (IsFramed S).FullSubcategory) :
    (vecFunctor S e).map F ▷ (vecFunctor S e).obj Z ≫ (vecTensor S e Y Z).hom =
      (vecTensor S e X Z).hom ≫ (vecFunctor S e).map (F ▷ Z) :=
  hom_ext_toVec fun x z => Subtype.ext <| by
    have h1 : toVec e (Y ⊗ Z) ((vecTensor S e Y Z).hom.hom
        (bimodTensor.tmul (((vecFunctor S e).map F).hom x) z)) = _ := toVec_vecTensor _ _
    have h2 := toVec_map (F ▷ Z) ((vecTensor S e X Z).hom.hom (bimodTensor.tmul x z))
    rw [toVec_vecTensor] at h2
    refine (congrArg Subtype.val ((congrArg
      (fun t => toVec e (Y ⊗ Z) ((vecTensor S e Y Z).hom.hom t))
      (bimodTensor.map_tmul ((vecFunctor S e).map F) (𝟙 _) x z)).trans h1)).trans
        (Eq.trans (ContinuousLinearMap.ext fun v => ?_) h2.symm)
    refine Eq.trans ?_ (whiskerRight_tmul F.hom Z.obj _ _).symm
    exact congrArg (fun t => (fusion Y.obj Z.obj).tmul t _) (Subtype.ext (toVec_map F x))

variable {S e} in
/-- The tensor isomorphism is natural in the second variable. -/
theorem vecTensor_natural_right {X Y : (IsFramed S).FullSubcategory}
    (Z : (IsFramed S).FullSubcategory) (F : X ⟶ Y) :
    (vecFunctor S e).obj Z ◁ (vecFunctor S e).map F ≫ (vecTensor S e Z Y).hom =
      (vecTensor S e Z X).hom ≫ (vecFunctor S e).map (Z ◁ F) :=
  hom_ext_toVec fun z x => Subtype.ext <| by
    have h1 : toVec e (Z ⊗ Y) ((vecTensor S e Z Y).hom.hom
        (bimodTensor.tmul z (((vecFunctor S e).map F).hom x))) = _ := toVec_vecTensor _ _
    have h2 := toVec_map (Z ◁ F) ((vecTensor S e Z X).hom.hom (bimodTensor.tmul z x))
    rw [toVec_vecTensor] at h2
    refine (congrArg Subtype.val ((congrArg
      (fun t => toVec e (Z ⊗ Y) ((vecTensor S e Z Y).hom.hom t))
      (bimodTensor.map_tmul (𝟙 _) ((vecFunctor S e).map F) z x)).trans h1)).trans
        (Eq.trans (ContinuousLinearMap.ext fun v => ?_) h2.symm)
    refine Eq.trans ?_ (whiskerLeft_tmul Z.obj F.hom _ _).symm
    exact congrArg (fun t : S.space →L[ℂ] Y.obj.space => (fusion Z.obj Y.obj).tmul _ (t v))
      (toVec_map F x)

variable {S e} in
/-- The tensor isomorphism is associative. -/
theorem vecTensor_assoc (X Y Z : (IsFramed S).FullSubcategory) :
    (vecTensor S e X Y).hom ▷ (vecFunctor S e).obj Z ≫ (vecTensor S e (X ⊗ Y) Z).hom ≫
        (vecFunctor S e).map (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫ (vecFunctor S e).obj X ◁ (vecTensor S e Y Z).hom ≫
        (vecTensor S e X (Y ⊗ Z)).hom :=
  bimodTensor.hom_ext₃ _ _ _ fun x y z => (toVec e (X ⊗ Y ⊗ Z)).injective <| Subtype.ext <| by
    have h1 := toVec_map (α_ X Y Z).hom ((vecTensor S e (X ⊗ Y) Z).hom.hom
      (bimodTensor.tmul ((vecTensor S e X Y).hom.hom (bimodTensor.tmul x y)) z))
    rw [toVec_vecTensor, toVec_vecTensor] at h1
    have h2 := toVec_vecTensor x ((vecTensor S e Y Z).hom.hom (bimodTensor.tmul y z))
    rw [toVec_vecTensor] at h2
    have h3 : ((vecTensor S e X Y).hom ▷ (vecFunctor S e).obj Z).hom
        (bimodTensor.tmul (bimodTensor.tmul x y) z) =
          bimodTensor.tmul ((vecTensor S e X Y).hom.hom (bimodTensor.tmul x y)) z :=
      bimodTensor.map_tmul _ _ _ _
    have h4 : ((vecFunctor S e).obj X ◁ (vecTensor S e Y Z).hom).hom
        ((α_ ((vecFunctor S e).obj X) ((vecFunctor S e).obj Y) ((vecFunctor S e).obj Z)).hom.hom
          (bimodTensor.tmul (bimodTensor.tmul x y) z)) =
          bimodTensor.tmul x ((vecTensor S e Y Z).hom.hom (bimodTensor.tmul y z)) :=
      (congrArg _ (BimodCatB.associator_hom_tmul _ _ _ x y z)).trans (bimodTensor.map_tmul _ _ _ _)
    refine (congrArg (fun t => (toVec e (X ⊗ Y ⊗ Z) (((vecFunctor S e).map (α_ X Y Z).hom).hom
      ((vecTensor S e (X ⊗ Y) Z).hom.hom t))).1) h3).trans (h1.trans (Eq.trans ?_
        ((congrArg (fun t => (toVec e (X ⊗ Y ⊗ Z) ((vecTensor S e X (Y ⊗ Z)).hom.hom t)).1)
          h4).trans (congrArg Subtype.val h2)).symm))
    exact ContinuousLinearMap.ext fun v => associator_tmul X.obj Y.obj Z.obj _ _ _

variable {S e} in
/-- The left unit law. -/
theorem vecTensor_leftUnitor (X : (IsFramed S).FullSubcategory) :
    (λ_ ((vecFunctor S e).obj X)).hom = (vecUnit S e).hom ▷ (vecFunctor S e).obj X ≫
      (vecTensor S e (𝟙_ _) X).hom ≫ (vecFunctor S e).map (λ_ X).hom :=
  bimodTensor.hom_ext fun a x => (toVec e X).injective <| Subtype.ext <| by
    obtain ⟨a, rfl⟩ := (regularBimod.equiv ℂ A).surjective a
    have h1 := toVec_map (λ_ X).hom ((vecTensor S e (𝟙_ _) X).hom.hom
      (bimodTensor.tmul ((vecUnit S e).hom.hom (regularBimod.equiv ℂ A a)) x))
    rw [toVec_vecTensor] at h1
    have h2 : ((vecUnit S e).hom ▷ (vecFunctor S e).obj X).hom
        (bimodTensor.tmul (regularBimod.equiv ℂ A a) x) =
          bimodTensor.tmul ((vecUnit S e).hom.hom (regularBimod.equiv ℂ A a)) x :=
      bimodTensor.map_tmul _ _ _ _
    refine ((congrArg (fun t => (toVec e X t).1) (BimodCatB.leftUnitor_hom_tmul _ a x)).trans
      (toVec_lsmul e X a x)).trans (Eq.trans ?_ ((congrArg (fun t => (toVec e X
        (((vecFunctor S e).map (λ_ X).hom).hom ((vecTensor S e (𝟙_ _) X).hom.hom t))).1)
          h2).trans h1).symm)
    exact ContinuousLinearMap.ext fun v =>
      (leftUnitor_tmul X.obj _ (e a) _ (toVec_vecUnit S e a).symm).symm

variable {S e} in
/-- The right unit law. -/
theorem vecTensor_rightUnitor (X : (IsFramed S).FullSubcategory) :
    (ρ_ ((vecFunctor S e).obj X)).hom = (vecFunctor S e).obj X ◁ (vecUnit S e).hom ≫
      (vecTensor S e X (𝟙_ _)).hom ≫ (vecFunctor S e).map (ρ_ X).hom :=
  bimodTensor.hom_ext fun x a => (toVec e X).injective <| Subtype.ext <| by
    obtain ⟨a, rfl⟩ := (regularBimod.equiv ℂ A).surjective a
    have h1 := toVec_map (ρ_ X).hom ((vecTensor S e X (𝟙_ _)).hom.hom
      (bimodTensor.tmul x ((vecUnit S e).hom.hom (regularBimod.equiv ℂ A a))))
    rw [toVec_vecTensor] at h1
    have h2 : ((vecFunctor S e).obj X ◁ (vecUnit S e).hom).hom
        (bimodTensor.tmul x (regularBimod.equiv ℂ A a)) =
          bimodTensor.tmul x ((vecUnit S e).hom.hom (regularBimod.equiv ℂ A a)) :=
      bimodTensor.map_tmul _ _ _ _
    refine ((congrArg (fun t => (toVec e X t).1) (BimodCatB.rightUnitor_hom_tmul _ x a)).trans
      (toVec_rsmul e X a x)).trans (Eq.trans ?_ ((congrArg (fun t => (toVec e X
        (((vecFunctor S e).map (ρ_ X).hom).hom ((vecTensor S e X (𝟙_ _)).hom.hom t))).1)
          h2).trans h1).symm)
    refine ContinuousLinearMap.ext fun v => Eq.trans ?_ (rightUnitor_tmul X.obj _ _).symm
    exact congrArg (fun t : S.space →L[ℂ] S.space => (toVec e X x).1 (t v))
      (toVec_vecUnit S e a).symm

/-- The bounded vectors as a monoidal functor. -/
instance : (vecFunctor S e).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := vecUnit S e
      μIso := vecTensor S e
      μIso_hom_natural_left := vecTensor_natural_left
      μIso_hom_natural_right := vecTensor_natural_right
      associativity := vecTensor_assoc
      left_unitality := vecTensor_leftUnitor
      right_unitality := vecTensor_rightUnitor }

instance : (vecFunctor S e).Full where
  map_surjective {X Y} φ := by
    obtain ⟨F, hF⟩ := (Model.mapEquiv (vecModel e X) (vecModel e Y) e.surjective
      e.surjective).surjective φ
    exact ⟨ObjectProperty.homMk F, hF⟩

instance : (vecFunctor S e).Faithful where
  map_injective {X Y} _ _ h := ObjectProperty.hom_ext _ <|
    (Model.mapEquiv (vecModel e X) (vecModel e Y) e.surjective e.surjective).injective h

instance : (vecFunctor S e).Additive where
  map_add {X Y _ _} := map_add (Model.homEquiv (vecModel e X) (vecModel e Y) e.surjective
    e.surjective) (homsEquiv _ _ _) (homsEquiv _ _ _)

instance : (vecFunctor S e).Linear ℂ where
  map_smul {X Y} F c := map_smul (Model.homEquiv (vecModel e X) (vecModel e Y) e.surjective
    e.surjective) c (homsEquiv _ _ F.hom)

end VonNeumannAlgebra.Bimodule
