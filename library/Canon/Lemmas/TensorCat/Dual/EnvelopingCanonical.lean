/-
The canonical algebra of a finite tensor category over a perfect field exists.
-/
import Canon.CategoryTheory.Monoidal.Fusion.CanonicalAlgebra
import Canon.Lemmas.InternalEnd.Basic
import Canon.Lemmas.TensorCat.Dual.CanonicalSeparable
import Canon.Lemmas.TensorCat.Dual.Evaluation
import Canon.Lemmas.TensorCat.Dual.InternalHomExact
import Canon.Lemmas.TensorCat.Dual.ProductRigid
import Canon.Lemmas.TensorCat.Dual.SeparableMop
import Canon.Lemmas.TensorCat.Finite.DeligneHom
import Canon.Lemmas.TensorCat.TCSep.ProductSeparable

/-!
# The canonical algebra of a finite tensor category

Let `C` be a finite tensor category over a field `k` and let `E` be presented as the product
`C ⊠ Cᵐᵒᵖ`. With `(X, Y) ↦ X ⊠ Y` on `C × C`, the category `E` is an enveloping category of `C`
(`TensorCat.FinTensorCat.Product.exists_lift_boxFunctor`,
`TensorCat.FinTensorCat.Product.bijective_whisker_boxFunctor`), the two-sided action of `C × Cᵐᵒᵖ` extends
to the action by tensoring on the two sides, and the internal endomorphisms of the unit object
exist. So over a perfect field, where the product exists, the canonical algebra exists
(`TensorCat.FinTensorCat.exists_isCanonicalAlgebra`). When `C` is separable, so is `E`, and
averaging over `E` shows that the canonical algebra is separable.
-/

namespace TensorCat.FinTensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction

universe w

variable {k : Type w} [Field k] {C E : FinTensorCat.{w, w, w + 1} k}

attribute [local instance] mopPreadditiveStructure mopLinearStructure envelopingLeftAction

/-- A right exact linear functor in the sense of tensor categories is one in the sense of linear
categories. -/
theorem isRightExactLinear_iff {A : Type (w + 1)} [Category.{w} A] [Preadditive A] [Linear k A]
    {B : Type (w + 1)} [Category.{w} B] [Preadditive B] [Linear k B] (F : A ⥤ B) :
    Functor.IsRightExactLinear k F ↔ IsRightExactLinear k F :=
  ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃⟩⟩

namespace Product

variable (P : Product C C.mop E)

/-- The functor of two variables `(X, Y) ↦ X ⊠ Y` on `C × C`. -/
abbrev boxFunctor : C.carrier ⥤ C.carrier ⥤ E.carrier :=
  Functor.curry.obj P.functor ⋙ (Functor.whiskeringLeft _ _ _).obj (mopFunctor C.carrier)

/-- The uncurried box functor, on `C × Cᵐᵒᵖ`, is the functor of the presentation. -/
abbrev uncurryBoxIso : P.functor ≅
    Functor.prod (𝟭 C.carrier) (unmopFunctor C.carrier) ⋙ Functor.uncurry.obj P.boxFunctor :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {x y} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change P.functor.map f = P.functor.map (Prod.mkHom f.1 (𝟙 x.2)) ≫
      P.functor.map (Prod.mkHom (𝟙 y.1) f.2)
    rw [← Functor.map_comp]
    congr 1
    ext <;> simp

/-- Right exact linear functors out of `E` induce on `C × C` the bilinear functors: essential
surjectivity. -/
theorem exists_lift_boxFunctor (A : Type (w + 1)) [Category.{w} A] [Abelian A] [Linear k A]
    (F : C.carrier ⥤ C.carrier ⥤ A) (h₁ : ∀ X, (F.obj X).IsRightExactLinear k)
    (h₂ : ∀ Y, (F.flip.obj Y).IsRightExactLinear k) :
    ∃ G : E.carrier ⥤ A, G.IsRightExactLinear k ∧
      Nonempty (P.boxFunctor ⋙ (Functor.whiskeringRight _ _ _).obj G ≅ F) := by
  let F' : C.carrier ⥤ C.mop.carrier ⥤ A :=
    F ⋙ (Functor.whiskeringLeft _ _ _).obj (unmopFunctor C.carrier)
  have hF' : IsRightExactBilinear k F' :=
    ⟨fun X => (isRightExactLinear_unmopFunctor C.carrier).comp
      ((isRightExactLinear_iff _).1 (h₁ X)),
    fun Y => IsRightExactLinear.of_iso (F := F.flip.obj Y.unmop)
      (NatIso.ofComponents (fun _ => Iso.refl _)
        fun f => (Category.comp_id _).trans (Category.id_comp _).symm) ((isRightExactLinear_iff _).1 (h₂ Y.unmop))⟩
  have := P.isDeligneTensorProduct.isEquivalence A
  let Φ := postcompBilinear k A _ P.isDeligneTensorProduct.isRightExactBilinear
  obtain ⟨G, ⟨i⟩⟩ : ∃ G, Nonempty (Φ.obj G ≅ ⟨F', hF'⟩) :=
    ⟨Φ.objPreimage ⟨F', hF'⟩, ⟨Φ.objObjPreimageIso _⟩⟩
  have i' := (ObjectProperty.ι _).mapIso i
  refine ⟨G.1, (isRightExactLinear_iff _).2 G.2, ⟨NatIso.ofComponents (fun X =>
    NatIso.ofComponents (fun Y => (i'.app X).app (MonoidalOpposite.mop Y)) fun g => ?_) fun f => ?_⟩⟩
  · exact (i'.hom.app X).naturality g.mop
  · ext Y
    exact congrArg (fun t => t.app (MonoidalOpposite.mop Y)) (i'.hom.naturality f)

/-- Right exact linear functors out of `E` are determined on `C × C`: full faithfulness. -/
theorem bijective_whisker_boxFunctor (A : Type (w + 1)) [Category.{w} A] [Abelian A] [Linear k A]
    (G G' : E.carrier ⥤ A) (hG : G.IsRightExactLinear k) (hG' : G'.IsRightExactLinear k) :
    Function.Bijective fun η : G ⟶ G' =>
      Functor.whiskerLeft P.boxFunctor ((Functor.whiskeringRight _ _ _).map η) := by
  have := P.isDeligneTensorProduct.isEquivalence A
  let Φ := postcompBilinear k A _ P.isDeligneTensorProduct.isRightExactBilinear
  let U : (rightExactLinear k E.carrier A).FullSubcategory := ⟨G, (isRightExactLinear_iff _).1 hG⟩
  let U' : (rightExactLinear k E.carrier A).FullSubcategory :=
    ⟨G', (isRightExactLinear_iff _).1 hG'⟩
  refine ⟨fun η η' h => ?_, fun t => ?_⟩
  · have : Φ.map (ObjectProperty.homMk η : U ⟶ U') = Φ.map (ObjectProperty.homMk η' : U ⟶ U') := by
      apply (ObjectProperty.ι _).map_injective
      ext X Y
      exact congrArg (fun t => (t.app X).app Y.unmop) h
    exact congrArg (fun f => f.hom) (Φ.map_injective this)
  · let t' : (Φ.obj U).1 ⟶ (Φ.obj U').1 :=
      { app := fun X =>
          { app := fun Y => (t.app X).app Y.unmop
            naturality := fun Y Y' g => (t.app X).naturality g.unmop }
        naturality := fun X X' f => by
          ext Y
          exact congrArg (fun s => s.app Y.unmop) (t.naturality f) }
    refine ⟨(Φ.preimage (ObjectProperty.homMk t' : Φ.obj U ⟶ Φ.obj U')).hom, ?_⟩
    have e := congrArg (fun f => f.hom)
      (Φ.map_preimage (ObjectProperty.homMk t' : Φ.obj U ⟶ Φ.obj U'))
    ext X Y
    exact congrArg (fun s => (s.app X).app (MonoidalOpposite.mop Y)) e

/-- The action of `E` on `C` that extends the two-sided action. -/
@[instance_reducible]
noncomputable def envelopingAction : MonoidalLeftAction E.carrier C.carrier :=
  P.evaluationActionData.monoidalLeftAction


/-- The data of an enveloping category, of the action by tensoring on the two sides and of the
internal endomorphisms of the unit object give a canonical algebra. -/
theorem exists_isCanonicalAlgebra_of_data {T : Type (w + 1)} [Category.{w} T] [Preadditive T]
    [Linear k T] [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
    {Q : Type (w + 1)} [Category.{w} Q] [pre : Preadditive Q] [Linear k Q] [MonoidalCategory Q]
    (hab : ∃ a : Abelian Q, a.toPreadditive = pre)
    (hten : IsRightExactBilinear k (curriedTensor Q)) [MonoidalLeftAction Q T]
    (hact : IsRightExactBilinear k (MonoidalLeftAction.curriedAction Q T))
    (B : T ⥤ T ⥤ Q) (hB₁ : ∀ X, (B.obj X).IsRightExactLinear k)
    (hB₂ : ∀ Y, (B.flip.obj Y).IsRightExactLinear k)
    (hess : ∀ (A : Type (w + 1)) [Category.{w} A] [Abelian A] [Linear k A] (F : T ⥤ T ⥤ A),
      (∀ X, (F.obj X).IsRightExactLinear k) → (∀ Y, (F.flip.obj Y).IsRightExactLinear k) →
        ∃ G : Q ⥤ A, G.IsRightExactLinear k ∧
          Nonempty (B ⋙ (Functor.whiskeringRight _ _ _).obj G ≅ F))
    (hff : ∀ (A : Type (w + 1)) [Category.{w} A] [Abelian A] [Linear k A] (G G' : Q ⥤ A),
      G.IsRightExactLinear k → G'.IsRightExactLinear k → Function.Bijective fun η : G ⟶ G' =>
        Functor.whiskerLeft B ((Functor.whiskeringRight _ _ _).map η))
    (mon : (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj B).Monoidal)
    (φ : ∀ X Y V : T, (B.obj X).obj Y ⊙ₗ V ≅ (X ⊗ V) ⊗ Y)
    (φ_natW : ∀ (X Y : T) {V V' : T} (g : V ⟶ V'),
      (B.obj X).obj Y ⊴ₗ g ≫ (φ X Y V').hom = (φ X Y V).hom ≫ (X ◁ g) ▷ Y)
    (φ_natY : ∀ (X : T) {Y Y' : T} (g : Y ⟶ Y') (V : T),
      (B.obj X).map g ⊵ₗ V ≫ (φ X Y' V).hom = (φ X Y V).hom ≫ (X ⊗ V) ◁ g)
    (φ_natX : ∀ {X X' : T} (g : X ⟶ X') (Y V : T),
      (B.map g).app Y ⊵ₗ V ≫ (φ X' Y V).hom = (φ X Y V).hom ≫ g ▷ V ▷ Y)
    (φ_assoc : letI := mon; ∀ X Y X' Y' V : T,
      Functor.LaxMonoidal.μ (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj B)
              (X, MonoidalOpposite.mop Y) (X', MonoidalOpposite.mop Y') ⊵ₗ V ≫
            (φ (X ⊗ X') (Y' ⊗ Y) V).hom ≫ (α_ ((X ⊗ X') ⊗ V) Y' Y).inv ≫
              ((α_ X X' V).hom ▷ Y' ≫ (α_ X (X' ⊗ V) Y').hom) ▷ Y =
          (αₗ ((B.obj X).obj Y) ((B.obj X').obj Y') V).hom ≫
            (B.obj X).obj Y ⊴ₗ (φ X' Y' V).hom ≫ (φ X Y ((X' ⊗ V) ⊗ Y')).hom)
    (φ_unit : letI := mon; ∀ V : T,
      Functor.LaxMonoidal.ε (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj B) ⊵ₗ V ≫
          (φ (𝟙_ T) (𝟙_ T) V).hom ≫ (ρ_ _).hom ≫ (λ_ V).hom = (λₗ V).hom)
    (H : InternalEnd Q (𝟙_ T)) (p : Prop) (hsep : p → IsSeparableAlgebra H.obj)
    (hzero : ∀ X Y : T, (∀ f : X ⟶ 𝟙_ T, f = 0) → ∀ f : (B.obj X).obj Y ⟶ 𝟙_ Q, f = 0) :
    ∃ (P : Type (w + 1)) (_ : Category.{w} P) (_ : Abelian P) (_ : Linear k P)
      (_ : MonoidalCategory P) (_ : MonoidalPreadditive P) (_ : MonoidalLinear k P)
      (_ : MonoidalLeftAction P T) (V : EnvelopingCategory k T P) (A : Mon P),
      V.IsCanonicalAlgebra A ∧ (p → IsSeparableAlgebra A.X) ∧
        ∀ X Y : T, (∀ f : X ⟶ 𝟙_ T, f = 0) → ∀ f : (V.tensor.obj X).obj Y ⟶ 𝟙_ P, f = 0 := by
  obtain ⟨a, rfl⟩ := hab
  have := monoidalPreadditive_of_isRightExactBilinear k Q hten
  have := monoidalLinear_of_isRightExactBilinear k Q hten
  exact ⟨Q, inferInstance, a, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    { tensor := B
      tensor_left := hB₁
      tensor_right := hB₂
      essSurj := hess
      fullyFaithful := hff
      tensorMonoidal := mon
      tensorLeft_rightExact := fun X => (isRightExactLinear_iff _).2 (hten.1 X)
      tensorRight_rightExact := fun X => (isRightExactLinear_iff _).2 (hten.2 X) },
    Mon.mk H.obj,
    ⟨⟨fun V => (isRightExactLinear_iff _).2 (hact.2 V),
      NatIso.ofComponents (fun X => NatIso.ofComponents (fun Y => NatIso.ofComponents
        (fun V => φ X Y V) (fun g => φ_natW X Y g))
          (fun g => NatTrans.ext (funext fun V => φ_natY X g V)))
          (fun g => NatTrans.ext (funext fun Y => NatTrans.ext (funext fun V => φ_natX g Y V))),
      φ_assoc, φ_unit⟩, H, rfl⟩, hsep, hzero⟩

/-- A presentation of `E` as `C ⊠ Cᵐᵒᵖ` has the canonical algebra of `C`, and no nonzero morphism
`X ⊠ Y ⟶ 𝟙` when `X` has none to the unit object. -/
theorem exists_isCanonicalAlgebra_of_product (P : Product C C.mop E) :
    ∃ (P : Type (w + 1)) (_ : Category.{w} P) (_ : Abelian P) (_ : Linear k P)
      (_ : MonoidalCategory P) (_ : MonoidalPreadditive P) (_ : MonoidalLinear k P)
      (_ : MonoidalLeftAction P C.carrier) (V : EnvelopingCategory k C.carrier P) (A : Mon P),
      V.IsCanonicalAlgebra A ∧ (TensorCat.IsSeparable k C.carrier → IsSeparableAlgebra A.X) ∧
        ∀ X Y : C.carrier, (∀ f : X ⟶ 𝟙_ C.carrier, f = 0) →
          ∀ f : (V.tensor.obj X).obj Y ⟶ 𝟙_ P, f = 0 := by
  let : MonoidalLeftAction E.carrier C.carrier := P.envelopingAction
  have hact : IsRightExactBilinear k (MonoidalLeftAction.curriedAction E.carrier C.carrier) :=
    P.isRightExactBilinear_evaluationActionFunctor
  have hT := P.isDeligneTensorProduct.isRightExactBilinear
  obtain ⟨aC, -⟩ := C.isFiniteAbelian.abelian
  let ih : ∀ n : C.carrier, InternalHom E.carrier (𝟙_ C.carrier) n := fun n =>
    (nonempty_internalHom_of_isFiniteAbelian (B := E.carrier)
      C.isFiniteAbelian.finite_hom hact (𝟙_ C.carrier) n).some
  have hlin := actionLinear_of_isRightExactBilinear hact
  have hsep : IsSeparable k C.carrier → IsSeparableAlgebra (Ostrik.endMon ih).X := fun hC => by
    obtain ⟨D, hD⟩ := (P.isSeparable hC (isSeparable_mop C hC)).exists_averagingDatum
    obtain ⟨r⟩ := E.rigid
    refine Ostrik.isSeparableAlgebra_endMon_of_averagingDatum k ih
      (fun U => ⟨Uᘁ, ⟨inferInstance⟩⟩) D hD (P.boxFunctor.flip.obj (𝟙_ C.carrier))
      (NatIso.ofComponents (fun n => P.evaluationIso (n, MonoidalOpposite.mop (𝟙_ C.carrier))
        (𝟙_ C.carrier) ≪≫ whiskerRightIso (ρ_ n) _ ≪≫ ρ_ n) fun {n n'} f => ?_)
    have e := P.evaluationIso_naturality_left (x := (n, MonoidalOpposite.mop (𝟙_ C.carrier)))
      (x' := (n', MonoidalOpposite.mop (𝟙_ C.carrier)))
      (Prod.mkHom f (𝟙 _)) (𝟙_ C.carrier)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (fun x => x ≫ _) e).trans ((Category.assoc _ _ _).trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    congr 1
    change ((f ▷ 𝟙_ C.carrier) ⊗ₘ 𝟙 (𝟙_ C.carrier)) ≫ (ρ_ n').hom ▷ 𝟙_ C.carrier ≫ (ρ_ n').hom =
      ((ρ_ n).hom ▷ 𝟙_ C.carrier ≫ (ρ_ n).hom) ≫ f
    simp
  refine exists_isCanonicalAlgebra_of_data (Q := E.carrier) P.isDeligneTensorProduct.abelian
    E.tensor_bilinear hact P.boxFunctor
    (fun X => (isRightExactLinear_iff _).2
      ((isRightExactLinear_mopFunctor C.carrier).comp (hT.1 X)))
    (fun Y => (isRightExactLinear_iff _).2 (IsRightExactLinear.of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _)
        fun f => (Category.comp_id _).trans (Category.id_comp _).symm) (hT.2 (MonoidalOpposite.mop Y))))
    P.exists_lift_boxFunctor P.bijective_whisker_boxFunctor
    (@Functor.Monoidal.transport _ _ _ _ _ _ P.functor _ P.monoidal P.uncurryBoxIso)
    (fun X Y V => P.evaluationIso (X, MonoidalOpposite.mop Y) V) ?_ ?_ ?_ ?_ ?_ (ih (𝟙_ C.carrier)).toInternalEnd _ hsep ?_
  · intro X Y V V' g
    exact P.evaluationIso_naturality_right (X, MonoidalOpposite.mop Y) g
  · intro X Y Y' g V
    refine (P.evaluationIso_naturality_left (x := (X, MonoidalOpposite.mop Y)) (x' := (X, MonoidalOpposite.mop Y'))
      (Prod.mkHom (𝟙 X) g.mop) V).trans ?_
    congr 1
    simp
    rfl
  · intro X X' g Y V
    refine (P.evaluationIso_naturality_left (x := (X, MonoidalOpposite.mop Y)) (x' := (X', MonoidalOpposite.mop Y))
      (Prod.mkHom g (𝟙 (MonoidalOpposite.mop Y))) V).trans ?_
    congr 1
    simp
    rfl
  · intro X Y X' Y' V
    have e := P.evaluationIso_associativity (X, MonoidalOpposite.mop Y)
      (X', MonoidalOpposite.mop Y') V
    refine Eq.trans ?_ e.symm
    congr 2
    refine (Functor.Monoidal.transport_μ P.uncurryBoxIso _ _).trans ?_
    refine (congrArg₂ (fun a b => a ≫ Functor.LaxMonoidal.μ P.functor _ _ ≫ b)
      (id_tensorHom_id _ _) rfl).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _)
  · intro V
    have e := P.evaluationIso_unitality V
    refine Eq.trans ?_ e.symm
    congr 2
    exact (Functor.Monoidal.transport_ε P.uncurryBoxIso).trans (Category.comp_id _)
  · intro X Y hX f
    obtain ⟨ε', hε'⟩ : ∃ i : P.functor.obj (𝟙_ (C.carrier × C.mop.carrier)) ⟶ 𝟙_ E.carrier,
        IsIso i := ⟨(Functor.Monoidal.εIso P.functor).inv, inferInstance⟩
    obtain ⟨e, -⟩ := P.isDeligneTensorProduct.exists_linearEquiv_hom X (𝟙_ C.carrier)
      (MonoidalOpposite.mop Y) (𝟙_ C.mop.carrier)
    have hz : ∀ t, e t = 0 := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => exact map_zero e
      | tmul a b => rw [hX a, TensorProduct.zero_tmul, map_zero]
      | add a b ha hb => rw [map_add, ha, hb, add_zero]
    obtain ⟨t, ht⟩ := e.surjective (f ≫ inv ε')
    have : f ≫ inv ε' = 0 := ht.symm.trans (hz t)
    rw [← cancel_mono (inv ε'), this, Limits.zero_comp]

end Product

/-- Over a perfect field a finite tensor category `C` has a canonical algebra: there are an
enveloping category `P`, the action by tensoring on the two sides and an algebra that is the
canonical one, which is separable when `C` is, such that no nonzero morphism goes from `X ⊠ Y` to
the unit object of `P` when none goes from `X` to that of `C`. -/
theorem exists_isCanonicalAlgebra [PerfectField k] (C : FinTensorCat.{w, w, w + 1} k) :
    ∃ (P : Type (w + 1)) (_ : Category.{w} P) (_ : Abelian P) (_ : Linear k P)
      (_ : MonoidalCategory P) (_ : MonoidalPreadditive P) (_ : MonoidalLinear k P)
      (_ : MonoidalLeftAction P C.carrier) (V : EnvelopingCategory k C.carrier P) (A : Mon P),
      V.IsCanonicalAlgebra A ∧ (TensorCat.IsSeparable k C.carrier → IsSeparableAlgebra A.X) ∧
        ∀ X Y : C.carrier, (∀ f : X ⟶ 𝟙_ C.carrier, f = 0) →
          ∀ f : (V.tensor.obj X).obj Y ⟶ 𝟙_ P, f = 0 := by
  obtain ⟨E, ⟨P⟩⟩ := exists_product C C.mop
  exact P.exists_isCanonicalAlgebra_of_product

end TensorCat.FinTensorCat
