import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.StepLifts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ProductSupport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightFamilySupport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightFlag
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightOpenPartKills
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightPairDetection
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightTransport

/-!
# Weights in the family of a product

On the open part of the family of the product of `A` and `B` the classes are the Gysin images of
products of classes of the levels. Those of the weights `(l, m)` with `l + m = w` or of degree
above that of `w` restrict at every fibre as classes that die on the closed subsets avoided by the
flag closures of these sums. At a fibre where the module is the direct image of the product, this
makes them products of such weights again; so when no class is lost, a class of the family which
is such a product there restricts at the other fibres as classes that die on the closures of the
other orbits of at most the degree of `w`.

## Main definitions

* `LanglandsSatake.aboveWeights`: the products of weights of sum `w` or of degree above it.
* `LanglandsSatake.tensorClasses`: products of the values of two maps into classes.

## Main results

* `LanglandsSatake.comp_comp_eq_zero_of_aboveWeights`: the vanishing at a fibre.
* `LanglandsSatake.mem_aboveWeights_of_comp_eq_zero`: detection at a fibre.
* `LanglandsSatake.comp_comp_eq_zero_of_family`: the weight at a fibre.
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  DerivedCategory ClassicalLanglands HopfAlgebra LanglandsStatement

open scoped TensorProduct DirectSum

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section Abstract

/-- A property of sums holds on sums of products of pieces when it holds for those products. -/
theorem forall_mem_iSup_map₂ {K : Type*} [Field K] {ι V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (A : ι → Submodule K V) (B : ι → Submodule K W)
    (Q : ι → ι → Prop) (C : V ⊗[K] W → Prop) (h0 : C 0)
    (hadd : ∀ x y, C x → C y → C (x + y))
    (hgen : ∀ l m, Q l m → ∀ x ∈ A l, ∀ y ∈ B m, C (x ⊗ₜ y)) {h : V ⊗[K] W}
    (hh : h ∈ ⨆ (l : ι) (m : ι) (_ : Q l m), Submodule.map₂ (TensorProduct.mk K V W) (A l) (B m)) :
    C h := by
  let S : Submodule K (V ⊗[K] W) :=
    { carrier := {h | ∀ r : K, C (r • h)}
      add_mem' := fun {x y} hx hy r => by rw [smul_add]; exact hadd _ _ (hx r) (hy r)
      zero_mem' := fun r => by rw [smul_zero]; exact h0
      smul_mem' := fun r' x hx r => by rw [smul_smul]; exact hx _ }
  suffices hS : _ ≤ S by simpa using hS hh 1
  refine iSup_le fun l => iSup_le fun m => iSup_le fun hlm => Submodule.map₂_le.2 ?_
  intro x hx y hy r
  rw [show r • (TensorProduct.mk K V W x y) = (r • x) ⊗ₜ[K] y from TensorProduct.smul_tmul' r x y]
  exact hgen l m hlm _ (Submodule.smul_mem _ r hx) y hy

/-- A class follows a family to zero when its image follows the image of the family to zero and
the products with `γ` detect families. -/
theorem comp_eq_zero_of_gradedComp {C : Type*} [Category C] [Abelian C] [HasExt.{u} C]
    {D : Type*} [Category D] [Abelian D] [HasExt.{u} D] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] {P M N : C} {O : D}
    (γ : ∀ d, Ext O (F.obj P) d)
    (hγ : Function.Injective fun y : ∀ i, Ext P N i => gradedComp γ (LanglandsSatake.gradedMap F y))
    (x : ∀ i, Ext P M i) {d : ℕ} (χ : Ext M N d)
    (h : ∀ q, (gradedComp γ (LanglandsSatake.gradedMap F x) q).comp (χ.mapExactFunctor F)
        (rfl : q + d = q + d) = 0)
    (i : ℕ) : (x i).comp χ (rfl : i + d = i + d) = 0 := by
  refine (gradedComp_gradedSingle x χ i).symm.trans ?_
  suffices gradedComp x (gradedSingle χ) = 0 from congrFun this _
  refine hγ (funext fun n => ?_)
  dsimp only
  rw [gradedMap_gradedComp, gradedMap_gradedSingle, ← gradedComp_assoc]
  refine Eq.trans ?_ (show (0 : Ext O (F.obj N) n) = _ by simp
      [gradedComp, LanglandsSatake.gradedMap])
  rcases Nat.lt_or_ge n d with hn | hn
  · exact gradedComp_gradedSingle_eq_zero _ _ hn
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm d q, gradedComp_gradedSingle]
    exact h q

/-- The product of classes preceded by maps. -/
theorem pairing_mk₀_comp_mk₀_comp {k : Type u} [Field k] {C₁ : Type*} [Category C₁] [Abelian C₁]
    [Linear k C₁] [HasExt.{u} C₁] [EnoughInjectives C₁] {C₂ : Type*} [Category C₂] [Abelian C₂]
    [Linear k C₂] [HasExt.{u} C₂] [EnoughInjectives C₂] {D : Type*} [Category D] [Abelian D]
    [Linear k D] [HasExt.{u} D] (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive]
    [∀ X, (B.obj X).Linear k] [∀ X, PreservesFiniteLimits (B.obj X)]
    [∀ X, PreservesFiniteColimits (B.obj X)] [∀ Y, (B.flip.obj Y).Additive]
    [∀ Y, (B.flip.obj Y).Linear k] [∀ Y, PreservesFiniteLimits (B.flip.obj Y)]
    [∀ Y, PreservesFiniteColimits (B.flip.obj Y)] {X₁ X X' : C₁} {Y₁ Y Y' : C₂} {p q : ℕ}
    (f : X₁ ⟶ X) (g : Y₁ ⟶ Y) (a : Ext X X' p) (b : Ext Y Y' q) :
    ExtExternal.pairing (k := k) B (rfl : p + q = p + q) ((Ext.mk₀ f).comp a (zero_add p))
        ((Ext.mk₀ g).comp b (zero_add q)) =
      (Ext.mk₀ ((B.flip.obj Y₁).map f ≫ (B.obj X).map g)).comp
        (ExtExternal.pairing (k := k) B (rfl : p + q = p + q) a b) (zero_add _) := by
  rw [ExtExternal.pairing_precomp B (zero_add p) rfl rfl,
    ExtExternal.pairing_precomp_right B (zero_add q) rfl rfl, mul_zero, pow_zero, one_smul,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀_assoc]

/-- The image of a class out of a map whose image factors. -/
theorem mapExactFunctor_mk₀_comp_eq {C : Type*} [Category C] [Abelian C] [HasExt.{u} C]
    {D : Type*} [Category D] [Abelian D] [HasExt.{u} D] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] {X Y Z : C} {W : D} {n : ℕ}
    (g : X ⟶ Y) (r : F.obj X ⟶ W) (e : W ⟶ F.obj Y) (hg : r ≫ e = F.map g) (z : Ext Y Z n) :
    ((Ext.mk₀ g).comp z (zero_add n)).mapExactFunctor F =
      (Ext.mk₀ r).comp ((Ext.mk₀ e).comp (z.mapExactFunctor F) (zero_add n)) (zero_add n) := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀_assoc, hg]

/-- **A piece of families of classes is read back on the open part**, where the classes of the
open part and those read at a fibre are images of one space `H`. -/
theorem exists_mem_of_transport_families {k : Type u} [Field k] {C : Type*} [Category C]
    [Abelian C] [Linear k C] [HasExt.{u} C] {C' : Type*} [Category C'] [Abelian C'] [Linear k C']
    [HasExt.{u} C'] {C₁ : Type*} [Category C₁] [Abelian C₁] [Linear k C₁] [HasExt.{u} C₁]
    {C₂ : Type*} [Category C₂] [Abelian C₂] [Linear k C₂] [HasExt.{u} C₂]
    (R : C ⥤ C') [R.Additive] [R.Linear k] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (G : C₁ ⥤ C') [G.Additive] [G.Linear k] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (S : C₁ ⥤ C₂) [S.Additive] [S.Linear k] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    {P M : C₁} {O L : C} {O₁ : C₂} (φ : R.obj L ⟶ G.obj M)
    (γ : ∀ d, Ext (R.obj O) (G.obj P) d) (γσ : ∀ d, Ext O₁ (S.obj P) d)
    {H : Type u} [AddCommGroup H] [Module k H] [FiniteDimensional k H]
    (π : H →ₗ[k] ∀ n, Ext P M n) (hπ : Function.Bijective π)
    (hres : Function.Injective fun (ξ : ∀ n, Ext O L n) n =>
      ((ξ n).mapExactFunctor R).comp (Ext.mk₀ φ) (add_zero n))
    (hG : ∀ ξ : ∀ n, Ext O L n, ∃ h, ∀ n,
      ((ξ n).mapExactFunctor R).comp (Ext.mk₀ φ) (add_zero
          n) = gradedComp γ (LanglandsSatake.gradedMap G (π h)) n)
    (hγσ : Function.Bijective fun x : ∀ i, Ext P M i => gradedComp γσ
        (LanglandsSatake.gradedMap S x))
    (f : (∀ n, Ext O L n) →ₗ[k] ∀ n, Ext O₁ (S.obj M) n) (hf : Function.Bijective f)
    {U : Submodule k H} (hU : ∀ h ∈ U, ∀ (ξ : ∀ n, Ext O L n),
      (∀ n, ((ξ n).mapExactFunctor R).comp (Ext.mk₀ φ) (add_zero n) =
        gradedComp γ (LanglandsSatake.gradedMap G (π h)) n) →
      ∀ h', f ξ = gradedComp γσ (LanglandsSatake.gradedMap S (π h')) → h' ∈ U)
    {ξ : ∀ n, Ext O L n} {h : H} (hh : h ∈ U) (hξ : f ξ = gradedComp γσ
        (LanglandsSatake.gradedMap S (π h))) :
    ∃ h₀ ∈ U, ∀ n, ((ξ n).mapExactFunctor R).comp (Ext.mk₀ φ) (add_zero n) =
      gradedComp γ (LanglandsSatake.gradedMap G (π h₀)) n := by
  let res : (∀ n, Ext O L n) →ₗ[k] ∀ n, Ext (R.obj O) (G.obj M) n :=
    { toFun := fun ξ => gradedPost (LanglandsSatake.gradedMap R ξ) φ
      map_add' := fun ξ ξ' => by
        rw [gradedMap_add]
        exact map_add (gradedPostLinear k _ φ) _ _
      map_smul' := fun a ξ => by
        rw [gradedMap_smul, RingHom.id_apply]
        exact map_smul (gradedPostLinear k _ φ) _ _ }
  let g : H →ₗ[k] ∀ n, Ext (R.obj O) (G.obj M) n :=
    { toFun := fun h => gradedComp γ (LanglandsSatake.gradedMap G (π h))
      map_add' := fun h h' => by rw [map_add, gradedMap_add, gradedComp_add]
      map_smul' := fun a h => by rw [map_smul, gradedMap_smul, gradedComp_smul, RingHom.id_apply] }
  let E : H →ₗ[k] ∀ n, Ext O₁ (S.obj M) n :=
    { toFun := fun h => gradedComp γσ (LanglandsSatake.gradedMap S (π h))
      map_add' := fun h h' => by rw [map_add, gradedMap_add, gradedComp_add]
      map_smul' := fun a h => by rw [map_smul, gradedMap_smul, gradedComp_smul, RingHom.id_apply] }
  have hE : Function.Bijective E := hγσ.comp hπ
  obtain ⟨h₀, hh₀, hξ₀⟩ := exists_mem_of_transport res hres g
    (fun ξ => (hG ξ).imp fun _ h => (funext h).symm) f hf E hE (U := U)
    (fun h₁ hh₁ ξ₁ hξ₁ => by
      obtain ⟨h₂, h₂e⟩ := hE.2 (f ξ₁)
      exact ⟨h₂, hU h₁ hh₁ ξ₁ (congrFun hξ₁) h₂ h₂e.symm, h₂e⟩) (ξ := ξ) ⟨h, hh, hξ.symm⟩
  exact ⟨h₀, hh₀, congrFun hξ₀⟩

/-- A product of classes out of two maps is carried to a class out of a map which the product
of these maps factors through. -/
theorem exists_pairing_mapExactFunctor_eq {k : Type u} [Field k] {C₁ : Type*} [Category C₁]
    [Abelian C₁] [Linear k C₁] [HasExt.{u} C₁] [EnoughInjectives C₁] {C₂ : Type*} [Category C₂]
    [Abelian C₂] [Linear k C₂] [HasExt.{u} C₂] [EnoughInjectives C₂] {D : Type*} [Category D]
    [Abelian D] [Linear k D] [HasExt.{u} D] {E : Type*} [Category E] [Abelian E] [HasExt.{u} E]
    (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive]
    [∀ X, (B.obj X).Linear k] [∀ X, PreservesFiniteLimits (B.obj X)]
    [∀ X, PreservesFiniteColimits (B.obj X)] [∀ Y, (B.flip.obj Y).Additive]
    [∀ Y, (B.flip.obj Y).Linear k] [∀ Y, PreservesFiniteLimits (B.flip.obj Y)]
    [∀ Y, PreservesFiniteColimits (B.flip.obj Y)] (G : D ⥤ E) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] {X₁ X X' : C₁} {Y₁ Y Y' : C₂} {p q : ℕ}
    (f : X₁ ⟶ X) (g : Y₁ ⟶ Y) (a : Ext X X' p) (b : Ext Y Y' q) {R : E}
    (r : G.obj ((B.obj X₁).obj Y₁) ⟶ R) (t : R ⟶ G.obj ((B.obj X).obj Y))
    (ht : r ≫ t = G.map ((B.flip.obj Y₁).map f ≫ (B.obj X).map g)) :
    ∃ ψ, (ExtExternal.pairing (k := k) B (rfl : p + q = p + q) ((Ext.mk₀ f).comp a (zero_add p))
        ((Ext.mk₀ g).comp b (zero_add q))).mapExactFunctor G =
      (Ext.mk₀ r).comp ψ (zero_add _) :=
  ⟨_, (congrArg (fun z => Ext.mapExactFunctor G z) (pairing_mk₀_comp_mk₀_comp B f g a b)).trans
    (mapExactFunctor_mk₀_comp_eq G _ r t ht _)⟩

end Abstract

section Tensor

universe t w v₁ v₂ v u₁ u₂ v' u'

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w} C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w} C₂]
  {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D] [HasExt.{w} D] (B : C₁ ⥤ C₂ ⥤ D)
  [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k] [∀ X, PreservesFiniteLimits (B.obj X)]
  [∀ X, PreservesFiniteColimits (B.obj X)] [∀ Y, (B.flip.obj Y).Additive]
  [∀ Y, (B.flip.obj Y).Linear k] [∀ Y, PreservesFiniteLimits (B.flip.obj Y)]
  [∀ Y, PreservesFiniteColimits (B.flip.obj Y)] {X X' : C₁} {Y Y' : C₂}
  {U V : Type*} [AddCommMonoid U] [Module k U] [AddCommMonoid V] [Module k V]

/-- The products of the values of two maps into families of classes. -/
def tensorClasses (f : U →ₗ[k] ∀ n, Ext.{w} X X' n) (g : V →ₗ[k] ∀ n, Ext.{w} Y Y' n) :
    U ⊗[k] V →ₗ[k] ∀ n, Ext.{w} ((B.obj X).obj Y) ((B.obj X').obj Y') n :=
  TensorProduct.lift (productClasses.{t, w} k B X X' Y Y') ∘ₗ TensorProduct.map f g

theorem tensorClasses_tmul (f : U →ₗ[k] ∀ n, Ext.{w} X X' n) (g : V →ₗ[k] ∀ n, Ext.{w} Y Y' n)
    (x : U) (y : V) : tensorClasses B f g (x ⊗ₜ y) = productClasses k B X X' Y Y' (f x) (g y) :=
  rfl

end Tensor

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

section General

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [QuasiCompact X.hom] {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

set_option maxHeartbeats 1200000 in
-- the modules of the factors and of the product are compared
omit [QuasiCompact X.hom] in
/-- **A product of classes out of restrictions to closed subsets is carried to a class out of
the restriction to the image of their product.** -/
theorem exists_pairing_eq_restrictToClosed {Y Z : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    [Smooth Z.hom] [Smooth (X ⨯ Y).hom] (σ : X ⨯ Y ⟶ Z) [IsClosedImmersion σ.left]
    [PreservesFiniteLimits (pushforwardDModule σ)]
    [PreservesFiniteColimits (pushforwardDModule σ)] {Z₁ : Set X.left} (hZ₁ : IsClosed Z₁)
    {Z₂ : Set Y.left} (hZ₂ : IsClosed Z₂) {Z₀ : Set Z.left} (hZ₀ : IsClosed Z₀)
    (hσ : ∀ u, (prod.fst : X ⨯ Y ⟶ X).left u ∈ Z₁ → (prod.snd : X ⨯ Y ⟶ Y).left u ∈ Z₂ →
      σ.left u ∈ Z₀)
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf Y)} {j₁ j₂ : ℕ}
    (ψ₁ : Ext ((extendByZero hZ₁.isLocallyClosed).obj M) M' j₁)
    (ψ₂ : Ext ((extendByZero hZ₂.isLocallyClosed).obj N) N' j₂) :
    ∃ ψ, (ExtExternal.pairing (k := k) (externalProduct X Y) (rfl : j₁ + j₂ = j₁ + j₂)
        ((Ext.mk₀ (restrictToClosed M hZ₁)).comp ψ₁ (zero_add j₁))
        ((Ext.mk₀ (restrictToClosed N hZ₂)).comp ψ₂ (zero_add j₂))).mapExactFunctor
          (pushforwardDModule σ) =
      (Ext.mk₀ (restrictToClosed ((pushforwardDModule σ).obj
        (((externalProduct X Y).obj M).obj N)) hZ₀)).comp ψ (zero_add _) := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf Y)
  have := isIso_restrictToClosed (M := (pushforwardDModule σ).obj
    (((externalProduct X Y).obj ((extendByZero hZ₁.isLocallyClosed).obj M)).obj
      ((extendByZero hZ₂.isLocallyClosed).obj N))) hZ₀ fun y hy =>
    Semipurity.isZero_stalkAb_of_isZeroOn (V := ⟨Z₀ᶜ, hZ₀.isOpen_compl⟩)
      ((isZeroOn_pushforwardDModule_iff σ _).2
      (isZeroOn_of_isZero_stalkAb fun v hv => by
        by_cases h₁ : (prod.fst : X ⨯ Y ⟶ X).left v ∈ Z₁
        · exact isZero_stalkAb_externalProduct (U₁ := ⊥) (U₂ := ⟨_, hZ₂.isOpen_compl⟩) _ _
            (.inr ⟨fun y hy => isZero_stalkAb_extendByZero _ _ hy, fun h₂ => hv (hσ v h₁ h₂)⟩)
        · exact isZero_stalkAb_externalProduct (U₁ := ⟨_, hZ₁.isOpen_compl⟩) (U₂ := ⊥) _ _
            (.inl ⟨fun y hy => isZero_stalkAb_extendByZero _ _ hy, h₁⟩))) hy
  refine exists_pairing_mapExactFunctor_eq (externalProduct X Y) (pushforwardDModule σ)
    (restrictToClosed M hZ₁) (restrictToClosed N hZ₂) ψ₁ ψ₂
    (restrictToClosed ((pushforwardDModule σ).obj (((externalProduct X Y).obj M).obj N)) hZ₀)
    ((extendByZero hZ₀.isLocallyClosed).map ((pushforwardDModule σ).map
      (((externalProduct X Y).flip.obj N).map (restrictToClosed M hZ₁) ≫
        ((externalProduct X Y).obj _).map (restrictToClosed N hZ₂))) ≫
      inv (restrictToClosed ((pushforwardDModule σ).obj
      (((externalProduct X Y).obj ((extendByZero hZ₁.isLocallyClosed).obj M)).obj
        ((extendByZero hZ₂.isLocallyClosed).obj N))) hZ₀)) ?_
  exact ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ inv _) (restrictToClosed_naturality _ hZ₀).symm).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (IsIso.hom_inv_id _)).trans (Category.comp_id _)))))

/-- The classes of an element of one degree are supported where its parts are. -/
theorem levelClasses_lof_mem_classesOutside {U : X.left.Opens} {e : ℤ}
    (y : ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e))
    (hy : ∀ n p, y n p ∈ classesOutside U (structureModuleOfDim X n) M p.1)
    {x : (totalPointPushforward X).obj M}
    (hx : toTotal (totalPointPushforward_eq X) M (DirectSum.lof k ℤ
      (fun e => ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) e y) = x) (i : ℕ) :
    levelClasses X x i ∈ classesOutside U (structureModule X) M i := by
  rw [← sum_part_eq_of_lof_eq (totalPointPushforward_eq X) (A := ofPart X M) rfl
    (isZero_structureModuleOfDim X) e y hx, map_sum, Finset.sum_apply]
  refine AddSubgroup.sum_mem _ fun n _ => ?_
  by_cases hn : 0 ≤ (n : ℤ) + e
  swap
  · have : IsEmpty { p : ℕ // (p : ℤ) = (n : ℤ) + e } :=
      ⟨fun p => hn (by have := p.2; omega)⟩
    rw [Subsingleton.elim (y n) 0, map_zero, map_zero]
    exact zero_mem _
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le hn
  change DirectSum.component k ℕ (fun p => Ext (structureModule X) M p) i
    (classesEquiv _ M (ofPart X M n e (y n))) ∈ _
  rw [classesEquiv_ofPart _ M hp.symm, DirectSum.component.of]
  split_ifs with h
  · subst h
    refine show FactorsOutside (R := differentialOperatorSheaf X) U _ from ?_
    rw [Ext.comp_hom, ShiftedHom.comp, ← Category.assoc]
    have hw : FactorsOutside (R := differentialOperatorSheaf X) U (y n ⟨p, hp.symm⟩).hom :=
      hy n ⟨p, hp.symm⟩
    exact ((hw.shift _).precomp _).comp _
  · exact zero_mem _

omit [QuasiCompact X.hom] in
set_option maxHeartbeats 1600000 in
-- the original needs nearly as many as the default allows
/-- Products of families supported on two closed subsets are supported on their product. -/
theorem productClasses_mem_classesOutside {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    [Smooth (X ⨯ Y).hom] {U₁ : X.left.Opens} {U₂ : Y.left.Opens} {U : (X ⨯ Y).left.Opens}
    (hU : U ≤ (prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ U₁ ⊔ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ U₂)
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf Y)} {a : ∀ n, Ext M M' n}
    {b : ∀ n, Ext N N' n} (ha : ∀ n, a n ∈ classesOutside U₁ M M' n)
    (hb : ∀ n, b n ∈ classesOutside U₂ N N' n) (i : ℕ) :
    productClasses k (externalProduct X Y) M M' N N' a b i ∈ classesOutside U
      (((externalProduct X Y).obj M).obj N) (((externalProduct X Y).obj M').obj N') i :=
          zeta% clean% by
  change gradedComp (LanglandsSatake.gradedMap ((externalProduct X Y).flip.obj N) a)
    (LanglandsSatake.gradedMap ((externalProduct X Y).obj M') b) i ∈ _
  rw [gradedComp_eq]
  refine AddSubgroup.sum_mem _ fun p hp => ?_
  rw [compIn, dif_pos (Finset.HasAntidiagonal.mem_antidiagonal.1 hp)]
  exact pairing_mem_classesOutside hU (Finset.HasAntidiagonal.mem_antidiagonal.1 hp) (ha p.1)
    (hb p.2)

end General

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) {ρ : MatrixRealisation k H}
  {P : BorelTorus k H X} (F : ∀ i, FDComod.WeightFrame P.torus (ρ.coeff i)) {a b c : ℕ}
  [Smooth (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k).hom]

/-- The open of a level missing the flag closure keeps the classes of weight `l`. -/
theorem levelClasses_mem_classesOutside
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hA : ρ.IsSatakeModule P a A) {l : X →+ ℤ}
    {x : (totalPointPushforward (ρ.latticeAmbient a k)).obj A}
    (hx : x ∈ ρ.closureWeightsTotal P a l A) (i : ℕ) :
    levelClasses (ρ.latticeAmbient a k) x i ∈
      classesOutside (flagOpen hG F a l) (structureModule (ρ.latticeAmbient a k)) A i := by
  obtain ⟨y, hy, hyx⟩ := hx
  exact levelClasses_lof_mem_classesOutside y
    (fun n p => mem_classesOutside_flagClosure hG F hA hy n p) hyx i

variable (P) in
/-- The products of weights `(l, m)` with `l + m = w` or of degree above that of `w`. -/
def aboveWeights (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k)))
    (B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))) (w : X →+ ℤ) :
    Submodule k (((totalPointPushforward (ρ.latticeAmbient a k)).obj A : Type u) ⊗[k]
      ((totalPointPushforward (ρ.latticeAmbient c k)).obj B : Type u)) :=
  ⨆ (l : X →+ ℤ) (m : X →+ ℤ) (_ : l + m = w ∨ w P.twoRho < (l + m) P.twoRho),
    Submodule.map₂ (TensorProduct.mk k _ _) (ρ.closureWeightsTotal P a l A)
      (ρ.closureWeightsTotal P c m B)

variable {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
  (hA : ρ.IsSatakeModule P a A) (hB : ρ.IsSatakeModule P c B)

include hA hB in
/-- **Products of classes of weights `l` and `m` live on the flag closures.** -/
theorem tensorClasses_mem_classesOutside {l m : X →+ ℤ}
    {x : (totalPointPushforward (ρ.latticeAmbient a k)).obj A}
    (hx : x ∈ ρ.closureWeightsTotal P a l A)
    {y : (totalPointPushforward (ρ.latticeAmbient c k)).obj B}
    (hy : y ∈ ρ.closureWeightsTotal P c m B) (i : ℕ) :
    (tensorClasses (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k))
          (levelClasses (ρ.latticeAmbient a k) (M := A))
          (levelClasses (ρ.latticeAmbient c k) (M := B))) (x ⊗ₜ y) i ∈
      classesOutside (pairFlagOpen hG F l m) _
      (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj A).obj B) i := by
  rw [tensorClasses_tmul]
  exact productClasses_mem_classesOutside le_rfl (levelClasses_mem_classesOutside hG F hA hx)
    (levelClasses_mem_classesOutside hG F hB hy) i

section Family

variable {R : Type u} [CommRing R] [Algebra k R]
  [Smooth ((ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⨯ baseOver k R).hom]
  {T V : Over (Spec (CommRingCat.of k))} [Smooth T.hom] [Smooth V.hom]
  (p : T ⟶ ρ.latticeAmbient b k) {D : T.left.Opens}
  (hD : ∀ W, IsAffineOpen W → IsAffineOpen (D ⊓ W))
  (j : V ⟶ T) [IsOpenImmersion j.left] (hj : j.left.opensRange = D)
  (σ : (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⨯ baseOver k R ⟶ V)
  [IsClosedImmersion σ.left]
  (hsum : ∀ l m : X →+ ℤ, (σ ≫ j ≫ p).left ⁻¹ᵁ flagOpen hG F b (l + m) ≤
    (prod.fst : _ ⨯ baseOver k R ⟶ ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k).left ⁻¹ᵁ
      pairFlagOpen hG F l m)
  [PreservesFiniteLimits (pushforwardDModule σ)] [PreservesFiniteColimits (pushforwardDModule σ)]
  [PreservesFiniteLimits (modulePullback
    (prod.fst : _ ⨯ baseOver k R ⟶ ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k))]
  [PreservesFiniteColimits (modulePullback
    (prod.fst : _ ⨯ baseOver k R ⟶ ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k))]
  {L : SheafOfModules.{u} (differentialOperatorSheaf T)}
  (φ : (restrictDModules j).obj L ≅ (modulePullback prod.fst ⋙ pushforwardDModule σ).obj
    (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj A).obj B))
  {O : SheafOfModules.{u} (differentialOperatorSheaf T)}
  (γ : ∀ d, Ext ((restrictDModules j).obj O) ((modulePullback prod.fst ⋙
    pushforwardDModule σ).obj (((externalProduct (ρ.latticeAmbient a k)
      (ρ.latticeAmbient c k)).obj (structureModule (ρ.latticeAmbient a k))).obj
        (structureModule (ρ.latticeAmbient c k)))) d)

omit [Smooth T.hom] in
include hA hB hsum in
set_option maxHeartbeats 1000000 in
-- the classes of the open part are compared with those of the products
/-- **The classes of the open part of products of weights of sum `w` or of degree above it are
supported off an open containing a closed subset avoided by the flag closures of those sums.** -/
theorem exists_open_gradedComp_mem_classesOutside {w : X →+ ℤ}
    {Z₀ : Set (ρ.latticeAmbient b k).left}
    (hZ : ∀ v : X →+ ℤ, v = w ∨ w P.twoRho < v P.twoRho → Disjoint (flagClosure F b v) Z₀)
    {h : ((totalPointPushforward (ρ.latticeAmbient a k)).obj A : Type u) ⊗[k]
      ((totalPointPushforward (ρ.latticeAmbient c k)).obj B : Type u)}
    (hh : h ∈ aboveWeights P A B w) :
    ∃ W : (ρ.latticeAmbient b k).left.Opens, Z₀ ⊆ W ∧ ∀ n,
      gradedComp γ (LanglandsSatake.gradedMap (modulePullback prod.fst ⋙ pushforwardDModule σ)
        (tensorClasses (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k))
          (levelClasses (ρ.latticeAmbient a k) (M := A))
          (levelClasses (ρ.latticeAmbient c k) (M := B)) h)) n ∈
        classesOutside ((j ≫ p).left ⁻¹ᵁ W) ((restrictDModules j).obj O) _ n := by
  let G := modulePullback (prod.fst : _ ⨯ baseOver k R ⟶
    ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⋙ pushforwardDModule σ
  refine forall_mem_iSup_map₂ _ _ _ (fun h => ∃ W : (ρ.latticeAmbient b k).left.Opens,
    Z₀ ⊆ W ∧ ∀ n, gradedComp γ (LanglandsSatake.gradedMap G
        (tensorClasses (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k))
          (levelClasses (ρ.latticeAmbient a k) (M := A))
          (levelClasses (ρ.latticeAmbient c k) (M := B)) h)) n ∈
      classesOutside ((j ≫ p).left ⁻¹ᵁ W) _ _ n) ?_ ?_ ?_ hh
  · refine ⟨⊤, fun _ _ => trivial, fun n => ?_⟩
    rw [map_zero, show gradedComp γ (LanglandsSatake.gradedMap G 0) = 0 from
      add_left_cancel (a := gradedComp γ (LanglandsSatake.gradedMap G 0))
        (by rw [← gradedComp_add, ← gradedMap_add, add_zero, add_zero])]
    exact zero_mem _
  · rintro h₁ h₂ ⟨W₁, hW₁, H₁⟩ ⟨W₂, hW₂, H₂⟩
    refine ⟨W₁ ⊓ W₂, Set.subset_inter hW₁ hW₂, fun n => ?_⟩
    rw [map_add, gradedMap_add, gradedComp_add]
    exact add_mem (classesOutside_mono (U := (j ≫ p).left ⁻¹ᵁ W₁) (U' := (j ≫ p).left ⁻¹ᵁ (W₁ ⊓ W₂))
      (fun y hy => hy.1) _ _ _ (H₁ n))
      (classesOutside_mono (U := (j ≫ p).left ⁻¹ᵁ W₂) (U' := (j ≫ p).left ⁻¹ᵁ (W₁ ⊓ W₂))
      (fun y hy => hy.2) _ _ _ (H₂ n))
  intro l m hlm x hx y hy
  refine ⟨flagOpen hG F b (l + m), (hZ _ hlm).subset_compl_left, fun n => ?_⟩
  refine gradedComp_mem_classesOutside G (fun M hM v hv => ?_) γ _
    (tensorClasses_mem_classesOutside hG F hA hB hx hy) n
  refine Semipurity.isZero_stalkAb_of_isZeroOn ((isZeroOn_pushforwardDModule_iff σ _).2
    (isZeroOn_of_isZero_stalkAb fun u hu => ?_)) hv
  exact @AddCommGrpCat.isZero_of_subsingleton _ (subsingleton_stalk_transferPullback _ M
    (AddCommGrpCat.subsingleton_of_isZero (hM _ (hsum l m hu))))

variable (s : Γ(T.left, ⊤)) [(sliceImage p s).Additive] [PreservesFiniteLimits (sliceImage p s)]
  [PreservesFiniteColimits (sliceImage p s)]
  {K : SheafOfModules.{u} (differentialOperatorSheaf T)} (hK : isQuasicoherentDModule T K)
  [IsIso ((extendFromOpenUnit D (differentialOperatorSheaf T)).app K)] (e : Ext L K 1)
  {A' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
  (ε : K ⟶ (sliceImage p s).obj A')
  {O₀ : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
  (γ₀ : Ext O ((sliceImage p s).obj O₀) 1)

include hA hB hsum hD hj hK in
set_option maxHeartbeats 1000000 in
-- the classes of the open part are compared with those of the slice
/-- **Products of weights of sum `w` or of degree above it on the open part die at a fibre on the
closed subsets avoided by the flag closures of those sums.** -/
theorem comp_comp_eq_zero_of_aboveWeights {w : X →+ ℤ}
    {Z₀ : Set (ρ.latticeAmbient b k).left} (hZ₀ : IsClosed Z₀)
    (hZ : ∀ v : X →+ ℤ, v = w ∨ w P.twoRho < v P.twoRho → Disjoint (flagClosure F b v) Z₀)
    {h : ((totalPointPushforward (ρ.latticeAmbient a k)).obj A : Type u) ⊗[k]
      ((totalPointPushforward (ρ.latticeAmbient c k)).obj B : Type u)}
    (hh : h ∈ aboveWeights P A B w) (ξ : ∀ n, Ext O L n) (hξ : ∀ n,
      ((ξ n).mapExactFunctor (restrictDModules j)).comp (Ext.mk₀ φ.hom) (add_zero n) =
        gradedComp γ (LanglandsSatake.gradedMap (modulePullback prod.fst ⋙ pushforwardDModule σ)
          (tensorClasses (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k))
          (levelClasses (ρ.latticeAmbient a k) (M := A))
          (levelClasses (ρ.latticeAmbient c k) (M := B)) h)) n)
    {n i r : ℕ} (hi : n + i = r)
    {N : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hγ₀ : Function.Injective (gysinClass (sliceImage p s) γ₀ (N := N) (rfl : 1 + r = 1 + r)))
    (z : Ext O₀ A' n) (hz : gysinClass (sliceImage p s) γ₀ (add_comm 1 n) z =
      (ξ n).comp (e.comp (Ext.mk₀ ε) (add_zero 1)) rfl)
    (ψ : Ext ((extendByZero hZ₀.isLocallyClosed).obj A') N i) :
    z.comp ((Ext.mk₀ (restrictToClosed A' hZ₀)).comp ψ (zero_add i)) hi = 0 := by
  obtain ⟨W, hZW, hW⟩ :=
    exists_open_gradedComp_mem_classesOutside hG F hA hB p j σ hsum γ hZ hh
  refine comp_comp_eq_zero_of_openPart hD j hj p s hK e φ (U' := (j ≫ p).left ⁻¹ᵁ W)
    (Ω := p.left ⁻¹ᵁ W) (fun _ hy => hy) ε γ₀ hZ₀ (fun _ hy _ => hZW hy) hi hγ₀ z (ξ n) ?_ hz ψ
  rw [hξ n]
  exact hW n

end Family

section Detection

variable (σ₀ : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶ ρ.latticeAmbient b k)
  [IsClosedImmersion σ₀.left]
  [PreservesFiniteLimits (pushforwardDModule σ₀)] [PreservesFiniteColimits (pushforwardDModule σ₀)]
  {O₁ : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
  (γσ : ∀ d, Ext O₁ ((pushforwardDModule σ₀).obj (((externalProduct (ρ.latticeAmbient a k)
    (ρ.latticeAmbient c k)).obj (structureModule (ρ.latticeAmbient a k))).obj
      (structureModule (ρ.latticeAmbient c k)))) d)

include hG hA hB in
set_option maxHeartbeats 1000000 in
-- the classes of the fibre are compared with those of the products
/-- **Products of weights read at a fibre where the module is the direct image of the product**:
when those of the pairs of weights `(l, m)` with sum neither `w` nor of degree above it die on
the images of their closures. -/
theorem mem_aboveWeights_of_comp_eq_zero
    (hγσ : ∀ M, Function.Injective fun x : ∀ i, Ext (((externalProduct (ρ.latticeAmbient a k)
      (ρ.latticeAmbient c k)).obj (structureModule (ρ.latticeAmbient a k))).obj
        (structureModule (ρ.latticeAmbient c k))) M i =>
          gradedComp γσ (LanglandsSatake.gradedMap (pushforwardDModule σ₀) x)) {w : X →+ ℤ}
    (h : ((totalPointPushforward (ρ.latticeAmbient a k)).obj A : Type u) ⊗[k]
      ((totalPointPushforward (ρ.latticeAmbient c k)).obj B : Type u))
    (hh : ∀ l m : X →+ ℤ, ¬(l + m = w ∨ w P.twoRho < (l + m) P.twoRho) →
      ∀ {Z₀ : Set (ρ.latticeAmbient b k).left} (hZ₀ : IsClosed Z₀),
      Z₀ = σ₀.left '' ((prod.fst : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶ _).left ⁻¹'
          ρ.semiInfiniteClosure P a l ∩
        (prod.snd : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶ _).left ⁻¹'
          ρ.semiInfiniteClosure P c m) →
      ∀ (n₁ n₂ n i r : ℕ) (hi : n + i = r) (ψ : Ext ((extendByZero hZ₀.isLocallyClosed).obj
        ((pushforwardDModule σ₀).obj
          (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj A).obj B)))
        ((pushforwardDModule σ₀).obj (((externalProduct (ρ.latticeAmbient a k)
          (ρ.latticeAmbient c k)).obj (structureModuleOfDim (ρ.latticeAmbient a k) n₁)).obj
            (structureModuleOfDim (ρ.latticeAmbient c k) n₂))) i),
        (gradedComp γσ (LanglandsSatake.gradedMap (pushforwardDModule σ₀)
        (tensorClasses (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k))
          (levelClasses (ρ.latticeAmbient a k) (M := A))
          (levelClasses (ρ.latticeAmbient c k) (M := B)) h)) n).comp
          ((Ext.mk₀ (restrictToClosed _ hZ₀)).comp ψ (zero_add i)) hi = 0) :
    h ∈ aboveWeights P A B w := by
  refine mem_iSup_weights_of_pairing_eq_zero ρ P hG hA hB _ h
    fun l m hQ n₁ n₂ j₁ j₂ i ψ₁ ψ₂ => ?_
  have hZ₀ : IsClosed (σ₀.left '' ((prod.fst : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶
      _).left ⁻¹' ρ.semiInfiniteClosure P a l ∩
    (prod.snd : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶ _).left ⁻¹'
      ρ.semiInfiniteClosure P c m)) := σ₀.left.isClosedEmbedding.isClosedMap _
    (((ρ.isClosed_semiInfiniteClosure P a l).preimage (Scheme.Hom.continuous _)).inter
      ((ρ.isClosed_semiInfiniteClosure P c m).preimage (Scheme.Hom.continuous _)))
  obtain ⟨ψ, hψ⟩ := exists_pairing_eq_restrictToClosed σ₀
    (ρ.isClosed_semiInfiniteClosure P a l) (ρ.isClosed_semiInfiniteClosure P c m) hZ₀
    (fun v h₁ h₂ => ⟨v, ⟨h₁, h₂⟩, rfl⟩) ψ₁ ψ₂
  refine comp_eq_zero_of_gradedComp (pushforwardDModule σ₀) γσ (hγσ _)
        (tensorClasses (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k))
          (levelClasses (ρ.latticeAmbient a k) (M := A))
          (levelClasses (ρ.latticeAmbient c k) (M := B)) h) _
    (fun q => ?_) i
  rw [hψ]
  exact hh l m hQ hZ₀ rfl n₁ n₂ q _ _ rfl ψ

end Detection

section Transport

variable {R : Type u} [CommRing R] [Algebra k R]
  [Smooth ((ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⨯ baseOver k R).hom]
  {T V : Over (Spec (CommRingCat.of k))} [Smooth T.hom] [Smooth V.hom]
  (p : T ⟶ ρ.latticeAmbient b k) {D : T.left.Opens}
  (hD : ∀ W, IsAffineOpen W → IsAffineOpen (D ⊓ W))
  (j : V ⟶ T) [IsOpenImmersion j.left] (hj : j.left.opensRange = D)
  (σ : (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⨯ baseOver k R ⟶ V)
  [IsClosedImmersion σ.left]
  (hsum : ∀ l m : X →+ ℤ, (σ ≫ j ≫ p).left ⁻¹ᵁ flagOpen hG F b (l + m) ≤
    (prod.fst : _ ⨯ baseOver k R ⟶ ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k).left ⁻¹ᵁ
      pairFlagOpen hG F l m)
  [PreservesFiniteLimits (pushforwardDModule σ)] [PreservesFiniteColimits (pushforwardDModule σ)]
  [PreservesFiniteLimits (modulePullback
    (prod.fst : _ ⨯ baseOver k R ⟶ ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k))]
  [PreservesFiniteColimits (modulePullback
    (prod.fst : _ ⨯ baseOver k R ⟶ ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k))]
  {L : SheafOfModules.{u} (differentialOperatorSheaf T)}
  (φ : (restrictDModules j).obj L ≅ (modulePullback prod.fst ⋙ pushforwardDModule σ).obj
    (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj A).obj B))
  {O : SheafOfModules.{u} (differentialOperatorSheaf T)}
  (γ : ∀ d, Ext ((restrictDModules j).obj O) ((modulePullback prod.fst ⋙
    pushforwardDModule σ).obj (((externalProduct (ρ.latticeAmbient a k)
      (ρ.latticeAmbient c k)).obj (structureModule (ρ.latticeAmbient a k))).obj
        (structureModule (ρ.latticeAmbient c k)))) d)
  (hres : Function.Injective fun (ξ : ∀ n, Ext O L n) n =>
    ((ξ n).mapExactFunctor (restrictDModules j)).comp (Ext.mk₀ φ.hom) (add_zero n))
  (hG' : ∀ ξ : ∀ n, Ext O L n, ∃ h, ∀ n,
    ((ξ n).mapExactFunctor (restrictDModules j)).comp (Ext.mk₀ φ.hom) (add_zero n) =
      gradedComp γ (LanglandsSatake.gradedMap (modulePullback prod.fst ⋙ pushforwardDModule σ)
        (tensorClasses (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k))
          (levelClasses (ρ.latticeAmbient a k) (M := A))
          (levelClasses (ρ.latticeAmbient c k) (M := B)) h)) n)
  -- the fibre where the module is the direct image of the product
  (σ₀ : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶ ρ.latticeAmbient b k)
  [IsClosedImmersion σ₀.left]
  [PreservesFiniteLimits (pushforwardDModule σ₀)] [PreservesFiniteColimits (pushforwardDModule σ₀)]
  {O₁ : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
  (γσ : ∀ d, Ext O₁ ((pushforwardDModule σ₀).obj (((externalProduct (ρ.latticeAmbient a k)
    (ρ.latticeAmbient c k)).obj (structureModule (ρ.latticeAmbient a k))).obj
      (structureModule (ρ.latticeAmbient c k)))) d)
  (hγσ : ∀ M, Function.Bijective fun x : ∀ i, Ext (((externalProduct (ρ.latticeAmbient a k)
    (ρ.latticeAmbient c k)).obj (structureModule (ρ.latticeAmbient a k))).obj
      (structureModule (ρ.latticeAmbient c k))) M i =>
        gradedComp γσ (LanglandsSatake.gradedMap (pushforwardDModule σ₀) x))
  (hpair : Function.Bijective
        (tensorClasses (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k))
          (levelClasses (ρ.latticeAmbient a k) (M := A))
          (levelClasses (ρ.latticeAmbient c k) (M := B))))
  (s₁ : Γ(T.left, ⊤)) [(sliceImage p s₁).Additive] [PreservesFiniteLimits (sliceImage p s₁)]
  [PreservesFiniteColimits (sliceImage p s₁)]
  {K₁ : SheafOfModules.{u} (differentialOperatorSheaf T)} (hK₁ : isQuasicoherentDModule T K₁)
  [IsIso ((extendFromOpenUnit D (differentialOperatorSheaf T)).app K₁)] (e₁ : Ext L K₁ 1)
  (ε₁ : K₁ ⟶ (sliceImage p s₁).obj ((pushforwardDModule σ₀).obj
    (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj A).obj B)))
  (γ₁ : Ext O ((sliceImage p s₁).obj O₁) 1)
  (f : (∀ n, Ext O L n) →ₗ[k] ∀ n, Ext O₁ ((pushforwardDModule σ₀).obj
    (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj A).obj B)) n)
  (hf : Function.Bijective f)
  (hread : ∀ ξ n, gysinClass (sliceImage p s₁) γ₁ (add_comm 1 n) (f ξ n) =
    (ξ n).comp (e₁.comp (Ext.mk₀ ε₁) (add_zero 1)) rfl)
  (hγ₁ : ∀ (n₁ n₂ r : ℕ), Function.Injective (gysinClass (sliceImage p s₁) γ₁
    (N := (pushforwardDModule σ₀).obj (((externalProduct (ρ.latticeAmbient a k)
      (ρ.latticeAmbient c k)).obj (structureModuleOfDim (ρ.latticeAmbient a k) n₁)).obj
        (structureModuleOfDim (ρ.latticeAmbient c k) n₂))) (rfl : 1 + r = 1 + r)))
  -- a fibre read through a module determined on the open part
  (s : Γ(T.left, ⊤)) [(sliceImage p s).Additive] [PreservesFiniteLimits (sliceImage p s)]
  [PreservesFiniteColimits (sliceImage p s)]
  {K : SheafOfModules.{u} (differentialOperatorSheaf T)} (hK : isQuasicoherentDModule T K)
  [IsIso ((extendFromOpenUnit D (differentialOperatorSheaf T)).app K)] (e : Ext L K 1)
  {A' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
  (ε : K ⟶ (sliceImage p s).obj A')
  {O₀ : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
  (γ₀ : Ext O ((sliceImage p s).obj O₀) 1)

include hA hB hD hj hsum hres hG' hγσ hpair hf hread hK₁ hγ₁ hK in
set_option maxHeartbeats 2000000 in
-- the classes of the open part are compared with those of two fibres
/-- **The weight at a fibre of a class of the family**: a class which reads at the fibre `s₁`
as products of weights of sum `w` or of degree above it restricts at the fibre `s` as classes that
die on the closures of the other orbits of at most the degree of `w`. -/
theorem comp_comp_eq_zero_of_family {w : X →+ ℤ}
    (hdisj : ∀ l m v : X →+ ℤ, ¬(l + m = w ∨ w P.twoRho < (l + m) P.twoRho) →
      v = w ∨ w P.twoRho < v P.twoRho → ∀ u,
      (prod.fst : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶ _).left u ∈
        ρ.semiInfiniteClosure P a l →
      (prod.snd : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶ _).left u ∈
        ρ.semiInfiniteClosure P c m → σ₀.left u ∉ flagClosure F b v)
    {ξ : ∀ n, Ext O L n} {h : ((totalPointPushforward (ρ.latticeAmbient a k)).obj A : Type u) ⊗[k]
      ((totalPointPushforward (ρ.latticeAmbient c k)).obj B : Type u)}
    (hh : h ∈ aboveWeights P A B w)
    (hξ : f ξ = gradedComp γσ (LanglandsSatake.gradedMap (pushforwardDModule σ₀)
        (tensorClasses (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k))
          (levelClasses (ρ.latticeAmbient a k) (M := A))
          (levelClasses (ρ.latticeAmbient c k) (M := B)) h)))
    {q : X →+ ℤ} (hq : q ≠ w) (hqd : q P.twoRho ≤ w P.twoRho) {n i r : ℕ} (hi : n + i = r)
    {N : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hγ₀ : Function.Injective (gysinClass (sliceImage p s) γ₀ (N := N) (rfl : 1 + r = 1 + r)))
    (z : Ext O₀ A' n) (hz : gysinClass (sliceImage p s) γ₀ (add_comm 1 n) z =
      (ξ n).comp (e.comp (Ext.mk₀ ε) (add_zero 1)) rfl)
    (ψ : Ext ((extendByZero (ρ.isClosed_semiInfiniteClosure P b q).isLocallyClosed).obj A') N i) :
    z.comp ((Ext.mk₀ (restrictToClosed A' (ρ.isClosed_semiInfiniteClosure P b q))).comp ψ
      (zero_add i)) hi = 0 := zeta% reduceProj% clean% by
  have := finite_totalPointPushforward hG P ρ a hA
  have := finite_totalPointPushforward hG P ρ c hB
  have := linear_restrictDModules (k := k) j
  have : (modulePullback (prod.fst : _ ⨯ baseOver k R ⟶
      ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k)).Linear k := linear_transferPullback _
  obtain ⟨h₀, hh₀, hξ₀⟩ := exists_mem_of_transport_families (restrictDModules j)
    (modulePullback prod.fst ⋙ pushforwardDModule σ) (pushforwardDModule σ₀) φ.hom γ γσ
    (tensorClasses (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k))
          (levelClasses (ρ.latticeAmbient a k) (M := A))
          (levelClasses (ρ.latticeAmbient c k) (M := B)))
    hpair hres hG' (hγσ _) f hf (U := aboveWeights P A B w)
    (fun h₁ hh₁ ξ₁ hξ₁ h₂ h₂e =>
      mem_aboveWeights_of_comp_eq_zero hG hA hB σ₀ γσ (fun M => (hγσ M).1) h₂
        fun l m hlm Z₀ hZ₀ hZ₀e n₁ n₂ n' i' r' hi' ψ' =>
          (congrArg (fun x => Ext.comp x _ hi') (congrFun h₂e n').symm).trans
            (comp_comp_eq_zero_of_aboveWeights hG F hA hB p hD j hj σ hsum φ γ s₁ hK₁ e₁ ε₁ γ₁
              hZ₀ (fun v hv => Set.disjoint_right.2 fun y hy => by
                rw [hZ₀e] at hy
                obtain ⟨u, ⟨hu₁, hu₂⟩, rfl⟩ := hy
                exact hdisj l m v hlm hv u hu₁ hu₂)
              hh₁ ξ₁ hξ₁ hi' (hγ₁ n₁ n₂ r') (f ξ₁ n') (hread ξ₁ n') ψ'))
    hh hξ
  exact comp_comp_eq_zero_of_aboveWeights hG F hA hB p hD j hj σ hsum φ γ s hK e ε γ₀
    (ρ.isClosed_semiInfiniteClosure P b q) (fun v hv => by
      rcases hv with rfl | hv
      · exact disjoint_flagClosure_semiInfiniteClosure F hG hq hqd
      · exact disjoint_flagClosure_semiInfiniteClosure F hG
          (fun h => absurd hv (not_lt.2 (h ▸ hqd))) (hqd.trans hv.le))
    hh₀ ξ hξ₀ hi hγ₀ z hz ψ

end Transport

end SatakePackage.LanglandsSatake

end
