import Canon.Lemmas.Supergeometry.InternalTwist.Transformation

/-!
# The category of natural transformations

Natural transformations between two functors from the bordism category over a manifold to
topological algebras form a groupoid.

## Main definitions

* `Supermanifold.BimoduleSheaf.Composite.transport`: composites of isomorphic bimodules.
* `Supermanifold.InternalFunctor.Transformation.Iso.refl`,
  `Supermanifold.InternalFunctor.Transformation.Iso.trans`: identities and composites.
-/

open CategoryTheory TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf

/-- An operator as a map of families over the identity. -/
def ModuleSheaf.Operator.toCohomomorphism {S : Supermanifold.{u}} {V W : ModuleSheaf S}
    (L : Operator V W) : Cohomomorphism (.id S) V W where
  app U := (L.app U).toAddMonoidHom
  continuous := L.continuous
  natural := L.natural
  app_smul := L.map_smul
  app_parity := L.map_parity

section

variable {S : Supermanifold.{u}} {A₂ A₁ A₀ : AlgebraSheaf S} {B₂ B₂' : BimoduleSheaf A₂ A₁}
  {B₁ : BimoduleSheaf A₁ A₀}

/-- A composite of `B₂` and `B₁` is one of every bimodule isomorphic to `B₂` and `B₁`. -/
def BimoduleSheaf.Composite.transport (Q : BimoduleSheaf.Composite B₂ B₁)
    (h : Operator B₂'.obj B₂.obj) (k : Operator B₂.obj B₂'.obj)
    (hk : ∀ U x, h.app U (k.app U x) = x) (kh : ∀ U x, k.app U (h.app U x) = x)
    (h_left : ∀ U a x, h.app U (B₂'.left.app U a x) = B₂.left.app U a (h.app U x))
    (h_right : ∀ U x a, h.app U (B₂'.right.app U x a) = B₂.right.app U (h.app U x) a) :
    BimoduleSheaf.Composite B₂' B₁ where
  bimodule := Q.bimodule
  tmul := Q.tmul.precomp h (.id _)
  isComposite :=
    { isTensorOver := by
        refine ⟨fun U x a y => ?_, fun W b hb => ?_⟩
        · exact (congrArg (Q.tmul.app U · y) (h_right U x a)).trans
            (Q.isComposite.isTensorOver.1 U _ a y)
        · have k_right : ∀ U x a, k.app U (B₂.right.app U x a) = B₂'.right.app U (k.app U x) a :=
            fun U x a => (congrArg (fun x => k.app U (B₂.right.app U x a)) (hk U x).symm).trans
              ((congrArg (k.app U) (h_right U _ a).symm).trans (kh U _))
          obtain ⟨L, hL, hu⟩ := Q.isComposite.isTensorOver.2 W (b.precomp k (.id _))
            fun U x a y => (congrArg (b.app U · y) (k_right U x a)).trans (hb U _ a y)
          refine ⟨L, fun U x y => (hL U _ y).trans (congrArg (b.app U · y) (kh U x)),
            fun L' hL' => hu L' fun U x y => ?_⟩
          exact (congrArg (fun x => L'.app U (Q.tmul.app U x y)) (hk U x).symm).trans (hL' U _ y)
      left := fun U a x y => (congrArg (Q.tmul.app U · y) (h_left U a x)).trans
        (Q.isComposite.left U a _ y)
      right := fun U x y a => Q.isComposite.right U _ y a }

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type u}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]

namespace InternalFunctor

variable {F G : InternalFunctor I X} {𝕜 : Type} [RCLike 𝕜] {E₁ E₂ E₃ : F.Transformation G 𝕜}

/-- The identity. -/
def Transformation.Iso.refl (E₁ : F.Transformation G 𝕜) : E₁.Iso E₁ where
  hom _ := .id _
  inv _ := .id _
  inv_hom _ _ _ := rfl
  hom_inv _ _ _ := rfl
  hom_scalars _ _ _ _ := rfl
  hom_left _ _ _ _ := rfl
  hom_right _ _ _ _ := rfl
  hom_map _ _ _ := rfl
  hom_union _ _ _ _ := rfl
  hom_one _ _ := rfl
  hom_nu B Q Q' L hL U x e := (E₁.map_nu (.id B) Q' Q L.toCohomomorphism (fun U e y =>
    (hL U e y).trans (congrArg₂ (Q'.tmul.app U · ·) (E₁.onObjects.map_id _ U e).symm
      (F.onBordisms.map_id B U y).symm)) U x e).trans (congrArg₂ ((E₁.nu B Q').app U · ·)
        (G.onBordisms.map_id B U x) (E₁.onObjects.map_id _ U e))

/-- The composite of two isomorphisms. -/
def Transformation.Iso.trans (θ : E₁.Iso E₂) (θ' : E₂.Iso E₃) : E₁.Iso E₃ where
  hom A := (θ'.hom A).comp (θ.hom A)
  inv A := (θ.inv A).comp (θ'.inv A)
  inv_hom A U x := (congrArg ((θ.inv A).app U) (θ'.inv_hom A U _)).trans (θ.inv_hom A U x)
  hom_inv A U x := (congrArg ((θ'.hom A).app U) (θ.hom_inv A U _)).trans (θ'.hom_inv A U x)
  hom_scalars A U c x :=
    (congrArg ((θ'.hom A).app U) (θ.hom_scalars A U c x)).trans (θ'.hom_scalars A U c _)
  hom_left A U a x :=
    (congrArg ((θ'.hom A).app U) (θ.hom_left A U a x)).trans (θ'.hom_left A U a _)
  hom_right A U x a :=
    (congrArg ((θ'.hom A).app U) (θ.hom_right A U x a)).trans (θ'.hom_right A U _ a)
  hom_map φ U x := (congrArg ((θ'.hom _).app _) (θ.hom_map φ U x)).trans (θ'.hom_map φ U _)
  hom_union w U x y :=
    (congrArg ((θ'.hom _).app U) (θ.hom_union w U x y)).trans (θ'.hom_union w U _ _)
  hom_one A h := (congrArg ((θ'.hom A).app ⊤) (θ.hom_one A h)).trans (θ'.hom_one A h)
  hom_nu {_ _ A₁} B Q Q' L hL U x e := by
    have inv_left : ∀ U a x, (θ.inv A₁).app U ((E₂.onObjects.obj A₁).left.app U a x) =
        (E₁.onObjects.obj A₁).left.app U a ((θ.inv A₁).app U x) := fun U a x =>
      (congrArg (fun x => (θ.inv A₁).app U ((E₂.onObjects.obj A₁).left.app U a x))
        (θ.hom_inv A₁ U x).symm).trans ((congrArg ((θ.inv A₁).app U)
          (θ.hom_left A₁ U a _).symm).trans (θ.inv_hom A₁ U _))
    have inv_right : ∀ U x a, (θ.inv A₁).app U ((E₂.onObjects.obj A₁).right.app U x a) =
        (E₁.onObjects.obj A₁).right.app U ((θ.inv A₁).app U x) a := fun U x a =>
      (congrArg (fun x => (θ.inv A₁).app U ((E₂.onObjects.obj A₁).right.app U x a))
        (θ.hom_inv A₁ U x).symm).trans ((congrArg ((θ.inv A₁).app U)
          (θ.hom_right A₁ U _ a).symm).trans (θ.inv_hom A₁ U _))
    let R := Q.transport (θ.inv A₁) (θ.hom A₁) (θ.inv_hom A₁) (θ.hom_inv A₁) inv_left inv_right
    have h := θ.hom_nu B Q R (.id _) (fun U e y =>
      (congrArg (Q.tmul.app U · y) (θ.inv_hom A₁ U e)).symm) U x e
    have h' := θ'.hom_nu B R Q' L (fun U e y => (hL U _ y).trans
      (congrArg (fun e => Q'.tmul.app U ((θ'.hom A₁).app U e) y) (θ.hom_inv A₁ U e))) U x
        ((θ.hom _).app U e)
    exact (congrArg (L.app U) h).trans h'

/-- The natural transformations from `F` to `G` with their isomorphisms. -/
instance : Category (F.Transformation G 𝕜) where
  Hom E₁ E₂ := E₁.Iso E₂
  id E₁ := .refl E₁
  comp θ θ' := .trans θ θ'

end InternalFunctor

end Supermanifold

end
