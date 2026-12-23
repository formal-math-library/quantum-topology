/-
The 2-morphisms induced on composites with an identity bimodule category by a 2-morphism
out of it, over modules over commutative algebras.
-/
import Canon.Lemmas.TensorCat.CommModules.Coherence
import Canon.TensorCat.TC.Adjunction

/-!
# Composites with a 2-morphism out of an identity bimodule category

Let `u` be a 2-morphism from the identity bimodule category of a finite tensor category `C`
to a bimodule category `P` from `C` to `C`, and let `cX` present `X` as the composite of `P`
and `M`. The 2-morphism from `M ≃ C ⊠ M` to `X` induced by `u` and the identity of `M` is
the functor `m ↦ u 𝟙 ⊠ m`: indeed `u 𝟙 ⊠ (x ⊙ₗ m) ≅ (u 𝟙 ⊙ᵣ x) ⊠ m ≅ u (𝟙 ⊗ x) ⊠ m ≅ u x ⊠ m`,
by the balancing of the composite, the lineator of `u` and the unit isomorphism.

For `C` the modules over a commutative semisimple algebra, where the coherence of such
isomorphisms is automatic, this gives `isInduced_leftUnit_of_natIso`, and
`isInduced_rightUnit_of_natIso` for composites `M ⊠ P` on the other side.
-/

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w

namespace TensorCat.CommModules

variable (k : Type w) [Field k] {S : Type w} [CommRing S] [Algebra k S] [Module.Finite k S]
  [IsSemisimpleRing S] {T : Type w} [CommRing T] [Algebra k T] [Module.Finite k T]
  [IsSemisimpleRing T]

/-- Let `u` be a 2-morphism from the identity bimodule category of `commAlg k S` to `P` and
let `cX` present `X` as the composite of `P` and `M`. A 2-morphism `H : M ⟶ X` whose
underlying functor is isomorphic to `m ↦ p ⊠ m`, for an object `p` of `P` with isomorphisms
`p ⊙ᵣ x ≅ u x` natural in `x`, is induced by `u` and the identity of `M`, with respect to
the unit law `M ≃ commAlg k S ⊠ M` and `cX`. -/
theorem isInduced_leftUnit_of_natIso_of_iso {P : FinBimodCat k (commAlg k S) (commAlg k S)}
    {M X : FinBimodCat k (commAlg k S) (commAlg k T)} (cX : FinBimodCat.Composite P M X)
    (u : FinBimodCat.regular (commAlg k S) ⟶ P) (H : M ⟶ X) (p : P.carrier)
    (θ : H.toFunctor ≅ cX.functor.functor.obj p)
    (σ : ∀ x : (commAlg k S).carrier, p ⊙ᵣ x ≅ u.toFunctor.obj x)
    (hσ : ∀ {x x' : (commAlg k S).carrier} (f : x ⟶ x'),
      p ⊴ᵣ f ≫ (σ x').hom = (σ x).hom ≫ u.toFunctor.map f) :
    (FinBimodCat.Composite.leftUnit M).IsInduced cX u (𝟙 M) H := by
  have hbal : ∀ {x x' : (commAlg k S).carrier} {m m' : M.carrier} (f : x ⟶ x') (g : m ⟶ m'),
      (cX.functor.functor.obj p).map (f ⊵ₗ m ≫ x' ⊴ₗ g) ≫ (cX.functor.balancing p x' m').inv =
        (cX.functor.balancing p x m).inv ≫ (cX.functor.functor.map (p ⊴ᵣ f)).app m ≫
          (cX.functor.functor.obj (p ⊙ᵣ x')).map g := by
    intro x x' m m' f g
    have h := cX.functor.balancing_naturality (𝟙 p) f g
    have h0 : (cX.functor.functor.map (𝟙 p)).app (x ⊙ₗ m) = 𝟙 _ :=
      congrArg (fun t => t.app (x ⊙ₗ m)) (cX.functor.functor.map_id p)
    simp only [MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_def] at h
    rw [h0, Category.id_comp] at h
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, Iso.eq_inv_comp, h]
  refine isInduced_of_commAlg k (FinBimodCat.Composite.leftUnit M) cX u (𝟙 M) H
    (fun (x : (commAlg k S).carrier) (m : M.carrier) => θ.app (x ⊙ₗ m) ≪≫
      (cX.functor.balancing p x m).symm ≪≫ (cX.functor.functor.mapIso (σ x)).app m) ?_
  intro (x : (commAlg k S).carrier) (x' : (commAlg k S).carrier) m m'
    (f : x ⟶ x') g
  change H.toFunctor.map (f ⊵ₗ m ≫ x' ⊴ₗ g) ≫ θ.hom.app (x' ⊙ₗ m') ≫
      (cX.functor.balancing p x' m').inv ≫ (cX.functor.functor.map (σ x').hom).app m' =
    (θ.hom.app (x ⊙ₗ m) ≫ (cX.functor.balancing p x m).inv ≫
      (cX.functor.functor.map (σ x).hom).app m) ≫
        (cX.functor.functor.map (u.toFunctor.map f)).app m ≫
          (cX.functor.functor.obj (u.toFunctor.obj x')).map g
  rw [θ.hom.naturality_assoc]
  rw [reassoc_of% hbal f g, NatTrans.naturality, ← NatTrans.comp_app_assoc,
    ← Functor.map_comp, hσ f, Functor.map_comp, NatTrans.comp_app]
  simp only [Category.assoc]

/-- Let `u` be a 2-morphism from the identity bimodule category of `commAlg k S` to `P` and
let `cX` present `X` as the composite of `P` and `M`. A 2-morphism `H : M ⟶ X` whose
underlying functor is isomorphic to `m ↦ u 𝟙 ⊠ m` is induced by `u` and the identity of `M`,
with respect to the unit law `M ≃ commAlg k S ⊠ M` and `cX`. -/
theorem isInduced_leftUnit_of_natIso {P : FinBimodCat k (commAlg k S) (commAlg k S)}
    {M X : FinBimodCat k (commAlg k S) (commAlg k T)} (cX : FinBimodCat.Composite P M X)
    (u : FinBimodCat.regular (commAlg k S) ⟶ P) (H : M ⟶ X)
    (θ : H.toFunctor ≅
      cX.functor.functor.obj (u.toFunctor.obj (𝟙_ (commAlg k S).carrier))) :
    (FinBimodCat.Composite.leftUnit M).IsInduced cX u (𝟙 M) H := by
  let : u.toFunctor.RightLinear (commAlg k S).carrier := u.rightLinear
  refine isInduced_leftUnit_of_natIso_of_iso k cX u H _ θ
    (fun x => Functor.RightLinear.μᵣIso u.toFunctor (𝟙_ (commAlg k S).carrier) x ≪≫
      u.toFunctor.mapIso (show 𝟙_ (commAlg k S).carrier ⊗ x ≅ x from λ_ x)) ?_
  intro x x' f
  have h1 := μᵣ_naturality_right (F := u.toFunctor) (𝟙_ (commAlg k S).carrier) f
  have h2 : u.toFunctor.map (𝟙_ (commAlg k S).carrier ◁ f) ≫ u.toFunctor.map (λ_ x').hom =
      u.toFunctor.map (λ_ x).hom ≫ u.toFunctor.map f :=
    (u.toFunctor.map_comp _ _).symm.trans
      ((congrArg u.toFunctor.map (leftUnitor_naturality f)).trans (u.toFunctor.map_comp _ _))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans (Category.assoc _ _ _).symm)))

/-- Let `u` be a 2-morphism from the identity bimodule category of `commAlg k T` to `P` and
let `cX` present `X` as the composite of `M` and `P`. A 2-morphism `H : M ⟶ X` whose
underlying functor is isomorphic to `m ↦ m ⊠ p`, for an object `p` of `P` with isomorphisms
`x ⊙ₗ p ≅ u x` natural in `x`, is induced by the identity of `M` and `u`, with respect to
the unit law `M ≃ M ⊠ commAlg k T` and `cX`. -/
theorem isInduced_rightUnit_of_natIso_of_iso {P : FinBimodCat k (commAlg k T) (commAlg k T)}
    {M X : FinBimodCat k (commAlg k S) (commAlg k T)} (cX : FinBimodCat.Composite M P X)
    (u : FinBimodCat.regular (commAlg k T) ⟶ P) (H : M ⟶ X) (p : P.carrier)
    (θ : H.toFunctor ≅ cX.functor.functor.flip.obj p)
    (σ : ∀ x : (commAlg k T).carrier, x ⊙ₗ p ≅ u.toFunctor.obj x)
    (hσ : ∀ {x x' : (commAlg k T).carrier} (f : x ⟶ x'),
      f ⊵ₗ p ≫ (σ x').hom = (σ x).hom ≫ u.toFunctor.map f) :
    (FinBimodCat.Composite.rightUnit M).IsInduced cX (𝟙 M) u H := by
  have hbal : ∀ {m m' : M.carrier} {x x' : (commAlg k T).carrier} (f : m ⟶ m') (g : x ⟶ x'),
      (cX.functor.functor.map (f ⊵ᵣ x ≫ m' ⊴ᵣ g)).app p ≫ (cX.functor.balancing m' x' p).hom =
        (cX.functor.balancing m x p).hom ≫ (cX.functor.functor.map f).app (x ⊙ₗ p) ≫
          (cX.functor.functor.obj m').map (g ⊵ₗ p) := by
    intro m m' x x' f g
    have h := cX.functor.balancing_naturality f g (𝟙 p)
    have h0 : (cX.functor.functor.obj (m' ⊙ᵣ x')).map (𝟙 p) = 𝟙 _ :=
      (cX.functor.functor.obj (m' ⊙ᵣ x')).map_id p
    simp only [MonoidalLeftAction.actionHom_id, MonoidalRightAction.actionHom_def] at h
    rw [h0, Category.id_comp] at h
    exact h
  refine isInduced_of_commAlg k (FinBimodCat.Composite.rightUnit M) cX (𝟙 M) u H
    (fun (m : M.carrier) (x : (commAlg k T).carrier) => θ.app (m ⊙ᵣ x) ≪≫
      cX.functor.balancing m x p ≪≫ (cX.functor.functor.obj m).mapIso (σ x)) ?_
  intro m m' (x : (commAlg k T).carrier) (x' : (commAlg k T).carrier) f (g : x ⟶ x')
  change H.toFunctor.map (f ⊵ᵣ x ≫ m' ⊴ᵣ g) ≫ θ.hom.app (m' ⊙ᵣ x') ≫
      (cX.functor.balancing m' x' p).hom ≫ (cX.functor.functor.obj m').map (σ x').hom =
    (θ.hom.app (m ⊙ᵣ x) ≫ (cX.functor.balancing m x p).hom ≫
      (cX.functor.functor.obj m).map (σ x).hom) ≫
        (cX.functor.functor.map f).app (u.toFunctor.obj x) ≫
          (cX.functor.functor.obj m').map (u.toFunctor.map g)
  rw [θ.hom.naturality_assoc]
  change θ.hom.app (m ⊙ᵣ x) ≫ (cX.functor.functor.map (f ⊵ᵣ x ≫ m' ⊴ᵣ g)).app p ≫
      (cX.functor.balancing m' x' p).hom ≫ (cX.functor.functor.obj m').map (σ x').hom = _
  rw [reassoc_of% hbal f g, ← Functor.map_comp, hσ g, Functor.map_comp,
    ← NatTrans.naturality_assoc]
  simp only [Category.assoc]

/-- Let `u` be a 2-morphism from the identity bimodule category of `commAlg k T` to `P` and
let `cX` present `X` as the composite of `M` and `P`. A 2-morphism `H : M ⟶ X` whose
underlying functor is isomorphic to `m ↦ m ⊠ u 𝟙` is induced by the identity of `M` and `u`,
with respect to the unit law `M ≃ M ⊠ commAlg k T` and `cX`. -/
theorem isInduced_rightUnit_of_natIso {P : FinBimodCat k (commAlg k T) (commAlg k T)}
    {M X : FinBimodCat k (commAlg k S) (commAlg k T)} (cX : FinBimodCat.Composite M P X)
    (u : FinBimodCat.regular (commAlg k T) ⟶ P) (H : M ⟶ X)
    (θ : H.toFunctor ≅
      cX.functor.functor.flip.obj (u.toFunctor.obj (𝟙_ (commAlg k T).carrier))) :
    (FinBimodCat.Composite.rightUnit M).IsInduced cX (𝟙 M) u H := by
  let : u.toFunctor.LeftLinear (commAlg k T).carrier := u.leftLinear
  refine isInduced_rightUnit_of_natIso_of_iso k cX u H _ θ
    (fun x => Functor.LeftLinear.μₗIso u.toFunctor x (𝟙_ (commAlg k T).carrier) ≪≫
      u.toFunctor.mapIso (show x ⊗ 𝟙_ (commAlg k T).carrier ≅ x from ρ_ x)) ?_
  intro x x' f
  have h1 := μₗ_naturality_left (F := u.toFunctor) f (𝟙_ (commAlg k T).carrier)
  have h2 : u.toFunctor.map (f ▷ 𝟙_ (commAlg k T).carrier) ≫ u.toFunctor.map (ρ_ x').hom =
      u.toFunctor.map (ρ_ x).hom ≫ u.toFunctor.map f :=
    (u.toFunctor.map_comp _ _).symm.trans
      ((congrArg u.toFunctor.map (rightUnitor_naturality f)).trans (u.toFunctor.map_comp _ _))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans (Category.assoc _ _ _).symm)))

end TensorCat.CommModules
