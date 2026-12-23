/-
The modular functors of Bakalov and Kirillov and the ribbon structure they induce on their labels.
-/
import Canon.TensorCat.ExtendedModularFunctor

/-!
# The modular functors of Bakalov and Kirillov

In the lectures of Bakalov and Kirillov a modular functor has a semisimple category `C` of labels
for the boundary circles and a symmetric object `R` of `ind-(C ⊠ C)`, which is put on the two
circles of a gluing.  No tensor product on `C` is given: the spaces of spheres with holes induce a
ribbon structure on `C`.

An object of `ind-(C ⊠ C)` is a sum of the objects `i ⊠ j`, for `i`, `j` simple, each tensored with
a vector space of multiplicities.

## Main definitions

* `TensorCat.BakalovKirillov.SymmetricObject C`: the symmetric objects of `ind-(C ⊠ C)`.
* `TensorCat.BakalovKirillov.SurfaceFunctor C`: the spaces of labelled surfaces, with the actions
  of morphisms and the isomorphisms of disjoint unions.
* `TensorCat.BakalovKirillov.ModularFunctor C`: the modular functors with labels in `C`.
* `TensorCat.BakalovKirillov.RibbonData F θ`: the ribbon structure induced by `F` on `C` is `θ`.
-/

universe v u

open CategoryTheory MonoidalCategory
open BordismB
open scoped TensorProduct DirectSum

noncomputable section

namespace TensorCat

open BordismB.ParametrizedSurface

namespace BakalovKirillov

section

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]

/-- A **symmetric object** `R` of `ind-(C ⊠ C)` for a semisimple category `C`: the sum over the
simple objects `i`, `j` of `i ⊠ j` tensored with the space `mult i j`, and an isomorphism from `R`
to `R` with its two factors exchanged whose square is the identity. -/
structure SymmetricObject where
  /-- The space of multiplicities of `i ⊠ j`. -/
  mult (i j : SimpleClass C) : ModuleCat.{v} ℂ
  /-- The exchange of the two factors. -/
  swap (i j : SimpleClass C) : mult i j ≃ₗ[ℂ] mult j i
  /-- Its square is the identity. -/
  swap_swap (i j : SimpleClass C) (r : mult i j) : swap j i (swap i j r) = r

/-- The **spaces of labelled surfaces** of a modular functor, with the laws which do not involve
gluing.  A surface with labelled circles gives a finite-dimensional space, functorial and linear in
each label; morphisms of surfaces act, a unit of weight by one scalar; the empty surface gives `ℂ`
and a disjoint union the tensor product. -/
structure SurfaceFunctor where
  /-- The space of a surface as a functor of the labels. -/
  space (S : ParametrizedSurface) : (S.index → C) ⥤ FGModuleCat.{0} ℂ
  /-- The action of a morphism of surfaces. -/
  map {S T : ParametrizedSurface} (f : Morphism S T) (l : T.index → C) :
    (space S).obj (fun i => l (f.perm i)) ≃ₗ[ℂ] (space T).obj l
  /-- Morphisms of surfaces act naturally in the labels. -/
  map_natural {S T : ParametrizedSurface} (f : Morphism S T) {l l' : T.index → C} (η : l ⟶ l')
    (x : (space S).obj fun i => l (f.perm i)) :
    map f l' ((space S).map (fun i => η (f.perm i)) x) = (space T).map η (map f l x)
  /-- The identity acts as the identity. -/
  map_id (S : ParametrizedSurface) (l : S.index → C) (x : (space S).obj l) :
    map (Morphism.id S) l x = x
  /-- Composites act as composites. -/
  map_comp {S T U : ParametrizedSurface} (g : Morphism T U) (f : Morphism S T) (l : U.index → C)
    (x : (space S).obj fun i => l (g.perm (f.perm i))) :
    map (g.comp f) l x = map g l (map f (fun j => l (g.perm j)) x)
  /-- The space is additive in the label of each circle, the others fixed. -/
  space_update_add (S : ParametrizedSurface) {l l' : S.index → C} (η : l ⟶ l') (j : S.index)
    (f g : l j ⟶ l' j) (x : (space S).obj l) :
    open Classical in
    (space S).map (Function.update η j (f + g) : l ⟶ l') x =
      (space S).map (Function.update η j f : l ⟶ l') x +
        (space S).map (Function.update η j g : l ⟶ l') x
  /-- It is homogeneous in the label of each circle. -/
  space_update_smul (S : ParametrizedSurface) {l l' : S.index → C} (η : l ⟶ l') (j : S.index)
    (z : ℂ) (f : l j ⟶ l' j) (x : (space S).obj l) :
    open Classical in
    (space S).map (Function.update η j (z • f) : l ⟶ l') x =
      z • (space S).map (Function.update η j f : l ⟶ l') x
  /-- The scalar of a unit of weight: the anomaly given by the central charge. -/
  anomaly : ℂˣ
  /-- Raising the weight of a morphism by one multiplies its action by this scalar. -/
  map_addWeight {S T : ParametrizedSurface} (f : Morphism S T) (l : T.index → C)
    (x : (space S).obj fun i => l (f.perm i)) :
    map { f with weight := f.weight + 1 } l x = (anomaly : ℂ) • map f l x
  /-- The empty surface gives the ground field. -/
  emptyIso (E : ParametrizedSurface) [IsEmpty E.surface.carrier] (l : E.index → C) :
    (space E).obj l ≃ₗ[ℂ] ℂ
  /-- Morphisms of integer zero and morphisms of labels respect this. -/
  emptyIso_map {E F : ParametrizedSurface} [IsEmpty E.surface.carrier] [IsEmpty F.surface.carrier]
    (f : Morphism E F) (hf : f.weight = 0) {l l' : F.index → C} (η : l ⟶ l')
    (x : (space E).obj fun i => l (f.perm i)) :
    emptyIso F l' ((space F).map η (map f l x)) = emptyIso E _ x
  /-- A disjoint union gives the tensor product. -/
  unionIso {S T X : ParametrizedSurface} (P : Union S T X) (l : S.index → C) (m : T.index → C) :
    (space X).obj (P.labels l m) ≃ₗ[ℂ] (space S).obj l ⊗[ℂ] (space T).obj m
  /-- It does so naturally in the labels. -/
  unionIso_natural {S T X : ParametrizedSurface} (P : Union S T X) {l l' : S.index → C}
    {m m' : T.index → C} (η : l ⟶ l') (ξ : m ⟶ m') (x : (space X).obj (P.labels l m)) :
    unionIso P l' m' ((space X).map (P.labelsMap η ξ) x) =
      TensorProduct.map ((space S).map η).hom.hom ((space T).map ξ).hom.hom (unionIso P l m x)
  /-- A disjoint union of morphisms acts as the tensor product. -/
  unionIso_map {S T X S' T' X' : ParametrizedSurface} (P : Union S T X) (P' : Union S' T' X')
    (f : Morphism S S') (g : Morphism T T') (k : Morphism X X')
    (hf : S.surface.carrier ≃ₜ S'.surface.carrier) (hg : T.surface.carrier ≃ₜ T'.surface.carrier)
    (hk : X.surface.carrier ≃ₜ X'.surface.carrier)
    (_ : f.IsRepresentedBy hf) (_ : g.IsRepresentedBy hg) (_ : k.IsRepresentedBy hk)
    (_ : ∀ x, P'.homeo (hk x) = Sum.map hf hg (P.homeo x))
    (_ : ∀ i, P'.indexEquiv (k.perm i) = Sum.map f.perm g.perm (P.indexEquiv i))
    (_ : k.weight = f.weight + g.weight) (l : S'.index → C) (m : T'.index → C)
    (hl : P.labels (fun i => l (f.perm i)) (fun i => m (g.perm i)) =
      fun i => P'.labels l m (k.perm i))
    (x : (space X).obj (P.labels (fun i => l (f.perm i)) fun i => m (g.perm i))) :
    unionIso P' l m (map k _ ((space X).map (eqToHom hl) x)) =
      TensorProduct.map (map f l).toLinearMap (map g m).toLinearMap (unionIso P _ _ x)
  /-- The isomorphisms of disjoint unions are associative. -/
  unionIso_assoc {A B D X Y Z : ParametrizedSurface} (PX : Union A B X) (PXD : Union X D Z)
    (PY : Union B D Y) (PAY : Union A Y Z)
    (_ : ∀ z, Equiv.sumAssoc A.surface.carrier B.surface.carrier D.surface.carrier
      (Sum.map PX.homeo id (PXD.homeo z)) = Sum.map id PY.homeo (PAY.homeo z))
    (_ : ∀ i, Equiv.sumAssoc A.index B.index D.index
      (Sum.map PX.indexEquiv id (PXD.indexEquiv i)) = Sum.map id PY.indexEquiv (PAY.indexEquiv i))
    (l : A.index → C) (m : B.index → C) (n : D.index → C)
    (hl : PXD.labels (PX.labels l m) n = PAY.labels l (PY.labels m n))
    (x : (space Z).obj (PXD.labels (PX.labels l m) n)) :
    TensorProduct.assoc ℂ ((space A).obj l) ((space B).obj m) ((space D).obj n)
        (TensorProduct.map (unionIso PX l m).toLinearMap LinearMap.id (unionIso PXD _ n x)) =
      TensorProduct.map LinearMap.id (unionIso PY m n).toLinearMap
        (unionIso PAY l _ ((space Z).map (eqToHom hl) x))
  /-- The isomorphisms of disjoint unions are symmetric. -/
  unionIso_comm {S T X : ParametrizedSurface} (P : Union S T X) (P' : Union T S X)
    (_ : ∀ x, P'.homeo x = (P.homeo x).swap) (_ : ∀ i, P'.indexEquiv i = (P.indexEquiv i).swap)
    (l : S.index → C) (m : T.index → C) (hl : P.labels l m = P'.labels m l)
    (x : (space X).obj (P.labels l m)) :
    unionIso P' m l ((space X).map (eqToHom hl) x) =
      TensorProduct.comm ℂ ((space S).obj l) ((space T).obj m) (unionIso P l m x)
  /-- The empty surface is the unit. -/
  unionIso_empty {S E : ParametrizedSurface} [IsEmpty E.surface.carrier] (P : Union S E S)
    (_ : ∀ x, P.homeo x = Sum.inl x) (_ : ∀ i, P.indexEquiv i = Sum.inl i)
    (l : S.index → C) (m : E.index → C) (hl : l = P.labels l m) (x : (space S).obj l) :
    unionIso P l m ((space S).map (eqToHom hl) x) = x ⊗ₜ[ℂ] (emptyIso E m).symm 1

/-- A **modular functor of Bakalov and Kirillov** with labels in the semisimple category `C`.  The
space of a glued surface is the space of the surface before gluing with the symmetric object `R` on
the two glued circles: the sum over the simple objects `i`, `j` of the spaces with the labels `i`,
`j`, tensored with the multiplicities of `i ⊠ j` in `R`.  This is natural in the other labels and
compatible with morphisms of surfaces, the exchange of the two circles, iterated gluings and
disjoint unions.  The space of the sphere is one-dimensional. -/
structure ModularFunctor extends SurfaceFunctor C where
  /-- The symmetric object which is put on the glued circles. -/
  R : SymmetricObject C
  /-- The part of the gluing isomorphism with the labels `i`, `j` on the glued circles. -/
  glue {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T) (l : T.index → C)
    (i j : SimpleClass C) :
    R.mult i j →ₗ[ℂ] (space S).obj (G.labels i.out j.out l) →ₗ[ℂ] (space T).obj l
  /-- The sum of these parts is an isomorphism. -/
  glue_bijective {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)
    (l : T.index → C) :
    open Classical in
    Function.Bijective (DirectSum.toModule ℂ (SimpleClass C × SimpleClass C) ((space T).obj l)
      fun p => TensorProduct.lift (glue G l p.1 p.2))
  /-- Gluing is natural in the other labels. -/
  glue_natural {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)
    {l l' : T.index → C} (η : l ⟶ l') (i j : SimpleClass C) (r : R.mult i j)
    (x : (space S).obj (G.labels i.out j.out l)) :
    glue G l' i j r ((space S).map (G.labelsMap i.out j.out η) x) =
      (space T).map η (glue G l i j r x)
  /-- It is compatible with a morphism glued from another one. -/
  glue_map {S T S' T' : ParametrizedSurface} {a b : S.index} {a' b' : S'.index}
    (G : Gluing S a b T) (G' : Gluing S' a' b' T') (f : Morphism S S') (g : Morphism T T')
    (hf : S.surface.carrier ≃ₜ S'.surface.carrier) (hg : T.surface.carrier ≃ₜ T'.surface.carrier)
    (_ : f.IsRepresentedBy hf) (_ : g.IsRepresentedBy hg)
    (_ : ∀ x ∈ S.body, hg (G.toFun x) = G'.toFun (hf x))
    (_ : f.perm a = a') (_ : f.perm b = b') (_ : ∀ j, f.perm (G.keep j) = G'.keep (g.perm j))
    (_ : g.weight = f.weight) (l : T'.index → C) (i j : SimpleClass C) (r : R.mult i j)
    (hl : G.labels i.out j.out (fun k => l (g.perm k)) =
      fun k => G'.labels i.out j.out l (f.perm k))
    (x : (space S).obj (G.labels i.out j.out fun k => l (g.perm k))) :
    map g l (glue G _ i j r x) = glue G' l i j r (map f _ ((space S).map (eqToHom hl) x))
  /-- The exchange of the two glued circles is the symmetry of `R`. -/
  glue_swap {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)
    (G' : Gluing S b a T) (_ : ∀ x ∈ S.body, G'.toFun x = G.toFun x) (_ : G'.keep = G.keep)
    (l : T.index → C) (i j : SimpleClass C) (r : R.mult i j)
    (hl : G.labels i.out j.out l = G'.labels j.out i.out l)
    (x : (space S).obj (G.labels i.out j.out l)) :
    glue G' l j i (R.swap i j r) ((space S).map (eqToHom hl) x) = glue G l i j r x
  /-- Two gluings at disjoint pairs of circles may be made in either order. -/
  glue_comm {S S₁ S₂ T : ParametrizedSurface} {a b c d : S.index} {c₁ d₁ : S₁.index}
    {a₂ b₂ : S₂.index} (G₁ : Gluing S a b S₁) (G₁₂ : Gluing S₁ c₁ d₁ T) (G₂ : Gluing S c d S₂)
    (G₂₁ : Gluing S₂ a₂ b₂ T) (_ : G₁.keep c₁ = c) (_ : G₁.keep d₁ = d) (_ : G₂.keep a₂ = a)
    (_ : G₂.keep b₂ = b) (_ : ∀ k, G₁.keep (G₁₂.keep k) = G₂.keep (G₂₁.keep k))
    (_ : ∀ x ∈ S.body, G₁₂.toFun (G₁.toFun x) = G₂₁.toFun (G₂.toFun x))
    (l : T.index → C) (i j i' j' : SimpleClass C) (r : R.mult i j) (r' : R.mult i' j')
    (hl : G₁.labels i.out j.out (G₁₂.labels i'.out j'.out l) =
      G₂.labels i'.out j'.out (G₂₁.labels i.out j.out l))
    (x : (space S).obj (G₁.labels i.out j.out (G₁₂.labels i'.out j'.out l))) :
    glue G₁₂ l i' j' r' (glue G₁ _ i j r x) =
      glue G₂₁ l i j r (glue G₂ _ i' j' r' ((space S).map (eqToHom hl) x))
  /-- Gluing commutes with disjoint union. -/
  glue_union {S S' T X X' : ParametrizedSurface} {a b : S.index} (G : Gluing S a b S')
    (P : Union S T X) (P' : Union S' T X')
    (G' : Gluing X (P.indexEquiv.symm (.inl a)) (P.indexEquiv.symm (.inl b)) X')
    (_ : ∀ x ∈ X.body, P'.homeo (G'.toFun x) = Sum.map G.toFun id (P.homeo x))
    (_ : ∀ k, P.indexEquiv (G'.keep k) = Sum.map G.keep id (P'.indexEquiv k))
    (l : S'.index → C) (m : T.index → C) (i j : SimpleClass C) (r : R.mult i j)
    (hl : G'.labels i.out j.out (P'.labels l m) = P.labels (G.labels i.out j.out l) m)
    (x : (space X).obj (G'.labels i.out j.out (P'.labels l m))) :
    unionIso P' l m (glue G' _ i j r x) =
      TensorProduct.map (glue G l i j r) LinearMap.id
        (unionIso P _ m ((space X).map (eqToHom hl) x))
  /-- Normalisation: the space of the sphere is one-dimensional. -/
  finrank_sphere {S : ParametrizedSurface} (_ : StandardSphere S 0) (l : S.index → C) :
    Module.finrank ℂ ((space S).obj l) = 1

end

end BakalovKirillov

/-- The contraction `(A Y) ⊗ (X B) ⟶ A B` by a pairing of `Y` and `X`. -/
def pairWord {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y : C} (p : Y ⊗ X ⟶ 𝟙_ C)
    (A B : List C) : tensorWord (A ++ [Y]) ⊗ tensorWord (X :: B) ⟶ tensorWord (A ++ B) :=
  match A with
  | [] => (ρ_ Y).hom ▷ (X ⊗ tensorWord B) ≫ (α_ Y X (tensorWord B)).inv ≫
      p ▷ tensorWord B ≫ (λ_ (tensorWord B)).hom
  | U :: A => (α_ U (tensorWord (A ++ [Y])) (tensorWord (X :: B))).hom ≫ U ◁ pairWord p A B

namespace BakalovKirillov

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

/-- **The ribbon structure which the modular functor `F` induces on its labels is `θ`**, with the
tensor product and the braiding of `C`.

* The standard sphere with holes labelled `V₁, …, Vₙ` gives `Hom(𝟙, V₁ ⊗ ⋯ ⊗ Vₙ)`, naturally.
* The Dehn twist about a hole acts as the twist, the half twist of two neighbouring holes as the
  braiding.
* A summand `i ⊠ j` of the symmetric object gives a pairing of `j` and `i`.
* Gluing the last hole of a standard sphere to the first hole of another one, halves going to
  halves, is the contraction by this pairing. -/
structure RibbonData (F : ModularFunctor C) (θ : 𝟭 C ≅ 𝟭 C) where
  /-- The standard sphere with `n` holes gives `Hom(𝟙, V₁ ⊗ ⋯ ⊗ Vₙ)`. -/
  sphereIso {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n) (l : S.index → C) :
    (F.space S).obj l ≃ₗ[ℂ] (𝟙_ C ⟶ tensorWord (List.ofFn fun k => l (P.order k)))
  /-- It does so naturally in the labels. -/
  sphereIso_natural {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n)
    {l l' : S.index → C} (η : l ⟶ l') (x : (F.space S).obj l) :
    sphereIso P l' ((F.space S).map η x) = sphereIso P l x ≫ tensorWordMap fun k => η (P.order k)
  /-- The identifications do not depend on the model of the standard sphere. -/
  sphereIso_map {S S' : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n)
    (P' : StandardSphere S' n) (f : Morphism S S')
    (h : S.surface.carrier ≃ₜ S'.surface.carrier) (_ : f.IsRepresentedBy h) (_ : f.weight = 0)
    (_ : ∀ z, h (P.model z) = P'.model z) (_ : ∀ k, f.perm (P.order k) = P'.order k)
    (l : S'.index → C)
    (hl : (List.ofFn fun k => l (f.perm (P.order k))) = List.ofFn fun k => l (P'.order k))
    (x : (F.space S).obj fun i => l (f.perm i)) :
    sphereIso P' l (F.map f l x) = sphereIso P _ x ≫ eqToHom (congrArg tensorWord hl)
  /-- The Dehn twist about a hole acts as the twist. -/
  twist {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n) (A : List C) (V : C)
    (B : List C) (f : Morphism S S) (h : S.surface.carrier ≃ₜ S.surface.carrier)
    (_ : f.IsRepresentedBy h) (_ : f.weight = 0)
    (_ : P.IsTurnAt A.length h)
    (l : S.index → C) (hs : (List.ofFn fun k => l (f.perm (P.order k))) = A ++ V :: B)
    (ht : A ++ V :: B = List.ofFn fun k => l (P.order k))
    (x : (F.space S).obj fun i => l (f.perm i)) :
    sphereIso P l (F.map f l x) = sphereIso P _ x ≫ eqToHom (congrArg tensorWord hs) ≫
      twistAt θ A V B ≫ eqToHom (congrArg tensorWord ht)
  /-- The half twist of two neighbouring holes acts as the braiding. -/
  braiding {S T : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n) (Q : StandardSphere T n)
    (A : List C) (V W : C) (B : List C) (f : Morphism S T)
    (h : S.surface.carrier ≃ₜ T.surface.carrier) (_ : f.IsRepresentedBy h) (_ : f.weight = 0)
    (_ : P.IsHalfTwistAt Q A.length h)
    (l : T.index → C) (hs : (List.ofFn fun k => l (f.perm (P.order k))) = A ++ V :: W :: B)
    (ht : A ++ W :: V :: B = List.ofFn fun k => l (Q.order k))
    (x : (F.space S).obj fun i => l (f.perm i)) :
    sphereIso Q l (F.map f l x) = sphereIso P _ x ≫ eqToHom (congrArg tensorWord hs) ≫
      braidAt A V W B ≫ eqToHom (congrArg tensorWord ht)
  /-- The pairing given by a summand `i ⊠ j` of the symmetric object. -/
  pairing (i j : SimpleClass C) : F.R.mult i j →ₗ[ℂ] (j.out ⊗ i.out ⟶ 𝟙_ C)
  /-- Gluing two standard spheres is the contraction by the pairing. -/
  fusion {S S' X T : ParametrizedSurface} {n m : ℕ} (P : StandardSphere S (n + 1))
    (P' : StandardSphere S' (m + 1)) (U : Union S S' X)
    (G : Gluing X (U.indexEquiv.symm (.inr (P'.order 0)))
      (U.indexEquiv.symm (.inl (P.order (Fin.last n)))) T)
    (Q : StandardSphere T (n + m))
    (_ : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.lower ∪ Sum.inr '' P'.lower) ∩ X.body) ⊆ Q.lower)
    (_ : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.upper ∪ Sum.inr '' P'.upper) ∩ X.body) ⊆ Q.upper)
    (_ : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.castAdd m k))) = .inl (P.order k.castSucc))
    (_ : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.natAdd n k))) = .inr (P'.order k.succ))
    (l : T.index → C) (lS : S.index → C) (lS' : S'.index → C) (i j : SimpleClass C)
    (r : F.R.mult i j) (A B : List C) (hl : U.labels lS lS' = G.labels i.out j.out l)
    (hS : A ++ [j.out] = List.ofFn fun k => lS (P.order k))
    (hS' : i.out :: B = List.ofFn fun k => lS' (P'.order k))
    (hT : A ++ B = List.ofFn fun k => l (Q.order k))
    (u : 𝟙_ C ⟶ tensorWord (A ++ [j.out])) (v : 𝟙_ C ⟶ tensorWord (i.out :: B)) :
    sphereIso Q l (F.glue G l i j r ((F.space X).map (eqToHom hl) ((F.unionIso U lS lS').symm
        ((sphereIso P lS).symm (u ≫ eqToHom (congrArg tensorWord hS)) ⊗ₜ[ℂ]
          (sphereIso P' lS').symm (v ≫ eqToHom (congrArg tensorWord hS')))))) =
      (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ pairWord (pairing i j r) A B ≫
        eqToHom (congrArg tensorWord hT)

end BakalovKirillov

end TensorCat
