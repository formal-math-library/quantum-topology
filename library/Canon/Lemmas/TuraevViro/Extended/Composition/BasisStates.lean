/-
The states of a triangulated cobordism in arbitrary bases.
-/
import Canon.Lemmas.TuraevViro.Extended.Composition.StateBasis
import Canon.TuraevViro.Extended.RelativeComplex

/-!
# States in arbitrary bases

The operator of a labelled cobordism is a sum over states, which are indices of fixed bases of the
spaces of the triangles.  Here are its ingredients for an arbitrary family `b` of bases.

## Main definitions

* `TuraevViro.DiscClosure.basisVector`, `basisCoordinates`: the vectors of the states in the space
  of a triangle of a surface, and the coordinates with respect to them.
* `TuraevViro.RelativeComplex.basisStateMap`: the component of a state on the boundary.
-/

universe w v u

noncomputable section

namespace TuraevViro

open CategoryTheory MonoidalCategory Autonomous TensorCat StateSum PreAbstractSimplicialComplex
open StringNet (boundaryWord)
open scoped TensorProduct

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {κ : {X : C // IsSimpleObject k X} → {X : C // IsSimpleObject k X} →
    {X : C // IsSimpleObject k X} → Type*}
  (b : ∀ x y z, Module.Basis (κ x y z) k ((categoryModel k C).H x y z))

namespace DiscClosure

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (S : DiscClosure K P v) (l : K.OrdEdge → SimpleClass C)

open Classical in
/-- The vector of a state in the space of a triangle of the surface: the basis vector with one
strand turned if the triangle is negatively ordered, otherwise the vector of the dual basis with
two strands turned. -/
def basisVector (t : K.OrdTriangle)
    (i : κ (label k (l t.edge0)) (label k (l t.edge1)) (label k (l t.edge2))) :
    𝟙_ C ⟶ boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) (Sum.inl t) :=
  if h : ![t.1.1, t.1.2.1, t.1.2.2] ∈ P then
    turnIncoming k (l t.edge0).out (l t.edge1).out (l t.edge2).out
        (inverseOrZero (tracePairing (sphericalTrace k) _ _) ((b _ _ _).coord i)) ≫
      eqToHom (S.boundaryWord_of_mem (fun e => (l e).out) t h).symm
  else
    turnOutgoing k (l t.edge0).out (l t.edge1).out (l t.edge2).out (b _ _ _ i) ≫
      eqToHom (S.boundaryWord_of_notMem (fun e => (l e).out) t h).symm

/-- The coordinates of a vector of the space of a triangle with respect to the vectors of the
states. -/
def basisCoordinates [∀ x y z, Fintype (κ x y z)] (t : K.OrdTriangle) :
    (𝟙_ C ⟶ boundaryWord S.toMap S.orientation S.base.1 (fun e => (l e).out) (Sum.inl t)) →ₗ[k]
      (κ (label k (l t.edge0)) (label k (l t.edge1)) (label k (l t.edge2)) → k) :=
  inverseOrZero (Fintype.linearCombination k (S.basisVector b l t))

end DiscClosure

namespace RelativeComplex

variable {n n' m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v}
  {S' : DiscClosure K' P' v'} {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  (W : RelativeComplex S S' L Q) [Fintype ι] [∀ x y z, Fintype (κ x y z)]

open Classical in
/-- The component of a labelled state: on a triangle of the source the coordinate of the state, on
a triangle of the target the vector of the state, and the identity on every disc. -/
def basisStateMap (Y : ι → Center C) (ℓ : L.OrdEdge → SimpleClass C)
    (s : ∀ t : L.OrdTriangle,
      κ (label k (ℓ t.edge0)) (label k (ℓ t.edge1)) (label k (ℓ t.edge2))) :
    StringNet.extendedLabelledStateSpace k S.toMap S.orientation S.base (S.colours Y)
        (fun e => (ℓ (W.sourceEdge e)).out) →ₗ[k]
      StringNet.extendedLabelledStateSpace k S'.toMap S'.orientation S'.base (S'.colours Y)
        (fun e => (ℓ (W.targetEdge e)).out) :=
  haveI : Fintype K.OrdTriangle := @Fintype.ofFinite _ (Subtype.finite)
  (PiTensorProduct.tmulEquivDep k fun f : K'.OrdTriangle ⊕ ι =>
      (𝟙_ C ⟶ StringNet.discWord (S'.colours Y f) (boundaryWord S'.toMap S'.orientation
        S'.base.1 (fun e => (ℓ (W.targetEdge e)).out) f))).toLinearMap ∘ₗ
    TensorProduct.map
      ((LinearMap.toSpanSingleton k _ (PiTensorProduct.tprod k fun t : K'.OrdTriangle =>
          S'.basisVector b (ℓ ∘ W.targetEdge) t
            (s (mapTriangle W.target W.target_strictMono W.image_target_mem t)))) ∘ₗ
        PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k K.OrdTriangle k).compLinearMap
          fun t =>
            LinearMap.proj (s (mapTriangle W.source W.source_strictMono W.image_source_mem t)) ∘ₗ
            S.basisCoordinates b (ℓ ∘ W.sourceEdge) t))
      (PiTensorProduct.map fun j : ι => Linear.rightComp k (𝟙_ C)
        ((Y j).1 ◁ eqToHom (W.boundaryWord_disc (fun e => (ℓ e).out) j))) ∘ₗ
    (PiTensorProduct.tmulEquivDep k fun f : K.OrdTriangle ⊕ ι =>
      (𝟙_ C ⟶ StringNet.discWord (S.colours Y f) (boundaryWord S.toMap S.orientation
        S.base.1 (fun e => (ℓ (W.sourceEdge e)).out) f))).symm.toLinearMap

end RelativeComplex

end TuraevViro
