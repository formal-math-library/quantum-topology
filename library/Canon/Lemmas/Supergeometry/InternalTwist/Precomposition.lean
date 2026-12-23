import Canon.Lemmas.Supergeometry.InternalTwist.Equivalence
import Canon.Lemmas.Supergeometry.InternalTwist.FieldTheories

/-!
# Precomposition with the functor of bordism categories of a smooth map

A smooth map `h : Y → X` gives a functor of internal categories from the bordisms over `Y` to those
over `X`: the maps of objects and bordisms to `Y` are composed with `h`.  Functors on the bordisms
over `X` and natural transformations between them are precomposed with it.

## Main definitions

* `Supermanifold.InternalFunctor.precomp F h`: the functor `F` after that of `h`.
* `Supermanifold.InternalFunctor.Transformation.precomp E h`: the same for natural transformations.

## Main results

* `Supermanifold.LineTwist.nonempty_iso_pullback_iff`: the pullback of a twist is the twist of the
  composite.
* `Supermanifold.LineFieldTheory.nonempty_iso_pullback_iff`: the pullback of a field theory is the
  field theory of the composite.
-/

open CategoryTheory TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type u}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {G : Type*}
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless] {Y : Type u}
  [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y] [T2Space Y] [SecondCountableTopology Y]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {G' : Type*}
  [TopologicalSpace G'] {K : ModelWithCorners ℝ F' G'} [K.Boundaryless] {Z : Type u}
  [TopologicalSpace Z] [ChartedSpace G' Z] [IsManifold K ∞ Z] [T2Space Z]
  [SecondCountableTopology Z] {S' S : Supermanifold.{u}} {𝕜 : Type} [RCLike 𝕜]

namespace LineObject.Over

variable {f : Hom S' S} {A' : LineObject.Over J Y S'} {A C D : LineObject.Over J Y S}

/-- A map of objects over `Y`, as one over `X`. -/
def Map.push (φ : Map f A' A) (h : C^∞⟮J, Y; I, X⟯) : Map f (A'.push h) (A.push h) :=
  ⟨φ.toMap, φ.isFibrewise, φ.isOver.push h⟩

/-- A disjoint union over `Y`, as one over `X`. -/
def Union.push (w : Union A C D) (h : C^∞⟮J, Y; I, X⟯) :
    Union (A.push h) (C.push h) (D.push h) :=
  ⟨w.left, w.right, w.isUnion, w.isOver_left.push h, w.isOver_right.push h⟩

end LineObject.Over

/-- A functor on the objects over `X`, after that of a smooth map `h : Y → X`. -/
def ObjectFunctor.precomp (T : ObjectFunctor I X) (h : C^∞⟮J, Y; I, X⟯) : ObjectFunctor J Y where
  obj A := T.obj (A.push h)
  map φ := T.map (φ.push h)
  map_id A := T.map_id (A.push h)
  map_comp φ ψ := T.map_comp (φ.push h) (ψ.push h)
  map_flip A := T.map_flip (A.push h)
  union w := T.union (w.push h)
  isTensor_union w := T.isTensor_union (w.push h)
  map_union w' w φ ψ χ := T.map_union (w'.push h) (w.push h) (φ.push h) (ψ.push h) (χ.push h)
  union_comm w w' := T.union_comm (w.push h) (w'.push h)
  union_assoc w₁₂ w w₂₃ w' := T.union_assoc (w₁₂.push h) (w.push h) (w₂₃.push h) (w'.push h)
  isFreeOn_one A := T.isFreeOn_one (A.push h)
  one_union w φ := T.one_union (w.push h) (φ.push h)

/-- A functor on the bordisms over `X`, after that of a smooth map `h : Y → X`. -/
def BordismFunctor.precomp {T₀ : ObjectFunctor I X} (T : BordismFunctor T₀)
    (h : C^∞⟮J, Y; I, X⟯) : BordismFunctor (T₀.precomp h) where
  obj B := T.obj (B.push h)
  map φ := T.map (φ.push h)
  map_id B := T.map_id (B.push h)
  map_comp φ ψ := T.map_comp (φ.push h) (ψ.push h)
  map_flip B := T.map_flip (B.push h)
  union w := T.union (w.push h)
  isTensor_union w := T.isTensor_union (w.push h)
  map_union w' w φ ψ χ := T.map_union (w'.push h) (w.push h) (φ.push h) (ψ.push h) (χ.push h)
  union_comm w w' := T.union_comm (w.push h) (w'.push h)
  union_assoc w₁₂ w w₂₃ w' := T.union_assoc (w₁₂.push h) (w.push h) (w₂₃.push h) (w'.push h)
  one A := T.one (A.push h)
  map_one φ := T.map_one (φ.push h)
  isFreeOn_one A := T.isFreeOn_one (A.push h)
  one_union w φ := T.one_union (w.push h) (φ.push h)

namespace InternalFunctor

/-- **Precomposition** of a functor of internal categories on the bordisms over `X` with the functor
from the bordisms over `Y` that composes the maps to `Y` with a smooth map `h : Y → X`. -/
def precomp (T : InternalFunctor I X) (h : C^∞⟮J, Y; I, X⟯) : InternalFunctor J Y where
  onObjects := T.onObjects.precomp h
  onBordisms := T.onBordisms.precomp h
  mu k := T.mu (k.push h)
  isComposite_mu k := T.isComposite_mu (k.push h)
  map_mu k' k φ₁ φ₂ φ := T.map_mu (k'.push h) (k.push h) (φ₁.push h) (φ₂.push h) (φ.push h)
  mu_assoc k₁₂ k k₂₃ k' := T.mu_assoc (k₁₂.push h) (k.push h) (k₂₃.push h) (k'.push h)
  mu_union k k' l w₁ w₂ w := T.mu_union (k.push h) (k'.push h) (l.push h) (w₁.push h)
    (w₂.push h) (w.push h)
  eps A := T.eps (A.push h)
  epsInv A := T.epsInv (A.push h)
  epsInv_eps A := T.epsInv_eps (A.push h)
  eps_epsInv A := T.eps_epsInv (A.push h)
  eps_left A := T.eps_left (A.push h)
  eps_right A := T.eps_right (A.push h)
  map_eps φ := T.map_eps (φ.push h)
  eps_union w := T.eps_union (w.push h)
  eps_one A := T.eps_one (A.push h)
  mu_eps_left B := T.mu_eps_left (B.push h)
  mu_eps_right B := T.mu_eps_right (B.push h)

end InternalFunctor

/-- A functor from the objects over `X` to bimodules, after that of a smooth map `h : Y → X`. -/
def BimoduleFunctor.precomp {T₀ T₀' : ObjectFunctor I X} (n : BimoduleFunctor T₀ T₀' 𝕜)
    (h : C^∞⟮J, Y; I, X⟯) : BimoduleFunctor (T₀.precomp h) (T₀'.precomp h) 𝕜 where
  obj A := n.obj (A.push h)
  scalars A := n.scalars (A.push h)
  left_scalars A := n.left_scalars (A.push h)
  right_scalars A := n.right_scalars (A.push h)
  map φ := n.map (φ.push h)
  map_scalars φ := n.map_scalars (φ.push h)
  map_id A := n.map_id (A.push h)
  map_comp φ ψ := n.map_comp (φ.push h) (ψ.push h)
  map_flip A := n.map_flip (A.push h)
  union w := n.union (w.push h)
  isTensor_union w := n.isTensor_union (w.push h)
  left_union w := n.left_union (w.push h)
  right_union w := n.right_union (w.push h)
  map_union w' w φ ψ χ := n.map_union (w'.push h) (w.push h) (φ.push h) (ψ.push h) (χ.push h)
  union_comm w w' := n.union_comm (w.push h) (w'.push h)
  union_assoc w₁₂ w w₂₃ w' := n.union_assoc (w₁₂.push h) (w.push h) (w₂₃.push h) (w'.push h)
  one A := n.one (A.push h)
  map_one φ := n.map_one (φ.push h)
  isFreeOn_one A := n.isFreeOn_one (A.push h)
  one_union w φ := n.one_union (w.push h) (φ.push h)

namespace InternalFunctor.Transformation

variable {T T' : InternalFunctor I X}

/-- **Precomposition** of a natural transformation between functors on the bordisms over `X` with
the functor from the bordisms over `Y` that composes the maps to `Y` with a smooth map
`h : Y → X`. -/
def precomp (ν : T.Transformation T' 𝕜) (h : C^∞⟮J, Y; I, X⟯) :
    (T.precomp h).Transformation (T'.precomp h) 𝕜 where
  onObjects := ν.onObjects.precomp h
  nu B := ν.nu (B.push h)
  nu_balanced B := ν.nu_balanced (B.push h)
  nu_left B := ν.nu_left (B.push h)
  nu_right B := ν.nu_right (B.push h)
  nu_scalars B := ν.nu_scalars (B.push h)
  map_nu φ := ν.map_nu (φ.push h)
  nu_union w := ν.nu_union (w.push h)
  nu_mu k := ν.nu_mu (k.push h)
  nu_eps A := ν.nu_eps (A.push h)

end InternalFunctor.Transformation

/-- The pullback of an isomorphism of twists. -/
def LineTwist.Iso.pullback {T T' : LineTwist I X} (θ : T.Iso T') (h : C^∞⟮J, Y; I, X⟯) :
    (T.pullback h).Iso (T'.pullback h) where
  hom B := θ.hom (B.push h)
  inv B := θ.inv (B.push h)
  inv_hom B := θ.inv_hom (B.push h)
  hom_inv B := θ.hom_inv (B.push h)
  hom_map φ := θ.hom_map (φ.push h)
  hom_glue k := θ.hom_glue (k.push h)
  hom_one A := θ.hom_one (A.push h)
  hom_union w := θ.hom_union (w.push h)

/-- **The pullback of a twist is precomposition.**  By `LineTwist.isEquivalence_internalFunctor` the
twist `T` is that of a functor of internal categories on the super Euclidean bordisms over `X`.  A
smooth map `h : Y → X` gives a functor from the bordisms over `Y` to those over `X`, which composes
the maps to `Y` with `h`.  The twists that belong to the composite of these two functors are the
twists isomorphic to the pullback `T.pullback h`. -/
theorem LineTwist.nonempty_iso_pullback_iff {T : LineTwist I X} {h : C^∞⟮J, Y; I, X⟯}
    {T' : LineTwist J Y} : Nonempty (T'.Iso (T.pullback h)) ↔
      ∃ F : InternalFunctor I X, Nonempty (F.toTwist.Iso T) ∧
        Nonempty ((F.precomp h).toTwist.Iso T') :=
  ⟨fun ⟨θ⟩ => ⟨T.toFunctor, ⟨.refl T⟩, ⟨θ.symm⟩⟩,
    fun ⟨_, ⟨θ⟩, ⟨θ'⟩⟩ => ⟨θ'.symm.trans (θ.pullback h)⟩⟩

namespace InternalFunctor.Transformation

/-- Precomposition with the functor of `h`, for natural transformations between twists. -/
def pullback {T T' : LineTwist I X} (ν : T.toFunctor.Transformation T'.toFunctor 𝕜)
    (h : C^∞⟮J, Y; I, X⟯) : (T.pullback h).toFunctor.Transformation (T'.pullback h).toFunctor 𝕜 :=
  ν.precomp h

/-- Precomposition with the functor of `h`, for natural transformations from the constant twist. -/
def along {T : LineTwist K Z} {g : C^∞⟮I, X; K, Z⟯}
    (ν : (constantTwist I X).toFunctor.Transformation (T.pullback g).toFunctor 𝕜)
    (h : C^∞⟮J, Y; I, X⟯) :
    (constantTwist J Y).toFunctor.Transformation (T.pullback (g.comp h)).toFunctor 𝕜 :=
  ν.pullback h

end InternalFunctor.Transformation

namespace LineFieldTheory

variable {T : LineTwist K Z} {g : C^∞⟮I, X; K, Z⟯} {h : C^∞⟮J, Y; I, X⟯}

/-- **The pullback of a field theory is precomposition.**  By
`LineFieldTheory.isEquivalence_lineFieldTheory` the field theory `Φ` is that of a natural
transformation `ν` from the constant twist to `T`, on the super Euclidean bordisms over `X`.  A
smooth map `h : Y → X` gives a functor from the bordisms over `Y` to those over `X`, which composes
the maps to `Y` with `h`.  The field theories that belong to `ν` after this functor are the field
theories isomorphic to the pullback `Φ.pullback h`. -/
theorem nonempty_iso_pullback_iff {Φ : LineFieldTheory T I X g 𝕜}
    {Ψ : LineFieldTheory T J Y (g.comp h) 𝕜} : Nonempty (Ψ.Iso (Φ.pullback h)) ↔
      ∃ ν : (constantTwist I X).toFunctor.Transformation (T.pullback g).toFunctor 𝕜,
        Nonempty (ν.toFieldTheory.Iso Φ) ∧ Nonempty ((ν.along h).toFieldTheory.Iso Ψ) :=
  have e' (ν : (constantTwist I X).toFunctor.Transformation (T.pullback g).toFunctor 𝕜) :
      (ν.along h).toFieldTheory = (pullbackFunctor h).obj ν.toFieldTheory := rfl
  ⟨fun ⟨e⟩ => ⟨Φ.toTransformation, ⟨Φ.isoToTransformation⟩,
      ⟨e' Φ.toTransformation ▸ .trans ((pullbackFunctor h).map Φ.isoToTransformation) e.symm⟩⟩,
    fun ⟨ν, ⟨e⟩, ⟨e''⟩⟩ => ⟨.trans (e' ν ▸ e'').symm ((pullbackFunctor h).map e)⟩⟩

end LineFieldTheory

end Supermanifold

end
