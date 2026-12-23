import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollageSpan

/-!
# Pairings of spans

A pairing of spans along a splitting is a Deligne product of their collages that carries the pure
cells of the parts of a tuple to the pure cell of the tuple, compatibly with composition and
units. A choice of a span at every colour and of a pairing along every splitting is what a level
diagram on finitely many points is made from.

Original citation: Segal, Categories and cohomology theories.
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Section 2.2; Mandell, An
inverse K-theory functor, arXiv:1002.3622, Construction 3.1 with Variant 3.4; Kong, Zheng,
Semisimple and separable algebras in multi-fusion categories, arXiv:1706.06904, Remark 2.9 (after
Segal, 1974).
-/

noncomputable section

open CategoryTheory

namespace Canon

universe w

variable {k : Type w} [Field k] {m : ℕ} {P : Type} [Preorder P]

namespace CollageSpan

variable {B : Fin m → Collage k P} {T U W : Fin m → Bool}

/-- A product of the collages of spans which respects pure cells. -/
structure Pairing (d : IsColourSum T U W) (X : CollageSpan B T) (Y : CollageSpan B U)
    (Z : CollageSpan B W) where
  /-- The product. -/
  prod : CollageProduct X.collage Y.collage Z.collage
  /-- It is a Deligne product. -/
  isDeligneProduct : ∀ i j h, IsDeligneProduct k (prod.functor i j h)
  /-- The product of the pure cells of the parts is the pure cell. -/
  ν : ∀ {i j : P} (h : i ≤ j) (x : TupleCell B W i j h),
    prod.obj h ((X.pure i j h).obj ((TupleCell.left d i j h).obj x))
        ((Y.pure i j h).obj ((TupleCell.right d i j h).obj x)) ≅ (Z.pure i j h).obj x
  /-- The comparison is natural. -/
  ν_naturality : ∀ {i j : P} (h : i ≤ j) {x y : TupleCell B W i j h} (f : x ⟶ y),
    prod.map h ((X.pure i j h).map ((TupleCell.left d i j h).map f))
          ((Y.pure i j h).map ((TupleCell.right d i j h).map f)) ≫ (ν h y).hom =
      (ν h x).hom ≫ (Z.pure i j h).map f
  /-- The comparison commutes with composition. -/
  ν_comp : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) (x : TupleCell B W i j h)
    (y : TupleCell B W j l h'),
    (prod.interchange h h' _ _ _ _).hom ≫
        prod.map (h.trans h') (X.μ h h' _ _).hom (Y.μ h h' _ _).hom ≫
          (ν (h.trans h') (TupleCell.mul h h' x y)).hom =
      Z.collage.mulHom h h' (ν h x).hom (ν h' y).hom ≫ (Z.μ h h' x y).hom
  /-- The comparison respects units. -/
  ν_unit : ∀ i, (prod.unitIso i).hom ≫ prod.map le_rfl (X.ε i).hom (Y.ε i).hom ≫
      (ν le_rfl (TupleCell.unit B W i)).hom = (Z.ε i).hom

end CollageSpan

/-- Spans at all colours with pairings along all splittings. -/
structure Tupling (B : Fin m → Collage k P) where
  /-- The span at a colour. -/
  span : ∀ S : Fin m → Bool, CollageSpan B S
  /-- The pairing along a splitting. -/
  pairing : ∀ {T U W : Fin m → Bool} (d : IsColourSum T U W),
    CollageSpan.Pairing d (span T) (span U) (span W)

end Canon

end
