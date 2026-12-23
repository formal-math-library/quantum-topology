/-
The 2-cells of a product.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Product.Edges
import Canon.Lemmas.TuraevViro.CylinderCells.Product.SquarePass
import Canon.Lemmas.TuraevViro.CylinderCells.Product.Walk
import Canon.Lemmas.TuraevViro.CylinderCells.Value

/-!
# The 2-cells of a product

The 2-cells of the product of a surface with an interval are the faces of its two ends, which are
free, and the squares over the edges.

## Main definitions

* `TuraevViro.productSquare`: the square over a side.
* `TuraevViro.positiveSquares`: the squares over the positive sides.

## Main results

* `TuraevViro.partner_productSquare`: the squares over the two sides of an edge are glued.
* `TuraevViro.cellLabel_product`: the labels of the edges of a prism.
* `TuraevViro.exists_outerColours`: vectors in the 2-cells, given in the faces and the squares.
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet Function

namespace TuraevViro

variable {D V E F : Type} [Finite D] (N : CombinatorialMapB D V E F)

/-- The square over a side. -/
abbrev productSquare (x : D) : Σ f, (CombinatorialCobordism.product N).manifold.Face f :=
  ⟨N.face x, .inr ⟨x, rfl⟩⟩

theorem productSquare_injective : Injective (productSquare N) := fun x _ h =>
  congrArg (fun i : Σ f, Bool ⊕ {x // N.face x = f} => i.2.elim (fun _ => x) Subtype.val) h

/-- The 2-cell of a face at the bottom. -/
theorem source_face_product (f : F) :
    ((CombinatorialCobordism.product N).source.face f).1 = ⟨f, .inl false⟩ := by
  obtain ⟨d, rfl⟩ := N.mirror.face_surjective f
  exact (CombinatorialCobordism.product N).source.face_apply d

/-- The 2-cell of a face at the top. -/
theorem target_face_product (f : F) :
    ((CombinatorialCobordism.product N).target.face f).1 = ⟨f, .inl true⟩ := by
  obtain ⟨d, rfl⟩ := N.face_surjective f
  exact (CombinatorialCobordism.product N).target.face_apply d

/-- The labels of the edges of a prism. -/
theorem cellLabel_product {C : Type u}
    (X : (CombinatorialCobordism.product N).manifold.toCellGluing.MEdge → C) (f : F) :
    (CombinatorialCobordism.product N).manifold.cellLabel X f =
      prismLabel N (fun e => X ((CombinatorialCobordism.product N).source.edge e).1)
        (fun v => X (verticalEdge N v))
        (fun e => X ((CombinatorialCobordism.product N).target.edge e).1) f := by
  funext e
  obtain ⟨x, _ | _⟩ | x := e
  · exact congrArg X ((productEdgeEquiv N).injective (productEdgeEquiv_source N (N.edge x)).symm)
  · exact congrArg X ((productEdgeEquiv N).injective (productEdgeEquiv_target N (N.edge x)).symm)
  · exact congrArg X ((productEdgeEquiv N).injective ((productEdgeEquiv N).apply_symm_apply _).symm)

variable (o : Orientation N) (b : {s : F → D // ∀ f, N.face (s f) = f})

/-- The squares over the two sides of an edge are glued. -/
theorem partner_productSquare (x : D) : (CombinatorialCobordism.product N).manifold.partner
    (productFirstSides N o b) (productSquare N x) = productSquare N (N.flip x) :=
  (CombinatorialCobordism.product N).manifold.partner_faceOf (productFirstSides N o b)
    (productDart N .lower x)

/-- Every 2-cell is free or a square. -/
theorem exists_face_or_square (i : Σ f, (CombinatorialCobordism.product N).manifold.Face f) :
    (∃ t : (CombinatorialCobordism.product N).manifold.BoundaryFace, t.1 = i) ∨
      ∃ x, productSquare N x = i := by
  obtain ⟨f, (_ | _) | ⟨x, rfl⟩⟩ := i
  exacts [.inl ⟨_, source_face_product N f⟩, .inl ⟨_, target_face_product N f⟩, .inr ⟨x, rfl⟩]

/-- The squares are not free. -/
theorem productSquare_ne (t : (CombinatorialCobordism.product N).manifold.BoundaryFace) (x : D) :
    productSquare N x ≠ t.1 := fun h => t.2 (productDart N .lower x) h
  ((isInterior_productCells N).2 ⟨nofun, nofun⟩)

/-- The squares over the positive sides. -/
def positiveSquares :
    (CombinatorialCobordism.product N).manifold.SideChoice (productFirstSides N o b) :=
  ⟨{i | ∃ x, o.1 x = true ∧ productSquare N x = i}, by
    rintro _ ⟨x, _, rfl⟩ h
    exact N.flip_ne x (productSquare_injective N ((partner_productSquare N o b x).symm.trans h)), by
    have hmem : ∀ x, (∃ y, o.1 y = true ∧ productSquare N y = productSquare N x) ↔ o.1 x = true :=
      fun x => ⟨fun ⟨y, hy, h⟩ => productSquare_injective N h ▸ hy, fun h => ⟨x, h, rfl⟩⟩
    intro i h
    obtain ⟨t, rfl⟩ | ⟨x, rfl⟩ := exists_face_or_square N i
    · exact absurd (((CombinatorialCobordism.product N).manifold.partner_eq_self_iff _ t.1).2 t.2) h
    · refine (hmem x).trans (Iff.trans ?_ (not_congr (iff_of_eq (congrArg (fun i =>
        ∃ y, o.1 y = true ∧ productSquare N y = i) (partner_productSquare N o b x)))).symm)
      rw [hmem, o.2, Bool.not_eq_true', Bool.not_eq_false]⟩

/-- The orientation of the edges of a prism, seen from outside. -/
noncomputable abbrev outerOrientation (f : F) : Orientation (outerPrism N f) :=
  mirrorOrientation (prism (nextSide N f) (sameCycle_nextSide N f))
    ((productOrientation N o).onCell f)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (X : E → C)
  (a : V → C) (X' : E → C)

section Word

variable {f : F} {x : {x // N.face x = f}}

/-- The word of the square over a negative side. -/
theorem boundaryWord_square_of_neg (hx : o.1 x = false) :
    boundaryWord (outerPrism N f) (outerOrientation N o f)
      (mirrorBase (prism (nextSide N f) (sameCycle_nextSide N f)) ((productFirstSides N o b).1 f)).1
        (prismLabel N X a X' f) (.inr x) = squareWord N X a X' o x := by
  refine congrArg (listObj _) ((congrArg (walk (outerPrism N f)) ?_).trans
    (walk_outerPrism_bottom N f x))
  refine (congrArg (prismRot (nextSide N f)) (prismBase_inr_of_neg N o b hx)).trans ?_
  exact congrArg (PrismDart.bottom, ·) ((nextSide N f).symm_apply_apply x)

/-- The word of the square over a positive side. -/
theorem boundaryWord_square_of_pos (hx : o.1 x = true) :
    boundaryWord (outerPrism N f) (outerOrientation N o f)
      (mirrorBase (prism (nextSide N f) (sameCycle_nextSide N f)) ((productFirstSides N o b).1 f)).1
        (prismLabel N X a X' f) (.inr x) = listObj (fun c : C => c) [a (N.vert x), leg N o X' x,
          (a (N.vert ((N.rot⁻¹ * N.flip) x)))ᘁ, signed (!o.1 x) (X (N.edge x))] :=
  congrArg (listObj _) ((congrArg (walk (outerPrism N f)) (congrArg (prismRot (nextSide N f))
    (prismBase_inr_of_pos N o b hx))).trans (walk_outerPrism_up N f x))

end Word

variable {X a X'} [PivotalCategoryB C]

/-- Vectors in the 2-cells of a product, seen from outside the prisms, are given by vectors in the
free 2-cells and at the squares. -/
theorem exists_outerColours
    {Y : (CombinatorialCobordism.product N).manifold.toCellGluing.MEdge → C}
    (hY : ∀ f : F, (CombinatorialCobordism.product N).manifold.cellLabel Y f =
      prismLabel N X a X' f)
    (ψ : ∀ t : (CombinatorialCobordism.product N).manifold.BoundaryFace,
      (CombinatorialCobordism.product N).manifold.outerColours (productOrientation N o)
        (productFirstSides N o b) Y t.1) (q : ∀ x, 𝟙_ C ⟶ squareWord N X a X' o x) :
    ∃ χ : ∀ i, (CombinatorialCobordism.product N).manifold.outerColours (productOrientation N o)
        (productFirstSides N o b) Y i, (∀ i t, t.1 = i → HEq (χ i) (ψ t)) ∧
      (∀ i x, productSquare N x = i → o.1 x = false → HEq (χ i) (q x)) ∧
        ∀ i x, productSquare N x = i → o.1 x = true →
          HEq (χ i) (turnList (fun c : C => c) [_] [_, _, _] rfl rfl (q x)) := by
  suffices h : ∀ i, ∃ χ : (CombinatorialCobordism.product N).manifold.outerColours
      (productOrientation N o) (productFirstSides N o b) Y i, (∀ t, t.1 = i → HEq χ (ψ t)) ∧
        (∀ x, productSquare N x = i → o.1 x = false → HEq χ (q x)) ∧
          ∀ x, productSquare N x = i → o.1 x = true →
            HEq χ (turnList (fun c : C => c) [_] [_, _, _] rfl rfl (q x)) by
    choose χ h h₀ h₁ using h
    exact ⟨χ, h, h₀, h₁⟩
  intro i
  obtain ⟨t, rfl⟩ | ⟨x, rfl⟩ := exists_face_or_square N i
  · refine ⟨ψ t, fun t' h => ?_, fun x h => absurd h (productSquare_ne N t x),
      fun x h => absurd h (productSquare_ne N t x)⟩
    obtain rfl := Subtype.ext h
    rfl
  · have key : ∀ {A B : C} (h : A = B) (ζ : 𝟙_ C ⟶ B), ∃ χ : 𝟙_ C ⟶ A, HEq χ ζ := by
      rintro A _ rfl ζ
      exact ⟨ζ, .rfl⟩
    have hZ := congrArg (fun Z => boundaryWord (outerPrism N (N.face x))
      (outerOrientation N o (N.face x)) (mirrorBase (prism (nextSide N (N.face x))
        (sameCycle_nextSide N (N.face x))) ((productFirstSides N o b).1 (N.face x))).1 Z
          (.inr ⟨x, rfl⟩)) (hY (N.face x))
    cases hx : o.1 x
    · obtain ⟨χ, hχ⟩ := key
        (hZ.trans (boundaryWord_square_of_neg N o b X a X' (x := ⟨x, rfl⟩) hx)) (q x)
      refine ⟨χ, fun t h => absurd h.symm (productSquare_ne N t x), fun y h _ => ?_,
        fun y h h' => ?_⟩
      · obtain rfl := productSquare_injective N h
        exact hχ
      · obtain rfl := productSquare_injective N h
        exact nomatch hx.symm.trans h'
    · obtain ⟨χ, hχ⟩ := key
        (hZ.trans (boundaryWord_square_of_pos N o b X a X' (x := ⟨x, rfl⟩) hx))
          (turnList (fun c : C => c) [_] [_, _, _] rfl rfl (q x))
      refine ⟨χ, fun t h => absurd h.symm (productSquare_ne N t x), fun y h h' => ?_,
        fun y h _ => ?_⟩
      · obtain rfl := productSquare_injective N h
        exact nomatch hx.symm.trans h'
      · obtain rfl := productSquare_injective N h
        exact hχ

end TuraevViro
