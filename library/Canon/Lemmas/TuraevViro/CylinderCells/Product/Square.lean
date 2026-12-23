/-
Vectors at the squares of a product.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Product.Choices
import Canon.Lemmas.TuraevViro.CylinderCells.Product.SquarePairing
import Canon.Lemmas.TuraevViro.CylinderCells.Product.SquarePass
import Canon.Lemmas.TuraevViro.CylinderCells.SideBases

/-!
# Vectors at the squares of a product

The evaluation of the square over an edge of a surface, in the product of the surface with an
interval, is a sum of products of functionals.  These are given by dual bases of the morphisms
between the colour of the edge at the bottom, with the loops around its ends, and its colour at the
top.

## Main results

* `TuraevViro.exists_squareVectors`: the dual bases.
-/

universe w v u

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet PivotalCategoryB TensorNetwork
  StateSum

namespace TuraevViro

variable {C : Type u} {D V E F : Type} [Finite D] (N : CombinatorialMapB D V E F) (X : E → C)
  (a : V → C) (X' : E → C)

/-- The sides of a square on the boundary of a prism. -/
theorem walk_prism_lower {Y : Type} [Finite Y] [Nonempty Y] {next : Equiv.Perm Y}
    (h : ∀ x y, next.SameCycle x y) (x : Y) : walk (prism next h) (.lower, x) =
      [(.lower, x), (.up, next x), (.upper, x), (.down, x)] := by
  have hx : next.symm (next x) = x := next.symm_apply_apply x
  refine (walk_eq_iterate _ (n := 4) (by decide) (congrArg (PrismDart.lower, ·) hx) ?_).trans ?_
  · intro m hm h₀ he
    have h₁ := congrArg Prod.fst he
    obtain rfl | rfl | rfl : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    all_goals exact nomatch h₁
  · change [(PrismDart.lower, x), (.up, next x), (.upper, next.symm (next x)),
      (.down, next.symm (next x))] = _
    rw [hx]

variable (o : Orientation N)

/-- The letters of the square over a positive side, from its first side onwards. -/
theorem faceLetters_square (b : {s : F → D // ∀ f, N.face (s f) = f})
    (Y : (CombinatorialCobordism.product N).manifold.toCellGluing.MEdge → C)
    (hY : ∀ f : F, (CombinatorialCobordism.product N).manifold.cellLabel Y f =
      prismLabel N X a X' f) {x : D} (hx : o.1 x = true)
    (i : Σ f, (CombinatorialCobordism.product N).manifold.Face f)
    (hi : i = ⟨N.face x, .inr ⟨x, rfl⟩⟩) :
    faceLetters ((CombinatorialCobordism.product N).manifold.sphere i.1)
      ((productOrientation N o).onCell i.1)
      ((CombinatorialCobordism.product N).manifold.cellLabel Y i.1)
      ((productFirstSides N o b).1 i.1).1 i.2 =
    [(true, X (N.edge x)), (true, a (N.vert ((N.rot⁻¹ * N.flip) x))), (false, X' (N.edge x)),
      (false, a (N.vert x))] := by
  subst hi
  change (walk (prism (nextSide N _) (sameCycle_nextSide N _))
    (prismBase N o b _ (.inr ⟨x, rfl⟩))).map (fun d => ((productOrientation N o).1 ⟨N.face x, d⟩,
      (CombinatorialCobordism.product N).manifold.cellLabel Y (N.face x) (prismEdge d))) = _
  rw [prismBase_inr_of_pos N o b hx, walk_prism_lower, hY]
  change [(o.1 x, X (N.edge x)), (true, a (N.vert ((N.rot⁻¹ * N.flip) x))),
    (!o.1 x, X' (N.edge x)), (false, a (N.vert x))] = _
  rw [hx]
  rfl

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (X : E → C) (a : V → C) (X' : E → C) (b : {s : F → D // ∀ f, N.face (s f) = f})

/-- **Dual bases at the squares of a product.**  Dual bases of the morphisms between the colour of
an edge at the bottom, with the loops around its ends, and its colour at the top are vectors at the
squares over the two sides of the edge, and the evaluation of the square is the sum of the products
of their functionals. -/
theorem exists_squareVectors
    (Y : (CombinatorialCobordism.product N).manifold.toCellGluing.MEdge → C)
    (hY : ∀ f : F, (CombinatorialCobordism.product N).manifold.cellLabel Y f =
      prismLabel N X a X' f) :
    ∃ (n : E → ℕ) (β : ∀ e, Fin (n e) → (loopColour o a X e ⟶ X' e))
      (γ : ∀ e, Fin (n e) → (X' e ⟶ loopColour o a X e))
      (q : ∀ e, Fin (n e) → ∀ x, 𝟙_ C ⟶ squareWord N X a X' o x),
      (∀ e, IsDualPair (tracePairing (scalarTraceForm k) (loopColour o a X e) (X' e))
        (β e) (γ e)) ∧
      (∀ x i, squarePass N X a X' o x (q (N.edge x) i x) = (ρ_ _).inv ≫
        _ ◁ η_ (a (N.vert ((N.rot⁻¹ * N.flip) x))) _ ≫ (α_ _ _ _).inv ≫
          (loopConv o a X x ≫ signedMap (o.1 x) (β _ i) (γ _ i)) ▷ _) ∧
      ∀ (x : D) (_ : o.1 x = true)
        (i : Σ f, (CombinatorialCobordism.product N).manifold.Face f)
        (_ : i = ⟨N.face x, .inr ⟨x, rfl⟩⟩)
        (h : (CombinatorialCobordism.product N).manifold.partner (productFirstSides N o b) i ≠ i)
        (ξ : Fin (n (N.edge x)) → (CombinatorialCobordism.product N).manifold.outerColours
          (productOrientation N o) (productFirstSides N o b) Y i)
        (ξ' : Fin (n (N.edge x)) → (CombinatorialCobordism.product N).manifold.outerColours
          (productOrientation N o) (productFirstSides N o b) Y
            ((CombinatorialCobordism.product N).manifold.partner (productFirstSides N o b) i))
        (_ : ∀ j, HEq (ξ j) (turnList (fun c : C => c) [_] [_, _, _] rfl rfl (q _ j x)))
        (_ : ∀ j, HEq (ξ' j) (q (N.edge x) j (N.flip x))) (u v),
        (CombinatorialCobordism.product N).manifold.sidePairing (productOrientation N o)
            (productFirstSides N o b) Y k i h u v =
          ∑ j, (CombinatorialCobordism.product N).manifold.coFaceColours k (productOrientation N o)
              (productFirstSides N o b) Y i.1 i.2 (ξ j) u *
            (CombinatorialCobordism.product N).manifold.coFaceColours k (productOrientation N o)
              (productFirstSides N o b) Y _ _ (ξ' j) v := by
  have : IsSphericalFusion k C := {}
  obtain ⟨v, hv⟩ := Cylinder.exists_dualBases_verticalGraph k N o X a X'
  obtain ⟨β, γ, hβ, hs⟩ := Cylinder.exists_isDualPair_of_verticalPairing k N o X a X' v hv
  refine ⟨_, β, γ, fun e j x => squareVector (o.1 x) (X (N.edge x)) (a (N.vert x)) (X' (N.edge x))
    (a (N.vert ((N.rot⁻¹ * N.flip) x))) (v e j x), hβ, fun x i => ?_, ?_⟩
  · refine (whiskerLeft_contractLeg_squareVector _ _ _ _ _ _).trans ?_
    refine (Cylinder.bend_strandMap N o X a X' x (v _ i x)).symm.trans ?_
    rw [hs]
  · intro x hx i hi h ξ ξ' hξ hξ' u v'
    have hf := faceLetters_square N X a X' o b Y hY hx i hi
    have key : ∀ {A A' : C} (e : A = A') (f : 𝟙_ C ⟶ A), HEq (f ≫ eqToHom e) f := by
      rintro A A' rfl f
      simp
    have hB : squareWord N X a X' o (N.flip x) = boundaryWord
        ((CombinatorialCobordism.product N).manifold.sphere i.1)
        ((productOrientation N o).onCell i.1) ((productFirstSides N o b).1 i.1).1
        ((CombinatorialCobordism.product N).manifold.cellLabel Y i.1) i.2 := by
      rw [boundaryWord_eq_letters, hf]
      change signed (!o.1 (N.flip x)) (X (N.edge (N.flip x))) ⊗ (a (N.vert (N.flip x)) ⊗
        (signed (o.1 (N.flip x)) (X' (N.edge (N.flip x))) ⊗
          ((a (N.vert ((N.rot⁻¹ * N.flip) (N.flip x))))ᘁ ⊗ 𝟙_ C))) = _
      rw [o.2, hx, N.edge_flip_eq, vert_flip_eq_vert_next, vert_next_flip]
      rfl
    refine CombinatorialThreeManifold.sidePairing_eq_sum k _ _ _ _ h ξ ξ'
      (fun j => squareVector (o.1 (N.flip x)) (X (N.edge (N.flip x))) (a (N.vert (N.flip x)))
        (X' (N.edge (N.flip x))) (a (N.vert ((N.rot⁻¹ * N.flip) (N.flip x))))
          (v (N.edge x) j (N.flip x)) ≫ eqToHom hB)
      (fun j => (hξ' j).trans (key _ _).symm) (fun ζ => ?_) u v'
    exact sum_faceDuality_square k hx ((o.2 x).trans (congrArg not hx))
      (congrArg X (N.edge_flip_eq x)) (congrArg a (vert_flip_eq_vert_next N x))
      (congrArg X' (N.edge_flip_eq x)) (congrArg a (vert_next_flip N x))
      (Cylinder.verticalEnds_flip N o X a X' x) hf (fun j => v (N.edge x) j x)
      (fun j => v (N.edge x) j (N.flip x)) (hv x hx).1 ξ hξ _ (fun j => key _ _) ζ

end TuraevViro
