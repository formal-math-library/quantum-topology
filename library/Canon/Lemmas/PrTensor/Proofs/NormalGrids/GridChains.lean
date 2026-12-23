import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.StringLabelling
import Canon.Lemmas.PrTensor.Proofs.NormalGrids.Morita
import Canon.PrTensor.Presentation.Proofs.GridPoints.GridStringPoint
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.StringSpace

/-!
# Chains of icons of the strings of Morita grids

A vertex of the space of normal strings of Morita grids is a chain of icons of normal strings of
grids with fixed vertices, and gives a point of the `Γ`-object of all maps into the powers of the
rows of the bicategory of finite families of presentable categories, naturally.

## Main definitions and results

* `BraidedDualizability.BrTensModel.stringChain`: the chain of icons.
* `BraidedDualizability.BrTensModel.vertexPoint`: the point.
* `BraidedDualizability.BrTensModel.map_vertexPoint`: naturality.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite PrTensor
open ComparisonTheorems.TCPresentation (rows)
open HigherCat (rowsAmbient)
open HigherCat.Bridge (fromCanonGamma)

namespace BraidedDualizability.BrTensModel

open TensModel GridCondition
open ComparisonTheorems.TCPresentation.Points (comp_comp_comp_eq comp_incl_unique exists_comp_incl_eq)

variable {k : Type w} [Field k] {m m' : ℕ} {P Q P' Q' R R' : Type} [Preorder P] [Preorder Q]
  [Preorder P'] [Preorder Q'] [Preorder R] [Preorder R'] {C : GridCondition k}

/-- A constant string is normal. -/
theorem isNormal_of_eq_constString {x : C.StringCat m P Q R} {L : C.Obj m P Q}
    (h : x = constString L) : (GridString.core fun β => (x.1 β).1).IsNormal x.2 := by
  subst h
  exact fun β => ⟨rfl, rfl⟩

/-- Restrictions of normal strings are normal. -/
theorem isNormal_pullback {V : R → GridData k m P Q} {x : GridString V}
    (hx : (GridString.core V).IsNormal x) (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q)
    (r : R' →o R) : (GridString.core fun β => (V (r β)).pullback φ f e).IsNormal
      (x.pullback φ f e r) := fun β => by
  obtain ⟨h, i⟩ := hx (r β)
  exact ⟨congrArg (GridHom.pullbackFunctor φ f e).obj h,
    (congrArg (GridHom.pullbackFunctor φ f e).mapIso i).trans (eqToIso_map _ _)⟩

/-- A string whose restriction to a vertex is constant is normal at this vertex. -/
theorem exists_of_restrictVertices_eq {V : R → C.Obj m P Q} {x : C.StringsWith V} {β : R}
    {L : C.Obj m P Q} (h : (restrictVertices (C := C) (OrderHom.const (Fin 1) β)).obj ⟨V, x⟩ =
      constString L) : ∃ h : 𝟙 (V β).1 = x.map (le_refl β), x.idIso β = eqToIso h :=
  isNormal_of_eq_constString h (0 : Fin 1)

/-- The strings with constant points are normal. -/
theorem isNormal_of_between {X : GridIndex} {x : C.stringDiagram.obj X}
    (hx : (constGrids C).Between x) :
    (GridString.core fun β => (Sigma.fst x β).1).IsNormal (Sigma.snd x) := fun β => by
  obtain ⟨L, hL⟩ := hx (SimplexCategory.const ⦋0⦌ X.2.2.2.unop β).op
  exact exists_of_restrictVertices_eq ((Functor.congr_obj (C.map_lengths X.1 X.2.1 X.2.2.1
    (SimplexCategory.const ⦋0⦌ X.2.2.2.unop β)) x).symm.trans hL)

/-- Every chain of strings has fixed vertices. -/
theorem exists_comp_stringIncl_eq {c : ℕ} (Z : Fin (c + 1) ⥤ C.StringCat m P Q R) :
    ∃ (V : R → C.Obj m P Q) (X : Fin (c + 1) ⥤ C.StringsWith V), X ⋙ C.stringIncl V = Z :=
  ⟨_, exists_comp_incl_eq Z _ fun j => (fst_eq (Z.map (homOfLE (Fin.zero_le j)))).symm⟩

/-- Restriction of strings with given vertices. -/
theorem stringIncl_comp_restrictStrings (V : R → C.Obj m P Q) (φ : ColourMap m' m) (f : P' →o P)
    (e : Q' →o Q) (r : R' →o R) : C.stringIncl V ⋙ restrictStrings φ f e r =
      GridString.pullbackFunctor φ f e r ⋙
        C.stringIncl fun β => (V (r β)).pullback φ f e :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

section

variable {γ γ' : Canon.SegalGamma} {K K' : Fin 4 → SimplexCategory}

/-- The chain of icons of strings of a vertex of the space of normal strings. -/
def stringChain (z : ((normalGrids k).stringSpace.obj (γ, op K)) _⦋0⦌) :
    Fin ((K 3).len + 1) ⥤ (moritaGridCondition k).StringCat γ.card (Fin ((K 0).len + 1))
      (Fin ((K 1).len + 1)) (Fin ((K 2).len + 1)) :=
  ((show ComposableArrows (Core (ComposableArrows ((normalGrids k).obj
      (γ, op (K 0), op (K 1), op (K 2))) (K 3).len)) 0 from z).obj (0 : Fin 1)).of ⋙
    (constGrids (moritaGridCondition k)).incl (γ, op (K 0), op (K 1), op (K 2))

/-- The strings of a vertex of the space of normal strings are normal. -/
theorem isNormal_stringChain (z : ((normalGrids k).stringSpace.obj (γ, op K)) _⦋0⦌)
    (q : Fin ((K 3).len + 1)) : (GridString.core fun β =>
      (((stringChain z).obj q).1 β).1).IsNormal ((stringChain z).obj q).2 :=
  isNormal_of_between (X := (γ, op (K 0), op (K 1), op (K 2)))
    (((show ComposableArrows (Core (ComposableArrows ((normalGrids k).obj
      (γ, op (K 0), op (K 1), op (K 2))) (K 3).len)) 0 from z).obj (0 : Fin 1)).of.obj q).2

/-- The chain of icons of strings is natural. -/
theorem stringChain_map (u : ((γ, op K) : Canon.SegalGamma × (Canon.MultiSimplex 4)ᵒᵖ) ⟶
      (γ', op K')) (z : ((normalGrids k).stringSpace.obj (γ, op K)) _⦋0⦌) :
    stringChain (((normalGrids k).stringSpace.map u).app _ z) =
      (u.2.unop 3).toOrderHom.monotone.functor ⋙ stringChain z ⋙
        restrictStrings (colourMap u.1) (u.2.unop 0).toOrderHom (u.2.unop 1).toOrderHom
          (u.2.unop 2).toOrderHom :=
  rfl

/-- A chain of icons with given vertices that a vertex of the space of normal strings is consists of
normal strings. -/
theorem isNormal_of_comp_eq {z : ((normalGrids k).stringSpace.obj (γ, op K)) _⦋0⦌}
    {V : Fin ((K 2).len + 1) → (moritaGridCondition k).Obj γ.card (Fin ((K 0).len + 1))
      (Fin ((K 1).len + 1))} {X : Fin ((K 3).len + 1) ⥤ (moritaGridCondition k).StringsWith V}
    (h : X ⋙ (moritaGridCondition k).stringIncl V = stringChain z) (q : Fin ((K 3).len + 1)) :
    (GridString.core fun β => (V β).1).IsNormal (X.obj q) := by
  have := isNormal_stringChain z q
  rw [← h] at this
  exact this

/-- The point of a vertex of the space of normal strings. -/
theorem exists_stringPoint (z : ((normalGrids k).stringSpace.obj (γ, op K)) _⦋0⦌) :
    ∃ y : (((rowsAmbient (rows (PrOp2.{w} k)) 2).obj γ.card).obj (op K)) _⦋0⦌,
      ∀ (V : Fin ((K 2).len + 1) → (moritaGridCondition k).Obj γ.card (Fin ((K 0).len + 1))
          (Fin ((K 1).len + 1))) (X : Fin ((K 3).len + 1) ⥤ (moritaGridCondition k).StringsWith V)
        (hX : ∀ q, (GridString.core fun β => (V β).1).IsNormal (X.obj q)),
        X ⋙ (moritaGridCondition k).stringIncl V = stringChain z → y = stringPoint X hX := by
  obtain ⟨V, X, h⟩ := exists_comp_stringIncl_eq (stringChain z)
  refine ⟨stringPoint X (isNormal_of_comp_eq h), fun V' X' hX' h' => ?_⟩
  obtain ⟨rfl, hX⟩ := comp_incl_unique (h.trans h'.symm)
  obtain rfl := eq_of_heq hX
  rfl

/-- The point of the ambient space that a vertex of the space of normal strings gives. -/
def vertexPoint (z : ((normalGrids k).stringSpace.obj (γ, op K)) _⦋0⦌) :
    (((rowsAmbient (rows (PrOp2.{w} k)) 2).obj γ.card).obj (op K)) _⦋0⦌ :=
  (exists_stringPoint z).choose

/-- The point of a vertex, for any chain of icons of strings with given vertices. -/
theorem vertexPoint_eq {z : ((normalGrids k).stringSpace.obj (γ, op K)) _⦋0⦌}
    {V : Fin ((K 2).len + 1) → (moritaGridCondition k).Obj γ.card (Fin ((K 0).len + 1))
      (Fin ((K 1).len + 1))} {X : Fin ((K 3).len + 1) ⥤ (moritaGridCondition k).StringsWith V}
    (h : X ⋙ (moritaGridCondition k).stringIncl V = stringChain z)
    (hX : ∀ q, (GridString.core fun β => (V β).1).IsNormal (X.obj q)) :
    vertexPoint z = stringPoint X hX :=
  (exists_stringPoint z).choose_spec V X hX h

/-- The two forms of the preimages of subsets under a map of finite pointed sets. -/
theorem pointedColour_map_fromCanonGamma (f : γ ⟶ γ') :
    pointedColour (InfinityCat.FinPtd.ofGamma.{w}.map (fromCanonGamma.map f)) = colourMap f :=
  colourMap_ext (congrArg Canon.ColourMap.toFun
    (ComparisonTheorems.TCPresentation.Points.pointedColour_map_fromCanonGamma.{w} f))

/-- **The point of a vertex is natural.** -/
theorem map_vertexPoint (u : ((γ, op K) : Canon.SegalGamma × (Canon.MultiSimplex 4)ᵒᵖ) ⟶
      (γ', op K')) (z : ((normalGrids k).stringSpace.obj (γ, op K)) _⦋0⦌) :
    (((rowsAmbient (rows (PrOp2.{w} k)) 2).map (fromCanonGamma.map u.1)).app (op K')).app _
        ((((rowsAmbient (rows (PrOp2.{w} k)) 2).obj γ.card).map u.2).app _ (vertexPoint z)) =
      vertexPoint (((normalGrids k).stringSpace.map u).app _ z) := by
  obtain ⟨V, X, h⟩ := exists_comp_stringIncl_eq (stringChain z)
  have hX := isNormal_of_comp_eq h
  have hX' (q : Fin ((K' 3).len + 1)) := isNormal_pullback (hX ((u.2.unop 3).toOrderHom q))
    (pointedColour (InfinityCat.FinPtd.ofGamma.{w + 2}.map (fromCanonGamma.map u.1)))
    (u.2.unop 0).toOrderHom (u.2.unop 1).toOrderHom (u.2.unop 2).toOrderHom
  rw [vertexPoint_eq h hX]
  refine (map_stringPoint X hX (fromCanonGamma.map u.1) u.2.unop hX').trans
    (vertexPoint_eq (V := fun β => (V ((u.2.unop 2).toOrderHom β)).pullback
      (pointedColour (InfinityCat.FinPtd.ofGamma.{w + 2}.map (fromCanonGamma.map u.1)))
      (u.2.unop 0).toOrderHom (u.2.unop 1).toOrderHom)
      (X := restrictChain X (fromCanonGamma.map u.1) u.2.unop) ?_ hX').symm
  refine Eq.trans ?_ (stringChain_map u z).symm
  refine (comp_comp_comp_eq _ X _ (stringIncl_comp_restrictStrings V (pointedColour
    (InfinityCat.FinPtd.ofGamma.{w + 2}.map (fromCanonGamma.map u.1))) _ _ _).symm).trans ?_
  exact congrArg₂ (fun Z φ => (u.2.unop 3).toOrderHom.monotone.functor ⋙ Z ⋙
    restrictStrings φ (u.2.unop 0).toOrderHom (u.2.unop 1).toOrderHom (u.2.unop 2).toOrderHom) h
      (pointedColour_map_fromCanonGamma.{w + 2} u.1)

end

end BraidedDualizability.BrTensModel
