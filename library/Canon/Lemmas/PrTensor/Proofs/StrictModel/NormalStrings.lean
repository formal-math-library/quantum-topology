import Canon.Lemmas.PrTensor.Proofs.StrictModel.StringIcons
import Canon.Lemmas.PrTensor.Proofs.StrictModel.EdgeLifts
import Canon.Lemmas.PrTensor.Proofs.StrictModel.IsoArrows
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Chains

/-!
# The spaces of normal strings of Morita grids

Along the lengths of strings, the spaces of normal strings of Morita grids are discretely fibrant
Segal spaces.

## Main results

* `BraidedDualizability.BrTensModel.isSegalAlong_stringSpace`
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open TensModel GridCondition Universe

variable {k : Type u} [Field k] {C : GridCondition k}

/-- The strings between constant points are the normal ones. -/
theorem between_constGrids_iff {X : GridIndex} {x : C.stringDiagram.obj X} :
    (constGrids C).Between x ↔ IsNormalString (C := C) (m := X.1.card)
      (P := Fin (X.2.1.unop.len + 1)) (Q := Fin (X.2.2.1.unop.len + 1))
      (R := Fin (X.2.2.2.unop.len + 1)) x := by
  have key : ∀ i : X.2.2.2 ⟶ op ⦋0⦌, GridPointClass.vertex i x =
      (restrictVertices (C := C) (OrderHom.const (Fin 1) (i.unop.toOrderHom 0))).obj x := fun i ↦ by
    have hi : i.unop.toOrderHom = OrderHom.const _ (i.unop.toOrderHom 0) :=
      OrderHom.ext _ _ (funext fun q ↦ congrArg _ (Subsingleton.elim (α := Fin 1) q 0))
    exact (Functor.congr_obj (C.map_lengths X.1 X.2.1 X.2.2.1 i.unop) x).trans
      (congrArg (fun f ↦ (restrictVertices (C := C) f).obj x) hi)
  constructor
  · intro h β
    obtain ⟨L, hL⟩ := h (SimplexCategory.const ⦋0⦌ X.2.2.2.unop β).op
    exact ⟨L, (key _).symm.trans hL⟩
  · intro h i
    obtain ⟨L, hL⟩ := h (i.unop.toOrderHom 0)
    exact ⟨L, (key i).trans hL⟩

section column

variable (C) (γ : Canon.SegalGamma) (a q : SimplexCategoryᵒᵖ)

/-- The isomorphisms of normal strings of grids of one shape. -/
abbrev normalIsos : SSet.{u + 1} :=
  (constGrids C).diagram.column γ a q ⋙ isoArrows

variable {C γ a q}

/-- The icon at an edge of an isomorphism of normal strings, with its ends. -/
def normalIsoIcon {b : SimplexCategory} (z : (normalIsos C γ a q).obj (op b))
    {i j : Fin (b.len + 1)} (h : i ≤ j) :
    Σ (L M : GridData k γ.card (Fin (a.unop.len + 1)) (Fin (q.unop.len + 1))) (F G : GridHom L M),
      F ⟶ G :=
  stringIcon (C := C) (m := γ.card) (x := z.1.1) (y := z.2.1.1) z.2.2.hom h

/-- The icons of a restricted isomorphism of normal strings are icons of the isomorphism. -/
theorem normalIsoIcon_map {b b' : SimplexCategory} (f : b' ⟶ b)
    (z : (normalIsos C γ a q).obj (op b)) {i j : Fin (b'.len + 1)} (h : i ≤ j) :
    normalIsoIcon ((normalIsos C γ a q).map f.op z) h =
      normalIsoIcon z (f.toOrderHom.monotone h) := by
  refine Eq.trans ?_ (stringIcon_restrictVertices (C := C) (m := γ.card) (x := z.1.1) (y := z.2.1.1)
    z.2.2.hom f.toOrderHom h)
  have key : ∀ {F F' : C.StringCat γ.card (Fin (a.unop.len + 1)) (Fin (q.unop.len + 1))
      (Fin (b.len + 1)) ⥤ C.StringCat γ.card (Fin (a.unop.len + 1)) (Fin (q.unop.len + 1))
        (Fin (b'.len + 1))} (_ : F = F') {x y} (u : x ⟶ y),
      stringIcon (F.map u) h = stringIcon (F'.map u) h := by
    rintro F _ rfl x y u
    rfl
  exact key (C.map_lengths γ a q f) z.2.2.hom

/-- Isomorphisms of normal strings with the same source are equal if they have the same icons at
edges between different vertices. -/
theorem normalIsos_ext {b : SimplexCategory} {z z' : (normalIsos C γ a q).obj (op b)}
    (h : z.1 = z'.1)
    (h' : ∀ (i j : Fin (b.len + 1)) (h : i < j), normalIsoIcon z h.le = normalIsoIcon z' h.le) :
    z = z' := by
  obtain ⟨x, ⟨y, hy⟩, e⟩ := z
  obtain ⟨x', ⟨y', hy'⟩, e'⟩ := z'
  obtain rfl : x = x' := h
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj ((between_constGrids_iff.1 x.2).sigma_eq_of_edges
    (between_constGrids_iff.1 hy) (between_constGrids_iff.1 hy') (GridPointClass.ofIso e)
    (GridPointClass.ofIso e') h')
  subst h₁
  have h₃ := congrArg Iso.hom (eq_of_heq h₂)
  obtain rfl : e = e' := Iso.ext h₃
  rfl

/-- An isomorphism of normal strings of length one, from an edge of a string, is one of the edge. -/
theorem exists_normalIsoIcon_eq {b : SimplexCategory} {x : ((constGrids C).diagram.column γ a q).obj
    (op b)} {V : Fin (b.len + 1) → C.Obj γ.card (Fin (a.unop.len + 1)) (Fin (q.unop.len + 1))}
    {s : C.StringsWith V} (hx : x.1 = ⟨V, s⟩) {i j : Fin (b.len + 1)} (h : i ≤ j)
    (z : (normalIsos C γ a q).obj (op ⦋1⦌))
    (hz : z.1 = (((constGrids C).diagram.column γ a q).map
      (SimplexCategory.mkOfLe (n := b.len) i j h).op).toFunctor.obj x) :
    ∃ (F : GridHom (V i).1 (V j).1) (e : s.map h ≅ F),
      normalIsoIcon z (show (0 : Fin 2) ≤ 1 by decide) = ⟨_, _, _, F, e.hom⟩ := by
  let f : ⦋1⦌ ⟶ b := SimplexCategory.mkOfLe (n := b.len) i j h
  let r := f.toOrderHom
  have hz' : z.1.1 = (restrictVertices (C := C) r).obj ⟨V, s⟩ :=
    (congrArg Subtype.val hz).trans ((Functor.congr_obj (C.map_lengths γ a q f) x.1).trans
      (congrArg (restrictVertices (C := C) r).obj hx))
  exact exists_stringIcon_eq (s := s.verticesObj r) hz' (GridPointClass.ofIso z.2.2)
    (β := (0 : Fin 2)) (γ := (1 : Fin 2)) (by decide)

variable (C γ a q) in
/-- Isomorphisms of normal strings lift against monomorphisms of simplicial sets. -/
theorem rlp_isoSource_normalStrings : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
    (Functor.whiskerLeft ((constGrids C).diagram.column γ a q) isoSource) := by
  refine rlp_monomorphisms_of_edges (E := normalIsos C γ a q)
    (H := (constGrids C).diagram.column γ a q ⋙ Cat.objects) _
    { app := fun b ↦ ↾fun x : (constGrids C).Str (γ, a, q, b) ↦ ⟨x, x, Iso.refl x⟩
      naturality := fun b b' f ↦ ?_ } rfl ?_ ?_
  · ext x
    let F := (((constGrids C).diagram.column γ a q).map f).toFunctor
    exact (congrArg (fun e ↦ (⟨F.obj x, F.obj x, e⟩ : (normalIsos C γ a q).obj b'))
      (F.mapIso_refl x)).symm
  · exact fun z z' h ↦ normalIsos_ext h fun i j hij ↦
      absurd (Subsingleton.elim (α := Fin 1) i j) hij.ne
  · intro b x ε hε
    obtain ⟨⟨V, s⟩, hx⟩ := x
    choose F e hF using fun i j (h : i < j) ↦
      exists_normalIsoIcon_eq (V := V) (s := s) rfl h.le (ε i j h) (hε i j h)
    obtain ⟨t, η, ht, hη⟩ := (between_constGrids_iff.1 hx).exists_iso_of_edges F e
    let z : (normalIsos C γ a q).obj (op b) := ⟨⟨⟨V, s⟩, hx⟩, ⟨⟨V, t⟩, between_constGrids_iff.2 ht⟩,
      GridPointClass.isoMk ((C.stringIncl V).mapIso η)⟩
    have hz : ∀ i j (h : i < j), normalIsoIcon z h.le =
        normalIsoIcon (ε i j h) (show (0 : Fin 2) ≤ 1 by decide) := fun i j h ↦
      (congrArg (fun u : Σ G, s.map h.le ⟶ G ↦ (⟨_, _, _, u.1, u.2⟩ : Σ (L M : GridData k γ.card
        (Fin (a.unop.len + 1)) (Fin (q.unop.len + 1))) (F G : GridHom L M), F ⟶ G))
          (hη i j h)).trans (hF i j h).symm
    refine ⟨z, ⟨rfl, fun i j h ↦ normalIsos_ext (hε i j h).symm fun i' j' h' ↦ ?_⟩,
      fun z' h' ↦ normalIsos_ext h'.1 fun i j h ↦ ?_⟩
    · obtain ⟨rfl, rfl⟩ : i' = (0 : Fin 2) ∧ j' = (1 : Fin 2) := by
        revert i' j'
        decide
      exact (normalIsoIcon_map _ z h'.le).trans (hz i j h)
    · refine Eq.trans ?_ (hz i j h).symm
      have h₀₁ : (0 : Fin 2) ≤ 1 := by decide
      exact (normalIsoIcon_map (SimplexCategory.mkOfLe (n := b.len) i j h.le) z' h₀₁).symm.trans
        (congrArg (fun y : (normalIsos C γ a q).obj (op ⦋1⦌) ↦ normalIsoIcon y h₀₁) (h'.2 i j h))

variable (C γ a q) in
/-- The normal strings of grids form a simplicial category of strings. -/
theorem isStringColumn_normalStrings : IsStringColumn ((constGrids C).diagram.column γ a q) := by
  have h := C.isStringColumn_lengths γ a q
  refine ⟨fun x y ↦ h.isThin x.1 y.1, ⟨fun {x y} f ↦ ?_⟩, fun i x y e ↦ ⟨x, ⟨Iso.refl x⟩, ?_⟩,
    fun u v ↦ h.hom_ext u v, fun u v ↦ h.exists_hom u v, fun x y hxy ↦ ?_⟩
  · obtain ⟨g, hg, hg'⟩ := (h.isGroupoid.all_isIso (X := x.1) (Y := y.1) f).out
    exact ⟨g, hg, hg'⟩
  · have h₀ := normalIsos_ext (z := ⟨_, _, Iso.refl _⟩) (z' := ⟨_, _, e⟩) rfl fun i j hij ↦
      absurd (Subsingleton.elim (α := Fin 1) i j) hij.ne
    exact congrArg (fun z ↦ z.2.1) h₀
  · obtain ⟨z, ⟨e⟩, ⟨e'⟩⟩ := h.exists_obj x.1 y.1 (congrArg Subtype.val hxy)
    obtain ⟨z', hz', ⟨u⟩⟩ := isNormalForm_constGrids C z
    let R {b b' : SimplexCategory} (f : b' ⟶ b) := restrictFunctor (C.stringDiagram.column γ a q) f
    exact ⟨⟨z', hz'⟩, ⟨GridPointClass.isoMk ((R _).mapIso u.symm ≪≫ e)⟩,
      ⟨GridPointClass.isoMk ((R _).mapIso u.symm ≪≫ e')⟩⟩

end column

/-- The spaces of normal strings of Morita grids are discretely fibrant Segal spaces along the
lengths of strings. -/
theorem isSegalAlong_stringSpace (k : Type u) [Field k] (m : ℕ) :
    Canon.MultiSimplicialSpace.IsSegalAlong 2 ((normalGrids k).stringSpace.level m) where
  isDiscretelyFibrant n := isDiscretelyFibrant_columnSpace (rlp_isoSource_normalStrings
    (moritaGridCondition k) (Canon.SegalGamma.mk m) (op (n 0)) (op (n 1))) (op (n 3))
  isSegalSpace n := (isStringColumn_normalStrings (moritaGridCondition k) (Canon.SegalGamma.mk m)
    (op (n 0)) (op (n 1))).isSegalSpace_columnSpace (op (n 3))

end BraidedDualizability.BrTensModel

end
