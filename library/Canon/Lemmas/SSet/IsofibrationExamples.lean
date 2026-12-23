/-
Isofibrations of simplicial sets: examples, counterexamples and the matching maps of low levels.
-/
import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.AlgebraicTopology.MatchingObjectLow
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.FinPointedArrowsFibration
import Canon.Lemmas.InfinityCat.NFinIsofibration
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.SSet.MappingSpaceVertex

/-!
# Isofibrations of simplicial sets

A map of simplicial sets is an isofibration (`SSet.IsIsofibration`) if it is an inner fibration
and every invertible edge of the target whose source is the image of a vertex `x` is the image
of an invertible edge with source `x`. This file collects general facts, examples and
counterexamples.

* `SSet.isIsofibration_of_isIso`, `SSet.IsIsofibration.comp`: isomorphisms are isofibrations,
  and isofibrations compose;
* `SSet.isIsofibration_iff_quasicategory_of_isTerminal`: over a point, the isofibrations are the
  quasi-categories;
* `SSet.isIsofibration_iff_infinityCat`: between quasi-categories they are the isofibrations of
  ∞-categories of `InfinityCat.IsIsofibration`;
* `SSet.arrowsSubcomplex.isIsofibration_ι_iff`: the inclusion into `N(Fin∗)` of the nerve of a
  wide subcategory is an isofibration exactly when the subcategory contains the isomorphisms;
* `SSet.not_isIsofibration_nerveMap_parity`: the nerve of the parity functor from the natural
  numbers to the free-living isomorphism is an inner fibration along which every edge lifts, and
  not an isofibration;
* `SSet.isIsofibration_matchingMap_zero_iff`, `SSet.isIsofibration_matchingMap_one_iff`: for a
  simplicial object `X` in simplicial sets, the matching map of level `0` is an isofibration
  exactly when `X_0` is a quasi-category, and that of level `1` exactly when
  `(d₁, d₀) : X_1 ⟶ X_0 × X_0` is one;
* `SSet.not_isIsofibration_diag_coherentIso`,
  `SSet.not_isIsofibration_matchingMap_one_const_coherentIso`: the diagonal of the nerve of the
  free-living isomorphism is not an isofibration, so the matching map of level `1` of the
  constant simplicial object on that nerve is not one.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace SSet

variable {C D E : SSet.{u}}

/-- A degenerate edge is invertible. -/
theorem isInvertibleEdge_degenerateEdge (X : SSet.{u}) (x : X _⦋0⦌) :
    X.IsInvertibleEdge (X.σ 0 x) :=
  ⟨(Edge.InvStruct.invStructId x).ofEq rfl⟩

/-- An isomorphism of simplicial sets is an isofibration. -/
theorem isIsofibration_of_isIso (F : C ⟶ D) [IsIso F] : IsIsofibration F := by
  refine ⟨MorphismProperty.of_isIso innerFibrations F, fun x e he ⟨I⟩ => ?_⟩
  refine ⟨(inv F).app _ e, ?_, ?_, ⟨(I.map (inv F)).ofEq rfl⟩⟩
  · have h := NatTrans.naturality_apply (inv F) (SimplexCategory.δ (1 : Fin 2)).op e
    refine h.symm.trans ((congrArg ((inv F).app _) he).trans ?_)
    exact congrArg (fun t : C ⟶ C => t.app _ x) (IsIso.hom_inv_id F)
  · exact congrArg (fun t : D ⟶ D => t.app _ e) (IsIso.inv_hom_id F)

/-- Isofibrations are closed under composition. -/
theorem IsIsofibration.comp {F : C ⟶ D} {G : D ⟶ E} (hF : IsIsofibration F)
    (hG : IsIsofibration G) : IsIsofibration (F ≫ G) := by
  refine ⟨innerFibrations.comp_mem _ _ hF.1 hG.1, fun x e he hi => ?_⟩
  obtain ⟨e₁, h₁, h₂, h₃⟩ := hG.2 (F.app _ x) e he hi
  obtain ⟨e₂, k₁, k₂, k₃⟩ := hF.2 x e₁ h₁ h₃
  exact ⟨e₂, k₁, (congrArg (G.app _) k₂).trans h₂, k₃⟩

/-- A map to a terminal simplicial set is an isofibration exactly when its source is a
quasi-category: the only edges of a terminal simplicial set are degenerate. -/
theorem isIsofibration_iff_quasicategory_of_isTerminal {X T : SSet.{u}} (hT : IsTerminal T)
    (f : X ⟶ T) : IsIsofibration f ↔ Quasicategory X := by
  rw [quasicategory_iff_of_isTerminal f hT, innerFibration_iff]
  refine ⟨fun h => h.1, fun h => ⟨h, fun x e _ _ =>
    ⟨X.σ 0 x, X.δ_comp_σ_succ_apply (0 : Fin 1) x, ?_, isInvertibleEdge_degenerateEdge X x⟩⟩⟩
  exact yonedaEquiv.symm.injective (hT.hom_ext _ _)

/-- Between quasi-categories the isofibrations are the isofibrations of ∞-categories. -/
theorem isIsofibration_iff_infinityCat [Quasicategory C] [Quasicategory D] (F : C ⟶ D) :
    IsIsofibration F ↔ InfinityCat.IsIsofibration F := by
  constructor
  · rintro ⟨hi, hl⟩
    refine ⟨inferInstance, inferInstance, ⟨hi⟩, fun x y f ⟨I⟩ => ?_⟩
    obtain ⟨e', h₁, h₂, ⟨I'⟩⟩ := hl x f.edge f.src_eq ⟨I.ofEq rfl⟩
    exact ⟨C.δ 0 e', Edge.mk e' h₁ rfl, ⟨I'.ofEq rfl⟩, h₂⟩
  · rintro ⟨-, -, hi, hl⟩
    refine ⟨hi.mem, fun x e he ⟨I⟩ => ?_⟩
    obtain ⟨x', e', ⟨I'⟩, h⟩ := hl x (D.δ 0 e) (Edge.mk e he rfl) ⟨I.ofEq rfl⟩
    exact ⟨e'.edge, e'.src_eq, h, ⟨I'.ofEq rfl⟩⟩

/-! ### Wide simplicial subsets of the nerve of finite pointed sets -/

/-- The edge of an isomorphism of finite pointed sets is invertible in `N(Fin∗)`. -/
theorem isInvertibleEdge_finPointedNerve_of_isIso {a b : FinPointed} (f : a ⟶ b) [IsIso f] :
    finPointedNerve.{u}.IsInvertibleEdge (ULift.up (ComposableArrows.mk₁ f)) := by
  have hid : ∀ a : FinPointed, (⊤ : MorphismProperty FinPointed) (𝟙 a) := fun _ => trivial
  obtain ⟨I⟩ := arrowsSubcomplex.isInvertibleEdge_of_isIso (W := ⊤) hid f trivial trivial
    ⟨ULift.up (ComposableArrows.mk₁ f), (arrowsSubcomplex.mem_one_iff hid _).2 trivial⟩ rfl
  exact ⟨(I.map (arrowsSubcomplex.{u} ⊤).ι).ofEq rfl⟩

/-- For a class `W` of maps of finite pointed sets that contains the identities and is closed
under composition, the inclusion into `N(Fin∗)` of the simplicial subset of the simplices with
arrows in `W` is an isofibration exactly when `W` contains the isomorphisms. -/
theorem arrowsSubcomplex.isIsofibration_ι_iff {W : MorphismProperty FinPointed}
    (hid : ∀ a : FinPointed, W (𝟙 a))
    (hcomp : ∀ {a b c : FinPointed} (f : a ⟶ b) (g : b ⟶ c), W f → W g → W (f ≫ g)) :
    IsIsofibration (arrowsSubcomplex.{u} W).ι ↔
      ∀ {a b : FinPointed} (f : a ⟶ b), IsIso f → W f := by
  refine ⟨fun h a b f hf => ?_, fun h => arrowsSubcomplex.isIsofibration_ι hid hcomp h⟩
  obtain ⟨e', -, he', -⟩ := h.2
    ⟨ULift.up (ComposableArrows.mk₀ a), arrowsSubcomplex.vertex_mem hid _⟩
    (ULift.up (ComposableArrows.mk₁ f)) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
    (isInvertibleEdge_finPointedNerve_of_isIso f)
  have hmem := (arrowsSubcomplex.mem_one_iff hid e'.1).1 e'.2
  rw [show e'.1 = ULift.up (ComposableArrows.mk₁ f) from he'] at hmem
  exact hmem

/-! ### The parity functor -/

/-- The nerve of the parity functor from the ordered set of natural numbers to the free-living
isomorphism is an inner fibration. -/
theorem innerFibrations_nerveMap_parity : innerFibrations (nerveMap InfinityCat.parity) :=
  (InfinityCat.innerFibration_of_quasicategory_nerve (D := WalkingIso.{0}) _).mem

/-- Every edge of the nerve of the free-living isomorphism whose source is the image of a vertex
`x` under the parity functor is the image of an edge with source `x`. -/
theorem exists_edge_lift_nerveMap_parity (x : (nerve ℕ) _⦋0⦌) (e : coherentIso.{0} _⦋1⦌)
    (he : coherentIso.{0}.δ 1 e = (nerveMap InfinityCat.parity).app _ x) :
    ∃ e' : (nerve ℕ) _⦋1⦌, (nerve ℕ).δ 1 e' = x ∧ (nerveMap InfinityCat.parity).app _ e' = e := by
  obtain ⟨x', e', h⟩ := InfinityCat.exists_lift_nerveMap_parity x (coherentIso.{0}.δ 0 e)
    (Edge.mk e he rfl)
  exact ⟨e'.edge, e'.src_eq, h⟩

/-- The nerve of the parity functor is not an isofibration: the edge of the isomorphism starts
at the image of `0` and is invertible, and an invertible edge of the nerve of the natural
numbers has equal ends. -/
theorem not_isIsofibration_nerveMap_parity : ¬ IsIsofibration (nerveMap InfinityCat.parity) := by
  intro h
  obtain ⟨e', h₁, h₂, ⟨I⟩⟩ := h.2 (ComposableArrows.mk₀ (0 : ℕ)) coherentIso.hom.{0}.edge
    (coherentIso.hom.{0}.src_eq.trans (ComposableArrows.ext₀ rfl))
    ⟨coherentIso.invStructHom.{0}.ofEq rfl⟩
  exact InfinityCat.not_exists_invStruct_lift_parity
    ⟨(nerve ℕ).δ 0 e', Edge.mk e' h₁ rfl, ⟨I.ofEq rfl⟩, h₂⟩

/-! ### The matching maps of levels zero and one -/

open CategoryTheory.SimplicialObject

/-- The matching map of level one of a simplicial object in simplicial sets is an isofibration
exactly when the pair of the source and the target, from level one to the product of two copies
of level zero, is one. -/
theorem isIsofibration_matchingMap_one_iff (X : SimplicialObject SSet.{u}) :
    IsIsofibration (matchingMap 1 X) ↔
      IsIsofibration (lift (X.δ 1) (X.δ 0) : X.obj (op ⦋1⦌) ⟶ X.obj (op ⦋0⦌) ⊗ X.obj (op ⦋0⦌)) := by
  rw [← matchingMap_one_comp_matchingObjectOneIso_hom]
  refine ⟨fun h => h.comp (isIsofibration_of_isIso _), fun h => ?_⟩
  have h' := h.comp (isIsofibration_of_isIso (matchingObjectOneIso X).inv)
  rwa [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h'

/-- The matching map of level zero of a simplicial object in simplicial sets is an isofibration
exactly when level zero is a quasi-category. -/
theorem isIsofibration_matchingMap_zero_iff (X : SimplicialObject SSet.{u}) :
    IsIsofibration (matchingMap 0 X) ↔ Quasicategory (X.obj (op ⦋0⦌)) :=
  isIsofibration_iff_quasicategory_of_isTerminal (isTerminalMatchingObjectZero X) _

/-- The diagonal of the nerve of the free-living isomorphism is not an isofibration: the edge
of the product that is degenerate in the first factor and the isomorphism in the second is
invertible and starts on the diagonal, and no edge of the diagonal lies over it. -/
theorem not_isIsofibration_diag_coherentIso :
    ¬ IsIsofibration (lift (𝟙 coherentIso.{u}) (𝟙 coherentIso.{u})) := by
  intro h
  let j : coherentIso.{u} ⟶ coherentIso.{u} ⊗ coherentIso.{u} :=
    lift (const coherentIso.x₀) (𝟙 _)
  have hsrc : (coherentIso.{u} ⊗ coherentIso.{u}).δ 1 (j.app _ coherentIso.hom.edge) =
      (lift (𝟙 coherentIso.{u}) (𝟙 coherentIso.{u})).app _ coherentIso.x₀ :=
    Prod.ext ((NatTrans.naturality_apply (const coherentIso.x₀) _ coherentIso.hom.edge).symm.trans
      (const_app_vertex _ _)) coherentIso.hom.src_eq
  obtain ⟨e', -, he', -⟩ := h.2 coherentIso.x₀ (j.app _ coherentIso.hom.edge) hsrc
    ⟨(coherentIso.invStructHom.map j).ofEq rfl⟩
  have h₁ : e' = (const coherentIso.x₀ : coherentIso.{u} ⟶ coherentIso.{u}).app _
      coherentIso.hom.edge :=
    congrArg (fun t => (fst coherentIso.{u} coherentIso.{u}).app _ t) he'
  have h₂ : e' = coherentIso.hom.edge :=
    congrArg (fun t => (snd coherentIso.{u} coherentIso.{u}).app _ t) he'
  have h₃ : coherentIso.{u}.δ 0 e' = coherentIso.x₀ := by
    rw [h₁]
    exact (NatTrans.naturality_apply (const coherentIso.x₀) _ coherentIso.hom.edge).symm.trans
      (const_app_vertex _ _)
  rw [h₂, coherentIso.hom.tgt_eq] at h₃
  exact Bool.noConfusion (congrArg
    (fun s : ComposableArrows WalkingIso.{u} 0 => WalkingIso.equivBool (s.obj 0)) h₃)

/-- The matching map of level one of the constant simplicial object on the nerve of the
free-living isomorphism is not an isofibration: it is the diagonal. -/
theorem not_isIsofibration_matchingMap_one_const_coherentIso :
    ¬ IsIsofibration (matchingMap 1 ((Functor.const SimplexCategoryᵒᵖ).obj coherentIso.{u})) := by
  intro h
  have h' := (isIsofibration_matchingMap_one_iff
    ((Functor.const SimplexCategoryᵒᵖ).obj coherentIso.{u})).1 h
  have h₁ : SimplicialObject.δ ((Functor.const SimplexCategoryᵒᵖ).obj coherentIso.{u})
      (1 : Fin 2) = 𝟙 coherentIso.{u} := rfl
  have h₀ : SimplicialObject.δ ((Functor.const SimplexCategoryᵒᵖ).obj coherentIso.{u})
      (0 : Fin 2) = 𝟙 coherentIso.{u} := rfl
  rw [h₁, h₀] at h'
  exact not_isIsofibration_diag_coherentIso h'

end SSet
