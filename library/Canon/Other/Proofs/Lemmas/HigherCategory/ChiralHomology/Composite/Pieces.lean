import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Composite.BarCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Composite.Finality
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Composite.Merging
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Descent.Colimit
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Lifting
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationHomotopy

/-!
# Pieces of a manifold over the bar cylinder

The pieces of a manifold over the bar cylinder of boxes form a cylinder of tuples of disjoint open
subsets; uniting them gives the open parts over the unions of boxes inside the part over the top
box. A section equivalent on cut boxes to values inverting passages to unions is composite when
the values at these unions have the value at the top as colimit.

## Main definitions

* `Canon.Bordism.BarBoxes.piecesUnion`, `Canon.Bordism.BarBoxes.topPieces`

## Main results

* `Canon.Bordism.BarBoxes.isColimitCylinder_pieces_iff`
* `Canon.Bordism.BarBoxes.isCompositeAlgebra_of_piecesUnion`

See more: Lurie, *On the classification of topological field theories*, Section 4.1.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TopologicalSpace

universe u

namespace Canon.Bordism

open MultiSimplex

variable {n : ℕ} {k : MultiSimplex n} {I : IntervalGrid (fun i ↦ (k i).len) 0}

/-- An active map of boxes forgets no box. -/
theorem CutBoxes.ofSimplicesHom_ne_none {a b : MultiSimplex n} {θ : a ⟶ b} (hθ : IsActive θ)
    (β : Fin (∏ i, (b i).len)) : (SegalGamma.ofSimplicesHom θ).toFun β ≠ none := by
  have h : ∀ i, ∃ γ, SegalGamma.Covers (θ i) γ (finPiFinEquiv.symm β i) := fun i ↦ by
    obtain ⟨γ, -, -, hγ⟩ := SegalGamma.exists_covers_of_between (θ i) (finPiFinEquiv.symm β i)
      (a i).len 0 (Fin.last _) (by simp) (by rw [(hθ i).1]; simp)
      (by rw [(hθ i).2]; exact (finPiFinEquiv.symm β i).2)
    exact ⟨γ, hγ⟩
  choose γ hγ using h
  refine Option.ne_none_iff_exists'.2 ⟨finPiFinEquiv γ, ?_⟩
  refine (SegalGamma.ofSimplicesHom_eq_some_iff θ β _).2 fun i ↦ ?_
  rw [Equiv.symm_apply_apply]
  exact hγ i

namespace BarBoxes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : FramedSubmanifold n (E × (Fin n → ℝ))) (I) (φ : one n ⟶ k)

/-- The pieces over the bar cylinder of boxes are tuples of disjoint subsets, none forgotten. -/
theorem isActiveFamily_cylinder_pieces :
    OpenTuple.IsActiveFamily (cylinder I φ ⋙ CutBoxes.pieces M k I) :=
  ⟨fun x _ _ h ↦ Opens.coe_disjoint.1 ((((cylinder I φ).obj x).disjoint_box h).preimage _),
    fun g ↦ CutBoxes.ofSimplicesHom_ne_none (isActive_cylinder_map I φ g)⟩

theorem cylinder_obj_zero (X : BarBoxes I φ) : (cylinder I φ).obj ((0 : Fin 2), X) = X.cutBoxes :=
  rfl

theorem cylinder_obj_one (X : BarBoxes I φ) : (cylinder I φ).obj ((1 : Fin 2), X) = top I φ :=
  rfl

/-- The open part over the top box. -/
noncomputable def topPieces : Opens M.carrier :=
  ((CutBoxes.pieces M k I).obj (top I φ)).union

/-- The open parts over the unions of boxes. -/
noncomputable def piecesUnion : BarBoxes I φ ⥤ Opens M.carrier where
  obj X := ((cylinder I φ ⋙ CutBoxes.pieces M k I).obj ((0 : Fin 2), X)).union
  map {X Y} f := homOfLE ((isActiveFamily_cylinder_pieces I M φ).union_le
    (show ((0 : Fin 2), X) ⟶ ((0 : Fin 2), Y) from (𝟙 _, f)))

theorem piecesUnion_le (X : BarBoxes I φ) : (piecesUnion I M φ).obj X ≤ topPieces I M φ := by
  rw [topPieces, ← cylinder_obj_one I φ X]
  exact (isActiveFamily_cylinder_pieces I M φ).union_le
    (show ((0 : Fin 2), X) ⟶ ((1 : Fin 2), X) from (homOfLE (Fin.zero_le _), 𝟙 _))

theorem mem_piecesUnion {X : BarBoxes I φ} {p : M.carrier} :
    p ∈ (piecesUnion I M φ).obj X ↔ p.1.2 ∈ X.union := by
  show p ∈ ((CutBoxes.pieces M k I).obj ((cylinder I φ).obj ((0 : Fin 2), X))).union ↔ _
  rw [cylinder_obj_zero, OpenTuple.union, Opens.mem_iSup, BarBoxes.union, Set.mem_iUnion]
  rfl

theorem mem_topPieces {p : M.carrier} :
    p ∈ topPieces I M φ ↔ ∃ β, p.1.2 ∈ (top I φ).box β := by
  rw [topPieces, OpenTuple.union, Opens.mem_iSup]
  rfl

theorem united_cylinder_pieces :
    (isActiveFamily_cylinder_pieces I M φ).united =
      DiscsAndOpens.oneOpens
        (DiscsAndOpens.coneOpens (piecesUnion I M φ) (piecesUnion_le I M φ)) := by
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) ?_
  · obtain ⟨i, X⟩ := x
    match i with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨i, X⟩ ⟨j, Y⟩ ⟨h, f⟩
    match i, j with
    | 0, 0 => exact heq_of_eq (Subtype.ext rfl)
    | 0, 1 => exact heq_of_eq (Subtype.ext rfl)
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => exact heq_of_eq (Subtype.ext rfl)

/-- Finitely many points of the part over the top box lie over the union of some boxes. -/
theorem exists_subset_piecesUnion {P : Set M.carrier} (hP : P.Finite)
    (hPU : P ⊆ topPieces I M φ) : ∃ X, P ⊆ (piecesUnion I M φ).obj X := by
  let β : Fin (∏ i, ((top I φ).index i).len) := finPiFinEquiv fun _ ↦ (0 : Fin 1)
  obtain ⟨X, hX⟩ := exists_subset_union (φ := φ) (hP.image fun p : M.carrier ↦ p.1.2) β (by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨β', hβ'⟩ := (mem_topPieces I M φ).1 (hPU hp)
    rwa [show β = β' from finPiFinEquiv.symm.injective
      (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)])
  exact ⟨X, fun p hp ↦ (mem_piecesUnion I M φ).2 (hX ⟨p, hp, rfl⟩)⟩

/-- The unions of boxes containing given points form a contractible category, if there are any. -/
theorem isWeakEquivalence_terminalFrom_nerve_piecesUnion {P : Set M.carrier} {X₀ : BarBoxes I φ}
    (h₀ : P ⊆ (piecesUnion I M φ).obj X₀) : IsWeakEquivalence (Limits.terminal.from (nerve
      (ObjectProperty.FullSubcategory fun X : BarBoxes I φ ↦
        P ⊆ (piecesUnion I M φ).obj X))) := by
  let K : Set (Fin n → ℝ) := (fun p : M.carrier ↦ p.1.2) '' P
  have e : (fun X : BarBoxes I φ ↦ P ⊆ (piecesUnion I M φ).obj X) =
      fun X : BarBoxes I φ ↦ K ⊆ X.union := by
    funext X
    exact propext ⟨fun h ↦ Set.image_subset_iff.2 fun p hp ↦ (mem_piecesUnion I M φ).1 (h hp),
      fun h p hp ↦ (mem_piecesUnion I M φ).2 (h ⟨p, hp, rfl⟩)⟩
  rw [e]
  exact isWeakEquivalence_terminalFrom_nerve_covering
    (Set.image_subset_iff.2 fun p hp ↦ (mem_piecesUnion I M φ).1 (h₀ hp))

variable {S : SymmetricMonoidalQuasicategory.{u}}
  (H : NerveSection (DiscsAndOpens.toGamma M).toNerve S.diagram)

/-- The single tuple of the top piece. -/
theorem isActiveFamily_top :
    OpenTuple.IsActiveFamily ((Functor.const (Discrete PUnit.{1})).obj
      ((CutBoxes.pieces M k I).obj (top I φ))) :=
  ⟨fun _ _ _ h ↦ Opens.coe_disjoint.1 (((top I φ).disjoint_box h).preimage _),
    fun _ _ ↦ Option.some_ne_none _⟩

/-- If the passages from disjoint open subsets to their unions go to equivalences, the values at
the pieces over the bar cylinder form a colimit exactly when those at the unions do. -/
theorem isColimitCylinder_pieces_iff
    (hs : ∀ e : ComposableArrows (OpenTuple M.carrier) 1,
      (∀ j, e.right.member j = ⨆ i : {i // e.hom.1.toFun i = some j}, e.left.member i.1) →
      (∀ i, e.hom.1.toFun i ≠ none) → e.right.index = SegalGamma.mk 1 →
        SSet.IsEquivalenceEdge_o
          (SSet.Edge.mk' ((DiscsAndOpens.opensSection H).app (m := op ⦋1⦌) e))) :
    SSet.IsColimitCylinder (nerveCylinder (BarBoxes I φ) ≫
        OpenTuple.IsActiveFamily.foldValues (DiscsAndOpens.opensSection H)
          (isActiveFamily_cylinder_pieces I M φ))
      ((OpenTuple.IsActiveFamily.foldValues (DiscsAndOpens.opensSection H)
        (isActiveFamily_top I M φ)).app _ ⟨ComposableArrows.mk₀ ⟨⟨⟩⟩⟩) ↔
      SSet.IsColimitCylinder
        (DiscsAndOpens.openValues (piecesUnion I M φ) (piecesUnion_le I M φ) H)
        (DiscsAndOpens.openValue H (topPieces I M φ)) := by
  have := S.isQuasicategory (SegalGamma.mk 1)
  have hd : Prod.sectR (1 : Fin 2) (BarBoxes I φ) ⋙ cylinder I φ ⋙ CutBoxes.pieces M k I =
      (Functor.const _).obj ((CutBoxes.pieces M k I).obj (top I φ)) :=
    (congrArg (· ⋙ CutBoxes.pieces M k I) (sectR_one_uncurry_mk₁ (toTop I φ))).trans
      (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦
        heq_of_eq ((CutBoxes.pieces M k I).map_id _))
  rw [OpenTuple.IsActiveFamily.isColimitCylinder_united_iff (DiscsAndOpens.opensSection H)
    (isActiveFamily_cylinder_pieces I M φ) _ hd hs (isActiveFamily_top I M φ),
    OpenTuple.IsActiveFamily.foldValues_congr _ _
      (DiscsAndOpens.isActiveFamily_oneOpens _) (united_cylinder_pieces I M φ)]
  refine iff_of_eq (congrArg (SSet.IsColimitCylinder _) ?_)
  show (S.diagram.map (SegalGamma.sumMap 1)).app _
      (DiscsAndOpens.openValue H (topPieces I M φ)) = _
  rw [show SegalGamma.sumMap 1 = 𝟙 (SegalGamma.mk 1) from
    SegalGamma.Hom.ext (funext fun i ↦ congrArg some (Subsingleton.elim (α := Fin 1) _ _)),
    S.diagram.map_id]
  rfl

/-- The values at the pieces over cut boxes, as values over the tuples of edges. -/
noncomputable def piecesSection :
    NerveSection (nerveMap (CutBoxes.toOver k I ⋙ (Over.forget k).op))
      (SegalGamma.ofSimplices n ⋙ S.diagram) :=
  NerveSection.toComp (G₀ := SegalGamma.ofSimplices n)
    (q := nerveMap (CutBoxes.toOver k I ⋙ (Over.forget k).op))
    ((DiscsAndOpens.opensSection H).pullback (nerveMap (CutBoxes.pieces M k I)))

omit M H in
/-- The tuples of edges of the unit cell form one point. -/
theorem isIso_sumMap_one :
    IsIso (SegalGamma.sumMap ((SegalGamma.ofSimplices n).obj (op (one n))).card) := by
  have h : (∏ i, (one n i).len) = 1 := Finset.prod_eq_one fun _ _ ↦ rfl
  refine ⟨⟨fun _ ↦ some ⟨0, by show 0 < ∏ i, (one n i).len; omega⟩⟩,
    SegalGamma.Hom.ext (funext fun i ↦ ?_),
    SegalGamma.Hom.ext (funext fun i ↦ congrArg some (Subsingleton.elim (α := Fin 1) _ _))⟩
  exact congrArg some (Fin.ext (show 0 = i.1 by have : i.1 < ∏ j, (one n j).len := i.2; omega))

omit M H in
/-- An active map followed by the map to one point is the map to one point. -/
theorem ofSimplices_endsMap_sumMap {a : MultiSimplex n} :
    (SegalGamma.ofSimplices n).map (endsMap a).op ≫
        SegalGamma.sumMap ((SegalGamma.ofSimplices n).obj (op (one n))).card =
      SegalGamma.sumMap ((SegalGamma.ofSimplices n).obj (op a)).card := by
  refine SegalGamma.Hom.ext (funext fun i ↦ ?_)
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1
    (CutBoxes.ofSimplicesHom_ne_none (θ := endsMap a) (fun _ ↦ ⟨rfl, rfl⟩) i)
  show ((SegalGamma.ofSimplicesHom (endsMap a)).toFun i).bind _ = _
  rw [hj]
  rfl

theorem cylinderValues_piecesSection :
    cylinderValues I φ (piecesSection I M H) ≫
        S.diagram.map (SegalGamma.sumMap ((SegalGamma.ofSimplices n).obj (op (one n))).card) =
      nerveCylinder (BarBoxes I φ) ≫
        OpenTuple.IsActiveFamily.foldValues (DiscsAndOpens.opensSection H)
          (isActiveFamily_cylinder_pieces I M φ) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  refine
    (ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_comp _ _) m) _).symm.trans ?_
  exact congrArg (fun l ↦ (S.diagram.map l).app m _) ofSimplices_endsMap_sumMap

theorem topValue_piecesSection :
    (S.diagram.map (SegalGamma.sumMap ((SegalGamma.ofSimplices n).obj (op (one n))).card)).app _
        (topValue I φ (piecesSection I M H)) =
      (OpenTuple.IsActiveFamily.foldValues (DiscsAndOpens.opensSection H)
        (isActiveFamily_top I M φ)).app (op ⦋0⦌)
          (⟨ComposableArrows.mk₀ ⟨⟨⟩⟩⟩ :
            (SSet.uliftFunctor.{u, 0}.obj (nerve (Discrete PUnit.{1}))) _⦋0⦌) := by
  refine
    (ConcreteCategory.congr_hom (NatTrans.congr_app (S.diagram.map_comp _ _) _) _).symm.trans ?_
  refine (congrArg (fun l ↦ (S.diagram.map l).app _ _) ofSimplices_endsMap_sumMap).trans ?_
  refine congrArg (fun v ↦ (S.diagram.map _).app _ v) ?_
  exact eq_of_heq (NerveSection.app_heq (DiscsAndOpens.opensSection H) (m := op ⦋0⦌)
    (ComposableArrows.ext₀ rfl))

/-- A section which on cut boxes is equivalent to the values at the pieces is composite if the
passages to unions go to equivalences and, for every map from the unit cell, the values at the
unions of boxes have the value at the top as colimit. -/
theorem isCompositeAlgebra_of_piecesUnion
    {s : NerveSection (nerveMap (Over.forget k).op) (SegalGamma.ofSimplices n ⋙ S.diagram)}
    (he : (piecesSection I M H).IsEquivalentTo fun {m} c ↦
      s.app (m := m) (c ⋙ CutBoxes.toOver k I))
    (hs : ∀ e : ComposableArrows (OpenTuple M.carrier) 1,
      (∀ j, e.right.member j = ⨆ i : {i // e.hom.1.toFun i = some j}, e.left.member i.1) →
      (∀ i, e.hom.1.toFun i ≠ none) → e.right.index = SegalGamma.mk 1 →
        SSet.IsEquivalenceEdge_o
          (SSet.Edge.mk' ((DiscsAndOpens.opensSection H).app (m := op ⦋1⦌) e)))
    (hunion : ∀ φ, SSet.IsColimitCylinder
      (DiscsAndOpens.openValues (piecesUnion I M φ) (piecesUnion_le I M φ) H)
      (DiscsAndOpens.openValue H (topPieces I M φ))) :
    IsCompositeAlgebra s := by
  have : SSet.Quasicategory ((SegalGamma.ofSimplices n ⋙ S.diagram).obj (op (one n))) :=
    S.isQuasicategory _
  refine isCompositeAlgebra_of_cylinderValues he
    (fun φ b ↦ isWeakEquivalence_nerve_structuredArrow_toBarIndex b) fun φ ↦ ?_
  have := S.isQuasicategory (SegalGamma.mk 1)
  have := isIso_sumMap_one (n := n)
  refine SSet.IsColimitCylinder.of_comp_isIso (p := S.diagram.map
    (SegalGamma.sumMap ((SegalGamma.ofSimplices n).obj (op (one n))).card)) ?_
  rw [cylinderValues_piecesSection, topValue_piecesSection]
  exact (isColimitCylinder_pieces_iff I M φ H hs).2 (hunion φ)

end BarBoxes

end Canon.Bordism
