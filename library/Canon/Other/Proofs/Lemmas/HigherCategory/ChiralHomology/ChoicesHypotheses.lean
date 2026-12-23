import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FamilyBoxesTuples
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.PieceValuesInverts
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.PostcompEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.UnitedPieces
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Composite

/-!
# The values on pieces of a section invert maps of boxes and unions

A map out of a finite pointed set is an inert one followed by one keeping every point, and on
pieces these restrict to parts and unite disjoint parts; a map of boxes with an invertible map of
indices is one with united pieces, and boxes map to their parts under inert maps by inert maps of
pieces. So a section over discs and families which inverts such maps of tuples gives values on
pieces inverting merging, maps over identities and inert maps.

## Main results

* `Canon.SegalGamma.exists_inert_comp_eq`
* `Canon.Bordism.PieceValues.invertsMerging_ofSection`
* `Canon.Bordism.PieceValues.invertsOverIdentities_ofSection`
* `Canon.Bordism.PieceValues.invertsInert_ofSection`
-/

open CategoryTheory Opposite Simplicial Set

universe u

noncomputable section

namespace Canon

/-- A map of finite pointed sets is an inert map followed by one keeping every point. -/
theorem SegalGamma.exists_inert_comp_eq {X Y : SegalGamma} (h : X ⟶ Y) :
    ∃ (Z : SegalGamma) (p : X ⟶ Z) (r : Z ⟶ Y),
      p ≫ r = h ∧ SegalGamma.IsInert p ∧ ∀ z, r.toFun z ≠ none := by
  classical
  let P : Fin X.card → Prop := fun i ↦ h.toFun i ≠ none
  let e := Fintype.equivFin {i // P i}
  let p : X ⟶ SegalGamma.mk (Fintype.card {i // P i}) :=
    ⟨fun i ↦ if hi : P i then some (e ⟨i, hi⟩) else none⟩
  let r : SegalGamma.mk (Fintype.card {i // P i}) ⟶ Y := ⟨fun z ↦ h.toFun (e.symm z).1⟩
  refine ⟨_, p, r, SegalGamma.Hom.ext (funext fun i ↦ ?_), fun z ↦ ⟨(e.symm z).1, ?_, ?_⟩,
    fun z ↦ (e.symm z).2⟩
  · show (p.toFun i).bind r.toFun = _
    by_cases hi : P i
    · simp [p, r, hi]
    · simp only [p, dif_neg hi, Option.bind_none]
      exact (not_not.1 hi).symm
  · simp [p, (e.symm z).2]
  · intro i hi
    by_cases hP : P i
    · simp only [p, dif_pos hP, Option.some.injEq] at hi
      simp [← hi]
    · simp [p, hP] at hi

namespace Bordism.PieceValues

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}
  (H : NerveSection (DiscsAndFamilies.toGamma n).toNerve S.diagram)
  {m : SegalGamma} {k : MultiSimplex n} {a : SimplexCategory}
  (b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a)

/-- The values on pieces of a section are its values at the tuples of pieces. -/
theorem ofSection_value_heq {d : SimplexCategoryᵒᵖ}
    (σ : (nerve (FamilyBoxes k b.family.intervals × Under m)).obj d) :
    HEq (((ofSection H).value b).app σ)
      (H.app ((DiscsAndFamilies.ofFamilies n).ofNerve.app d
        ((nerveMap (FamilyBoxes.pieces b)).app d σ))) := by
  refine (NerveSection.restrictAlong_app (G := FamilyTuple.toGamma n) _ _
    FamilyBoxes.pieces_toGamma σ).trans ?_
  generalize ((nerveMap (FamilyBoxes.pieces b)).app d σ) = τ
  have key : ∀ (q : nerve (FamilyTuple n) ⟶ nerve SegalGamma)
      (e : (DiscsAndFamilies.ofFamilies n).ofNerve ≫ (DiscsAndFamilies.toGamma n).toNerve = q),
      HEq ((e ▸ H.pullback (DiscsAndFamilies.ofFamilies n).ofNerve :
        NerveSection q S.diagram).app τ)
        (H.app ((DiscsAndFamilies.ofFamilies n).ofNerve.app d τ)) := by
    rintro q rfl
    rfl
  exact key _ (FamilyTuple.ofNerve_toNerve n)

/-- The section sends the edge over a map of tuples to an equivalence. -/
abbrev InvertsTupleMap {T T' : FamilyTuple n} (φ : T ⟶ T') : Prop :=
  SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (H.app (m := op ⦋1⦌)
    ((DiscsAndFamilies.ofFamilies n).ofNerve.app (op ⦋1⦌)
      (ComposableArrows.mk₁ φ : (nerve (FamilyTuple n)) _⦋1⦌))))

/-- The values on pieces at an arrow are invertible exactly when the section inverts the map of
pieces. -/
theorem isEquivalenceEdge_ofSection_iff
    {q q' : FamilyBoxes k b.family.intervals × Under m} (u : q ⟶ q') :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (((ofSection H).value b).app (m := op ⦋1⦌)
      (ComposableArrows.mk₁ u))) ↔ InvertsTupleMap H ((FamilyBoxes.pieces b).map u) := by
  have key : ∀ {Z Z' : SegalGamma} (_ : Z = Z') {x : (S.diagram.obj Z) _⦋1⦌}
      {y : (S.diagram.obj Z') _⦋1⦌}, HEq x y →
        (SSet.IsEquivalenceEdge_o (SSet.Edge.mk' x) ↔ SSet.IsEquivalenceEdge_o (SSet.Edge.mk' y)) := by
    rintro Z _ rfl x y h
    cases h
    rfl
  have e : (nerveMap (FamilyBoxes.pieces b)).app (op ⦋1⦌) (ComposableArrows.mk₁ u) =
      (ComposableArrows.mk₁ ((FamilyBoxes.pieces b).map u) : (nerve (FamilyTuple n)) _⦋1⦌) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine (key ?_ (ofSection_value_heq H b (d := op ⦋1⦌) (ComposableArrows.mk₁ u))).trans ?_
  · rfl
  · rw [e]

/-- Members of a map of tuples cover their targets. -/
def Covers {T T' : FamilyTuple n} (φ : T ⟶ T') : Prop :=
  ∀ j, ∀ p ∈ (T'.member j).carrier, ∃ i, φ.map.toFun i = some j ∧
    ∃ q ∈ (T.member i).carrier, (q.1, TopologicalSimplex.map φ.simplexMap q.2) = p

/-- Changing the map of labels covers the pieces: every point of a piece is in one going to it. -/
theorem covers_pieces_map (X : FamilyBoxes k b.family.intervals) {h h' : Under m} (v : h ⟶ h') :
    Covers ((FamilyBoxes.pieces b).map ((𝟙 X, v) : (X, h) ⟶ (X, h'))) := by
  intro j p ⟨hbox, γ, hγ, hp⟩
  have hv : h.hom ≫ v.right = h'.hom := Under.w v
  obtain ⟨y, hy, hy'⟩ := Option.bind_eq_some_iff.1
    ((congrArg (fun g : m ⟶ h'.right ↦ g.toFun γ) hv).trans hγ)
  refine ⟨finProdFinEquiv (y, (finProdFinEquiv.symm j).2), ?_, p, ⟨?_, γ, ?_, hp⟩, ?_⟩
  · refine (SegalGamma.smashMap_eq_some_iff
      (p := (h.right, (SegalGamma.ofSimplices n).obj (op X.index)))
      (q := (h'.right, (SegalGamma.ofSimplices n).obj (op X.index)))
      (v.right, (SegalGamma.ofSimplices n).map (𝟙 (op X.index))) _ j).2 ?_
    simp only [Equiv.symm_apply_apply, CategoryTheory.Functor.map_id]
    exact ⟨hy', rfl⟩
  · erw [Equiv.symm_apply_apply]; exact hbox
  · erw [Equiv.symm_apply_apply]; exact hy
  · show (p.1, TopologicalSimplex.map (𝟙 X.base) p.2) = p
    rw [TopologicalSimplex.map_id]
    rfl

/-- A map of labels gives an inert map of pieces when it is inert. -/
theorem isInert_pieces_map (X : FamilyBoxes k b.family.intervals) {h h' : Under m} (v : h ⟶ h')
    (hv : SegalGamma.IsInert v.right) :
    SegalGamma.IsInert ((FamilyBoxes.pieces b).map ((𝟙 X, v) : (X, h) ⟶ (X, h'))).map := by
  intro j
  obtain ⟨y, hy, huniq⟩ := hv (finProdFinEquiv.symm j).1
  refine ⟨finProdFinEquiv (y, (finProdFinEquiv.symm j).2), ?_, fun i hi ↦ ?_⟩
  · refine (SegalGamma.smashMap_eq_some_iff
      (p := (h.right, (SegalGamma.ofSimplices n).obj (op X.index)))
      (q := (h'.right, (SegalGamma.ofSimplices n).obj (op X.index)))
      (v.right, (SegalGamma.ofSimplices n).map (𝟙 (op X.index))) _ j).2 ?_
    simp only [Equiv.symm_apply_apply, CategoryTheory.Functor.map_id]
    exact ⟨hy, rfl⟩
  · obtain ⟨h₁, h₂⟩ := (SegalGamma.smashMap_eq_some_iff
      (p := (h.right, (SegalGamma.ofSimplices n).obj (op X.index)))
      (q := (h'.right, (SegalGamma.ofSimplices n).obj (op X.index)))
      (v.right, (SegalGamma.ofSimplices n).map (𝟙 (op X.index))) i j).1 hi
    simp only [CategoryTheory.Functor.map_id] at h₂
    rw [← huniq _ h₁, ← (Option.some.inj h₂ : _ = (finProdFinEquiv.symm j).2)]
    exact (Equiv.apply_symm_apply _ _).symm

/-- A map of labels keeping every label keeps every piece. -/
theorem ne_none_pieces_map (X : FamilyBoxes k b.family.intervals) {h h' : Under m} (v : h ⟶ h')
    (hv : ∀ z, v.right.toFun z ≠ none) (i) :
    ((FamilyBoxes.pieces b).map ((𝟙 X, v) : (X, h) ⟶ (X, h'))).map.toFun i ≠ none := by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hv (finProdFinEquiv.symm i).1)
  refine Option.ne_none_iff_exists'.2 ⟨finProdFinEquiv (y, (finProdFinEquiv.symm i).2), ?_⟩
  refine (SegalGamma.smashMap_eq_some_iff
    (p := (h.right, (SegalGamma.ofSimplices n).obj (op X.index)))
    (q := (h'.right, (SegalGamma.ofSimplices n).obj (op X.index)))
    (v.right, (SegalGamma.ofSimplices n).map (𝟙 (op X.index))) i _).2 ?_
  simp only [Equiv.symm_apply_apply, CategoryTheory.Functor.map_id]
  exact ⟨hy, rfl⟩

/-- A section over discs and families which inverts the maps of tuples over an identity of
simplices that cover their targets and are inert or keep every index gives values on pieces
inverting merging. -/
theorem invertsMerging_ofSection
    (hinert : ∀ {T T' : FamilyTuple n} (φ : T ⟶ T') (h : T.simplex = T'.simplex),
      φ.simplexMap = eqToHom h → SegalGamma.IsInert φ.map → Covers φ → InvertsTupleMap H φ)
    (hunion : ∀ {T T' : FamilyTuple n} (φ : T ⟶ T') (h : T.simplex = T'.simplex),
      φ.simplexMap = eqToHom h → (∀ i, φ.map.toFun i ≠ none) → Covers φ → InvertsTupleMap H φ) :
    InvertsMerging (ofSection H) := by
  intro m k a b c h
  obtain ⟨Z, p, r, hpr, hp, hr⟩ := SegalGamma.exists_inert_comp_eq h.hom
  let f : Under.mk (𝟙 m) ⟶ Under.mk p := Under.homMk p (Category.id_comp p)
  let g : Under.mk p ⟶ h := Under.homMk r hpr
  have hfg : f ≫ g = Under.mkIdInitial.to h := Under.mkIdInitial.hom_ext _ _
  let F : (c, Under.mk (𝟙 m)) ⟶ (c, Under.mk p) := Prod.mkHom (𝟙 c) f
  let G : (c, Under.mk p) ⟶ (c, h) := Prod.mkHom (𝟙 c) g
  have e : F ≫ G = (Prod.mkHom (𝟙 c) (Under.mkIdInitial.to h) :
      (c, Under.mk (𝟙 m)) ⟶ (c, h)) := Prod.hom_ext (Category.comp_id _) hfg
  have h₁ := (isEquivalenceEdge_ofSection_iff H b F).2
    (hinert _ rfl rfl (isInert_pieces_map b c f hp) (covers_pieces_map b c f))
  have h₂ := (isEquivalenceEdge_ofSection_iff H b G).2
    (hunion _ rfl rfl (ne_none_pieces_map b c g hr) (covers_pieces_map b c g))
  have h₃ := (NerveSection.isEquivalenceEdge_comp_iff_of_left
    (fun i ↦ S.isQuasicategory i) _ F G h₁).1 h₂
  rw [e] at h₃
  exact h₃

/-- The united pieces are the union of the tuple of pieces. -/
theorem isUnion_pieces (X : FamilyBoxes k b.family.intervals) (h : Under m) :
    ((FamilyBoxes.pieces b).obj (X, h)).IsUnion (FamilyBoxes.unitedMember b h.hom X) where
  isOpenPart i := by
    have hi := IsOpenPullback.of_comp (Category.id_comp X.toParam)
      (FamilyBoxes.isOpenPullback_member b.family h.hom X i)
      (FamilyBoxes.isOpenPullback_iUnion_member b h.hom X) fun p hp ↦ by
        rw [TopologicalSimplex.map_id]
        exact mem_iUnion.2 ⟨i, hp⟩
    exact ⟨hi, ((b.str : Framing (a := a) b.family.total).pull_pull
      (FamilyBoxes.isOpenPullback_iUnion_member b h.hom X) hi
      (FamilyBoxes.isOpenPullback_member b.family h.hom X i) (Category.id_comp _)).symm⟩
  disjoint _ _ hne := FamilyBoxes.disjoint_member b.family h.hom X hne
  exists_mem _ hp := mem_iUnion.1 hp

/-- A map of boxes with an invertible map of indices gives one of pieces with an invertible map
of finite pointed sets. -/
theorem isIso_pieces_map {c c' : FamilyBoxes k b.family.intervals} (u : c ⟶ c') [IsIso u.index]
    (h : Under m) : IsIso ((FamilyBoxes.pieces b).map ((u, 𝟙 h) : (c, h) ⟶ (c', h))).map := by
  let v : (h.right, (SegalGamma.ofSimplices n).obj (op c.index)) ⟶
      (h.right, (SegalGamma.ofSimplices n).obj (op c'.index)) :=
    Prod.mkHom (𝟙 h.right) ((SegalGamma.ofSimplices n).map u.index.op)
  have : IsIso v := (isIso_prod_iff _ _).2 ⟨inferInstanceAs (IsIso (𝟙 h.right)),
    inferInstanceAs (IsIso ((SegalGamma.ofSimplices n).map u.index.op))⟩
  exact inferInstanceAs (IsIso (SegalGamma.smash.map v))

/-- A section over discs and families which inverts the maps of tuples with invertible maps of
finite pointed sets that are weak equivalences on spaces of discs gives values on pieces inverting
maps over identities. -/
theorem invertsOverIdentities_ofSection
    (hiso : ∀ {T T' : FamilyTuple n} (φ : T ⟶ T'), IsIso φ.map →
      (∀ X, IsWeakEquivalence (DiscsAndFamilies.postcompMap φ X)) → InvertsTupleMap H φ) :
    InvertsOverIdentities (ofSection H) := by
  intro m k a b c c' u hu
  let φ : (c, Under.mk (𝟙 m)) ⟶ (c', Under.mk (𝟙 m)) := Prod.mkHom u (𝟙 _)
  have := isIso_pieces_map b u (Under.mk (𝟙 m))
  exact (isEquivalenceEdge_ofSection_iff H b φ).2 (hiso _ this fun X ↦
    (isUnion_pieces b c (Under.mk (𝟙 m))).isWeakEquivalence_postcompMap
      (isUnion_pieces b c' (Under.mk (𝟙 m))) ((FamilyBoxes.pieces b).map φ)
      (FamilyBoxes.isOpenPart_unitedMember b (𝟙 m) u)
      (FamilyBoxes.isWeakEquivalence_discSpaceMap_united b (𝟙 m) u) X)

/-- The pieces map inertly to those of the part of the boxes under an inert map of indices. -/
theorem isInert_pieces_inertPart (c : FamilyBoxes k b.family.intervals) {index : MultiSimplex n}
    {θ : index ⟶ c.index} (hθ : MultiSimplex.IsInert θ) (h : Under m) :
    SegalGamma.IsInert ((FamilyBoxes.pieces b).map
      ((c.toInertPart hθ, 𝟙 h) : (c, h) ⟶ (c.inertPart hθ, h))).map := by
  intro j
  obtain ⟨e, he, huniq⟩ := FamilyBoxes.isInert_ofSimplicesHom hθ (finProdFinEquiv.symm j).2
  have key := fun i ↦ SegalGamma.smashMap_eq_some_iff
    (p := (h.right, (SegalGamma.ofSimplices n).obj (op c.index)))
    (q := (h.right, (SegalGamma.ofSimplices n).obj (op index)))
    (𝟙 h.right, (SegalGamma.ofSimplices n).map θ.op) i j
  refine ⟨finProdFinEquiv ((finProdFinEquiv.symm j).1, e), (key _).2 ?_, fun i hi ↦ ?_⟩
  · simp only [Equiv.symm_apply_apply]
    exact ⟨rfl, he⟩
  · obtain ⟨h₁, h₂⟩ := (key i).1 hi
    rw [← huniq _ h₂, ← (Option.some.inj h₁ : _ = (finProdFinEquiv.symm j).1)]
    exact (Equiv.apply_symm_apply _ _).symm

/-- The pieces cover those of the part of the boxes under an inert map of indices. -/
theorem covers_pieces_inertPart (c : FamilyBoxes k b.family.intervals) {index : MultiSimplex n}
    {θ : index ⟶ c.index} (hθ : MultiSimplex.IsInert θ) (h : Under m) :
    Covers ((FamilyBoxes.pieces b).map
      ((c.toInertPart hθ, 𝟙 h) : (c, h) ⟶ (c.inertPart hθ, h))) := by
  intro j p ⟨hbox, hγ⟩
  let e : Fin (∏ i, (c.index i).len) := finPiFinEquiv fun i ↦
    FamilyBoxes.inertEdge hθ i (finPiFinEquiv.symm (finProdFinEquiv.symm j).2 i)
  refine ⟨finProdFinEquiv ((finProdFinEquiv.symm j).1, e), ?_, p, ⟨fun i ↦ ?_, ?_⟩, ?_⟩
  · refine (SegalGamma.smashMap_eq_some_iff
      (p := (h.right, (SegalGamma.ofSimplices n).obj (op c.index)))
      (q := (h.right, (SegalGamma.ofSimplices n).obj (op index)))
      (𝟙 h.right, (SegalGamma.ofSimplices n).map θ.op) _ j).2 ?_
    simp only [Equiv.symm_apply_apply]
    exact ⟨rfl, (SegalGamma.ofSimplicesHom_eq_some_iff θ _ _).2 fun i ↦
      (FamilyBoxes.covers_inert_iff hθ i _ _).2 (congrFun (Equiv.symm_apply_apply _ _) i)⟩
  · erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hbox i
  · erw [Equiv.symm_apply_apply]
    exact hγ
  · show (p.1, TopologicalSimplex.map (𝟙 c.base) p.2) = p
    rw [TopologicalSimplex.map_id]
    rfl

/-- A section over discs and families which inverts the inert maps of tuples over an identity of
simplices that cover their targets gives values on pieces inverting inert maps. -/
theorem invertsInert_ofSection
    (hinert : ∀ {T T' : FamilyTuple n} (φ : T ⟶ T') (h : T.simplex = T'.simplex),
      φ.simplexMap = eqToHom h → SegalGamma.IsInert φ.map → Covers φ → InvertsTupleMap H φ) :
    InvertsInert (ofSection H) := fun b c _ _ hθ ↦
  (isEquivalenceEdge_ofSection_iff H b (Prod.mkHom (c.toInertPart hθ) (𝟙 _))).2
    (hinert _ rfl rfl (isInert_pieces_inertPart b c hθ _) (covers_pieces_inertPart b c hθ _))

end Bordism.PieceValues

end Canon
