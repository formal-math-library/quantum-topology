import Canon.AlgebraicTopology.Quasicategory.JoinSlice.Sanity
import Canon.AlgebraicTopology.Quasicategory.Operad.Basic.Sanity
import Canon.AlgebraicTopology.Quasicategory.Operad.TensK

/-!
# Maps out of the left cone of a simplicial set

A map from the left cone `Δ⁰ ⋆ Y` to `X` is its value at the cone point together with, for each
`n`-simplex of `Y`, an `(n + 1)`-simplex of `X` that starts there, naturally.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite
open AugmentedSimplexCategory (equivAugmentedSimplicialObject inclusion inl inr)

namespace AdditionalLemmas.LeftCone

open SSet SSet.JoinSliceSanity

/-- A simplicial set with a point added in degree `-1`, as a presheaf on `Δ₊`. -/
abbrev aug (X : SSet.{u}) : AugmentedSimplexCategoryᵒᵖ ⥤ Type u :=
  equivAugmentedSimplicialObject.inverse.obj ((SimplicialObject.trivAugmentation _).obj X)

/-- A map of simplicial sets, as a map of presheaves on `Δ₊`. -/
abbrev augMap {X Y : SSet.{u}} (f : X ⟶ Y) : aug X ⟶ aug Y :=
  equivAugmentedSimplicialObject.inverse.map ((SimplicialObject.trivAugmentation _).map f)

variable {X X' Y Y' : SSet.{u}}

/-- The simplices of `X` that a map `Δ⁰ ⋆ Y ⟶ X` gives on the simplices of `Y`. -/
abbrev family (g : join.obj (Δ[0], Y) ⟶ X) :
    aug Y ⟶ ((curriedTensor AugmentedSimplexCategory).obj (.of ⦋0⦌)).op ⋙ aug X :=
  sliceHomEquiv ⦋0⦌ Y X g

theorem family_injective {g g' : join.obj (Δ[0], Y) ⟶ X} (h : family g = family g') : g = g' :=
  (sliceHomEquiv ⦋0⦌ Y X).injective h

/-- The family of a composite with a map out of `X`. -/
theorem family_comp (g : join.obj (Δ[0], Y) ⟶ X) (f : X ⟶ X') (b : AugmentedSimplexCategoryᵒᵖ)
    (y : (aug Y).obj b) :
    (family (g ≫ f)).app b y = (augMap f).app (op (WithInitial.of ⦋0⦌ ⊗ b.unop))
      ((family g).app b y) := by
  rcases b with ⟨b | _⟩
  · rfl
  · rfl

/-- The family of a composite with the map that `k : Y' ⟶ Y` induces. -/
theorem family_joinRight (k : Y' ⟶ Y) (g : join.obj (Δ[0], Y) ⟶ X)
    (b : AugmentedSimplexCategoryᵒᵖ) (y : (aug Y').obj b) :
    (family (joinRight Δ[0] k ≫ g)).app b y = (family g).app b ((augMap k).app b y) := by
  let φ := (externalProductBifunctor _ _ (Type u)).map
    ((augMap (𝟙 Δ[0]), augMap k) : (aug Δ[0], aug Y') ⟶ (aug Δ[0], aug Y))
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((tensor AugmentedSimplexCategoryᵒᵖ).lanUnit.naturality φ) (op (WithInitial.of ⦋0⦌), b))
      (extPair (idPt ⦋0⦌) y)
  have hp : φ.app (op (WithInitial.of ⦋0⦌), b) (extPair (idPt ⦋0⦌) y) =
      extPair (idPt ⦋0⦌) ((augMap k).app b y) := by
    refine Prod.ext ?_ rfl
    change (augMap (𝟙 Δ[0])).app _ (idPt ⦋0⦌) = idPt ⦋0⦌
    have e : augMap (𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ := by
      simp only [augMap, CategoryTheory.Functor.map_id]
    rw [e]
    rfl
  change (dropHomEquiv _ X (SimplicialObject.Augmented.drop.map
      (equivAugmentedSimplicialObject.functor.map ((tensor AugmentedSimplexCategoryᵒᵖ).lan.map φ)) ≫
        g)).app (op (WithInitial.of ⦋0⦌ ⊗ b.unop))
      (Augmented.presheafJoinι (aug Δ[0]) (aug Y') (op (.of ⦋0⦌)) b (extPair (idPt ⦋0⦌) y)) =
    (dropHomEquiv _ X g).app (op (WithInitial.of ⦋0⦌ ⊗ b.unop))
      (Augmented.presheafJoinι (aug Δ[0]) (aug Y) (op (.of ⦋0⦌)) b
        (extPair (idPt ⦋0⦌) ((augMap k).app b y)))
  refine Eq.trans (congrArg (fun q ↦ q.app (op (WithInitial.of ⦋0⦌ ⊗ b.unop))
    (Augmented.presheafJoinι (aug Δ[0]) (aug Y') (op (.of ⦋0⦌)) b (extPair (idPt ⦋0⦌) y)))
      (dropHomEquiv_comp ((tensor AugmentedSimplexCategoryᵒᵖ).lan.map φ) g)) ?_
  exact congrArg (fun z ↦ (dropHomEquiv _ X g).app (op (WithInitial.of ⦋0⦌ ⊗ b.unop)) z)
    (h1.symm.trans (congrArg (Augmented.presheafJoinι _ _ _ _) hp))

/-- The face of a simplex of `X` that keeps its first vertex and restricts the others along `h`. -/
abbrev coneFace {n : SimplexCategory} (G : (aug X).obj (op (WithInitial.of ⦋0⦌ ⊗ WithInitial.of n)))
    {b : AugmentedSimplexCategory} (h : b ⟶ .of n) : (aug X).obj (op (WithInitial.of ⦋0⦌ ⊗ b)) :=
  (aug X).map (WithInitial.of ⦋0⦌ ◁ h).op G

theorem coneFace_comp {n : SimplexCategory}
    (G : (aug X).obj (op (WithInitial.of ⦋0⦌ ⊗ WithInitial.of n))) {b b' : AugmentedSimplexCategory}
    (θ : b' ⟶ b) (h : b ⟶ .of n) :
    (aug X).map (WithInitial.of ⦋0⦌ ◁ θ).op (coneFace G h) = coneFace G (θ ≫ h) := by
  rw [coneFace, coneFace, ← Functor.map_comp_apply, ← op_comp, ← MonoidalCategory.whiskerLeft_comp]

/-- The map `Δ⁰ ⋆ Δⁿ ⟶ X` that an `(n + 1)`-simplex of `X` gives. -/
def ofSimplex {n : SimplexCategory}
    (G : (aug X).obj (op (WithInitial.of ⦋0⦌ ⊗ WithInitial.of n))) :
    join.obj (Δ[0], stdSimplex.obj n) ⟶ X :=
  (sliceHomEquiv ⦋0⦌ (stdSimplex.obj n) X).symm
    { app b := ↾fun k => coneFace G (toHom n b k)
      naturality b b' θ := by
        ext k
        change coneFace G (toHom n b' ((aug _).map θ k)) =
          (aug X).map (WithInitial.of ⦋0⦌ ◁ θ.unop).op (coneFace G (toHom n b k))
        rw [coneFace_comp]
        exact congrArg (coneFace G) (toHom_map n θ k) }

theorem family_ofSimplex {n : SimplexCategory}
    (G : (aug X).obj (op (WithInitial.of ⦋0⦌ ⊗ WithInitial.of n)))
    (b : AugmentedSimplexCategoryᵒᵖ) (k : (aug (stdSimplex.obj n)).obj b) :
    (family (ofSimplex G)).app b k = coneFace G (toHom n b k) := by
  rw [family, ofSimplex, Equiv.apply_symm_apply]
  rfl

/-- Every map out of `Δ⁰ ⋆ Δⁿ` is given by a simplex. -/
theorem eq_ofSimplex {n : SimplexCategory} (g : join.obj (Δ[0], stdSimplex.obj n) ⟶ X) :
    g = ofSimplex ((family g).app (op (.of n)) (idPt n)) := by
  refine family_injective (NatTrans.ext (funext fun b => ConcreteCategory.hom_ext _ _ fun k => ?_))
  have h := NatTrans.naturality_apply (family g) (toHom n b k).op (idPt n)
  rw [map_toHom_idPt] at h
  exact h.trans (family_ofSimplex _ b k).symm

/-- The map `h : b ⟶ [2]` of `Δ₊` takes the value `i`. -/
def Meets (i : Fin 3) (b : AugmentedSimplexCategory) (h : b ⟶ .of ⦋2⦌) : Prop :=
  match b, h with
  | .of m, h => ∃ j, (show m ⟶ ⦋2⦌ from h).toOrderHom j = i
  | .star, _ => False

theorem Meets.of_comp {i : Fin 3} {b b' : AugmentedSimplexCategory} {θ : b' ⟶ b}
    {h : b ⟶ .of ⦋2⦌} (H : Meets i b' (θ ≫ h)) : Meets i b h := by
  rcases b' with b' | _
  · rcases b with b | _
    · obtain ⟨j, hj⟩ := H
      exact ⟨_, hj⟩
    · exact (show PEmpty from θ).elim
  · exact H.elim

/-- The vertex `i` of `[2]`, as a map of `Δ₊`. -/
abbrev vertex (i : Fin 3) : (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) ⟶ WithInitial.of ⦋2⦌ :=
  SimplexCategory.const ⦋0⦌ ⦋2⦌ i

/-- Two simplices that agree on the edges from the first vertex to `0` and to `2` agree on each face
that is part of the face `{0, 2}` and does not contain both ends. -/
theorem coneFace_eq_of_not_meets {G₁ G₂ : (aug X).obj (op (WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋2⦌))}
    (h0 : coneFace G₁ (vertex 0) = coneFace G₂ (vertex 0))
    (h2 : coneFace G₁ (vertex 2) = coneFace G₂ (vertex 2)) {b : AugmentedSimplexCategory}
    (h : b ⟶ .of ⦋2⦌) (H1 : ¬ Meets 1 b h) (H : ¬ (Meets 0 b h ∧ Meets 2 b h)) :
    coneFace G₁ h = coneFace G₂ h := by
  have through (i : Fin 3) (hi : coneFace G₁ (vertex i) = coneFace G₂ (vertex i))
      (θ : b ⟶ WithInitial.of ⦋0⦌) (e : h = θ ≫ vertex i) : coneFace G₁ h = coneFace G₂ h := by
    rw [e, ← coneFace_comp, ← coneFace_comp, hi]
  rcases b with m | _
  · have key : (∀ i, (show m ⟶ ⦋2⦌ from h).toOrderHom i = 0) ∨
        ∀ i, (show m ⟶ ⦋2⦌ from h).toOrderHom i = 2 := by
      by_contra hc
      push Not at hc
      obtain ⟨⟨i, hi⟩, j, hj⟩ := hc
      have a (k : Fin 3) (hk : k ≠ 1) : k = 0 ∨ k = 2 := by
        revert hk; fin_cases k <;> simp
      exact H ⟨⟨j, (a _ fun hk => H1 ⟨j, hk⟩).resolve_right hj⟩,
        ⟨i, (a _ fun hk => H1 ⟨i, hk⟩).resolve_left hi⟩⟩
    rcases key with key | key
    · exact through 0 h0 (SimplexCategory.const m ⦋0⦌ 0) (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext key)))
    · exact through 2 h2 (SimplexCategory.const m ⦋0⦌ 0) (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext key)))
  · exact through 0 h0 (WithInitial.starInitial.to _) (WithInitial.starInitial.hom_ext _ _)

/-- A simplex of the boundary of `Δ²`, as a map of `Δ₊`. -/
abbrev boundaryHom (b : AugmentedSimplexCategoryᵒᵖ) (k : (aug (∂Δ[2] : SSet.{u})).obj b) :
    b.unop ⟶ .of ⦋2⦌ :=
  toHom ⦋2⦌ b ((augMap ∂Δ[2].ι).app b k)

theorem boundaryHom_map {b b' : AugmentedSimplexCategoryᵒᵖ} (θ : b ⟶ b')
    (k : (aug (∂Δ[2] : SSet.{u})).obj b) :
    boundaryHom b' ((aug _).map θ k) = θ.unop ≫ boundaryHom b k := by
  rw [boundaryHom, NatTrans.naturality_apply, toHom_map]

/-- A simplex of the boundary of `Δ²` misses one of the three vertices. -/
theorem not_meets_one {b : AugmentedSimplexCategoryᵒᵖ} {k : (aug (∂Δ[2] : SSet.{u})).obj b}
    (h : Meets 0 b.unop (boundaryHom b k) ∧ Meets 2 b.unop (boundaryHom b k)) :
    ¬ Meets 1 b.unop (boundaryHom b k) := by
  rcases b with ⟨m | _⟩
  · obtain ⟨⟨i, hi⟩, j, hj⟩ := h
    rintro ⟨l, hl⟩
    refine k.2 fun x => ?_
    fin_cases x
    exacts [⟨i, hi⟩, ⟨l, hl⟩, ⟨j, hj⟩]
  · exact h.1.elim

open scoped Classical in
/-- Two `3`-simplices `G₁`, `G₂` of `X` that agree on the edges from the first vertex to `0` and to
`2` give a map on the left cone of the boundary of `Δ²`: the face `{0, 2}` comes from `G₂`, the other
two from `G₁`. -/
def glue (G₁ G₂ : (aug X).obj (op (WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋2⦌)))
    (h0 : coneFace G₁ (vertex 0) = coneFace G₂ (vertex 0))
    (h2 : coneFace G₁ (vertex 2) = coneFace G₂ (vertex 2)) :
    join.obj (Δ[0], (∂Δ[2] : SSet.{u})) ⟶ X :=
  (sliceHomEquiv ⦋0⦌ (∂Δ[2] : SSet.{u}) X).symm
    { app b := ↾fun k => if Meets 0 b.unop (boundaryHom b k) ∧ Meets 2 b.unop (boundaryHom b k) then
        coneFace G₂ (boundaryHom b k) else coneFace G₁ (boundaryHom b k)
      naturality b b' θ := by
        ext k
        change (if _ then coneFace G₂ (boundaryHom b' ((aug _).map θ k)) else
          coneFace G₁ (boundaryHom b' ((aug _).map θ k))) =
            (aug X).map (WithInitial.of ⦋0⦌ ◁ θ.unop).op (if _ then _ else _)
        have e := boundaryHom_map θ k
        split_ifs with a c c
        · rw [coneFace_comp, e]
        · exact absurd ⟨Meets.of_comp (e ▸ a.1), Meets.of_comp (e ▸ a.2)⟩ c
        · rw [coneFace_comp, ← e]
          refine coneFace_eq_of_not_meets h0 h2 _ (fun H => not_meets_one c ?_) a
          rw [e] at H
          exact H.of_comp
        · rw [coneFace_comp, e] }

theorem family_glue {G₁ G₂ : (aug X).obj (op (WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋2⦌))}
    (h0 : coneFace G₁ (vertex 0) = coneFace G₂ (vertex 0))
    (h2 : coneFace G₁ (vertex 2) = coneFace G₂ (vertex 2)) (b : AugmentedSimplexCategoryᵒᵖ)
    (k : (aug (∂Δ[2] : SSet.{u})).obj b) :
    ((Meets 0 b.unop (boundaryHom b k) ∧ Meets 2 b.unop (boundaryHom b k)) →
        (family (glue G₁ G₂ h0 h2)).app b k = coneFace G₂ (boundaryHom b k)) ∧
      (¬ (Meets 0 b.unop (boundaryHom b k) ∧ Meets 2 b.unop (boundaryHom b k)) →
        (family (glue G₁ G₂ h0 h2)).app b k = coneFace G₁ (boundaryHom b k)) := by
  classical
  have e : (family (glue G₁ G₂ h0 h2)).app b k =
      if Meets 0 b.unop (boundaryHom b k) ∧ Meets 2 b.unop (boundaryHom b k) then
        coneFace G₂ (boundaryHom b k) else coneFace G₁ (boundaryHom b k) := by
    rw [family, glue, Equiv.apply_symm_apply]
    rfl
  exact ⟨fun h => e.trans (if_pos h), fun h => e.trans (if_neg h)⟩

/-- The family of a map out of `Δ⁰ ⋆ Δⁿ` consists of the faces of one simplex. -/
theorem family_eq_coneFace {n : SimplexCategory} (g : join.obj (Δ[0], stdSimplex.obj n) ⟶ X)
    (b : AugmentedSimplexCategoryᵒᵖ) (k : (aug (stdSimplex.obj n)).obj b) :
    (family g).app b k = coneFace ((family g).app (op (.of n)) (idPt n)) (toHom n b k) := by
  have h := NatTrans.naturality_apply (family g) (toHom n b k).op (idPt n)
  rw [map_toHom_idPt] at h
  exact h

/-- The face of `Δ²` opposite to `i`, as a simplex of the boundary. -/
def boundaryFace (i : Fin 3) : (∂Δ[2] : SSet.{u}) _⦋1⦌ :=
  ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ i), fun h => by
    obtain ⟨j, hj⟩ := h i
    exact Fin.succAbove_ne i j hj⟩

theorem whiskerLeft_δ (i : Fin 3) :
    ((WithInitial.of ⦋0⦌ ◁ (show WithInitial.of ⦋1⦌ ⟶ WithInitial.of ⦋2⦌ from
      SimplexCategory.δ i) : WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋1⦌ ⟶ _) : ⦋2⦌ ⟶ ⦋3⦌) =
      SimplexCategory.δ i.succ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
  fin_cases i <;> fin_cases j <;> rfl

/-- If a map on the left cone of `Δ²` extends the glued one, its `3`-simplex has the faces of `G₁`
but for the one over the edge `{0, 2}`, which is that of `G₂`. -/
theorem faces_of_extends {G₁ G₂ : X _⦋3⦌} {h0 : coneFace (X := X) (n := ⦋2⦌) G₁ (vertex 0) =
      coneFace (X := X) (n := ⦋2⦌) G₂ (vertex 0)}
    {h2 : coneFace (X := X) (n := ⦋2⦌) G₁ (vertex 2) = coneFace (X := X) (n := ⦋2⦌) G₂ (vertex 2)}
    {F : join.obj (Δ[0], Δ[2]) ⟶ X}
    (hF : joinRight Δ[0] ∂Δ[2].ι ≫ F = glue G₁ G₂ h0 h2) :
    ∃ Φ : X _⦋3⦌, X.δ 1 Φ = X.δ 1 G₁ ∧ X.δ 3 Φ = X.δ 3 G₁ ∧ X.δ 2 Φ = X.δ 2 G₂ := by
  refine ⟨(family F).app (op (.of ⦋2⦌)) (idPt ⦋2⦌), ?_⟩
  have key (i : Fin 3) : X.δ i.succ ((family F).app (op (.of ⦋2⦌)) (idPt ⦋2⦌)) =
      (family (glue G₁ G₂ h0 h2)).app (op (.of ⦋1⦌)) (boundaryFace i) := by
    rw [← hF]
    refine Eq.trans ?_ ((family_joinRight ∂Δ[2].ι F (op (.of ⦋1⦌)) (boundaryFace i)).trans
      (family_eq_coneFace F _ _)).symm
    exact congrArg (fun w => X.map w.op _) (whiskerLeft_δ i).symm
  have g1 (i : Fin 3) (hi : ¬ (Meets 0 (.of ⦋1⦌) (SimplexCategory.δ i) ∧
      Meets 2 (.of ⦋1⦌) (SimplexCategory.δ i))) :
      (family (glue G₁ G₂ h0 h2)).app (op (.of ⦋1⦌)) (boundaryFace i) = X.δ i.succ G₁ :=
    ((family_glue h0 h2 _ _).2 hi).trans (congrArg (fun w => X.map w.op _) (whiskerLeft_δ i))
  have g2 (i : Fin 3) (hi : Meets 0 (.of ⦋1⦌) (SimplexCategory.δ i) ∧
      Meets 2 (.of ⦋1⦌) (SimplexCategory.δ i)) :
      (family (glue G₁ G₂ h0 h2)).app (op (.of ⦋1⦌)) (boundaryFace i) = X.δ i.succ G₂ :=
    ((family_glue h0 h2 _ _).1 hi).trans (congrArg (fun w => X.map w.op _) (whiskerLeft_δ i))
  refine ⟨(key 0).trans (g1 0 fun h => ?_), (key 2).trans (g1 2 fun h => ?_),
    (key 1).trans (g2 1 ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩)⟩
  · obtain ⟨j, hj⟩ := h.1
    exact Fin.succAbove_ne 0 j hj
  · obtain ⟨j, hj⟩ := h.2
    exact Fin.succAbove_ne 2 j hj

/-- The edge that a diagram on `(Δ⁰)▷` is. -/
abbrev edgeOf (g : rightCone Δ[0] ⟶ X) : X _⦋1⦌ :=
  (family g).app (op (.of ⦋0⦌)) (idPt ⦋0⦌)

theorem edgeOf_injective {g g' : rightCone Δ[0] ⟶ X} (h : edgeOf g = edgeOf g') : g = g' :=
  (eq_ofSimplex g).trans ((congrArg ofSimplex h).trans (eq_ofSimplex g').symm)

theorem edgeOf_comp (g : rightCone Δ[0] ⟶ X) (f : X ⟶ X') :
    edgeOf (g ≫ f) = f.app _ (edgeOf g) :=
  family_comp g f _ _

theorem edgeOf_const (x : X _⦋0⦌) : edgeOf (const x) = X.σ 0 x := by
  refine congrArg (fun w : (⦋1⦌ ⟶ ⦋0⦌) => X.map w.op x) (Subsingleton.elim _ _)

/-- The edge of an isomorphism `(Δ⁰)▷ ≅ Δ¹` is the identity of `[1]`: there is only one
isomorphism. -/
theorem edgeOf_iso (φ : rightCone (Δ[0] : SSet.{u}) ≅ Δ[1]) :
    edgeOf φ.hom = stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
  rcases OperadBasicSanity.hom_one_one (stdSimplex.objEquiv (edgeOf φ.hom)) with h | ⟨k, h⟩
  · exact (Equiv.eq_symm_apply _).2 h
  · exfalso
    have e : φ.hom = const (stdSimplex.objEquiv.symm k) := edgeOf_injective (by
      rw [edgeOf_const]
      exact stdSimplex.objEquiv.injective h)
    have e' : 𝟙 (Δ[1] : SSet.{u}) = const (stdSimplex.objEquiv.symm k) := by
      rw [← φ.inv_hom_id, e, comp_const]
    have (i : Fin 2) : (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌) =
        stdSimplex.objEquiv.symm k := by
      have := congrArg (fun g : Δ[1] ⟶ Δ[1] => g.app _ (stdSimplex.obj₀Equiv.symm i)) e'
      exact this.trans (const_app_zero _ _)
    exact absurd (stdSimplex.obj₀Equiv.symm.injective ((this 0).trans (this 1).symm)) (by decide)

theorem rightConePoint_eq_joinInr (K : SSet.{u}) :
    rightConePoint.app K = (joinInr Δ[0]).app K := by
  ext m y
  exact Functor.map_id_apply (Augmented.presheafJoin.obj (aug K, aug Δ[0])) (op (.of m.unop))
    (Augmented.presheafJoinι (aug K) (aug Δ[0]) (op .star) (op (.of m.unop)) (extPair termPt y))

theorem yonedaEquiv_rightConePoint_comp (g : rightCone Δ[0] ⟶ X) :
    yonedaEquiv (rightConePoint.app Δ[0] ≫ g) = X.δ 0 (edgeOf g) := by
  have h := joinInr_comp_app ⦋0⦌ g ⦋0⦌ (idPt ⦋0⦌)
  rw [rightConePoint_eq_joinInr]
  exact h.trans (congrArg (fun w : (⦋0⦌ ⟶ ⦋1⦌) => X.map w.op (edgeOf g)) inr_zero)

theorem augMap_coneFace (f : X ⟶ X') {n : SimplexCategory}
    (G : (aug X).obj (op (WithInitial.of ⦋0⦌ ⊗ WithInitial.of n))) {b : AugmentedSimplexCategory}
    (h : b ⟶ .of n) :
    (augMap f).app _ (coneFace G h) = coneFace ((augMap f).app _ G) h :=
  NatTrans.naturality_apply (augMap f) _ G

/-- A vertex of a face of `Δ²`. -/
theorem vertex_comp_δ (j : Fin 3) (i : Fin 2) :
    (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ (Δ[1] : SSet.{u})) ≫
      SSet.stdSimplex.δ j = SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (j.succAbove i)) := by
  rw [SSet.yonedaEquiv_symm_comp]
  exact congrArg _ (stdSimplex.obj₀Equiv.injective rfl)

/-- The edges from the first vertex of a degenerate `3`-simplex. -/
theorem coneFace_σ (s : X _⦋2⦌) (i j : Fin 3) (h : i = 0 ∧ j = 2 ∨ i ≠ 0 ∧ j = 1) :
    coneFace (X := X) (n := ⦋2⦌) (X.σ 2 s) (vertex i) = X.δ j s := by
  have e : (show ⦋1⦌ ⟶ ⦋3⦌ from (WithInitial.of ⦋0⦌ ◁ vertex i :
      WithInitial.of ⦋0⦌ ⊗ WithInitial.of ⦋0⦌ ⟶ _)) ≫ SimplexCategory.σ 2 = SimplexCategory.δ j := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_))
    fin_cases i <;> fin_cases j <;>
      first | (exact absurd h (by decide)) | (fin_cases k <;> rfl)
  exact (Functor.map_comp_apply X _ _ s).symm.trans (congrArg (fun w => X.map w.op s) e)

variable {C O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O)

/-- The active part of `C`, as a simplicial set. -/
abbrev activePart : SSet.{u} := activeSubcategory (q ≫ pO)

/-- The map that `q` induces on active parts. -/
def activeMap : activePart pO q ⟶ activeSubcategory pO :=
  Subcomplex.lift ((activeSubcategory (q ≫ pO)).ι ≫ q) (by
    rintro m _ ⟨s, rfl⟩
    rw [OperadBasicSanity.mem_activeSubcategory_iff]
    intro g
    have h := (OperadBasicSanity.mem_activeSubcategory_iff _ _).1 s.2 g
    change FinPointed.IsActive (pO.app _ (O.map g.op (q.app _ s.1))).down.hom
    rw [← NatTrans.naturality_apply]
    exact h)

variable {pO q}

/-- Two factorisations of an edge through a weak operadic colimit diagram on `(Δ⁰)▷` are homotopic,
if they have the same image. -/
theorem exists_homotopy {p : rightCone Δ[0] ⟶ activePart pO q}
    (hp : IsWeakOperadicColimit pO q p) {s₁ s₂ : (activePart pO q) _⦋2⦌}
    (h₁ : (activePart pO q).δ 2 s₁ = edgeOf p) (h₂ : (activePart pO q).δ 2 s₂ = edgeOf p)
    (h : (activePart pO q).δ 1 s₁ = (activePart pO q).δ 1 s₂)
    (hq : q.app _ s₁.1 = q.app _ s₂.1)
    (h1 : pO.app _ (q.app _ (C.δ 0 (C.δ 1 s₁.1))) = finStarVertex 1) :
    ∃ Φ : (activePart pO q) _⦋3⦌, (activePart pO q).δ 3 Φ = s₁ ∧ (activePart pO q).δ 2 Φ = s₂ ∧
        (activePart pO q).δ 1 Φ = (activePart pO q).σ 1 ((activePart pO q).δ 1 s₁) := by
  have h0 : coneFace (X := activePart pO q) (n := ⦋2⦌) ((activePart pO q).σ 2 s₁) (vertex 0) =
      coneFace (X := activePart pO q) (n := ⦋2⦌) ((activePart pO q).σ 2 s₂) (vertex 0) := by
    rw [coneFace_σ s₁ 0 2 (by decide), coneFace_σ s₂ 0 2 (by decide)]
    exact h₁.trans h₂.symm
  have h2 : coneFace (X := activePart pO q) (n := ⦋2⦌) ((activePart pO q).σ 2 s₁) (vertex 2) =
      coneFace (X := activePart pO q) (n := ⦋2⦌) ((activePart pO q).σ 2 s₂) (vertex 2) := by
    rw [coneFace_σ s₁ 2 1 (by decide), coneFace_σ s₂ 2 1 (by decide)]
    exact h
  have v (i : Fin 3) (x : Δ[0] ⟶ (∂Δ[2] : SSet.{u}))
      (hx : x ≫ ∂Δ[2].ι = SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm i)) :
      edgeOf (joinRight Δ[0] x ≫ glue _ _ h0 h2) =
        coneFace (X := activePart pO q) (n := ⦋2⦌) ((activePart pO q).σ 2 s₁) (vertex i) := by
    have hk : boundaryHom (op (.of ⦋0⦌)) (x.app _ (idPt ⦋0⦌)) = vertex i := by
      have := congrArg (fun g : Δ[0] ⟶ Δ[2] => stdSimplex.objEquiv (g.app _ (idPt ⦋0⦌))) hx
      exact this.trans (SimplexCategory.Hom.ext_zero_left _ _ rfl)
    refine (family_joinRight x _ _ _).trans (((family_glue h0 h2 _ _).2 fun hm => ?_).trans
      (congrArg _ hk))
    obtain ⟨⟨j, hj⟩, k, hk⟩ := hm
    rw [Subsingleton.elim (α := Fin 1) j k, hk] at hj
    exact absurd hj (by decide)
  have H1 (i : Fin 2) : stdSimplex.isTerminalObj₀.from Δ[0] ≫ rightConePoint.app Δ[0] ≫
      joinRight Δ[0] (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm i) ≫ boundary.ι 0) ≫
        glue _ _ h0 h2 ≫ Subcomplex.ι _ ≫ q ≫ pO = SSet.yonedaEquiv.symm (finStarVertex 1) := by
    refine (Equiv.eq_symm_apply _).2 ?_
    rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from Δ[0]) (𝟙 _),
      Category.id_comp]
    refine (yonedaEquiv_rightConePoint_comp _).trans ?_
    have e := v i.succ (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm i) ≫ boundary.ι 0) (by
      rw [Category.assoc, boundary.ι_ι]
      exact vertex_comp_δ 0 i)
    have e' := (edgeOf_comp (joinRight Δ[0] (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm i) ≫
      boundary.ι 0) ≫ glue _ _ h0 h2) (Subcomplex.ι _ ≫ q ≫ pO)).trans (congrArg _ (e.trans
        (coneFace_σ s₁ i.succ 1 (by simp))))
    refine (congrArg _ e').trans ((δ_naturality_apply _ 0 _).symm.trans h1)
  have H2 : joinRight Δ[0] (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 0) ≫
      boundary.ι (Fin.last _)) ≫ glue _ _ h0 h2 = p := by
    refine edgeOf_injective ((v 0 _ ?_).trans ((coneFace_σ s₁ 0 2 (by decide)).trans h₁))
    rw [Category.assoc, boundary.ι_ι]
    exact vertex_comp_δ 2 0
  have H3 : joinRight Δ[0] ∂Δ[2].ι ≫ ofSimplex (X := activeSubcategory pO) (n := ⦋2⦌)
      ((activeMap pO q).app _ ((activePart pO q).σ 2 s₁)) ≫ Subcomplex.ι _ =
        glue _ _ h0 h2 ≫ Subcomplex.ι _ ≫ q := by
    refine family_injective (NatTrans.ext (funext fun b => ConcreteCategory.hom_ext _ _ fun k => ?_))
    refine (family_joinRight _ _ b k).trans ((family_comp _ _ b _).trans ?_)
    refine Eq.trans ?_ (family_comp _ _ b k).symm
    refine (congrArg _ (family_ofSimplex _ b _)).trans ((augMap_coneFace _ _ _).trans ?_)
    have hg := family_glue h0 h2 b k
    have hσ : q.app _ (C.σ 2 s₁.1) = q.app _ (C.σ 2 s₂.1) := by
      rw [σ_naturality_apply, σ_naturality_apply, hq]
    have key (G : (activePart pO q) _⦋3⦌) (hG : q.app _ G.1 = q.app _ (C.σ 2 s₁.1))
        (e : (family (glue _ _ h0 h2)).app b k =
          coneFace (X := activePart pO q) (n := ⦋2⦌) G (boundaryHom b k)) :
        coneFace (X := O) (n := ⦋2⦌) (q.app _ (C.σ 2 s₁.1)) (boundaryHom b k) =
          (augMap ((activeSubcategory (q ≫ pO)).ι ≫ q)).app (op (WithInitial.of ⦋0⦌ ⊗ b.unop))
            ((family (glue _ _ h0 h2)).app b k) := by
      refine Eq.symm ((congrArg _ e).trans ((augMap_coneFace ((activeSubcategory (q ≫ pO)).ι ≫ q)
        _ _).trans ?_))
      exact congrArg (fun G => coneFace (X := O) (n := ⦋2⦌) G (boundaryHom b k)) hG
    by_cases hm : Meets 0 b.unop (boundaryHom b k) ∧ Meets 2 b.unop (boundaryHom b k)
    · exact key _ hσ.symm (hg.1 hm)
    · exact key _ rfl (hg.2 hm)
  obtain ⟨F, hF, -⟩ := hp 1 _ _ H1 H2 H3
  obtain ⟨Φ, e1, e3, e2⟩ := faces_of_extends hF
  exact ⟨Φ, e3.trans (δ_comp_σ_succ_apply 2 s₁), e2.trans (δ_comp_σ_self_apply 2 s₂),
    e1.trans (δ_comp_σ_of_le_apply (i := 1) (j := 1) (by decide) s₁)⟩

/-- The first vertex of a simplex of `X`. -/
abbrev first {m : SimplexCategory} (s : X.obj (op m)) : X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ m 0).op s

/-- The first vertex of a simplex that belongs to a map out of the left cone is the cone point. -/
abbrev apex {b : AugmentedSimplexCategory}
    (s : (aug X).obj (op (WithInitial.of ⦋0⦌ ⊗ b))) : X _⦋0⦌ :=
  (aug X).map (WithInitial.of ⦋0⦌ ◁ WithInitial.starInitial.to b).op s

theorem apex_coneFace {n : SimplexCategory}
    (G : (aug X).obj (op (WithInitial.of ⦋0⦌ ⊗ WithInitial.of n))) {b : AugmentedSimplexCategory}
    (h : b ⟶ .of n) : apex (coneFace G h) = apex G := by
  refine (coneFace_comp G _ h).trans ?_
  rw [WithInitial.starInitial.hom_ext (WithInitial.starInitial.to b ≫ h)
    (WithInitial.starInitial.to _)]

theorem apex_eq_first {n : SimplexCategory}
    (G : (aug X).obj (op (WithInitial.of ⦋0⦌ ⊗ WithInitial.of n))) :
    apex G = first (X := X) (m := AugmentedSimplexCategory.tensorObjOf ⦋0⦌ n) G := by
  refine congrArg (fun w : (⦋0⦌ ⟶ AugmentedSimplexCategory.tensorObjOf ⦋0⦌ n) => X.map w.op G) ?_
  have h : (AugmentedSimplexCategory.inl (.of ⦋0⦌) (.of n) :
      ⦋0⦌ ⟶ AugmentedSimplexCategory.tensorObjOf ⦋0⦌ n) =
        SimplexCategory.const _ _ 0 :=
    SimplexCategory.Hom.ext_zero_left _ _ (Fin.ext ((congrArg Fin.val
      (AugmentedSimplexCategory.inl'_eval ⦋0⦌ n 0)).trans (by simp)))
  exact (Category.id_comp _).symm.trans h

theorem apex_star (s : (aug X).obj (op (WithInitial.of ⦋0⦌ ⊗ WithInitial.star))) : apex s = s := by
  have h : (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) ◁
      WithInitial.starInitial.to WithInitial.star = 𝟙 _ := by
    rw [WithInitial.starInitial.hom_ext (WithInitial.starInitial.to _) (𝟙 _),
      MonoidalCategory.whiskerLeft_id]
  rw [apex, h, op_id, Functor.map_id_apply]

/-- All the simplices that a map out of the left cone gives start at the cone point. -/
theorem apex_family {Y : SSet.{u}} (g : join.obj (Δ[0], Y) ⟶ X) (b : AugmentedSimplexCategoryᵒᵖ)
    (y : (aug Y).obj b) : apex ((family g).app b y) = (family g).app (op .star) termPt :=
  (NatTrans.naturality_apply (family g) (WithInitial.starInitial.to b.unop).op y).symm.trans
    (congrArg _ (Subsingleton.elim (α := ⊤_ (Type u)) _ _))

/-- If each simplex of `O` lifts to `C` in exactly one way for each lift of its first vertex, then
every diagram on `(Δ⁰)▷` is a weak operadic colimit diagram. -/
theorem isWeakOperadicColimit_of_unique_lift
    (hL : ∀ (m : SimplexCategory) (G : O.obj (op m)) (x : C _⦋0⦌), q.app _ x = first G →
      ∃ s : C.obj (op m), first s = x ∧ q.app _ s = G)
    (hU : ∀ (m : SimplexCategory) (s t : C.obj (op m)), q.app _ s = q.app _ t →
      first s = first t → s = t)
    (p : rightCone Δ[0] ⟶ activePart pO q) : IsWeakOperadicColimit pO q p := by
  intro n a g _ _ hag
  let G := (family (g ≫ Subcomplex.ι _)).app (op (.of ⦋n + 1⦌)) (idPt _)
  let x : C _⦋0⦌ := (family (a ≫ Subcomplex.ι _)).app (op .star) termPt
  have hag' (b : AugmentedSimplexCategoryᵒᵖ) (k : (aug (∂Δ[n + 1] : SSet.{u})).obj b) :
      (augMap q).app _ ((family (a ≫ Subcomplex.ι _)).app b k) =
        coneFace G (toHom _ b ((augMap ∂Δ[n + 1].ι).app b k)) := by
    refine (family_comp (a ≫ Subcomplex.ι _) q b k).symm.trans ?_
    rw [Category.assoc, ← hag]
    exact (family_joinRight _ _ b k).trans (family_eq_coneFace _ b _)
  have hx : q.app _ x = first (X := O) (m := AugmentedSimplexCategory.tensorObjOf ⦋0⦌ ⦋n + 1⦌) G :=
    (hag' (op .star) termPt).trans (apex_eq_first G)
  obtain ⟨s, hs, hq⟩ := hL _ G x hx
  have hact : s ∈ (activeSubcategory (q ≫ pO)).obj
      (op (AugmentedSimplexCategory.tensorObjOf ⦋0⦌ ⦋n + 1⦌)) := by
    refine (OperadBasicSanity.mem_activeSubcategory_iff _ _).2 fun h => ?_
    change FinPointed.IsActive (pO.app _ (q.app _ (C.map h.op s))).down.hom
    rw [NatTrans.naturality_apply, hq]
    exact (OperadBasicSanity.mem_activeSubcategory_iff _ _).1
      ((family g).app (op (.of ⦋n + 1⦌)) (idPt _)).2 h
  let F : join.obj (Δ[0], Δ[n + 1]) ⟶ activePart pO q :=
    ofSimplex (X := activePart pO q) (n := ⦋n + 1⦌) ⟨s, hact⟩
  have hF (b : AugmentedSimplexCategoryᵒᵖ) (k : (aug (Δ[n + 1] : SSet.{u})).obj b) :
      (family (F ≫ Subcomplex.ι _)).app b k =
        coneFace (X := C) (n := ⦋n + 1⦌) s (toHom _ b k) :=
    (family_comp F _ b k).trans ((congrArg _ (family_ofSimplex _ b k)).trans
      (augMap_coneFace (activeSubcategory (q ≫ pO)).ι _ _))
  have hs' (b : AugmentedSimplexCategoryᵒᵖ) (h : b.unop ⟶ .of ⦋n + 1⦌) :
      (augMap q).app _ (coneFace (X := C) (n := ⦋n + 1⦌) s h) = coneFace G h :=
    (augMap_coneFace q (n := ⦋n + 1⦌) s h).trans
      (congrArg (fun z => coneFace (X := O) (n := ⦋n + 1⦌) z h) hq)
  refine ⟨F, ?_, ?_⟩
  · rw [← cancel_mono (activeSubcategory (q ≫ pO)).ι, Category.assoc]
    refine family_injective (NatTrans.ext (funext fun b => ConcreteCategory.hom_ext _ _ fun k => ?_))
    refine (family_joinRight _ _ b k).trans ((hF b _).trans ?_)
    have e1 := (hs' b _).trans (hag' b k).symm
    have e2 := (apex_coneFace (X := C) (n := ⦋n + 1⦌) s (toHom _ b ((augMap ∂Δ[n + 1].ι).app b k))).trans
      ((apex_eq_first (X := C) s).trans (hs.trans (apex_family (a ≫ Subcomplex.ι _) b k).symm))
    rcases b with ⟨m | _⟩
    · exact hU _ _ _ e1 ((apex_eq_first _).symm.trans (e2.trans (apex_eq_first _)))
    · exact (apex_star _).symm.trans (e2.trans (apex_star _))
  · refine family_injective (NatTrans.ext (funext fun b => ConcreteCategory.hom_ext _ _ fun k => ?_))
    refine (family_comp (F ≫ Subcomplex.ι _) q b k).trans ((congrArg _ (hF b k)).trans ?_)
    exact (hs' b _).trans (family_eq_coneFace (g ≫ Subcomplex.ι _) b k).symm

end AdditionalLemmas.LeftCone

end
