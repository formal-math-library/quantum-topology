/-
The morphism of the tetrahedral graph cut open at an edge.
-/
import Canon.RelativeModular.Spherical.ModifiedSixJ
import Canon.Lemmas.Pivotal.TetrahedralRows
import Canon.Lemmas.TensorCat.VertexRotation
import Canon.Lemmas.TensorCat.Ambidexterity.TetrahedralComposite

/-!
# The tetrahedral graph cut open

The two ends of an edge of a labelled tetrahedron are two-sided duals of each other, with the
turning points of the drawings as evaluations and coevaluations, compatible with the pivotal
structure. For these pairings the cyclic map at a vertex is `Pivotal.rotateFirst` and the
tetrahedral graph cut open is the composite of its four bent vertices
(`CategoryTheory.PivotalCategoryB.TetrahedralLabelling.cutEnd_tetrahedralGraph`).
-/

open CategoryTheory MonoidalCategory StringDiagram

universe v u

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

attribute [local instance] leftDualPairing

/-- The end `e'` as a dual of the opposite end `e` of one strand, with the turning points of the
drawings. -/
@[instance_reducible]
def endPairing : ∀ {e e' : C × Bool}, e' = (e.1, !e.2) →
    ExactPairing (signedEnd id e) (signedEnd id e')
  | (x, true), _, rfl => (HasRightDual.exact : ExactPairing x (xᘁ : C))
  | (x, false), _, rfl => leftDualPairing x

/-- The two ends of a strand are compatible with the pivotal structure. -/
theorem endPairing_compatible {e e' : C × Bool} (h : e' = (e.1, !e.2)) (h' : e = (e'.1, !e'.2)) :
    letI := endPairing h
    letI := endPairing h'
    Pivotal.MatesAgree (signedEnd id e) (signedEnd id e') (signedEnd id e)
      ((signedEnd id e)ᘁ : C) (𝟙 (signedEnd id e)) := by
  obtain ⟨x, _ | _⟩ := e <;> subst h
  · exact (matesAgree_id_rightDual x :)
  · exact (CenterInduction.matesAgree_id x (xᘁ : C) :)

/-- A highest point of a strand among other strands denotes the evaluation of its ends. -/
theorem denote_map_capLayer {e e' : C × Bool} (h : e' = (e.1, !e.2)) (h' : e = (e'.1, !e'.2))
    (p q a b : List (C × Bool))
    (ha : p ++ ([(e.1, e.2), (e.1, !e.2)] ++ q) = a) (hb : p ++ ([] ++ q) = b)
    (ha' : endRow id p ++ ([signedEnd id e, signedEnd id e'] ++ endRow id q) = endRow id a)
    (hb' : endRow id p ++ ([] ++ endRow id q) = endRow id b) :
    (denote (graphCoupons C)).map
        (drawingLayer (graphCoupons C) p (.inr (.inl (e.1, e.2, true))) q a b ha hb) =
      eqToHom (congrArg rowObj ha'.symm) ≫
        Pivotal.rowLayer (endRow id p) (endRow id q) (a := [signedEnd id e, signedEnd id e'])
          (b := []) (@ExactPairing.evaluation _ _ _ (signedEnd id e') (signedEnd id e)
            (endPairing h')) ≫
        eqToHom (congrArg rowObj hb') := by
  obtain ⟨x, _ | _⟩ := e <;> subst h <;> exact value_map_toPath _ _

/-- A vertex among other strands denotes its vector. -/
theorem denote_map_vertexAmong (p q c a b : List (C × Bool))
    (φ : 𝟙_ C ⟶ rowObj (endRow id c)) (ha : p ++ ([] ++ q) = a) (hb : p ++ (c ++ q) = b)
    (ha' : endRow id p ++ ([] ++ endRow id q) = endRow id a)
    (hb' : endRow id p ++ (endRow id c ++ endRow id q) = endRow id b) :
    (denote (graphCoupons C)).map
        (drawingLayer (graphCoupons C) p (.inl ⟨c, φ⟩) q a b ha hb) =
      eqToHom (congrArg rowObj ha'.symm) ≫
        Pivotal.rowLayer (endRow id p) (endRow id q) (a := []) (b := endRow id c) φ ≫
        eqToHom (congrArg rowObj hb') :=
  value_map_toPath _ _

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem bend_aux {A A' B D : C} (u : 𝟙_ C ⟶ A' ⊗ A) (v : A' ⊗ A ⟶ 𝟙_ C)
    (φ : 𝟙_ C ⟶ A ⊗ (B ⊗ D)) (i₁ : A' ⊗ A ≅ A' ⊗ A) (i₂ : A ≅ 𝟙_ C ⊗ A)
    (i₃ : A ⊗ (B ⊗ (D ⊗ A)) ≅ (A ⊗ (B ⊗ D)) ⊗ A)
    (i₄ : A' ⊗ (A ⊗ (B ⊗ (D ⊗ A))) ≅ A' ⊗ (A ⊗ (B ⊗ (D ⊗ A))))
    (i₅ : A' ⊗ (A ⊗ (B ⊗ (D ⊗ A))) ≅ (A' ⊗ A) ⊗ (B ⊗ (D ⊗ A)))
    (i₆ : B ⊗ (D ⊗ A) ≅ 𝟙_ C ⊗ (B ⊗ (D ⊗ A))) (h₁ : i₁.hom = 𝟙 _) (h₂ : i₂.hom = (λ_ A).inv)
    (h₃ : i₃ = whiskerLeftIso A (whiskerLeftIso B (Iso.refl _) ≪≫ (α_ B D A).symm) ≪≫
      (α_ A (B ⊗ D) A).symm)
    (h₄ : i₄ = Iso.refl _) (h₅ : i₅.hom = (α_ A' A (B ⊗ (D ⊗ A))).inv)
    (h₆ : i₆ = (λ_ (B ⊗ (D ⊗ A))).symm) :
    u ≫ (i₁.hom ≫ A' ◁ (i₂.hom ≫ φ ▷ A ≫ i₃.inv) ≫ i₄.inv) ≫ i₅.hom ≫
        v ▷ (B ⊗ (D ⊗ A)) ≫ i₆.inv =
      u ≫ ((ρ_ A').inv ≫ A' ◁ φ ≫ (α_ A' A (B ⊗ D)).inv ≫ v ▷ (B ⊗ D) ≫
        (λ_ (B ⊗ D)).hom) ▷ A ≫ (α_ B D A).hom := by
  rw [h₁, h₂, h₅, h₃, h₄, h₆]
  simp only [Iso.refl_inv, Iso.symm_inv, Iso.trans_inv, whiskerLeftIso_inv]
  monoidal

/-- A vertex with its first edge carried round denotes the rotated vector. -/
theorem denote_map_bendVertex_triple {e e' a c : C × Bool} (h : e' = (e.1, !e.2))
    (h' : e = (e'.1, !e'.2)) (φ : 𝟙_ C ⟶ rowObj (endRow id [e, a, c])) :
    (denote (graphCoupons C)).map (bendVertex (graphCoupons C) e.1 e.2 [a, c] φ) =
      (letI := endPairing h
       letI := endPairing h'
       Pivotal.rotateFirst (A := signedEnd id e) (B := signedEnd id a) (D := signedEnd id c)
        (signedEnd id e') φ) := by
  obtain ⟨x, b⟩ := e
  subst h
  change (denote (graphCoupons C)).map (cupLeft (graphCoupons C) x b ≫
    (leftStrands [(x, !b)]).map
      ((rightStrands [(x, b)]).map (vertexLayer (graphCoupons C) [(x, b), a, c] φ)) ≫
      (rightStrands [a, c, (x, b)]).map (capLeft (graphCoupons C) x b)) = _
  erw [Functor.map_comp, Functor.map_comp, denote_map_leftStrands, denote_map_rightStrands,
    denote_map_rightStrands, denote_map_vertexLayer]
  cases b
  · erw [(denote_map_turn_false (K := graphCoupons C) x).2.2.1,
      (denote_map_turn_false (K := graphCoupons C) x).2.1]
    exact bend_aux _ _ φ _ _ _ _ _ _ (Category.id_comp _)
      ((Category.id_comp _).trans rfl) (Iso.ext (Category.id_comp _))
      (Iso.ext (Category.id_comp _))
      ((Category.id_comp _).trans (show _ ◁ 𝟙 _ ≫ (α_ _ _ _).inv = _ by simp; rfl))
      (Iso.ext (Category.id_comp _))
  · erw [denote_map_cupLeft_true, denote_map_capLeft_true]
    exact bend_aux _ _ φ _ _ _ _ _ _ (Category.id_comp _)
      ((Category.id_comp _).trans rfl) (Iso.ext (Category.id_comp _))
      (Iso.ext (Category.id_comp _))
      ((Category.id_comp _).trans (show _ ◁ 𝟙 _ ≫ (α_ _ _ _).inv = _ by simp; rfl))
      (Iso.ext (Category.id_comp _))

namespace TetrahedralLabelling

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalCategory C] [Category.{v} C] in
/-- Two given vertices are distinct. -/
theorem vertex_ne {a b : Fin 4} (h : decide (a ≠ b) = true) : a ≠ b :=
  of_decide_eq_true h

variable (L : TetrahedralLabelling C)

/-- The object at the end in the vertex `a` of the edge between `a` and `b`. -/
abbrev edgeObj (a b : Fin 4) (h : a ≠ b) : C :=
  signedEnd id (L.edgeEnd a b h)

/-- The two ends of an edge as duals. -/
@[instance_reducible]
def edgePairing (a b : Fin 4) (h : a ≠ b) :
    ExactPairing (L.edgeObj a b h) (L.edgeObj b a h.symm) :=
  endPairing (L.edgeEnd_symm a b h)

attribute [local instance] edgePairing

/-- The pairing of the two ends of an edge is compatible with the pivotal structure. -/
theorem edgePairing_compatible (a b : Fin 4) (h : a ≠ b) :
    Pivotal.MatesAgree (L.edgeObj a b h) (L.edgeObj b a h.symm) (L.edgeObj a b h)
      ((L.edgeObj a b h)ᘁ : C) (𝟙 (L.edgeObj a b h)) :=
  endPairing_compatible _ (L.edgeEnd_symm b a h.symm)

/-- The endomorphism of the edge from `2` to `0` made by four bent vertices. -/
def tetraEnd (φ₂ : L.multiplicitySpace (frame 2)) (φ₁ : L.multiplicitySpace (frame 1))
    (φ₀ : L.multiplicitySpace (frame 0)) (φ₃ : L.multiplicitySpace (frame 3)) :
    L.edgeObj 2 0 (vertex_ne rfl) ⟶ L.edgeObj 2 0 (vertex_ne rfl) :=
  tetraComp (i := L.edgeObj 1 2 (vertex_ne rfl)) (j := L.edgeObj 1 3 (vertex_ne rfl))
    (k := L.edgeObj 0 1 (vertex_ne rfl)) (l := L.edgeObj 0 3 (vertex_ne rfl))
    (n := L.edgeObj 3 2 (vertex_ne rfl))
    (Pivotal.splitLast (D := L.edgeObj 0 2 (vertex_ne rfl)) (L.edgeObj 2 0 (vertex_ne rfl)) φ₀)
    (Pivotal.splitLast (D := L.edgeObj 1 0 (vertex_ne rfl)) (L.edgeObj 0 1 (vertex_ne rfl)) φ₁)
    ((tensorLeftHomEquiv (L.edgeObj 0 3 (vertex_ne rfl)) (L.edgeObj 3 1 (vertex_ne rfl))
        (L.edgeObj 1 3 (vertex_ne rfl)) (L.edgeObj 3 2 (vertex_ne rfl))).symm
      (Pivotal.splitFirst (A := L.edgeObj 3 0 (vertex_ne rfl)) (L.edgeObj 0 3 (vertex_ne rfl)) φ₃))
    ((tensorRightHomEquiv (L.edgeObj 1 2 (vertex_ne rfl)) (L.edgeObj 3 2 (vertex_ne rfl))
        (L.edgeObj 2 3 (vertex_ne rfl)) (L.edgeObj 2 0 (vertex_ne rfl))).symm
      (Pivotal.splitLast (D := L.edgeObj 2 1 (vertex_ne rfl)) (L.edgeObj 1 2 (vertex_ne rfl)) φ₂))

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
private theorem map_comp_nine {D : Type*} [Category D] (F : D ⥤ C)
    {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ : D} {f₁ : X₀ ⟶ X₁} {f₂ : X₁ ⟶ X₂} {f₃ : X₂ ⟶ X₃}
    {f₄ : X₃ ⟶ X₄} {f₅ : X₄ ⟶ X₅} {f₆ : X₅ ⟶ X₆} {f₇ : X₆ ⟶ X₇} {f₈ : X₇ ⟶ X₈} {f₉ : X₈ ⟶ X₉}
    {g₁ : F.obj X₀ ⟶ F.obj X₁} {g₂ : F.obj X₁ ⟶ F.obj X₂} {g₃ : F.obj X₂ ⟶ F.obj X₃}
    {g₄ : F.obj X₃ ⟶ F.obj X₄} {g₅ : F.obj X₄ ⟶ F.obj X₅} {g₆ : F.obj X₅ ⟶ F.obj X₆}
    {g₇ : F.obj X₆ ⟶ F.obj X₇} {g₈ : F.obj X₇ ⟶ F.obj X₈} {g₉ : F.obj X₈ ⟶ F.obj X₉}
    (h₁ : F.map f₁ = 𝟙 _ ≫ g₁ ≫ 𝟙 _) (h₂ : F.map f₂ = 𝟙 _ ≫ g₂ ≫ 𝟙 _)
    (h₃ : F.map f₃ = 𝟙 _ ≫ g₃ ≫ 𝟙 _) (h₄ : F.map f₄ = 𝟙 _ ≫ g₄ ≫ 𝟙 _)
    (h₅ : F.map f₅ = 𝟙 _ ≫ g₅ ≫ 𝟙 _) (h₆ : F.map f₆ = 𝟙 _ ≫ g₆ ≫ 𝟙 _)
    (h₇ : F.map f₇ = 𝟙 _ ≫ g₇ ≫ 𝟙 _) (h₈ : F.map f₈ = 𝟙 _ ≫ g₈ ≫ 𝟙 _)
    (h₉ : F.map f₉ = 𝟙 _ ≫ g₉ ≫ 𝟙 _) :
    F.map (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇ ≫ f₈ ≫ f₉) =
      g₁ ≫ g₂ ≫ g₃ ≫ g₄ ≫ g₅ ≫ g₆ ≫ g₇ ≫ g₈ ≫ g₉ := by
  simp [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉]

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem leftPartialTrace_unit {Y : C} (f : Y ⟶ Y) :
    Pivotal.leftPartialTrace (𝟙_ C) (𝟙_ C) ((λ_ Y).hom ≫ f ≫ (λ_ Y).inv) = f := by
  dsimp only [Pivotal.leftPartialTrace]
  change (λ_ Y).inv ≫ (ρ_ (𝟙_ C)).inv ▷ Y ≫ (α_ (𝟙_ C) (𝟙_ C) Y).hom ≫
    𝟙_ C ◁ ((λ_ Y).hom ≫ f ≫ (λ_ Y).inv) ≫ (α_ (𝟙_ C) (𝟙_ C) Y).inv ≫
      (ρ_ (𝟙_ C)).hom ▷ Y ≫ (λ_ Y).hom = f
  monoidal

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem rightPartialTrace_cap_comp {P N : C} [ExactPairing P N] [ExactPairing N P]
    (low : 𝟙_ C ⟶ P ⊗ N) :
    Pivotal.rightPartialTrace N P (ε_ N P ≫ low : P ⊗ N ⟶ P ⊗ N) =
      (λ_ P).inv ≫ low ▷ P ≫ (α_ P N P).hom ≫ P ◁ ε_ P N ≫ (ρ_ P).hom := by
  dsimp only [Pivotal.rightPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ (P ◁ η_ N P ⊗≫ ε_ N P ▷ P) ⊗≫ low ▷ P ⊗≫ P ◁ ε_ P N ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- The tetrahedral graph cut open is the composite of its four bent vertices. -/
theorem cutEnd_tetrahedralGraph (x : ∀ τ, L.multiplicitySpace τ) :
    (L.tetrahedralGraph x).cutEnd =
      L.tetraEnd (x (frame 2)) (x (frame 1)) (x (frame 0)) (x (frame 3)) := by
  have hlow : (denote (graphCoupons C)).map (L.tetrahedralGraph x).lower =
      Pivotal.rowLayer [] [] (a := []) (b := endRow id (L.ends (frame 2))) (x (frame 2)) ≫
      Pivotal.rowLayer (endRow id (L.ends (frame 2))) [] (a := [])
        (b := endRow id (L.ends (frame 1))) (x (frame 1)) ≫
      Pivotal.rowLayer (endRow id (L.ends (frame 2) ++ L.ends (frame 1))) [] (a := [])
        (b := endRow id (L.ends (frame 0))) (x (frame 0)) ≫
      Pivotal.rowLayer [L.edgeObj 2 0 (vertex_ne rfl), L.edgeObj 2 3 (vertex_ne rfl)]
        [L.edgeObj 1 3 (vertex_ne rfl), L.edgeObj 1 0 (vertex_ne rfl), L.edgeObj 0 1
            (vertex_ne rfl),
          L.edgeObj 0 3 (vertex_ne rfl), L.edgeObj 0 2 (vertex_ne rfl)]
        (a := [L.edgeObj 2 1 (vertex_ne rfl), L.edgeObj 1 2 (vertex_ne rfl)]) (b := [])
        (ε_ (L.edgeObj 1 2 (vertex_ne rfl)) (L.edgeObj 2 1 (vertex_ne rfl))) ≫
      Pivotal.rowLayer [L.edgeObj 2 0 (vertex_ne rfl), L.edgeObj 2 3 (vertex_ne rfl),
          L.edgeObj 1 3 (vertex_ne rfl)] [L.edgeObj 0 3 (vertex_ne rfl), L.edgeObj 0 2
              (vertex_ne rfl)]
        (a := [L.edgeObj 1 0 (vertex_ne rfl), L.edgeObj 0 1 (vertex_ne rfl)]) (b := [])
        (ε_ (L.edgeObj 0 1 (vertex_ne rfl)) (L.edgeObj 1 0 (vertex_ne rfl))) ≫
      Pivotal.rowLayer [L.edgeObj 2 0 (vertex_ne rfl), L.edgeObj 2 3 (vertex_ne rfl),
          L.edgeObj 1 3 (vertex_ne rfl), L.edgeObj 0 3 (vertex_ne rfl)] [L.edgeObj 0 2
              (vertex_ne rfl)]
        (a := []) (b := endRow id (L.ends (frame 3))) (x (frame 3)) ≫
      Pivotal.rowLayer [L.edgeObj 2 0 (vertex_ne rfl), L.edgeObj 2 3 (vertex_ne rfl),
          L.edgeObj 1 3 (vertex_ne rfl)]
        [L.edgeObj 3 1 (vertex_ne rfl), L.edgeObj 3 2 (vertex_ne rfl), L.edgeObj 0 2
            (vertex_ne rfl)]
        (a := [L.edgeObj 0 3 (vertex_ne rfl), L.edgeObj 3 0 (vertex_ne rfl)]) (b := [])
        (ε_ (L.edgeObj 3 0 (vertex_ne rfl)) (L.edgeObj 0 3 (vertex_ne rfl))) ≫
      Pivotal.rowLayer [L.edgeObj 2 0 (vertex_ne rfl), L.edgeObj 2 3 (vertex_ne rfl)]
        [L.edgeObj 3 2 (vertex_ne rfl), L.edgeObj 0 2 (vertex_ne rfl)]
        (a := [L.edgeObj 1 3 (vertex_ne rfl), L.edgeObj 3 1 (vertex_ne rfl)]) (b := [])
        (ε_ (L.edgeObj 3 1 (vertex_ne rfl)) (L.edgeObj 1 3 (vertex_ne rfl))) ≫
      Pivotal.rowLayer [L.edgeObj 2 0 (vertex_ne rfl)] [L.edgeObj 0 2 (vertex_ne rfl)]
        (a := [L.edgeObj 2 3 (vertex_ne rfl), L.edgeObj 3 2 (vertex_ne rfl)]) (b := [])
        (ε_ (L.edgeObj 3 2 (vertex_ne rfl)) (L.edgeObj 2 3 (vertex_ne rfl))) := by
    refine map_comp_nine (denote (graphCoupons C)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact denote_map_vertexAmong [] [] _ _ _ (x (frame 2)) rfl rfl rfl rfl
    · exact denote_map_vertexAmong (L.ends (frame 2)) [] _ _ _ (x (frame 1)) rfl rfl rfl rfl
    · exact denote_map_vertexAmong (L.ends (frame 2) ++ L.ends (frame 1)) [] _ _ _ (x (frame 0))
        rfl rfl rfl rfl
    · exact denote_map_capLayer (L.edgeEnd_symm 2 1 (vertex_ne rfl)) (L.edgeEnd_symm 1 2
          (vertex_ne rfl))
        _ _ _ _ _ _ rfl rfl
    · exact denote_map_capLayer (L.edgeEnd_symm 1 0 (vertex_ne rfl)) (L.edgeEnd_symm 0 1
          (vertex_ne rfl))
        _ _ _ _ _ _ rfl rfl
    · exact denote_map_vertexAmong _ _ _ _ _ (x (frame 3)) rfl rfl rfl rfl
    · exact denote_map_capLayer (L.edgeEnd_symm 0 3 (vertex_ne rfl)) (L.edgeEnd_symm 3 0
          (vertex_ne rfl))
        _ _ _ _ _ _ rfl rfl
    · exact denote_map_capLayer (L.edgeEnd_symm 1 3 (vertex_ne rfl)) (L.edgeEnd_symm 3 1
          (vertex_ne rfl))
        _ _ _ _ _ _ rfl rfl
    · exact denote_map_capLayer (L.edgeEnd_symm 2 3 (vertex_ne rfl)) (L.edgeEnd_symm 3 2
          (vertex_ne rfl))
        _ _ _ _ _ _ rfl rfl
  have hup : (denote (graphCoupons C)).map (L.tetrahedralGraph x).upper =
      ε_ (L.edgeObj 0 2 (vertex_ne rfl)) (L.edgeObj 2 0 (vertex_ne rfl)) := by
    refine Eq.trans (b := 𝟙 _ ≫ Pivotal.rowLayer [] [] (a := [L.edgeObj 2 0 (vertex_ne rfl),
        L.edgeObj 0 2 (vertex_ne rfl)])
      (b := []) (ε_ (L.edgeObj 0 2 (vertex_ne rfl)) (L.edgeObj 2 0 (vertex_ne rfl))) ≫ 𝟙 _) ?_ ?_
    · exact denote_map_capLayer (L.edgeEnd_symm 2 0 (vertex_ne rfl)) (L.edgeEnd_symm 0 2
          (vertex_ne rfl))
        [] [] _ _ (by rw [L.edgeEnd_symm 2 0 (vertex_ne rfl)]; rfl) rfl rfl rfl
    refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
    simp only [Pivotal.rowLayer]
    dsimp only [rowAppend, rowObj, endRow, List.map_nil, List.nil_append, List.cons_append,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom,
      MonoidalCategory.whiskerLeftIso]
    monoidal
  have hRow : ∀ f : L.edgeObj 2 0 (vertex_ne rfl) ⊗ L.edgeObj 0 2 (vertex_ne rfl) ⟶
      L.edgeObj 2 0 (vertex_ne rfl) ⊗ L.edgeObj 0 2 (vertex_ne rfl),
      TensorCat.partialTraceMinus pivotalNatIso
        ((L.tetrahedralGraph x).rowIso.inv ≫ f ≫ (L.tetrahedralGraph x).rowIso.hom) = f := by
    intro f
    have hi : (L.tetrahedralGraph x).rowIso =
        (λ_ (L.edgeObj 2 0 (vertex_ne rfl) ⊗ L.edgeObj 0 2 (vertex_ne rfl))).symm :=
      Iso.ext (show 𝟙 _ ≫ (λ_ _).inv ≫ 𝟙_ C ◁ 𝟙 _ = (λ_ _).inv by simp)
    rw [hi, partialTraceMinus_eq_ptrLeft]
    refine (Pivotal.leftPartialTrace_eq_of_matesAgree (𝟙_ C) (𝟙_ C) _
      matesAgree_id_unit _).symm.trans (leftPartialTrace_unit f)
  dsimp only [MarkedDrawing.cutEnd]
  rw [hlow, hup]
  erw [hRow, partialTracePlus_eq_ptrRight]
  refine (Pivotal.rightPartialTrace_eq_of_matesAgree _ (L.edgeObj 2 0 (vertex_ne rfl)) _
    (L.edgePairing_compatible 0 2 (vertex_ne rfl)) _).symm.trans ?_
  refine (rightPartialTrace_cap_comp _).trans ?_
  exact Pivotal.tetrahedralRows_eq (P := L.edgeObj 2 0 (vertex_ne rfl)) (Q := L.edgeObj 2 3
      (vertex_ne rfl))
    (R := L.edgeObj 2 1 (vertex_ne rfl)) (I := L.edgeObj 1 2 (vertex_ne rfl)) (J := L.edgeObj 1 3
        (vertex_ne rfl))
    (K := L.edgeObj 1 0 (vertex_ne rfl)) (E := L.edgeObj 0 1 (vertex_ne rfl)) (L := L.edgeObj 0 3
        (vertex_ne rfl))
    (N := L.edgeObj 0 2 (vertex_ne rfl)) (U := L.edgeObj 3 0 (vertex_ne rfl)) (V := L.edgeObj 3 1
        (vertex_ne rfl))
    (W := L.edgeObj 3 2 (vertex_ne rfl)) (x (frame 2)) (x (frame 1)) (x (frame 0)) (x (frame 3))

/-- The cyclic map at a vertex carries the first leg round. -/
theorem cyclicMap_eq (τ : alternatingGroup (Fin 4)) (φ : L.multiplicitySpace τ) :
    L.cyclicMap τ φ =
      @Pivotal.rotateFirst C _ _
        (L.edgeObj (τ.1 0) (τ.1 1) (τ.1.injective.ne (vertex_ne rfl)))
        (L.edgeObj (τ.1 0) (τ.1 3) (τ.1.injective.ne (vertex_ne rfl)))
        (L.edgeObj (τ.1 0) (τ.1 2) (τ.1.injective.ne (vertex_ne rfl)))
        (L.edgeObj (τ.1 1) (τ.1 0) (τ.1.injective.ne (vertex_ne rfl))) _ _ φ :=
  denote_map_bendVertex_triple (L.edgeEnd_symm _ _ (τ.1.injective.ne (vertex_ne rfl)))
    (L.edgeEnd_symm _ _ (τ.1.injective.ne (vertex_ne rfl))) φ

end TetrahedralLabelling

end CategoryTheory.PivotalCategoryB
