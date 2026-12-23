import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Evaluation

/-!
# Existence of evaluations

A family of sections on correspondences over a diagram of operators has an evaluation on each space
whose points are points over the operations between the values of the diagram: the tuples of the
values of its simplices are the simplices of a nerve.

## Main definitions and results

* `SatakeTheory.PartValues.tuples`: the tuples of the levels of a chain.
* `SatakeTheory.PlacedPoints.valueTuples`: the tuples of the values of simplices.
* `SatakeTheory.PlacedPoints.nonempty_evaluation`
-/

noncomputable section

universe w u v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.Operators LanglandsSpectral LanglandsTheory.Sections
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory

namespace PartValues

variable {J : Type w} [Category.{0} J] {π : J ⥤ FinPtd.{w}} {n m : ℕ}
  {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}} (hP : IsOperatorCategory P)

section Point

variable {σ : ComposableArrows J 0} (A : PartValues π P σ)

include hP in
/-- The values of a chain of one object have a tuple. -/
theorem exists_isLevelTuple : ∃ (T : E) (p : ∀ b, T ⟶ A.functor.obj (position 0 b)),
    A.IsLevelTuple 0 p := by
  obtain ⟨T, p, hT, hp⟩ := hP.exists_tuple (fun b => A.functor.obj (position 0 b)) fun b =>
    (A.obj_eq _).trans (congrArg FinPtd.of (card_leaves_position 0 b))
  exact ⟨T, p, hT, hp⟩

/-- The tuple of the values of a chain of one object. -/
def tuple : E :=
  (A.exists_isLevelTuple hP).choose

/-- The projections of the tuple. -/
def tupleProj (b : Fin (π.obj (σ.obj 0)).card) : A.tuple hP ⟶ A.functor.obj (position 0 b) :=
  (A.exists_isLevelTuple hP).choose_spec.choose b

theorem isLevelTuple_tupleProj : A.IsLevelTuple 0 (A.tupleProj hP) :=
  (A.exists_isLevelTuple hP).choose_spec.choose_spec

end Point

variable {σ : ComposableArrows J n} {A : PartValues π P σ}

/-- The identity is an arrow between the tuples of a level. -/
theorem IsLevelTuple.isLevelMap_id {l : Fin (n + 1)} {T : E}
    {p : ∀ b : Fin (π.obj (σ.obj l)).card, T ⟶ A.functor.obj (position l b)}
    (hp : A.IsLevelTuple l p) : A.IsLevelMap (le_refl l) p p (𝟙 T) := by
  have hσ : σ.map (homOfLE (le_refl l)) = 𝟙 _ := σ.map_id _
  refine ⟨?_, fun b => ⟨p b, fun a hab => ?_, ?_⟩⟩
  · rw [hσ, π.map_id]
    exact IsHomLift.id hp.obj_eq
  · rw [hσ, positionMap_id] at hab
    obtain rfl : a = b := Option.some_injective _ hab
    exact (congrArg (p a ≫ ·) (A.functor.map_id _)).trans (Category.comp_id _)
  · exact (Category.id_comp _).trans
      ((congrArg (p b ≫ ·) (A.functor.map_id _)).trans (Category.comp_id _)).symm

/-- An object equal to a tuple is a tuple. -/
theorem IsLevelTuple.eqToHom_comp {l : Fin (n + 1)} {T T₀ : E}
    {p : ∀ b : Fin (π.obj (σ.obj l)).card, T ⟶ A.functor.obj (position l b)}
    (hp : A.IsLevelTuple l p) (e : T₀ = T) : A.IsLevelTuple l fun b => eqToHom e ≫ p b := by
  subst e
  simpa using hp

/-- An arrow between tuples gives one between objects equal to them. -/
theorem IsLevelMap.eqToHom_comp {l l' : Fin (n + 1)} {h : l ≤ l'} {T T' T₀ T₀' : E}
    {p : ∀ b : Fin (π.obj (σ.obj l)).card, T ⟶ A.functor.obj (position l b)}
    {p' : ∀ b : Fin (π.obj (σ.obj l')).card, T' ⟶ A.functor.obj (position l' b)} {f : T ⟶ T'}
    (hf : A.IsLevelMap h p p' f) (e : T₀ = T) (e' : T₀' = T')
    {p₀ : ∀ b : Fin (π.obj (σ.obj l)).card, T₀ ⟶ A.functor.obj (position l b)}
    {p₀' : ∀ b : Fin (π.obj (σ.obj l')).card, T₀' ⟶ A.functor.obj (position l' b)}
    (hp : ∀ b, p₀ b = eqToHom e ≫ p b) (hp' : ∀ b, p₀' b = eqToHom e' ≫ p' b) :
    A.IsLevelMap h p₀ p₀' (eqToHom e ≫ f ≫ eqToHom e'.symm) := by
  subst e e'
  obtain rfl : p₀ = p := funext fun b => (hp b).trans (Category.id_comp _)
  obtain rfl : p₀' = p' := funext fun b => (hp' b).trans (Category.id_comp _)
  simpa using hf

variable (A)

/-- A level as a chain of one object. -/
abbrev levelHom (l : Fin (n + 1)) : Fin (0 + 1) →o Fin (n + 1) := OrderHom.const _ l

/-- The projections of the tuple of a level. -/
abbrev levelProj (l : Fin (n + 1)) (b : Fin (π.obj (σ.obj l)).card) :
    (A.restrict (levelHom l)).tuple hP ⟶ A.functor.obj (position l b) :=
  (A.restrict (levelHom l)).tupleProj hP b

theorem isLevelTuple_levelProj (l : Fin (n + 1)) : A.IsLevelTuple l (A.levelProj hP l) :=
  ⟨((A.restrict (levelHom l)).isLevelTuple_tupleProj hP).obj_eq,
    ((A.restrict (levelHom l)).isLevelTuple_tupleProj hP).isOperatorTuple⟩

/-- Projections of equal values. -/
theorem levelProj_congr {A A' : PartValues π P σ} (h : A = A') (l : Fin (n + 1))
    (b : Fin (π.obj (σ.obj l)).card) : A.levelProj hP l b ≫ eqToHom (by rw [h]) =
      eqToHom (by rw [h]) ≫ A'.levelProj hP l b := by
  subst h
  simp

theorem existsUnique_levelMap {l l' : Fin (n + 1)} (h : l ≤ l') :
    ∃! f, A.IsLevelMap h (A.levelProj hP l) (A.levelProj hP l') f :=
  existsUnique_isLevelMap hP h (A.isLevelTuple_levelProj hP l) (A.isLevelTuple_levelProj hP l')

/-- **The tuples of the levels of a chain.** -/
def tuples : ComposableArrows E n where
  obj l := (A.restrict (levelHom l)).tuple hP
  map f := (A.existsUnique_levelMap hP (leOfHom f)).choose
  map_id l := (A.existsUnique_levelMap hP (le_refl l)).unique
    (A.existsUnique_levelMap hP (le_refl l)).choose_spec.1
      (A.isLevelTuple_levelProj hP l).isLevelMap_id
  map_comp f g := (A.existsUnique_levelMap hP (leOfHom (f ≫ g))).unique
    (A.existsUnique_levelMap hP (leOfHom (f ≫ g))).choose_spec.1
      ((A.existsUnique_levelMap hP (leOfHom f)).choose_spec.1.comp hP
        (A.isLevelTuple_levelProj hP _) (A.existsUnique_levelMap hP (leOfHom g)).choose_spec.1)

theorem isLevelMap_tuples {l l' : Fin (n + 1)} (f : l ⟶ l') :
    A.IsLevelMap (leOfHom f) (A.levelProj hP l) (A.levelProj hP l') ((A.tuples hP).map f) :=
  (A.existsUnique_levelMap hP (leOfHom f)).choose_spec.1

/-- The tuples of a restricted chain. -/
theorem tuples_restrict (τ : Fin (m + 1) →o Fin (n + 1)) :
    (A.restrict τ).tuples hP = (A.tuples hP).whiskerLeft τ.monotone.functor :=
  Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq <|
    have h := (A.restrict τ).isLevelMap_tuples hP f
    (A.existsUnique_levelMap hP (τ.monotone (leOfHom f))).unique ⟨h.isHomLift, h.exists_input⟩
      (A.isLevelMap_tuples hP (τ.monotone.functor.map f))

end PartValues

namespace PlacedPoints

variable {J O : Type w} [Category.{0} J] [Category.{0} O] {D : J ⥤ O} {π : O ⥤ FinPtd.{w}}
  {B E W K : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B}
  {n : ℕ}

section Simplices

variable (D ω β p) in
/-- The simplices of a family on correspondences over chains of values of a diagram. -/
def placedSimplices : (correspondenceFamily ω β p ⊗ nerve J).Subcomplex where
  obj _ := {t | t.1.1 = (t.2 : ComposableArrows J _) ⋙ D}
  map {_ _} θ _ h := congrArg (fun σ : ComposableArrows O _ =>
    σ.whiskerLeft θ.unop.toOrderHom.monotone.functor) h

/-- The simplex of a section over a chain of the diagram. -/
abbrev simplexOf (σ : ComposableArrows J n) {s : partPoints ω (σ ⋙ D) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (σ ⋙ D) s) :
    (placedSimplices D ω β p : SSet.{w}) _⦋n⦌ :=
  ⟨(⟨σ ⋙ D, s, hs⟩, σ), rfl⟩

/-- The vertex of an object over the diagram. -/
def vertex (x : PlacedSections D ω β p) : (placedSimplices D ω β p : SSet.{w}) _⦋0⦌ :=
  ⟨(x.obj.as.as, ComposableArrows.mk₀ x.place), ComposableArrows.ext₀ x.obj_eq⟩

theorem vertex_ofSection (σ : ComposableArrows J 0) {s : partPoints ω (σ ⋙ D) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (σ ⋙ D) s) : vertex (ofSection σ hs) = simplexOf σ hs :=
  Subtype.ext (Prod.ext rfl (ComposableArrows.ext₀ rfl))

/-- An edge over the diagram represents an arrow. -/
structure Represents {x y : PlacedSections D ω β p} (e : Edge (vertex x) (vertex y)) (φ : x ⟶ y) :
    Prop where
  hom_eq : HomotopyCategory.homMk
    (e.map ((placedSimplices D ω β p).ι ≫ fst _ _)).toTruncated = φ.hom
  place_eq : e.edge.1.2 = ComposableArrows.mk₁ φ.place

theorem represents_id (x : PlacedSections D ω β p) : Represents (Edge.id (vertex x)) (𝟙 x) where
  hom_eq := (congrArg (fun e => HomotopyCategory.homMk (Edge.toTruncated e))
    (Edge.map_id _ _)).trans (HomotopyCategory.homMk_id _)
  place_eq := ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable [Quasicategory (correspondenceFamily ω β p)] {x y z : PlacedSections D ω β p}

/-- Every arrow is represented by an edge. -/
theorem exists_represents (φ : x ⟶ y) : ∃ e : Edge (vertex x) (vertex y), Represents e φ := by
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := correspondenceFamily ω β p)
    (x := x.obj.as.as) (y := y.obj.as.as) φ.hom
  have h : e.edge.1 = ComposableArrows.mk₁ φ.place ⋙ D := by
    refine (mk₁_arrowBelow (correspondenceFamily.proj ω β p) e).symm.trans
      ((congrArg ComposableArrows.mk₁ ((indexFunctor_map _ e).symm.trans
        (congrArg (indexFunctor (correspondenceFamily.proj ω β p)).map he))).trans ?_)
    have := φ.isHomLift
    exact ComposableArrows.ext₁ x.obj_eq y.obj_eq (IsHomLift.fac'
      (indexFunctor (correspondenceFamily.proj ω β p)) (D.map φ.place) φ.hom)
  exact ⟨Edge.mk ⟨(e.edge, ComposableArrows.mk₁ φ.place), h⟩
    (Subtype.ext (Prod.ext e.src_eq (ComposableArrows.ext₀ rfl)))
    (Subtype.ext (Prod.ext e.tgt_eq (ComposableArrows.ext₀ rfl))), he, rfl⟩

/-- Edges that represent two arrows and their composite are the sides of a triangle. -/
theorem Represents.nonempty_compStruct {φ : x ⟶ y} {ψ : y ⟶ z} {e₁ : Edge (vertex x) (vertex y)}
    {e₂ : Edge (vertex y) (vertex z)} {e₃ : Edge (vertex x) (vertex z)} (h₁ : Represents e₁ φ)
    (h₂ : Represents e₂ ψ) (h₃ : Represents e₃ (φ ≫ ψ)) :
    Nonempty (Edge.CompStruct e₁ e₂ e₃) := by
  let r := (placedSimplices D ω β p).ι ≫ fst _ _
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff (e₁.map r) (e₂.map r) (e₃.map r)).2
    ((congrArg₂ (fun f g => f ≫ g) h₁.hom_eq h₂.hom_eq).trans h₃.hom_eq.symm)
  let τ := ComposableArrows.mk₂ φ.place ψ.place
  have τ₂ : (nerve J).δ 2 τ = e₁.edge.1.2 := (nerve.δ₂_mk₂_eq _ _).trans h₁.place_eq.symm
  have τ₀ : (nerve J).δ 0 τ = e₂.edge.1.2 := (nerve.δ₀_mk₂_eq _ _).trans h₂.place_eq.symm
  have τ₁ : (nerve J).δ 1 τ = e₃.edge.1.2 := (nerve.δ₁_mk₂_eq _ _).trans h₃.place_eq.symm
  let F (σ : ComposableArrows J 1) : ComposableArrows O 1 := σ ⋙ D
  have h : t.simplex.1 = τ ⋙ D := nerve_ext_two
    ((congrArg Sigma.fst t.d₂).trans (e₁.edge.2.trans (congrArg F τ₂).symm))
    ((congrArg Sigma.fst t.d₀).trans (e₂.edge.2.trans (congrArg F τ₀).symm))
  exact ⟨{ simplex := ⟨(t.simplex, τ), h⟩
           d₂ := Subtype.ext (Prod.ext t.d₂ τ₂)
           d₀ := Subtype.ext (Prod.ext t.d₀ τ₀)
           d₁ := Subtype.ext (Prod.ext t.d₁ τ₁) }⟩

end Simplices

variable (H : PlacedPoints D ω β a) [Quasicategory B] (hq : IsCoCartesianFamily p)

/-- The values of a simplex over a chain of values of the diagram. -/
def simplexValues {d : SimplexCategoryᵒᵖ} {σ : ComposableArrows J d.unop.len}
    (z : CorrespondenceSimplex ω β p d) (h : z.1 = σ ⋙ D) :
    PartValues (D ⋙ π) (sectionsIndex p a) σ :=
  match z, h with
  | ⟨_, s⟩, rfl => H.values hq s.2

theorem simplexValues_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    {σ : ComposableArrows J d.unop.len} (z : CorrespondenceSimplex ω β p d) (h : z.1 = σ ⋙ D)
    (h' : ((correspondenceFamily ω β p).map θ z).1 =
      σ.whiskerLeft θ.unop.toOrderHom.monotone.functor ⋙ D) :
    H.simplexValues hq ((correspondenceFamily ω β p).map θ z) h' =
      (H.simplexValues hq z h).restrict θ.unop.toOrderHom := by
  obtain ⟨_, s⟩ := z
  cases h
  exact H.values_restrict hq s.2 _

/-- **The tuples of the values of simplices.** -/
def valueTuples : (placedSimplices D ω β p : SSet.{w}) ⟶ nerve (SectionsHo p a) where
  app d := ↾fun t => (H.simplexValues hq t.1.1 t.2).tuples (isOperatorCategory_sectionsIndex hq a)
  naturality d d' θ := by
    ext t
    exact (congrArg (fun A => PartValues.tuples (isOperatorCategory_sectionsIndex hq a) A)
      (H.simplexValues_map hq θ t.1.1 t.2 _)).trans (PartValues.tuples_restrict _ _ _)

variable [Quasicategory (correspondenceFamily ω β p)]

/-- The functor that takes a section to the tuple of its values. -/
def evaluationFunctor : PlacedSections D ω β p ⥤ SectionsHo p a where
  obj x := nerveEquiv ((H.valueTuples hq).app _ (vertex x))
  map φ := arrowBelow (H.valueTuples hq) (exists_represents φ).choose
  map_id x := by
    obtain ⟨t⟩ := (exists_represents (𝟙 x)).choose_spec.nonempty_compStruct (represents_id x)
      ((Category.comp_id (𝟙 x)).symm ▸ represents_id x)
    exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) (arrowBelow_id _).symm).trans
      ((arrowBelow_comp t).trans (arrowBelow_id _)))
  map_comp φ ψ := by
    obtain ⟨t⟩ := (exists_represents φ).choose_spec.nonempty_compStruct
      (exists_represents ψ).choose_spec (exists_represents (φ ≫ ψ)).choose_spec
    exact (arrowBelow_comp t).symm

theorem evaluationFunctor_map {x y : PlacedSections D ω β p} {φ : x ⟶ y}
    {e : Edge (vertex x) (vertex y)} (h : Represents e φ) :
    (H.evaluationFunctor hq).map φ = arrowBelow (H.valueTuples hq) e := by
  obtain ⟨t⟩ := (exists_represents φ).choose_spec.nonempty_compStruct (represents_id y)
    ((Category.comp_id φ).symm ▸ h)
  exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) (arrowBelow_id _).symm).trans
    (arrowBelow_comp t))

theorem evaluationFunctor_obj (σ : ComposableArrows J 0) {s : partPoints ω (σ ⋙ D) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (σ ⋙ D) s) :
    (H.evaluationFunctor hq).obj (ofSection σ hs) = ((H.values hq hs).restrict
      (PartValues.levelHom 0)).tuple (isOperatorCategory_sectionsIndex hq a) :=
  congrArg (fun v => nerveEquiv ((H.valueTuples hq).app _ v)) (vertex_ofSection σ hs)

omit [Quasicategory B] [Quasicategory (correspondenceFamily ω β p)] in
/-- The arrow below an edge with a given image. -/
theorem arrowBelow_eq {C : Type w} [Category.{w} C] {X : SSet.{w}} (q : X ⟶ nerve C) {x y : X _⦋0⦌}
    (e : Edge x y) {F : ComposableArrows C 1} (h : q.app _ e.edge = F)
    (h₀ : nerveEquiv (q.app _ x) = F.obj 0) (h₁ : F.obj 1 = nerveEquiv (q.app _ y)) :
    arrowBelow q e = eqToHom h₀ ≫ F.map (homOfLE (Fin.zero_le 1)) ≫ eqToHom h₁ := by
  subst h
  rfl

variable (σ : ComposableArrows J 1) {s : partPoints ω (σ ⋙ D) ⟶ E}
  (hs : IsCorrespondenceSection ω β p (σ ⋙ D) s)

theorem evaluationFunctor_obj_face (i : Fin 2) : (H.evaluationFunctor hq).obj (ofSection
      (σ.whiskerLeft (edgeFace i).monotone.functor) (hs.restrict ω β p (edgeFace i))) =
    ((H.values hq hs).tuples (isOperatorCategory_sectionsIndex hq a)).obj (edgeFace i 0) :=
  (H.evaluationFunctor_obj hq (σ.whiskerLeft (edgeFace i).monotone.functor) _).trans
    (congrArg (fun A => (A.restrict (PartValues.levelHom 0)).tuple
      (isOperatorCategory_sectionsIndex hq a)) (H.values_restrict hq hs (edgeFace i)))

/-- The functor takes the arrow of a section to the one between the tuples of its values. -/
theorem evaluationFunctor_map_ofEdge : (H.evaluationFunctor hq).map (ofEdge σ hs) =
    eqToHom (H.evaluationFunctor_obj_face hq σ hs 1) ≫
      ((H.values hq hs).tuples (isOperatorCategory_sectionsIndex hq a)).map
        (homOfLE (Fin.zero_le 1)) ≫ eqToHom (H.evaluationFunctor_obj_face hq σ hs 0).symm := by
  have key (i : Fin 2) : (placedSimplices D ω β p : SSet.{w}).δ i (simplexOf σ hs) =
      vertex (ofSection (σ.whiskerLeft (edgeFace i).monotone.functor)
        (hs.restrict ω β p (edgeFace i))) :=
    (vertex_ofSection (σ.whiskerLeft (edgeFace i).monotone.functor)
      (hs.restrict ω β p (edgeFace i))).symm
  have he : Represents (Edge.mk (simplexOf σ hs) (key 1) (key 0)) (ofEdge σ hs) :=
    ⟨rfl, ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm⟩
  exact (evaluationFunctor_map H hq he).trans (arrowBelow_eq _ _ rfl _ _)

/-- **Evaluations exist.** -/
theorem nonempty_evaluation : Nonempty (H.Evaluation hq) := by
  have hP := isOperatorCategory_sectionsIndex hq a
  refine ⟨{ functor := H.evaluationFunctor hq
            proj := fun {σ} _ hs b => eqToHom (H.evaluationFunctor_obj hq σ hs) ≫
              (H.values hq hs).levelProj hP 0 b
            isLevelTuple := fun hs => ((H.values hq hs).isLevelTuple_levelProj hP 0).eqToHom_comp _
            isLevelMap := fun {σ} _ hs => ?_ }⟩
  rw [evaluationFunctor_map_ofEdge]
  refine ((H.values hq hs).isLevelMap_tuples hP (homOfLE (Fin.zero_le 1))).eqToHom_comp
    (H.evaluationFunctor_obj_face hq σ hs 1) (H.evaluationFunctor_obj_face hq σ hs 0)
      (fun b => ?_) fun b => ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (eqToHom _ ≫ ·) (PartValues.levelProj_congr hP
      (H.values_restrict hq hs (edgeFace 1)) 0 b)).trans (eqToHom_trans_assoc _ _ _))
  · exact (Category.assoc _ _ _).trans ((congrArg (eqToHom _ ≫ ·) (PartValues.levelProj_congr hP
      (H.values_restrict hq hs (edgeFace 0)) 0 b)).trans (eqToHom_trans_assoc _ _ _))

end PlacedPoints

end SatakeTheory
