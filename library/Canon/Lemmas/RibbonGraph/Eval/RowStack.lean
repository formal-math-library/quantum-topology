/-
Ribbon diagrams over the square are deformable to stacks whose middle parts are drawn by
expressions between rows, after Cooke, Excision of skein categories and factorisation homology,
Remark 1.7 and Definition 1.8.
-/
import Canon.Lemmas.FurtherNotions.RibbonIsotopy.Evaluation
import Canon.Lemmas.FurtherNotions.RibbonIsotopy.Stages
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value
import Canon.Lemmas.RibbonGraph.PointInduction
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn

/-!
# Stacks with a drawn middle part

The points of an object of the category of ribbon diagrams can be moved to the points of a row
and back. So every diagram can be deformed into a stack of three diagrams of which the first
moves the bottom to a row, the middle one is drawn by an expression in elementary graphs, and
the last moves a row to the top. The first and the last depend on the bottom and the top alone.

* `RibbonGraphB.Diagram.isDeformableTo_of_toHom_eq`: diagrams that are one morphism of the
  category can be deformed into each other.
* `RibbonGraphB.Boundary.exists_row`: the diagrams from an object to a row and back.
* `RibbonGraphB.Diagram.exists_rowStacks`: a linear relation between the evaluations of
  diagrams is one between the evaluations of the middle parts of such stacks.
-/

open CategoryTheory MonoidalCategory Set

universe w v u

noncomputable section

namespace RibbonGraphB

/-- A linear relation between morphisms `g i` holds between the morphisms `f i` with
`x ≫ f i ≫ y = a ≫ g i ≫ b`, for isomorphisms `x` and `y`. -/
theorem sum_smul_eq_zero_of_conj {k : Type w} [CommRing k] {V : Type u} [Category.{v} V]
    [Preadditive V] [Linear k V] {n : ℕ} (c : Fin n → k) {P Q R S T U : V} (x : P ≅ Q) (y : S ≅ R)
    {f : Fin n → (Q ⟶ R)} {a : P ⟶ T} {b : U ⟶ S} {g : Fin n → (T ⟶ U)}
    (h : ∀ i, x.hom ≫ f i ≫ y.inv = a ≫ g i ≫ b) (hg : ∑ i, c i • g i = 0) :
    ∑ i, c i • f i = 0 := by
  have e : ∀ i, f i = x.inv ≫ a ≫ g i ≫ b ≫ y.hom := fun i => by
    rw [← cancel_epi x.hom, ← cancel_mono y.inv, Category.assoc, h i]
    simp
  have e' : ∑ i, c i • f i = x.inv ≫ a ≫ (∑ i, c i • g i) ≫ b ≫ y.hom := by
    simp only [e, Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp]
  rw [e', hg]
  simp

section Row

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Diagrams that give the same morphism of the category of ribbon diagrams can be deformed into
each other. -/
theorem Diagram.isDeformableTo_of_toHom_eq {A B : Boundary C} {D D' : Diagram A B}
    (h : D.toHom ℤ = D'.toHom ℤ) : D.IsDeformableTo D' := by
  have h' : Relation.EqvGen Diagram.Isomorphic D D' :=
    Quot.eqvGen_exact (Finsupp.single_left_injective one_ne_zero h)
  clear h
  induction h' with
  | rel _ _ h => exact FurtherNotions.RibbonIsotopy.isDeformableTo_of_isomorphic h
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

open RibbonCat

/-- **The points of an object move to a row and back.** There are two diagrams, from a given
object to the boundary of a row of signed colours and back, whose stacks are the identities. -/
theorem Boundary.exists_row (A : Boundary C) :
    ∃ (X : FreeMonoidalCategory (C × Bool)) (L : Diagram A (RibbonDiagramB.boundary X))
      (L' : Diagram (RibbonDiagramB.boundary X) A),
      stackHom ℤ (L.toHom ℤ) (L'.toHom ℤ) = idHom ℤ A ∧
        stackHom ℤ (L'.toHom ℤ) (L.toHom ℤ) = idHom ℤ (RibbonDiagramB.boundary X) := by
  induction hn : A.pts.ncard generalizing A with
  | zero =>
    have hA : A = RibbonDiagramB.boundary FreeMonoidalCategory.unit :=
      Boundary.eq_of_pts_eq ((Set.ncard_eq_zero A.finite).1 hn)
    obtain ⟨E, hE⟩ := A.exists_isVertical
    have h := stackHom_idHom_left ℤ (idHom ℤ A)
    rw [idHom_eq ℤ hE] at h
    refine ⟨FreeMonoidalCategory.unit, ?_⟩
    rw [← hA]
    exact ⟨E, E, h.trans (idHom_eq ℤ hE).symm, h.trans (idHom_eq ℤ hE).symm⟩
  | succ n ih =>
    obtain ⟨a₀, ha₀, hmin⟩ := Set.exists_min_image A.pts (fun a => a.1.2) A.finite
      (Set.nonempty_of_ncard_ne_zero (by omega))
    obtain ⟨-, E, E', -, -, hE, hE'⟩ := exists_movingPoints_point_tensor_erase ℤ A ha₀ hmin
      (P := RibbonDiagramB.point a₀.2.2) rfl
    obtain ⟨X, L, L', h, h'⟩ := ih (A.erase a₀) (by
      show (A.pts \ {a₀}).ncard = n
      rw [Set.ncard_sdiff_singleton_of_mem ha₀, hn]
      rfl)
    obtain ⟨V, hV⟩ := (RibbonDiagramB.point a₀.2.2).exists_isVertical
    obtain ⟨S, hS⟩ := V.exists_isTensor L
    obtain ⟨S', hS'⟩ := V.exists_isTensor L'
    obtain ⟨T, hT⟩ := E.exists_isStack S
    obtain ⟨T', hT'⟩ := S'.exists_isStack E'
    have hv : idHom ℤ (RibbonDiagramB.point a₀.2.2) = V.toHom ℤ := idHom_eq ℤ hV
    have h₁ : stackHom ℤ (S.toHom ℤ) (S'.toHom ℤ) = idHom ℤ _ := by
      rw [← tensorHom_toHom ℤ hS, ← tensorHom_toHom ℤ hS', stackHom_tensorHom, h, ← hv,
        stackHom_idHom_left, tensorHom_idHom]
    have h₂ : stackHom ℤ (S'.toHom ℤ) (S.toHom ℤ) = idHom ℤ _ := by
      rw [← tensorHom_toHom ℤ hS, ← tensorHom_toHom ℤ hS', stackHom_tensorHom, h', ← hv,
        stackHom_idHom_left, tensorHom_idHom]
    have h₃ : stackHom ℤ (T.toHom ℤ) (T'.toHom ℤ) = idHom ℤ A := by
      rw [← stackHom_toHom ℤ hT, ← stackHom_toHom ℤ hT', stackHom_assoc,
        ← stackHom_assoc ℤ (S.toHom ℤ), h₁, stackHom_idHom_left, hE]
    have h₄ : stackHom ℤ (T'.toHom ℤ) (T.toHom ℤ) = idHom ℤ _ := by
      rw [← stackHom_toHom ℤ hT, ← stackHom_toHom ℤ hT', stackHom_assoc,
        ← stackHom_assoc ℤ (E'.toHom ℤ), hE', stackHom_idHom_left, h₂]
    exact ⟨(FreeMonoidalCategory.of a₀.2.2).tensor X, T, T', h₃, h₄⟩

end Row

section Value

open FurtherNotions.RibbonIsotopy RibbonCat

variable {k : Type w} [CommRing k] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  [BraidedCategory V] [RightRigidCategory V] [Preadditive V] [Linear k V] {θ : 𝟭 V ≅ 𝟭 V}

variable (k) in
/-- **The evaluation functor takes drawings to the values of expressions**, between isomorphisms
that depend on the rows alone. -/
theorem exists_evaluation_map_drawn [MonoidalPreadditive V] (hθ : TensorCat.IsRibbon θ) :
    ∃ u : ∀ X : FreeMonoidalCategory (V × Bool),
      (evaluation k hθ).obj (RibbonDiagramB.boundary X) ≅ RibbonDiagramB.obj X,
      ∀ (X Y : FreeMonoidalCategory (V × Bool)) (D : RibbonDiagramB V X Y)
        (E : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)),
        E.figure = D.figure → (evaluation k hθ).map (E.hom k) =
          (u X).hom ≫ RibbonDiagramB.eval θ D ≫ (u Y).inv := by
  have hev := isCentredEvaluation_presentedVal hθ
  let b : ∀ _ : FreeMonoidalCategory (V × Bool), (centred k V).FullSubcategory := fun X =>
    ⟨RibbonDiagramB.boundary X, RibbonDiagramB.isCentred_boundary X⟩
  let w : ∀ X, b X ≅ (centringFunctor k V).obj (RibbonDiagramB.boundary X) := fun X =>
    (centred k V).isoMk (centring k (RibbonDiagramB.boundary X)).iso
  refine ⟨fun X => ((hev.functor k).mapIso (w X)).symm ≪≫ RibbonDiagramB.rowEval X,
    fun X Y D E hE => ?_⟩
  let e : b X ⟶ b Y := ObjectProperty.homMk (E.hom k)
  have h₁ : (centringFunctor k V).map (E.hom k) = (w X).inv ≫ e ≫ (w Y).hom := rfl
  have h₂ : (hev.functor k).map e = (RibbonDiagramB.rowEval X).hom ≫ RibbonDiagramB.eval θ D ≫
      (RibbonDiagramB.rowEval Y).inv :=
    (hev.evalHom_toHom k (RibbonDiagramB.isCentred_boundary X) (RibbonDiagramB.isCentred_boundary Y)
      E).trans (RibbonDiagramB.hasValue_presentedVal hθ D E hE)
  have key : ∀ {P Q R S T U : V} (x : P ⟶ Q) (r : Q ⟶ R) (d : R ⟶ S) (s : S ⟶ T) (y : T ⟶ U),
      x ≫ (r ≫ d ≫ s) ≫ y = (x ≫ r) ≫ d ≫ s ≫ y := by simp
  refine (congrArg (hev.functor k).map h₁).trans ?_
  rw [Functor.map_comp, Functor.map_comp, h₂]
  exact key _ _ _ _ _

/-- **Relations between diagrams are relations between rows.** Let `F` be a functor on the
category of ribbon diagrams that takes drawings to the values of expressions. If the values of
diagrams `P i` with the same bottom and the same top satisfy a linear relation, they can be
deformed into stacks of three diagrams: the first and the last are the same for all `i`, and the
middle ones are drawn by expressions between two rows whose values satisfy the same relation. -/
theorem Diagram.exists_rowStacks {F : RibbonCat k V ⥤ V}
    {u : ∀ X, F.obj (RibbonDiagramB.boundary X) ≅ RibbonDiagramB.obj X}
    (hF : ∀ (X Y : FreeMonoidalCategory (V × Bool)) (D : RibbonDiagramB V X Y)
      (E : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)), E.figure = D.figure →
      F.map (E.hom k) = (u X).hom ≫ RibbonDiagramB.eval θ D ≫ (u Y).inv)
    {A B : Boundary V} {n : ℕ} (c : Fin n → k) (P : Fin n → Diagram A B)
    (h : ∑ i, c i • F.map (X := A) (Y := B) ((P i).hom k) = 0) :
    ∃ (X Y : FreeMonoidalCategory (V × Bool)) (L : Diagram A (RibbonDiagramB.boundary X))
      (R : Diagram (RibbonDiagramB.boundary Y) B) (D : Fin n → RibbonDiagramB V X Y)
      (Q : Fin n → Diagram A B), (∀ i, (P i).IsDeformableTo (Q i)) ∧
      (∀ i, (Q i).figure = L.figure.map (squeeze false) ⊔
        ((D i).figure.map (squeeze false) ⊔ R.figure.map (squeeze true)).map (squeeze true)) ∧
      ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0 := by
  obtain ⟨X, L, L', hL, -⟩ := A.exists_row
  obtain ⟨Y, R', R, hR, -⟩ := B.exists_row
  choose S hS using fun i => (P i).exists_isStack R'
  choose M hM using fun i => L'.exists_isStack (S i)
  choose D E hE hME using fun i => (M i).exists_isDeformableTo_drawn
  choose U hU using fun i => (E i).exists_isStack R
  choose Q hQ using fun i => L.exists_isStack (U i)
  refine ⟨X, Y, L, R, D, Q, fun i => Diagram.isDeformableTo_of_toHom_eq ?_, fun i => ?_,
    sum_smul_eq_zero_of_conj c (u X) (u Y) (a := F.map (L'.hom k)) (b := F.map (R'.hom k))
      (fun i => ?_) h⟩
  · rw [← stackHom_toHom ℤ (hQ i), ← stackHom_toHom ℤ (hU i),
      ← Diagram.toHom_eq_of_isomorphic ℤ (hME i).isomorphic, ← stackHom_toHom ℤ (hM i),
      ← stackHom_toHom ℤ (hS i), stackHom_assoc, stackHom_assoc, hR, stackHom_idHom_right,
      ← stackHom_assoc, hL, stackHom_idHom_left]
  · have h' : (U i).figure =
        (E i).figure.map (squeeze false) ⊔ R.figure.map (squeeze true) :=
      Prod.ext (hU i).1 (hU i).2
    rw [← hE i, ← h']
    exact Prod.ext (hQ i).1 (hQ i).2
  · have h₁ : (E i).toHom k =
        stackHom k (L'.toHom k) (stackHom k ((P i).toHom k) (R'.toHom k)) := by
      rw [stackHom_toHom k (hS i), stackHom_toHom k (hM i)]
      exact (Diagram.toHom_eq_of_isomorphic k (hME i).isomorphic).symm
    have h₂ : ∀ {W A B Z : RibbonCat k V} (f : W ⟶ A) (g : A ⟶ B) (h : B ⟶ Z),
        F.map (f ≫ g ≫ h) = F.map f ≫ F.map g ≫ F.map h := fun f g h => by
      rw [Functor.map_comp, Functor.map_comp]
    exact (hF X Y (D i) (E i) (hE i)).symm.trans ((congrArg F.map h₁).trans
      (h₂ (L'.hom k) ((P i).hom k) (R'.hom k)))

end Value

end RibbonGraphB

end
