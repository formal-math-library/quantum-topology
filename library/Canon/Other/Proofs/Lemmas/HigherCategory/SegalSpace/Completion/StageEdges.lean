import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.JointRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.EdgesBetweenMap
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.FullyFaithfulEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.PinnedFibre
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.StageComparison

/-!
# Edges between objects in the stage of a direction

An extension of the map to the stage of a direction is fully faithful along it: the edges between
two objects with degenerate vertices map, by constant families, to the fibre of the replaced
pinned powers over the objects, whose vertices are the edges between the images.

## Main results

* `Canon.MultiSimplicialSpace.isWeakEquivalence_edgesBetweenMap_toStage_extension`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace Canon.MultiSimplicialSpace

open SimplicialSpace

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {n : ℕ} {i : Fin n} {X : MultiSimplicialSpace.{u} n} {k : MultiSimplex n}

/-- A map of fibre products given by weak equivalences of the three corners is one. -/
private theorem isWeakEquivalence_of_isPullback_map {P A B C P' A' B' C' : SSet.{u}}
    [SSet.KanComplex B] [SSet.KanComplex B'] [SSet.KanComplex C] [SSet.KanComplex C']
    {p₁ : P ⟶ A} {p₂ : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C} {p₁' : P' ⟶ A'} {p₂' : P' ⟶ B'}
    {f' : A' ⟶ C'} {g' : B' ⟶ C'} (sq : IsPullback p₁ p₂ f g) (sq' : IsPullback p₁' p₂' f' g')
    [Fibration f] [Fibration f'] {φ : P ⟶ P'} {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'}
    (h₁ : φ ≫ p₁' = p₁ ≫ a) (h₂ : φ ≫ p₂' = p₂ ≫ b) (w₁ : f ≫ c = a ≫ f')
    (w₂ : g ≫ c = b ≫ g') (ha : IsWeakEquivalence a) (hb : IsWeakEquivalence b)
    (hc : IsWeakEquivalence c) : IsWeakEquivalence φ := by
  refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso sq'.isoPullback.hom)).1 ?_
  have e : φ ≫ sq'.isoPullback.hom =
      sq.isoPullback.hom ≫ pullback.map f g f' g' a b c w₁ w₂ := by
    apply pullback.hom_ext <;> simp only [pullback.map, Category.assoc, pullback.lift_fst,
      pullback.lift_snd, IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_snd,
      IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc, h₁, h₂]
  rw [e]
  exact (IsWeakEquivalence.of_isIso _).comp (IsWeakEquivalence.pullback_map w₁ w₂ ha hb hc)

/-- Edges between objects with degenerate vertices have degenerate vertices. -/
theorem edgesBetween_le_pinnedLevel
    (x y : ((pinnedEnds i X).obj (op ((directionFunctor i k).obj ⦋0⦌))) _⦋0⦌) :
    edgesBetween (X := X.direction i k) x.1 y.1 ≤
      pinnedLevel i X (op ((directionFunctor i k).obj ⦋1⦌)) := by
  intro l σ hσ
  refine (mem_pinnedLevel_iff i X σ).2 fun v ↦ ?_
  obtain ⟨t, ht⟩ : ∃ t : Fin 2, v ≫ eqToHom (directionFunctor_obj_self ⦋1⦌) =
      SimplexCategory.δ t := by
    generalize v ≫ eqToHom (directionFunctor_obj_self ⦋1⦌) = w
    obtain ⟨c, rfl⟩ : ∃ c, w = SimplexCategory.const ⦋0⦌ ⦋1⦌ c :=
      ⟨_, SimplexCategory.eq_const_of_zero w⟩
    fin_cases c
    · exact ⟨1, by ext a; fin_cases a; rfl⟩
    · exact ⟨0, by ext a; fin_cases a; rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ((pinnedEnds i X).obj (op ((directionFunctor i k).obj ⦋0⦌))).obj l,
      ((X.direction i k).face₁ t).app l σ = z.1 := by
    have hface : ∀ (a : Fin 2) (w : (X.direction i k) _⦋0⦌ _⦋0⦌),
        (edgesBetween (X := X.direction i k) x.1 y.1).ι ≫ (X.direction i k).face₁ a =
          SSet.const w → ((X.direction i k).face₁ a).app l σ =
            ((X.direction i k) _⦋0⦌).map (SimplexCategory.const l.unop ⦋0⦌ 0).op w :=
      fun a w h ↦ ConcreteCategory.congr_hom (NatTrans.congr_app h l)
        (⟨σ, hσ⟩ : ((edgesBetween (X := X.direction i k) x.1 y.1) : SSet.{u}).obj l)
    fin_cases t
    · exact ⟨((pinnedEnds i X).obj _).map (SimplexCategory.const l.unop ⦋0⦌ 0).op y,
        hface 0 y.1 (edgesBetween_ι_face_zero _ _)⟩
    · exact ⟨((pinnedEnds i X).obj _).map (SimplexCategory.const l.unop ⦋0⦌ 0).op x,
        hface 1 x.1 (edgesBetween_ι_face_one _ _)⟩
  let s := (directionFunctor i k).map (SimplexCategory.σ (0 : Fin 1))
  obtain ⟨w, hw⟩ := (mem_pinnedLevel_iff i X _).1
    (pinnedLevel_le_preimage i X s.op l z.2) v
  refine ⟨w, hw.trans ?_⟩
  have key : ∀ {a b c : MultiSimplex n} (f : a ⟶ b) (g : b ⟶ c) (z : (X.obj (op c)).obj l),
      (X.map (f ≫ g).op).app l z = (X.map f.op).app l ((X.map g.op).app l z) := fun f g z ↦ by
    rw [op_comp, X.map_comp, NatTrans.comp_app]
    rfl
  change (X.map (directionVertex i ((directionFunctor i k).obj ⦋1⦌) v).op).app l
      ((X.map s.op).app l z.1) =
    (X.map (directionVertex i ((directionFunctor i k).obj ⦋1⦌) v).op).app l σ
  rw [directionVertex_directionFunctor, ht]
  refine (key _ _ _).trans (Eq.trans ?_ (key _ _ _).symm)
  refine congrArg ((X.map ((directionIndexIso i k ⦋1⦌).hom.app ⦋0⦌).op).app l)
    (Eq.trans ?_ hz.symm)
  rw [← key, ← Functor.map_comp]
  have e : SimplexCategory.δ t ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  rw [e, CategoryTheory.Functor.map_id, op_id, X.map_id]
  rfl

/-- The pair of ends of the replaced pinned powers at an edge is an injective fibration. -/
theorem isInjectiveFibration_replacedPair (hX : IsInjectivelyFibrant X) :
    IsInjectiveFibration
      (lift ((replacedRows (pinnedPower i X)).map
          ((directionFunctor i k).map (SimplexCategory.δ (0 : Fin 2))).op)
        ((replacedRows (pinnedPower i X)).map
          ((directionFunctor i k).map (SimplexCategory.δ (1 : Fin 2))).op)) := by
  refine fun A B c _ hc ↦ ⟨fun {φ ψ} sq ↦ ?_⟩
  let g := fun t : Fin 2 ↦ ((directionFunctor i k).map (SimplexCategory.δ t)).op
  have hinj : ∀ m : (MultiSimplex n)ᵒᵖ, Function.Injective
      fun z : Σ _ : Fin 2, (op ((directionFunctor i k).obj ⦋0⦌) ⟶ m) ↦ g z.1 ≫ z.2 := by
    rintro m ⟨t, a⟩ ⟨t', a'⟩ h
    have hl := fun l ↦ congrFun (congrArg Quiver.Hom.unop h) l
    have : t = t' := by
      have := congrArg (fun f ↦ SimplexCategory.const ⦋0⦌ (m.unop i) 0 ≫ f ≫
        eqToHom (directionFunctor_obj_self (i := i) (k := k) ⦋1⦌)) (hl i)
      simp only [g, unop_comp, Quiver.Hom.unop_op, Pi.comp_apply, directionFunctor_map_self,
        Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at this
      simp only [← Category.assoc, Subsingleton.elim (_ ≫ eqToHom _) (𝟙 (⦋0⦌ : SimplexCategory)),
        Category.id_comp] at this
      revert this
      fin_cases t <;> fin_cases t' <;> decide
    subst this
    refine congrArg (Sigma.mk t) (Quiver.Hom.unop_inj (funext fun l ↦ ?_))
    by_cases h : l = i
    · subst h
      have : Subsingleton (m.unop l ⟶ (directionFunctor l k).obj ⦋0⦌ l) := by
        rw [directionFunctor_obj_self]
        infer_instance
      exact Subsingleton.elim _ _
    · have : IsIso ((g t).unop l) := by
        change IsIso ((directionFunctor i k).map (SimplexCategory.δ t) l)
        rw [directionFunctor_map_of_ne h]
        infer_instance
      exact (cancel_mono _).1 (hl l)
  obtain ⟨L, hL, hL'⟩ := (isInjectivelyFibrant_replacedRows
    (kanComplex_pinnedPower_obj (i := i) hX)).exists_lift_jointRestriction
      (c := fun _ : Fin 2 ↦ op ((directionFunctor i k).obj ⦋0⦌)) g hinj c hc φ
      ![ψ ≫ fst _ _, ψ ≫ snd _ _] fun t ↦ by
        fin_cases t
        · exact ((congrArg (φ ≫ ·) (CartesianMonoidalCategory.lift_fst _ _).symm).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fst _ _) sq.w))).trans
              (Category.assoc _ _ _)
        · exact ((congrArg (φ ≫ ·) (CartesianMonoidalCategory.lift_snd _ _).symm).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ snd _ _) sq.w))).trans
              (Category.assoc _ _ _)
  refine ⟨⟨⟨L, hL, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩⟩⟩
  · rw [Category.assoc, CartesianMonoidalCategory.lift_fst]
    exact hL' 0
  · rw [Category.assoc, CartesianMonoidalCategory.lift_snd]
    exact hL' 1

/-- A natural map out of vertices of a diagram of simplicial spaces carries pairs to pairs. -/
private theorem lift_levelVerticesMap_comp {J : Type} [SmallCategory J]
    {P : J ⥤ SimplicialSpace.{u}} {S : J ⥤ SSet.{u}} (θ : P ⋙ verticesFunctor ⟶ S) {a b : J}
    (f g : a ⟶ b) :
    lift ((P ⋙ verticesFunctor).map f) ((P ⋙ verticesFunctor).map g) ≫ (θ.app b ⊗ₘ θ.app b) =
      θ.app a ≫ lift (S.map f) (S.map g) := by
  rw [CartesianMonoidalCategory.lift_map, CartesianMonoidalCategory.comp_lift, θ.naturality,
    θ.naturality]

/-- A map out of the vertices of a point is the constant map at its value. -/
private theorem eq_const_of_point {Z : SSet.{u}}
    (g : SimplicialSpace.point.{u}.levelVertices ⟶ Z) :
    g = SSet.const (g.app (op ⦋0⦌) PUnit.unit) :=
  SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    (NatTrans.naturality_apply g (SimplexCategory.const l.unop ⦋0⦌ 0).op PUnit.unit)

/-- Maps out of the powers by the simplices read on vertices are natural. -/
private theorem constantVertexMap_map {K K' : SSet.{u}} {M : SimplicialSpace.{u}} (j : K ⟶ K')
    (h : simplexPowers K' ⟶ M) :
    constantVertexMap (simplexPowersFunctor.map j ≫ h) = j ≫ constantVertexMap h :=
  SSet.hom_ext fun p ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
    refine congrArg ((h.app p).app (op ⦋0⦌)) ?_
    refine (ihom_map_app_ihomVertex j _).trans ?_
    exact congrArg ihomVertex (SSet.yonedaEquiv_symm_comp x j)

/-- Postcomposition with a constant gives the constant families. -/
private theorem ihom_map_const (A : SSet.{u}) {K K' : SSet.{u}} (b : K' _⦋0⦌) :
    (ihom A).map (SSet.const (X := K) b) = SSet.const b ≫ constantFamilyMaps A K' := by
  refine uncurry_injective ?_
  rw [← Category.id_comp ((ihom _).map _), uncurry_natural_right, uncurry_natural_left,
    uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd, SSet.comp_const, SSet.comp_const]

/-- The powers map a constant to the constant families. -/
private theorem simplexPowersFunctor_map_const {K K' : SSet.{u}} (b : K' _⦋0⦌)
    (p : SimplexCategoryᵒᵖ) :
    (simplexPowersFunctor.map (SSet.const (X := K) b)).app p =
      SSet.const b ≫ constantFamilyMaps (SSet.stdSimplex.obj p.unop) K' :=
  ihom_map_const _ b

/-- An extension of the map to the stage at a point with degenerate vertices. -/
private theorem toStage_extension_app {u : X ⟶ stage i X}
    (hu : pinnedEndsι i X ≫ u = toStage i X)
    (q : (MultiSimplex n)ᵒᵖ) (z : ((pinnedEnds i X).obj q) _⦋0⦌) :
    (u.app q).app (op ⦋0⦌) (((pinnedEndsι i X).app q).app (op ⦋0⦌) z) =
      ((toStage i X).app q).app (op ⦋0⦌) z := by
  rw [← hu]
  rfl

/-- An extension of the map to the stage carries a point with degenerate vertices to the vertex
given by its families of restrictions. -/
theorem toStage_extension_app_zero {u : X ⟶ stage i X} (hu : pinnedEndsι i X ≫ u = toStage i X)
    (q : (MultiSimplex n)ᵒᵖ) (z : ((pinnedEnds i X).obj q) _⦋0⦌) :
    (u.app q).app (op ⦋0⦌) z.1 = ((pinnedVerticesToStage i X).app q).app (op ⦋0⦌)
      ((((pinnedSelf i X).app q).app (op ⦋0⦌)).app (op ⦋0⦌) z) := by
  refine Eq.trans (toStage_extension_app hu q z) ?_
  exact toStage_app_zero q z

/-- The value of a pair of objects as a point of the pinned powers. -/
theorem pinnedPoints_app_zero
    (x y : ((pinnedEnds i X).obj (op ((directionFunctor i k).obj ⦋0⦌))) _⦋0⦌) :
    ((pinnedPoints i k X x y).app (op ⦋0⦌)).app (op ⦋0⦌) PUnit.unit =
      ((((pinnedSelf i X).app (op ((directionFunctor i k).obj ⦋0⦌))).app (op ⦋0⦌)).app (op ⦋0⦌) y,
        (((pinnedSelf i X).app (op ((directionFunctor i k).obj ⦋0⦌))).app (op ⦋0⦌)).app (op ⦋0⦌)
          x) := by
  have hval : ∀ z : ((pinnedEnds i X).obj (op ((directionFunctor i k).obj ⦋0⦌))) _⦋0⦌,
      (SSet.const (X := discreteSSet.{u} PUnit) z).app (op ⦋0⦌) PUnit.unit = z := fun z ↦ by
    simp
  refine Prod.ext ?_ ?_
  · exact congrArg ((((pinnedSelf i X).app (op ((directionFunctor i k).obj ⦋0⦌))).app
      (op ⦋0⦌)).app (op ⦋0⦌)) (hval y)
  · exact congrArg ((((pinnedSelf i X).app (op ((directionFunctor i k).obj ⦋0⦌))).app
      (op ⦋0⦌)).app (op ⦋0⦌)) (hval x)

/-- The pair of ends of the replaced pinned powers at an edge in a direction. -/
noncomputable def replacedPair (i : Fin n) (k : MultiSimplex n) (X : MultiSimplicialSpace.{u} n) :
    (replacedRows (pinnedPower i X)).obj (op ((directionFunctor i k).obj ⦋1⦌)) ⟶
      (replacedRows (pinnedPower i X)).obj (op ((directionFunctor i k).obj ⦋0⦌)) ⊗
        (replacedRows (pinnedPower i X)).obj (op ((directionFunctor i k).obj ⦋0⦌)) :=
  lift ((replacedRows (pinnedPower i X)).map
      ((directionFunctor i k).map (SimplexCategory.δ (0 : Fin 2))).op)
    ((replacedRows (pinnedPower i X)).map
      ((directionFunctor i k).map (SimplexCategory.δ (1 : Fin 2))).op)

section

variable (x y : ((pinnedEnds i X).obj (op ((directionFunctor i k).obj ⦋0⦌))) _⦋0⦌)

/-- Two objects with degenerate vertices as a point of the pair of replaced pinned powers. -/
noncomputable def replacedPoints :
    SimplicialSpace.point ⟶
      (replacedRows (pinnedPower i X)).obj (op ((directionFunctor i k).obj ⦋0⦌)) ⊗
        (replacedRows (pinnedPower i X)).obj (op ((directionFunctor i k).obj ⦋0⦌)) :=
  pinnedPoints i k X x y ≫ ((replacedRowsUnit (pinnedPower i X)).app _ ⊗ₘ
    (replacedRowsUnit (pinnedPower i X)).app _)

theorem pinnedPair_replacedRowsUnit :
    pinnedPair i k X ≫ ((replacedRowsUnit (pinnedPower i X)).app _ ⊗ₘ
        (replacedRowsUnit (pinnedPower i X)).app _) =
      (replacedRowsUnit (pinnedPower i X)).app _ ≫ replacedPair i k X := by
  rw [pinnedPair, replacedPair, CartesianMonoidalCategory.lift_map,
    CartesianMonoidalCategory.comp_lift]
  exact congrArg₂ lift ((replacedRowsUnit (pinnedPower i X)).naturality _)
    ((replacedRowsUnit (pinnedPower i X)).naturality _)

/-- The fibre of the pinned powers over two objects maps to that of their replacement. -/
noncomputable def toReplacedFibre :
    pullback (pinnedPair i k X) (pinnedPoints i k X x y) ⟶
      pullback (replacedPair i k X) (replacedPoints x y) :=
  pullback.map _ _ _ _ ((replacedRowsUnit (pinnedPower i X)).app _) (𝟙 _) _
    pinnedPair_replacedRowsUnit (Category.id_comp _).symm

variable (hX : IsInjectivelyFibrant X)
include hX

theorem isDiscretelyFibrant_replacedFibre :
    (pullback (replacedPair i k X) (replacedPoints x y)).IsDiscretelyFibrant :=
  ((IsDiscreteFibration.of_isInjectiveFibration (F := replacedPair i k X)
    (isInjectiveFibration_replacedPair (i := i) (k := k) hX)).of_isPullback
      (IsPullback.of_hasPullback _ _)).isDiscretelyFibrant isDiscretelyFibrant_point

theorem isLevelwiseWeakEquivalence_toReplacedFibre :
    IsLevelwiseWeakEquivalence (toReplacedFibre x y) := fun p ↦ by
  let q₀ : (MultiSimplex n)ᵒᵖ := op ((directionFunctor i k).obj ⦋0⦌)
  have hPK : ∀ q p, SSet.KanComplex (((pinnedPower i X).obj q).obj p) :=
    kanComplex_pinnedPower_obj hX
  have : Fibration (((evaluation _ _).obj p).map (pinnedPair i k X)) :=
    fibration_pinnedPair_app i k X hX p
  have : Fibration (((evaluation _ _).obj p).map (replacedPair i k X)) :=
    (isInjectiveFibration_replacedPair (i := i) (k := k) hX).fibration_app p
  have := hPK q₀ p
  have : SSet.KanComplex (((replacedRows (pinnedPower i X)).obj q₀).obj p) :=
    (isInjectivelyFibrant_replacedRows hPK).kanComplex_obj (p, q₀)
  have : SSet.KanComplex (((evaluation _ _).obj p).obj SimplicialSpace.point.{u}) :=
    inferInstanceAs (SSet.KanComplex (discreteSSet.{u} PUnit))
  have : SSet.KanComplex (((evaluation _ _).obj p).obj
      ((pinnedPower i X).obj q₀ ⊗ (pinnedPower i X).obj q₀)) :=
    @kanComplex_tensor (((pinnedPower i X).obj q₀).obj p) (((pinnedPower i X).obj q₀).obj p) _ _
  have : SSet.KanComplex (((evaluation _ _).obj p).obj
      ((replacedRows (pinnedPower i X)).obj q₀ ⊗ (replacedRows (pinnedPower i X)).obj q₀)) :=
    @kanComplex_tensor (((replacedRows (pinnedPower i X)).obj q₀).obj p)
      (((replacedRows (pinnedPower i X)).obj q₀).obj p) _ _
  exact isWeakEquivalence_of_isPullback_map
    ((IsPullback.of_hasPullback (pinnedPair i k X) (pinnedPoints i k X x y)).map
      ((evaluation _ _).obj p))
    ((IsPullback.of_hasPullback (replacedPair i k X) (replacedPoints x y)).map
      ((evaluation _ _).obj p))
    (NatTrans.congr_app (pullback.lift_fst _ _ _) p)
    (NatTrans.congr_app (pullback.lift_snd _ _ _) p)
    (NatTrans.congr_app pinnedPair_replacedRowsUnit p)
    (NatTrans.congr_app (Category.id_comp (replacedPoints x y)).symm p)
    (isLevelwiseWeakEquivalence_replacedRowsUnit _ p) (IsWeakEquivalence.id _)
    ((isLevelwiseWeakEquivalence_replacedRowsUnit q₀ p).tensorHom
      (isLevelwiseWeakEquivalence_replacedRowsUnit q₀ p))

variable (hN : X.IsNFoldSegalSpace)
include hN

/-- The edges between two objects map by constant families, with weak equivalences at every
simplex, to the fibre of the replaced pinned powers over the objects. -/
theorem exists_powers_toReplacedFibre
    (j : (edgesBetween (X := X.direction i k) x.1 y.1 : SSet.{u}) ⟶
      (pinnedEnds i X).obj (op ((directionFunctor i k).obj ⦋1⦌)))
    (hj : j ≫ (pinnedEndsι i X).app _ = (edgesBetween (X := X.direction i k) x.1 y.1).ι) :
    ∃ h : simplexPowers (edgesBetween (X := X.direction i k) x.1 y.1 : SSet.{u}) ⟶
        pullback (replacedPair i k X) (replacedPoints x y),
      h ≫ pullback.fst _ _ = simplexPowersFunctor.map j ≫
          (coherentPowers (pinnedSelf i X)).app _ ∧
        IsLevelwiseWeakEquivalence h := by
  let q₀ : (MultiSimplex n)ᵒᵖ := op ((directionFunctor i k).obj ⦋0⦌)
  let q₁ : (MultiSimplex n)ᵒᵖ := op ((directionFunctor i k).obj ⦋1⦌)
  let d : Fin 2 → (q₁ ⟶ q₀) := fun t ↦ ((directionFunctor i k).map (SimplexCategory.δ t)).op
  let E : SSet.{u} := edgesBetween (X := X.direction i k) x.1 y.1
  have : SSet.KanComplex E := (isDiscretelyFibrant_direction hX i k).kanComplex_edgesBetween _ _
  have hjd : ∀ (t : Fin 2) (z : ((pinnedEnds i X).obj q₀) _⦋0⦌),
      (edgesBetween (X := X.direction i k) x.1 y.1).ι ≫ (X.direction i k).face₁ t = SSet.const z.1 →
      j ≫ (pinnedEnds i X).map (d t) = SSet.const z := fun t z h ↦ by
    refine (cancel_mono (pinnedLevel i X q₀).ι).1 ?_
    refine (Category.assoc _ _ _).trans
      ((congrArg (j ≫ ·) (pinnedRestrict_ι i X (d t))).trans ?_)
    refine Eq.trans ?_ (SSet.const_comp _ _).symm
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hj).trans h)
  have hj₀ := hjd 0 y (edgesBetween_ι_face_zero _ _)
  have hj₁ := hjd 1 x (edgesBetween_ι_face_one _ _)
  let η := replacedRowsUnit (pinnedPower i X)
  let coh := coherentPowers (pinnedSelf i X)
  let toPt_o : ∀ K : SSet.{u}, K ⟶ discreteSSet.{u} PUnit := fun K ↦ SSet.const PUnit.unit
  let ρ : (Functor.const SimplexCategoryᵒᵖ).obj E ⟶
      pullback (pinnedPair i k X) (pinnedPoints i k X x y) :=
    pullback.lift ((Functor.const _).map j ≫ (pinnedSelf i X).app q₁)
      ((Functor.const _).map (toPt_o E)) (by
        have nat : ∀ t z, j ≫ (pinnedEnds i X).map (d t) = SSet.const z →
            ((Functor.const _).map j ≫ (pinnedSelf i X).app q₁) ≫
              (pinnedPower i X).map (d t) =
            (Functor.const _).map (toPt_o E) ≫ (Functor.const _).map (SSet.const z) ≫
              (pinnedSelf i X).app q₀ := fun t z hz ↦ by
          refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
            ((pinnedSelf i X).naturality (d t)).symm)).trans ?_
          rw [← Category.assoc, ← Category.assoc]
          refine congrArg (· ≫ _) ?_
          refine ((Functor.const _).map_comp _ _).symm.trans ?_
          rw [hz, ← Functor.map_comp, SSet.comp_const]
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp only [pinnedPair, pinnedPoints, Category.assoc, CartesianMonoidalCategory.lift_fst]
          exact (Category.assoc _ _ _).symm.trans (nat 0 y hj₀)
        · simp only [pinnedPair, pinnedPoints, Category.assoc, CartesianMonoidalCategory.lift_snd]
          exact (Category.assoc _ _ _).symm.trans (nat 1 x hj₁))
  let h : simplexPowersFunctor.obj E ⟶ (replacedRows (pinnedPower i X)).obj q₁ :=
    simplexPowersFunctor.map j ≫ coh.app q₁
  let toPoint : simplexPowersFunctor.obj E ⟶ SimplicialSpace.point :=
    { app := fun p ↦ toPt_o _, naturality := fun _ _ _ ↦ SSet.hom_ext fun _ ↦ rfl }
  have hh : h ≫ replacedPair i k X = toPoint ≫ replacedPoints x y := by
    have nat : ∀ t (z : ((pinnedEnds i X).obj q₀) _⦋0⦌),
        j ≫ (pinnedEnds i X).map (d t) = SSet.const z →
        h ≫ (replacedRows (pinnedPower i X)).map (d t) =
          toPoint ≫ (Functor.const _).map (SSet.const z) ≫
            (pinnedSelf i X).app q₀ ≫ η.app q₀ := fun t z hz ↦ by
      refine (Category.assoc _ _ _).trans
        ((congrArg (simplexPowersFunctor.map j ≫ ·) (coh.naturality (d t)).symm).trans ?_)
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ coh.app q₀)
        ((simplexPowersFunctor.map_comp _ _).symm.trans
          (congrArg simplexPowersFunctor.map hz)))).trans ?_
      refine NatTrans.ext (funext fun p ↦ ?_)
      refine (congrArg (· ≫ _) (simplexPowersFunctor_map_const z p)).trans
        ((Category.assoc _ _ _).trans ((congrArg (SSet.const z ≫ ·)
          (constantFamilyMaps_coherentPowers (pinnedSelf i X) q₀ p)).trans ?_))
      exact (congrArg (· ≫ _) (SSet.comp_const (toPt_o _) z).symm).trans (Category.assoc _ _ _)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [replacedPair, replacedPoints, pinnedPoints, Category.assoc,
        CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_map]
      exact nat 0 y hj₀
    · simp only [replacedPair, replacedPoints, pinnedPoints, Category.assoc,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_map]
      exact nat 1 x hj₁
  refine ⟨pullback.lift h toPoint hh, pullback.lift_fst _ _ _, fun p ↦ ?_⟩
  have hρ : constantFamilyMaps (SSet.stdSimplex.obj p.unop) E ≫
      (pullback.lift h toPoint hh).app p = ρ.app p ≫ (toReplacedFibre x y).app p := by
    refine ((IsPullback.of_hasPullback (replacedPair i k X) (replacedPoints x y)).map
      ((evaluation _ _).obj p)).hom_ext ?_ ?_
    · have e₁ := NatTrans.congr_app (pullback.lift_fst h toPoint hh) p
      have e₂ : (toReplacedFibre x y).app p ≫ (pullback.fst (replacedPair i k X)
          (replacedPoints x y)).app p =
          (pullback.fst (pinnedPair i k X) (pinnedPoints i k X x y)).app p ≫ (η.app q₁).app p :=
        NatTrans.congr_app (pullback.lift_fst _ _ _) p
      have e₃ : ρ.app p ≫ (pullback.fst (pinnedPair i k X) (pinnedPoints i k X x y)).app p =
          j ≫ ((pinnedSelf i X).app q₁).app p :=
        NatTrans.congr_app (pullback.lift_fst _ _ _) p
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e₁)).trans ?_
      refine Eq.trans ?_ ((((Category.assoc _ _ _).trans (congrArg (ρ.app p ≫ ·) e₂)).trans
        (Category.assoc _ _ _).symm).trans ((congrArg (· ≫ (η.app q₁).app p) e₃).trans
          (Category.assoc _ _ _))).symm
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (coh.app q₁).app p)
        (constantFamilyMaps_map j (SSet.stdSimplex.obj p.unop)))).trans
          ((Category.assoc _ _ _).trans ?_)
      exact congrArg (j ≫ ·) (constantFamilyMaps_coherentPowers (pinnedSelf i X) q₁ p)
    · exact SSet.hom_ext fun _ ↦ rfl
  refine (IsWeakEquivalence.comp_iff_right
    (isWeakEquivalence_constantFamilyMaps (K := E) inferInstance p.unop.len)).1 ?_
  have hρ' := (isWeakEquivalence_pinnedFibre hX (isSegalAlong_of_isNFoldSegalSpace hX hN i) x y j
    hj ρ (pullback.lift_fst _ _ _) p).comp
      (isLevelwiseWeakEquivalence_toReplacedFibre x y hX p)
  rwa [← hρ] at hρ'

/-- The vertices of the fibre of the replaced pinned powers over two objects are weakly equivalent
to the edges between their images in the stage. -/
theorem exists_replacedFibre_toEdges {u : X ⟶ stage i X}
    (hu : pinnedEndsι i X ≫ u = toStage i X) :
    ∃ κ : (pullback (replacedPair i k X) (replacedPoints x y)).levelVertices ⟶
        (edgesBetween (X := (stage i X).direction i k) ((u.app _).app _ x.1)
          ((u.app _).app _ y.1) : SSet.{u}),
      κ ≫ (edgesBetween (X := (stage i X).direction i k) ((u.app _).app _ x.1)
          ((u.app _).app _ y.1)).ι =
        levelVerticesMap (pullback.fst _ _) ≫
          (InjectiveReplacement.unit (stageVertices i X)).app _ ∧
      IsWeakEquivalence κ := by
  let q₀ : (MultiSimplex n)ᵒᵖ := op ((directionFunctor i k).obj ⦋0⦌)
  let q₁ : (MultiSimplex n)ᵒᵖ := op ((directionFunctor i k).obj ⦋1⦌)
  let d : Fin 2 → (q₁ ⟶ q₀) := fun t ↦ ((directionFunctor i k).map (SimplexCategory.δ t)).op
  have hS := isSegalAlong_of_isNFoldSegalSpace hX hN i
  let Z := (stage i X).direction i k
  have hZ : Z.IsDiscretelyFibrant :=
    isDiscretelyFibrant_direction (isInjectivelyFibrant_stage hX hS) i k
  let θ := pinnedVerticesToStage i X
  let θ₀ : levelVertices ((pinnedPower i X).obj q₀ ⊗ (pinnedPower i X).obj q₀) ⟶
      Z _⦋0⦌ ⊗ Z _⦋0⦌ := θ.app q₀ ⊗ₘ θ.app q₀
  let P : (Z _⦋0⦌ ⊗ Z _⦋0⦌) _⦋0⦌ := ((u.app q₀).app _ y.1, (u.app q₀).app _ x.1)
  have hpoints : levelVerticesMap (pinnedPoints i k X x y) ≫ θ₀ =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (X := Δ[0]) P := by
    rw [SSet.comp_const, eq_const_of_point (levelVerticesMap (pinnedPoints i k X x y) ≫ θ₀)]
    refine congrArg SSet.const ?_
    refine (congrArg (θ₀.app (op ⦋0⦌)) (pinnedPoints_app_zero x y)).trans (Prod.ext ?_ ?_)
    · exact (toStage_extension_app_zero hu q₀ y).symm
    · exact (toStage_extension_app_zero hu q₀ x).symm
  have hθ : levelVerticesMap (pinnedPair i k X) ≫ θ₀ = θ.app q₁ ≫ edgeEnds Z :=
    lift_levelVerticesMap_comp θ (d 0) (d 1)
  let unit := InjectiveReplacement.unit (stageVertices i X)
  let U₀ : levelVertices ((replacedRows (pinnedPower i X)).obj q₀ ⊗
      (replacedRows (pinnedPower i X)).obj q₀) ⟶ Z _⦋0⦌ ⊗ Z _⦋0⦌ := unit.app q₀ ⊗ₘ unit.app q₀
  have hU : levelVerticesMap (replacedPair i k X) ≫ U₀ = unit.app q₁ ≫ edgeEnds Z :=
    lift_levelVerticesMap_comp (P := replacedRows (pinnedPower i X)) unit (d 0) (d 1)
  have hθU : levelVerticesMap ((replacedRowsUnit (pinnedPower i X)).app q₀ ⊗ₘ
      (replacedRowsUnit (pinnedPower i X)).app q₀) ≫ U₀ = θ₀ := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_
    rfl
  have hZE := isPullback_edgesBetween (X := Z) ((u.app q₀).app _ x.1) ((u.app q₀).app _ y.1)
  have hc : (levelVerticesMap (pullback.fst (replacedPair i k X) (replacedPoints x y)) ≫
        unit.app q₁) ≫ edgeEnds Z =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (X := Δ[0]) P := by
    have vc : ∀ {A B C : SimplicialSpace.{u}} (F : A ⟶ B) (G : B ⟶ C),
        levelVerticesMap (F ≫ G) = levelVerticesMap F ≫ levelVerticesMap G :=
      fun F G ↦ Functor.whiskerRight_comp F G _
    have e₀ : levelVerticesMap (pullback.fst (replacedPair i k X) (replacedPoints x y)) ≫
        levelVerticesMap (replacedPair i k X) =
        levelVerticesMap (pullback.snd (replacedPair i k X) (replacedPoints x y)) ≫
          levelVerticesMap (pinnedPoints i k X x y) ≫
            levelVerticesMap ((replacedRowsUnit (pinnedPower i X)).app q₀ ⊗ₘ
              (replacedRowsUnit (pinnedPower i X)).app q₀) :=
      ((vc _ _).symm.trans (congrArg levelVerticesMap pullback.condition)).trans
        ((vc _ _).trans (congrArg (_ ≫ ·) (vc _ _)))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hU.symm).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ U₀) e₀)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hθU).trans hpoints))).trans ?_)
    rw [SSet.comp_const, SSet.comp_const, SSet.comp_const]
  refine ⟨hZE.lift _ _ hc, hZE.lift_fst _ _ _, ?_⟩
  have := fibration_levelVerticesMap_pinnedPair i k X hS
  have := kanComplex_levelVertices_pinnedPower hS q₀
  have : SSet.KanComplex (Z _⦋0⦌) := (isInjectivelyFibrant_stage hX hS).kanComplex_obj q₀
  have : SSet.KanComplex (Z _⦋0⦌ ⊗ Z _⦋0⦌) := kanComplex_tensor
  have : SSet.KanComplex
      (levelVertices ((pinnedPower i X).obj q₀ ⊗ (pinnedPower i X).obj q₀)) :=
    @kanComplex_tensor ((pinnedPower i X).obj q₀).levelVertices
      ((pinnedPower i X).obj q₀).levelVertices _ _
  have := hZ.fibration_edgeEnds
  have := kanComplex_point.{u}
  have : IsIso (SSet.stdSimplex.isTerminalObj₀.from SimplicialSpace.point.{u}.levelVertices) :=
    ⟨SSet.const PUnit.unit, SSet.hom_ext fun _ ↦ rfl,
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have : SSet.KanComplex SimplicialSpace.point.{u}.levelVertices :=
    kanComplex_of_iso (asIso (SSet.stdSimplex.isTerminalObj₀.from _)).symm
  have sq : IsPullback
      (levelVerticesMap (pullback.fst (pinnedPair i k X) (pinnedPoints i k X x y)))
      (levelVerticesMap (pullback.snd (pinnedPair i k X) (pinnedPoints i k X x y)))
      (levelVerticesMap (pinnedPair i k X)) (levelVerticesMap (pinnedPoints i k X x y)) :=
    (IsPullback.of_hasPullback _ _).map verticesFunctor.{u}
  have hfst : levelVerticesMap (toReplacedFibre x y) ≫
      levelVerticesMap (pullback.fst (replacedPair i k X) (replacedPoints x y)) ≫ unit.app q₁ =
      levelVerticesMap (pullback.fst (pinnedPair i k X) (pinnedPoints i k X x y)) ≫ θ.app q₁ :=
    SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun w ↦
      congrArg (fun z ↦ (unit.app q₁).app l z) (ConcreteCategory.congr_hom (NatTrans.congr_app
        (NatTrans.congr_app (pullback.lift_fst _ _ _ :
          toReplacedFibre x y ≫ pullback.fst (replacedPair i k X) (replacedPoints x y) = _) l)
            (op ⦋0⦌)) w)
  have hφ : IsWeakEquivalence (levelVerticesMap (toReplacedFibre x y) ≫ hZE.lift _ _ hc) :=
    isWeakEquivalence_of_isPullback_map sq hZE
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hZE.lift_fst _ _ _)).trans hfst))
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) hθ hpoints
      (isLevelwiseWeakEquivalence_pinnedVerticesToStage hX hS q₁)
      (IsWeakEquivalence.of_isIso _)
      ((isLevelwiseWeakEquivalence_pinnedVerticesToStage hX hS q₀).tensorHom
        (isLevelwiseWeakEquivalence_pinnedVerticesToStage hX hS q₀))
  have : SSet.KanComplex (pullback (pinnedPair i k X) (pinnedPoints i k X x y)).levelVertices :=
    have : Fibration
        (levelVerticesMap (pullback.snd (pinnedPair i k X) (pinnedPoints i k X x y))) :=
      (SSet.modelCategoryQuillen.fibration_iff _).2 (MorphismProperty.of_isPullback sq
        ((SSet.modelCategoryQuillen.fibration_iff _).1
          (fibration_levelVerticesMap_pinnedPair i k X hS)))
    isFibrant_of_fibration
      (levelVerticesMap (pullback.snd (pinnedPair i k X) (pinnedPoints i k X x y)))
  exact (IsWeakEquivalence.comp_iff_right (isWeakEquivalence_levelVerticesMap
    (isDiscretelyFibrant_pinnedFibre hX x y) (isDiscretelyFibrant_replacedFibre x y hX)
    (isLevelwiseWeakEquivalence_toReplacedFibre x y hX))).1 hφ

end

/-- An extension of the map to the stage of a direction is fully faithful along it. -/
theorem isWeakEquivalence_edgesBetweenMap_toStage_extension (hX : IsInjectivelyFibrant X)
    (hN : X.IsNFoldSegalSpace) {u : X ⟶ stage i X} (hu : pinnedEndsι i X ≫ u = toStage i X)
    (x y : ((pinnedEnds i X).obj (op ((directionFunctor i k).obj ⦋0⦌))) _⦋0⦌) :
    IsWeakEquivalence (edgesBetweenMap
      (Functor.whiskerLeft (directionFunctor i k).op u :
        X.direction i k ⟶ (stage i X).direction i k) x.1 y.1) := by
  let j : (edgesBetween (X := X.direction i k) x.1 y.1 : SSet.{u}) ⟶
      (pinnedEnds i X).obj (op ((directionFunctor i k).obj ⦋1⦌)) :=
    SSet.Subcomplex.homOfLE (edgesBetween_le_pinnedLevel x y)
  have hj : j ≫ (pinnedEndsι i X).app _ = (edgesBetween (X := X.direction i k) x.1 y.1).ι :=
    SSet.Subcomplex.homOfLE_ι _
  have : SSet.KanComplex (edgesBetween (X := X.direction i k) x.1 y.1 : SSet.{u}) :=
    (isDiscretelyFibrant_direction hX i k).kanComplex_edgesBetween _ _
  obtain ⟨h, hh, hhw⟩ := exists_powers_toReplacedFibre x y hX hN j hj
  obtain ⟨κ, hκ, hκw⟩ := exists_replacedFibre_toEdges x y hX hN hu
  have key : edgesBetweenMap (Functor.whiskerLeft (directionFunctor i k).op u :
      X.direction i k ⟶ (stage i X).direction i k) x.1 y.1 = constantVertexMap h ≫ κ := by
    refine (cancel_mono (edgesBetween (X := (stage i X).direction i k) _ _).ι).1 ?_
    refine (edgesBetweenMap_ι _ _ _).trans (Eq.trans ?_
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hκ)).symm)
    refine (congrArg (· ≫ u.app _) hj.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (j ≫ ·) (NatTrans.congr_app hu _)).trans ?_))
    have e : constantVertexMap h ≫ levelVerticesMap (pullback.fst _ _) =
        j ≫ constantVertexMap ((coherentPowers (pinnedSelf i X)).app _) :=
      (congrArg constantVertexMap hh).trans (constantVertexMap_map j _)
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e.symm)).trans (Category.assoc _ _ _)
  rw [key]
  exact (isWeakEquivalence_constantVertexMap _
    (isDiscretelyFibrant_replacedFibre x y hX) hhw).comp hκw

end Canon.MultiSimplicialSpace
