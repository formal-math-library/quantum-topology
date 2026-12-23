import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.InvertibleObjects
import Canon.Lemmas.StatementNotions.Supercohomology.PassageContexts
import Canon.Lemmas.StatementNotions.Supercohomology.Towers

/-!
# Passages of enlarged contexts

Let the enlargements `L T` of contexts have endomorphisms `κ` of order two with a passage past all
1-morphisms.  Then `L` sends morphisms with signs to morphisms that keep the passages: `(Φ, p)` is
sent to `L Φ` followed by the conjugation by `κ ^ p`.

## Main definitions

* `StatementNotions.EnlargedPassages L w`: passages of the enlarged contexts.
* `StatementNotions.EnlargedPassages.toPseudofunctor`: the functor of towers with signs.
-/

universe w u v₁ u₁

open CategoryTheory Simplicial Opposite HigherCat HigherFusion
open FurtherProofs.MultifusionClassification (InvolutiveCat BimoduleContext)

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι}

/-- Inner automorphisms are weak equivalences. -/
theorem Gauge.isWeakEquivalence_inner (g : Gauge D) :
    LinearGrayCat.Functor.IsWeakEquivalence g.inner := by
  have he {i : ι} {x y : D.hom i i} (h : D.tensor x y = D.unit i) :
      Bicategory.IsEquivalence (eqToHom h) := CoherentSections.isEquivalence_eqToHom h
  have he' {i : ι} {x y : D.hom i i} (h : D.tensor x y = D.unit i) :
      Bicategory.IsEquivalence (eqToHom h.symm) := CoherentSections.isEquivalence_eqToHom h.symm
  refine MultifusionClassification.isWeakEquivalence_of_surjective (fun i j y =>
    ⟨D.tensor (D.tensor (g.inv i) y) (g.obj j), ?_⟩) fun i j x y => ?_
  · change D.tensor (D.tensor (g.obj i) (D.tensor (D.tensor (g.inv i) y) (g.obj j))) (g.inv j) = y
    rw [D.tensor_assoc, D.tensor_assoc, D.tensor_assoc, g.obj_inv, D.tensor_unit, ← D.tensor_assoc,
      g.obj_inv, D.unit_tensor]
  · have := (MultifusionClassification.isEquivalence_left_of_invertible (l := j) (he (g.inv_obj i))
      (he' (g.obj_inv i))).1 x y
    have := (MultifusionClassification.isEquivalence_right_of_invertible (l := i) (he (g.obj_inv j))
      (he' (g.inv_obj j))).1 (D.tensor (g.obj i) x) (D.tensor (g.obj i) y)
    exact inferInstanceAs
      (((D.left (g.obj i)).map x y) ⋙ ((D.right (g.inv j)).map _ _)).IsEquivalence

end FurtherProofs.GrayCategories

noncomputable section

namespace StatementNotions

open FurtherProofs.GrayCategories (Gauge)
open FurtherProofs.EmergentFermions (FermionLines)
open FurtherProofs RelativeProduct

namespace KappaPassage

variable {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E]
  [MonoidalCategory E] [BraidedCategory E] {Y Y' : CentralCat.{0, u} ℂ ι E} {F : FermionLines E}
  {w : ℂ} (P : KappaPassage Y F w)

/-- The conjugation by the powers `κ ^ p`. -/
def conj (p : ι → ZMod 2) : Y ⟶ Y := inner Y (P.gauge p)

theorem conj_zero : P.conj 0 = 𝟙 Y :=
  (congrArg (inner Y) (Gauge.power_zero _)).trans (inner_one Y)

theorem conj_add (p q : ι → ZMod 2) : P.conj (p + q) = P.conj p ≫ P.conj q := by
  rw [add_comm]
  exact (congrArg (inner Y) (Gauge.power_add _ q p)).trans (inner_mul Y _ _)

theorem IsMap.conj_comp {P : KappaPassage Y F w} {P' : KappaPassage Y' F w} {q : ι → ZMod 2}
    {Φ : Y ⟶ Y'} (h : P.IsMap q P' Φ) (p : ι → ZMod 2) : P.conj p ≫ Φ = Φ ≫ P'.conj p :=
  (inner_comp Y _ Φ).trans (congrArg (Φ ≫ inner Y' ·) (Gauge.map_power _ _ _ h.kappa p))

theorem IsMap.comp_conj {P : KappaPassage Y F w} {P' : KappaPassage Y' F w} {Φ : Y ⟶ Y'}
    (h : P.IsMap 0 P' Φ) (p : ι → ZMod 2) : P.IsMap p P' (Φ ≫ P'.conj p) := by
  have h' := h.comp (P'.isMap_inner p)
  rwa [zero_add] at h'

end KappaPassage

variable {w : ℂ} {m n : SimplexCategoryᵒᵖ}

/-- The linear Gray category of a context. -/
abbrev centralOf (X : (invertibleContexts.obj n).carrier) :=
  (X.1 : BimoduleContext ℂ n.unop.len).toCentralCat

/-- Passages of enlarged contexts that are kept by the enlargements of morphisms and by restriction,
such that the enlarged parity followed by the conjugation by `κ` is the parity. -/
structure EnlargedPassages (L : SimplicialEnlargement invertibleContexts) (w : ℂ) where
  /-- The passage. -/
  passage {n : SimplexCategoryᵒᵖ} (X : (invertibleContexts.obj n).carrier) :
    KappaPassage (centralOf ((L.functor n).obj X)) superLines w
  /-- The enlargements of morphisms keep the passages. -/
  isMap {n : SimplexCategoryᵒᵖ} {X Y : (invertibleContexts.obj n).carrier} (f : X ⟶ Y) :
    (passage X).IsMap 0 (passage Y) ((L.functor n).map f).1.1
  /-- Restriction keeps the passages. -/
  isMap_restrict {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n) (X : (invertibleContexts.obj m).carrier) :
    (passage ((invertibleContexts.map φ).1.obj X)).IsMap 0
      ((passage X).reindex φ.unop.toOrderHom) ((L.restrict φ).hom.app X).1.1
  /-- The enlarged parity followed by the conjugation is the parity. -/
  parity {n : SimplexCategoryᵒᵖ} (X : (invertibleContexts.obj n).carrier) :
    ((L.functor n).map ((invertibleContexts.obj n).involution.app X)).1.1 ≫ (passage X).conj 1 =
      ((invertibleContexts.obj n).involution.app ((L.functor n).obj X)).1.1

namespace EnlargedPassages

variable {L : SimplicialEnlargement invertibleContexts} (P : EnlargedPassages L w)

/-- The conjugation by the powers `κ ^ p`. -/
def conj (X : (invertibleContexts.obj n).carrier) (p : Fin (n.unop.len + 1) → ZMod 2) :
    (L.functor n).obj X ⟶ (L.functor n).obj X :=
  ⟨⟨(P.passage X).conj p, Gauge.isWeakEquivalence_inner _⟩⟩

theorem conj_zero (X : (invertibleContexts.obj n).carrier) : P.conj X 0 = 𝟙 _ :=
  ObjectProperty.hom_ext _ (Subtype.ext (P.passage X).conj_zero)

theorem conj_add (X : (invertibleContexts.obj n).carrier) (p q : Fin (n.unop.len + 1) → ZMod 2) :
    P.conj X (p + q) = P.conj X p ≫ P.conj X q :=
  ObjectProperty.hom_ext _ (Subtype.ext ((P.passage X).conj_add p q))

theorem conj_naturality {X Y : (invertibleContexts.obj n).carrier} (f : X ⟶ Y)
    (p : Fin (n.unop.len + 1) → ZMod 2) :
    P.conj X p ≫ (L.functor n).map f = (L.functor n).map f ≫ P.conj Y p :=
  ObjectProperty.hom_ext _ (Subtype.ext ((P.isMap f).conj_comp p))

theorem restrict_conj (φ : m ⟶ n) (X : (invertibleContexts.obj m).carrier)
    (p : Fin (m.unop.len + 1) → ZMod 2) :
    P.conj ((invertibleContexts.map φ).1.obj X) (p ∘ φ.unop.toOrderHom) ≫
        (L.restrict φ).hom.app X =
      (L.restrict φ).hom.app X ≫ (invertibleContexts.map φ).1.map (P.conj X p) :=
  ObjectProperty.hom_ext _ (Subtype.ext ((P.isMap_restrict φ X).conj_comp _))

/-- The enlargement of a morphism with signs. -/
def map {X Y : (invertibleContexts.obj n).carrier} (f : X ⟶ Y) (p : Fin (n.unop.len + 1) → ZMod 2) :
    (L.functor n).obj X ⟶ (L.functor n).obj Y :=
  (L.functor n).map f ≫ P.conj Y p

theorem map_zero {X Y : (invertibleContexts.obj n).carrier} (f : X ⟶ Y) :
    P.map f 0 = (L.functor n).map f := by
  rw [map, conj_zero, Category.comp_id]

theorem map_comp {X Y Z : (invertibleContexts.obj n).carrier} (f : X ⟶ Y) (g : Y ⟶ Z)
    (p q : Fin (n.unop.len + 1) → ZMod 2) : P.map (f ≫ g) (p + q) = P.map f p ≫ P.map g q := by
  rw [map, map, map, CategoryTheory.Functor.map_comp, conj_add, Category.assoc, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← Category.assoc, ← Category.assoc, conj_naturality]

theorem restrict_map (φ : m ⟶ n) {X Y : (invertibleContexts.obj m).carrier} (f : X ⟶ Y)
    (p : Fin (m.unop.len + 1) → ZMod 2) :
    P.map ((invertibleContexts.map φ).1.map f) (p ∘ φ.unop.toOrderHom) ≫ (L.restrict φ).hom.app Y =
      (L.restrict φ).hom.app X ≫ (invertibleContexts.map φ).1.map (P.map f p) := by
  rw [map, map, Category.assoc, restrict_conj, CategoryTheory.Functor.map_comp, ← Category.assoc,
    ← Category.assoc]
  exact congrArg (· ≫ _) ((L.restrict φ).hom.naturality f)

/-- The enlarged context. -/
abbrev enlarge (X : (invertibleContexts.obj n).carrier) : PassageContext w n :=
  ⟨(L.functor n).obj X, P.passage X⟩

/-- The functor on a level. -/
def functor (n : SimplexCategoryᵒᵖ) : Signed L.towers n ⥤ PassageContext w n where
  obj T := P.enlarge (T.base.obj 0)
  map f := ⟨(P.map f.1 f.2, f.2), (P.isMap f.1).comp_conj f.2⟩
  map_id T := Subtype.ext (Prod.ext ((P.map_zero (𝟙 (T.base.obj 0))).trans
    ((L.functor n).map_id _)) rfl)
  map_comp f g := Subtype.ext (Prod.ext (P.map_comp f.1 g.1 f.2 g.2) rfl)

/-- The functors commute with restriction. -/
def restrictIso (φ : m ⟶ n) (T : Signed L.towers m) :
    (P.functor n).obj (((signed L.towers).map φ).1.obj T) ≅
      (PassageContext.restrict φ).obj ((P.functor m).obj T) where
  hom := ⟨((L.restrict φ).hom.app (T.base.obj 0), 0), P.isMap_restrict φ (T.base.obj 0)⟩
  inv := ⟨((L.restrict φ).inv.app (T.base.obj 0), 0), (P.isMap_restrict φ (T.base.obj 0)).inv
    (congrArg (fun f => f.1.1) ((L.restrict φ).hom_inv_id_app (T.base.obj 0)))
    (congrArg (fun f => f.1.1) ((L.restrict φ).inv_hom_id_app (T.base.obj 0)))⟩
  hom_inv_id := Subtype.ext (Prod.ext ((L.restrict φ).hom_inv_id_app (T.base.obj 0)) (add_zero 0))
  inv_hom_id := Subtype.ext (Prod.ext ((L.restrict φ).inv_hom_id_app (T.base.obj 0)) (add_zero 0))

end EnlargedPassages

theorem PassageContext.hom_heq {X Y X' Y' : PassageContext w n} (hX : X = X') (hY : Y = Y')
    {f : X ⟶ Y} {g : X' ⟶ Y'} (h : f.1.1 ≍ g.1.1) (h' : f.1.2 = g.1.2) : f ≍ g := by
  subst hX hY
  exact heq_of_eq (Subtype.ext (Prod.ext (eq_of_heq h) h'))

/-- The enlargement of morphisms with signs of towers. -/
def EnlargedPassages.toPseudofunctor {L : SimplicialEnlargement invertibleContexts}
    (P : EnlargedPassages L w) :
    EquivariantPseudofunctor (signed L.towers) (passageContexts w) where
  functor := P.functor
  map_involution T := Subtype.ext (Prod.ext
    (ObjectProperty.hom_ext _ (Subtype.ext (P.parity (T.base.obj 0)))) rfl)
  restrict φ := NatIso.ofComponents (P.restrictIso φ) fun f =>
    Subtype.ext (Prod.ext (P.restrict_map φ f.1 f.2) ((add_zero _).trans (zero_add _).symm))
  restrict_id {n} T := by
    have e : ((signed L.towers).map (𝟙 n)).1 = 𝟭 _ :=
      congrArg Subtype.val ((signed L.towers).map_id n)
    have e' : ((passageContexts w).map (𝟙 n)).1 = 𝟭 _ :=
      congrArg Subtype.val ((passageContexts w).map_id n)
    exact PassageContext.hom_heq (congrArg (P.functor n).obj (Functor.congr_obj e T))
      (Functor.congr_obj e' _) (L.restrict_id (T.base.obj 0)) rfl
  restrict_comp φ ψ T := by
    have e := congrArg Subtype.val ((signed L.towers).map_comp φ ψ)
    have e' := congrArg Subtype.val ((passageContexts w).map_comp φ ψ)
    exact PassageContext.hom_heq (congrArg (P.functor _).obj (Functor.congr_obj e T))
      (Functor.congr_obj e' _) (L.restrict_comp φ ψ (T.base.obj 0)) (add_zero 0).symm

end StatementNotions
