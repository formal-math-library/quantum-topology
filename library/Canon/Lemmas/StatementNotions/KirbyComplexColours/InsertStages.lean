/-
A sequence put at one place of a tuple, stage by stage.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OtherColours
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Products.Basic

/-!
# A sequence at one place

Putting the stages of a sequence at one place of a tuple commutes with applying a functor to all
entries, and with natural endomorphisms of that functor.  A functor that preserves filtered
colimits in each variable takes the colimit of the sequence at that place to the colimit of its
values at the stages.

## Main definitions

* `FoamCat.KirbyComplexes.insertAt`, `FoamCat.KirbyComplexes.insertStages`.
* `FoamCat.KirbyComplexes.stageColim`, with `stageColimIso`.
-/

noncomputable section

universe w v u v' u'

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Prod

namespace FoamCat.KirbyComplexes

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B] {n : ℕ}
  (i : Fin (n + 1))

/-- An object at the place `i` and `n` objects at the others. -/
abbrev insertAt : (Fin n → A) × A ⥤ (Fin (n + 1) → A) :=
  (otherPlaces A i).prod (𝟭 A) ⋙ colourInsert i

/-- The place among the others. -/
abbrev otherIndex {j : Fin (n + 1)} (h : j ≠ i) : Fin n :=
  (finSuccAboveEquiv i).symm ⟨j, h⟩

/-- At its place the inserted object. -/
def insertAtSelf {j : Fin (n + 1)} (h : j = i) (x : Fin n → A) (a : A) :
    (insertAt i).obj (x, a) j ≅ a :=
  (by
    subst h
    exact (colourInsertEvalSelf j).app ((otherPlaces A j).obj x, a))

/-- It is natural. -/
@[reassoc]
theorem insertAtSelf_naturality {j : Fin (n + 1)} (h : j = i) {x y : Fin n → A} {a b : A}
    (f : x ⟶ y) (g : a ⟶ b) :
    (insertAt i).map (f ×ₘ g) j ≫ (insertAtSelf i h y b).hom =
      (insertAtSelf i h x a).hom ≫ g := by
  subst h
  exact (colourInsertEvalSelf j).hom.naturality ((otherPlaces A j).map f ×ₘ g)

/-- At another place its own object. -/
def insertAtOther {j : Fin (n + 1)} (h : j ≠ i) (x : Fin n → A) (a : A) :
    (insertAt i).obj (x, a) j ≅ x (otherIndex i h) :=
  (colourInsertEvalOther i j h).app ((otherPlaces A i).obj x, a)

/-- It is natural. -/
@[reassoc]
theorem insertAtOther_naturality {j : Fin (n + 1)} (h : j ≠ i) {x y : Fin n → A} {a b : A}
    (f : x ⟶ y) (g : a ⟶ b) :
    (insertAt i).map (f ×ₘ g) j ≫ (insertAtOther i h y b).hom =
      (insertAtOther i h x a).hom ≫ f (otherIndex i h) :=
  (colourInsertEvalOther i j h).hom.naturality ((otherPlaces A i).map f ×ₘ g)

variable (K : A ⥤ B)

/-- Applying a functor to all entries, entry by entry. -/
def insertPiece (x : Fin n → A) {a : A} {b : B} (ε : K.obj a ≅ b) (j : Fin (n + 1)) :
    K.obj ((insertAt i).obj (x, a) j) ≅ (insertAt i).obj (fun l => K.obj (x l), b) j :=
  if h : j = i then
    K.mapIso (insertAtSelf i h x a) ≪≫ ε ≪≫ (insertAtSelf i h (fun l => K.obj (x l)) b).symm
  else
    K.mapIso (insertAtOther i h x a) ≪≫ (insertAtOther i h (fun l => K.obj (x l)) b).symm

/-- It is natural. -/
theorem insertPiece_naturality {x y : Fin n → A} {a a' : A} {b b' : B} (ε : K.obj a ≅ b)
    (ε' : K.obj a' ≅ b') (f : x ⟶ y) (g : a ⟶ a') (g' : b ⟶ b')
    (hg : K.map g ≫ ε'.hom = ε.hom ≫ g') (j : Fin (n + 1)) :
    K.map ((insertAt i).map (f ×ₘ g) j) ≫ (insertPiece i K y ε' j).hom =
      (insertPiece i K x ε j).hom ≫ (insertAt i).map
        ((fun l => K.map (f l) : (fun l => K.obj (x l)) ⟶ fun l => K.obj (y l)) ×ₘ g') j := by
  unfold insertPiece
  split_ifs with h
  · rw [← cancel_mono (insertAtSelf i h (fun l => K.obj (y l)) b').hom]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
      insertAtSelf_naturality, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← K.map_comp_assoc, insertAtSelf_naturality, K.map_comp_assoc, hg]
  · rw [← cancel_mono (insertAtOther i h (fun l => K.obj (y l)) b').hom]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
      insertAtOther_naturality, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← K.map_comp, insertAtOther_naturality, K.map_comp]

/-- A natural endomorphism that is trivial at the inserted object acts on the others alone. -/
theorem app_comp_insertPiece (ν : Fin (n + 1) → (K ⟶ K)) (x : Fin n → A) {a : A} {b : B}
    (ε : K.obj a ≅ b) (hν : (ν i).app a = 𝟙 _) (j : Fin (n + 1)) :
    (ν j).app ((insertAt i).obj (x, a) j) ≫ (insertPiece i K x ε j).hom =
      (insertPiece i K x ε j).hom ≫ (insertAt i).map
        ((fun l => (ν (finSuccAboveEquiv i l).1).app (x l) :
          (fun l => K.obj (x l)) ⟶ fun l => K.obj (x l)) ×ₘ 𝟙 b) j := by
  unfold insertPiece
  split_ifs with h
  · rw [← cancel_mono (insertAtSelf i h (fun l => K.obj (x l)) b).hom]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
      insertAtSelf_naturality, Iso.inv_hom_id, Category.comp_id]
    rw [← (ν j).naturality_assoc, show (ν j).app a = 𝟙 _ by rw [h]; exact hν, Category.id_comp]
  · rw [← cancel_mono (insertAtOther i h (fun l => K.obj (x l)) b).hom]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
      insertAtOther_naturality, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← (ν j).naturality, Equiv.apply_symm_apply]

/-- A natural endomorphism that vanishes at the inserted object vanishes at its place. -/
theorem app_insertAt_self [HasZeroMorphisms B] (γ : K ⟶ K) (x : Fin n → A) {a : A}
    (hγ : γ.app a = 0) : γ.app ((insertAt i).obj (x, a) i) = 0 := by
  have h := γ.naturality (insertAtSelf i rfl x a).hom
  rw [hγ, comp_zero] at h
  rw [← cancel_mono (K.map (insertAtSelf i rfl x a).hom), zero_comp]
  exact h.symm

variable {J : Type w} [Category.{w} J] (S : J ⥤ A) {S' : J ⥤ B}

/-- The stages of a sequence at the place `i`. -/
abbrev insertStages : (Fin n → A) ⥤ J ⥤ (Fin (n + 1) → A) :=
  Functor.curry.obj ((𝟭 (Fin n → A)).prod S ⋙ insertAt i)

variable {S}

/-- Applying a functor to all entries commutes with inserting, stage by stage. -/
def insertStagesIso (e : S ⋙ K ≅ S') :
    insertStages i S ⋙ (Functor.whiskeringRight J _ _).obj (Functor.pi fun _ : Fin (n + 1) => K) ≅
      Functor.pi (fun _ : Fin n => K) ⋙ insertStages i S' :=
  NatIso.ofComponents
    (fun x => NatIso.ofComponents (fun l => Pi.isoMk (insertPiece i K x (e.app l)))
      fun {l l'} g => funext fun j =>
        (insertPiece_naturality i K (e.app l) (e.app l') (𝟙 x) (S.map g) (S'.map g)
          (e.hom.naturality g) j).trans (congrArg (_ ≫ ·)
            (congrFun (congrArg (fun t => (insertAt i).map (t ×ₘ S'.map g))
              (funext fun l => K.map_id (x l))) j)))
    fun {_ _} f => NatTrans.ext <| funext fun l => funext fun j =>
      (insertPiece_naturality i K (e.app l) (e.app l) f (S.map (𝟙 l)) (S'.map (𝟙 l))
        (e.hom.naturality (𝟙 l)) j)

section Colimit

variable {D : Type*} [Category.{0} D] {C : Type*} [Category.{0} C] {M : Type*} [Category.{0} M]

/-- The colimit of a functor at the stages, naturally in the other entries. -/
abbrev stageColim (S : ℕ ⥤ C) (G : (Fin (n + 1) → C) ⥤ Ind D) : (Fin n → C) ⥤ Ind D :=
  insertStages i S ⋙ (Functor.whiskeringRight ℕ _ _).obj G ⋙ colim

variable (S : ℕ ⥤ C) (K : C ⥤ M) [HasColimit (S ⋙ K)]
  {Ψ : (Fin (n + 1) → M) ⥤ Ind D} {G : (Fin (n + 1) → C) ⥤ Ind D}

/-- The functor of one entry at the place `i`. -/
abbrev stageLine (Ψ : (Fin (n + 1) → M) ⥤ Ind D) (Y : Fin n → M) : M ⥤ Ind D :=
  Prod.sectR ((otherPlaces M i).obj Y) M ⋙ colourInsert i ⋙ Ψ

omit [Category.{0} C] [Category.{0} M] in
/-- A square of a functor followed by a transformation. -/
theorem map_comp_naturality {P Q R : Type*} [Category P] [Category Q] [Category R] {F : P ⥤ Q}
    {Ψ : Q ⥤ R} {G : P ⥤ R} (t : F ⋙ Ψ ⟶ G) {a b : P} (m : a ⟶ b) {u v : Q} {φ : u ⟶ v}
    {β : v ⟶ F.obj b} {α : u ⟶ F.obj a} (h : φ ≫ β = α ≫ F.map m) :
    Ψ.map φ ≫ Ψ.map β ≫ t.app b = (Ψ.map α ≫ t.app a) ≫ G.map m := by
  rw [← Ψ.map_comp_assoc, h, Ψ.map_comp_assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (t.naturality m)

/-- Its values at the stages. -/
def stageDiagramIso (t : Functor.pi (fun _ : Fin (n + 1) => K) ⋙ Ψ ≅ G) (X : Fin n → C) :
    (S ⋙ K) ⋙ stageLine i Ψ (fun l => K.obj (X l)) ≅
      (insertStages i S).obj X ⋙ G :=
  NatIso.ofComponents
    (fun l => Ψ.mapIso (((insertStagesIso i K (Iso.refl (S ⋙ K))).app X).app l).symm ≪≫ t.app _)
    fun {l l'} g => by
      refine map_comp_naturality t.hom (((insertStages i S).obj X).map g)
        (Eq.trans ?_ (((insertStagesIso i K (Iso.refl (S ⋙ K))).app X).inv.naturality g))
      exact congrArg (· ≫ _) (congrArg (colourInsert i).map
        (Prod.ext (funext fun _ => rfl) rfl))

/-- **The colimit of the sequence at the place `i` gives the colimit at the stages.** -/
def stageColimIso
    (hΨ : ∀ Y, PreservesFilteredColimitsOfSize.{0, 0}
      (Prod.sectR Y M ⋙ colourInsert i ⋙ Ψ))
    (t : Functor.pi (fun _ : Fin (n + 1) => K) ⋙ Ψ ≅ G) :
    Functor.pi (fun _ : Fin n => K) ⋙ otherPlaces M i ⋙
        Prod.sectL ({j : Fin (n + 1) // j ≠ i} → M) (colimit (S ⋙ K)) ⋙ colourInsert i ⋙ Ψ ≅
      stageColim i S G :=
  haveI (Y : Fin n → M) : PreservesColimit (S ⋙ K) (stageLine i Ψ Y) :=
    ((hΨ ((otherPlaces M i).obj Y)).preserves_filtered_colimits ℕ).preservesColimit
  NatIso.ofComponents
    (fun X => preservesColimitIso (stageLine i Ψ fun l => K.obj (X l)) (S ⋙ K) ≪≫
      HasColimit.isoOfNatIso (stageDiagramIso i S K t X))
    fun {X Y} f => by
      have hxy : ∀ Y : Fin n → C, ∀ l, (stageLine i Ψ fun l => K.obj (Y l)).map
            (colimit.ι (S ⋙ K) l) ≫
          (preservesColimitIso (stageLine i Ψ fun l => K.obj (Y l)) (S ⋙ K) ≪≫
            HasColimit.isoOfNatIso (stageDiagramIso i S K t Y)).hom =
          (stageDiagramIso i S K t Y).hom.app l ≫
            colimit.ι ((insertStages i S).obj Y ⋙ G) l := by
        intro Y l
        rw [Iso.trans_hom, ι_preservesColimitIso_hom_assoc, HasColimit.isoOfNatIso_ι_hom]
      refine (isColimitOfPreserves (stageLine i Ψ fun l => K.obj (X l))
        (colimit.isColimit (S ⋙ K))).hom_ext fun l => ?_
      let push : (colourInsert i ⋙ Ψ).obj (((otherPlaces M i).obj fun l => K.obj (X l)),
            (S ⋙ K).obj l) ⟶
          (colourInsert i ⋙ Ψ).obj (((otherPlaces M i).obj fun l => K.obj (Y l)), (S ⋙ K).obj l) :=
        (colourInsert i ⋙ Ψ).map
          ((otherPlaces M i).map ((Functor.pi fun _ : Fin n => K).map f) ×ₘ 𝟙 _)
      have swap : (stageLine i Ψ fun l => K.obj (X l)).map (colimit.ι (S ⋙ K) l) ≫
          (Functor.pi (fun _ : Fin n => K) ⋙ otherPlaces M i ⋙
            Prod.sectL ({j : Fin (n + 1) // j ≠ i} → M) (colimit (S ⋙ K)) ⋙
              colourInsert i ⋙ Ψ).map f =
          push ≫ (stageLine i Ψ fun l => K.obj (Y l)).map (colimit.ι (S ⋙ K) l) := by
        refine ((colourInsert i ⋙ Ψ).map_comp _ _).symm.trans ?_
        refine Eq.trans ?_ ((colourInsert i ⋙ Ψ).map_comp _ _)
        exact congrArg (colourInsert i ⋙ Ψ).map
          (Prod.ext (funext fun _ => (Category.id_comp _).trans (Category.comp_id _).symm)
            ((Category.comp_id _).trans (Category.id_comp _).symm))
      have diag : push ≫ (stageDiagramIso i S K t Y).hom.app l =
          (stageDiagramIso i S K t X).hom.app l ≫ G.map (((insertStages i S).map f).app l) := by
        refine map_comp_naturality t.hom (((insertStages i S).map f).app l)
          (Eq.trans ?_ (congrArg (fun α => α.app l)
            ((insertStagesIso i K (Iso.refl (S ⋙ K))).inv.naturality f)))
        exact congrArg (· ≫ _) (congrArg (colourInsert i).map
          (Prod.ext rfl ((S ⋙ K).map_id l).symm))
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) swap).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (push ≫ ·) (hxy Y l)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) diag).trans ?_)
      refine Eq.trans ?_ ((congrArg (· ≫ _) (hxy X l)).symm.trans (Category.assoc _ _ _))
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (_ ≫ ·) (ι_colimMap (Functor.whiskerRight ((insertStages i S).map f) G) l).symm

end Colimit

end FoamCat.KirbyComplexes

end
