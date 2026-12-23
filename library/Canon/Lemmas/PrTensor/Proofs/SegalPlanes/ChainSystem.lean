/-
Categories on chains that are determined by the steps.
-/
import Canon.Lemmas.PrTensor.Proofs.SegalPlanes.Collage
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Categories on chains that are determined by the steps
-/

noncomputable section

open CategoryTheory Canon

namespace BraidedDualizability.TensModel

universe v u

variable {k : Type u} [Field k] {P : Type} [Preorder P]

/-- Categories on the chains of elements of a preorder with restriction functors, such that the
category on a chain is equivalent to the product of the cells of `B` over its steps and restriction
composes the cells. -/
structure ChainSystem (B : PreCollage k P) where
  /-- The category on a chain. -/
  obj : ∀ {r : ℕ}, (Fin (r + 1) →o P) → Type v
  /-- Its morphisms. -/
  [category : ∀ {r : ℕ} (x : Fin (r + 1) →o P), Category.{u} (obj x)]
  /-- Restriction along a monotone map. -/
  map : ∀ {r q : ℕ} (x : Fin (r + 1) →o P) (t : Fin (q + 1) →o Fin (r + 1)),
    obj x ⥤ obj (x.comp t)
  /-- Restriction along a composite. -/
  mapComp : ∀ {r q s : ℕ} (x : Fin (r + 1) →o P) (t : Fin (q + 1) →o Fin (r + 1))
    (t' : Fin (s + 1) →o Fin (q + 1)), map x t ⋙ map (x.comp t) t' ≅ map x (t.comp t')
  /-- The comparisons for composites are associative. -/
  mapComp_assoc : ∀ {r q s m : ℕ} (x : Fin (r + 1) →o P) (t : Fin (q + 1) →o Fin (r + 1))
    (t' : Fin (s + 1) →o Fin (q + 1)) (t'' : Fin (m + 1) →o Fin (s + 1)) (V : obj x),
    (map _ t'').map ((mapComp x t t').hom.app V) ≫ (mapComp x (t.comp t') t'').hom.app V =
      (mapComp (x.comp t) t' t'').hom.app ((map x t).obj V) ≫
        (mapComp x t (t'.comp t'')).hom.app V
  /-- The cell of an object over a chain of two elements. -/
  cell : ∀ x : Fin 2 →o P, obj x ⥤ B.Cell (x 0) (x 1) (x.monotone (by decide))
  /-- The cells over a chain of three elements are composites. -/
  compIso : ∀ (x : Fin 3 →o P) (V : obj x),
    B.mul (x.monotone le₀₁) (x.monotone le₁₂)
        ((cell _).obj ((map x (chain₁ le₀₁)).obj V))
        ((cell _).obj ((map x (chain₁ le₁₂)).obj V)) ≅
      (cell _).obj ((map x (chain₁ le₀₂)).obj V)
  /-- The comparisons of the composites are natural. -/
  compIso_naturality : ∀ (x : Fin 3 →o P) {V V' : obj x} (f : V ⟶ V'),
    bimap (B.comp (x.monotone le₀₁)
          (x.monotone le₁₂))
        ((cell _).map ((map x (chain₁ le₀₁)).map f))
        ((cell _).map ((map x (chain₁ le₁₂)).map f)) ≫
          (compIso x V').hom =
      (compIso x V).hom ≫ (cell _).map ((map x (chain₁ le₀₂)).map f)
  /-- The cell over a constant chain is the unit. -/
  unitIso : ∀ (x : Fin 1 →o P) (V : obj x),
    B.unit (x 0) ≅ (cell _).obj ((map x (chain₁ (le_refl (0 : Fin 1)))).obj V)
  /-- The comparisons of the units are natural. -/
  unitIso_naturality : ∀ (x : Fin 1 →o P) {V V' : obj x} (f : V ⟶ V'),
    (unitIso x V).hom ≫ (cell _).map ((map x (chain₁ (le_refl (0 : Fin 1)))).map f) =
      (unitIso x V').hom
  /-- Every family of cells over the steps is that of an object. -/
  exists_obj : ∀ {r : ℕ} (x : Fin (r + 1) →o P)
    (c : ∀ s : Fin r, B.Cell (x s.castSucc) (x s.succ) (x.monotone Fin.castSucc_lt_succ.le)),
    ∃ V : obj x, ∀ s, Nonempty (c s ≅
      (cell _).obj ((map x (chain₁ (Fin.castSucc_lt_succ (i := s)).le)).obj V))
  /-- Every family of morphisms of cells over the steps is that of a morphism. -/
  exists_hom : ∀ {r : ℕ} (x : Fin (r + 1) →o P) {V V' : obj x}
    (f : ∀ s : Fin r, (cell _).obj ((map x (chain₁ (Fin.castSucc_lt_succ (i := s)).le)).obj V) ⟶
      (cell _).obj ((map x (chain₁ (Fin.castSucc_lt_succ (i := s)).le)).obj V')),
    ∃ φ : V ⟶ V', ∀ s,
      (cell _).map ((map x (chain₁ (Fin.castSucc_lt_succ (i := s)).le)).map φ) = f s
  /-- Morphisms with the same morphisms of cells over the steps are equal. -/
  hom_ext : ∀ {r : ℕ} (x : Fin (r + 1) →o P) {V V' : obj x} {φ ψ : V ⟶ V'},
    (∀ s : Fin r, (cell _).map ((map x (chain₁ (Fin.castSucc_lt_succ (i := s)).le)).map φ) =
      (cell _).map ((map x (chain₁ (Fin.castSucc_lt_succ (i := s)).le)).map ψ)) → φ = ψ

namespace ChainSystem

instance {B : PreCollage k P} (T : ChainSystem.{v} B) {r : ℕ} (x : Fin (r + 1) →o P) :
    Category.{u} (T.obj x) :=
  T.category x

/-- A functor keeps the equality of two composites of two morphisms. -/
theorem map_comp_eq {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {a b c d : C} {e : D}
    {p : a ⟶ b} {q : b ⟶ d} {p' : a ⟶ c} {q' : c ⟶ d} (h : p ≫ q = p' ≫ q') (r : F.obj d ⟶ e) :
    F.map p ≫ F.map q ≫ r = F.map p' ≫ F.map q' ≫ r := by
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, h]

/-- A morphism that is moved along two isomorphisms and back. -/
theorem inv_comp_hom_comp {C : Type*} [Category C] {a b c d : C} (e : a ≅ b) (f : b ⟶ c)
    (e' : d ≅ c) : e.inv ≫ (e.hom ≫ f ≫ e'.inv) ≫ e'.hom = f := by
  simp

variable {B : PreCollage k P} (T : ChainSystem.{v} B) {r q s : ℕ} {x : Fin (r + 1) →o P}

/-- The cells of an object are those of a point without constraints. -/
structure Presents (V : T.obj x) (w : PrePoint B x) where
  /-- The cells agree. -/
  iso : ∀ f : Fin 2 →o Fin (r + 1),
    (T.cell _).obj ((T.map x f).obj V) ≅ w.cell (f 0) (f 1) (f.monotone (by decide))

namespace Presents

variable {T} {V V' : T.obj x} {w w' : PrePoint B x}

/-- The cells of a restriction. -/
def face (κ : T.Presents V w) (f : Fin (q + 1) →o Fin (r + 1)) (g : Fin 2 →o Fin (q + 1)) :
    (T.cell _).obj ((T.map _ g).obj ((T.map x f).obj V)) ≅
      w.cell (f (g 0)) (f (g 1)) (f.monotone (g.monotone (by decide))) :=
  (T.cell _).mapIso ((T.mapComp x f g).app V) ≪≫ κ.iso (f.comp g)

/-- The comparisons for composites and units agree. -/
structure IsPoint (κ : T.Presents V w) : Prop where
  /-- The composites agree. -/
  comp : ∀ f : Fin 3 →o Fin (r + 1),
    (T.compIso _ ((T.map x f).obj V)).hom ≫
        (κ.face f (chain₁ le₀₂)).hom =
      w.star (f.monotone le₀₁) (f.monotone le₁₂)
        (κ.face f (chain₁ le₀₁)).hom
        (κ.face f (chain₁ le₁₂)).hom
  /-- The units agree. -/
  unit : ∀ f : Fin 1 →o Fin (r + 1),
    (T.unitIso _ ((T.map x f).obj V)).hom ≫ (κ.face f (chain₁ (le_refl (0 : Fin 1)))).hom =
      (w.unitIso (f 0)).hom

/-- The restriction of an object has the cells of the restriction of the point. -/
def restrict (κ : T.Presents V w) (t : Fin (q + 1) →o Fin (r + 1)) :
    T.Presents ((T.map x t).obj V) (w.restrict t) where
  iso f := κ.face t f

theorem restrict_face (κ : T.Presents V w) (t : Fin (q + 1) →o Fin (r + 1))
    (f : Fin (s + 1) →o Fin (q + 1)) (g : Fin 2 →o Fin (s + 1)) :
    ((κ.restrict t).face f g).hom =
      (T.cell _).map ((T.map _ g).map ((T.mapComp x t f).hom.app V)) ≫
        (κ.face (t.comp f) g).hom := by
  exact map_comp_eq (T.cell _) (T.mapComp_assoc x t f g V).symm (κ.iso (t.comp (f.comp g))).hom

theorem IsPoint.restrict {κ : T.Presents V w} (hκ : κ.IsPoint) (t : Fin (q + 1) →o Fin (r + 1)) :
    (κ.restrict t).IsPoint where
  comp f := by
    have e := T.compIso_naturality _ ((T.mapComp x t f).hom.app V)
    have e' := hκ.comp (t.comp f)
    rw [restrict_face, restrict_face, restrict_face]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e').trans (PrePoint.bimap_star
        (w := w) (s := t (f 0)) (t := t (f 1)) (u := t (f 2)) _ _ _ _))))
  unit f := by
    have e := T.unitIso_naturality _ ((T.mapComp x t f).hom.app V)
    have e' := hκ.unit (t.comp f)
    rw [restrict_face]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans e')

end Presents

variable {T} in
/-- The cell over a monotone map from two elements depends on its values only. -/
theorem nonempty_cell_iso (V : T.obj x) (f : Fin 2 →o Fin (r + 1)) : ∀ h : f 0 ≤ f 1,
    Nonempty ((T.cell _).obj ((T.map x f).obj V) ≅
      (T.cell (x.comp (chain₁ h))).obj ((T.map x (chain₁ h)).obj V)) := by
  rw [← chain₁_eta f (f.monotone (by decide))]
  exact fun h => ⟨Iso.refl _⟩

/-- The comparison of the cells over a monotone map and over its values. -/
def cellIso (V : T.obj x) (f : Fin 2 →o Fin (r + 1)) (h : f 0 ≤ f 1) :
    (T.cell _).obj ((T.map x f).obj V) ≅
      (T.cell (x.comp (chain₁ h))).obj ((T.map x (chain₁ h)).obj V) :=
  (nonempty_cell_iso V f h).some

/-- The cell of an object over the restriction of a restriction. -/
def faceIso (V : T.obj x) (f : Fin (q + 1) →o Fin (r + 1)) {i j : Fin (q + 1)} (h : i ≤ j) :
    (T.cell _).obj ((T.map _ (chain₁ h)).obj ((T.map x f).obj V)) ≅
      (T.cell (x.comp (chain₁ (f.monotone h)))).obj ((T.map x (chain₁ (f.monotone h))).obj V) :=
  (T.cell _).mapIso ((T.mapComp x f (chain₁ h)).app V) ≪≫
    T.cellIso V (f.comp (chain₁ h)) (f.monotone h)

/-- The point of an object. -/
def prePoint (V : T.obj x) : PrePoint B x where
  cell _ _ h := (T.cell _).obj ((T.map x (chain₁ h)).obj V)
  compIso h h' := (B.mulIso _ _ (T.faceIso V (chain₂ h h') le₀₁)
      (T.faceIso V (chain₂ h h') le₁₂)).symm ≪≫
    T.compIso _ ((T.map x (chain₂ h h')).obj V) ≪≫
      T.faceIso V (chain₂ h h') le₀₂
  unitIso i := T.unitIso _ ((T.map x (chain₀ i)).obj V) ≪≫ T.faceIso V (chain₀ i) le_rfl

/-- The cells of an object are those of its point. -/
def presents (V : T.obj x) : T.Presents V (T.prePoint V) where
  iso f := T.cellIso V f (f.monotone (by decide))

theorem isPoint_presents (V : T.obj x) : (T.presents V).IsPoint where
  comp f := by
    rw [← chain₂_eta f (f.monotone le₀₁) (f.monotone le₁₂)]
    exact (Iso.hom_inv_id_assoc (B.mulIso _ _ (T.faceIso V (chain₂ _ _) le₀₁)
      (T.faceIso V (chain₂ _ _) le₁₂)) _).symm
  unit f := by
    rw [← chain₀_eta f]
    rfl

namespace Presents

variable {T} {V V' : T.obj x} {w w' : PrePoint B x} (κ : T.Presents V w) (κ' : T.Presents V' w')
  (φ : V ⟶ V')

/-- The morphisms of cells of a morphism. -/
def hom (i j : Fin (r + 1)) (h : i ≤ j) : w.cell i j h ⟶ w'.cell i j h :=
  (κ.iso (chain₁ h)).inv ≫ (T.cell _).map ((T.map x (chain₁ h)).map φ) ≫ (κ'.iso (chain₁ h)).hom

theorem iso_comp_hom (f : Fin 2 →o Fin (r + 1)) : ∀ h : f 0 ≤ f 1,
    (κ.iso f).hom ≫ κ.hom κ' φ (f 0) (f 1) h =
      (T.cell _).map ((T.map x f).map φ) ≫ (κ'.iso f).hom := by
  rw [← chain₁_eta f (f.monotone (by decide))]
  exact fun h => Iso.hom_inv_id_assoc (κ.iso (chain₁ h)) _

theorem face_comp_hom (f : Fin (q + 1) →o Fin (r + 1)) {i j : Fin (q + 1)} (h : i ≤ j) :
    (κ.face f (chain₁ h)).hom ≫ κ.hom κ' φ (f i) (f j) (f.monotone h) =
      (T.cell _).map ((T.map _ (chain₁ h)).map ((T.map x f).map φ)) ≫
        (κ'.face f (chain₁ h)).hom := by
  have e := (T.mapComp x f (chain₁ h)).hom.naturality φ
  have e' := κ.iso_comp_hom κ' φ (f.comp (chain₁ h)) (f.monotone h)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e').trans
    (map_comp_eq (T.cell _) e.symm (κ'.iso (f.comp (chain₁ h))).hom))

variable {κ κ'} in
theorem IsPoint.isHom (hκ : κ.IsPoint) (hκ' : κ'.IsPoint) : PrePoint.IsHom (κ.hom κ' φ) where
  comp {i j l} h h' := by
    have e := hκ.comp (chain₂ h h')
    have e' := hκ'.comp (chain₂ h h')
    have e₁ := κ.face_comp_hom κ' φ (chain₂ h h') le₀₁
    have e₂ := κ.face_comp_hom κ' φ (chain₂ h h') le₁₂
    have e₃ := κ.face_comp_hom κ' φ (chain₂ h h') le₀₂
    have key : w.star h h' (κ.face (chain₂ h h') (chain₁ le₀₁)).hom
          (κ.face (chain₂ h h') (chain₁ le₁₂)).hom ≫ κ.hom κ' φ i l (h.trans h') =
        w'.star h h' ((κ.face (chain₂ h h') (chain₁ le₀₁)).hom ≫ κ.hom κ' φ i j h)
          ((κ.face (chain₂ h h') (chain₁ le₁₂)).hom ≫ κ.hom κ' φ j l h') := by
      refine (congrArg (· ≫ _) e.symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) e₃).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (T.compIso_naturality _ ((T.map x (chain₂ h h')).map φ)).symm).trans
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e').trans ?_))))))
      refine (PrePoint.bimap_star (w := w') (s := i) (t := j) (u := l) _ _ _ _).trans ?_
      exact (congrArg₂ (fun a b => w'.star h h' a b) e₁ e₂).symm
    refine (cancel_epi (B.mulIso _ _ (κ.face (chain₂ h h') (chain₁ le₀₁))
      (κ.face (chain₂ h h') (chain₁ le₁₂))).hom).1 ?_
    refine (Category.assoc _ _ _).symm.trans (key.trans ?_)
    exact (PrePoint.bimap_star (w := w') (s := i) (t := j) (u := l) _ _ _ _).symm
  unit i := by
    have e := hκ.unit (chain₀ i)
    have e' := hκ'.unit (chain₀ i)
    have e₁ := κ.face_comp_hom κ' φ (chain₀ i) (le_refl 0)
    refine (congrArg (· ≫ _) e.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) e₁).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (T.unitIso_naturality _ ((T.map x (chain₀ i)).map φ))).trans e'))))

end Presents

/-- The points of the objects. -/
def points : SegalPoints B where
  mem w := ∃ (V : T.obj _) (κ : T.Presents V w), κ.IsPoint
  restrict := fun ⟨_, κ, hκ⟩ t => ⟨_, κ.restrict t, hκ.restrict t⟩
  exists_point x c := by
    obtain ⟨V, h⟩ := T.exists_obj x c
    exact ⟨T.prePoint V, ⟨V, T.presents V, T.isPoint_presents V⟩, h⟩
  exists_hom := by
    rintro r x w w' ⟨V, κ, hκ⟩ ⟨V', κ', hκ'⟩ f
    obtain ⟨φ, hφ⟩ := T.exists_hom x fun s => (κ.iso (chain₁ Fin.castSucc_lt_succ.le)).hom ≫
      f s ≫ (κ'.iso (chain₁ Fin.castSucc_lt_succ.le)).inv
    refine ⟨κ.hom κ' φ, hκ.isHom φ hκ', fun s => ?_⟩
    exact (congrArg (fun a => (κ.iso (chain₁ Fin.castSucc_lt_succ.le)).inv ≫ a ≫
      (κ'.iso (chain₁ Fin.castSucc_lt_succ.le)).hom) (hφ s)).trans (inv_comp_hom_comp _ _ _)

end ChainSystem

end BraidedDualizability.TensModel
