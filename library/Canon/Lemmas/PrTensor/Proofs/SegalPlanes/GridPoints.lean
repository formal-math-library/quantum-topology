/-
The points of a system of categories on pairs of chains.
-/
import Canon.Lemmas.PrTensor.Proofs.SegalPlanes.GridSystem

/-!
# The points of a system of categories on pairs of chains
-/

noncomputable section

open CategoryTheory Canon

namespace BraidedDualizability.BrTensModel.GridSystem

open TensModel TensModel.ChainSystem

universe v u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {B : PrePlane k P Q}
  (T : GridSystem.{v} B) {m n m' n' m'' n'' : ℕ} {x : Fin (m + 1) →o P} {y : Fin (n + 1) →o Q}

/-- The cells of an object are those of a point without constraints. -/
structure Presents (V : T.obj x y) (w : PrePlanePoint B x y) where
  /-- The cells agree. -/
  iso : ∀ (f : Fin 2 →o Fin (m + 1)) (e : Fin 2 →o Fin (n + 1)),
    (T.cell _ _).obj ((T.map x y f e).obj V) ≅
      w.cell (f 0) (f 1) (f.monotone le₀₁') (e 0) (e 1) (e.monotone le₀₁')

namespace Presents

variable {T} {V V' : T.obj x y} {w w' : PrePlanePoint B x y}

/-- The cells of a restriction. -/
def face (κ : T.Presents V w) (f : Fin (m' + 1) →o Fin (m + 1)) (e : Fin (n' + 1) →o Fin (n + 1))
    (f' : Fin 2 →o Fin (m' + 1)) (e' : Fin 2 →o Fin (n' + 1)) :
    (T.cell _ _).obj ((T.map _ _ f' e').obj ((T.map x y f e).obj V)) ≅
      w.cell (f (f' 0)) (f (f' 1)) (f.monotone (f'.monotone le₀₁')) (e (e' 0)) (e (e' 1))
        (e.monotone (e'.monotone le₀₁')) :=
  (T.cell _ _).mapIso ((T.mapComp x y f e f' e').app V) ≪≫ κ.iso (f.comp f') (e.comp e')

/-- The comparisons for composites and units agree. -/
structure IsPoint (κ : T.Presents V w) : Prop where
  /-- The composites along `P` agree. -/
  comp : ∀ (f : Fin 3 →o Fin (m + 1)) (e : Fin 2 →o Fin (n + 1)),
    (T.compIso _ _ ((T.map x y f e).obj V)).hom ≫
        (κ.face f e (chain₁ le₀₂) (chain₁ le₀₁')).hom =
      w.star (f.monotone le₀₁) (f.monotone le₁₂) (e.monotone le₀₁')
        (κ.face f e (chain₁ le₀₁) (chain₁ le₀₁')).hom
        (κ.face f e (chain₁ le₁₂) (chain₁ le₀₁')).hom
  /-- The composites along `Q` agree. -/
  vcomp : ∀ (f : Fin 2 →o Fin (m + 1)) (e : Fin 3 →o Fin (n + 1)),
    (T.vcompIso _ _ ((T.map x y f e).obj V)).hom ≫
        (κ.face f e (chain₁ le₀₁') (chain₁ le₀₂)).hom =
      w.vstar (f.monotone le₀₁') (e.monotone le₀₁) (e.monotone le₁₂)
        (κ.face f e (chain₁ le₀₁') (chain₁ le₀₁)).hom
        (κ.face f e (chain₁ le₀₁') (chain₁ le₁₂)).hom
  /-- The units along `P` agree. -/
  unit : ∀ (f : Fin 1 →o Fin (m + 1)) (e : Fin 2 →o Fin (n + 1)),
    (T.unitIso _ _ ((T.map x y f e).obj V)).hom ≫
        (κ.face f e (chain₁ (le_refl (0 : Fin 1))) (chain₁ le₀₁')).hom =
      ((w.row (e 0) (e 1) (e.monotone le₀₁')).unitIso (f 0)).hom
  /-- The units along `Q` agree. -/
  vunit : ∀ (f : Fin 2 →o Fin (m + 1)) (e : Fin 1 →o Fin (n + 1)),
    (T.vunitIso _ _ ((T.map x y f e).obj V)).hom ≫
        (κ.face f e (chain₁ le₀₁') (chain₁ (le_refl (0 : Fin 1)))).hom =
      (w.vunitIso (e 0) (f 0) (f 1) (f.monotone le₀₁')).hom

/-- The restriction of an object has the cells of the restriction of the point. -/
def restrict (κ : T.Presents V w) (f : Fin (m' + 1) →o Fin (m + 1))
    (e : Fin (n' + 1) →o Fin (n + 1)) : T.Presents ((T.map x y f e).obj V) (w.restrict f e) where
  iso f' e' := κ.face f e f' e'

theorem restrict_face (κ : T.Presents V w) (f : Fin (m' + 1) →o Fin (m + 1))
    (e : Fin (n' + 1) →o Fin (n + 1)) (f' : Fin (m'' + 1) →o Fin (m' + 1))
    (e' : Fin (n'' + 1) →o Fin (n' + 1)) (f'' : Fin 2 →o Fin (m'' + 1))
    (e'' : Fin 2 →o Fin (n'' + 1)) :
    ((κ.restrict f e).face f' e' f'' e'').hom =
      (T.cell _ _).map ((T.map _ _ f'' e'').map ((T.mapComp x y f e f' e').hom.app V)) ≫
        (κ.face (f.comp f') (e.comp e') f'' e'').hom :=
  map_comp_eq (T.cell _ _) (T.mapComp_assoc x y f e f' e' f'' e'' V).symm
    (κ.iso (f.comp (f'.comp f'')) (e.comp (e'.comp e''))).hom

theorem IsPoint.restrict {κ : T.Presents V w} (hκ : κ.IsPoint) (f : Fin (m' + 1) →o Fin (m + 1))
    (e : Fin (n' + 1) →o Fin (n + 1)) : (κ.restrict f e).IsPoint where
  comp f' e' := by
    have a := T.compIso_naturality _ _ ((T.mapComp x y f e f' e').hom.app V)
    have b := hκ.comp (f.comp f') (e.comp e')
    rw [restrict_face, restrict_face, restrict_face]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) a.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) b).trans (PrePlanePoint.bimap_star
        (w := w) (s := f (f' 0)) (s' := f (f' 1)) (s'' := f (f' 2)) (u := e (e' 0))
        (v := e (e' 1)) _ _ _ _))))
  vcomp f' e' := by
    have a := T.vcompIso_naturality _ _ ((T.mapComp x y f e f' e').hom.app V)
    have b := hκ.vcomp (f.comp f') (e.comp e')
    rw [restrict_face, restrict_face, restrict_face]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) a.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) b).trans (PrePlanePoint.bimap_vstar
        (w := w) (s := f (f' 0)) (s' := f (f' 1)) (u := e (e' 0))
        (v := e (e' 1)) (r := e (e' 2)) _ _ _ _))))
  unit f' e' := by
    have a := T.unitIso_naturality _ _ ((T.mapComp x y f e f' e').hom.app V)
    have b := hκ.unit (f.comp f') (e.comp e')
    rw [restrict_face]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) a).trans b)
  vunit f' e' := by
    have a := T.vunitIso_naturality _ _ ((T.mapComp x y f e f' e').hom.app V)
    have b := hκ.vunit (f.comp f') (e.comp e')
    rw [restrict_face]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) a).trans b)

end Presents

variable {T} in
/-- The cell over two monotone maps from two elements depends on their values only. -/
theorem nonempty_cell_iso (V : T.obj x y) (f : Fin 2 →o Fin (m + 1)) (e : Fin 2 →o Fin (n + 1)) :
    ∀ (h : f 0 ≤ f 1) (g : e 0 ≤ e 1), Nonempty ((T.cell _ _).obj ((T.map x y f e).obj V) ≅
      (T.cell (x.comp (chain₁ h)) (y.comp (chain₁ g))).obj
        ((T.map x y (chain₁ h) (chain₁ g)).obj V)) := by
  rw [← chain₁_eta f (f.monotone le₀₁'), ← chain₁_eta e (e.monotone le₀₁')]
  exact fun h g => ⟨Iso.refl _⟩

/-- The comparison of the cells over two monotone maps and over their values. -/
def cellIso (V : T.obj x y) (f : Fin 2 →o Fin (m + 1)) (e : Fin 2 →o Fin (n + 1)) (h : f 0 ≤ f 1)
    (g : e 0 ≤ e 1) : (T.cell _ _).obj ((T.map x y f e).obj V) ≅
      (T.cell (x.comp (chain₁ h)) (y.comp (chain₁ g))).obj
        ((T.map x y (chain₁ h) (chain₁ g)).obj V) :=
  (nonempty_cell_iso V f e h g).some

/-- The cell of an object over the restriction of a restriction. -/
def faceIso (V : T.obj x y) (f : Fin (m' + 1) →o Fin (m + 1)) (e : Fin (n' + 1) →o Fin (n + 1))
    {i j : Fin (m' + 1)} (h : i ≤ j) {p q : Fin (n' + 1)} (g : p ≤ q) :
    (T.cell _ _).obj ((T.map _ _ (chain₁ h) (chain₁ g)).obj ((T.map x y f e).obj V)) ≅
      (T.cell (x.comp (chain₁ (f.monotone h))) (y.comp (chain₁ (e.monotone g)))).obj
        ((T.map x y (chain₁ (f.monotone h)) (chain₁ (e.monotone g))).obj V) :=
  (T.cell _ _).mapIso ((T.mapComp x y f e (chain₁ h) (chain₁ g)).app V) ≪≫
    T.cellIso V (f.comp (chain₁ h)) (e.comp (chain₁ g)) (f.monotone h) (e.monotone g)

/-- The point of an object. -/
def prePoint (V : T.obj x y) : PrePlanePoint B x y where
  row _ _ g :=
    { cell := fun _ _ h => (T.cell _ _).obj ((T.map x y (chain₁ h) (chain₁ g)).obj V)
      compIso := fun h h' => ((B.row _ _ _).mulIso _ _
          (T.faceIso V (chain₂ h h') (chain₁ g) le₀₁ le₀₁')
          (T.faceIso V (chain₂ h h') (chain₁ g) le₁₂ le₀₁')).symm ≪≫
        T.compIso _ _ ((T.map x y (chain₂ h h') (chain₁ g)).obj V) ≪≫
          T.faceIso V (chain₂ h h') (chain₁ g) le₀₂ le₀₁'
      unitIso := fun i => T.unitIso _ _ ((T.map x y (chain₀ i) (chain₁ g)).obj V) ≪≫
        T.faceIso V (chain₀ i) (chain₁ g) le_rfl le₀₁' }
  vcompIso g g' _ _ h := ((B.col _ _ _).mulIso _ _
      (T.faceIso V (chain₁ h) (chain₂ g g') le₀₁' le₀₁)
      (T.faceIso V (chain₁ h) (chain₂ g g') le₀₁' le₁₂)).symm ≪≫
    T.vcompIso _ _ ((T.map x y (chain₁ h) (chain₂ g g')).obj V) ≪≫
      T.faceIso V (chain₁ h) (chain₂ g g') le₀₁' le₀₂
  vunitIso u _ _ h := T.vunitIso _ _ ((T.map x y (chain₁ h) (chain₀ u)).obj V) ≪≫
    T.faceIso V (chain₁ h) (chain₀ u) le₀₁' le_rfl

/-- The cells of an object are those of its point. -/
def presents (V : T.obj x y) : T.Presents V (T.prePoint V) where
  iso f e := T.cellIso V f e (f.monotone le₀₁') (e.monotone le₀₁')

theorem isPoint_presents (V : T.obj x y) : (T.presents V).IsPoint where
  comp f e := by
    rw [← chain₂_eta f (f.monotone le₀₁) (f.monotone le₁₂), ← chain₁_eta e (e.monotone le₀₁')]
    exact (Iso.hom_inv_id_assoc ((B.row _ _ _).mulIso _ _
      (T.faceIso V (chain₂ _ _) (chain₁ _) le₀₁ le₀₁')
      (T.faceIso V (chain₂ _ _) (chain₁ _) le₁₂ le₀₁')) _).symm
  vcomp f e := by
    rw [← chain₁_eta f (f.monotone le₀₁'), ← chain₂_eta e (e.monotone le₀₁) (e.monotone le₁₂)]
    exact (Iso.hom_inv_id_assoc ((B.col _ _ _).mulIso _ _
      (T.faceIso V (chain₁ _) (chain₂ _ _) le₀₁' le₀₁)
      (T.faceIso V (chain₁ _) (chain₂ _ _) le₀₁' le₁₂)) _).symm
  unit f e := by
    rw [← chain₀_eta f, ← chain₁_eta e (e.monotone le₀₁')]
    rfl
  vunit f e := by
    rw [← chain₁_eta f (f.monotone le₀₁'), ← chain₀_eta e]
    rfl

namespace Presents

variable {T} {V V' : T.obj x y} {w w' : PrePlanePoint B x y} (κ : T.Presents V w)
  (κ' : T.Presents V' w') (φ : V ⟶ V')

/-- The morphisms of cells of a morphism. -/
def hom (i j : Fin (m + 1)) (h : i ≤ j) (p q : Fin (n + 1)) (g : p ≤ q) :
    w.cell i j h p q g ⟶ w'.cell i j h p q g :=
  (κ.iso (chain₁ h) (chain₁ g)).inv ≫
    (T.cell _ _).map ((T.map x y (chain₁ h) (chain₁ g)).map φ) ≫
      (κ'.iso (chain₁ h) (chain₁ g)).hom

theorem iso_comp_hom (f : Fin 2 →o Fin (m + 1)) (e : Fin 2 →o Fin (n + 1)) :
    ∀ (h : f 0 ≤ f 1) (g : e 0 ≤ e 1),
    (κ.iso f e).hom ≫ κ.hom κ' φ (f 0) (f 1) h (e 0) (e 1) g =
      (T.cell _ _).map ((T.map x y f e).map φ) ≫ (κ'.iso f e).hom := by
  rw [← chain₁_eta f (f.monotone le₀₁'), ← chain₁_eta e (e.monotone le₀₁')]
  exact fun h g => Iso.hom_inv_id_assoc (κ.iso (chain₁ h) (chain₁ g)) _

theorem face_comp_hom (f : Fin (m' + 1) →o Fin (m + 1)) (e : Fin (n' + 1) →o Fin (n + 1))
    {i j : Fin (m' + 1)} (h : i ≤ j) {p q : Fin (n' + 1)} (g : p ≤ q) :
    (κ.face f e (chain₁ h) (chain₁ g)).hom ≫
        κ.hom κ' φ (f i) (f j) (f.monotone h) (e p) (e q) (e.monotone g) =
      (T.cell _ _).map ((T.map _ _ (chain₁ h) (chain₁ g)).map ((T.map x y f e).map φ)) ≫
        (κ'.face f e (chain₁ h) (chain₁ g)).hom := by
  have a := (T.mapComp x y f e (chain₁ h) (chain₁ g)).hom.naturality φ
  have b := κ.iso_comp_hom κ' φ (f.comp (chain₁ h)) (e.comp (chain₁ g)) (f.monotone h)
    (e.monotone g)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) b).trans
    (map_comp_eq (T.cell _ _) a.symm (κ'.iso (f.comp (chain₁ h)) (e.comp (chain₁ g))).hom))

variable {κ κ'} in
theorem IsPoint.isHom (hκ : κ.IsPoint) (hκ' : κ'.IsPoint) :
    PrePlanePoint.IsHom (κ.hom κ' φ) where
  row u v g :=
    { comp := fun {i j l} h h' => by
        have a := hκ.comp (chain₂ h h') (chain₁ g)
        have a' := hκ'.comp (chain₂ h h') (chain₁ g)
        have e₁ := κ.face_comp_hom κ' φ (chain₂ h h') (chain₁ g) le₀₁ le₀₁'
        have e₂ := κ.face_comp_hom κ' φ (chain₂ h h') (chain₁ g) le₁₂ le₀₁'
        have e₃ := κ.face_comp_hom κ' φ (chain₂ h h') (chain₁ g) le₀₂ le₀₁'
        have key : w.star h h' g (κ.face (chain₂ h h') (chain₁ g) (chain₁ le₀₁) (chain₁ le₀₁')).hom
              (κ.face (chain₂ h h') (chain₁ g) (chain₁ le₁₂) (chain₁ le₀₁')).hom ≫
                κ.hom κ' φ i l (h.trans h') u v g =
            w'.star h h' g ((κ.face (chain₂ h h') (chain₁ g) (chain₁ le₀₁) (chain₁ le₀₁')).hom ≫
                κ.hom κ' φ i j h u v g)
              ((κ.face (chain₂ h h') (chain₁ g) (chain₁ le₁₂) (chain₁ le₀₁')).hom ≫
                κ.hom κ' φ j l h' u v g) := by
          refine (congrArg (· ≫ _) a.symm).trans ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) e₃).trans ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) (T.compIso_naturality _ _
                ((T.map x y (chain₂ h h') (chain₁ g)).map φ)).symm).trans
                ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) a').trans ?_))))))
          refine (PrePlanePoint.bimap_star (w := w') (s := i) (s' := j) (s'' := l) (u := u)
            (v := v) _ _ _ _).trans ?_
          exact (congrArg₂ (fun a b => w'.star h h' g a b) e₁ e₂).symm
        refine (cancel_epi ((B.row _ _ _).mulIso _ _
          (κ.face (chain₂ h h') (chain₁ g) (chain₁ le₀₁) (chain₁ le₀₁'))
          (κ.face (chain₂ h h') (chain₁ g) (chain₁ le₁₂) (chain₁ le₀₁'))).hom).1 ?_
        refine (Category.assoc _ _ _).symm.trans (key.trans ?_)
        exact (PrePlanePoint.bimap_star (w := w') (s := i) (s' := j) (s'' := l) (u := u) (v := v)
          _ _ _ _).symm
      unit := fun i => by
        have a := hκ.unit (chain₀ i) (chain₁ g)
        have a' := hκ'.unit (chain₀ i) (chain₁ g)
        have e₁ := κ.face_comp_hom κ' φ (chain₀ i) (chain₁ g) (le_refl 0) le₀₁'
        exact (congrArg (· ≫ _) a.symm).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) e₁).trans ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) (T.unitIso_naturality _ _
              ((T.map x y (chain₀ i) (chain₁ g)).map φ))).trans a')))) }
  col s t h :=
    { comp := fun {u v r} g g' => by
        have a := hκ.vcomp (chain₁ h) (chain₂ g g')
        have a' := hκ'.vcomp (chain₁ h) (chain₂ g g')
        have e₁ := κ.face_comp_hom κ' φ (chain₁ h) (chain₂ g g') le₀₁' le₀₁
        have e₂ := κ.face_comp_hom κ' φ (chain₁ h) (chain₂ g g') le₀₁' le₁₂
        have e₃ := κ.face_comp_hom κ' φ (chain₁ h) (chain₂ g g') le₀₁' le₀₂
        have key : w.vstar h g g'
              (κ.face (chain₁ h) (chain₂ g g') (chain₁ le₀₁') (chain₁ le₀₁)).hom
              (κ.face (chain₁ h) (chain₂ g g') (chain₁ le₀₁') (chain₁ le₁₂)).hom ≫
                κ.hom κ' φ s t h u r (g.trans g') =
            w'.vstar h g g'
              ((κ.face (chain₁ h) (chain₂ g g') (chain₁ le₀₁') (chain₁ le₀₁)).hom ≫
                κ.hom κ' φ s t h u v g)
              ((κ.face (chain₁ h) (chain₂ g g') (chain₁ le₀₁') (chain₁ le₁₂)).hom ≫
                κ.hom κ' φ s t h v r g') := by
          refine (congrArg (· ≫ _) a.symm).trans ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) e₃).trans ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) (T.vcompIso_naturality _ _
                ((T.map x y (chain₁ h) (chain₂ g g')).map φ)).symm).trans
                ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) a').trans ?_))))))
          refine (PrePlanePoint.bimap_vstar (w := w') (s := s) (s' := t) (u := u) (v := v)
            (r := r) _ _ _ _).trans ?_
          exact (congrArg₂ (fun a b => w'.vstar h g g' a b) e₁ e₂).symm
        refine (cancel_epi ((B.col _ _ _).mulIso _ _
          (κ.face (chain₁ h) (chain₂ g g') (chain₁ le₀₁') (chain₁ le₀₁))
          (κ.face (chain₁ h) (chain₂ g g') (chain₁ le₀₁') (chain₁ le₁₂))).hom).1 ?_
        refine (Category.assoc _ _ _).symm.trans (key.trans ?_)
        exact (PrePlanePoint.bimap_vstar (w := w') (s := s) (s' := t) (u := u) (v := v) (r := r)
          _ _ _ _).symm
      unit := fun u => by
        have a := hκ.vunit (chain₁ h) (chain₀ u)
        have a' := hκ'.vunit (chain₁ h) (chain₀ u)
        have e₁ := κ.face_comp_hom κ' φ (chain₁ h) (chain₀ u) le₀₁' (le_refl 0)
        exact (congrArg (· ≫ _) a.symm).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) e₁).trans ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) (T.vunitIso_naturality _ _
              ((T.map x y (chain₁ h) (chain₀ u)).map φ))).trans a')))) }

end Presents

/-- The points of the objects. -/
def points : SegalPlanePoints B where
  mem w := ∃ (V : T.obj _ _) (κ : T.Presents V w), κ.IsPoint
  restrict := fun ⟨_, κ, hκ⟩ f e => ⟨_, κ.restrict f e, hκ.restrict f e⟩
  exists_point x y c := by
    obtain ⟨V, h⟩ := T.exists_obj x y c
    exact ⟨T.prePoint V, ⟨V, T.presents V, T.isPoint_presents V⟩, h⟩
  exists_hom := by
    rintro m n x y w w' ⟨V, κ, hκ⟩ ⟨V', κ', hκ'⟩ f
    obtain ⟨φ, hφ⟩ := T.exists_hom x y fun s u =>
      (κ.iso (chain₁ Fin.castSucc_lt_succ.le) (chain₁ Fin.castSucc_lt_succ.le)).hom ≫ f s u ≫
        (κ'.iso (chain₁ Fin.castSucc_lt_succ.le) (chain₁ Fin.castSucc_lt_succ.le)).inv
    refine ⟨κ.hom κ' φ, hκ.isHom φ hκ', fun s u => ?_⟩
    exact (congrArg (fun a =>
      (κ.iso (chain₁ Fin.castSucc_lt_succ.le) (chain₁ Fin.castSucc_lt_succ.le)).inv ≫ a ≫
        (κ'.iso (chain₁ Fin.castSucc_lt_succ.le) (chain₁ Fin.castSucc_lt_succ.le)).hom)
          (hφ s u)).trans (inv_comp_hom_comp _ _ _)

end BraidedDualizability.BrTensModel.GridSystem
