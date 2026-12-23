import Canon.Lemmas.PrTensor.Proofs.PlaneMaps.ColumnImages
import Canon.Lemmas.PrTensor.Proofs.PlaneMaps.RowImages

/-!
# Morphisms of planes from maps of points

A map of points between two planes that is given on cells by cocontinuous linear functors, which are
equivalences at the degenerate boxes, comes from a morphism of planes.

## Main definitions and results

* `BraidedDualizability.BrTensModel.PlaneTrans.OnCells.toHom`: the morphism of planes.
* `BraidedDualizability.BrTensModel.PlaneTrans.OnCells.toHomIso`: its map of points is the given
  one.
* `BraidedDualizability.BrTensModel.PlaneTrans.exists_iso_ofHom`: the maps of points that come from
  morphisms of planes.
-/

universe u

open CategoryTheory ComparisonTheorems.TCPresentation
open PrTensor (boxFunctor)

noncomputable section

namespace BraidedDualizability.BrTensModel

open TensModel

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A B : Plane k P Q}

namespace PlaneTrans.OnCells

variable {Φ : PlaneTrans A B} (F : Φ.OnCells)

/-- The comparison for composites in the second direction. -/
def vmu {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j) (X : A.Cell i j h p q g)
    (Y : A.Cell i j h q r g') : B.vmul g g' h ((F.app h g).obj X) ((F.app h g').obj Y) ≅
      (F.app h (g.trans g')).obj (A.vmul g g' h X Y) :=
  (F.columnImages h).mu g g' X Y

/-- The comparison for composites in the second direction is natural. -/
theorem vmu_naturality {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j)
    {X X' : A.Cell i j h p q g} (f : X ⟶ X') {Y Y' : A.Cell i j h q r g'} (f' : Y ⟶ Y') :
    (B.vprod g g').map h ((F.app h g).map f) ((F.app h g').map f') ≫ (F.vmu g g' h X' Y').hom =
      (F.vmu g g' h X Y).hom ≫ (F.app h (g.trans g')).map ((A.vprod g g').map h f f') :=
  (F.columnImages h).mu_naturality g g' f f'

/-- The comparisons for composites in the two directions commute if they do so after identifying
composites. -/
theorem mu_mu_of_iso {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    {X : A.Cell i j h p q g} {Y : A.Cell i j h q r g'} {X' : A.Cell j l h' p q g}
    {Y' : A.Cell j l h' q r g'} {Z₁ : A.Cell i l (h.trans h') p q g}
    {Z₂ : A.Cell i l (h.trans h') q r g'} {V₁ : A.Cell i j h p r (g.trans g')}
    {V₂ : A.Cell j l h' p r (g.trans g')} {T : A.Cell i l (h.trans h') p r (g.trans g')}
    (c₁ : (A.row p q g).mul h h' X X' ≅ Z₁) (c₂ : (A.row q r g').mul h h' Y Y' ≅ Z₂)
    (c : (A.row p r (g.trans g')).mul h h' V₁ V₂ ≅ T) (v₁ : A.vmul g g' h X Y ≅ V₁)
    (v₂ : A.vmul g g' h' X' Y' ≅ V₂) (v : A.vmul g g' (h.trans h') Z₁ Z₂ ≅ T)
    (hA : ((A.vprod g g').interchange h h' X Y X' Y').hom ≫
        (A.vprod g g').map (h.trans h') c₁.hom c₂.hom ≫ v.hom =
      (A.row p r (g.trans g')).mulHom h h' v₁.hom v₂.hom ≫ c.hom)
    (hB : ((B.vprod g g').interchange h h' ((F.app h g).obj X) ((F.app h g').obj Y)
          ((F.app h' g).obj X') ((F.app h' g').obj Y')).hom ≫
        (B.vprod g g').map (h.trans h')
            (((F.rowImages g).mu h h' X X').hom ≫ (F.app (h.trans h') g).map c₁.hom)
            (((F.rowImages g').mu h h' Y Y').hom ≫ (F.app (h.trans h') g').map c₂.hom) ≫
          (F.vmu g g' (h.trans h') Z₁ Z₂).hom ≫
            (F.app (h.trans h') (g.trans g')).map v.hom =
      (B.row p r (g.trans g')).mulHom h h'
          ((F.vmu g g' h X Y).hom ≫ (F.app h (g.trans g')).map v₁.hom)
          ((F.vmu g g' h' X' Y').hom ≫ (F.app h' (g.trans g')).map v₂.hom) ≫
        ((F.rowImages (g.trans g')).mu h h' V₁ V₂).hom ≫
          (F.app (h.trans h') (g.trans g')).map c.hom) :
    ((B.vprod g g').interchange h h' ((F.app h g).obj X) ((F.app h g').obj Y)
          ((F.app h' g).obj X') ((F.app h' g').obj Y')).hom ≫
        (B.vprod g g').map (h.trans h') ((F.rowImages g).mu h h' X X').hom
            ((F.rowImages g').mu h h' Y Y').hom ≫
          (F.vmu g g' (h.trans h') ((A.row p q g).mul h h' X X')
            ((A.row q r g').mul h h' Y Y')).hom =
      (B.row p r (g.trans g')).mulHom h h' (F.vmu g g' h X Y).hom
          (F.vmu g g' h' X' Y').hom ≫
        ((F.rowImages (g.trans g')).mu h h' (A.vmul g g' h X Y) (A.vmul g g' h' X' Y')).hom ≫
          (F.app (h.trans h') (g.trans g')).map
            ((A.vprod g g').interchange h h' X Y X' Y').hom := by
  have e₁ := F.vmu_naturality g g' (h.trans h') c₁.hom c₂.hom
  have e₂ := (F.rowImages (g.trans g')).mu_naturality h h' v₁.hom v₂.hom
  rw [← CollageProduct.map_comp, ← Collage.mulHom_comp, Category.assoc, Category.assoc,
    reassoc_of% e₁, reassoc_of% e₂, ← Functor.map_comp, ← Functor.map_comp, ← hA,
    Functor.map_comp _ (Iso.hom _)] at hB
  have : IsIso ((A.vprod g g').map (h.trans h') c₁.hom c₂.hom ≫ v.hom) :=
    ((A.vprod g g').mapIso (h.trans h') c₁ c₂ ≪≫ v).isIso_hom
  rw [← cancel_mono ((F.app (h.trans h') (g.trans g')).map
    ((A.vprod g g').map (h.trans h') c₁.hom c₂.hom ≫ v.hom))]
  simpa only [Category.assoc] using hB

/-- The comparisons for composites in the second direction respect units in the first direction if
they do so after identifying units and composites. -/
theorem mu_eps_of_iso {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (i : P) {Z₁ : A.Cell i i le_rfl p q g}
    {Z₂ : A.Cell i i le_rfl q r g'} {T : A.Cell i i le_rfl p r (g.trans g')}
    (c₁ : (A.row p q g).unit i ≅ Z₁) (c₂ : (A.row q r g').unit i ≅ Z₂)
    (c : (A.row p r (g.trans g')).unit i ≅ T) (v : A.vmul g g' le_rfl Z₁ Z₂ ≅ T)
    (hA : ((A.vprod g g').unitIso i).hom ≫ (A.vprod g g').map le_rfl c₁.hom c₂.hom ≫ v.hom = c.hom)
    (hB : ((B.vprod g g').unitIso i).hom ≫ (B.vprod g g').map le_rfl
          (((F.rowImages g).eps i).hom ≫ (F.app le_rfl g).map c₁.hom)
          (((F.rowImages g').eps i).hom ≫ (F.app le_rfl g').map c₂.hom) ≫
        (F.vmu g g' le_rfl Z₁ Z₂).hom ≫ (F.app le_rfl (g.trans g')).map v.hom =
      ((F.rowImages (g.trans g')).eps i).hom ≫ (F.app le_rfl (g.trans g')).map c.hom) :
    ((B.vprod g g').unitIso i).hom ≫ (B.vprod g g').map le_rfl ((F.rowImages g).eps i).hom
          ((F.rowImages g').eps i).hom ≫
        (F.vmu g g' le_rfl ((A.row p q g).unit i) ((A.row q r g').unit i)).hom =
      ((F.rowImages (g.trans g')).eps i).hom ≫
        (F.app le_rfl (g.trans g')).map ((A.vprod g g').unitIso i).hom := by
  have e₁ := F.vmu_naturality g g' (le_refl i) c₁.hom c₂.hom
  rw [← CollageProduct.map_comp, Category.assoc, reassoc_of% e₁, ← Functor.map_comp, ← hA,
    Functor.map_comp _ (Iso.hom _)] at hB
  have : IsIso ((A.vprod g g').map (le_refl i) c₁.hom c₂.hom ≫ v.hom) :=
    ((A.vprod g g').mapIso (le_refl i) c₁ c₂ ≪≫ v).isIso_hom
  rw [← cancel_mono ((F.app (le_refl i) (g.trans g')).map
    ((A.vprod g g').map (le_refl i) c₁.hom c₂.hom ≫ v.hom))]
  simpa only [Category.assoc] using hB

/-- The comparison for units in the second direction. -/
def veps (p : Q) {i j : P} (h : i ≤ j) :
    (B.vpoint p).cell i j h ≅ (F.app h (le_refl p)).obj ((A.vpoint p).cell i j h) :=
  (F.columnImages h).eps p

/-- The comparisons for units in the second direction respect composites in the first direction if
they do so after identifying units and composites. -/
theorem eps_mu_of_iso (p : Q) {i j l : P} (h : i ≤ j) (h' : j ≤ l) {V₁ : A.Cell i j h p p le_rfl}
    {V₂ : A.Cell j l h' p p le_rfl} {T : A.Cell i l (h.trans h') p p le_rfl}
    (c : (A.row p p le_rfl).mul h h' V₁ V₂ ≅ T) (v₁ : (A.vpoint p).cell i j h ≅ V₁)
    (v₂ : (A.vpoint p).cell j l h' ≅ V₂) (v : (A.vpoint p).cell i l (h.trans h') ≅ T)
    (hA : ((A.vpoint p).compIso h h').hom ≫ v.hom =
      (A.row p p le_rfl).mulHom h h' v₁.hom v₂.hom ≫ c.hom)
    (hB : ((B.vpoint p).compIso h h').hom ≫ (F.veps p (h.trans h')).hom ≫
        (F.app (h.trans h') le_rfl).map v.hom =
      (B.row p p le_rfl).mulHom h h' ((F.veps p h).hom ≫ (F.app h le_rfl).map v₁.hom)
          ((F.veps p h').hom ≫ (F.app h' le_rfl).map v₂.hom) ≫
        ((F.rowImages le_rfl).mu h h' V₁ V₂).hom ≫ (F.app (h.trans h') le_rfl).map c.hom) :
    ((B.vpoint p).compIso h h').hom ≫ (F.veps p (h.trans h')).hom =
      (B.row p p le_rfl).mulHom h h' (F.veps p h).hom (F.veps p h').hom ≫
        ((F.rowImages le_rfl).mu h h' ((A.vpoint p).cell i j h) ((A.vpoint p).cell j l h')).hom ≫
          (F.app (h.trans h') le_rfl).map ((A.vpoint p).compIso h h').hom := by
  have e₂ := (F.rowImages (le_refl p)).mu_naturality h h' v₁.hom v₂.hom
  rw [← Collage.mulHom_comp, Category.assoc, reassoc_of% e₂, ← Functor.map_comp, ← hA,
    Functor.map_comp] at hB
  rw [← cancel_mono ((F.app (h.trans h') (le_refl p)).map v.hom)]
  simpa only [Category.assoc] using hB

/-- The comparisons for units in the two directions agree if they do so after identifying units. -/
theorem eps_eps_of_iso (p : Q) (i : P) {T : A.Cell i i le_rfl p p le_rfl}
    (c : (A.row p p le_rfl).unit i ≅ T) (v : (A.vpoint p).cell i i le_rfl ≅ T)
    (hA : ((A.vpoint p).unitIso i).hom ≫ v.hom = c.hom)
    (hB : ((B.vpoint p).unitIso i).hom ≫ (F.veps p le_rfl).hom ≫ (F.app le_rfl le_rfl).map v.hom =
      ((F.rowImages le_rfl).eps i).hom ≫ (F.app le_rfl le_rfl).map c.hom) :
    ((B.vpoint p).unitIso i).hom ≫ (F.veps p le_rfl).hom =
      ((F.rowImages le_rfl).eps i).hom ≫
        (F.app le_rfl le_rfl).map ((A.vpoint p).unitIso i).hom := by
  rw [← hA, Functor.map_comp] at hB
  rw [← cancel_mono ((F.app (le_refl i) (le_refl p)).map v.hom)]
  simpa only [Category.assoc] using hB

section

variable {r s : ℕ} (x : Fin (r + 1) →o P) (y : Fin (s + 1) →o Q) (e : PlanePoint (A.restrict x y))

/-- The comparison for composites in the first direction is the one of the image of a point. -/
theorem mu_compIso {a b c : Fin (r + 1)} (h : a ≤ b) (h' : b ≤ c) {p q : Fin (s + 1)} (g : p ≤ q) :
    ((F.rowImages (y.monotone g)).mu (x.monotone h) (x.monotone h') (e.cell a b h p q g)
        (e.cell b c h' p q g)).hom ≫ (F.app (x.monotone (h.trans h')) (y.monotone g)).map
          ((e.row p q g).compIso h h').hom = (((F.imagePoint x y e).row p q g).compIso h h').hom :=
  (F.rowImages _).mu_comp (F.rowImage x y e g h h')

/-- The comparison for units in the first direction is the one of the image of a point. -/
theorem eps_unitIso (a : Fin (r + 1)) {p q : Fin (s + 1)} (g : p ≤ q) :
    ((F.rowImages (y.monotone g)).eps (x a)).hom ≫ (F.app le_rfl (y.monotone g)).map
        ((e.row p q g).unitIso a).hom = (((F.imagePoint x y e).row p q g).unitIso a).hom :=
  (F.rowImages _).eps_comp (F.rowUnitImage x y e g a)

/-- The comparison for composites in the second direction is the one of the image of a point. -/
theorem vmu_vcompIso {i j : Fin (r + 1)} (h : i ≤ j) {a b c : Fin (s + 1)} (g : a ≤ b)
    (g' : b ≤ c) : (F.vmu (y.monotone g) (y.monotone g') (x.monotone h) (e.cell i j h a b g)
        (e.cell i j h b c g')).hom ≫ (F.app (x.monotone h) (y.monotone (g.trans g'))).map
          (e.vcompIso g g' h).hom = ((F.imagePoint x y e).vcompIso g g' h).hom :=
  (F.columnImages _).mu_comp (F.columnImage x y e h g g')

/-- The comparison for units in the second direction is the one of the image of a point. -/
theorem veps_vunitIso {i j : Fin (r + 1)} (h : i ≤ j) (a : Fin (s + 1)) :
    (F.veps (y a) (x.monotone h)).hom ≫ (F.app (x.monotone h) le_rfl).map (e.vunitIso a h).hom =
      ((F.imagePoint x y e).vunitIso a h).hom :=
  (F.columnImages _).eps_comp (F.columnUnitImage x y e h a)

end

variable (hF : ∀ {i j : P} {p q : Q} (h : i ≤ j) (g : p ≤ q),
    Canon.IsCocontinuousLinear k (F.app h g))
  (hP : ∀ (i : P) {p q : Q} (g : p ≤ q), (F.app (le_refl i) g).IsEquivalence)
  (hQ : ∀ {i j : P} (h : i ≤ j) (p : Q), (F.app h (le_refl p)).IsEquivalence)

/-- The morphism of planes of a map of points. -/
def toHom : PlaneHom A B where
  row _ _ g := (F.rowImages g).toHom (fun _ _ h => hF h g) fun i => hP i g
  vμ g g' _ _ h := F.vmu g g' h
  vε p _ _ h := F.veps p h
  vequiv p _ _ h := hQ h p
  vμ_naturality_left g g' _ _ h := (F.columnImages h).mu_naturality_left g g'
  vμ_naturality_right g g' _ _ h := (F.columnImages h).mu_naturality_right g g'
  vμ_comp {p q r} g g' {i j l} h h' X Y X' Y' := by
    obtain ⟨e, he⟩ := PlanePoint.exists_spine_eq
      (A := A.restrict (chainTriple h h') (chainTriple g g'))
      (Fin.cons (Fin.cons X (Fin.cons X' finZeroElim))
        (Fin.cons (Fin.cons Y (Fin.cons Y' finZeroElim)) finZeroElim))
    obtain rfl : e.cell 0 1 zero_le_one_three 0 1 zero_le_one_three = X :=
      congrFun (congrFun he 0) 0
    obtain rfl : e.cell 1 2 one_le_two_three 0 1 zero_le_one_three = X' :=
      congrFun (congrFun he 0) 1
    obtain rfl : e.cell 0 1 zero_le_one_three 1 2 one_le_two_three = Y := congrFun (congrFun he 1) 0
    obtain rfl : e.cell 1 2 one_le_two_three 1 2 one_le_two_three = Y' := congrFun (congrFun he 1) 1
    refine F.mu_mu_of_iso g g' h h' _ _ _ _ _ _
      (e.vcompIso_comp zero_le_one_three one_le_two_three zero_le_one_three one_le_two_three) ?_
    have e₁ := (F.imagePoint _ _ e).vcompIso_comp zero_le_one_three one_le_two_three
      zero_le_one_three one_le_two_three
    rw [← mu_compIso, ← mu_compIso, ← mu_compIso, ← vmu_vcompIso, ← vmu_vcompIso,
      ← vmu_vcompIso] at e₁
    exact e₁
  vμ_unit g g' i := by
    obtain ⟨e, -⟩ := PlanePoint.exists_spine_eq
      (A := A.restrict (OrderHom.const (Fin 1) i) (chainTriple g g'))
      (Fin.cons finZeroElim (Fin.cons finZeroElim finZeroElim))
    refine F.mu_eps_of_iso g g' i _ _ _ _
      (e.vcompIso_unit zero_le_one_three one_le_two_three 0) ?_
    have e₁ := (F.imagePoint _ _ e).vcompIso_unit zero_le_one_three one_le_two_three 0
    rw [← eps_unitIso, ← eps_unitIso, ← eps_unitIso, ← vmu_vcompIso] at e₁
    exact e₁
  vε_comp p _ _ _ h h' := by
    obtain ⟨e, -⟩ := PlanePoint.exists_spine_eq
      (A := A.restrict (chainTriple h h') (OrderHom.const (Fin 1) p)) finZeroElim
    refine F.eps_mu_of_iso p h h' _ _ _ _
      (e.vunitIso_comp 0 zero_le_one_three one_le_two_three) ?_
    have e₁ := (F.imagePoint _ _ e).vunitIso_comp 0 zero_le_one_three one_le_two_three
    rw [← mu_compIso, ← veps_vunitIso, ← veps_vunitIso, ← veps_vunitIso] at e₁
    exact e₁
  vε_unit p i := by
    obtain ⟨e, -⟩ := PlanePoint.exists_spine_eq
      (A := A.restrict (OrderHom.const (Fin 1) i) (OrderHom.const (Fin 1) p)) finZeroElim
    refine F.eps_eps_of_iso p i _ _ (e.vunitIso_unit 0 0) ?_
    have e₁ := (F.imagePoint _ _ e).vunitIso_unit 0 0
    rw [← eps_unitIso, ← veps_vunitIso] at e₁
    exact e₁
  vμ_assoc g g' g'' _ _ h :=
    ((F.columnImages h).toHom (fun _ _ g => hF h g) fun p => hQ h p).μ_assoc g g' g''
  vμ_lu g _ _ h := ((F.columnImages h).toHom (fun _ _ g => hF h g) fun p => hQ h p).μ_lu g
  vμ_ru g _ _ h := ((F.columnImages h).toHom (fun _ _ g => hF h g) fun p => hQ h p).μ_ru g

section

variable {r s : ℕ} (x : Fin (r + 1) →o P) (y : Fin (s + 1) →o Q) (e : PlanePoint (A.restrict x y))

/-- The comparison of the images of a point under a map of points and its morphism of planes. -/
def toHomPointIso :
    (Φ.functor x y).obj e ≅ PlanePoint.pushObj ((F.toHom hF hP hQ).restrict x y) e :=
  F.imageIso x y e ≪≫ PlanePoint.isoOfCells (fun _ _ => Iso.refl _)
    (fun h h' g => (Category.comp_id _).trans ((F.mu_compIso x y e h h' g).symm.trans
      ((congrArg (· ≫ _) (Collage.mulHom_id _ _ _ _ _)).trans (Category.id_comp _)).symm))
    (fun a g => (Category.comp_id _).trans (F.eps_unitIso x y e a g).symm)
    (fun h g g' => (Category.comp_id _).trans ((F.vmu_vcompIso x y e h g g').symm.trans
      ((congrArg (· ≫ _) (CollageProduct.map_id _ _ _ _)).trans (Category.id_comp _)).symm))
    fun h a => (Category.comp_id _).trans (F.veps_vunitIso x y e h a).symm

/-- The comparison of the images of a point is on each cell the comparison of cells. -/
theorem toHomPointIso_box {i j : Fin (r + 1)} {p q : Fin (s + 1)} (h : i ≤ j) (g : p ≤ q) :
    (F.toHomPointIso hF hP hQ x y e).hom.box h g =
      (F.cellComparison x y (chainPair h) (chainPair g) e).hom :=
  Category.comp_id _

end

/-- A map of points is that of its morphism of planes. -/
def toHomIso : Φ ≅ (PlaneTrans.ofHom A B).obj (F.toHom hF hP hQ) :=
  PlaneTrans.isoMk
    (fun x y => NatIso.ofComponents (F.toHomPointIso hF hP hQ x y) fun {e e'} u =>
      PlanePoint.hom_ext fun _ _ g _ _ h =>
        (congrArg (_ ≫ ·) (F.toHomPointIso_box hF hP hQ x y e' h g)).trans
          ((F.cellComparison_naturality x y (chainPair h) (chainPair g) u).trans
            (congrArg (· ≫ _) (F.toHomPointIso_box hF hP hQ x y e h g)).symm))
    fun x y t v e => PlanePoint.hom_ext fun _ _ g _ _ h =>
      (Category.comp_id _).trans ((F.toHomPointIso_box hF hP hQ x y e _ _).trans
        ((congrArg Iso.hom (F.cellComparison_pair x y (t.comp (chainPair h)) (v.comp (chainPair g))
          e)).trans ((F.cellComparison_comp x y t v (chainPair h) (chainPair g) e).trans
            (congrArg (_ ≫ ·) (F.toHomPointIso_box hF hP hQ (x.comp t) (y.comp v)
              ((restrictChains A x y t v).obj e) h g)).symm)))

end PlaneTrans.OnCells

/-- Points over two chains of two elements are cells. -/
theorem PlanePoint.isEquivalence_boxFunctor (A : Plane k P Q) (x : Fin 2 →o P) (y : Fin 2 →o Q) :
    (boxFunctor (A.restrict x y) 0 1 zero_le_one 0 1 zero_le_one).IsEquivalence where
  faithful := ⟨fun {e e'} u v h => (spine (A.restrict x y)).map_injective
    (funext fun t => funext fun s => by
      obtain rfl : t = 0 := Subsingleton.elim _ _
      obtain rfl : s = 0 := Subsingleton.elim _ _
      exact h)⟩
  full := ⟨fun {e e'} f => by
    obtain ⟨u, hu⟩ := (spine (A.restrict x y)).map_surjective
      (show (spine (A.restrict x y)).obj e ⟶ (spine (A.restrict x y)).obj e' from
        Fin.cons (Fin.cons f finZeroElim) finZeroElim)
    exact ⟨u, congrFun (congrFun hu 0) 0⟩⟩
  essSurj := ⟨fun X => by
    obtain ⟨e, he⟩ := exists_spine_eq (A := A.restrict x y)
      (Fin.cons (Fin.cons X finZeroElim) finZeroElim)
    exact ⟨e, ⟨eqToIso (congrFun (congrFun he 0) 0)⟩⟩⟩

/-- A map of points comes from a morphism of planes when it is given by cocontinuous linear
functors over the pairs of chains of two elements and is an equivalence at the degenerate boxes. -/
theorem PlaneTrans.exists_iso_ofHom (Φ : PlaneTrans A B)
    (hΦ : ∀ {i j : P} (h : i ≤ j) {p q : Q} (g : p ≤ q),
      ∃ F : A.Cell i j h p q g ⥤ B.Cell i j h p q g, Canon.IsCocontinuousLinear k F ∧
        Nonempty (Φ.functor (chainPair h) (chainPair g) ⋙ boxFunctor
            (B.restrict (chainPair h) (chainPair g)) 0 1 zero_le_one 0 1 zero_le_one ≅
          boxFunctor (A.restrict (chainPair h) (chainPair g)) 0 1 zero_le_one 0 1 zero_le_one ⋙ F))
    (hP : ∀ (i : P) {p q : Q} (g : p ≤ q),
      (Φ.functor (chainPair (le_refl i)) (chainPair g)).IsEquivalence)
    (hQ : ∀ {i j : P} (h : i ≤ j) (p : Q),
      (Φ.functor (chainPair h) (chainPair (le_refl p))).IsEquivalence) :
    ∃ G : PlaneHom A B, Nonempty (Φ ≅ (ofHom A B).obj G) := by
  choose F hF κ using @hΦ
  let F' : Φ.OnCells :=
    { app h g := F h g
      iso x y := Classical.choice (by
        obtain ⟨i, j, h, rfl⟩ := exists_eq_chainPair x
        obtain ⟨p, q, g, rfl⟩ := exists_eq_chainPair y
        exact κ h g) }
  have he {i j : P} (h : i ≤ j) {p q : Q} (g : p ≤ q)
      (_ : (Φ.functor (chainPair h) (chainPair g)).IsEquivalence) : (F h g).IsEquivalence := by
    have := PlanePoint.isEquivalence_boxFunctor A (chainPair h) (chainPair g)
    have := PlanePoint.isEquivalence_boxFunctor B (chainPair h) (chainPair g)
    have e := Functor.isEquivalence_of_iso (κ h g).some
    exact @Functor.isEquivalence_of_comp_left _ _ _ _ _ _
      (boxFunctor (A.restrict (chainPair h) (chainPair g)) 0 1 zero_le_one 0 1 zero_le_one)
      (F h g) _ e
  exact ⟨F'.toHom (fun h g => hF h g) (fun i _ _ g => he (le_refl i) g (hP i g))
    fun h p => he h (le_refl p) (hQ h p), ⟨F'.toHomIso _ _ _⟩⟩

end BraidedDualizability.BrTensModel
