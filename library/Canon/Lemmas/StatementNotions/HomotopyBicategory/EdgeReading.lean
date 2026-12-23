/-
Diagrams over labelled simplices read in a bicategory.
-/
import Canon.CobordismLurie.HomotopyBicategory
import Canon.Lemmas.StatementNotions.HomotopyBicategory.DiagramMap
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Diagrams over labelled simplices read in a bicategory

A diagram of categories over labelled simplices with the Segal condition is read in a bicategory
by functors on the edges and natural isomorphisms at the 2-simplices from the composite of the two
short edges to the long one. When these satisfy one equation at each 3-simplex and one at each
degenerate 2-simplex, they preserve composition with its coherence.

## Main definitions and results

* `StatementNotions.EdgeReading P W`: readings.
* `StatementNotions.EdgeReading.compIso_fold`: the comparison of composites in a simplex.
* `StatementNotions.EdgeReading.pseudofunctor`: the pseudofunctor of a reading.
-/

universe v u w v' u' w'

open CategoryTheory CategoryTheory.Prod Bicategory Simplicial Opposite

namespace StatementNotions

open CobordismLurie CobordismLurie.LabelledSimplex CobordismLurie.IsSegalDiagram

variable {O : Type w} {W : Type w'} [Bicategory.{v', u'} W]

/-- Two ways to compose three comparisons agree when they do at a 3-simplex. -/
theorem comp_assoc_of_simplex {p q r s : W} {x x' : p ⟶ q} {y y' : q ⟶ r} {z z' : r ⟶ s}
    {xy xy' : p ⟶ r} {yz yz' : q ⟶ s} {e : p ⟶ s} (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z')
    {c₁ : x ≫ y ⟶ xy} {u₁ : xy ⟶ xy'} {g₁ : x' ≫ y' ⟶ xy'}
    (h₁ : c₁ ≫ u₁ = (f ▷ y ≫ x' ◁ g) ≫ g₁) {c₂ : y ≫ z ⟶ yz} {u₂ : yz ⟶ yz'} {g₂ : y' ≫ z' ⟶ yz'}
    (h₂ : c₂ ≫ u₂ = (g ▷ z ≫ y' ◁ h) ≫ g₂) {g₃ : xy' ≫ z' ⟶ e} {g₄ : x' ≫ yz' ⟶ e}
    (hT : g₁ ▷ z' ≫ g₃ = (α_ x' y' z').hom ≫ x' ◁ g₂ ≫ g₄) :
    c₁ ▷ z ≫ (u₁ ▷ z ≫ xy' ◁ h) ≫ g₃ =
      (α_ x y z).hom ≫ x ◁ c₂ ≫ (f ▷ yz ≫ x' ◁ u₂) ≫ g₄ := by
  calc c₁ ▷ z ≫ (u₁ ▷ z ≫ xy' ◁ h) ≫ g₃
      = (c₁ ≫ u₁) ▷ z ≫ xy' ◁ h ≫ g₃ := by simp
    _ = (f ▷ y ≫ x' ◁ g) ▷ z ≫ (x' ≫ y') ◁ h ≫ g₁ ▷ z' ≫ g₃ := by
        rw [h₁, comp_whiskerRight, Category.assoc, whisker_exchange_assoc]
    _ = (α_ x y z).hom ≫ f ▷ (y ≫ z) ≫ x' ◁ ((g ▷ z ≫ y' ◁ h) ≫ g₂) ≫ g₄ := by
        rw [hT]
        simp
    _ = _ := by
        rw [← h₂]
        simp [whisker_exchange_assoc]

section Compose

variable {P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{v, u}} (hP : IsSegalDiagram P) {a b c : O}

/-- The 2-simplex chosen over two edges. -/
noncomputable def chosenSimplex (x : level P (pair a b)) (y : level P (pair b c)) :
    level P (triple a b c) :=
  have := hP.isEquivalence_pairFunctor a b c
  (pairFunctor P a b c).asEquivalence.inverse.obj (x, y)

/-- Its short edges are the two edges. -/
noncomputable def chosenPair (x : level P (pair a b)) (y : level P (pair b c)) :
    (pairFunctor P a b c).obj (chosenSimplex hP x y) ≅ (x, y) :=
  have := hP.isEquivalence_pairFunctor a b c
  (pairFunctor P a b c).asEquivalence.counitIso.app (x, y)

/-- In the 2-simplex chosen over two edges their composite is the long edge. -/
theorem fold_chosenPair (x : level P (pair a b)) (y : level P (pair b c)) :
    hP.fold (DiagramMap.selfTriangle a b c) (chosenPair hP x y).inv.1 (chosenPair hP x y).inv.2 =
      𝟙 ((pr P (edge₀₂ a b c)).obj (chosenSimplex hP x y)) := by
  have := hP.isEquivalence_pairFunctor a b c
  let S := (pairFunctor P a b c).asEquivalence
  have h : S.inverse.map (S.counitInv.app (x, y)) ≫ S.unitInv.app (S.inverse.obj (x, y)) = 𝟙 _ :=
    S.inverse_counitInv_comp (x, y)
  have k := congrArg (pr P (edge₀₂ a b c)).map h
  rw [Functor.map_comp, CategoryTheory.Functor.map_id] at k
  have e : (hP.pairIso a b c).hom.app (chosenSimplex hP x y) =
      (pr P (edge₀₂ a b c)).map (S.unitInv.app (S.inverse.obj (x, y))) :=
    (Category.id_comp _).trans (Category.comp_id _)
  rw [DiagramMap.fold_selfTriangle, e]
  exact k

/-- Functors on edges preserve composition when at every 2-simplex the composite of the values of
the two short edges is the value of the long one. -/
noncomputable def composeIso {obj : O → W} (edge : ∀ a b, level P (pair a b) ⥤ (obj a ⟶ obj b))
    (glue : ∀ {a b c : O} (T : level P (triple a b c)),
      (edge a b).obj ((pr P (edge₀₁ a b c)).obj T) ≫ (edge b c).obj ((pr P (edge₁₂ a b c)).obj T) ≅
        (edge a c).obj ((pr P (edge₀₂ a b c)).obj T))
    (x : level P (pair a b)) (y : level P (pair b c)) :
    (edge a b).obj x ≫ (edge b c).obj y ≅ (edge a c).obj ((hP.compFunctor a b c).obj (x, y)) :=
  let i := (chosenPair hP x y).symm
  whiskerRightIso ((edge a b).mapIso ((CategoryTheory.Prod.fst _ _).mapIso i)) _ ≪≫
    whiskerLeftIso _ ((edge b c).mapIso ((CategoryTheory.Prod.snd _ _).mapIso i)) ≪≫
      glue (chosenSimplex hP x y)

end Compose

/-- A reading of the edges and the 2-simplices of a diagram over labelled simplices. -/
structure EdgeReading (P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{v, u}) (W : Type w')
    [Bicategory.{v', u'} W] where
  /-- The object of a label. -/
  obj : O → W
  /-- The functor on edges. -/
  edge (a b : O) : level P (pair a b) ⥤ (obj a ⟶ obj b)
  /-- The composite of the two short edges of a 2-simplex is the long edge. -/
  glue {a b c : O} (T : level P (triple a b c)) :
    (edge a b).obj ((pr P (edge₀₁ a b c)).obj T) ≫ (edge b c).obj ((pr P (edge₁₂ a b c)).obj T) ≅
      (edge a c).obj ((pr P (edge₀₂ a b c)).obj T)
  /-- This is natural. -/
  glue_natural {a b c : O} {T T' : level P (triple a b c)} (φ : T ⟶ T') :
    ((edge a b).map ((pr P (edge₀₁ a b c)).map φ) ▷ _ ≫
        _ ◁ (edge b c).map ((pr P (edge₁₂ a b c)).map φ)) ≫ (glue T').hom =
      (glue T).hom ≫ (edge a c).map ((pr P (edge₀₂ a b c)).map φ)

namespace EdgeReading

variable {P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{v, u}} (R : EdgeReading P W) {t t' : LabelledSimplex O}
  {a b c d : O} {ea : pair a b ⟶ t} {eb : pair b c ⟶ t} {ec : pair a c ⟶ t}

/-- Two morphisms of edges side by side. -/
def beside {x x' : level P (pair a b)} {y y' : level P (pair b c)} (f : x ⟶ x') (g : y ⟶ y') :
    (R.edge a b).obj x ≫ (R.edge b c).obj y ⟶ (R.edge a b).obj x' ≫ (R.edge b c).obj y' :=
  (R.edge a b).map f ▷ _ ≫ _ ◁ (R.edge b c).map g

theorem beside_comp {x x' x'' : level P (pair a b)} {y y' y'' : level P (pair b c)} (f : x ⟶ x')
    (f' : x' ⟶ x'') (g : y ⟶ y') (g' : y' ⟶ y'') :
    R.beside f g ≫ R.beside f' g' = R.beside (f ≫ f') (g ≫ g') := by
  simp only [beside, Functor.map_comp, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [whisker_exchange_assoc]

instance isIso_beside {x x' : level P (pair a b)} {y y' : level P (pair b c)} (f : x ⟶ x')
    (g : y ⟶ y') [IsIso f] [IsIso g] : IsIso (R.beside f g) := by
  unfold beside
  infer_instance

/-- The composite of the two short edges of a 2-simplex of a labelled simplex. -/
def glueAt (s : TriangleOn ea eb ec) (T : level P t) :
    (R.edge a b).obj ((pr P ea).obj T) ≫ (R.edge b c).obj ((pr P eb).obj T) ⟶
      (R.edge a c).obj ((pr P ec).obj T) :=
  R.beside ((cmp _ _ s.fst_eq).app T).hom ((cmp _ _ s.snd_eq).app T).hom ≫
    (R.glue ((pr P s.map).obj T)).hom ≫ (R.edge a c).map ((cmp _ _ s.long_eq).app T).inv

instance isIso_glueAt (s : TriangleOn ea eb ec) (T : level P t) : IsIso (R.glueAt s T) := by
  unfold glueAt
  infer_instance

/-- At a 2-simplex of a simplex the value is that of its face, up to equalities of edges. -/
theorem exists_glueAt_eq (s : TriangleOn ea eb ec) (T : level P t) :
    ∃ p q, R.glueAt s T = eqToHom p ≫ (R.glue ((pr P s.map).obj T)).hom ≫ eqToHom q := by
  refine ⟨congrArg₂ (fun x y => (R.edge a b).obj x ≫ (R.edge b c).obj y)
    (Functor.congr_obj (pr_comp _ _ s.fst_eq) T) (Functor.congr_obj (pr_comp _ _ s.snd_eq) T),
    congrArg (R.edge a c).obj (Functor.congr_obj (pr_comp _ _ s.long_eq) T).symm, ?_⟩
  obtain ⟨f, rfl, rfl, rfl⟩ := s
  simp [glueAt, beside, IsSegalDiagram.cmp, eqToHom_map]

/-- It is natural. -/
theorem beside_glueAt (s : TriangleOn ea eb ec) {T T' : level P t} (φ : T ⟶ T') :
    R.beside ((pr P ea).map φ) ((pr P eb).map φ) ≫ R.glueAt s T' =
      R.glueAt s T ≫ (R.edge a c).map ((pr P ec).map φ) := by
  have h : R.beside _ _ ≫ _ = _ := R.glue_natural ((pr P s.map).map φ)
  simp only [glueAt, Category.assoc, ← Functor.map_comp]
  rw [← Category.assoc, R.beside_comp]
  have e₁ := (cmp _ _ s.fst_eq).hom.naturality φ
  have e₂ := (cmp _ _ s.snd_eq).hom.naturality φ
  have e₃ := (cmp _ _ s.long_eq).inv.naturality φ
  simp only [Iso.app_hom, Iso.app_inv] at *
  rw [e₁, e₂, ← e₃, Functor.map_comp, ← R.beside_comp, Category.assoc]
  congr 1
  exact (reassoc_of% h) _

/-- The value at an image is the value at the object along the pushed forward 2-simplex. -/
theorem glueAt_comp (s : TriangleOn ea eb ec) (h : t ⟶ t') {ea' : pair a b ⟶ t'}
    {eb' : pair b c ⟶ t'} {ec' : pair a c ⟶ t'} (ha : ea ≫ h = ea') (hb : eb ≫ h = eb')
    (hc : ec ≫ h = ec') (s' : TriangleOn ea' eb' ec') (T : level P t') :
    R.glueAt s' T ≫ (R.edge a c).map ((cmp ec h hc).app T).hom =
      R.beside ((cmp ea h ha).app T).hom ((cmp eb h hb).app T).hom ≫
        R.glueAt s ((pr P h).obj T) := by
  obtain ⟨f, rfl, rfl, rfl⟩ := s
  obtain ⟨f', hfa, hfb, hfc⟩ := s'
  obtain rfl : f ≫ h = f' :=
    TriangleOn.map_eq ⟨f ≫ h, by rw [← Category.assoc]; exact ha,
      by rw [← Category.assoc]; exact hb,
      by rw [← Category.assoc]; exact hc⟩ ⟨f', hfa, hfb, hfc⟩
  subst ha hb hc
  have hS : (pr P (f ≫ h)).obj T = (pr P f).obj ((pr P h).obj T) :=
    Functor.congr_obj (pr_comp f h rfl) T
  have k : R.beside _ _ ≫ _ = _ := R.glue_natural (eqToHom hS)
  have k' := congrArg (· ≫ (R.edge a c).map ((pr P (edge₀₂ a b c)).map (eqToHom hS.symm))) k
  simp only [Category.assoc, ← Functor.map_comp, eqToHom_trans, eqToHom_refl,
    CategoryTheory.Functor.map_id, Category.comp_id] at k'
  simp only [glueAt, ← k', Category.assoc, ← Functor.map_comp]
  simp only [← Category.assoc, R.beside_comp]
  simp only [IsSegalDiagram.cmp, eqToIso.hom, eqToIso.inv, Iso.app_hom, Iso.app_inv, eqToHom_app,
    eqToHom_map, eqToHom_trans, Category.assoc]

/-! ### Composites -/

open DiagramMap (selfTriangle)

/-- The value at a 2-simplex itself. -/
theorem glueAt_selfTriangle (T : level P (triple a b c)) :
    R.glueAt (selfTriangle a b c) T = (R.glue T).hom := by
  obtain ⟨p, q, h⟩ := R.exists_glueAt_eq (selfTriangle a b c) T
  have k : ∀ {T' : level P (triple a b c)} (_ : T' = T) p q,
      eqToHom p ≫ (R.glue T').hom ≫ eqToHom q = (R.glue T).hom := by
    rintro _ rfl _ _
    simp
  exact h.trans (k (Functor.congr_obj (congrArg Cat.Hom.toFunctor (P.map_id _)) T) p q)

variable (hP : IsSegalDiagram P)

/-- The composite of two edges is read as the composite, by the value at the 2-simplex chosen over
the two edges. -/
noncomputable abbrev compIso (x : level P (pair a b)) (y : level P (pair b c)) :
    (R.edge a b).obj x ≫ (R.edge b c).obj y ≅
      (R.edge a c).obj ((hP.compFunctor a b c).obj (x, y)) :=
  composeIso hP R.edge R.glue x y

theorem compIso_hom (x : level P (pair a b)) (y : level P (pair b c)) :
    (R.compIso hP x y).hom = R.beside (chosenPair hP x y).inv.1 (chosenPair hP x y).inv.2 ≫
      (R.glue (chosenSimplex hP x y)).hom :=
  (Category.assoc ..).symm

/-- The comparison of composites carries foldings to the values at 2-simplices. -/
theorem compIso_fold (s : TriangleOn ea eb ec) {T : level P t} {x : level P (pair a b)}
    {y : level P (pair b c)} (ix : x ⟶ (pr P ea).obj T) (iy : y ⟶ (pr P eb).obj T) :
    (R.compIso hP x y).hom ≫ (R.edge a c).map (hP.fold s ix iy) =
      R.beside ix iy ≫ R.glueAt s T := by
  have := hP.isEquivalence_pairFunctor a b c
  let i := (chosenPair hP x y).symm
  obtain ⟨φ, hφ⟩ := (pairFunctor P a b c).map_surjective (X := chosenSimplex hP x y)
    (Y := (pr P s.map).obj T) (i.inv ≫ ((ix ≫ ((IsSegalDiagram.cmp _ _ s.fst_eq).app T).hom) ×ₘ
      (iy ≫ ((IsSegalDiagram.cmp _ _ s.snd_eq).app T).hom)))
  have h : i.hom ≫ (pairFunctor P a b c).map φ =
      (ix ≫ ((IsSegalDiagram.cmp _ _ s.fst_eq).app T).hom) ×ₘ
        (iy ≫ ((IsSegalDiagram.cmp _ _ s.snd_eq).app T).hom) :=
    (congrArg (i.hom ≫ ·) hφ).trans (i.hom_inv_id_assoc _)
  have h₀ : i.hom.1 ≫ (pr P (edge₀₁ a b c)).map φ = _ := congrArg Prod.fst h
  have h₁ : i.hom.2 ≫ (pr P (edge₁₂ a b c)).map φ = _ := congrArg Prod.snd h
  have hf : hP.fold s ix iy ≫ ((IsSegalDiagram.cmp _ _ s.long_eq).app T).hom =
      (pr P (edge₀₂ a b c)).map φ :=
    (hP.fold_comp (selfTriangle a b c) s.map s.fst_eq s.snd_eq s.long_eq s ix iy).trans
      ((congrArg₂ (hP.fold _) h₀.symm h₁.symm).trans
        ((hP.fold_comp_map _ i.hom.1 i.hom.2 φ).symm.trans
          ((congrArg (· ≫ _) (fold_chosenPair hP x y)).trans (Category.id_comp _))))
  rw [← cancel_mono ((R.edge a c).map ((IsSegalDiagram.cmp _ _ s.long_eq).app T).hom)]
  simp only [Category.assoc]
  rw [R.glueAt_comp (selfTriangle a b c) s.map s.fst_eq s.snd_eq s.long_eq, ← Functor.map_comp, hf,
    ← Category.assoc (R.beside _ _), R.beside_comp]
  refine Eq.trans ?_ (congrArg₂ (fun p q => R.beside p q ≫ _) h₀ h₁)
  rw [← R.beside_comp, Category.assoc, R.beside_glueAt, R.glueAt_selfTriangle]
  exact (congrArg (· ≫ _) (R.compIso_hom hP x y)).trans (Category.assoc ..)

/-- The comparison of composites is natural. -/
theorem compIso_naturality {x x' : level P (pair a b)} {y y' : level P (pair b c)} (f : x ⟶ x')
    (g : y ⟶ y') :
    R.beside f g ≫ (R.compIso hP x' y').hom =
      (R.compIso hP x y).hom ≫ (R.edge a c).map ((hP.compFunctor a b c).map (f ×ₘ g)) := by
  let s := selfTriangle a b c
  let i := (chosenPair hP x' y').inv
  have : IsIso (hP.fold s i.1 i.2) := (fold_chosenPair hP x' y').symm ▸ IsIso.id _
  rw [← cancel_mono ((R.edge a c).map (hP.fold s i.1 i.2)), Category.assoc, Category.assoc,
    R.compIso_fold hP s, ← Functor.map_comp, hP.map_comp_fold, R.compIso_fold hP s,
    ← Category.assoc, R.beside_comp]

/-- The image of a whiskering on the left. -/
theorem map_compFunctor_left (x : level P (pair a b)) {y y' : level P (pair b c)} (g : y ⟶ y') :
    (R.edge a c).map ((hP.compFunctor a b c).map (𝟙 x ×ₘ g)) =
      (R.compIso hP x y).inv ≫ (R.edge a b).obj x ◁ (R.edge b c).map g ≫
        (R.compIso hP x y').hom := by
  rw [Iso.eq_inv_comp, ← R.compIso_naturality]
  simp [beside]

/-- The image of a whiskering on the right. -/
theorem map_compFunctor_right {x x' : level P (pair a b)} (f : x ⟶ x') (y : level P (pair b c)) :
    (R.edge a c).map ((hP.compFunctor a b c).map (f ×ₘ 𝟙 y)) =
      (R.compIso hP x y).inv ≫ (R.edge a b).map f ▷ (R.edge b c).obj y ≫
        (R.compIso hP x' y).hom := by
  rw [Iso.eq_inv_comp, ← R.compIso_naturality]
  simp [beside]

/-- The equation of a reading at the 3-simplices: gluing the first two edges first is gluing the
last two first. -/
def IsAssociative : Prop :=
  ∀ {a b c d : O} (T : level P (quadruple a b c d)),
    R.glueAt (face₀₁₂ a b c d) T ▷ (R.edge c d).obj ((pr P (quadEdge₂₃ a b c d)).obj T) ≫
        R.glueAt (face₀₂₃ a b c d) T =
      (α_ _ _ _).hom ≫ (R.edge a b).obj ((pr P (quadEdge₀₁ a b c d)).obj T) ◁
          R.glueAt (face₁₂₃ a b c d) T ≫ R.glueAt (face₀₁₃ a b c d) T

/-- The comparisons of composites carry the associator to the associator. -/
theorem compIso_assoc (hR : R.IsAssociative) (x : level P (pair a b)) (y : level P (pair b c))
    (z : level P (pair c d)) :
    (R.compIso hP x y).hom ▷ (R.edge c d).obj z ≫
        (R.compIso hP ((hP.compFunctor a b c).obj (x, y)) z).hom ≫
          (R.edge a d).map (hP.assocIso x y z).hom =
      (α_ _ _ _).hom ≫ (R.edge a b).obj x ◁ (R.compIso hP y z).hom ≫
        (R.compIso hP x ((hP.compFunctor b c d).obj (y, z))).hom := by
  let ix := hP.tripleIso₁ x y z
  let iy := hP.tripleIso₂ x y z
  let iz := hP.tripleIso₃ x y z
  let s₁ := face₀₁₂ a b c d
  let s₂ := face₁₂₃ a b c d
  let s₃ := face₀₂₃ a b c d
  let s₄ := face₀₁₃ a b c d
  have : IsIso (hP.fold s₄ ix.hom (hP.fold s₂ iy.hom iz.hom)) := inferInstance
  rw [← cancel_mono ((R.edge a d).map (hP.fold s₄ ix.hom (hP.fold s₂ iy.hom iz.hom)))]
  simp only [Category.assoc]
  rw [← Functor.map_comp, hP.assocIso_fold s₁ s₂ s₃ s₄, R.compIso_fold hP s₃, R.compIso_fold hP s₄]
  exact comp_assoc_of_simplex _ _ _ (R.compIso_fold hP s₁ ix.hom iy.hom)
    (R.compIso_fold hP s₂ iy.hom iz.hom) (hR (hP.lift (spineTriple x y z)))

variable (base : ∀ a : O, level P (point a))

/-- Units of a reading: the degenerate edge at a label is the identity, and the values at the
degenerate 2-simplices are the unitors. -/
structure Units where
  /-- The identity is the degenerate edge. -/
  unit (a : O) : 𝟙 (R.obj a) ≅ (R.edge a a).obj (unitObj base a)
  /-- The value at the 2-simplex with a degenerate first edge. -/
  left {a b : O} (x : level P (pair a b)) :
    (unit a).hom ▷ _ ≫ (R.edge a a).map (hP.baseIso base ((pair a b).vertex 0) x).hom ▷ _ ≫
      R.glueAt (TriangleOn.unitLeft ((pair a b).vertex 0) (𝟙 _) rfl) x = (λ_ _).hom
  /-- The value at the 2-simplex with a degenerate second edge. -/
  right {a b : O} (x : level P (pair a b)) :
    _ ◁ (unit b).hom ≫ _ ◁ (R.edge b b).map (hP.baseIso base ((pair a b).vertex 1) x).hom ≫
      R.glueAt (TriangleOn.unitRight (𝟙 _) ((pair a b).vertex 1) rfl) x = (ρ_ _).hom

variable {R hP base} (U : R.Units hP base)

/-- The comparisons of composites and units carry the left unitor to the left unitor. -/
theorem Units.compIso_leftIso (x : level P (pair a b)) :
    (U.unit a).hom ▷ (R.edge a b).obj x ≫ (R.compIso hP (unitObj base a) x).hom ≫
      (R.edge a b).map (hP.leftIso base x).hom = (λ_ ((R.edge a b).obj x)).hom := by
  let w : point a ⟶ pair a b := (pair a b).vertex 0
  let s : TriangleOn (degen a ≫ w) (𝟙 (pair a b)) (𝟙 _) := TriangleOn.unitLeft w _ rfl
  rw [← cancel_mono ((R.edge a b).map (idIso.app x).hom)]
  simp only [Category.assoc]
  rw [← Functor.map_comp, hP.leftIso_fold base w rfl s, R.compIso_fold hP s]
  refine Eq.trans ?_ (leftUnitor_naturality ((R.edge a b).map (idIso.app x).hom))
  rw [← U.left x]
  simp only [beside, Category.assoc]
  rw [whisker_exchange_assoc, whisker_exchange_assoc]
  rfl

/-- The comparisons of composites and units carry the right unitor to the right unitor. -/
theorem Units.compIso_rightIso (x : level P (pair a b)) :
    (R.edge a b).obj x ◁ (U.unit b).hom ≫ (R.compIso hP x (unitObj base b)).hom ≫
      (R.edge a b).map (hP.rightIso base x).hom = (ρ_ ((R.edge a b).obj x)).hom := by
  let w : point b ⟶ pair a b := (pair a b).vertex 1
  let s : TriangleOn (𝟙 (pair a b)) (degen b ≫ w) (𝟙 _) := TriangleOn.unitRight _ w rfl
  rw [← cancel_mono ((R.edge a b).map (idIso.app x).hom)]
  simp only [Category.assoc]
  rw [← Functor.map_comp, hP.rightIso_fold base w rfl s, R.compIso_fold hP s]
  refine Eq.trans ?_ (rightUnitor_naturality ((R.edge a b).map (idIso.app x).hom))
  rw [← U.right x]
  simp only [beside, Category.assoc]
  rw [whisker_exchange_assoc]

end EdgeReading

section Pseudofunctor

open HigherCat

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} {hX : IsNFoldSegal X}
  (R : EdgeReading (simplexDiagram hX).toFunctor W)

/-- **A reading with associative and unital values is a pseudofunctor** on the homotopy
2-category. -/
noncomputable def EdgeReading.pseudofunctor (hR : R.IsAssociative)
    (U : R.Units (isSegalDiagram_simplexDiagram hX) (HomotopyBicategory.basePoint hX)) :
    HomotopyBicategory X hX ⥤ᵖ W :=
  let hP := isSegalDiagram_simplexDiagram hX
  { obj a := R.obj a.obj
    map {a b} f := (R.edge a.obj b.obj).obj f
    map₂ {a b} _ _ η := (R.edge a.obj b.obj).map η
    map₂_id {a b} f := (R.edge a.obj b.obj).map_id f
    map₂_comp {a b} _ _ _ η ζ := (R.edge a.obj b.obj).map_comp η ζ
    mapId a := (U.unit a.obj).symm
    mapComp f g := (R.compIso hP f g).symm
    map₂_whisker_left f _ _ η := R.map_compFunctor_left hP f η
    map₂_whisker_right η f := R.map_compFunctor_right hP η f
    map₂_associator f g h := by
      have k := R.compIso_assoc hP hR f g h
      show (R.edge _ _).map (hP.assocIso f g h).hom = (R.compIso hP _ h).inv ≫
        (R.compIso hP f g).inv ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ (R.compIso hP g h).hom ≫
          (R.compIso hP f _).hom
      rw [← k]
      simp
    map₂_left_unitor f := by
      show (R.edge _ _).map (hP.leftIso _ f).hom =
        (R.compIso hP _ f).inv ≫ (U.unit _).inv ▷ _ ≫ (λ_ _).hom
      rw [← U.compIso_leftIso f]
      simp
    map₂_right_unitor f := by
      show (R.edge _ _).map (hP.rightIso _ f).hom =
        (R.compIso hP f _).inv ≫ _ ◁ (U.unit _).inv ≫ (ρ_ _).hom
      rw [← U.compIso_rightIso f]
      simp }

variable {R} (hR : R.IsAssociative)
  (U : R.Units (isSegalDiagram_simplexDiagram hX) (HomotopyBicategory.basePoint hX))
  {edge : ∀ a b, level (simplexDiagram hX).toFunctor (pair a b) ⥤ (R.obj a ⟶ R.obj b)}
  (he : ∀ a b, edge a b = R.edge a b)
  {glue : ∀ {a b c} (T : level (simplexDiagram hX).toFunctor (triple a b c)),
    (edge a b).obj ((pr _ (edge₀₁ a b c)).obj T) ≫ (edge b c).obj ((pr _ (edge₁₂ a b c)).obj T) ≅
      (edge a c).obj ((pr _ (edge₀₂ a b c)).obj T)}
  (hg : ∀ {a b c} (T : level (simplexDiagram hX).toFunctor (triple a b c)), glue T ≍ R.glue T)
  {unit : ∀ a, 𝟙 (R.obj a) ≅ (edge a a).obj (unitObj (HomotopyBicategory.basePoint hX) a)}
  (hu : ∀ a, unit a ≍ U.unit a)

include he hg in
theorem EdgeReading.eq_of_forall : edge = R.edge ∧ @glue ≍ @R.glue := by
  obtain rfl : edge = R.edge := funext fun a => funext (he a)
  exact ⟨rfl, heq_of_eq (funext fun _ => funext fun _ => funext fun _ => funext fun T =>
    eq_of_heq (hg T))⟩

/-- The pseudofunctor of a reading, with other names of its values. -/
noncomputable def EdgeReading.pseudofunctorCopy : HomotopyBicategory X hX ⥤ᵖ W where
  obj a := R.obj a.obj
  map {a b} f := (edge a.obj b.obj).obj f
  map₂ {a b} _ _ η := (edge a.obj b.obj).map η
  map₂_id {a b} f := (edge a.obj b.obj).map_id f
  map₂_comp {a b} _ _ _ η ζ := (edge a.obj b.obj).map_comp η ζ
  mapId a := (unit a.obj).symm
  mapComp f g := (composeIso (isSegalDiagram_simplexDiagram hX) edge glue f g).symm
  map₂_whisker_left := by
    obtain ⟨rfl, ⟨⟩⟩ := eq_of_forall he hg
    exact (R.pseudofunctor hR U).map₂_whisker_left
  map₂_whisker_right := by
    obtain ⟨rfl, ⟨⟩⟩ := eq_of_forall he hg
    exact (R.pseudofunctor hR U).map₂_whisker_right
  map₂_associator := by
    obtain ⟨rfl, ⟨⟩⟩ := eq_of_forall he hg
    exact (R.pseudofunctor hR U).map₂_associator
  map₂_left_unitor := by
    obtain ⟨rfl, ⟨⟩⟩ := eq_of_forall he hg
    obtain rfl : unit = U.unit := funext fun a => eq_of_heq (hu a)
    exact (R.pseudofunctor hR U).map₂_left_unitor
  map₂_right_unitor := by
    obtain ⟨rfl, ⟨⟩⟩ := eq_of_forall he hg
    obtain rfl : unit = U.unit := funext fun a => eq_of_heq (hu a)
    exact (R.pseudofunctor hR U).map₂_right_unitor

end Pseudofunctor

end StatementNotions
