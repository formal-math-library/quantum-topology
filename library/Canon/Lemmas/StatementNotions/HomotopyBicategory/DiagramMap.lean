/-
Maps of diagrams of categories over labelled simplices.
-/
import Canon.CobordismLurie.SegalDiagram

/-!
# Maps of diagrams over labelled simplices

Functors between two diagrams of categories over labelled simplices with the Segal condition that
commute with the maps of simplices preserve the composition of edges, the units and the coherence
isomorphisms, up to comparisons that can be read in any simplex.

## Main definitions and results

* `StatementNotions.DiagramMap P Q r`: maps of diagrams along a map `r` of labels.
* `StatementNotions.DiagramMap.compIso`: the comparison of composites.
* `StatementNotions.DiagramMap.compIso_fold`: the comparison of composites in a simplex.
* `StatementNotions.DiagramMap.map_compFunctor_left`, `map_compFunctor_right`, `map_assocIso`,
  `map_leftIso`, `map_rightIso`: the images of whiskerings, associators and unitors.
-/

universe v u w v' u' w'

open CategoryTheory CategoryTheory.Prod Simplicial Opposite

namespace StatementNotions

open CobordismLurie CobordismLurie.LabelledSimplex CobordismLurie.IsSegalDiagram

variable {O : Type w} {O' : Type w'}

/-- A map of diagrams over labelled simplices along a map `r` of labels: functors from every simplex
to the simplex with the images of its labels that commute with the maps of simplices. -/
def DiagramMap (P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{v, u}) (Q : (LabelledSimplex O')ᵒᵖ ⥤ Cat.{v', u'})
    (r : O → O') : Type (max u v u' v' w w') :=
  {F : ∀ {N : ℕ} {x : Fin (N + 1) → O} {y : Fin (N + 1) → O'}, (∀ i, r (x i) = y i) →
      (level P ⟨N, x⟩ ⥤ level Q ⟨N, y⟩) //
    ∀ {M N : ℕ} {x : Fin (M + 1) → O} {y : Fin (M + 1) → O'} {x' : Fin (N + 1) → O}
      {y' : Fin (N + 1) → O'} (h : ∀ i, r (x i) = y i) (h' : ∀ i, r (x' i) = y' i)
      (f : (⟨M, x⟩ : LabelledSimplex O) ⟶ ⟨N, x'⟩) (g : (⟨M, y⟩ : LabelledSimplex O') ⟶ ⟨N, y'⟩),
      f.1 = g.1 → pr P f ⋙ F h = F h' ⋙ pr Q g}

namespace DiagramMap

/-! ### Images of labels -/

section Image

variable (r : O → O')

/-- The image of the label of a 0-simplex. -/
theorem image_point (a : O) : ∀ i, r (![a] i) = (![r a] : Fin 1 → O') i :=
  Fin.forall_fin_one.2 rfl

/-- The images of the labels of an edge. -/
theorem image_pair (a b : O) : ∀ i, r (![a, b] i) = (![r a, r b] : Fin 2 → O') i :=
  Fin.forall_fin_two.2 ⟨rfl, rfl⟩

/-- The images of the labels of a 2-simplex. -/
theorem image_triple (a b c : O) : ∀ i, r (![a, b, c] i) = (![r a, r b, r c] : Fin 3 → O') i :=
  Fin.forall_fin_succ.2 ⟨rfl, image_pair r b c⟩

/-- The images of the labels of a 3-simplex. -/
theorem image_quadruple (a b c d : O) :
    ∀ i, r (![a, b, c, d] i) = (![r a, r b, r c, r d] : Fin 4 → O') i :=
  Fin.forall_fin_succ.2 ⟨rfl, image_triple r b c d⟩

end Image

variable {P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{v, u}} {Q : (LabelledSimplex O')ᵒᵖ ⥤ Cat.{v', u'}}
  {r : O → O'} (θ : DiagramMap P Q r)

/-- The functor at a simplex. -/
abbrev app {N : ℕ} {x : Fin (N + 1) → O} {y : Fin (N + 1) → O'} (h : ∀ i, r (x i) = y i) :
    level P ⟨N, x⟩ ⥤ level Q ⟨N, y⟩ :=
  θ.1 h

/-! ### Restriction before and after the functors -/

section Comparison

variable {L M N : ℕ} {x : Fin (L + 1) → O} {y : Fin (L + 1) → O'} {x' : Fin (M + 1) → O}
  {y' : Fin (M + 1) → O'} {x'' : Fin (N + 1) → O} {y'' : Fin (N + 1) → O'}
  (h : ∀ i, r (x i) = y i) (h' : ∀ i, r (x' i) = y' i) (h'' : ∀ i, r (x'' i) = y'' i)

/-- The comparison of restriction before and after the functors. -/
def commIso (f : (⟨L, x⟩ : LabelledSimplex O) ⟶ ⟨M, x'⟩)
    (g : (⟨L, y⟩ : LabelledSimplex O') ⟶ ⟨M, y'⟩) (e : f.1 = g.1) :
    pr P f ⋙ θ.app h ≅ θ.app h' ⋙ pr Q g :=
  eqToIso (θ.2 h h' f g e)

/-- The comparison at a composite of maps of simplices. -/
theorem commIso_comp (f : (⟨L, x⟩ : LabelledSimplex O) ⟶ ⟨M, x'⟩)
    (g : (⟨L, y⟩ : LabelledSimplex O') ⟶ ⟨M, y'⟩) (e : f.1 = g.1)
    (f' : (⟨M, x'⟩ : LabelledSimplex O) ⟶ ⟨N, x''⟩)
    (g' : (⟨M, y'⟩ : LabelledSimplex O') ⟶ ⟨N, y''⟩) (e' : f'.1 = g'.1)
    {f'' : (⟨L, x⟩ : LabelledSimplex O) ⟶ ⟨N, x''⟩}
    {g'' : (⟨L, y⟩ : LabelledSimplex O') ⟶ ⟨N, y''⟩} (e'' : f''.1 = g''.1)
    (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') (W : level P ⟨N, x''⟩) :
    (θ.app h).map ((IsSegalDiagram.cmp f f' hf).hom.app W) ≫
        (θ.commIso h h' f g e).hom.app ((pr P f').obj W) ≫
          (pr Q g).map ((θ.commIso h' h'' f' g' e').hom.app W) =
      (θ.commIso h h'' f'' g'' e'').hom.app W ≫
        (IsSegalDiagram.cmp g g' hg).hom.app ((θ.app h'').obj W) := by
  simp [commIso, IsSegalDiagram.cmp, eqToHom_app, eqToHom_map]

/-- The comparison at a composite and a morphism into a restriction. -/
theorem map_comp_commIso (f : (⟨L, x⟩ : LabelledSimplex O) ⟶ ⟨M, x'⟩)
    (g : (⟨L, y⟩ : LabelledSimplex O') ⟶ ⟨M, y'⟩) (e : f.1 = g.1)
    (f' : (⟨M, x'⟩ : LabelledSimplex O) ⟶ ⟨N, x''⟩)
    (g' : (⟨M, y'⟩ : LabelledSimplex O') ⟶ ⟨N, y''⟩) (e' : f'.1 = g'.1)
    {f'' : (⟨L, x⟩ : LabelledSimplex O) ⟶ ⟨N, x''⟩}
    {g'' : (⟨L, y⟩ : LabelledSimplex O') ⟶ ⟨N, y''⟩} (e'' : f''.1 = g''.1)
    (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') {V : level P ⟨M, x'⟩} {W : level P ⟨N, x''⟩}
    {z : level P ⟨L, x⟩} (φ : V ⟶ (pr P f').obj W) (j : z ⟶ (pr P f).obj V)
    (i : z ⟶ (pr P f'').obj W)
    (hi : i ≫ (IsSegalDiagram.cmp f f' hf).hom.app W = j ≫ (pr P f).map φ) :
    ((θ.app h).map i ≫ (θ.commIso h h'' f'' g'' e'').hom.app W) ≫
        (IsSegalDiagram.cmp g g' hg).hom.app ((θ.app h'').obj W) =
      ((θ.app h).map j ≫ (θ.commIso h h' f g e).hom.app V) ≫
        (pr Q g).map ((θ.app h').map φ ≫ (θ.commIso h' h'' f' g' e').hom.app W) := by
  have n := (θ.commIso h h' f g e).hom.naturality φ
  dsimp only [Functor.comp_map] at n
  rw [Category.assoc, ← θ.commIso_comp h h' h'' f g e f' g' e' e'' hf hg W,
    ← Functor.map_comp_assoc, hi, Functor.map_comp_assoc, reassoc_of% n, Functor.map_comp,
    Category.assoc]

end Comparison

/-- The functor on 0-simplices. -/
abbrev vertex (a : O) : level P (point a) ⥤ level Q (point (r a)) :=
  θ.app (image_point r a)

/-- The functor on edges. -/
abbrev edge (a b : O) : level P (pair a b) ⥤ level Q (pair (r a) (r b)) :=
  θ.app (image_pair r a b)

variable {a b c d : O} {N : ℕ} {v : Fin (N + 1) → O} {v' : Fin (N + 1) → O'}
  (hv : ∀ i, r (v i) = v' i)

/-- The comparison at an edge of a simplex. -/
abbrev edgeIso (e : pair a b ⟶ (⟨N, v⟩ : LabelledSimplex O)) (e' : pair (r a) (r b) ⟶ ⟨N, v'⟩)
    (h : e.1 = e'.1) (W : level P ⟨N, v⟩) :
    (θ.edge a b).obj ((pr P e).obj W) ≅ (pr Q e').obj ((θ.app hv).obj W) :=
  (θ.commIso (image_pair r a b) hv e e' h).app W

/-! ### Composites -/

variable (hP : IsSegalDiagram P) (hQ : IsSegalDiagram Q)

/-- The 2-simplex on three labels. -/
def selfTriangle (a b c : O) : TriangleOn (edge₀₁ a b c) (edge₁₂ a b c) (edge₀₂ a b c) :=
  ⟨𝟙 _, Category.comp_id _, Category.comp_id _, Category.comp_id _⟩

/-- Folding in a 2-simplex itself. -/
theorem fold_selfTriangle {W : level P (triple a b c)} {x : level P (pair a b)}
    {y : level P (pair b c)} (ix : x ⟶ (pr P (edge₀₁ a b c)).obj W)
    (iy : y ⟶ (pr P (edge₁₂ a b c)).obj W) :
    hP.fold (selfTriangle a b c) ix iy =
      (hP.compFunctor a b c).map (ix ×ₘ iy) ≫ (hP.pairIso a b c).hom.app W := by
  have h := NatTrans.congr (hP.pairIso a b c).hom (Functor.congr_obj
    (congrArg Cat.Hom.toFunctor (P.map_id (op (triple a b c)))) W : (pr P (𝟙 _)).obj W = W)
  rw [eqToHom_map, eqToHom_map] at h
  have h' : ∀ {A A' B B' : level P (pair a c)} (f : A ⟶ B) (p : A = A') (q : A' = A) (r : B = B')
      (s : B' = B), eqToHom p ≫ (eqToHom q ≫ f ≫ eqToHom r) ≫ eqToHom s = f := by
    rintro A _ B _ f rfl - rfl -
    simp
  simp only [fold, splitIso, IsSegalDiagram.cmp, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom,
    eqToHom_app, Iso.symm_hom, eqToIso.inv, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ · ≫ _) h).trans (h' _ _ _ _ _))

/-- The functor on 2-simplices. -/
abbrev triangle (a b c : O) : level P (triple a b c) ⥤ level Q (triple (r a) (r b) (r c)) :=
  θ.app (image_triple r a b c)

/-- The short edges of the image of a 2-simplex. -/
theorem pairFunctor_comp (a b c : O) :
    pairFunctor P a b c ⋙ (θ.edge a b).prod (θ.edge b c) =
      θ.triangle a b c ⋙ pairFunctor Q (r a) (r b) (r c) :=
  congrArg₂ Functor.prod'
    (θ.2 (image_pair r a b) (image_triple r a b c) (edge₀₁ a b c) (edge₀₁ _ _ _) rfl)
    (θ.2 (image_pair r b c) (image_triple r a b c) (edge₁₂ a b c) (edge₁₂ _ _ _) rfl)

/-- The long edge of the image of a 2-simplex. -/
theorem long_comp (a b c : O) :
    pr P (edge₀₂ a b c) ⋙ θ.edge a c = θ.triangle a b c ⋙ pr Q (edge₀₂ (r a) (r b) (r c)) :=
  θ.2 (image_pair r a c) (image_triple r a b c) (edge₀₂ a b c) (edge₀₂ _ _ _) rfl

/-- The functors on edges preserve composition: the image of a 2-simplex over two edges is a
2-simplex over their images. -/
noncomputable def compIso (x : level P (pair a b)) (y : level P (pair b c)) :
    (hQ.compFunctor (r a) (r b) (r c)).obj ((θ.edge a b).obj x, (θ.edge b c).obj y) ≅
      (θ.edge a c).obj ((hP.compFunctor a b c).obj (x, y)) :=
  have := hP.isEquivalence_pairFunctor a b c
  let S := (pairFunctor P a b c).asEquivalence
  let W := S.inverse.obj (x, y)
  (hQ.compFunctor (r a) (r b) (r c)).mapIso
      (((θ.edge a b).prod (θ.edge b c)).mapIso (S.counitIso.app (x, y)).symm ≪≫
        (eqToIso (θ.pairFunctor_comp a b c)).app W) ≪≫
    (hQ.pairIso (r a) (r b) (r c)).app ((θ.triangle a b c).obj W) ≪≫
      (eqToIso (θ.long_comp a b c)).symm.app W

/-- The comparison of composites in the chosen 2-simplex over two edges. -/
theorem exists_compIso_fold (x : level P (pair a b)) (y : level P (pair b c)) :
    ∃ (W : level P (triple a b c)) (jx : x ≅ (pr P (edge₀₁ a b c)).obj W)
      (jy : y ≅ (pr P (edge₁₂ a b c)).obj W)
      (j : (hP.compFunctor a b c).obj (x, y) ≅ (pr P (edge₀₂ a b c)).obj W),
      hP.fold (selfTriangle a b c) jx.hom jy.hom = j.hom ∧
        (θ.compIso hP hQ x y).hom ≫ (θ.edge a c).map j.hom ≫
            (θ.commIso (image_pair r a c) (image_triple r a b c) _ _ rfl).hom.app W =
          hQ.fold (selfTriangle (r a) (r b) (r c))
            ((θ.edge a b).map jx.hom ≫
              (θ.commIso (image_pair r a b) (image_triple r a b c) _ _ rfl).hom.app W)
            ((θ.edge b c).map jy.hom ≫
              (θ.commIso (image_pair r b c) (image_triple r a b c) _ _ rfl).hom.app W) := by
  have := hP.isEquivalence_pairFunctor a b c
  let S := (pairFunctor P a b c).asEquivalence
  let W := S.inverse.obj (x, y)
  let κ := (S.counitIso.app (x, y)).symm
  refine ⟨W, (CategoryTheory.Prod.fst _ _).mapIso κ, (CategoryTheory.Prod.snd _ _).mapIso κ,
    Iso.refl _, ?_, ?_⟩
  · rw [fold_selfTriangle]
    have h : (hP.pairIso a b c).hom.app W = (pr P (edge₀₂ a b c)).map (S.unitIso.inv.app W) :=
      (Category.id_comp _).trans (Category.comp_id _)
    refine (congrArg (_ ≫ ·) h).trans ?_
    exact ((pr P (edge₀₂ a b c)).map_comp (S.inverse.map κ.hom) (S.unitIso.inv.app W)).symm.trans
      ((congrArg _ (S.inverse_counitInv_comp (x, y))).trans (CategoryTheory.Functor.map_id _ _))
  · have h : ∀ {F F' : level P (triple a b c) ⥤ level Q (pair (r a) (r b))}
        {G G' : level P (triple a b c) ⥤ level Q (pair (r b) (r c))} (p : F = F') (q : G = G'),
        (eqToIso (congrArg₂ Functor.prod' p q)).hom.app W =
          (eqToIso p).hom.app W ×ₘ (eqToIso q).hom.app W := by
      rintro F _ G _ rfl rfl
      rfl
    have h' : (θ.compIso hP hQ x y).hom = (hQ.compFunctor (r a) (r b) (r c)).map
        (((θ.edge a b).map κ.hom.1 ≫
            (θ.commIso (image_pair r a b) (image_triple r a b c) _ _ rfl).hom.app W) ×ₘ
          ((θ.edge b c).map κ.hom.2 ≫
            (θ.commIso (image_pair r b c) (image_triple r a b c) _ _ rfl).hom.app W)) ≫
        (hQ.pairIso (r a) (r b) (r c)).hom.app ((θ.triangle a b c).obj W) ≫
          (eqToIso (θ.long_comp a b c)).inv.app W :=
      congrArg (fun q => (hQ.compFunctor (r a) (r b) (r c)).map
        (((θ.edge a b).prod (θ.edge b c)).map κ.hom ≫ q) ≫
          (hQ.pairIso (r a) (r b) (r c)).hom.app ((θ.triangle a b c).obj W) ≫
            (eqToIso (θ.long_comp a b c)).inv.app W)
        (h (θ.2 (image_pair r a b) (image_triple r a b c) _ _ rfl)
          (θ.2 (image_pair r b c) (image_triple r a b c) _ _ rfl))
    have h'' : (eqToIso (θ.long_comp a b c)).inv.app W ≫
        (θ.edge a c).map (𝟙 ((pr P (edge₀₂ a b c)).obj W)) ≫
          (θ.commIso (image_pair r a c) (image_triple r a b c) _ _ rfl).hom.app W = 𝟙 _ := by
      rw [CategoryTheory.Functor.map_id]
      simp [commIso]
    rw [fold_selfTriangle, h']
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h'').trans (Category.comp_id _))))

/-- The comparison of composites carries foldings to foldings. -/
theorem compIso_fold {ea : pair a b ⟶ (⟨N, v⟩ : LabelledSimplex O)} {eb : pair b c ⟶ ⟨N, v⟩}
    {ec : pair a c ⟶ ⟨N, v⟩} (s : TriangleOn ea eb ec)
    {ea' : pair (r a) (r b) ⟶ (⟨N, v'⟩ : LabelledSimplex O')} {eb' : pair (r b) (r c) ⟶ ⟨N, v'⟩}
    {ec' : pair (r a) (r c) ⟶ ⟨N, v'⟩} (s' : TriangleOn ea' eb' ec') (ha : ea.1 = ea'.1)
    (hb : eb.1 = eb'.1) (hc : ec.1 = ec'.1) {W : level P ⟨N, v⟩} {x : level P (pair a b)}
    {y : level P (pair b c)} (ix : x ⟶ (pr P ea).obj W) (iy : y ⟶ (pr P eb).obj W) :
    (θ.compIso hP hQ x y).hom ≫ (θ.edge a c).map (hP.fold s ix iy) ≫
        (θ.edgeIso hv ec ec' hc W).hom =
      hQ.fold s' ((θ.edge a b).map ix ≫ (θ.edgeIso hv ea ea' ha W).hom)
        ((θ.edge b c).map iy ≫ (θ.edgeIso hv eb eb' hb W).hom) := by
  obtain ⟨V, jx, jy, j, hj, hV⟩ := θ.exists_compIso_fold hP hQ x y
  obtain ⟨φ, hφ, -⟩ := hP.existsUnique_map (W := V) (W' := (pr P s.map).obj W)
    (Fin.cons (jx.inv ≫ ix ≫ (IsSegalDiagram.cmp _ _ s.fst_eq).hom.app W)
      (Fin.cons (jy.inv ≫ iy ≫ (IsSegalDiagram.cmp _ _ s.snd_eq).hom.app W) fun i => i.elim0))
  have h₀ : jx.hom ≫ (pr P (edge₀₁ a b c)).map φ =
      ix ≫ (IsSegalDiagram.cmp _ _ s.fst_eq).hom.app W :=
    (congrArg (jx.hom ≫ ·) (hφ 0)).trans (jx.hom_inv_id_assoc _)
  have h₁ : jy.hom ≫ (pr P (edge₁₂ a b c)).map φ =
      iy ≫ (IsSegalDiagram.cmp _ _ s.snd_eq).hom.app W :=
    (congrArg (jy.hom ≫ ·) (hφ 1)).trans (jy.hom_inv_id_assoc _)
  have hf : hP.fold s ix iy ≫ (IsSegalDiagram.cmp _ _ s.long_eq).hom.app W =
      j.hom ≫ (pr P (edge₀₂ a b c)).map φ := by
    refine (hP.fold_comp (selfTriangle a b c) s.map s.fst_eq s.snd_eq s.long_eq s ix iy).trans ?_
    rw [← hj, hP.fold_comp_map, h₀, h₁]
    rfl
  let g : triple (r a) (r b) (r c) ⟶ ⟨N, v'⟩ := ⟨s.map.1, fun i =>
    (hv _).symm.trans ((congrArg r (s.map.2 i)).trans (image_triple r a b c i))⟩
  have ka : edge₀₁ (r a) (r b) (r c) ≫ g = ea' :=
    Subtype.ext ((congrArg Subtype.val s.fst_eq).trans ha)
  have kb : edge₁₂ (r a) (r b) (r c) ≫ g = eb' :=
    Subtype.ext ((congrArg Subtype.val s.snd_eq).trans hb)
  have kc : edge₀₂ (r a) (r b) (r c) ≫ g = ec' :=
    Subtype.ext ((congrArg Subtype.val s.long_eq).trans hc)
  have l₀ := θ.map_comp_commIso (image_pair r a b) (image_triple r a b c) hv _ _ rfl
    s.map g rfl ha s.fst_eq ka φ jx.hom ix h₀.symm
  have l₁ := θ.map_comp_commIso (image_pair r b c) (image_triple r a b c) hv _ _ rfl
    s.map g rfl hb s.snd_eq kb φ jy.hom iy h₁.symm
  have l₂ := θ.map_comp_commIso (image_pair r a c) (image_triple r a b c) hv _ _ rfl
    s.map g rfl hc s.long_eq kc φ j.hom (hP.fold s ix iy) hf
  rw [← cancel_mono ((IsSegalDiagram.cmp _ _ kc).hom.app ((θ.app hv).obj W))]
  refine Eq.trans ?_ (hQ.fold_comp (selfTriangle (r a) (r b) (r c)) g ka kb kc s' _ _).symm
  refine Eq.trans ?_ (congrArg₂ (hQ.fold (selfTriangle (r a) (r b) (r c))) l₀ l₁).symm
  refine Eq.trans ?_ (hQ.fold_comp_map _ _ _ _)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) l₂).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hV)

/-- The comparison of composites is natural. -/
theorem compIso_naturality {x x' : level P (pair a b)} {y y' : level P (pair b c)} (f : x ⟶ x')
    (g : y ⟶ y') :
    (hQ.compFunctor (r a) (r b) (r c)).map ((θ.edge a b).map f ×ₘ (θ.edge b c).map g) ≫
        (θ.compIso hP hQ x' y').hom =
      (θ.compIso hP hQ x y).hom ≫ (θ.edge a c).map ((hP.compFunctor a b c).map (f ×ₘ g)) := by
  obtain ⟨V, jx, jy, -⟩ := θ.exists_compIso_fold hP hQ x' y'
  let s := selfTriangle a b c
  let s' := selfTriangle (r a) (r b) (r c)
  let h := image_triple r a b c
  have : IsIso (hP.fold s jx.hom jy.hom) := inferInstance
  rw [← cancel_mono ((θ.edge a c).map (hP.fold s jx.hom jy.hom) ≫
      (θ.edgeIso h (edge₀₂ a b c) (edge₀₂ (r a) (r b) (r c)) rfl _).hom), Category.assoc,
    Category.assoc, θ.compIso_fold h hP hQ s s' rfl rfl rfl, ← Functor.map_comp_assoc,
    hP.map_comp_fold, θ.compIso_fold h hP hQ s s' rfl rfl rfl, hQ.map_comp_fold]
  simp only [Functor.map_comp, Category.assoc]

/-- The image of a whiskering on the left. -/
theorem map_compFunctor_left (x : level P (pair a b)) {y y' : level P (pair b c)} (g : y ⟶ y') :
    (θ.edge a c).map ((hP.compFunctor a b c).map (𝟙 x ×ₘ g)) =
      (θ.compIso hP hQ x y).inv ≫
        (hQ.compFunctor (r a) (r b) (r c)).map (𝟙 ((θ.edge a b).obj x) ×ₘ (θ.edge b c).map g) ≫
          (θ.compIso hP hQ x y').hom := by
  rw [← (θ.edge a b).map_id, θ.compIso_naturality, Iso.inv_hom_id_assoc]

/-- The image of a whiskering on the right. -/
theorem map_compFunctor_right {x x' : level P (pair a b)} (f : x ⟶ x') (y : level P (pair b c)) :
    (θ.edge a c).map ((hP.compFunctor a b c).map (f ×ₘ 𝟙 y)) =
      (θ.compIso hP hQ x y).inv ≫
        (hQ.compFunctor (r a) (r b) (r c)).map ((θ.edge a b).map f ×ₘ 𝟙 ((θ.edge b c).obj y)) ≫
          (θ.compIso hP hQ x' y).hom := by
  rw [← (θ.edge b c).map_id, θ.compIso_naturality, Iso.inv_hom_id_assoc]

/-- The comparisons of composites carry the associator to the associator. -/
theorem compIso_assoc (x : level P (pair a b)) (y : level P (pair b c)) (z : level P (pair c d)) :
    (hQ.compFunctor (r a) (r c) (r d)).map ((θ.compIso hP hQ x y).hom ×ₘ 𝟙 ((θ.edge c d).obj z)) ≫
        (θ.compIso hP hQ ((hP.compFunctor a b c).obj (x, y)) z).hom ≫
          (θ.edge a d).map (hP.assocIso x y z).hom =
      (hQ.assocIso ((θ.edge a b).obj x) ((θ.edge b c).obj y) ((θ.edge c d).obj z)).hom ≫
        (hQ.compFunctor (r a) (r b) (r d)).map
            (𝟙 ((θ.edge a b).obj x) ×ₘ (θ.compIso hP hQ y z).hom) ≫
          (θ.compIso hP hQ x ((hP.compFunctor b c d).obj (y, z))).hom := by
  let ix := hP.tripleIso₁ x y z
  let iy := hP.tripleIso₂ x y z
  let iz := hP.tripleIso₃ x y z
  let h := image_quadruple r a b c d
  let s₁ := face₀₁₂ a b c d
  let s₂ := face₁₂₃ a b c d
  let s₃ := face₀₂₃ a b c d
  let s₄ := face₀₁₃ a b c d
  let s₁' := face₀₁₂ (r a) (r b) (r c) (r d)
  let s₂' := face₁₂₃ (r a) (r b) (r c) (r d)
  have : IsIso (hP.fold s₄ ix.hom (hP.fold s₂ iy.hom iz.hom)) := inferInstance
  rw [← cancel_mono ((θ.edge a d).map (hP.fold s₄ ix.hom (hP.fold s₂ iy.hom iz.hom)) ≫
    (θ.edgeIso h (quadEdge₀₃ a b c d) (quadEdge₀₃ (r a) (r b) (r c) (r d)) rfl _).hom)]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, hP.assocIso_fold s₁ s₂ s₃ s₄,
    θ.compIso_fold h hP hQ s₃ (face₀₂₃ (r a) (r b) (r c) (r d)) rfl rfl rfl,
    θ.compIso_fold h hP hQ s₄ (face₀₁₃ (r a) (r b) (r c) (r d)) rfl rfl rfl, hQ.map_comp_fold,
    hQ.map_comp_fold, Category.id_comp, Category.id_comp,
    θ.compIso_fold h hP hQ s₁ s₁' rfl rfl rfl, θ.compIso_fold h hP hQ s₂ s₂' rfl rfl rfl,
    hQ.assocIso_fold s₁' s₂']

/-- The image of an associator. -/
theorem map_assocIso (x : level P (pair a b)) (y : level P (pair b c)) (z : level P (pair c d)) :
    (θ.edge a d).map (hP.assocIso x y z).hom =
      (θ.compIso hP hQ ((hP.compFunctor a b c).obj (x, y)) z).inv ≫
        (hQ.compFunctor (r a) (r c) (r d)).map
            ((θ.compIso hP hQ x y).inv ×ₘ 𝟙 ((θ.edge c d).obj z)) ≫
          (hQ.assocIso ((θ.edge a b).obj x) ((θ.edge b c).obj y) ((θ.edge c d).obj z)).hom ≫
            (hQ.compFunctor (r a) (r b) (r d)).map
                (𝟙 ((θ.edge a b).obj x) ×ₘ (θ.compIso hP hQ y z).hom) ≫
              (θ.compIso hP hQ x ((hP.compFunctor b c d).obj (y, z))).hom := by
  rw [← θ.compIso_assoc hP hQ x y z, ← Functor.map_comp_assoc]
  have h : ((θ.compIso hP hQ x y).inv ×ₘ 𝟙 ((θ.edge c d).obj z)) ≫
      ((θ.compIso hP hQ x y).hom ×ₘ 𝟙 ((θ.edge c d).obj z)) = 𝟙 _ :=
    CategoryTheory.Prod.hom_ext (Iso.inv_hom_id _) (Category.comp_id _)
  rw [h, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_assoc]

/-! ### Units -/

variable {baseP : ∀ a : O, level P (point a)} {baseQ : ∀ a : O', level Q (point a)}
  (h : ∀ a, (θ.vertex a).obj (baseP a) = baseQ (r a))
include h

/-- The functors on edges preserve units when those on 0-simplices preserve the chosen objects. -/
theorem obj_unitObj (a : O) : (θ.edge a a).obj (unitObj baseP a) = unitObj baseQ (r a) :=
  (Functor.congr_obj (θ.2 (image_pair r a a) (image_point r a) (degen a) (degen (r a)) rfl)
    (baseP a)).trans (congrArg (pr Q (degen (r a))).obj (h a))

/-- The functors on edges carry the comparisons of degenerate edges with units to each other. -/
theorem map_baseIso {w : point a ⟶ (⟨N, v⟩ : LabelledSimplex O)} {w' : point (r a) ⟶ ⟨N, v'⟩}
    (hw : w.1 = w'.1) (W : level P ⟨N, v⟩) :
    eqToHom (θ.obj_unitObj h a).symm ≫ (θ.edge a a).map (hP.baseIso baseP w W).hom ≫
        (θ.edgeIso hv (degen a ≫ w) (degen (r a) ≫ w') (congrArg (_ ≫ ·) hw) W).hom =
      (hQ.baseIso baseQ w' ((θ.app hv).obj W)).hom := by
  let z := hP.zeroIso (baseP a) ((pr P w).obj W)
  have h₁ := θ.map_comp_commIso (image_pair r a a) (image_point r a) hv (degen a) (degen (r a)) rfl
    w w' hw (f'' := degen a ≫ w) (g'' := degen (r a) ≫ w') (congrArg (_ ≫ ·) hw) rfl rfl z.hom
    (𝟙 _) (hP.baseIso baseP w W).hom (by simp [baseIso, z])
  have h₂ : eqToHom (θ.obj_unitObj h a).symm ≫ (θ.edge a a).map (𝟙 (unitObj baseP a)) ≫
      (θ.commIso (image_pair r a a) (image_point r a) (degen a) (degen (r a)) rfl).hom.app
        (baseP a) = (pr Q (degen (r a))).map (eqToHom (h a).symm) := by
    simp [commIso, eqToHom_map]
  rw [← cancel_mono ((IsSegalDiagram.cmp (degen (r a)) w' rfl).hom.app ((θ.app hv).obj W))]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
  refine ((pr Q (degen (r a))).map_comp _ _).symm.trans ((congrArg _ (hQ.zero_hom_ext _ _)).trans
    (?_ : (pr Q (degen (r a))).map (hQ.zeroIso _ _).hom = _))
  simp [baseIso]

/-- The comparisons of composites and units carry the left unitor to the left unitor. -/
theorem compIso_leftIso (x : level P (pair a b)) :
    (hQ.compFunctor (r a) (r a) (r b)).map
          (eqToHom (θ.obj_unitObj h a).symm ×ₘ 𝟙 ((θ.edge a b).obj x)) ≫
        (θ.compIso hP hQ (unitObj baseP a) x).hom ≫ (θ.edge a b).map (hP.leftIso baseP x).hom =
      (hQ.leftIso baseQ ((θ.edge a b).obj x)).hom := by
  let w : point a ⟶ pair a b := (pair a b).vertex 0
  let w' : point (r a) ⟶ pair (r a) (r b) := (pair (r a) (r b)).vertex 0
  let hab := image_pair r a b
  rw [← cancel_mono ((θ.edge a b).map (idIso.app x).hom ≫ (θ.edgeIso hab (𝟙 _) (𝟙 _) rfl x).hom)]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, hP.leftIso_fold baseP w rfl (TriangleOn.unitLeft w (𝟙 _) rfl),
    θ.compIso_fold hab hP hQ _ (TriangleOn.unitLeft w' (𝟙 _) rfl) rfl rfl rfl, hQ.map_comp_fold,
    θ.map_baseIso hab hP hQ h rfl, Category.id_comp]
  exact (hQ.leftIso_fold baseQ w' rfl _ _).symm

/-- The comparisons of composites and units carry the right unitor to the right unitor. -/
theorem compIso_rightIso (x : level P (pair a b)) :
    (hQ.compFunctor (r a) (r b) (r b)).map
          (𝟙 ((θ.edge a b).obj x) ×ₘ eqToHom (θ.obj_unitObj h b).symm) ≫
        (θ.compIso hP hQ x (unitObj baseP b)).hom ≫ (θ.edge a b).map (hP.rightIso baseP x).hom =
      (hQ.rightIso baseQ ((θ.edge a b).obj x)).hom := by
  let w : point b ⟶ pair a b := (pair a b).vertex 1
  let w' : point (r b) ⟶ pair (r a) (r b) := (pair (r a) (r b)).vertex 1
  let hab := image_pair r a b
  rw [← cancel_mono ((θ.edge a b).map (idIso.app x).hom ≫ (θ.edgeIso hab (𝟙 _) (𝟙 _) rfl x).hom)]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, hP.rightIso_fold baseP w rfl (TriangleOn.unitRight (𝟙 _) w rfl),
    θ.compIso_fold hab hP hQ _ (TriangleOn.unitRight (𝟙 _) w' rfl) rfl rfl rfl, hQ.map_comp_fold,
    θ.map_baseIso hab hP hQ h rfl, Category.id_comp]
  exact (hQ.rightIso_fold baseQ w' rfl _ _).symm

/-- The image of a left unitor. -/
theorem map_leftIso (x : level P (pair a b)) :
    (θ.edge a b).map (hP.leftIso baseP x).hom =
      (θ.compIso hP hQ (unitObj baseP a) x).inv ≫
        (hQ.compFunctor (r a) (r a) (r b)).map
            ((eqToIso (θ.obj_unitObj h a)).hom ×ₘ 𝟙 ((θ.edge a b).obj x)) ≫
          (hQ.leftIso baseQ ((θ.edge a b).obj x)).hom := by
  rw [← θ.compIso_leftIso hP hQ h x, ← Functor.map_comp_assoc]
  have h' : ((eqToIso (θ.obj_unitObj h a)).hom ×ₘ 𝟙 ((θ.edge a b).obj x)) ≫
      (eqToHom (θ.obj_unitObj h a).symm ×ₘ 𝟙 ((θ.edge a b).obj x)) = 𝟙 _ :=
    CategoryTheory.Prod.hom_ext (eqToIso (θ.obj_unitObj h a)).hom_inv_id (Category.comp_id _)
  rw [h', CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_assoc]

/-- The image of a right unitor. -/
theorem map_rightIso (x : level P (pair a b)) :
    (θ.edge a b).map (hP.rightIso baseP x).hom =
      (θ.compIso hP hQ x (unitObj baseP b)).inv ≫
        (hQ.compFunctor (r a) (r b) (r b)).map
            (𝟙 ((θ.edge a b).obj x) ×ₘ (eqToIso (θ.obj_unitObj h b)).hom) ≫
          (hQ.rightIso baseQ ((θ.edge a b).obj x)).hom := by
  rw [← θ.compIso_rightIso hP hQ h x, ← Functor.map_comp_assoc]
  have h' : (𝟙 ((θ.edge a b).obj x) ×ₘ (eqToIso (θ.obj_unitObj h b)).hom) ≫
      (𝟙 ((θ.edge a b).obj x) ×ₘ eqToHom (θ.obj_unitObj h b).symm) = 𝟙 _ :=
    CategoryTheory.Prod.hom_ext (Category.comp_id _) (eqToIso (θ.obj_unitObj h b)).hom_inv_id
  rw [h', CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_assoc]

end DiagramMap

end StatementNotions
