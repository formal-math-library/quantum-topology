import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Core
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.EdgeClass

/-!
# The map to the classifying diagram of the homotopy category

A vertex of `X_c` is a chain of length `c` in the homotopy category and a path between two such
vertices an isomorphism of chains. So a Segal space maps to the classifying diagram of its
homotopy category, naturally in the Segal space.

## Main definitions

* `PathGroupoid.toNerve`: a Kan complex maps to the nerve of its path groupoid.
* `SimplicialSpace.toClassifyingSpace`: a Segal space maps to the classifying diagram of its
  homotopy category.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon

namespace PathGroupoid

variable {K L : SSet.{0}} [SSet.KanComplex K] [SSet.KanComplex L]

/-- The side between two vertices of a simplex. -/
noncomputable def side {l : SimplexCategory} (s : K.obj (op l)) (i j : Fin (l.len + 1))
    (h : i ≤ j) : SSet.Edge (K.map (SimplexCategory.const ⦋0⦌ l i).op s)
      (K.map (SimplexCategory.const ⦋0⦌ l j).op s) :=
  SSet.Edge.mk (K.map (SimplexCategory.mkOfLe i j h).op s)
    ((Functor.map_comp_apply K _ _ _).symm.trans
      (congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ l ↦ K.map f.op s) (by ext q; fin_cases q; rfl)))
    ((Functor.map_comp_apply K _ _ _).symm.trans
      (congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ l ↦ K.map f.op s) (by ext q; fin_cases q; rfl)))

/-- The path through the vertices of a simplex. -/
noncomputable def simplexPath {l : SimplexCategory} (s : K.obj (op l)) :
    ComposableArrows (PathGroupoid K) l.len where
  obj i := vertex (K.map (SimplexCategory.const ⦋0⦌ l i).op s)
  map {i j} f := cls (side s i j f.le)
  map_id i := (congrArg cls (show side s i i le_rfl = SSet.Edge.id _ from SSet.Edge.ext
    ((congrArg (fun f : (⦋1⦌ : SimplexCategory) ⟶ l ↦ K.map f.op s)
      (show SimplexCategory.mkOfLe i i le_rfl =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ l i by
        ext q; fin_cases q <;> rfl)).trans (Functor.map_comp_apply K _ _ _)))).trans (cls_id _)
  map_comp {i j k} f g := by
    refine (cls_comp (SSet.Edge.CompStruct.mk
      (K.map (SimplexCategory.mkOfLeComp i j k f.le g.le).op s) ?_ ?_ ?_)).symm <;>
      exact (Functor.map_comp_apply K _ _ _).symm.trans
        (congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ l ↦ K.map θ.op s)
          (by ext q; fin_cases q <;> rfl))

variable (K) in
/-- A Kan complex maps to the nerve of its path groupoid. -/
noncomputable def toNerve : K ⟶ nerve (PathGroupoid K) where
  app l := ↾fun s ↦ simplexPath s
  naturality {l l'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) fun i j f ↦ ?_
    · exact congrArg vertex ((Functor.map_comp_apply K _ _ _).symm.trans rfl)
    · exact cls_ofEq _ _ ((Functor.map_comp_apply K _ _ _).symm.trans rfl).symm
        ((Functor.map_comp_apply K _ _ _).symm.trans rfl).symm
        (((Functor.map_comp_apply K _ _ _).symm.trans
          (congrArg (fun g : (⦋1⦌ : SimplexCategory) ⟶ l.unop ↦ K.map g.op s)
            (by ext q; fin_cases q <;> rfl))).symm)

/-- The map to the nerve of the path groupoid is natural. -/
theorem toNerve_naturality (f : K ⟶ L) : f ≫ toNerve L = toNerve K ≫ nerveMap (map f) := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) fun i j g ↦ ?_
  · exact congrArg vertex (NatTrans.naturality_apply f _ s).symm
  · refine cls_ofEq ((side s i j g.le).map f) (side (f.app l s) i j g.le) ?_ ?_ ?_ <;>
      exact NatTrans.naturality_apply f _ s

/-- A map followed by the map to the nerve and a functor. -/
theorem toNerve_comp {C : Type} [Category.{0} C] (f : K ⟶ L) (G : PathGroupoid L ⥤ C) :
    f ≫ toNerve L ≫ nerveMap G = toNerve K ≫ nerveMap (map f ⋙ G) := by
  rw [← Category.assoc, toNerve_naturality, Category.assoc]
  rfl

end PathGroupoid

/-- The components of a map of chains between equal chains. -/
theorem eqToHom_comp_app {A C : Type} [Category.{0} A] [Category.{0} C] {P P' Q Q' : A ⥤ C}
    (h : P = P') (h' : Q' = Q) (α : P' ⟶ Q') (i : A) :
    (eqToHom h ≫ α ≫ eqToHom h').app i = eqToHom (Functor.congr_obj h i) ≫ α.app i ≫
      eqToHom (Functor.congr_obj h' i) := by
  subst h h'
  simp

/-- Functors to a groupoid of isomorphisms agree when they do as functors to the category. -/
theorem functor_ext_of_inclusion {G C : Type} [Category.{0} G] [Category.{0} C]
    {F F' : G ⥤ Core C} (h : F ⋙ Core.inclusion C = F' ⋙ Core.inclusion C) : F = F' :=
  CategoryTheory.Functor.ext (fun a ↦ congrArg Core.mk (Functor.congr_obj h a)) fun a b f ↦ by
    apply Core.hom_ext
    have h' := Functor.congr_hom h f
    simp only [Functor.comp_map] at h'
    have e : ∀ {x y : Core C} (q : x = y),
        (Core.inclusion C).map (eqToHom q) = eqToHom (congrArg Core.of q) := by
      rintro x _ rfl
      rfl
    refine h'.trans (Eq.symm ?_)
    change (Core.inclusion C).map (eqToHom _ ≫ F'.map f ≫ eqToHom _) = _
    rw [Functor.map_comp, Functor.map_comp, e, e]
    rfl

namespace SimplicialSpace

open PathGroupoid VertexFibreSimplex HomotopyCategory

variable {X Y : SimplicialSpace} (hX : X.IsSegalSpace)

/-- The class of the simplex of a point between two of its vertices. -/
noncomputable def simplexClass {c : SimplexCategory} {t : Fin (c.len + 1) → (X _⦋0⦌) _⦋0⦌}
    (d : SSet.π₀ (X.vertexFibre t)) {i j : Fin (c.len + 1)} (h : i ≤ j) :
    HomClass (t i) (t j) :=
  SSet.mapπ₀ (vertexFibre.reindex (SimplexCategory.mkOfLe i j h)
    (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) d

/-- The chain of morphisms of a simplex. -/
noncomputable def simplexChain {c : SimplexCategory} (σ : (X.obj (op c)) _⦋0⦌) :
    ComposableArrows (HomotopyCategory X hX) c.len where
  obj i := ⟨(X.vertexMap c i).app _ σ⟩
  map {i j} f := simplexClass (SSet.π₀.mk (vertexFibre.ofSimplex σ fun _ ↦ rfl)) f.le
  map_id i := by
    have := hX.isKan
    have h₀ : ∀ q, ![(X.vertexMap c i).app (op ⦋0⦌) σ] q = (fun k ↦ (X.vertexMap c k).app _ σ)
        ((SimplexCategory.const ⦋0⦌ c i).toOrderHom q) := fun q ↦ by fin_cases q; rfl
    let d := SSet.π₀.mk (vertexFibre.ofSimplex (X := X) σ
      (x := fun k ↦ (X.vertexMap c k).app _ σ) fun _ ↦ rfl)
    change _ = HomClass.id _
    unfold HomClass.id
    refine Eq.trans ?_ (congrArg (SSet.mapπ₀ _) ((vertexFibre.subsingleton_π₀ _).elim
      (SSet.mapπ₀ (vertexFibre.reindex _ h₀) d) _))
    refine Eq.trans ?_ (vertexFibre.restrict_restrict (SimplexCategory.const ⦋0⦌ c i)
      (SimplexCategory.σ (0 : Fin 1)) h₀ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) rfl d).symm
    exact vertexFibre.restrict_congr (by ext q; fin_cases q <;> rfl) _ _ d
  map_comp {i j k} f g :=
    (HomClass.comp_triangle hX _ (SimplexCategory.mkOfLeComp i j k f.le g.le)
      (by ext q; fin_cases q <;> rfl) (by ext q; fin_cases q <;> rfl)
      (by ext q; fin_cases q <;> rfl) _ _ _).symm

/-- The edge of simplices between two vertices, with the ends of the chain. -/
theorem simplexChain_map {c : SimplexCategory} (σ : (X.obj (op c)) _⦋0⦌) {i j : Fin (c.len + 1)}
    (f : i ⟶ j) : (simplexChain hX σ).map f =
      SSet.π₀.mk (pathPoint ((X.map (SimplexCategory.mkOfLe i j f.le).op).app _ σ)
        (x := ![(X.vertexMap c i).app _ σ, (X.vertexMap c j).app _ σ])
        fun q ↦ (SSet.Edge.id _).ofEq rfl
          (((Fin.forall_fin_two (p := fun q ↦ ![(X.vertexMap c i).app (op ⦋0⦌) σ,
              (X.vertexMap c j).app _ σ] q = (X.vertexMap c
                ((SimplexCategory.mkOfLe i j f.le).toOrderHom q)).app _ σ)).2 ⟨rfl, rfl⟩ q).trans
            (vertexFibre.const_map_apply _ q _ σ).symm)) := by
  refine (congrArg (fun s ↦ simplexClass (SSet.π₀.mk s) f.le)
    (ofSimplex_eq_pathPoint σ fun _ ↦ rfl)).trans ?_
  refine reindex_pathPoint _ _ rfl _ _ fun q ↦ ?_
  fin_cases q <;> rfl

/-- An edge of simplices is a square between their chains. -/
theorem simplexChain_square [∀ a, SSet.KanComplex (X.obj a)] {c : SimplexCategory}
    {σ τ : (X.obj (op c)) _⦋0⦌} (e : SSet.Edge σ τ) {i j : Fin (c.len + 1)} (f : i ⟶ j) :
    (simplexChain hX σ).map f ≫ pathHom (e.map (X.vertexMap c j)) =
      pathHom (e.map (X.vertexMap c i)) ≫ (simplexChain hX τ).map f := by
  let θ := SimplexCategory.mkOfLe i j f.le
  have hv : ∀ (ρ : (X.obj (op c)) _⦋0⦌) (q : Fin 2), (X.vertexMap ⦋1⦌ q).app _
      ((X.map θ.op).app _ ρ) = (X.vertexMap c (θ.toOrderHom q)).app _ ρ :=
    fun ρ q ↦ vertexFibre.const_map_apply θ q _ ρ
  have hw : ∀ ρ q, ![(X.vertexMap c i).app (op ⦋0⦌) ρ, (X.vertexMap c j).app _ ρ] q =
      (X.vertexMap c (θ.toOrderHom q)).app _ ρ := fun ρ ↦ Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  rw [simplexChain_map, simplexChain_map]
  let s : ∀ q, SSet.Edge (![(X.vertexMap c i).app (op ⦋0⦌) σ, (X.vertexMap c j).app _ σ] q)
      ((X.vertexMap ⦋1⦌ q).app _ ((X.map θ.op).app _ τ)) :=
    fun q ↦ (e.map (X.vertexMap c (θ.toOrderHom q))).ofEq (hw σ q).symm (hv τ q).symm
  refine Eq.trans (congrArg (HomClass.comp hX · _) (π₀_mk_pathPoint_eq (e.map (X.map θ.op))
    (q := s) fun q ↦ ?_)) ?_
  · refine triangle_congr (a := SSet.Edge.id _) (b := e.map (X.vertexMap c (θ.toOrderHom q)))
      (c := e.map (X.vertexMap c (θ.toOrderHom q)))
      (by rw [cls_id, Category.id_comp]) ?_ ?_ rfl
    · exact congrArg (fun w ↦ (SSet.Edge.id w).edge) (hw σ q).symm
    · exact (vertexFibre.const_map_apply θ q _ e.edge).symm
  exact pathPoint_comp (hX := hX) (hv τ 0) (hv τ 1) (e.map (X.vertexMap c i))
    (e.map (X.vertexMap c j)) s rfl rfl _ rfl rfl

/-- The functor from paths of simplices to isomorphisms of chains. -/
noncomputable def chainFunctor [∀ a, SSet.KanComplex (X.obj a)] (c : SimplexCategory) :
    PathGroupoid (X.obj (op c)) ⥤ ComposableArrows (HomotopyCategory X hX) c.len where
  obj σ := simplexChain hX σ.pt
  map {σ τ} u :=
    { app := fun i ↦ (ofPaths hX).map ((PathGroupoid.map (X.vertexMap c i)).map u)
      naturality := fun i j f ↦ by
        obtain ⟨e, rfl⟩ := cls_surjective u
        exact simplexChain_square hX e f }
  map_id σ := NatTrans.ext (funext fun i ↦
    (congrArg (ofPaths hX).map ((PathGroupoid.map (X.vertexMap c i)).map_id σ)).trans
      ((ofPaths hX).map_id _))
  map_comp u v := NatTrans.ext (funext fun i ↦
    (congrArg (ofPaths hX).map ((PathGroupoid.map (X.vertexMap c i)).map_comp u v)).trans
      ((ofPaths hX).map_comp _ _))

/-- The functor from paths of simplices to the groupoid of chains. -/
noncomputable def chainCoreFunctor [∀ a, SSet.KanComplex (X.obj a)] (c : SimplexCategory) :
    PathGroupoid (X.obj (op c)) ⥤ Core (ComposableArrows (HomotopyCategory X hX) c.len) where
  obj σ := ⟨(chainFunctor hX c).obj σ⟩
  map u := ⟨(chainFunctor hX c).mapIso
    (@asIso _ _ _ _ u (IsGroupoid.all_isIso u))⟩
  map_id σ := Core.hom_ext ((chainFunctor hX c).map_id σ)
  map_comp u v := Core.hom_ext ((chainFunctor hX c).map_comp u v)

theorem pathPoint_congr {u v u' v' : (X _⦋0⦌) _⦋0⦌} (hu : u = u') (hv : v = v')
    {τ τ' : (X _⦋1⦌) _⦋0⦌} (h : τ = τ')
    {p : ∀ i, SSet.Edge (![u, v] i) ((X.vertexMap ⦋1⦌ i).app _ τ)}
    {p' : ∀ i, SSet.Edge (![u', v'] i) ((X.vertexMap ⦋1⦌ i).app _ τ')}
    (hp : ∀ i, (p i).edge = (p' i).edge) :
    (show (⟨u⟩ : HomotopyCategory X hX) ⟶ ⟨v⟩ from SSet.π₀.mk (pathPoint τ p)) =
      eqToHom (congrArg HomotopyCategory.mk hu) ≫
        (show (⟨u'⟩ : HomotopyCategory X hX) ⟶ ⟨v'⟩ from SSet.π₀.mk (pathPoint τ' p')) ≫
          eqToHom (congrArg HomotopyCategory.mk hv.symm) := by
  subst hu hv h
  obtain rfl : p = p' := funext fun i ↦ SSet.Edge.ext (hp i)
  simp

/-- Restricting a chain is the chain of the restricted simplex. -/
theorem map_comp_chainFunctor [∀ a, SSet.KanComplex (X.obj a)] {b c : SimplexCategory}
    (θ : b ⟶ c) : PathGroupoid.map (X.map θ.op) ⋙ chainFunctor hX b =
      chainFunctor hX c ⋙ restrictChains (Cat.of (HomotopyCategory X hX)) θ := by
  have hobj : ∀ σ : (X.obj (op c)) _⦋0⦌, simplexChain hX ((X.map θ.op).app _ σ) =
      (restrictChains (Cat.of (HomotopyCategory X hX)) θ).obj (simplexChain hX σ) := by
    intro σ
    refine CategoryTheory.Functor.ext
      (fun i ↦ congrArg HomotopyCategory.mk (vertexFibre.const_map_apply θ i _ σ)) fun i j f ↦ ?_
    refine (simplexChain_map hX _ f).trans ?_
    refine (pathPoint_congr hX (vertexFibre.const_map_apply θ i _ σ)
      (vertexFibre.const_map_apply θ j _ σ) ?_ ?_).trans (congrArg (fun q ↦ eqToHom _ ≫ q ≫
        eqToHom _) (simplexChain_map hX σ
          (homOfLE (θ.toOrderHom.monotone f.le))).symm)
    · rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp]
      exact congrArg (fun g : (⦋1⦌ : SimplexCategory) ⟶ c ↦ (X.map g.op).app _ σ)
        (by ext q; fin_cases q <;> rfl)
    · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · exact congrArg (fun w ↦ (SSet.Edge.id w).edge) (vertexFibre.const_map_apply θ i _ σ)
      · exact congrArg (fun w ↦ (SSet.Edge.id w).edge) (vertexFibre.const_map_apply θ j _ σ)
  refine CategoryTheory.Functor.ext (fun σ ↦ hobj σ.pt) fun σ τ u ↦ ?_
  obtain ⟨e, rfl⟩ := cls_surjective u
  refine NatTrans.ext (funext fun i ↦ ?_)
  refine Eq.trans ?_ (eqToHom_comp_app _ _ _ i).symm
  exact pathHom_congr_edge ((e.map (X.map θ.op)).map (X.vertexMap b i))
    (e.map (X.vertexMap c (θ.toOrderHom i))) (vertexFibre.const_map_apply θ i _ σ.pt)
    (vertexFibre.const_map_apply θ i _ τ.pt) (vertexFibre.const_map_apply θ i _ e.edge)

/-- A map carries a point given by a simplex and edges to the point given by their images. -/
theorem mapHom_pathPoint {Y : SimplicialSpace} (F : X ⟶ Y) {u v : (X _⦋0⦌) _⦋0⦌}
    (τ : (X _⦋1⦌) _⦋0⦌) (p : ∀ i, SSet.Edge (![u, v] i) ((X.vertexMap ⦋1⦌ i).app _ τ))
    (q : ∀ i, SSet.Edge (![(F.app (op ⦋0⦌)).app _ u, (F.app (op ⦋0⦌)).app _ v] i)
      ((Y.vertexMap ⦋1⦌ i).app _ ((F.app (op ⦋1⦌)).app _ τ)))
    (h : ∀ i, (q i).edge = (F.app (op ⦋0⦌)).app _ (p i).edge) :
    mapHom F u v (SSet.π₀.mk (pathPoint τ p)) = SSet.π₀.mk (pathPoint _ q) := by
  refine congrArg SSet.π₀.mk (VertexFibreSimplex.ext rfl (funext fun i ↦ ?_))
  change (CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm (p i).edge) ≫ _ = _
  rw [Category.assoc, SSet.yonedaEquiv_symm_comp, ← h i]
  rfl

variable (hY : Y.IsSegalSpace) (F : X ⟶ Y)

theorem vertexMap_app {c : SimplexCategory} (i : Fin (c.len + 1)) {l : SimplexCategoryᵒᵖ}
    (σ : (X.obj (op c)).obj l) : (F.app (op ⦋0⦌)).app l ((X.vertexMap c i).app l σ) =
      (Y.vertexMap c i).app l ((F.app (op c)).app l σ) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (F.naturality (SimplexCategory.const ⦋0⦌ c i).op) l) σ

/-- The functor of homotopy categories carries classes of paths to classes of their images. -/
theorem map_pathHom {x y : (X _⦋0⦌) _⦋0⦌} (e : SSet.Edge x y) :
    (HomotopyCategory.map (hX := hX) (hY := hY) F).map (pathHom e) =
      pathHom (e.map (F.app (op ⦋0⦌))) := by
  let D := (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) y
  let p : ∀ i, SSet.Edge (![x, y] i) ((X.vertexMap ⦋1⦌ i).app _ D) :=
    Fin.cons (e.ofEq rfl (vertexMap_σ y 0).symm)
      fun j ↦ (SSet.Edge.id y).ofEq (by fin_cases j; rfl) (vertexMap_σ y _).symm
  let q : ∀ i, SSet.Edge (![(F.app (op ⦋0⦌)).app _ x, (F.app (op ⦋0⦌)).app _ y] i)
      ((Y.vertexMap ⦋1⦌ i).app _ ((F.app (op ⦋1⦌)).app _ D)) := fun i ↦
    ((p i).map (F.app (op ⦋0⦌))).ofEq (by fin_cases i <;> rfl) (vertexMap_app F i D)
  rw [pathHom_eq e rfl p rfl rfl]
  refine (mapHom_pathPoint F D p q fun _ ↦ rfl).trans (pathHom_eq _ ?_ q rfl ?_).symm
  · exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (F.naturality (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) _) y
  · exact congrArg SSet.Edge.edge (SSet.Edge.map_id _ _)

/-- The chains of the images are the images of the chains. -/
theorem map_comp_chainFunctor_app [∀ a, SSet.KanComplex (X.obj a)]
    [∀ a, SSet.KanComplex (Y.obj a)] (c : SimplexCategory) :
    PathGroupoid.map (F.app (op c)) ⋙ chainFunctor hY c =
      chainFunctor hX c ⋙
        (HomotopyCategory.map (hX := hX) (hY := hY) F).mapComposableArrows c.len := by
  have hobj : ∀ σ : (X.obj (op c)) _⦋0⦌, simplexChain hY ((F.app (op c)).app _ σ) =
      ((HomotopyCategory.map (hX := hX) (hY := hY) F).mapComposableArrows c.len).obj
        (simplexChain hX σ) := by
    intro σ
    refine CategoryTheory.Functor.ext
      (fun i ↦ congrArg HomotopyCategory.mk (vertexMap_app F i σ).symm) fun i j f ↦ ?_
    let θ := SimplexCategory.mkOfLe i j f.le
    let ρ := (X.map θ.op).app (op ⦋0⦌) σ
    let q : ∀ k, SSet.Edge (![(F.app (op ⦋0⦌)).app _ ((X.vertexMap c i).app _ σ),
        (F.app (op ⦋0⦌)).app _ ((X.vertexMap c j).app _ σ)] k)
        ((Y.vertexMap ⦋1⦌ k).app _ ((F.app (op ⦋1⦌)).app _ ρ)) := fun k ↦
      (SSet.Edge.id _).ofEq rfl (by
        rw [← vertexMap_app F k ρ, vertexFibre.const_map_apply θ k _ σ]
        fin_cases k <;> rfl)
    refine (simplexChain_map hY _ f).trans ?_
    refine (pathPoint_congr hY (vertexMap_app F i σ).symm (vertexMap_app F j σ).symm
      (τ' := (F.app (op ⦋1⦌)).app _ ρ) (p' := q) ?_ ?_).trans
        (congrArg (fun r ↦ eqToHom _ ≫ r ≫ eqToHom _) ?_)
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality θ.op) _) σ).symm
    · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · exact congrArg (fun w ↦ (SSet.Edge.id w).edge) (vertexMap_app F i σ).symm
      · exact congrArg (fun w ↦ (SSet.Edge.id w).edge) (vertexMap_app F j σ).symm
    · refine Eq.symm ((congrArg (mapHom F _ _) (simplexChain_map hX σ f)).trans
        (mapHom_pathPoint F ρ _ q (Fin.forall_fin_two.2 ⟨?_, ?_⟩))) <;>
      exact (congrArg SSet.Edge.edge (SSet.Edge.map_id _ (F.app (op ⦋0⦌)))).symm
  refine CategoryTheory.Functor.ext (fun σ ↦ hobj σ.pt) fun σ τ u ↦ ?_
  obtain ⟨e, rfl⟩ := cls_surjective u
  refine NatTrans.ext (funext fun i ↦ ?_)
  refine Eq.trans ?_ (eqToHom_comp_app _ _ _ i).symm
  refine (pathHom_congr_edge ((e.map (F.app (op c))).map (Y.vertexMap c i))
    ((e.map (X.vertexMap c i)).map (F.app (op ⦋0⦌)))
    (vertexMap_app F i σ.pt).symm (vertexMap_app F i τ.pt).symm
      (vertexMap_app F i e.edge).symm).trans ?_
  exact congrArg (fun r ↦ eqToHom _ ≫ r ≫ eqToHom _) (map_pathHom hX hY F _).symm

/-- The map of classifying diagrams of a functor. -/
def classifyingSpaceMap {A B : Cat.{0, 0}} (G : A ⟶ B) :
    classifyingSpace A ⟶ classifyingSpace B where
  app c := coreNerve.map (X := (A, c)) (Y := (B, c)) (G, 𝟙 c)
  naturality {c b} θ := by
    change coreNerve.map (X := (A, c)) (Y := (A, b)) (𝟙 A, θ) ≫
        coreNerve.map (X := (A, b)) (Y := (B, b)) (G, 𝟙 b) =
      coreNerve.map (X := (A, c)) (Y := (B, c)) (G, 𝟙 c) ≫
        coreNerve.map (X := (B, c)) (Y := (B, b)) (𝟙 B, θ)
    rw [← coreNerve.map_comp, ← coreNerve.map_comp]
    refine congrArg coreNerve.map (Prod.ext ?_ ?_)
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- A Segal space maps to the classifying diagram of its homotopy category. -/
noncomputable def toClassifyingSpace :
    X ⟶ classifyingSpace (Cat.of (HomotopyCategory X hX)) where
  app c := haveI := hX.isKan
    PathGroupoid.toNerve (X.obj c) ≫ nerveMap (chainCoreFunctor hX c.unop)
  naturality {c b} θ := by
    have := hX.isKan
    refine (toNerve_comp (X.map θ) _).trans ?_
    refine (congrArg (fun G ↦ toNerve (X.obj c) ≫ nerveMap G) (functor_ext_of_inclusion
      (F' := chainCoreFunctor hX c.unop ⋙
        (restrictChains (Cat.of (HomotopyCategory X hX)) θ.unop).core)
      (map_comp_chainFunctor hX θ.unop))).trans ?_
    rfl

/-- The map to the classifying diagram is natural. -/
theorem comp_toClassifyingSpace : F ≫ toClassifyingSpace hY =
    toClassifyingSpace hX ≫
      classifyingSpaceMap (HomotopyCategory.map (hX := hX) (hY := hY) F).toCatHom := by
  have := hX.isKan
  have := hY.isKan
  refine NatTrans.ext (funext fun c ↦ ?_)
  change F.app c ≫ toNerve (Y.obj c) ≫ nerveMap (chainCoreFunctor hY c.unop) =
    (toNerve (X.obj c) ≫ nerveMap (chainCoreFunctor hX c.unop)) ≫
      nerveMap ((chainsFunctor
        (HomotopyCategory.map (hX := hX) (hY := hY) F).toCatHom (𝟙 c.unop)).core)
  refine (toNerve_comp (F.app c) _).trans ?_
  refine (congrArg (fun G ↦ toNerve (X.obj c) ≫ nerveMap G) (functor_ext_of_inclusion
    (F' := chainCoreFunctor hX c.unop ⋙ (chainsFunctor
      (HomotopyCategory.map (hX := hX) (hY := hY) F).toCatHom (𝟙 c.unop)).core)
    (map_comp_chainFunctor_app hX hY F c.unop))).trans ?_
  rfl

end SimplicialSpace

end Canon
