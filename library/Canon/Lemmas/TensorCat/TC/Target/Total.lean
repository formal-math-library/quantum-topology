import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.AmbientPoints
import Canon.Lemmas.FurtherTheory.InfinityCat.AssociativeCut
import Canon.Lemmas.HigherCat.GammaSmashSegal
import Canon.TensorCat.TC.Presentation.ChainRows

/-!
# The total simplicial set of a diagram, and families of algebras

Let `F` be a functor from a category `C` to simplicial sets.  Its total simplicial set has as
simplices the chains of morphisms of `C` with a simplex of the value of `F` at the start of the
chain.

Let `E` be a functor from Segal's category `Γ` to simplicial sets of two more directions, as the
cells of a symmetric monoidal 3-category: strings, 2-morphisms and 3-morphisms.  For every length of
the chains of 3-morphisms the cells are diagrams of simplicial sets on the pointed finite sets and
the simplices.  A natural family of maps from their total simplicial sets to a family of rows is a
map from the cells to the `Γ`-object of all maps into the powers of the rows.

## Main definitions and results

* `TensorCat.Target.total`: the total simplicial set of a diagram.
* `TensorCat.Target.cells`: the diagrams of cells.
* `TensorCat.Target.point`: the point that a cell gives.
* `TensorCat.Target.map_point`: it is natural.
* `TensorCat.Target.pointMap`: the map that all the points give.
-/

universe u

open CategoryTheory MonoidalCategory Opposite Simplicial SSet InfinityCat HigherCat
open ComparisonTheorems.TCPresentation.StrongArrows

namespace TensorCat.Target

section Total

variable {C : Type u} [Category.{0} C]

/-- The total simplicial set of a diagram of simplicial sets. -/
def total (F : C ⥤ SSet.{u}) : SSet.{u} where
  obj n := Σ c : (nerve C).obj n, (F.obj (c.obj 0)).obj n
  map {n m} θ := ↾fun x => ⟨(nerve C).map θ x.1,
    (F.map (x.1.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))))).app m ((F.obj _).map θ x.2)⟩
  map_id n := ConcreteCategory.hom_ext _ _ fun x => by
    refine Sigma.ext rfl (heq_of_eq ?_)
    have h : F.map (x.1.map (homOfLE (Fin.zero_le ((𝟙 n : n ⟶ n).unop.toOrderHom 0)))) = 𝟙 _ :=
      (congrArg F.map (x.1.map_id 0)).trans (F.map_id _)
    have h' : ((F.obj (x.1.obj 0)).map (𝟙 n)) x.2 = x.2 := by simp
    exact (congrArg (fun φ : F.obj (x.1.obj 0) ⟶ F.obj (x.1.obj 0) => φ.app n
      ((F.obj (x.1.obj 0)).map (𝟙 n) x.2)) h).trans h'
  map_comp {n m l} θ θ' := ConcreteCategory.hom_ext _ _ fun x => by
    refine Sigma.ext rfl (heq_of_eq ?_)
    have h : F.map (x.1.map (homOfLE (Fin.zero_le ((θ ≫ θ').unop.toOrderHom 0)))) =
        F.map (x.1.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))) ≫
          F.map (x.1.map (homOfLE (θ.unop.toOrderHom.monotone
            (Fin.zero_le (θ'.unop.toOrderHom 0))))) := by
      rw [← F.map_comp, ← x.1.map_comp]
      rfl
    have h' : ((F.obj (x.1.obj 0)).map (θ ≫ θ')) x.2 =
        (F.obj (x.1.obj 0)).map θ' ((F.obj (x.1.obj 0)).map θ x.2) := by simp
    refine (congrArg₂ (fun (φ : F.obj (x.1.obj 0) ⟶ F.obj _) y => φ.app l y) h h').trans ?_
    refine (congrArg ((F.map _).app l) ?_)
    exact NatTrans.naturality_apply (F.map _) θ' _

/-- The total simplicial set is functorial in the diagram. -/
def totalFunctor : (C ⥤ SSet.{u}) ⥤ SSet.{u} where
  obj := total
  map {F G} φ :=
    { app := fun n => ↾fun x => ⟨x.1, (φ.app _).app n x.2⟩
      naturality := fun n m θ => ConcreteCategory.hom_ext _ _ fun x => by
        refine Sigma.ext rfl (heq_of_eq ?_)
        have h := φ.naturality (x.1.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))))
        exact (congrArg (fun ψ : F.obj (x.1.obj 0) ⟶ _ => ψ.app m ((F.obj _).map θ x.2)) h).trans
          (congrArg ((G.map _).app m) (NatTrans.naturality_apply (φ.app _) θ x.2)) }

end Total

section Under

variable {C : Type u} [Category.{0} C] {F G : C ⥤ SSet.{u}} {x y : C} {k k' : SimplexCategory}

/-- The map to the total simplicial set that a simplex of a value gives on the chains under the
place of the value. -/
def ofUnder (σ : (F.obj x).obj (op k)) : stdSimplex.{u}.obj k ⊗ nerve (Under x) ⟶ total F where
  app n := ↾fun s => ⟨s.2 ⋙ Under.forget x,
    (F.map (s.2.obj 0).hom).app n ((F.obj x).map (stdSimplex.objEquiv s.1).op σ)⟩
  naturality n m θ := ConcreteCategory.hom_ext _ _ fun s => by
    refine Sigma.ext rfl (heq_of_eq ?_)
    have h : F.map (s.2.obj (θ.unop.toOrderHom 0)).hom = F.map (s.2.obj 0).hom ≫
        F.map (s.2.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))).right := by
      rw [← F.map_comp, Under.w]
    have h' : (F.obj x).map (stdSimplex.objEquiv ((stdSimplex.{u}.obj k).map θ s.1)).op σ =
        (F.obj x).map θ ((F.obj x).map (stdSimplex.objEquiv s.1).op σ) :=
      congrArg (fun f => f σ) ((F.obj x).map_comp (stdSimplex.objEquiv s.1).op θ)
    exact (congrArg₂ (fun (φ : F.obj x ⟶ F.obj _) z => φ.app m z) h h').trans
      (congrArg ((F.map _).app m) (NatTrans.naturality_apply (F.map (s.2.obj 0).hom) θ _))

/-- The map that a simplex gives is natural in the dimension of the simplex. -/
theorem map_whiskerRight_ofUnder (σ : (F.obj x).obj (op k)) (φ : k' ⟶ k) :
    stdSimplex.{u}.map φ ▷ _ ≫ ofUnder σ = ofUnder ((F.obj x).map φ.op σ) := by
  ext ⟨n⟩ s
  refine Sigma.ext rfl (heq_of_eq (congrArg ((F.map _).app _) ?_))
  exact congrArg (fun f => f σ) ((F.obj x).map_comp φ.op (stdSimplex.objEquiv s.1).op)

/-- The map that a simplex gives is natural in the place. -/
theorem whiskerLeft_nerveMap_ofUnder (σ : (F.obj x).obj (op k)) (f : x ⟶ y) :
    _ ◁ nerveMap (Under.map f) ≫ ofUnder σ = ofUnder ((F.map f).app _ σ) := by
  ext ⟨n⟩ s
  refine Sigma.ext rfl (heq_of_eq ?_)
  have h : F.map (f ≫ (s.2.obj 0).hom) = F.map f ≫ F.map (s.2.obj 0).hom := F.map_comp _ _
  exact (congrArg (fun φ : F.obj x ⟶ F.obj _ => φ.app _ _) h).trans
    (congrArg ((F.map _).app _) (NatTrans.naturality_apply (F.map f) _ σ))

/-- The map that a simplex gives is natural in the dimension and in the place. -/
theorem tensorHom_ofUnder (σ : (F.obj x).obj (op k)) (φ : k' ⟶ k) (f : x ⟶ y) :
    (stdSimplex.{u}.map φ ⊗ₘ nerveMap (Under.map f)) ≫ ofUnder σ =
      ofUnder ((F.map f).app _ ((F.obj x).map φ.op σ)) := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc, map_whiskerRight_ofUnder,
    whiskerLeft_nerveMap_ofUnder]

/-- The map that a simplex gives is natural in the diagram. -/
theorem ofUnder_totalFunctor_map (σ : (F.obj x).obj (op k)) (φ : F ⟶ G) :
    ofUnder σ ≫ totalFunctor.map φ = ofUnder ((φ.app x).app _ σ) := by
  ext ⟨n⟩ s
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact (congrArg (fun ψ : F.obj x ⟶ _ => ψ.app _ _) (φ.naturality (s.2.obj 0).hom)).trans
    (congrArg ((G.map _).app _) (NatTrans.naturality_apply (φ.app x) _ σ))

end Under

section Place

/-- The places under a pointed set and an object of `Δⁿ`. -/
def underPlace {n : ℕ} (A : FinPtd.{u}) (I : DeltaN.{u} n) :
    Under A × (Over I)ᵒᵖ ⥤ Under ((A, op I) : FinPtd.{u} × (DeltaN.{u} n)ᵒᵖ) where
  obj p := Under.mk (Y := (p.1.right, op p.2.unop.left)) (p.1.hom, p.2.unop.hom.op)
  map {p q} f := Under.homMk (f.1.right, f.2.unop.left.op)
    (Prod.ext (Under.w f.1) (congrArg Quiver.Hom.op (Over.w f.2.unop)))

/-- The chains of places under a pointed set and a family of simplices. -/
def underMap {n : ℕ} (A : FinPtd.{u}) (I : Fin n → SimplexCategory) :
    nerve (Under A) ⊗ NDelta.over.{u} I ⟶
      nerve (Under ((A, op (DeltaN.of I)) : FinPtd.{u} × (DeltaN.{u} n)ᵒᵖ)) where
  app _ := ↾fun x => Functor.prod' x.1 x.2 ⋙ underPlace A (DeltaN.of I)
  naturality _ _ _ := rfl

/-- The pointed set and the length of a string at a place. -/
def place : FinPtd.{u} × (DeltaN.{u} 1)ᵒᵖ ⥤ SegalGamma × SimplexCategoryᵒᵖ :=
  FinPtd.toGamma.prod FurtherTheory.AssociativeCut.toSimplexOp

variable (E : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ SSet.{u})

/-- The diagrams of the cells of a given length, on the pointed sets and the simplices. -/
def cells : SimplexCategoryᵒᵖ ⥤ FinPtd.{u} × (DeltaN.{u} 1)ᵒᵖ ⥤ SSet.{u} :=
  (place ⋙ Functor.curry.obj ((prod.associativity _ _ _).functor ⋙ E) ⋙ flipFunctor _ _ _).flip

variable {E} {𝒱 : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  (ζ : (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ cells E ⋙ totalFunctor ⟶ 𝒱)
  {m m' : SegalGamma} {K K' : Fin (1 + 1 + 1) → SimplexCategory}

/-- The place of a value of a `Γ`-object at a multi-index. -/
def placeOf (m : SegalGamma) (K : Fin (1 + 1 + 1) → SimplexCategory) :
    FinPtd.{u} × (DeltaN.{u} 1)ᵒᵖ :=
  (FinPtd.ofGamma.obj m, op (DeltaN.of ((initFunctor 1).obj ((takeFunctor (1 + 1) 1).obj K))))

/-- The map between the places of two values. -/
def placeHom (f : m ⟶ m') (g : K' ⟶ K) : placeOf.{u} m K ⟶ placeOf.{u} m' K' :=
  (FinPtd.ofGamma.map f,
    Quiver.Hom.op ((DeltaN.lift 1).map ((initFunctor 1).map ((takeFunctor (1 + 1) 1).map g))))

/-- The point of the `Γ`-object of all maps into the powers of the rows `𝒱` that a cell gives. -/
noncomputable def point (σ : (E.obj (m, op (K 0), op (K 1))).obj (op (K 2))) :
    (((rowsAmbient 𝒱 1).obj m).obj (op K)) _⦋0⦌ :=
  ambientPoint (_ ◁ underMap (FinPtd.ofGamma.obj m) _ ≫
    ofUnder (F := (cells E).obj (op (K 2))) (x := placeOf m K) σ ≫
      ζ.app (op ((dropFunctor (1 + 1) 1).obj K)))

/-- The chains of places are natural in the pointed set and the simplices. -/
theorem tensorHom_underMap {n : ℕ} {A A' : FinPtd.{u}} (α : A ⟶ A')
    {I I' : Fin n → SimplexCategory} (θ : I' ⟶ I) :
    (nerveMap (Under.map α) ⊗ₘ (NDelta.overFunctor.{u} n).map θ) ≫ underMap A I =
      underMap A' I' ≫ nerveMap (Under.map ((α, Quiver.Hom.op ((DeltaN.lift n).map θ)) :
        ((A, op (DeltaN.of I)) : FinPtd.{u} × (DeltaN.{u} n)ᵒᵖ) ⟶ (A', op (DeltaN.of I')))) :=
  rfl

/-- **The point of a cell is natural.** -/
theorem map_point (σ : (E.obj (m, op (K 0), op (K 1))).obj (op (K 2))) (f : m ⟶ m') (g : K' ⟶ K) :
    (((rowsAmbient 𝒱 1).map f).app (op K')).app _
      ((((rowsAmbient 𝒱 1).obj m).map g.op).app _ (point ζ σ)) =
        point ζ ((E.obj _).map (g 2).op ((E.map (f, (g 0).op, (g 1).op)).app _ σ)) := by
  rw [point, map_ambientPoint, gammaMap_ambientPoint, point]
  refine congrArg ambientPoint ?_
  have h := tensorHom_ofUnder (F := (cells E).obj (op (K 2))) (x := placeOf m K) σ (g 1)
    (placeHom f g)
  have h' := ofUnder_totalFunctor_map (F := (cells E).obj (op (K 2)))
    ((((cells E).obj (op (K 2))).map (placeHom f g)).app _
      ((((cells E).obj (op (K 2))).obj (placeOf m K)).map (g 1).op σ)) ((cells E).map (g 2).op)
  refine Eq.trans (b := _ ◁ underMap _ _ ≫ ((SSet.stdSimplex.{u}.map (g 1) ⊗ₘ
    nerveMap (Under.map (placeHom f g))) ≫ ofUnder (F := (cells E).obj (op (K 2)))
      (x := placeOf m K) σ) ≫ (ζ.app (op ((dropFunctor (1 + 1) 1).obj K)) ≫
        𝒱.map ((dropFunctor (1 + 1) 1).map g).op)) rfl ?_
  refine congrArg (_ ◁ underMap _ _ ≫ ·) (((congrArg₂ (· ≫ ·) h
    (ζ.naturality ((dropFunctor (1 + 1) 1).map g).op).symm).trans
      (Category.assoc _ _ _).symm).trans (congrArg (· ≫ ζ.app _) (h'.trans (congrArg ofUnder ?_))))
  have e : E.map ((𝟙 m, 𝟙 (op (K 0)), (g 1).op) :
        (m, op (K 0), op (K 1)) ⟶ (m, op (K 0), op (K' 1))) ≫
      E.map ((FinPtd.toGamma.{u}.map (FinPtd.ofGamma.map f), (g 0).op, 𝟙 (op (K' 1))) :
        (m, op (K 0), op (K' 1)) ⟶ (m', op (K' 0), op (K' 1))) =
          E.map (f, (g 0).op, (g 1).op) :=
    (E.map_comp _ _).symm.trans (congrArg E.map (Prod.ext ((Category.id_comp _).trans
      (FinPtd.toGamma_map_ofGamma_map.{u} f)) (Prod.ext (Category.id_comp _) (Category.comp_id _))))
  exact congrArg (fun φ : E.obj _ ⟶ E.obj (m', op (K' 0), op (K' 1)) =>
    (E.obj _).map (g 2).op (φ.app _ σ)) e

/-- The entries of a multi-index. -/
def entries : (Fin (1 + 1 + 1) → SimplexCategory)ᵒᵖ ⥤
    (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) × SimplexCategoryᵒᵖ :=
  ((Pi.eval _ 0).op.prod' (Pi.eval _ 1).op).prod' (Pi.eval _ 2).op

variable (E) in
/-- The `Γ`-object in simplicial spaces of three directions whose spaces are the sets of cells. -/
def discrete : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1 + 1) :=
  Functor.curry.obj E ⋙ Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj entries ⋙
    (Functor.whiskeringRight _ _ _).obj (SimplicialObject.const (Type u))

/-- The map from the sets of cells to a `Γ`-object in simplicial spaces that a natural family of
points gives. -/
def ofPoints {W : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1 + 1)}
    (p : ∀ (m : SegalGamma) (K : Fin (1 + 1 + 1) → SimplexCategory),
      (E.obj (m, op (K 0), op (K 1))).obj (op (K 2)) → ((W.obj m).obj (op K)) _⦋0⦌)
    (hp : ∀ {m m' : SegalGamma} {K K' : Fin (1 + 1 + 1) → SimplexCategory} (f : m ⟶ m')
      (g : K' ⟶ K) (σ : (E.obj (m, op (K 0), op (K 1))).obj (op (K 2))),
        ((W.map f).app (op K')).app _ (((W.obj m).map g.op).app _ (p m K σ)) =
          p m' K' ((E.obj _).map (g 2).op ((E.map (f, (g 0).op, (g 1).op)).app _ σ))) :
    discrete E ⟶ W where
  app m :=
    { app := fun K =>
        { app := fun n => ↾fun σ =>
            ((W.obj m).obj K).map (SimplexCategory.const _ _ 0).op (p m K.unop σ)
          naturality := fun n n' θ => ConcreteCategory.hom_ext _ _ fun σ =>
            congrArg (fun φ => φ (p m K.unop σ))
              (((W.obj m).obj K).map_comp (SimplexCategory.const n.unop ⦋0⦌ 0).op θ) }
      naturality := fun K K' g => by
        ext n σ
        have h := hp (𝟙 m) g.unop σ
        rw [W.map_id] at h
        refine Eq.trans ?_ (NatTrans.naturality_apply ((W.obj m).map g)
          (SimplexCategory.const n.unop ⦋0⦌ 0).op (p m K.unop σ)).symm
        exact congrArg (((W.obj m).obj K').map (SimplexCategory.const n.unop ⦋0⦌ 0).op) h.symm }
  naturality m m' f := by
    ext K n σ
    have h := hp f (𝟙 K.unop) σ
    rw [op_id, CategoryTheory.Functor.map_id] at h
    refine Eq.trans ?_ (NatTrans.naturality_apply ((W.map f).app K)
      (SimplexCategory.const n.unop ⦋0⦌ 0).op (p m K.unop σ)).symm
    refine congrArg (((W.obj m').obj K).map (SimplexCategory.const n.unop ⦋0⦌ 0).op)
      (Eq.trans ?_ h.symm)
    refine congrArg (p m' K.unop) ?_
    exact (congrArg (fun φ : _ ⟶ (E.obj (m', op (K.unop 0), op (K.unop 1))).obj _ =>
      φ ((E.map (f, 𝟙 (op (K.unop 0)), 𝟙 (op (K.unop 1)))).app _ σ))
        ((E.obj _).map_id (op (K.unop 2)))).symm

/-- The map from the sets of cells to the `Γ`-object of all maps into the powers of the rows `𝒱`
that a natural family of maps from the total simplicial sets to the rows gives. -/
noncomputable def pointMap : discrete E ⟶ rowsAmbient 𝒱 1 :=
  ofPoints (fun _ _ => point ζ) fun f g σ => map_point ζ σ f g

end Place

end TensorCat.Target
