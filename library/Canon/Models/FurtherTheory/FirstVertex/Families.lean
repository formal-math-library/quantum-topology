import Canon.Models.FurtherTheory.FirstVertex.Comparison
import Canon.Lemmas.CobordismGeneral.Models.FirstVertex.Determined

/-!
# The simplicial sets of pairs

Pairs over `X` with parameters in `Δ[l]` form a simplicial set, as do the maps on the nerve of
the category of elements that invert the operators fixing first vertices. Both are determined by
simplices, and maps from `K` to them are the pairs and the maps with parameters in `K`.

## Main definitions and results

* `CobordismGeneral.FirstVertex.pairs`, `CobordismGeneral.FirstVertex.inverting`,
  `CobordismGeneral.FirstVertex.endMap`
* `CobordismGeneral.FirstVertex.isDetermined_pairs`,
  `CobordismGeneral.FirstVertex.isDetermined_inverting`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open CobordismGeneral.Localisation CobordismGeneral.Determined

noncomputable section

namespace CobordismGeneral.FirstVertex

variable {X Y K L E : SSet.{u}}

/-- The simplex of `Δ[l]` given by the identity. -/
abbrev idSimplex (l : SimplexCategoryᵒᵖ) : (SSet.stdSimplex.obj l.unop : SSet.{u}).obj l :=
  SSet.stdSimplex.objEquiv.symm (𝟙 _)

/-- The map of a simplex sends the identity simplex to the simplex. -/
theorem map_objEquiv_idSimplex {m : SimplexCategory} {n : SimplexCategoryᵒᵖ}
    (a : (SSet.stdSimplex.obj m : SSet.{u}).obj n) :
    (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv a)).app n (idSimplex n) = a := by
  obtain ⟨⟨n⟩⟩ := n
  obtain ⟨m⟩ := m
  exact SSet.stdSimplex.ext _ _ fun _ => rfl

/-- Restriction of a map on the nerve of the category of elements with parameters. -/
def restrictMap (i : Y ⟶ X) (j : L ⟶ K) (F : nerve X.Elements ⊗ K ⟶ E) :
    nerve Y.Elements ⊗ L ⟶ E :=
  (elementsMap i ⊗ₘ j) ≫ F

/-- Restriction keeps the property of inverting the operators that fix first vertices. -/
theorem InvertsFixing.restrictMap {F : nerve X.Elements ⊗ K ⟶ E} (hF : InvertsFixing F)
    (i : Y ⟶ X) (j : L ⟶ K) : InvertsFixing (FirstVertex.restrictMap i j F) :=
  fun e he κ => Eq.subst (motive := E.IsInvertibleEdge)
    (congrArg (fun k => F.app (op ⦋1⦌) ((elementsMap i).app _ e, k)) (deg_app j κ).symm)
    (hF _ (he.map i) _)

/-- The end of a restricted pair is the restricted end. -/
theorem Pair.fin_restrict (i : Y ⟶ X) (j : L ⟶ K) (p : Pair X K E) :
    (p.restrict i j).fin = FirstVertex.restrictMap i j p.fin :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

variable (E) in
/-- The simplicial set of pairs, as a functor. -/
def pairs : SSet.{u}ᵒᵖ ⥤ SSet.{u} where
  obj X :=
    { obj := fun l => Pair X.unop (SSet.stdSimplex.obj l.unop) E
      map := fun θ => ↾fun p => p.restrict (𝟙 _) (SSet.stdSimplex.map θ.unop)
      map_id := fun l => ConcreteCategory.hom_ext _ _ fun p =>
        (congrArg (p.restrict (𝟙 _)) (SSet.stdSimplex.map_id l.unop)).trans p.restrict_id
      map_comp := fun _ _ => ConcreteCategory.hom_ext _ _ fun _ => by
        apply Pair.ext' <;> intros <;> rfl }
  map i :=
    { app := fun l => ↾fun p => p.restrict i.unop (𝟙 _)
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => by
        apply Pair.ext' <;> intros <;> rfl }
  map_id _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => by
        apply Pair.ext' <;> intros <;> rfl
  map_comp _ _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => by
        apply Pair.ext' <;> intros <;> rfl

variable (E) in
/-- The simplicial set of maps that invert the operators fixing first vertices, as a functor. -/
def inverting : SSet.{u}ᵒᵖ ⥤ SSet.{u} where
  obj X :=
    { obj := fun l =>
        {F : nerve X.unop.Elements ⊗ SSet.stdSimplex.obj l.unop ⟶ E // InvertsFixing F}
      map := fun θ => ↾fun F =>
        ⟨restrictMap (𝟙 _) (SSet.stdSimplex.map θ.unop) F.1, F.2.restrictMap _ _⟩
      map_id := fun l => ConcreteCategory.hom_ext _ _ fun F => by
        refine Subtype.ext ?_
        refine (congrArg (fun j => restrictMap (𝟙 X.unop) j F.1)
          (SSet.stdSimplex.map_id l.unop)).trans ?_
        apply SSet.hom_ext; intro; apply ConcreteCategory.hom_ext; intro; rfl
      map_comp := fun _ _ => ConcreteCategory.hom_ext _ _ fun _ => by
        refine Subtype.ext ?_
        apply SSet.hom_ext; intro; apply ConcreteCategory.hom_ext; intro; rfl }
  map i :=
    { app := fun _ => ↾fun F => ⟨restrictMap i.unop (𝟙 _) F.1, F.2.restrictMap _ _⟩
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => by
        refine Subtype.ext ?_
        apply SSet.hom_ext; intro; apply ConcreteCategory.hom_ext; intro; rfl }
  map_id _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => by
    refine Subtype.ext ?_
    apply SSet.hom_ext; intro; apply ConcreteCategory.hom_ext; intro; rfl
  map_comp _ _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => by
    refine Subtype.ext ?_
    apply SSet.hom_ext; intro; apply ConcreteCategory.hom_ext; intro; rfl

variable (E) in
/-- The end of pairs. -/
def endMap [E.Quasicategory] : pairs E ⟶ inverting E where
  app _ :=
    { app := fun _ => ↾fun p => ⟨p.fin, p.invertsFixing_fin⟩
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun p =>
        Subtype.ext (p.fin_restrict (𝟙 _) (SSet.stdSimplex.map θ.unop)) }
  naturality _ _ i := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun p =>
    Subtype.ext (p.fin_restrict i.unop (𝟙 _))

/-! ### Maps into the simplicial set of pairs -/

/-- The map to the simplicial set of pairs of a pair with parameters. -/
def Pair.toHom (p : Pair X K E) : K ⟶ (pairs E).obj (op X) where
  app l := ↾fun κ => p.restrict (𝟙 X) (SSet.yonedaEquiv.symm κ : SSet.stdSimplex.obj l.unop ⟶ K)
  naturality l l' θ := ConcreteCategory.hom_ext _ _ fun κ => by
    change p.restrict (𝟙 X) (SSet.yonedaEquiv.symm (K.map θ κ)) =
      (p.restrict (𝟙 X) (SSet.yonedaEquiv.symm κ)).restrict (𝟙 X) (SSet.stdSimplex.map θ.unop)
    rw [Pair.restrict_restrict, Category.comp_id]
    exact congrArg (p.restrict (𝟙 X)) (SSet.yonedaEquiv_symm_naturality_left θ.unop κ).symm

/-- The value at a simplex of parameters of a map to the simplicial set of pairs, as a pair. -/
abbrev valueAt (f : K ⟶ (pairs E).obj (op X)) (l : SimplexCategoryᵒᵖ) (κ : K.obj l) :
    Pair X (SSet.stdSimplex.obj l.unop) E :=
  f.app l κ

/-- The values of a map to the simplicial set of pairs are natural. -/
theorem valueAt_map (f : K ⟶ (pairs E).obj (op X)) {l l' : SimplexCategoryᵒᵖ} (θ : l ⟶ l')
    (κ : K.obj l) :
    valueAt f l' (K.map θ κ) =
      (valueAt f l κ).restrict (𝟙 X) (SSet.stdSimplex.map θ.unop) :=
  NatTrans.naturality_apply f θ κ

/-- The pair with parameters of a map to the simplicial set of pairs. -/
def pairOfHom (f : K ⟶ (pairs E).obj (op X)) : Pair X K E where
  base :=
    { app := fun l => ↾fun xκ => (valueAt f l xκ.2).base.app l (xκ.1, idSimplex l)
      naturality := fun l l' θ => ConcreteCategory.hom_ext _ _ fun ⟨x, κ⟩ => by
        change (valueAt f l' (K.map θ κ)).base.app l' (X.map θ x, idSimplex l') =
          E.map θ ((valueAt f l κ).base.app l (x, idSimplex l))
        refine (congrArg (fun q : Pair X _ E => q.base.app l' (_, idSimplex l'))
          (valueAt_map f θ κ)).trans ?_
        exact NatTrans.naturality_apply (valueAt f l κ).base θ
          ((x, idSimplex l) : (X ⊗ SSet.stdSimplex.obj l.unop : SSet.{u}).obj l) }
  path :=
    { app := fun l => ↾fun yκ => (valueAt f l yκ.2).path.app l (yκ.1, idSimplex l)
      naturality := fun l l' θ => ConcreteCategory.hom_ext _ _ fun ⟨y, κ⟩ => by
        change (valueAt f l' (K.map θ κ)).path.app l'
            ((nerve X.Elements ⊗ Δ[1] : SSet.{u}).map θ y, idSimplex l') =
          E.map θ ((valueAt f l κ).path.app l (y, idSimplex l))
        refine (congrArg (fun q : Pair X _ E => q.path.app l' (_, idSimplex l'))
          (valueAt_map f θ κ)).trans ?_
        exact NatTrans.naturality_apply (valueAt f l κ).path θ
          ((y, idSimplex l) :
            ((nerve X.Elements ⊗ Δ[1]) ⊗ SSet.stdSimplex.obj l.unop : SSet.{u}).obj l) }
  path_zero l y κ := (valueAt f l κ).path_zero l y (idSimplex l)
  invertible y κ := by
    change E.IsInvertibleEdge
      ((valueAt f (op ⦋1⦌) (deg κ)).path.app _ ((deg y, interval), idSimplex _))
    refine Eq.subst (motive := E.IsInvertibleEdge) ?_
      ((valueAt f (op ⦋0⦌) κ).invertible y (idSimplex _))
    exact (congrArg (fun q : Pair X _ E => q.path.app (op ⦋1⦌) ((deg y, interval), idSimplex _))
      (valueAt_map f (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op κ)).symm

/-- The pair of the map of a pair. -/
theorem pairOfHom_toHom (p : Pair X K E) : pairOfHom p.toHom = p :=
  Pair.ext' (fun l x κ => congrArg (fun k => p.base.app l (x, k))
      (SSet.yonedaEquiv.apply_symm_apply κ))
    (fun l y κ => congrArg (fun k => p.path.app l (y, k)) (SSet.yonedaEquiv.apply_symm_apply κ))

/-- The map of the pair of a map. -/
theorem toHom_pairOfHom (f : K ⟶ (pairs E).obj (op X)) : (pairOfHom f).toHom = f := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun κ => ?_
  have key : ∀ n (a : (SSet.stdSimplex.obj l.unop : SSet.{u}).obj n),
      (valueAt f n ((SSet.yonedaEquiv.symm κ).app n a)) =
        (valueAt f l κ).restrict (𝟙 X)
          (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv a)) :=
    fun n a => NatTrans.naturality_apply f (SSet.stdSimplex.objEquiv a).op κ
  refine Pair.ext' (fun n x a => ?_) fun n y a => ?_
  · change (valueAt f n ((SSet.yonedaEquiv.symm κ).app n a)).base.app n
      (x, idSimplex n) = _
    rw [key]
    exact congrArg (fun k => (valueAt f l κ).base.app n (x, k))
      (map_objEquiv_idSimplex _)
  · change (valueAt f n ((SSet.yonedaEquiv.symm κ).app n a)).path.app n
      (y, idSimplex n) = _
    rw [key]
    exact congrArg (fun k => (valueAt f l κ).path.app n (y, k))
      (map_objEquiv_idSimplex _)

/-- Restriction of the parameters of the pair of a map. -/
theorem pairOfHom_comp (j : L ⟶ K) (f : K ⟶ (pairs E).obj (op X)) :
    pairOfHom (j ≫ f) = (pairOfHom f).restrict (𝟙 X) j :=
  Pair.ext' (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- Restriction of the source of the pair of a map. -/
theorem pairOfHom_map (i : Y ⟶ X) (f : K ⟶ (pairs E).obj (op X)) :
    pairOfHom (f ≫ (pairs E).map i.op) = (pairOfHom f).restrict i (𝟙 K) :=
  Pair.ext' (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- The map with parameters of a map to the simplicial set of inverting maps. -/
def mapOfHom (f : K ⟶ (inverting E).obj (op X)) : nerve X.Elements ⊗ K ⟶ E where
  app l := ↾fun yκ => (f.app l yκ.2).1.app l (yκ.1, idSimplex l)
  naturality l l' θ := ConcreteCategory.hom_ext _ _ fun ⟨y, κ⟩ => by
    change (f.app l' (K.map θ κ)).1.app l' ((nerve X.Elements).map θ y, idSimplex l') =
      E.map θ ((f.app l κ).1.app l (y, idSimplex l))
    rw [NatTrans.naturality_apply f θ κ]
    exact NatTrans.naturality_apply (f.app l κ).1 θ
      ((y, idSimplex l) : (nerve X.Elements ⊗ SSet.stdSimplex.obj l.unop : SSet.{u}).obj l)

/-- The map with parameters of a map to inverting maps inverts. -/
theorem invertsFixing_mapOfHom (f : K ⟶ (inverting E).obj (op X)) :
    InvertsFixing (mapOfHom f) := fun e he κ => by
  change E.IsInvertibleEdge ((f.app (op ⦋1⦌) (deg κ)).1.app _ (e, idSimplex _))
  rw [deg, NatTrans.naturality_apply f]
  exact (f.app (op ⦋0⦌) κ).2 e he (idSimplex _)

/-- A map to inverting maps is determined by its map with parameters. -/
theorem mapOfHom_injective :
    Function.Injective (mapOfHom : (K ⟶ (inverting E).obj (op X)) → _) := by
  intro f g h
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun κ =>
    Subtype.ext ?_
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
  obtain ⟨y, a⟩ := z
  have key : ∀ f : K ⟶ (inverting E).obj (op X),
      (mapOfHom f).app n (y, (SSet.yonedaEquiv.symm κ).app n a) = (f.app l κ).1.app n (y, a) := by
    intro f
    change (f.app n (K.map (SSet.stdSimplex.objEquiv a).op κ)).1.app n (y, idSimplex n) = _
    rw [NatTrans.naturality_apply f]
    exact congrArg (fun k => (f.app l κ).1.app n (y, k))
      (map_objEquiv_idSimplex _)
  rw [← key f, h, key g]

/-- The end of the pair of a map. -/
theorem fin_pairOfHom [E.Quasicategory] (f : K ⟶ (pairs E).obj (op X)) :
    (pairOfHom f).fin = mapOfHom (f ≫ (endMap E).app (op X)) :=
  SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun ⟨y, κ⟩ =>
    ((pairOfHom f).fin_app y κ).trans
      ((valueAt f l κ).fin_app y (idSimplex l)).symm

/-- Restriction of parameters of the map of a map to inverting maps. -/
theorem mapOfHom_comp (j : L ⟶ K) (f : K ⟶ (inverting E).obj (op X)) :
    mapOfHom (j ≫ f) = restrictMap (𝟙 X) j (mapOfHom f) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Restriction of the source of the map of a map to inverting maps. -/
theorem mapOfHom_map (i : Y ⟶ X) (f : K ⟶ (inverting E).obj (op X)) :
    mapOfHom (f ≫ (inverting E).map i.op) = restrictMap i (𝟙 K) (mapOfHom f) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-! ### Determination by simplices -/

/-- A chain comes from the simplex at its start. -/
theorem exists_chain_lift {l : SimplexCategoryᵒᵖ} (y : (nerve X.Elements).obj l) :
    ∃ (m : SimplexCategory) (s : X.obj (op m))
      (d : (nerve (SSet.stdSimplex.obj m : SSet.{u}).Elements).obj l),
      (elementsMap (SSet.yonedaEquiv.symm s : SSet.stdSimplex.obj m ⟶ X)).app l d = y :=
  ⟨_, (y.obj 0).2, liftChain y, elementsMap_liftChain y⟩

/-- A compatible family of maps with parameters on the simplices gives a map. -/
theorem existsUnique_desc_map {K : SSet.{u}}
    (φ : ∀ {m : SimplexCategory}, X.obj (op m) → (SSet.stdSimplex.obj m ⊗ K ⟶ E))
    (hφ : ∀ {m m' : SimplexCategory} (θ : m' ⟶ m) (s : X.obj (op m)),
      φ (X.map θ.op s) = SSet.stdSimplex.map θ ▷ K ≫ φ s) :
    ∃ G : X ⊗ K ⟶ E, ∀ (m : SimplexCategory) (s : X.obj (op m)) l
      (x : (SSet.stdSimplex.obj m : SSet.{u}).obj l) (κ : K.obj l),
      G.app l ((SSet.yonedaEquiv.symm s : SSet.stdSimplex.obj m ⟶ X).app l x, κ) =
        (φ s).app l (x, κ) := by
  refine ⟨{ app := fun l => ↾fun xκ => (φ xκ.1).app l (idSimplex l, xκ.2)
            naturality := fun l l' θ => ConcreteCategory.hom_ext _ _ fun ⟨x, κ⟩ => ?_ },
    fun m s l x κ => ?_⟩
  · change (φ (X.map θ x)).app l' (idSimplex l', K.map θ κ) =
      E.map θ ((φ x).app l (idSimplex l, κ))
    rw [show X.map θ x = X.map θ.unop.op x from rfl, hφ]
    exact NatTrans.naturality_apply (φ x) θ
      ((idSimplex l, κ) : (SSet.stdSimplex.obj l.unop ⊗ K : SSet.{u}).obj l)
  · change (φ (X.map (SSet.stdSimplex.objEquiv x).op s)).app l (idSimplex l, κ) = _
    rw [hφ]
    exact congrArg (fun x' => (φ s).app l (x', κ))
      (map_objEquiv_idSimplex _)

/-- Pairs are determined by simplices. -/
theorem isDetermined_pairs : IsDetermined (pairs E) := by
  intro X l φ hφ
  let ψ : ∀ {m : SimplexCategory}, X.obj (op m) →
      Pair (SSet.stdSimplex.obj m) (SSet.stdSimplex.obj l.unop) E := fun s => φ s
  have hψ : ∀ {m m' : SimplexCategory} (θ : m' ⟶ m) (s : X.obj (op m)),
      ψ (X.map θ.op s) = (ψ s).restrict (SSet.stdSimplex.map θ) (𝟙 _) := fun θ s => hφ θ s
  obtain ⟨G, hG⟩ := existsUnique_desc_map (fun {m} s => (ψ s).base) fun {m m'} θ s => by
    rw [hψ]
    exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  obtain ⟨F, hF, -⟩ := existsUnique_desc (X := X) (K := Δ[1] ⊗ SSet.stdSimplex.obj l.unop)
    (fun {m} s => (α_ _ _ _).inv ≫ (ψ s).path) fun {m m'} θ s => by
    rw [hψ]
    exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  have hF' : ∀ (m : SimplexCategory) (s : X.obj (op m)) n
      (d : (nerve (SSet.stdSimplex.obj m : SSet.{u}).Elements).obj n)
      (a : (Δ[1] : SSet.{u}).obj n) (κ : (SSet.stdSimplex.obj l.unop : SSet.{u}).obj n),
      F.app n
          ((elementsMap (SSet.yonedaEquiv.symm s : SSet.stdSimplex.obj m ⟶ X)).app n d, (a, κ)) =
        (ψ s).path.app n ((d, a), κ) :=
    fun m s n d a κ => congrArg
      (fun φ : nerve (SSet.stdSimplex.obj m : SSet.{u}).Elements ⊗
          (Δ[1] ⊗ SSet.stdSimplex.obj l.unop) ⟶ E =>
        φ.app n (d, (a, κ))) (hF m s)
  let P : Pair X (SSet.stdSimplex.obj l.unop) E :=
    { base := G
      path := (α_ _ _ _).hom ≫ F
      path_zero := fun n y κ => by
        obtain ⟨m, s, d, rfl⟩ := exists_chain_lift y
        refine (hF' m s n d _ κ).trans (((ψ s).path_zero n d κ).trans ?_)
        refine (hG m s n _ κ).symm.trans ?_
        exact congrArg (fun x => G.app n (x, κ)) (ConcreteCategory.congr_hom (NatTrans.congr_app
          (firstVertex_naturality (SSet.yonedaEquiv.symm s : SSet.stdSimplex.obj m ⟶ X)) n) d).symm
      invertible := fun y κ => by
        obtain ⟨m, s, d, rfl⟩ := exists_chain_lift y
        refine Eq.subst (motive := E.IsInvertibleEdge) ?_ ((ψ s).invertible d κ)
        refine (hF' m s _ (deg d) interval (deg κ)).symm.trans ?_
        exact congrArg (fun y' => F.app (op ⦋1⦌) (y', (interval, deg κ))) (deg_app _ d) }
  refine ⟨P, fun m s => Pair.ext' (fun n x κ => hG m s n x κ)
    (fun n y κ => hF' m s n y.1 y.2 κ), fun P' hP' => ?_⟩
  refine Pair.ext' (fun n x κ => ?_) (fun n y κ => ?_)
  · have hx : (SSet.yonedaEquiv.symm x : SSet.stdSimplex.obj n.unop ⟶ X).app n (idSimplex n) = x :=
      SSet.yonedaEquiv.apply_symm_apply x
    rw [← hx]
    exact (congrArg (fun q : Pair (SSet.stdSimplex.obj n.unop) _ E => q.base.app n (idSimplex n, κ))
      (hP' n.unop x)).trans (hG n.unop x n (idSimplex n) κ).symm
  · obtain ⟨y, a⟩ := y
    obtain ⟨m, s, d, rfl⟩ := exists_chain_lift y
    exact (congrArg (fun q : Pair (SSet.stdSimplex.obj m) _ E => q.path.app n ((d, a), κ))
      (hP' m s)).trans (hF' m s n d a κ).symm

/-- Inverting maps are determined by simplices. -/
theorem isDetermined_inverting : IsDetermined (inverting E) := by
  intro X l φ hφ
  obtain ⟨F, hF, hF!⟩ := existsUnique_desc (X := X) (K := SSet.stdSimplex.obj l.unop)
    (fun {m} s => (show {F : nerve (SSet.stdSimplex.obj m : SSet.{u}).Elements ⊗
      SSet.stdSimplex.obj l.unop ⟶ E // InvertsFixing F} from φ s).1) fun {m m'} θ s => by
    refine (congrArg Subtype.val (hφ θ s)).trans ?_
    exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  have hinv : InvertsFixing F := fun e he κ => by
    have e' := elementsMap_liftChain e
    refine Eq.subst (motive := E.IsInvertibleEdge)
      (congrArg (fun z => F.app (op ⦋1⦌) (z, deg κ)) e') ?_
    refine Eq.subst (motive := E.IsInvertibleEdge) ?_
      ((show {F : nerve (SSet.stdSimplex.obj _ : SSet.{u}).Elements ⊗
        SSet.stdSimplex.obj l.unop ⟶ E // InvertsFixing F} from φ (e.obj 0).2).2
          (liftChain e) he κ)
    exact (congrArg (fun ψ : nerve _ ⊗ SSet.stdSimplex.obj l.unop ⟶ E =>
      ψ.app (op ⦋1⦌) (liftChain e, deg κ)) (hF _ (e.obj 0).2)).symm
  refine ⟨⟨F, hinv⟩, fun m s => Subtype.ext ?_, fun F' hF' => Subtype.ext (hF! _ fun m s => ?_)⟩
  · refine Eq.trans ?_ (hF m s)
    exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  · refine Eq.trans ?_ (congrArg Subtype.val (hF' m s))
    exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

end CobordismGeneral.FirstVertex
