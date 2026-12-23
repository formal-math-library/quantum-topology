import Canon.InfinityCat.Models.TypeProductsTotal
import Canon.Lemmas.FurtherTheory.SetCentres.IntervalTimesPoint
import Canon.Lemmas.FurtherTheory.SetCentres.PointsOfFamilies
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitCoCartesian
import Canon.Models.FurtherTheory.SetCentres.ColourValues

/-!
# The action of all maps of a pointed set

The maps of a pointed set to itself act on the algebra over the little `0`-cubes of the pointed
set: to a family of colours and a family of unions of points belong the families of values at
pairs of a colour and a point.  Values at one point are multiplied, and a point that is not hit
gets the base point.

## Main definition

* `FurtherTheory.SetCentres.endAction A`
-/

open CategoryTheory InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FurtherTheory.SetCentres

variable (A : Type) {c c' c'' : ModuleFamily.{1}} {K K' K'' : RectFam.{1} 0}

/-- The families of values at the pairs of a point of one colour and a point of one member. -/
def PairValue (c : ModuleFamily.{1}) (K : RectFam.{1} 0) (z : Fin (c.card * K.1.card)) : Type :=
  ∀ i, c.index i = (finProdFinEquiv.symm z).1 → ∀ h : onePoint ⟶ K,
    (RectFam.index 0).map h (0 : Fin 1) = some (finProdFinEquiv.symm z).2 →
      ColourValue A c.points.2 i

variable {A} [Zero A]

instance (z : Fin (c.card * K.1.card)) : Zero (PairValue A c K z) :=
  ⟨fun i _ _ _ => baseValue 0 _ i⟩

/-- The value at a pair of points, the base value where the second one is not kept. -/
def valueAt (w : ∀ z, PairValue A c K z) (i : Fin c.points.1) (h : onePoint ⟶ K) :
    ColourValue A c.points.2 i :=
  open Classical in
  if hh : ∃ y, (RectFam.index 0).map h (0 : Fin 1) = some y then
    w (finProdFinEquiv (c.index i, hh.choose)) i
      (congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (c.index i, hh.choose)).symm) h
      (hh.choose_spec.trans (congrArg some
        (congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (c.index i, hh.choose)).symm)))
  else baseValue 0 _ i

/-- The value at a pair of points in the family with its index. -/
theorem valueAt_eq (w : ∀ z, PairValue A c K z) {z : Fin (c.card * K.1.card)} {i : Fin c.points.1}
    (hi : c.index i = (finProdFinEquiv.symm z).1) {h : onePoint ⟶ K}
    (hh : (RectFam.index 0).map h (0 : Fin 1) = some (finProdFinEquiv.symm z).2) :
    valueAt w i h = w z i hi h hh := by
  have he : ∃ y, (RectFam.index 0).map h (0 : Fin 1) = some y := ⟨_, hh⟩
  refine (dif_pos he).trans ?_
  have hz : finProdFinEquiv (c.index i, he.choose) = z :=
    (finProdFinEquiv.symm_apply_eq.1 (Prod.ext hi.symm
      (Option.some.inj (hh.symm.trans he.choose_spec)))).symm
  have key : ∀ z' (_ : z' = z) (hi' : c.index i = (finProdFinEquiv.symm z').1)
      (hh' : (RectFam.index 0).map h (0 : Fin 1) = some (finProdFinEquiv.symm z').2),
      w z' i hi' h hh' = w z i hi h hh := by
    rintro _ rfl _ _
    rfl
  exact key _ hz _ _

/-- The values at the target of a pair of morphisms: the products over the fibres where a point is
hit, and the base values elsewhere. -/
def pushValue (f : c ⟶ c') (g : K ⟶ K')
    (v : ∀ i, (onePoint ⟶ K) → ColourValue A c.points.2 i) (i' : Fin c'.points.1)
    (h' : onePoint ⟶ K') : ColourValue A c'.points.2 i' :=
  open Classical in
  if e : ∃ h, h ≫ g = h' then fibreProd f.1.1 (fun i => v i e.choose) i' else baseValue 0 _ i'

/-- The values at the target at a point that is hit. -/
theorem pushValue_comp_right (f : c ⟶ c') (g : K ⟶ K')
    (v : ∀ i, (onePoint ⟶ K) → ColourValue A c.points.2 i) (i' : Fin c'.points.1)
    {h : onePoint ⟶ K} (hn : (RectFam.index 0).map (h ≫ g) (0 : Fin 1) ≠ none) :
    pushValue f g v i' (h ≫ g) = fibreProd f.1.1 (fun i => v i h) i' := by
  have e : ∃ h', h' ≫ g = h ≫ g := ⟨h, rfl⟩
  refine (dif_pos e).trans ?_
  have he : e.choose = h := eq_of_comp_eq g e.choose_spec
    ((congrArg (fun h : onePoint ⟶ K' => (RectFam.index 0).map h (0 : Fin 1))
      e.choose_spec).trans_ne hn)
  exact congrArg (fun h => fibreProd f.1.1 (fun i => v i h) i') he

/-- The values at the target at a point that is not hit. -/
theorem pushValue_of_not_exists (f : c ⟶ c') {g : K ⟶ K'}
    (v : ∀ i, (onePoint ⟶ K) → ColourValue A c.points.2 i) (i' : Fin c'.points.1)
    {h' : onePoint ⟶ K'} (e : ¬∃ h, h ≫ g = h') : pushValue f g v i' h' = baseValue 0 _ i' :=
  dif_neg e

/-- A point that is kept by a composite is kept by the first morphism. -/
theorem index_ne_none_of_comp {h : onePoint ⟶ K} {g : K ⟶ K'}
    (hn : (RectFam.index 0).map (h ≫ g) (0 : Fin 1) ≠ none) :
    (RectFam.index 0).map h (0 : Fin 1) ≠ none := fun h₀ => hn
  ((congrFun ((RectFam.index 0).map_comp h g) (0 : Fin 1)).trans
    (congrArg (fun o => Option.bind o ((RectFam.index 0).map g)) h₀))

/-- The values at the target only depend on those at the points that are kept. -/
theorem pushValue_congr (f : c ⟶ c') (g : K ⟶ K')
    {v v' : ∀ i, (onePoint ⟶ K) → ColourValue A c.points.2 i} {i' : Fin c'.points.1}
    {h' : onePoint ⟶ K'} (hn : (RectFam.index 0).map h' (0 : Fin 1) ≠ none)
    (hv : ∀ i h, f.1.1.map i = some i' → h ≫ g = h' → v i h = v' i h) :
    pushValue f g v i' h' = pushValue f g v' i' h' := by
  by_cases e : ∃ h, h ≫ g = h'
  · obtain ⟨h, rfl⟩ := e
    rw [pushValue_comp_right f g v i' hn, pushValue_comp_right f g v' i' hn]
    exact fibreProd_congr fun i hi => hv i h hi rfl
  · rw [pushValue_of_not_exists f v i' e, pushValue_of_not_exists f v' i' e]

/-- The values at the target of a composite. -/
theorem pushValue_comp (f : c ⟶ c') (f' : c' ⟶ c'') (g : K ⟶ K') (g' : K' ⟶ K'')
    (v : ∀ i, (onePoint ⟶ K) → ColourValue A c.points.2 i) (i : Fin c''.points.1)
    {h : onePoint ⟶ K''} (hn : (RectFam.index 0).map h (0 : Fin 1) ≠ none) :
    pushValue (f ≫ f') (g ≫ g') v i h = pushValue f' g' (pushValue f g v) i h := by
  by_cases e' : ∃ h', h' ≫ g' = h
  · obtain ⟨h', rfl⟩ := e'
    have hn' := index_ne_none_of_comp hn
    rw [pushValue_comp_right f' g' _ i hn]
    by_cases e : ∃ h₀, h₀ ≫ g = h'
    · obtain ⟨h₀, rfl⟩ := e
      have h₁ : (fun i => pushValue f g v i (h₀ ≫ g)) = fibreProd f.1.1 fun i => v i h₀ :=
        funext fun i => pushValue_comp_right f g v i hn'
      have h₂ := pushValue_comp_right (f ≫ f') (g ≫ g') v i (h := h₀)
        ((congrArg (fun h : onePoint ⟶ K'' => (RectFam.index 0).map h (0 : Fin 1))
          (Category.assoc h₀ g g')).symm.trans_ne hn)
      rw [h₁, Category.assoc, h₂]
      exact congrFun (fibreProd_comp f.1.1 f'.1.1 _) i
    · have h₁ : (fun i => pushValue f g v i h') = baseValue 0 _ :=
        funext fun i => pushValue_of_not_exists f v i e
      rw [h₁, fibreProd_baseValue]
      refine pushValue_of_not_exists _ v i fun ⟨h₀, h₂⟩ => e ⟨h₀, eq_of_comp_eq g' ?_ ?_⟩
      · rw [Category.assoc, h₂]
      · rwa [Category.assoc, h₂]
  · rw [pushValue_of_not_exists f' _ i e']
    exact pushValue_of_not_exists _ v i fun ⟨h₀, h₂⟩ => e' ⟨h₀ ≫ g, (Category.assoc _ _ _).trans h₂⟩

/-- The map of all values given by a pair of morphisms. -/
def totalValue (f : c ⟶ c') (g : K ⟶ K') (w : ∀ z, PairValue A c K z)
    (z : Fin (c'.card * K'.1.card)) : PairValue A c' K' z :=
  fun i _ h _ => pushValue f g (valueAt w) i h

/-- The map of the indices of pairs given by a pair of morphisms. -/
abbrev pairIndexMap (f : c ⟶ c') (g : K ⟶ K') :
    Fin (c.card * K.1.card) → Option (Fin (c'.card * K'.1.card)) :=
  FinPtd.smash.{1}.map (X := (FinPtd.of c.card, FinPtd.of K.1.card))
    (Y := (FinPtd.of c'.card, FinPtd.of K'.1.card))
    (ModuleFamily.indexFunctor.map f, (RectFam.index 0).map g)

/-- The index of the image of a pair of points. -/
theorem pairIndexMap_eq (f : c ⟶ c') (g : K ⟶ K') {i : Fin c.points.1} {i' : Fin c'.points.1}
    (hi : f.1.1.map i = some i') {h : onePoint ⟶ K} {y : Fin K.1.card}
    (hy : (RectFam.index 0).map h (0 : Fin 1) = some y) {z : Fin (c'.card * K'.1.card)}
    (hz : c'.index i' = (finProdFinEquiv.symm z).1)
    (hz' : (RectFam.index 0).map (h ≫ g) (0 : Fin 1) = some (finProdFinEquiv.symm z).2) :
    pairIndexMap f g (finProdFinEquiv (c.index i, y)) = some z := by
  have h₁ : f.1.2 (c.index i) = some (finProdFinEquiv.symm z).1 :=
    (f.2 i).trans ((congrArg (Option.map c'.index) hi).trans (congrArg some hz))
  have h₂ : (RectFam.index 0).map g y = some (finProdFinEquiv.symm z).2 :=
    (congrArg (fun o => Option.bind o ((RectFam.index 0).map g)) hy).symm.trans
      ((congrFun ((RectFam.index 0).map_comp h g) (0 : Fin 1)).symm.trans hz')
  have h₃ : finProdFinEquiv.symm (finProdFinEquiv (c.index i, y)) = (c.index i, y) :=
    finProdFinEquiv.symm_apply_apply _
  refine (congrArg (fun t : Fin c.card × Fin K.1.card => (f.1.2 t.1).bind fun a =>
    ((RectFam.index 0).map g t.2).map fun b => finProdFinEquiv (a, b)) h₃).trans ?_
  refine (congrArg (fun o => Option.bind o fun a => ((RectFam.index 0).map g y).map fun b =>
    finProdFinEquiv (a, b)) h₁).trans ?_
  refine (congrArg (Option.map fun b => finProdFinEquiv ((finProdFinEquiv.symm z).1, b))
    h₂).trans ?_
  exact congrArg some (finProdFinEquiv.apply_symm_apply z)

/-- A component of the map of all values only depends on the values over its index. -/
theorem isLocal_totalValue (f : c ⟶ c') (g : K ⟶ K') :
    TypeProd.IsLocal (X := PairValue A c K) (Y := PairValue A c' K') (pairIndexMap f g)
      (totalValue f g) := by
  refine fun z w w' hw => funext fun i' => funext fun hi' => funext fun h' => funext fun hh' => ?_
  refine pushValue_congr f g (hh'.trans_ne (Option.some_ne_none _)) fun i h hi hg => ?_
  subst hg
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1
    (index_ne_none_of_comp (hh'.trans_ne (Option.some_ne_none _)))
  have e := finProdFinEquiv.symm_apply_apply (c.index i, y)
  have e₁ : c.index i = (finProdFinEquiv.symm (finProdFinEquiv (c.index i, y))).1 :=
    (congrArg Prod.fst e).symm
  have e₂ : (RectFam.index 0).map h (0 : Fin 1) =
      some (finProdFinEquiv.symm (finProdFinEquiv (c.index i, y))).2 :=
    hy.trans (congrArg some (congrArg Prod.snd e).symm)
  exact (valueAt_eq w e₁ e₂).trans ((congrArg (fun v : PairValue A c K _ => v i e₁ h e₂)
    (hw _ (pairIndexMap_eq f g hi hy hi' hh'))).trans (valueAt_eq w' e₁ e₂).symm)

/-- The value of the image at a pair of points. -/
theorem valueAt_totalValue (f : c ⟶ c') (g : K ⟶ K') (w : ∀ z, PairValue A c K z)
    (i : Fin c'.points.1) {h : onePoint ⟶ K'}
    (hn : (RectFam.index 0).map h (0 : Fin 1) ≠ none) :
    valueAt (totalValue f g w) i h = pushValue f g (valueAt w) i h := by
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hn
  have e := finProdFinEquiv.symm_apply_apply (c'.index i, y)
  exact valueAt_eq (totalValue f g w) (congrArg Prod.fst e).symm
    (hy.trans (congrArg some (congrArg Prod.snd e).symm))

/-- Identities keep all values. -/
theorem totalValue_id (w : ∀ z, PairValue A c K z) : totalValue (𝟙 c) (𝟙 K) w = w := by
  refine funext fun z => funext fun i => funext fun hi => funext fun h => funext fun hh => ?_
  have e : h ≫ 𝟙 K = h := Category.comp_id h
  have hn : (RectFam.index 0).map (h ≫ 𝟙 K) (0 : Fin 1) ≠ none :=
    (congrArg (fun h : onePoint ⟶ K => (RectFam.index 0).map h (0 : Fin 1)) e).trans_ne
      (hh.trans_ne (Option.some_ne_none _))
  refine (congrArg (pushValue (𝟙 c) (𝟙 K) (valueAt w) i) e).symm.trans ?_
  refine (pushValue_comp_right (𝟙 c) (𝟙 K) (valueAt w) i hn).trans ?_
  exact (congrFun (fibreProd_id _) i).trans (valueAt_eq w hi hh)

/-- The map of all values of a composite. -/
theorem totalValue_comp (f : c ⟶ c') (f' : c' ⟶ c'') (g : K ⟶ K') (g' : K' ⟶ K'')
    (w : ∀ z, PairValue A c K z) :
    totalValue (f ≫ f') (g ≫ g') w = totalValue f' g' (totalValue f g w) := by
  refine funext fun z => funext fun i => funext fun hi => funext fun h => funext fun hh => ?_
  have hn := hh.trans_ne (Option.some_ne_none _)
  refine (pushValue_comp f f' g g' (valueAt w) i hn).trans ?_
  refine pushValue_congr f' g' hn fun i' h' _ hg => (valueAt_totalValue f g w i' ?_).symm
  subst hg
  exact index_ne_none_of_comp hn

variable (A) in
/-- The maps of a pointed set to itself with their action on it, as a functor of families of
colours and families of unions of points. -/
def endAction : ModuleFamily.{1} × RectFam.{1} 0 ⥤ TypeProd where
  obj p := ⟨p.1.card * p.2.1.card, PairValue A p.1 p.2⟩
  map f := TypeProd.ofTotal (pairIndexMap f.1 f.2) (totalValue f.1 f.2)
  map_id p := by
    have h : pairIndexMap (𝟙 p.1) (𝟙 p.2) = some := by
      refine (congrArg₂ (fun a b => FinPtd.smash.{1}.map (X := (FinPtd.of p.1.card,
        FinPtd.of p.2.1.card)) (Y := (FinPtd.of p.1.card, FinPtd.of p.2.1.card)) (a, b))
          (ModuleFamily.indexFunctor.map_id p.1) ((RectFam.index 0).map_id p.2)).trans ?_
      exact FinPtd.smash.{1}.map_id (FinPtd.of p.1.card, FinPtd.of p.2.1.card)
    refine Eq.trans ?_ TypeProd.ofTotal_id
    exact congrArg₂ TypeProd.ofTotal h (funext totalValue_id)
  map_comp {p p' p''} f f' := by
    have h : pairIndexMap (f.1 ≫ f'.1) (f.2 ≫ f'.2) =
        fun z => (pairIndexMap f.1 f.2 z).bind (pairIndexMap f'.1 f'.2) := by
      refine (congrArg₂ (fun a b => FinPtd.smash.{1}.map (X := (FinPtd.of p.1.card,
        FinPtd.of p.2.1.card)) (Y := (FinPtd.of p''.1.card, FinPtd.of p''.2.1.card)) (a, b))
          (ModuleFamily.indexFunctor.map_comp f.1 f'.1)
          ((RectFam.index 0).map_comp f.2 f'.2)).trans ?_
      exact FinPtd.smash.{1}.map_comp (X := (FinPtd.of p.1.card, FinPtd.of p.2.1.card))
        (Y := (FinPtd.of p'.1.card, FinPtd.of p'.2.1.card))
        (Z := (FinPtd.of p''.1.card, FinPtd.of p''.2.1.card))
        (ModuleFamily.indexFunctor.map f.1, (RectFam.index 0).map f.2)
        (ModuleFamily.indexFunctor.map f'.1, (RectFam.index 0).map f'.2)
    refine Eq.trans ?_ (TypeProd.ofTotal_comp (isLocal_totalValue f.1 f.2)
      (isLocal_totalValue f'.1 f'.2)).symm
    exact congrArg₂ TypeProd.ofTotal h (funext (totalValue_comp f.1 f'.1 f.2 f'.2))

/-- A pair of points over an index of the target comes from points there. -/
theorem exists_of_pairIndexMap_eq {f : c ⟶ c'} {g : K ⟶ K'} {z : Fin (c.card * K.1.card)}
    {z' : Fin (c'.card * K'.1.card)} (hz : pairIndexMap f g z = some z') {i : Fin c.points.1}
    (hi : c.index i = (finProdFinEquiv.symm z).1) {h : onePoint ⟶ K}
    (hh : (RectFam.index 0).map h (0 : Fin 1) = some (finProdFinEquiv.symm z).2) :
    (∃ i', f.1.1.map i = some i' ∧ c'.index i' = (finProdFinEquiv.symm z').1) ∧
      (RectFam.index 0).map (h ≫ g) (0 : Fin 1) = some (finProdFinEquiv.symm z').2 := by
  obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.1 hz
  obtain ⟨b, hb', rfl⟩ := Option.map_eq_some_iff.1 hb
  rw [Equiv.symm_apply_apply]
  have h₁ : (f.1.1.map i).map c'.index = some a :=
    (f.2 i).symm.trans ((congrArg f.1.2 hi).trans ha)
  refine ⟨Option.map_eq_some_iff.1 h₁, ?_⟩
  exact (congrFun ((RectFam.index 0).map_comp h g) (0 : Fin 1)).trans
    ((congrArg (fun o => Option.bind o ((RectFam.index 0).map g)) hh).trans hb')

/-- Pairs of coCartesian morphisms go to coCartesian morphisms. -/
theorem isCoCartesianEdge_endAction {f : c ⟶ c'} (hf : moduleCoCartesian f) {g : K ⟶ K'}
    (hg : rectCoCartesian 0 g) : IsCoCartesianEdge TypeProd.proj
      (ComposableArrows.mk₁ ((endAction A).map (X := (c, K)) (Y := (c', K')) (f, g))) := by
  obtain ⟨ι, hι⟩ := FieldTheoryResults.DefectTriple.exists_fibre_singleton f hf
  have hval : ∀ (w : ∀ z, PairValue A c K z) (i : Fin c'.points.1) {h : onePoint ⟶ K}
      (_ : (RectFam.index 0).map (h ≫ g) (0 : Fin 1) ≠ none),
      (pushValue f g (valueAt w) i (h ≫ g)).1 = (valueAt w (ι i) h).1 := fun w i h hn =>
    (congrArg Subtype.val (pushValue_comp_right f g (valueAt w) i hn)).trans
      (fibreProd_of_singleton _ (hι i))
  refine TypeProd.isCoCartesianEdge_ofTotal (isLocal_totalValue f g) (fun z y => ?_)
    fun z' w w' hw z hz => ?_
  · -- the values of `y` at the images of the points over `z`
    let P : Fin c.points.1 → (onePoint ⟶ K) → Fin c'.points.1 → Prop := fun i h i' =>
      f.1.1.map i = some i' ∧ c'.index i' = (finProdFinEquiv.symm z).1 ∧
        (RectFam.index 0).map (h ≫ g) (0 : Fin 1) = some (finProdFinEquiv.symm z).2
    let X : ∀ i, (onePoint ⟶ K) → ColourValue A c.points.2 i := fun i h =>
      open Classical in
      if e : ∃ i', P i h i' then
        ⟨(y e.choose e.choose_spec.2.1 (h ≫ g) e.choose_spec.2.2).1, fun hi =>
          (y _ _ _ _).2 (f.1.1.mem_of_map_eq hi e.choose_spec.1)⟩
      else baseValue 0 _ i
    have hX : ∀ i h i' (e : P i h i'), (X i h).1 = (y i' e.2.1 (h ≫ g) e.2.2).1 := by
      intro i h i' e
      have he : ∃ i', P i h i' := ⟨i', e⟩
      refine (congrArg Subtype.val (dif_pos he)).trans ?_
      have key : ∀ i₁ (_ : i₁ = i') (e₁ : P i h i₁),
          (y i₁ e₁.2.1 (h ≫ g) e₁.2.2).1 = (y i' e.2.1 (h ≫ g) e.2.2).1 := by
        rintro _ rfl _
        rfl
      exact key _ (Option.some.inj (he.choose_spec.1.symm.trans e.1)) he.choose_spec
    refine ⟨fun _ i _ h _ => X i h, funext fun i => funext fun hi => funext fun h =>
      funext fun hh => Subtype.ext ?_⟩
    have hn := hh.trans_ne (Option.some_ne_none _)
    obtain ⟨h, rfl⟩ := exists_comp_eq hg hn
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (index_ne_none_of_comp hn)
    have e := finProdFinEquiv.symm_apply_apply (c.index (ι i), b)
    refine (hval _ i hn).trans ((congrArg Subtype.val (valueAt_eq (fun _ i _ h _ => X i h)
      (congrArg Prod.fst e).symm (hb.trans (congrArg some (congrArg Prod.snd e).symm)))).trans ?_)
    exact hX (ι i) h i ⟨(f.1.1.mem_fibre _ _).1 ((hι i).symm ▸ List.mem_singleton_self _), hi, hh⟩
  · refine funext fun i => funext fun hi => funext fun h => funext fun hh => Subtype.ext ?_
    obtain ⟨⟨i', hi', hz'⟩, hh'⟩ := exists_of_pairIndexMap_eq hz hi hh
    have hn := hh'.trans_ne (Option.some_ne_none _)
    obtain rfl : i = ι i' := List.mem_singleton.1 ((hι i') ▸ (f.1.1.mem_fibre i i').2 hi')
    have key := congrArg (fun v : PairValue A c' K' z' => (v i' hz' (h ≫ g) hh').1) hw
    have e := ((hval w i' hn).symm.trans key).trans (hval w' i' hn)
    exact (congrArg Subtype.val (valueAt_eq w hi hh)).symm.trans
      (e.trans (congrArg Subtype.val (valueAt_eq w' hi hh)))

end FurtherTheory.SetCentres

end
