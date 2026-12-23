import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Union
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.Product
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AllDirections
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DiscreteLift
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Product

/-!
# Simplices with degenerate vertices in a direction

The simplices of a multi-simplicial space whose vertices in a direction are degenerate from the
multi-index vanishing above it form a multi-simplicial space, functorially. In an injectively
fibrant `n`-fold Segal space their inclusion is a levelwise weak equivalence: taking the vertices is
a Kan fibration, and the degeneracy from the multi-index vanishing above is a weak equivalence.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon.MultiSimplicialSpace

variable {n : ℕ} (i : Fin n)

/-- A simplex of the entry of a multi-index in a direction, in particular a vertex, as a map of
multi-indices. -/
def directionVertex (k : MultiSimplex n) {a : SimplexCategory} (v : a ⟶ k i) :
    (directionFunctor i k).obj a ⟶ k :=
  (directionFunctor i k).map v ≫ GammaSpace.directionSelf i k

/-- The simplices of the entries in a direction are natural. -/
theorem directionVertex_comp {k k' : MultiSimplex n} (u : k' ⟶ k) {a : SimplexCategory}
    (v : a ⟶ k' i) :
    directionVertex i k' v ≫ u =
      ((directionFunctors i).map u).app a ≫ directionVertex i k (v ≫ u i) := by
  funext j
  change ((directionFunctor i k').map v j ≫ GammaSpace.directionSelf i k' j) ≫ u j =
    dite _ _ _ ≫ (directionFunctor i k).map (v ≫ u i) j ≫ GammaSpace.directionSelf i k j
  by_cases h : j = i
  · subst h
    rw [dif_pos rfl, GammaSpace.directionSelf, GammaSpace.directionSelf, dif_pos rfl, dif_pos rfl,
      directionFunctor_map_self, directionFunctor_map_self]
    simp
  · rw [dif_neg h, GammaSpace.directionSelf, GammaSpace.directionSelf, dif_neg h, dif_neg h,
      directionFunctor_map_of_ne h, directionFunctor_map_of_ne h]
    simp

variable (X : MultiSimplicialSpace.{u} n)

/-- The simplices of a level whose vertices in a direction are degenerate from the multi-index
vanishing above it. -/
def pinnedLevel (k : (MultiSimplex n)ᵒᵖ) : (X.obj k).Subcomplex :=
  ⨅ v : (⦋0⦌ : SimplexCategory) ⟶ k.unop i,
    (SSet.Subcomplex.range
      (X.map (((directionFunctors i).map (toZeroAbove i k.unop)).app ⦋0⦌).op)).preimage
        (X.map (directionVertex i k.unop v).op)

theorem mem_pinnedLevel_iff {k : (MultiSimplex n)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (x : (X.obj k).obj l) :
    x ∈ (pinnedLevel i X k).obj l ↔ ∀ v, ∃ y,
      (X.map (((directionFunctors i).map (toZeroAbove i k.unop)).app ⦋0⦌).op).app l y =
        (X.map (directionVertex i k.unop v).op).app l x := by
  simp [pinnedLevel]
  rfl

/-- Restriction keeps the vertices degenerate. -/
theorem pinnedLevel_le_preimage {k k' : (MultiSimplex n)ᵒᵖ} (u : k ⟶ k') :
    pinnedLevel i X k ≤ (pinnedLevel i X k').preimage (X.map u) := by
  intro l x hx
  refine (mem_pinnedLevel_iff i X _).2 fun v ↦ ?_
  obtain ⟨y, hy⟩ := (mem_pinnedLevel_iff i X x).1 hx (v ≫ u.unop i)
  refine ⟨(X.map (((directionFunctors i).map (zeroAboveMap i u.unop)).app ⦋0⦌).op).app l y, ?_⟩
  have h₁ : ((directionFunctors i).map u.unop).app ⦋0⦌ ≫
      ((directionFunctors i).map (toZeroAbove i k.unop)).app ⦋0⦌ =
      ((directionFunctors i).map (toZeroAbove i k'.unop)).app ⦋0⦌ ≫
        ((directionFunctors i).map (zeroAboveMap i u.unop)).app ⦋0⦌ := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
      comp_toZeroAbove]
  have key : ∀ {a b c : MultiSimplex n} (f : a ⟶ b) (g : b ⟶ c) (z : (X.obj (op c)).obj l),
      (X.map f.op).app l ((X.map g.op).app l z) = (X.map (f ≫ g).op).app l z := fun f g z ↦ by
    rw [op_comp, X.map_comp, NatTrans.comp_app]
    rfl
  change _ = (X.map (directionVertex i k'.unop v).op).app l ((X.map u.unop.op).app l x)
  rw [key, key, directionVertex_comp, ← h₁, ← key]
  exact (congrArg _ hy).trans (key _ _ x)

/-- Restriction of simplices with degenerate vertices. -/
def pinnedRestrict {k k' : (MultiSimplex n)ᵒᵖ} (u : k ⟶ k') :
    (pinnedLevel i X k : SSet.{u}) ⟶ (pinnedLevel i X k' : SSet.{u}) :=
  SSet.Subcomplex.lift ((pinnedLevel i X k).ι ≫ X.map u) (by
    rintro l _ ⟨x, rfl⟩
    exact pinnedLevel_le_preimage i X u l x.2)

@[reassoc (attr := simp)]
theorem pinnedRestrict_ι {k k' : (MultiSimplex n)ᵒᵖ} (u : k ⟶ k') :
    pinnedRestrict i X u ≫ (pinnedLevel i X k').ι = (pinnedLevel i X k).ι ≫ X.map u :=
  SSet.Subcomplex.lift_ι _ _

/-- The simplices with degenerate vertices in a direction, as a multi-simplicial space. -/
def pinnedEnds : MultiSimplicialSpace.{u} n where
  obj k := (pinnedLevel i X k : SSet.{u})
  map u := pinnedRestrict i X u
  map_id k := by
    rw [← cancel_mono (pinnedLevel i X k).ι]
    simp
  map_comp {k k' k''} f g := by
    rw [← cancel_mono (pinnedLevel i X k'').ι]
    simp

/-- The inclusion of the simplices with degenerate vertices. -/
def pinnedEndsι : pinnedEnds i X ⟶ X where
  app k := (pinnedLevel i X k).ι
  naturality _ _ u := pinnedRestrict_ι i X u

variable {X} {Y : MultiSimplicialSpace.{u} n}

/-- Maps keep the vertices degenerate. -/
theorem pinnedLevel_le_preimage_app (F : X ⟶ Y) (k : (MultiSimplex n)ᵒᵖ) :
    pinnedLevel i X k ≤ (pinnedLevel i Y k).preimage (F.app k) := by
  intro l x hx
  refine (mem_pinnedLevel_iff i Y _).2 fun v ↦ ?_
  obtain ⟨y, hy⟩ := (mem_pinnedLevel_iff i X x).1 hx v
  refine ⟨(F.app _).app l y, ?_⟩
  have key := fun {a b : (MultiSimplex n)ᵒᵖ} (f : a ⟶ b) (z : (X.obj a).obj l) ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality f) l) z
  exact (key _ y).symm.trans ((congrArg ((F.app _).app l) hy).trans (key _ x))

/-- The map of simplices with degenerate vertices at one index given by a map. -/
def pinnedLevelMap (F : X ⟶ Y) (k : (MultiSimplex n)ᵒᵖ) :
    (pinnedLevel i X k : SSet.{u}) ⟶ (pinnedLevel i Y k : SSet.{u}) :=
  SSet.Subcomplex.lift ((pinnedLevel i X k).ι ≫ F.app k) (by
    rintro l _ ⟨x, rfl⟩
    exact pinnedLevel_le_preimage_app i F k l x.2)

@[reassoc (attr := simp)]
theorem pinnedLevelMap_ι (F : X ⟶ Y) (k : (MultiSimplex n)ᵒᵖ) :
    pinnedLevelMap i F k ≫ (pinnedLevel i Y k).ι = (pinnedLevel i X k).ι ≫ F.app k :=
  SSet.Subcomplex.lift_ι _ _

/-- The map of simplices with degenerate vertices given by a map. -/
def pinnedEndsMap (F : X ⟶ Y) : pinnedEnds i X ⟶ pinnedEnds i Y where
  app k := pinnedLevelMap i F k
  naturality k k' u := by
    refine (cancel_mono (pinnedLevel i Y k').ι).1 ?_
    simp [pinnedEnds]

@[reassoc]
theorem pinnedEndsMap_ι (F : X ⟶ Y) :
    pinnedEndsMap i F ≫ pinnedEndsι i Y = pinnedEndsι i X ≫ F :=
  NatTrans.ext (funext fun k ↦ pinnedLevelMap_ι i F k)

variable (X) (k : MultiSimplex n)

/-- The vertices of a simplex in a direction, as a map to a product. -/
noncomputable def verticesMap :
    X.obj (op k) ⟶ ∏ᶜ fun _ : (⦋0⦌ : SimplexCategory) ⟶ k i ↦
      X.obj (op ((directionFunctor i k).obj ⦋0⦌)) :=
  Pi.lift fun v ↦ X.map (directionVertex i k v).op

/-- The maps of corepresented diagrams given by the vertices, as one map. -/
def verticesCorepMap :
    mapSpace.copies ((⦋0⦌ : SimplexCategory) ⟶ k i)
        (coyoneda.obj (op (op ((directionFunctor i k).obj ⦋0⦌))) ⋙ uliftFunctor.{u, 0}) ⟶
      coyoneda.obj (op (op k)) ⋙ uliftFunctor.{u, 0} where
  app m := ↾fun (x : ((⦋0⦌ : SimplexCategory) ⟶ k i) ×
      ULift.{u} (op ((directionFunctor i k).obj ⦋0⦌) ⟶ m)) ↦
    ULift.up ((directionVertex i k x.1).op ≫ x.2.down)
  naturality _ _ f := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact congrArg ULift.up (Category.assoc (directionVertex i k x.1).op x.2.down f).symm

/-- Different vertices corepresent disjoint subdiagrams. -/
theorem mono_verticesCorepMap : Mono (verticesCorepMap.{u} i k) := by
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun m ↦ (mono_iff_injective _).2 ?_
  rintro ⟨v, ⟨f⟩⟩ ⟨w, ⟨g⟩⟩ h
  have hl := fun l ↦ congrFun (congrArg (fun x ↦ Quiver.Hom.unop (ULift.down x)) h) l
  simp only [verticesCorepMap] at hl
  have e : ∀ v : (⦋0⦌ : SimplexCategory) ⟶ k i,
      directionVertex i k v i = eqToHom (directionFunctor_obj_self _) ≫ v := fun v ↦ by
    change (directionFunctor i k).map v i ≫ GammaSpace.directionSelf i k i = _
    rw [directionFunctor_map_self, GammaSpace.directionSelf, dif_pos rfl]
    simp
  have hi : (f.unop i ≫ eqToHom (directionFunctor_obj_self _)) ≫ v =
      (g.unop i ≫ eqToHom (directionFunctor_obj_self _)) ≫ w := by
    have := hl i
    change f.unop i ≫ directionVertex i k v i = g.unop i ≫ directionVertex i k w i at this
    simpa only [e, Category.assoc] using this
  have hvw : v = w := by
    have := congrArg (fun a ↦ SimplexCategory.const ⦋0⦌ (m.unop i) 0 ≫ a) hi
    simp only [← Category.assoc, Subsingleton.elim (_ ≫ eqToHom _) (𝟙 (⦋0⦌ : SimplexCategory)),
      Category.id_comp] at this
    exact this
  subst hvw
  refine Prod.ext rfl (ULift.ext _ _ (Quiver.Hom.unop_inj (funext fun l ↦ ?_)))
  have hf := hl l
  change f.unop l ≫ directionVertex i k v l = g.unop l ≫ directionVertex i k v l at hf
  by_cases h : l = i
  · subst h
    have : Subsingleton (m.unop l ⟶ (directionFunctor l k).obj ⦋0⦌ l) := by
      rw [directionFunctor_obj_self]
      infer_instance
    exact Subsingleton.elim _ _
  · have : IsIso (directionVertex i k v l) := by
      change IsIso ((directionFunctor i k).map v l ≫ GammaSpace.directionSelf i k l)
      rw [directionFunctor_map_of_ne h, GammaSpace.directionSelf, dif_neg h]
      infer_instance
    exact (cancel_mono _).1 hf

variable {X}

/-- Taking the vertices in a direction is a Kan fibration. -/
theorem fibration_verticesMap (hX : IsInjectivelyFibrant X) : Fibration (verticesMap i X k) := by
  have := mono_verticesCorepMap.{u} i k
  have := mapSpace.mono_whiskerConst (verticesCorepMap.{u} i k)
  have := mapSpace.fibration_precomp
    (Functor.whiskerRight (verticesCorepMap.{u} i k) (Functor.const SimplexCategoryᵒᵖ)) hX
  have e : verticesMap i X k = (mapSpace.evalUliftCorep (op k) X).inv ≫ mapSpace.precomp
      (Functor.whiskerRight (verticesCorepMap.{u} i k) (Functor.const SimplexCategoryᵒᵖ)) X ≫
      (mapSpace.copiesIso _ _ X).hom ≫ (Pi.mapIso fun _ ↦ mapSpace.evalUliftCorep
        (op ((directionFunctor i k).obj ⦋0⦌)) X).hom := by
    rw [Iso.eq_inv_comp]
    refine Pi.hom_ext _ _ fun v ↦ ?_
    simp only [verticesMap, mapSpace.copiesIso, Category.assoc, Pi.lift_π, Pi.mapIso]
    rw [show (lim.mapIso (Discrete.natIso fun _ : Discrete _ ↦ mapSpace.evalUliftCorep
      (op ((directionFunctor i k).obj ⦋0⦌)) X)).hom = Limits.Pi.map fun _ ↦
        (mapSpace.evalUliftCorep (op ((directionFunctor i k).obj ⦋0⦌)) X).hom from rfl]
    rw [Limits.Pi.map_π]
    erw [Pi.lift_π_assoc]
    exact (mapSpace.precomp_uliftCorepMap (directionVertex i k v).op X).symm
  rw [e]
  infer_instance

/-- The inclusion of the simplices with degenerate vertices is a levelwise weak equivalence. -/
theorem isLevelwiseWeakEquivalence_pinnedEndsι (hX : IsInjectivelyFibrant X)
    (hN : X.IsNFoldSegalSpace) : IsLevelwiseWeakEquivalence (pinnedEndsι i X) := by
  rintro ⟨k⟩
  let V := (⦋0⦌ : SimplexCategory) ⟶ k i
  let d : X.obj (op ((directionFunctor i (zeroAbove i k)).obj ⦋0⦌)) ⟶
      X.obj (op ((directionFunctor i k).obj ⦋0⦌)) :=
    X.map (((directionFunctors i).map (toZeroAbove i k)).app ⦋0⦌).op
  let s := fromZeroAbove i k
  have hs := fromZeroAbove_toZeroAbove i k
  let r : X.obj (op ((directionFunctor i k).obj ⦋0⦌)) ⟶
      X.obj (op ((directionFunctor i (zeroAbove i k)).obj ⦋0⦌)) :=
    X.map (((directionFunctors i).map s).app ⦋0⦌).op
  have e : ((directionFunctors i).map s).app ⦋0⦌ ≫
      ((directionFunctors i).map (toZeroAbove i k)).app ⦋0⦌ = 𝟙 _ :=
    NatTrans.congr_app (((directionFunctors i).map_comp s _).symm.trans
      ((congrArg _ hs).trans ((directionFunctors i).map_id _))) ⦋0⦌
  have hr : d ≫ r = 𝟙 _ :=
    (X.map_comp _ _).symm.trans ((congrArg X.map (congrArg Quiver.Hom.op e)).trans (X.map_id _))
  have hd : IsWeakEquivalence d := isWeakEquivalence_map_of_zero hN (i := i)
    (x := (directionFunctor i k).obj ⦋0⦌) (y := (directionFunctor i (zeroAbove i k)).obj ⦋0⦌) _
    (directionFunctor_obj_self _) (directionFunctor_obj_self _) fun l hl ↦ by
      by_cases h : l = i
      · exact ⟨_, dif_pos h⟩
      · have hz : zeroAbove i k l = k l := if_neg (not_lt.2 hl)
        refine ⟨(directionFunctor_obj_of_ne h _).trans
          (hz.symm.trans (directionFunctor_obj_of_ne h _).symm), ?_⟩
        change dite _ _ _ = _
        rw [dif_neg h, toZeroAbove, dif_neg (not_lt.2 hl)]
        exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)
  have hK : ∀ m, SSet.KanComplex (X.obj m) := fun m ↦ hX.kanComplex_obj m
  let Q := Limits.Pi.map fun _ : V ↦ d
  let R := Limits.Pi.map fun _ : V ↦ r
  let ι := (pinnedLevel i X (op k)).ι
  let P := verticesMap i X k
  have hQ : ∀ v, Q ≫ Pi.π _ v = Pi.π _ v ≫ d := Limits.Pi.map_π _
  have hR : ∀ v, R ≫ Pi.π _ v = Pi.π _ v ≫ r := Limits.Pi.map_π _
  have hP : ∀ v, P ≫ Pi.π _ v = X.map (directionVertex i k v).op := Pi.lift_π _
  let c : (pinnedLevel i X (op k) : SSet.{u}) ⟶ _ := ι ≫ P ≫ R
  have w : ι ≫ P = c ≫ Q := Pi.hom_ext _ _ fun v ↦ by
    have hc : c ≫ Pi.π _ v = ι ≫ X.map (directionVertex i k v).op ≫ r :=
      (Category.assoc _ _ _).trans (congrArg (ι ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (P ≫ ·) (hR v)).trans ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ r) (hP v))))))
    refine (Category.assoc _ _ _).trans ((congrArg (ι ≫ ·) (hP v)).trans (Eq.trans ?_
      ((congrArg (· ≫ d) hc).symm.trans ((Category.assoc _ _ _).trans
        ((congrArg (c ≫ ·) (hQ v)).symm.trans (Category.assoc _ _ _).symm)))))
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    obtain ⟨y, hy⟩ := (mem_pinnedLevel_iff i X x.1).1 x.2 v
    change (X.map (directionVertex i k v).op).app l x.1 =
      d.app l (r.app l ((X.map (directionVertex i k v).op).app l x.1))
    rw [← hy]
    exact congrArg (d.app l) (ConcreteCategory.congr_hom (NatTrans.congr_app hr l) y :
      r.app l (d.app l y) = y).symm
  have hQR : Q ≫ R = 𝟙 _ := Pi.hom_ext _ _ fun v ↦ by
    simp [Q, R, Limits.Pi.map_π, Limits.Pi.map_π_assoc, hr]
  have mem (s : PullbackCone P Q) :
      SSet.Subcomplex.range s.fst ≤ pinnedLevel i X (op k) := by
    rintro l _ ⟨x, rfl⟩
    refine (mem_pinnedLevel_iff i X _).2 fun v ↦ ⟨(s.snd ≫ Pi.π _ v).app l x, ?_⟩
    have h : (s.snd ≫ Pi.π _ v) ≫ d = s.fst ≫ X.map (directionVertex i k v).op := by
      rw [Category.assoc, ← hQ, ← hP, ← Category.assoc, ← Category.assoc, s.condition]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h l) x
  have : Mono Q := SplitMono.mono ⟨R, hQR⟩
  have sq : IsPullback ι c P Q :=
    IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
      (fun s ↦ SSet.Subcomplex.lift s.fst (mem s)) (fun s ↦ SSet.Subcomplex.lift_ι _ _)
      (fun s ↦ (cancel_mono Q).1 (by
        rw [Category.assoc, ← w, ← Category.assoc, SSet.Subcomplex.lift_ι, s.condition]))
      fun s m hm _ ↦ (cancel_mono ι).1 (hm.trans (SSet.Subcomplex.lift_ι _ _).symm))
  have : Fibration P := fibration_verticesMap i k hX
  have := kanComplex_pi fun _ : V ↦ hK (op ((directionFunctor i k).obj ⦋0⦌))
  have := kanComplex_pi fun _ : V ↦ hK (op ((directionFunctor i (zeroAbove i k)).obj ⦋0⦌))
  exact IsWeakEquivalence.of_isPullback (isWeakEquivalence_piMap _ fun _ ↦ hd) sq

end Canon.MultiSimplicialSpace
