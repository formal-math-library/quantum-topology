import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Assembly
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InvertibleHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Objects

/-!
# Lifting diagrams of sets to classifications

A map out of a diagram of sets to a diagram over finite pointed sets lifts to the classification in
a direction as soon as, in the diagram of sets, vertices in that direction are degenerate from the
multi-index vanishing above it: an element is then a simplex in that direction with objects as
vertices. The elements of any diagram of sets with this property in given directions form a
subdiagram, which contains all elements with the restrictions to vertices so obtained.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon

/-- The map out of a discrete simplicial set given by vertices. -/
def ofVertices {T : Type u} {X : SSet.{u}} (g : T → X _⦋0⦌) : discreteSSet T ⟶ X where
  app l := ↾fun t ↦ X.map (SimplexCategory.const l.unop ⦋0⦌ 0).op (g t)
  naturality l l' h := by
    ext t
    change X.map (SimplexCategory.const l'.unop ⦋0⦌ 0).op (g t) =
      X.map h (X.map (SimplexCategory.const l.unop ⦋0⦌ 0).op (g t))
    rw [← Functor.map_comp_apply]
    rfl

theorem ofVertices_app_zero {T : Type u} {X : SSet.{u}} (g : T → X _⦋0⦌) (t : T) :
    (ofVertices g).app (op ⦋0⦌) t = g t := by
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (g t) = g t
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
  exact ConcreteCategory.congr_hom (X.map_id (op ⦋0⦌)) _

/-- Maps out of a discrete simplicial set are known on vertices. -/
theorem hom_ext_of_discreteSSet {T : Type u} {X : SSet.{u}} {φ ψ : discreteSSet T ⟶ X}
    (h : ∀ t, φ.app (op ⦋0⦌) t = ψ.app (op ⦋0⦌) t) : φ = ψ := by
  refine SSet.hom_ext fun l ↦ ?_
  ext t
  exact ((NatTrans.naturality_apply φ (SimplexCategory.const l.unop ⦋0⦌ 0).op t).trans
    (congrArg _ (h t))).trans
      (NatTrans.naturality_apply ψ (SimplexCategory.const l.unop ⦋0⦌ 0).op t).symm

theorem ihom_map_app_ihomVertex {P S S' : SSet.{u}} (F : S ⟶ S') (w : P ⟶ S) :
    ((ihom P).map F).app (op ⦋0⦌) (ihomVertex w) = ihomVertex (w ≫ F) := by
  rw [ihomVertex, ← SSet.yonedaEquiv_comp, ← MonoidalClosed.curry_natural_right, Category.assoc]
  rfl

namespace GammaSpace

open MultiSimplicialSpace

variable {n : ℕ} (i : Fin n)

/-- The vertices in a direction of a diagram of sets are degenerate from the multi-index vanishing
above it. -/
def HasConstantObjects (T : SegalGamma × (MultiSimplex n)ᵒᵖ ⥤ Type u) : Prop :=
  ∀ (γ : SegalGamma) {k k' : MultiSimplex n} (φ : k' ⟶ k), k' i = ⦋0⦌ →
    ∀ x : T.obj (γ, op k), T.map (X := (γ, op k)) (Y := (γ, op k')) (𝟙 γ, φ.op) x ∈
      Set.range (T.map (X := (γ, op (zeroAbove i k'))) (Y := (γ, op k'))
        (𝟙 γ, (toZeroAbove i k').op))

variable {i} {T : SegalGamma × (MultiSimplex n)ᵒᵖ ⥤ Type u} {A : GammaSpace.{u} n}
  (f : T ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ A)

/-- A multi-index, with its own value in a coordinate put back there. -/
def directionSelf (i : Fin n) (k : MultiSimplex n) : (directionFunctor i k).obj (k i) ⟶ k :=
  fun j ↦ if h : j = i then eqToHom (by subst h; exact directionFunctor_obj_self _)
    else eqToHom (directionFunctor_obj_of_ne h _)

/-- The simplex in a direction of an element. -/
def directionSimplex (γ : SegalGamma) (k : MultiSimplex n) (x : T.obj (γ, op k)) :
    SSet.stdSimplex.{u}.obj (k i) ⟶ (directionVertices i (A.level γ.card)).obj (op k) :=
  (SSet.yonedaEquiv (X := (directionVertices i (A.level γ.card)).obj (op k)) (n := k i)).symm
    (((A.level γ.card).map (directionSelf i k).op).app (op ⦋0⦌) ((f.app (γ, op k)).app (op ⦋0⦌) x))

theorem natural_app {γ γ' : SegalGamma} (g : γ ⟶ γ') {k k' : MultiSimplex n} (u : k' ⟶ k)
    (x : T.obj (γ, op k)) :
    (A.map (X := (γ, op k)) (Y := (γ', op k')) (g, u.op)).app (op ⦋0⦌)
        ((f.app (γ, op k)).app (op ⦋0⦌) x) =
      (f.app (γ', op k')).app (op ⦋0⦌) (T.map (X := (γ, op k)) (Y := (γ', op k')) (g, u.op) x) :=
  (ConcreteCategory.congr_hom
    (NatTrans.congr_app (f.naturality (X := (γ, op k)) (Y := (γ', op k'))
        (g, u.op)) (op ⦋0⦌)) x).symm

theorem directionSimplex_mem (hT : HasConstantObjects i T) (γ : SegalGamma) (k : MultiSimplex n)
    (x : T.obj (γ, op k)) :
    ihomVertex (directionSimplex f γ k x) ∈
      (pinnedMaps (directionObjects i (A.level γ.card) (op k))
        (SSet.stdSimplex.obj (k i))).obj (op ⦋0⦌) := by
  refine (mem_pinnedMaps_iff _ _ _).2 fun p ↦ ?_
  rw [evalVertex_ihomVertex]
  obtain ⟨v, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective p
  let k' := (directionFunctor i k).obj ⦋0⦌
  let φ : k' ⟶ k := (directionFunctor i k).map v ≫ directionSelf i k
  obtain ⟨y, hy⟩ := hT γ φ (directionFunctor_obj_self _) x
  have e : (directionFunctor i (zeroAbove i k)).obj ⦋0⦌ = zeroAbove i k' := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj
      simp [k', zeroAbove]
    · by_cases h : i < j <;> simp [k', zeroAbove, h, hj]
  have he : toZeroAbove i k' =
      ((directionFunctors i).map (toZeroAbove i k)).app ⦋0⦌ ≫ eqToHom e := funext fun j ↦ by
    by_cases h : i < j
    · have : Subsingleton (k' j ⟶ zeroAbove i k' j) := by
        rw [show zeroAbove i k' j = ⦋0⦌ from if_pos h]
        infer_instance
      exact Subsingleton.elim _ _
    · change _ = dite _ _ _ ≫ eqToHom e j
      rw [Functor.eqToHom_proj, toZeroAbove, dif_neg h]
      split <;> simp [toZeroAbove, h]
      exact ((eqToHom_trans_assoc (C := SimplexCategory) _ _ _).trans (eqToHom_trans _ _)).symm
  refine ⟨(f.app (γ, op ((directionFunctor i (zeroAbove i k)).obj ⦋0⦌))).app (op ⦋0⦌)
    (T.map (X := (γ, op (zeroAbove i k'))) (Y := (γ, op _)) (𝟙 γ, (eqToHom e).op) y),
    fun g ↦ ?_, ?_⟩
  · obtain rfl : g = SimplexCategory.σ 0 := Subsingleton.elim _ _
    exact SSet.isEquivalenceEdge_σ _
  · refine (natural_app f (𝟙 γ) _ _).trans ?_
    refine Eq.trans ?_ (congrArg ((A.level γ.card).map ((directionFunctor i k).map
        v).op |>.app (op ⦋0⦌))
      (natural_app f (𝟙 γ) (directionSelf i k) x)).symm
    refine Eq.trans ?_ (natural_app f (𝟙 γ) _ _).symm
    refine congrArg _ ?_
    refine (Functor.map_comp_apply T _ _ y).symm.trans (Eq.trans ?_ (hy.trans ?_))
    · exact congrArg (fun u : k' ⟶ zeroAbove i k' ↦
        T.map (X := (γ, op (zeroAbove i k'))) (Y := (γ, op k')) (𝟙 γ, u.op) y)
          (show _ = toZeroAbove i k' from he.symm)
    · exact (Functor.map_comp_apply T (X := (γ, op k)) (Y := (γ, op _)) (Z := (γ, op k'))
        (𝟙 γ, (directionSelf i k).op) (𝟙 γ, ((directionFunctor i k).map v).op) x)

/-- A map out of a diagram of sets with constant objects in a direction, lifted to the
classification in that direction. -/
noncomputable def discreteLift (hT : HasConstantObjects i T) :
    T ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ GammaSpace.classify i A where
  app p := ofVertices fun x ↦
    ⟨ihomVertex (directionSimplex f p.1 p.2.unop x), directionSimplex_mem f hT p.1 p.2.unop x⟩
  naturality := by
    rintro ⟨γ, ⟨k⟩⟩ ⟨γ', ⟨k'⟩⟩ u
    refine hom_ext_of_discreteSSet fun x ↦ ?_
    refine Eq.trans (ofVertices_app_zero (X := (classify i A).obj (γ', op k')) _ _) ?_
    refine Eq.trans ?_ (congrArg ((classify i A).map u |>.app (op ⦋0⦌))
        (ofVertices_app_zero _ x)).symm
    refine Subtype.ext ?_
    let F := (directionVerticesMap i (A.levels.map u.1)).app (op k)
    let G := (directionVertices i (A.level γ'.card)).map u.2
    refine Eq.trans ?_ (congrArg (fun z ↦ ((MonoidalClosed.pre
        (SSet.stdSimplex.map (u.2.unop i))).app _).app _
      (((ihom (SSet.stdSimplex.obj (k i))).map G).app _ z))
      (ihom_map_app_ihomVertex F (directionSimplex f γ k x))).symm
    refine Eq.trans ?_ (congrArg (((MonoidalClosed.pre (SSet.stdSimplex.map
        (u.2.unop i))).app _).app _)
      (ihom_map_app_ihomVertex G _)).symm
    refine Eq.trans ?_ (pre_app_ihomVertex _ _).symm
    refine congrArg ihomVertex (SSet.yonedaEquiv.injective ?_)
    let θ : k' i ⟶ k i := u.2.unop i
    let S := (directionVertices i (A.level γ.card)).obj (op k)
    let s₀ : S.obj (op (k i)) := ((A.level γ.card).map (directionSelf i k).op).app (op ⦋0⦌)
      ((f.app (γ, op k)).app (op ⦋0⦌) x)
    have e : SSet.stdSimplex.map θ ≫ (directionSimplex f γ k x ≫ F) ≫ G =
        SSet.yonedaEquiv.symm (G.app _ (F.app _ (S.map θ.op s₀))) := by
      refine Eq.trans ?_
        ((congrArg (· ≫ G) (SSet.yonedaEquiv_symm_comp (S.map θ.op s₀) F)).trans
          (SSet.yonedaEquiv_symm_comp _ G))
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ G) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ F) (SSet.yonedaEquiv_symm_naturality_left (X := S) θ s₀))))
    refine Eq.trans (SSet.yonedaEquiv.apply_symm_apply _) (Eq.trans ?_
      (((congrArg SSet.yonedaEquiv e).trans (SSet.yonedaEquiv.apply_symm_apply _)).symm))
    let w : (directionFunctor i k').obj (k' i) ⟶ (directionFunctor i k).obj (k' i) :=
      ((directionFunctors i).map u.2.unop).app (k' i)
    let v : (directionFunctor i k).obj (k' i) ⟶ (directionFunctor i k).obj (k i) :=
      (directionFunctor i k).map θ
    let d := directionSelf i k
    have hw : directionSelf i k' ≫ u.2.unop = w ≫ v ≫ d := funext fun j ↦ by
      change directionSelf i k' j ≫ u.2.unop j =
        dite _ _ _ ≫ (directionFunctor i k).map θ j ≫ directionSelf i k j
      by_cases hj : j = i
      · subst hj
        rw [directionFunctor_map_self, dif_pos rfl]
        simp [θ, directionSelf]
      · rw [directionFunctor_map_of_ne hj, dif_neg hj]
        simp [directionSelf, hj]
    refine Eq.trans (natural_app f (𝟙 γ') (directionSelf i k') _) (Eq.trans ?_ (congrArg
      (fun z ↦ G.app _ (F.app _ (S.map θ.op z))) (natural_app f (𝟙 γ) d x)).symm)
    refine Eq.trans ?_ (congrArg (fun z ↦ G.app _ (F.app _ z))
      (natural_app f (𝟙 γ) v _)).symm
    refine Eq.trans ?_ (congrArg (fun z ↦ G.app _ z) (natural_app f u.1 (𝟙 _) _)).symm
    refine Eq.trans ?_ (natural_app f (𝟙 γ') w _).symm
    refine congrArg _ ?_
    refine (Functor.map_comp_apply T u (Y := (γ', op k')) (Z := (γ', op _))
      (𝟙 γ', (directionSelf i k').op) x).symm.trans ?_
    erw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
    refine congrArg (fun q ↦ T.map q x) (Prod.ext ?_ (Quiver.Hom.unop_inj ?_))
    · exact (Category.comp_id u.1).trans (((Category.id_comp _).trans
        ((Category.id_comp _).trans (Category.comp_id u.1))).symm)
    · exact hw.trans (by
        change w ≫ v ≫ d = ((w ≫ 𝟙 _) ≫ v) ≫ d
        rw [Category.comp_id, Category.assoc])

/-- The simplex of an object in a direction is the constant one at it. -/
theorem directionSimplex_object (f : T ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ A) (γ : SegalGamma)
    (x : T.obj (γ, op (MultiSimplex.zero n))) :
    directionSimplex f γ (MultiSimplex.zero n) x =
      SSet.const (objectVertex i (X := A.level γ.card)
        ((f.app (γ, op (MultiSimplex.zero n))).app (op ⦋0⦌) x) (op (MultiSimplex.zero n))) := by
  refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv.apply_symm_apply _).trans ?_)
  refine Eq.trans ?_ ((congrArg (fun g : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦
    ((directionVertices i (A.level γ.card)).obj (op (MultiSimplex.zero n))).map g.op
      (objectVertex i (X := A.level γ.card)
        ((f.app (γ, op (MultiSimplex.zero n))).app (op ⦋0⦌) x) (op (MultiSimplex.zero n))))
    (Subsingleton.elim _ (𝟙 _))).trans (Functor.map_id_apply _ _ _)).symm
  exact congrArg (fun g : (directionFunctor i (MultiSimplex.zero n)).obj ⦋0⦌ ⟶
      MultiSimplex.zero n ↦ ((A.level γ.card).map g.op).app (op ⦋0⦌)
        ((f.app (γ, op (MultiSimplex.zero n))).app (op ⦋0⦌) x))
    (funext fun j ↦ Subsingleton.elim _ _)

/-- On objects a lift is the object of the classification. -/
theorem discreteLift_object (f : T ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ A)
    (hT : HasConstantObjects i T) (γ : SegalGamma)
    [∀ k, SSet.Quasicategory ((directionVertices i (A.level γ.card)).obj k)]
    (x : T.obj (γ, op (MultiSimplex.zero n))) :
    ((discreteLift f hT).app (γ, op (MultiSimplex.zero n))).app (op ⦋0⦌) x =
      classifyObject i (X := A.level γ.card)
        ((f.app (γ, op (MultiSimplex.zero n))).app (op ⦋0⦌) x) :=
  (ofVertices_app_zero (X := (GammaSpace.classify i A).obj (γ, op (MultiSimplex.zero n))) _ x).trans
    (Subtype.ext (congrArg ihomVertex (directionSimplex_object f γ x)))

section ConstantPart

variable (T : SegalGamma × (MultiSimplex n)ᵒᵖ ⥤ Type u)

/-- The restrictions of an element to the vertices in a direction are degenerate from the
multi-index vanishing above it. -/
def IsConstantAlong (i : Fin n) {γ : SegalGamma} {k : MultiSimplex n} (x : T.obj (γ, op k)) :
    Prop :=
  ∀ ⦃k' : MultiSimplex n⦄ (φ : k' ⟶ k), k' i = ⦋0⦌ →
    T.map (X := (γ, op k)) (Y := (γ, op k')) (𝟙 γ, φ.op) x ∈
      Set.range (T.map (X := (γ, op (zeroAbove i k'))) (Y := (γ, op k'))
        (𝟙 γ, (toZeroAbove i k').op))

variable {T}

theorem map_map_index {γ : SegalGamma} {k k' k'' : MultiSimplex n} (φ : k' ⟶ k) (ψ : k'' ⟶ k')
    (x : T.obj (γ, op k)) :
    T.map (X := (γ, op k')) (Y := (γ, op k'')) (𝟙 γ, ψ.op)
        (T.map (X := (γ, op k)) (Y := (γ, op k')) (𝟙 γ, φ.op) x) =
      T.map (X := (γ, op k)) (Y := (γ, op k'')) (𝟙 γ, (ψ ≫ φ).op) x := by
  rw [← Functor.map_comp_apply]
  exact congrArg (fun q ↦ T.map q x) (Prod.ext (Category.id_comp _) rfl)

theorem map_map_swap {γ γ' : SegalGamma} (g : γ ⟶ γ') {k k' : MultiSimplex n} (φ : k' ⟶ k)
    (x : T.obj (γ, op k)) :
    T.map (X := (γ', op k)) (Y := (γ', op k')) (𝟙 γ', φ.op)
        (T.map (X := (γ, op k)) (Y := (γ', op k)) (g, 𝟙 (op k)) x) =
      T.map (X := (γ, op k')) (Y := (γ', op k')) (g, 𝟙 (op k'))
        (T.map (X := (γ, op k)) (Y := (γ, op k')) (𝟙 γ, φ.op) x) := by
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
  exact congrArg (fun q ↦ T.map q x) (Prod.ext ((Category.comp_id g).trans
      (Category.id_comp g).symm)
    ((Category.id_comp φ.op).trans (Category.comp_id φ.op).symm))

/-- Constancy along a direction is inherited by restrictions. -/
theorem IsConstantAlong.map {γ γ' : SegalGamma} {k k' : MultiSimplex n} {x : T.obj (γ, op k)}
    (h : IsConstantAlong T i x) (u : (γ, op k) ⟶ (γ', op k')) :
    IsConstantAlong T i (T.map u x) := by
  intro l φ hl
  obtain ⟨y, hy⟩ := h (φ ≫ u.2.unop) hl
  refine ⟨T.map (X := (γ, op (zeroAbove i l))) (Y := (γ', op (zeroAbove i l)))
    (u.1, 𝟙 (op (zeroAbove i l))) y, ?_⟩
  refine (map_map_swap u.1 _ y).trans ((congrArg _ hy).trans ?_)
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
  exact congrArg (fun q ↦ T.map q x) (Prod.ext
    ((Category.id_comp u.1).trans (Category.comp_id u.1).symm) (Category.comp_id _))

/-- An element is constant along a direction when the vertices in it are covered by restrictions
that are constant along it. -/
theorem IsConstantAlong.of_cover {γ : SegalGamma} {k : MultiSimplex n} {x : T.obj (γ, op k)}
    (h : ∀ ⦃k' : MultiSimplex n⦄ (φ : k' ⟶ k), k' i = ⦋0⦌ → ∃ (l : MultiSimplex n) (u : k' ⟶ l)
      (v : l ⟶ k), u ≫ v = φ ∧
        IsConstantAlong T i (T.map (X := (γ, op k)) (Y := (γ, op l)) (𝟙 γ, v.op) x)) :
    IsConstantAlong T i x := by
  intro k' φ hk'
  obtain ⟨l, u, v, rfl, hl⟩ := h φ hk'
  rw [← map_map_index v u]
  exact hl u hk'

/-- Elements over multi-indices vanishing above the direction are constant along it. -/
theorem isConstantAlong_of_vanishing {γ : SegalGamma} {k : MultiSimplex n} (x : T.obj (γ, op k))
    (hk : ∀ j, i < j → k j = ⦋0⦌) : IsConstantAlong T i x := by
  intro k' φ _
  have e : zeroAbove i k = k := funext fun j ↦ by
    by_cases h : i < j <;> simp [zeroAbove, h, hk j]
  have e' : toZeroAbove i k ≫ eqToHom e = 𝟙 k := funext fun j ↦ by
    change toZeroAbove i k j ≫ eqToHom e j = 𝟙 (k j)
    by_cases h : i < j
    · have : Subsingleton (k j ⟶ k j) := by
        rw [hk j h]
        infer_instance
      exact Subsingleton.elim _ _
    · rw [Functor.eqToHom_proj, toZeroAbove, dif_neg h]
      exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  refine ⟨T.map (X := (γ, op k)) (Y := (γ, op _)) (𝟙 γ, (zeroAboveMap i φ ≫ eqToHom e).op) x,
    (map_map_index _ _ x).trans (congrArg (fun q : k' ⟶ k ↦
      T.map (X := (γ, op k)) (Y := (γ, op k')) (𝟙 γ, q.op) x) ?_)⟩
  rw [← Category.assoc, ← comp_toZeroAbove, Category.assoc, e', Category.comp_id]

/-- An element is constant along a direction when two restrictions in that direction covering its
vertices are constant along it. -/
theorem IsConstantAlong.of_two {γ : SegalGamma} {k l : MultiSimplex n} {x : T.obj (γ, op k)}
    (v₁ v₂ : l ⟶ k) (hv₁ : ∀ j ≠ i, IsIso (v₁ j)) (hv₂ : ∀ j ≠ i, IsIso (v₂ j))
    (hcov : ∀ p, (∃ r, (v₁ i).toOrderHom r = p) ∨ ∃ r, (v₂ i).toOrderHom r = p)
    (h₁ : IsConstantAlong T i (T.map (X := (γ, op k)) (Y := (γ, op l)) (𝟙 γ, v₁.op) x))
    (h₂ : IsConstantAlong T i (T.map (X := (γ, op k)) (Y := (γ, op l)) (𝟙 γ, v₂.op) x)) :
    IsConstantAlong T i x := by
  refine .of_cover fun k' φ hk' ↦ ?_
  have : Subsingleton (Fin ((k' i).len + 1)) := by
    rw [hk']
    exact inferInstanceAs (Subsingleton (Fin 1))
  have aux : ∀ (v : l ⟶ k) (_ : ∀ j ≠ i, IsIso (v j)) (r : Fin ((l i).len + 1)),
      (v i).toOrderHom r = (φ i).toOrderHom 0 → ∃ u : k' ⟶ l, u ≫ v = φ := fun v hv r hr ↦ by
    refine ⟨fun j ↦ if h : j = i then by subst h; exact SimplexCategory.const _ (l j) r
      else have := hv j h; φ j ≫ inv (v j), funext fun j ↦ ?_⟩
    change dite _ _ _ ≫ v j = φ j
    by_cases h : j = i
    · subst h
      rw [dif_pos rfl]
      ext p : 3
      rw [Subsingleton.elim p 0]
      exact hr
    · have := hv j h
      rw [dif_neg h, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rcases hcov ((φ i).toOrderHom 0) with ⟨r, hr⟩ | ⟨r, hr⟩
  · obtain ⟨u, hu⟩ := aux v₁ hv₁ r hr
    exact ⟨l, u, v₁, hu, h₁⟩
  · obtain ⟨u, hu⟩ := aux v₂ hv₂ r hr
    exact ⟨l, u, v₂, hu, h₂⟩

section Cons

variable {n : ℕ} {T : SegalGamma × (MultiSimplex (n + 1))ᵒᵖ ⥤ Type u}

/-- Constancy along the first direction is checked on two maps covering the vertices. -/
theorem IsConstantAlong.of_two_cons {γ : SegalGamma} {a a' : SimplexCategory} {k : MultiSimplex n}
    {x : T.obj (γ, op ((MultiSimplex.cons n).obj (a, k)))} (θ₁ θ₂ : a' ⟶ a)
    (hcov : ∀ p, (∃ r, θ₁.toOrderHom r = p) ∨ ∃ r, θ₂.toOrderHom r = p)
    (h₁ : IsConstantAlong T 0 (T.map (Y := (γ, op ((MultiSimplex.cons n).obj (a', k))))
      (𝟙 γ, ((MultiSimplex.cons n).map (X := (a', k)) (Y := (a, k)) (θ₁, 𝟙 k)).op) x))
    (h₂ : IsConstantAlong T 0 (T.map (Y := (γ, op ((MultiSimplex.cons n).obj (a', k))))
      (𝟙 γ, ((MultiSimplex.cons n).map (X := (a', k)) (Y := (a, k)) (θ₂, 𝟙 k)).op) x)) :
    IsConstantAlong T 0 x := by
  refine .of_two _ _ (fun j hj ↦ ?_) (fun j hj ↦ ?_) ?_ h₁ h₂
  rotate_left 2
  · exact hcov
  all_goals
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj
    exact inferInstanceAs (IsIso (𝟙 (k j)))

end Cons

section ConsCons

variable {n : ℕ} {T : SegalGamma × (MultiSimplex (n + 2))ᵒᵖ ⥤ Type u}

/-- Constancy along the second direction is checked on two maps covering the vertices. -/
theorem IsConstantAlong.of_two_cons_cons {γ : SegalGamma} {a b b' : SimplexCategory}
    {k : MultiSimplex n}
    {x : T.obj (γ, op ((MultiSimplex.cons (n + 1)).obj (a, (MultiSimplex.cons n).obj (b, k))))}
    (θ₁ θ₂ : b' ⟶ b) (hcov : ∀ p, (∃ r, θ₁.toOrderHom r = p) ∨ ∃ r, θ₂.toOrderHom r = p)
    (h₁ : IsConstantAlong T 1 (T.map
      (Y := (γ, op ((MultiSimplex.cons (n + 1)).obj (a, (MultiSimplex.cons n).obj (b', k)))))
      (𝟙 γ, ((MultiSimplex.cons (n + 1)).map
        (X := (a, (MultiSimplex.cons n).obj (b', k))) (Y := (a, (MultiSimplex.cons n).obj (b, k)))
        (𝟙 a, (MultiSimplex.cons n).map (X := (b', k)) (Y := (b, k)) (θ₁, 𝟙 k))).op) x))
    (h₂ : IsConstantAlong T 1 (T.map
      (Y := (γ, op ((MultiSimplex.cons (n + 1)).obj (a, (MultiSimplex.cons n).obj (b', k)))))
      (𝟙 γ, ((MultiSimplex.cons (n + 1)).map
        (X := (a, (MultiSimplex.cons n).obj (b', k))) (Y := (a, (MultiSimplex.cons n).obj (b, k)))
        (𝟙 a, (MultiSimplex.cons n).map (X := (b', k)) (Y := (b, k)) (θ₂, 𝟙 k))).op) x)) :
    IsConstantAlong T 1 x := by
  refine .of_two _ _ (fun j hj ↦ ?_) (fun j hj ↦ ?_) ?_ h₁ h₂
  rotate_left 2
  · exact hcov
  all_goals
    cases j using Fin.cases with
    | zero => exact inferInstanceAs (IsIso (𝟙 a))
    | succ j =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hj
      | succ j => exact inferInstanceAs (IsIso (𝟙 (k j)))

end ConsCons

variable (T)

/-- The elements constant along given directions. -/
def constantPart (s : Set (Fin n)) : SegalGamma × (MultiSimplex n)ᵒᵖ ⥤ Type u where
  obj p := {x : T.obj p // ∀ i ∈ s, IsConstantAlong T i (γ := p.1) (k := p.2.unop) x}
  map u := ↾fun x ↦ ⟨T.map u x.1, fun i hi ↦ (x.2 i hi).map u⟩
  map_id p := by
    ext x
    exact Functor.map_id_apply T p x.1
  map_comp u v := by
    ext x
    exact Functor.map_comp_apply T u v x.1

/-- Along each of the given directions the elements constant along them have constant objects. -/
theorem hasConstantObjects_constantPart (s : Set (Fin n)) {i : Fin n} (hi : i ∈ s) :
    HasConstantObjects i (constantPart T s) := by
  intro γ k k' φ hk' x
  obtain ⟨y, hy⟩ := x.2 i hi φ hk'
  let σ : zeroAbove i k' ⟶ k' := fun j ↦ if h : i < j then
      eqToHom (if_pos h) ≫ SimplexCategory.const ⦋0⦌ (k' j) 0
    else eqToHom (if_neg h)
  have hσ : σ ≫ toZeroAbove i k' = 𝟙 _ := funext fun j ↦ by
    change σ j ≫ toZeroAbove i k' j = 𝟙 (zeroAbove i k' j)
    by_cases h : i < j
    · have : Subsingleton (zeroAbove i k' j ⟶ zeroAbove i k' j) := by
        rw [show zeroAbove i k' j = ⦋0⦌ from if_pos h]
        infer_instance
      exact Subsingleton.elim _ _
    · simp only [σ, toZeroAbove, dif_neg h]
      exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  have e : y = T.map (X := (γ, op k')) (Y := (γ, op _)) (𝟙 γ, σ.op)
      (T.map (X := (γ, op k)) (Y := (γ, op k')) (𝟙 γ, φ.op) x.1) := by
    rw [← hy]
    refine Eq.trans ?_ (map_map_index (toZeroAbove i k') σ y).symm
    rw [hσ]
    exact (Functor.map_id_apply T _ y).symm
  refine ⟨⟨y, fun j hj ↦ ?_⟩, Subtype.ext hy⟩
  rw [e]
  exact ((x.2 j hj).map _).map _

end ConstantPart

end GammaSpace

end Canon
