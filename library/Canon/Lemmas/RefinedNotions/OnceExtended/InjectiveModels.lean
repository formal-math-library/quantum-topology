import Canon.Lemmas.CircleCore.CommonModels
import Canon.Lemmas.HigherCat.LoopingEmptyBoundary
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Strict models that are injective away from the unit

A strict model `f : A ⟶ R` of a symmetric monoidal functor may identify cells of `A`. Here the cells
are given marks, which the unit does not have, so that afterwards only cells of the unit are
identified.

## Main definitions

* `RefinedNotions.OnceExtended.IsUnitCell`: the cells of the unit.
* `RefinedNotions.OnceExtended.markSpace n S`: the families of marks in `S`.

## Main results

* `RefinedNotions.OnceExtended.injective_markSpace`: maps to the families of marks extend.
* `RefinedNotions.OnceExtended.exists_injective_strictModel`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite HigherCat
open AdditionalLemmas.CircleCore
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace RefinedNotions.OnceExtended

variable {n : ℕ}

/-- The cell `x` is a cell of the unit. -/
def IsUnitCell (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) {m K L}
    (x : ((A.obj m).obj K).obj L) : Prop :=
  ∃ y, ((A.map (SegalGamma.unitHom m)).app K).app L y = x

/-- The morphism `γ` of Segal's category factors through `⟨0⟩`. -/
def IsNull {m m' : SegalGamma} (γ : m ⟶ m') : Prop :=
  γ = SegalGamma.zeroHom m ≫ SegalGamma.unitHom m'

theorem IsNull.precomp {m m' m'' : SegalGamma} {γ : m' ⟶ m''} (h : IsNull γ) (δ : m ⟶ m') :
    IsNull (δ ≫ γ) := by
  rw [IsNull, h, ← Category.assoc, SegalGamma.hom_to_zero_ext (δ ≫ _) (SegalGamma.zeroHom m)]

theorem IsNull.postcomp {m m' m'' : SegalGamma} {γ : m ⟶ m'} (h : IsNull γ) (δ : m' ⟶ m'') :
    IsNull (γ ≫ δ) := by
  rw [IsNull, h, Category.assoc, SegalGamma.hom_zero_ext (_ ≫ δ) (SegalGamma.unitHom m'')]

/-- The indices of the cells of a functor from Segal's category: labels, a multi-index and a
dimension. -/
abbrev CellIndex (n : ℕ) : Type := SegalGamma × (Fin n → SimplexCategory)ᵒᵖ × SimplexCategoryᵒᵖ

/-- The families of marks in `S` on all images of a cell, with no mark on the cells of the unit. -/
def marks (n : ℕ) (S : Type u) : CellIndex n ⥤ Type u where
  obj c := {z : ∀ c', (c ⟶ c') → Option S // ∀ c' φ, IsNull φ.1 → z c' φ = none}
  map φ := ↾fun z => ⟨fun c' ψ => z.1 c' (φ ≫ ψ), fun c' _ h => z.2 c' _ (h.precomp φ.1)⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (funext fun c' => funext fun ψ =>
    congrArg (z.1 c') (Category.id_comp ψ))
  map_comp φ φ' := ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (funext fun c' =>
    funext fun ψ => congrArg (z.1 c') (Category.assoc φ φ' ψ))

/-- The families of marks form an injective diagram of sets. -/
instance injective_marks (S : Type u) : Injective (marks n S) := ⟨fun {A B} f i _ => by
  classical
  have hi (c) : Function.Injective (i.app c) := (mono_iff_injective _).1 inferInstance
  let v (c) (y : B.obj c) : Option S :=
    if h : ∃ x, i.app c x = y then (f.app c h.choose).1 c (𝟙 c) else none
  have hv (c) (x : A.obj c) : v c (i.app c x) = (f.app c x).1 c (𝟙 c) := by
    have h : ∃ x', i.app c x' = i.app c x := ⟨x, rfl⟩
    exact (dif_pos h).trans (by rw [hi c h.choose_spec])
  refine ⟨{ app c := ↾fun y => ⟨fun c' φ => v c' (B.map φ y), fun c' φ h => ?_⟩
            naturality c c' φ := ?_ }, ?_⟩
  · by_cases h' : ∃ x, i.app c' x = B.map φ y
    · obtain ⟨x, hx⟩ := h'
      let e : c' ⟶ c' := (SegalGamma.zeroHom c'.1 ≫ SegalGamma.unitHom c'.1, 𝟙 _)
      have he : φ ≫ e = φ := Prod.ext ((h.postcomp _).trans h.symm) (Category.comp_id φ.2)
      have hx' : A.map e x = x := hi _ (by
        rw [NatTrans.naturality_apply, hx]
        exact (ConcreteCategory.congr_hom (B.map_comp φ e) y).symm.trans (by rw [he]))
      refine (congrArg (v c') hx.symm).trans ((hv c' x).trans ?_)
      rw [← hx', NatTrans.naturality_apply]
      exact (f.app c' x).2 c' _ (IsNull.postcomp rfl _)
    · exact dif_neg h'
  · refine ConcreteCategory.hom_ext (C := Type u) _ _ fun y => ?_
    refine Subtype.ext (funext fun c'' => funext fun ψ => congrArg (v c'') ?_)
    exact (ConcreteCategory.congr_hom (B.map_comp φ ψ) y).symm
  · refine NatTrans.ext (funext fun c => ConcreteCategory.hom_ext (C := Type u) _ _ fun x => ?_)
    refine Subtype.ext (funext fun c' => funext fun φ => ?_)
    refine (congrArg (v c') (NatTrans.naturality_apply i φ x).symm).trans ((hv _ _).trans ?_)
    refine (congrArg (fun z => z.1 c' (𝟙 c')) (NatTrans.naturality_apply f φ x)).trans ?_
    exact congrArg ((f.app c x).1 c') (Category.comp_id φ)⟩

/-- The families of marks as a functor from Segal's category. -/
def markSpace (n : ℕ) (S : Type u) : SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  Functor.curry.obj (marks n S) ⋙ Functor.curry

/-- Diagrams of simplicial sets are diagrams of sets with one more index. -/
def cellsEquivalence (n : ℕ) :
    (CellIndex n ⥤ Type u) ≌ (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) :=
  (prod.associativity _ _ _).symm.congrLeft.trans Functor.currying.symm

/-- **Maps to the families of marks extend** along all inclusions. -/
instance injective_markSpace (S : Type u) : Injective (Functor.uncurry.obj (markSpace n S)) := by
  refine Injective.of_iso ?_ (((cellsEquivalence n).map_injective_iff (marks n S)).2 inferInstance)
  refine NatIso.ofComponents (fun d => NatIso.ofComponents (fun L => Iso.refl _)
    fun θ => (Category.comp_id _).trans (Category.id_comp _).symm) fun {d d'} ψ => ?_
  refine NatTrans.ext (funext fun L => ?_)
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  refine Eq.trans ?_ ((marks n S).map_comp (X := (d.1, d.2, L)) (Y := (d'.1, d.2, L))
    (Z := (d'.1, d'.2, L)) (ψ.1, 𝟙 _) (𝟙 _, ψ.2, 𝟙 _))
  refine congrArg ((marks n S).map (X := (d.1, d.2, L)) (Y := (d'.1, d'.2, L)) ·) ?_
  exact Prod.ext (Category.comp_id _).symm (Prod.ext (Category.id_comp _).symm
    (Category.id_comp _).symm)

/-- The levels of the families of marks are injective simplicial sets. -/
instance injective_markSpace_level (S : Type u) (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : Injective (((markSpace n S).obj m).obj K) :=
  ⟨fun {A B} f i _ => by
    classical
    have hi (L : SimplexCategoryᵒᵖ) : Function.Injective (i.app L) :=
      (mono_iff_injective _).1 inferInstance
    let v (c' : CellIndex n) (γ : m ⟶ c'.1) (κ : K ⟶ c'.2.1) (y : B.obj c'.2.2) : Option S :=
      if h : ∃ x, i.app c'.2.2 x = y then (f.app c'.2.2 h.choose).1 c' (γ, κ, 𝟙 _) else none
    have hv (c' : CellIndex n) (γ : m ⟶ c'.1) (κ : K ⟶ c'.2.1) (x : A.obj c'.2.2) :
        v c' γ κ (i.app _ x) = (f.app c'.2.2 x).1 c' (γ, κ, 𝟙 _) := by
      have h : ∃ x', i.app c'.2.2 x' = i.app _ x := ⟨x, rfl⟩
      exact (dif_pos h).trans (by rw [hi _ h.choose_spec])
    refine ⟨{ app L := ↾fun y => ⟨fun c' φ => v c' φ.1 φ.2.1 (B.map φ.2.2 y), fun c' φ h => ?_⟩
              naturality L L' θ := ?_ }, ?_⟩
    · by_cases h' : ∃ x, i.app c'.2.2 x = B.map φ.2.2 y
      · exact (dif_pos h').trans ((f.app c'.2.2 h'.choose).2 c' _ h)
      · exact dif_neg h'
    · refine ConcreteCategory.hom_ext (C := Type u) _ _ fun y => ?_
      refine Subtype.ext (funext fun c' => funext fun φ => ?_)
      refine (congrArg (v c' φ.1 φ.2.1)
        (ConcreteCategory.congr_hom (B.map_comp θ φ.2.2) y).symm).trans ?_
      exact congrArg₂ (fun γ κ => v c' γ κ (B.map (θ ≫ φ.2.2) y)) (Category.id_comp φ.1).symm
        (Category.id_comp φ.2.1).symm
    · refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext (C := Type u) _ _ fun x => ?_)
      refine Subtype.ext (funext fun c' => funext fun φ => ?_)
      refine (congrArg (v c' φ.1 φ.2.1) (NatTrans.naturality_apply i φ.2.2 x).symm).trans
        ((hv _ _ _ _).trans ?_)
      refine (congrArg (fun z => z.1 c' (φ.1, φ.2.1, 𝟙 _))
        (NatTrans.naturality_apply f φ.2.2 x)).trans ?_
      exact congrArg ((f.app L x).1 c') (Prod.ext (Category.id_comp φ.1)
        (Prod.ext (Category.id_comp φ.2.1) (Category.comp_id φ.2.2)))⟩

/-- The cells over `⟨0⟩` have no marks. -/
theorem unique_markSpace_zero (S : Type u) (K L) :
    Nonempty (Unique ((((markSpace n S).obj (0 : ℕ)).obj K).obj L)) :=
  ⟨⟨⟨fun _ _ => none, fun _ _ _ => rfl⟩⟩, fun z => Subtype.ext (funext fun c' => funext fun φ =>
    z.2 c' φ (SegalGamma.hom_zero_ext _ _))⟩

section Marking

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- The cells of a functor from Segal's category. -/
abbrev cells : CellIndex n ⥤ Type u :=
  (cellsEquivalence n).inverse.obj (Functor.uncurry.obj A)

/-- The maps between the cells change labels, multi-index and dimension. -/
theorem cells_map {m m' : SegalGamma} (γ : m ⟶ m') {K K'} (κ : K ⟶ K') {L L'} (θ : L ⟶ L')
    {f : ((A.obj m).obj K).obj L ⟶ ((A.obj m').obj K').obj L'}
    (h : ((A.map γ).app K).app L ≫ ((A.obj m').map κ).app L ≫ ((A.obj m').obj K').map θ = f) :
    (cells A).map (X := (m, K, L)) (Y := (m', K', L')) (γ, κ, θ) = f :=
  (Category.assoc _ _ _).trans h

open Classical in
/-- A cell is its own mark, except that cells of the unit have none. -/
def mark {c} (x : (cells A).obj c) : Option (Σ c, (cells A).obj c) :=
  if IsUnitCell (m := c.1) (K := c.2.1) (L := c.2.2) A x then none else some ⟨c, x⟩

theorem isUnitCell_map {c c' : CellIndex n} (φ : c ⟶ c') (h : IsNull φ.1)
    (x : (cells A).obj c) :
    IsUnitCell (m := c'.1) (K := c'.2.1) (L := c'.2.2) A ((cells A).map φ x) := by
  let ψ : c ⟶ ((0 : ℕ), c'.2) := (SegalGamma.zeroHom _, φ.2)
  let u : @Quiver.Hom (CellIndex n) _ ((0 : ℕ), c'.2) c' := (SegalGamma.unitHom _, 𝟙 _)
  have h' : φ = ψ ≫ u := Prod.ext h (Category.comp_id φ.2).symm
  have h₁ : (cells A).map u = ((A.map (SegalGamma.unitHom c'.1)).app c'.2.1).app c'.2.2 :=
    cells_map A _ (𝟙 c'.2.1) (𝟙 c'.2.2) (by simp)
  refine ⟨(cells A).map ψ x, ?_⟩
  rw [h', (cells A).map_comp, h₁]
  rfl

/-- The marks of all images of a cell. -/
def marking : cells A ⟶ marks n (Σ c, (cells A).obj c) where
  app _ := ↾fun x => ⟨fun _ φ => mark A ((cells A).map φ x), fun _ φ h =>
    if_pos (isUnitCell_map A φ h x)⟩
  naturality _ _ φ := ConcreteCategory.hom_ext (C := Type u) _ _ fun x =>
    Subtype.ext (funext fun _ => funext fun ψ =>
      congrArg (mark A) (ConcreteCategory.congr_hom ((cells A).map_comp φ ψ) x).symm)

/-- The marks of all images of a cell, as a map of functors from Segal's category. -/
def toMarkSpace : A ⟶ markSpace n (Σ c, (cells A).obj c) where
  app m :=
    { app K :=
        { app L := (marking A).app (m, K, L)
          naturality L L' θ := (congrArg (· ≫ (marking A).app (m, K, L'))
            (cells_map A (𝟙 m) (𝟙 K) θ (by simp))).symm.trans ((marking A).naturality _) }
      naturality K K' κ := NatTrans.ext (funext fun L =>
        (congrArg (· ≫ (marking A).app (m, K', L))
          (cells_map A (𝟙 m) κ (𝟙 L) (by simp))).symm.trans ((marking A).naturality _)) }
  naturality m m' γ := NatTrans.ext (funext fun K => NatTrans.ext (funext fun L =>
    (congrArg (· ≫ (marking A).app (m', K, L))
      (cells_map A γ (𝟙 K) (𝟙 L) (by simp))).symm.trans ((marking A).naturality _)))

/-- Cells with the same marks are equal, or cells of the unit. -/
theorem eq_or_isUnitCell {m K L} {x y : ((A.obj m).obj K).obj L}
    (h : (((toMarkSpace A).app m).app K).app L x = (((toMarkSpace A).app m).app K).app L y) :
    x = y ∨ IsUnitCell A x ∧ IsUnitCell A y := by
  have h' : mark A (c := (m, K, L)) x = mark A (c := (m, K, L)) y := by
    have h₁ (x : (cells A).obj (m, K, L)) : (cells A).map (𝟙 _) x = x :=
      ConcreteCategory.congr_hom ((cells A).map_id _) x
    have h₂ := congrArg (fun z => z.1 (m, K, L) (𝟙 _)) h
    exact (congrArg (mark A) (h₁ x)).symm.trans (h₂.trans (congrArg (mark A) (h₁ y)))
  unfold mark at h'
  split_ifs at h' with hx hy hy
  · exact .inr ⟨hx, hy⟩
  · exact .inl (eq_of_heq (Sigma.mk.inj (Option.some.inj h')).2)

end Marking

section Models

variable {A D R : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The cells without marks on any image. -/
def noMarks (S : Type u) : D ⟶ markSpace n S where
  app _ := { app _ := { app _ := ↾fun _ => ⟨fun _ _ => none, fun _ _ _ => rfl⟩ } }

/-- With marks added, an injectively fibrant functor is injectively fibrant. -/
theorem isInjectivelyFibrant_tensor_markSpace (S : Type u)
    (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) :
    IsInjectivelyFibrant (Functor.uncurry.obj (R ⊗ markSpace n S)) := by
  have h : IsInjectivelyFibrant (Functor.uncurry.obj R ⊗ Functor.uncurry.obj (markSpace n S)) := by
    intro A B i _ hi f
    obtain ⟨g, hg⟩ := hR i hi (f ≫ fst _ _)
    refine ⟨lift g (Injective.factorThru (f ≫ snd _ _) i), ?_⟩
    ext1 <;> simp [hg]
  let e : Functor.uncurry.obj (R ⊗ markSpace n S) ≅
      Functor.uncurry.obj R ⊗ Functor.uncurry.obj (markSpace n S) :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Eq.trans rfl (Category.id_comp _).symm)
  exact HigherFusion.isInjectivelyFibrant_of_retract h e.hom_inv_id

/-- Forgetting the marks is a weak equivalence. -/
theorem isWeakEquivalence_fst_markSpace (S : Type u) (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((fst R (markSpace n S)).app m).app K) := by
  refine isWeakEquivalence_of_rlp_monomorphisms fun B B' i hi => ⟨fun {u v} sq => ?_⟩
  have : Mono i := hi
  let g := Injective.factorThru (J := ((markSpace n S).obj m).obj K) (u ≫ snd _ _) i
  refine ⟨⟨⟨lift v g, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_, lift_fst _ _⟩⟩⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (lift_fst _ _)).trans sq.w.symm)
  · exact (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (lift_snd _ _)).trans
      (Injective.comp_factorThru _ _))

/-- **A strict model can be made injective away from the unit**: over every strict model there is
one that identifies no cells but those of the unit. -/
theorem exists_injective_strictModel {T : (symmMonoidalFun A D).Obj} {j : D ⟶ R} {f : A ⟶ R}
    (h : IsStrictModel T j f) :
    ∃ (R' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (j' : D ⟶ R') (f' : A ⟶ R') (p : R' ⟶ R),
      IsStrictModel T j' f' ∧ j' ≫ p = j ∧ f' ≫ p = f ∧
        ∀ {m K L} (x y : ((A.obj m).obj K).obj L),
          ((f'.app m).app K).app L x = ((f'.app m).app K).app L y →
            x = y ∨ IsUnitCell A x ∧ IsUnitCell A y := by
  let S := Σ c, (cells A).obj c
  refine ⟨R ⊗ markSpace n S, lift j (noMarks S), lift f (toMarkSpace A), fst _ _,
    h.of_comp (isInjectivelyFibrant_tensor_markSpace S h.fibrant) (fun K L => ?_)
      (isWeakEquivalence_fst_markSpace S) (lift_fst _ _) (lift_fst _ _), lift_fst _ _,
    lift_fst _ _, fun _ _ e => eq_or_isUnitCell A (congrArg Prod.snd e)⟩
  obtain ⟨a⟩ := h.point K L
  obtain ⟨b⟩ := unique_markSpace_zero (n := n) S K L
  exact ⟨⟨(a.default, b.default)⟩, fun z => Prod.ext (a.eq_default z.1) (b.eq_default z.2)⟩

end Models

end RefinedNotions.OnceExtended

end
