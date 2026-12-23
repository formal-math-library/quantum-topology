import Canon.Other.Proofs.HigherCategory.SimplicialSpace.MappingSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSet.BoundaryColimits
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.PreTrivial
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.InjectiveReplacement

/-!
# Injectively fibrant replacement

For a diagram of Kan complexes the cobar constructions at the indices form an injectively fibrant
diagram, and the constant families map into it by a levelwise weak equivalence. Its simplices are
families of prisms indexed by strings of composable arrows, compatible with all maps of ordinals;
such families are extended along an acyclic monomorphism by induction on the length of the
strings, the prisms of degenerate strings being forced.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.InjectiveReplacement

variable {J : Type} [SmallCategory J]

variable {Y : J ⥤ SSet.{u}} {j j' : J} {C C' : SSet.{u}}

/-- The prism of a string given by a map into the cobar construction at its first vertex. -/
def prism (c : C ⟶ (obj Y).obj j) {m : ℕ} (σ : ComposableArrows J m) (a : j ⟶ σ.left) :
    C ⊗ (Δ[m] : SSet.{u}) ⟶ Y.obj σ.right where
  app l := ↾fun x ↦ ((c.app l x.1).app σ a).app l (SSet.stdSimplex.objEquiv.symm (𝟙 l.unop), x.2)
  naturality l l' f := by
    ext ⟨x, t⟩
    refine Eq.trans ?_ (NatTrans.naturality_apply ((c.app l x).app σ a) f _)
    refine (congrArg (fun y ↦ (Family.app y σ a).app l' (_, (Δ[m] : SSet.{u}).map f t))
      (NatTrans.naturality_apply c f x)).trans ?_
    refine congrArg (fun s ↦ ((c.app l x).app σ a).app l' (s, (Δ[m] : SSet.{u}).map f t)) ?_
    exact SSet.stdSimplex.objEquiv.injective
      ((Category.id_comp f.unop).trans (Category.comp_id f.unop).symm)

/-- The prisms of a map into the cobar construction are compatible with maps of ordinals. -/
theorem prism_restrict (c : C ⟶ (obj Y).obj j) {m N : ℕ} (σ : ComposableArrows J N)
    (a : j ⟶ σ.left) (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌) :
    C ◁ SSet.stdSimplex.map θ ≫ prism c σ a =
      prism c (restrict σ θ) (a ≫ firstMap σ θ) ≫ Y.map (lastMap σ θ) := by
  refine SSet.hom_ext fun l ↦ ?_
  ext ⟨x, t⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app ((c.app l x).app_restrict σ a θ) l)
    ((SSet.stdSimplex.objEquiv.symm (𝟙 l.unop), t) :
      (SSet.stdSimplex.obj l.unop).obj l × (Δ[m] : SSet.{u}).obj l)

/-- The value of a family on a string is determined by the values at the identity. -/
theorem app_eq_prism {A : J ⥤ SSet.{u}} (u : A ⟶ obj Y) {l : SimplexCategoryᵒᵖ}
    (x : (A.obj j).obj l) {m : ℕ} (σ : ComposableArrows J m) (a : j ⟶ σ.left) :
    ((u.app j).app l x).app σ a =
      SSet.yonedaEquiv.symm ((A.map a).app l x) ▷ _ ≫ prism (u.app σ.left) σ (𝟙 _) := by
  refine SSet.hom_ext fun k ↦ ?_
  ext ⟨s, t⟩
  obtain ⟨f, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
  change _ =
    (((u.app σ.left).app k ((A.obj σ.left).map f.op ((A.map a).app l x))).app σ (𝟙 _)).app k
    (SSet.stdSimplex.objEquiv.symm (𝟙 _), t)
  rw [NatTrans.naturality_apply (u.app σ.left) f.op,
    show (u.app σ.left).app l ((A.map a).app l x) = ((u.app j).app l x).mapIndex a from
      ConcreteCategory.congr_hom (NatTrans.congr_app (u.naturality a) l) x]
  change _ = (((u.app j).app l x).app σ (a ≫ 𝟙 _)).app k
    ((SSet.stdSimplex.map f).app k (SSet.stdSimplex.objEquiv.symm (𝟙 _)), t)
  rw [Category.comp_id]
  exact congrArg (fun s ↦ (((u.app j).app l x).app σ a).app k (s, t))
    (SSet.stdSimplex.objEquiv.injective (Category.id_comp f).symm)

section Extension

variable {A B : J ⥤ SSet.{u}}

/-- A choice of prisms, one for each string of a given length. -/
abbrev Choice (Y B : J ⥤ SSet.{u}) (m : ℕ) : Type u :=
  ∀ σ : ComposableArrows J m, B.obj σ.left ⊗ (Δ[m] : SSet.{u}) ⟶ Y.obj σ.right

/-- Whiskering maps of simplices composes. -/
theorem whiskerLeft_map_map {a b c : SimplexCategory} (θ : a ⟶ b) (η : b ⟶ c) {Z : SSet.{u}}
    (f : C ⊗ SSet.stdSimplex.obj c ⟶ Z) :
    C ◁ SSet.stdSimplex.map θ ≫ C ◁ SSet.stdSimplex.map η ≫ f =
      C ◁ SSet.stdSimplex.map (θ ≫ η) ≫ f := by
  rw [SSet.stdSimplex.map_comp, whiskerLeft_comp, Category.assoc]

/-- The prism given on a restriction of a string, seen on the string. -/
def restrictedPrism {m N : ℕ} (g : Choice Y B m) (σ : ComposableArrows J N)
    (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌) : B.obj σ.left ⊗ (Δ[m] : SSet.{u}) ⟶ Y.obj σ.right :=
  B.map (firstMap σ θ) ▷ _ ≫ g (restrict σ θ) ≫ Y.map (lastMap σ θ)

/-- Restricting a restriction is restricting along the composite. -/
theorem restrictedPrism_restrict {m M N : ℕ} (g : Choice Y B m) (σ : ComposableArrows J N)
    (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋M⦌) (η : (⦋M⦌ : SimplexCategory) ⟶ ⦋N⦌) :
    B.map (firstMap σ η) ▷ _ ≫ restrictedPrism g (restrict σ η) θ ≫ Y.map (lastMap σ η) =
      restrictedPrism g σ (θ ≫ η) := by
  rw [restrictedPrism, restrictedPrism, Category.assoc, Category.assoc,
    ← comp_whiskerRight_assoc, ← B.map_comp, ← Y.map_comp]
  congr 3
  · exact (σ.map_comp _ _).symm
  · exact (σ.map_comp _ _).symm

/-- A string fixed by a map of ordinals sees the same prism through it. -/
theorem restrictedPrism_comp_of_restrict_eq {m N : ℕ} (g : Choice Y B m)
    {σ : ComposableArrows J N} {e : (⦋N⦌ : SimplexCategory) ⟶ ⦋N⦌} (he : restrict σ e = σ)
    (hee : e ≫ e = e) (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌) :
    restrictedPrism g σ (θ ≫ e) = restrictedPrism g σ θ := by
  have hid : ∀ (p q : Fin (N + 1)) (h : p ≤ q), e.toOrderHom p = e.toOrderHom q →
      ∃ w : σ.obj p = σ.obj q, σ.map (homOfLE h) = eqToHom w := fun p q h hpq ↦ by
    refine ⟨(Functor.congr_obj he p).symm.trans ((congrArg σ.obj hpq).trans
      (Functor.congr_obj he q)), ?_⟩
    refine (Functor.congr_hom he.symm (homOfLE h)).trans ?_
    have : ∀ (u v : Fin (N + 1)) (huv : u = v) (h' : u ≤ v),
        σ.map (homOfLE h') = eqToHom (congrArg σ.obj huv) := fun u v huv h' ↦ by
      subst huv
      exact σ.map_id u
    refine ((congrArg (fun f ↦ eqToHom _ ≫ f ≫ eqToHom _) (this _ _ hpq _))).trans ?_
    exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)
  have hp : ∀ p, e.toOrderHom (e.toOrderHom p) = e.toOrderHom p := fun p ↦
    congrArg (fun f : (⦋N⦌ : SimplexCategory) ⟶ ⦋N⦌ ↦ f.toOrderHom p) hee
  have key : ∀ (τ : ComposableArrows J N) (hτ : τ = σ) (u : σ.left ⟶ τ.left)
      (v : τ.right ⟶ σ.right), u = eqToHom (by rw [hτ]) → v = eqToHom (by rw [hτ]) →
      B.map u ▷ _ ≫ restrictedPrism g τ θ ≫ Y.map v = restrictedPrism g σ θ := by
    rintro τ rfl u v rfl rfl
    simp
  rw [← restrictedPrism_restrict]
  exact key _ he _ _ (hid _ _ (Fin.zero_le _) (hp 0).symm).choose_spec
    (hid _ _ (Fin.le_last _) (hp _)).choose_spec

/-- The identity restricts nothing. -/
theorem restrictedPrism_id {m : ℕ} (g : Choice Y B m) (σ : ComposableArrows J m) :
    restrictedPrism g σ (𝟙 _) = g σ := by
  have hf : firstMap σ (𝟙 ⦋m⦌) = 𝟙 σ.left := σ.map_id _
  have hl : lastMap σ (𝟙 ⦋m⦌) = 𝟙 σ.right := σ.map_id _
  rw [restrictedPrism, hf, hl]
  erw [B.map_id, Y.map_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  rfl

/-- Two choices are compatible along a map of ordinals. -/
def Compatible {m N : ℕ} (g : Choice Y B m) (g' : Choice Y B N)
    (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌) : Prop :=
  ∀ σ, B.obj σ.left ◁ SSet.stdSimplex.map θ ≫ g' σ = restrictedPrism g σ θ

/-- Compatibility passes to restricted prisms. -/
theorem Compatible.whiskerLeft_restrictedPrism {m M N : ℕ} {g : Choice Y B m} {g' : Choice Y B M}
    {θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋M⦌} (h : Compatible g g' θ) (σ : ComposableArrows J N)
    (η : (⦋M⦌ : SimplexCategory) ⟶ ⦋N⦌) :
    B.obj σ.left ◁ SSet.stdSimplex.map θ ≫ restrictedPrism g' σ η =
      restrictedPrism g σ (θ ≫ η) := by
  rw [restrictedPrism, whisker_exchange_assoc, reassoc_of% h, restrictedPrism_restrict]

/-- Compatibility passes to composites. -/
theorem Compatible.comp {m M N : ℕ} {g : Choice Y B m} {g' : Choice Y B M} {g'' : Choice Y B N}
    {θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋M⦌} {η : (⦋M⦌ : SimplexCategory) ⟶ ⦋N⦌}
    (h : Compatible g g' θ) (h' : Compatible g' g'' η) : Compatible g g'' (θ ≫ η) := fun σ ↦ by
  rw [SSet.stdSimplex.map_comp, whiskerLeft_comp, Category.assoc, h',
    h.whiskerLeft_restrictedPrism]

/-- A choice is compatible with itself along an identity. -/
theorem Compatible.id {m : ℕ} (g : Choice Y B m) : Compatible g g (𝟙 _) := fun σ ↦ by
  rw [restrictedPrism_id]
  exact (congrArg (fun f ↦ B.obj σ.left ◁ f ≫ g σ) (SSet.stdSimplex.map_id _)).trans
    ((congrArg (· ≫ g σ) (whiskerLeft_id _ _)).trans (Category.id_comp _))

/-- Choices compatible with faces and degeneracies are compatible with all maps of ordinals. -/
theorem compatible_of_generators {G : ∀ m, Choice Y B m}
    (hδ : ∀ m k, Compatible (G m) (G (m + 1)) (SimplexCategory.δ k))
    (hσ : ∀ m k, Compatible (G (m + 1)) (G m) (SimplexCategory.σ k)) :
    ∀ {m N : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌), Compatible (G m) (G N) θ
  | m, N, θ => by
    by_cases hi : Function.Injective θ.toOrderHom
    · by_cases hs : Function.Surjective θ.toOrderHom
      · obtain rfl : m = N := by
          simpa using Fintype.card_of_bijective ⟨hi, hs⟩
        have := (SimplexCategory.mono_iff_injective (f := θ)).2 hi
        exact SimplexCategory.eq_id_of_mono θ ▸ Compatible.id _
      · match N, θ with
        | 0, θ => exact absurd (fun x ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩) hs
        | N + 1, θ =>
          obtain ⟨k, θ', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ hs
          exact (compatible_of_generators hδ hσ θ').comp (hδ N k)
    · match m, θ with
      | 0, θ => exact absurd (Function.injective_of_subsingleton (α := Fin 1) _) hi
      | m + 1, θ =>
        obtain ⟨k, θ', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective θ hi
        exact (hσ m k).comp (compatible_of_generators hδ hσ θ')
  termination_by m N => m + N

/-- The choice extends the prisms of a map into the cobar construction. -/
def Extends {m : ℕ} (i : A ⟶ B) (u : A ⟶ obj Y) (g : Choice Y B m) : Prop :=
  ∀ σ, i.app σ.left ▷ _ ≫ g σ = prism (u.app σ.left) σ (𝟙 _)

/-- The prisms of a map into the cobar construction form a choice compatible along every map. -/
theorem compatible_prism (u : A ⟶ obj Y) {m N : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌) :
    Compatible (fun σ ↦ prism (u.app σ.left) σ (𝟙 _)) (fun σ ↦ prism (u.app σ.left) σ (𝟙 _)) θ :=
  fun σ ↦ by
    rw [prism_restrict, Category.id_comp, restrictedPrism, ← Category.assoc]
    congr 1
    refine SSet.hom_ext fun l ↦ ?_
    ext ⟨x, t⟩
    refine Eq.trans ?_ (congrArg (fun y ↦ (Family.app y (restrict σ θ) (𝟙 _)).app l
      ((SSet.stdSimplex.objEquiv.symm (𝟙 l.unop), t) :
        (SSet.stdSimplex.obj l.unop).obj l × (Δ[m] : SSet.{u}).obj l))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (u.naturality (firstMap σ θ)) l) x)).symm
    exact (congrArg (fun a ↦ (((u.app σ.left).app l x).app _ a).app l
      ((SSet.stdSimplex.objEquiv.symm (𝟙 l.unop), t) :
        (SSet.stdSimplex.obj l.unop).obj l × (Δ[m] : SSet.{u}).obj l)) (Category.comp_id _)).symm

variable {i : A ⟶ B} {u : A ⟶ obj Y}

/-- Restricted prisms extend the restrictions of the prisms. -/
theorem whiskerRight_restrictedPrism {m N : ℕ} {g : Choice Y B m} (hg : Extends i u g)
    (σ : ComposableArrows J N) (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌) :
    i.app σ.left ▷ _ ≫ restrictedPrism g σ θ =
      restrictedPrism (fun τ ↦ prism (u.app τ.left) τ (𝟙 _)) σ θ := by
  rw [restrictedPrism, ← comp_whiskerRight_assoc, ← i.naturality, comp_whiskerRight_assoc,
    reassoc_of% hg, restrictedPrism]

/-- Collapsing the arrow after the vertex `k`. -/
def collapse {m : ℕ} (k : Fin (m + 1)) : (⦋m + 1⦌ : SimplexCategory) ⟶ ⦋m + 1⦌ :=
  SimplexCategory.σ k ≫ SimplexCategory.δ k.succ

theorem collapse_comp_self {m : ℕ} (k : Fin (m + 1)) : collapse k ≫ collapse k = collapse k := by
  simp only [collapse, Category.assoc]
  rw [SimplexCategory.δ_comp_σ_succ_assoc]

/-- Two collapses commute as seen after the second degeneracy. -/
theorem collapse_collapse_σ {m : ℕ} (k k' : Fin (m + 1)) :
    collapse k ≫ collapse k' ≫ SimplexCategory.σ k =
      collapse k' ≫ collapse k ≫ collapse k' ≫ SimplexCategory.σ k := by
  have hc : ∀ (l : Fin (m + 1)) (x : Fin (m + 2)), ((collapse l).toOrderHom x).val =
      if x.val = l.val + 1 then l.val else x.val := fun l x ↦ by
    show (l.succ.succAbove (l.predAbove x)).val = _
    rcases le_or_gt x l.castSucc with h | h
    · rw [Fin.predAbove_of_le_castSucc l x h, Fin.succAbove_of_castSucc_lt]
      · simp only [Fin.le_def, Fin.val_castSucc, Fin.coe_castPred] at h ⊢
        rw [if_neg (by omega)]
      · simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.coe_castPred, Fin.val_succ] at h ⊢
        omega
    · rw [Fin.predAbove_of_castSucc_lt l x h]
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_pred, Fin.val_succ] at h ⊢
      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_pred, Fin.val_succ] <;> omega
  have hp : ∀ y : Fin (m + 2), (k.predAbove y).val = if y.val ≤ k.val then y.val else y.val - 1 :=
    fun y ↦ by
      rcases le_or_gt y k.castSucc with h | h
      · rw [Fin.predAbove_of_le_castSucc k y h]
        simp only [Fin.le_def, Fin.val_castSucc, Fin.coe_castPred] at h ⊢
        rw [if_pos h]
      · rw [Fin.predAbove_of_castSucc_lt k y h]
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_pred] at h ⊢
        rw [if_neg (by omega)]
  have hs : ∀ y : Fin (m + 2), (SimplexCategory.σ k).toOrderHom y = k.predAbove y := fun _ ↦ rfl
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ Fin.ext ?_))
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, hs]
  by_cases hx : x.val = k'.val + 1
  · rw [hp, hp]
    simp only [hc]
    rw [if_pos hx]
    split_ifs <;> omega
  · rw [show (collapse k').toOrderHom x = x from Fin.ext ((hc k' x).trans (if_neg hx))]

/-- The prism of a degenerate string is forced, and extends those given on its faces. -/
theorem forced_extends {m : ℕ} {g : Choice Y B m} (hg : Extends i u g)
    (hg' : ∀ θ, Compatible g g θ) (τ : ComposableArrows J (m + 1)) {k : Fin (m + 1)}
    (hk : restrict τ (collapse k) = τ) :
    i.app τ.left ▷ _ ≫ B.obj τ.left ◁ SSet.stdSimplex.map (SimplexCategory.σ k) ≫
        restrictedPrism g τ (SimplexCategory.δ k.succ) = prism (u.app τ.left) τ (𝟙 _) ∧
      ∀ l, B.obj τ.left ◁ SSet.stdSimplex.δ l ≫
        B.obj τ.left ◁ SSet.stdSimplex.map (SimplexCategory.σ k) ≫
          restrictedPrism g τ (SimplexCategory.δ k.succ) =
            restrictedPrism g τ (SimplexCategory.δ l) := by
  refine ⟨?_, fun l ↦ ?_⟩
  · rw [← whisker_exchange_assoc, whiskerRight_restrictedPrism hg,
      (compatible_prism u _).whiskerLeft_restrictedPrism]
    exact (congrArg _ (Category.id_comp _).symm).trans
      ((restrictedPrism_comp_of_restrict_eq _ hk (collapse_comp_self k) (𝟙 _)).trans
        (restrictedPrism_id _ τ))
  · rw [← whiskerLeft_comp_assoc]
    refine (congrArg (fun f ↦ B.obj τ.left ◁ f ≫ _)
      (SSet.stdSimplex.map_comp (SimplexCategory.δ l) (SimplexCategory.σ k)).symm).trans ?_
    rw [(hg' _).whiskerLeft_restrictedPrism, Category.assoc]
    exact restrictedPrism_comp_of_restrict_eq _ hk (collapse_comp_self k) _

/-- The restricted prisms on the faces of a string glue on the boundary of its prism. -/
theorem exists_boundary {m : ℕ} {g : Choice Y B m} (hg' : ∀ θ, Compatible g g θ)
    (τ : ComposableArrows J (m + 1)) :
    ∃ φ : (∂Δ[m + 1] : SSet.{u}) ⟶ (ihom (B.obj τ.left)).obj (Y.obj τ.right),
      ∀ k, SSet.boundary.ι k ≫ φ =
        MonoidalClosed.curry (restrictedPrism g τ (SimplexCategory.δ k)) := by
  cases m with
  | zero => exact BoundaryColimit.exists_desc_one _
  | succ m =>
    refine BoundaryColimit.exists_desc _ fun p q hpq ↦ ?_
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
    congr 1
    let s := B.obj τ.left ◁ SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin (m + 1)))
    have : IsSplitEpi s := ⟨⟨⟨B.obj τ.left ◁ SSet.stdSimplex.map (SimplexCategory.δ 0), by
      refine (whiskerLeft_comp _ _ _).symm.trans (Eq.trans (congrArg (B.obj τ.left ◁ ·) ?_)
        (whiskerLeft_id _ _))
      exact ((SSet.stdSimplex.map_comp _ _).symm.trans (congrArg SSet.stdSimplex.map
        (SimplexCategory.δ_comp_σ_self' (Fin.castSucc_zero).symm))).trans
          (SSet.stdSimplex.map_id _)⟩⟩⟩
    rw [← cancel_epi s]
    simp only [s, ← whiskerLeft_comp_assoc]
    refine (congrArg (fun f ↦ B.obj τ.left ◁ f ≫ _) (SSet.stdSimplex.map_comp _ _).symm).trans
      (Eq.trans ?_ (congrArg (fun f ↦ B.obj τ.left ◁ f ≫ _) (SSet.stdSimplex.map_comp _ _)))
    rw [(hg' _).whiskerLeft_restrictedPrism, (hg' _).whiskerLeft_restrictedPrism]
    simp only [Category.assoc]
    congr 2
    obtain ⟨p, rfl⟩ := p.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hpq)
    obtain ⟨q, rfl⟩ := q.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hpq)
    rw [Fin.pred_succ, Fin.castPred_castSucc]
    exact (SimplexCategory.δ_comp_δ (Fin.castSucc_lt_succ_iff.1 hpq)).symm

/-- Forced prisms on degenerate strings are compatible with the degeneracies. -/
theorem compatible_σ {m : ℕ} {g : Choice Y B m} (hg' : ∀ θ, Compatible g g θ)
    {g' : Choice Y B (m + 1)}
    (hdeg : ∀ τ, (∃ k, restrict τ (collapse k) = τ) → ∃ k, restrict τ (collapse k) = τ ∧
      g' τ = B.obj τ.left ◁ SSet.stdSimplex.map (SimplexCategory.σ k) ≫
        restrictedPrism g τ (SimplexCategory.δ k.succ)) (k : Fin (m + 1)) :
    Compatible g' g (SimplexCategory.σ k) := fun ρ ↦ by
  have hδσ : SimplexCategory.δ k.succ ≫ SimplexCategory.σ k = 𝟙 _ :=
    SimplexCategory.δ_comp_σ_succ
  have hk₀ : restrict (restrict ρ (SimplexCategory.σ k)) (collapse k) =
      restrict ρ (SimplexCategory.σ k) := by
    show restrict ρ (collapse k ≫ SimplexCategory.σ k) = _
    rw [collapse, Category.assoc, hδσ, Category.comp_id]
  obtain ⟨k', hk', hv⟩ := hdeg _ ⟨k, hk₀⟩
  let φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋m⦌ :=
    SimplexCategory.δ k.succ ≫ collapse k' ≫ SimplexCategory.σ k
  have hfix : restrict ρ φ = ρ := by
    refine (congrArg (fun τ ↦ restrict τ (SimplexCategory.δ k.succ)) hk').trans ?_
    show restrict ρ (SimplexCategory.δ k.succ ≫ SimplexCategory.σ k) = ρ
    rw [hδσ]
    rfl
  have hc := collapse_collapse_σ k k'
  simp only [collapse, Category.assoc] at hc
  have hφ : φ ≫ φ = φ := by
    simp only [φ, collapse, Category.assoc]
    rw [← hc, SimplexCategory.δ_comp_σ_succ_assoc]
  have key : B.obj ρ.left ◁ SSet.stdSimplex.map φ ≫ g ρ = g ρ :=
    (hg' φ ρ).trans ((congrArg _ (Category.id_comp φ).symm).trans
      ((restrictedPrism_comp_of_restrict_eq _ hfix hφ (𝟙 _)).trans (restrictedPrism_id _ ρ)))
  conv_rhs => rw [restrictedPrism, hv, Category.assoc, ← whisker_exchange_assoc,
    restrictedPrism_restrict, ← hg' _ ρ]
  rw [← key, whiskerLeft_map_map, whiskerLeft_map_map, whiskerLeft_map_map]
  refine congrArg (fun f ↦ B.obj ρ.left ◁ SSet.stdSimplex.map f ≫ g ρ) ?_
  simp only [φ, collapse, Category.assoc]
  exact hc

/-- The prisms on the strings of one length extend to those one longer: those of degenerate
strings are forced, and the others are fillers. -/
theorem exists_next [Mono i] (hi : IsLevelwiseWeakEquivalence i)
    (hY : ∀ j, SSet.KanComplex (Y.obj j)) {m : ℕ} {g : Choice Y B m} (hg : Extends i u g)
    (hg' : ∀ θ, Compatible g g θ) :
    ∃ g' : Choice Y B (m + 1), Extends i u g' ∧ (∀ θ, Compatible g' g' θ) ∧
      (∀ k, Compatible g g' (SimplexCategory.δ k)) ∧
      ∀ k, Compatible g' g (SimplexCategory.σ k) := by
  have ext : ∀ τ : ComposableArrows J (m + 1), ∃ v : B.obj τ.left ⊗ (Δ[m + 1] : SSet.{u}) ⟶
      Y.obj τ.right, i.app τ.left ▷ _ ≫ v = prism (u.app τ.left) τ (𝟙 _) ∧
      (∀ k, B.obj τ.left ◁ SSet.stdSimplex.δ k ≫ v =
        restrictedPrism g τ (SimplexCategory.δ k)) ∧
      ((∃ k, restrict τ (collapse k) = τ) → ∃ k, restrict τ (collapse k) = τ ∧
        v = B.obj τ.left ◁ SSet.stdSimplex.map (SimplexCategory.σ k) ≫
          restrictedPrism g τ (SimplexCategory.δ k.succ)) := fun τ ↦ by
    by_cases hτ : ∃ k, restrict τ (collapse k) = τ
    · obtain ⟨k, hk⟩ := hτ
      exact ⟨_, (forced_extends hg hg' τ hk).1, (forced_extends hg hg' τ hk).2,
        fun _ ↦ ⟨k, hk, rfl⟩⟩
    · obtain ⟨φ, hφ⟩ := exists_boundary hg' τ
      have := rlp_monomorphisms_pre_app_of_isWeakEquivalence (i.app τ.left) (hi _) (hY τ.right)
        (∂Δ[m + 1] : SSet.Subcomplex (Δ[m + 1] : SSet.{u})).ι (inferInstanceAs (Mono _))
      have sq : CommSq φ (∂Δ[m + 1] : SSet.Subcomplex (Δ[m + 1] : SSet.{u})).ι
          ((MonoidalClosed.pre (i.app τ.left)).app _)
          (MonoidalClosed.curry (prism (u.app τ.left) τ (𝟙 _))) := by
        refine ⟨SSet.boundary.hom_ext fun k ↦ ?_⟩
        rw [reassoc_of% hφ, SSet.boundary.ι_ι_assoc, MonoidalClosed.curry_pre_app,
          ← MonoidalClosed.curry_natural_left, whiskerRight_restrictedPrism hg]
        exact congrArg MonoidalClosed.curry (compatible_prism u _ τ).symm
      refine ⟨MonoidalClosed.uncurry sq.lift, ?_, fun k ↦ ?_, fun h ↦ absurd h hτ⟩
      · rw [← MonoidalClosed.uncurry_pre_app, sq.fac_right, MonoidalClosed.uncurry_curry]
      · rw [← MonoidalClosed.uncurry_natural_left, ← SSet.boundary.ι_ι, Category.assoc,
          sq.fac_left, hφ, MonoidalClosed.uncurry_curry]
  choose g' hext hδ hdeg using ext
  have hσ := compatible_σ hg' hdeg
  refine ⟨g', hext, fun θ ↦ ?_, fun k τ ↦ hδ τ k, hσ⟩
  by_cases hθ : Function.Injective θ.toOrderHom
  · have := (SimplexCategory.mono_iff_injective (f := θ)).2 hθ
    exact SimplexCategory.eq_id_of_mono θ ▸ Compatible.id _
  · obtain ⟨k, θ', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective θ hθ
    obtain ⟨l, θ'', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ' fun h ↦ by
      simpa using Fintype.card_le_of_surjective _ h
    exact (hσ k).comp ((hg' θ'').comp fun τ ↦ hδ τ l)

/-- The cobar construction of a diagram of Kan complexes is injectively fibrant. -/
theorem isInjectivelyFibrant (hY : ∀ j, SSet.KanComplex (Y.obj j)) :
    IsInjectivelyFibrant (obj Y) := by
  intro A B i _ hi u
  have base : ∃ g : Choice Y B 0, Extends i u g ∧ ∀ θ, Compatible g g θ := by
    have := hY
    choose g hg using fun σ : ComposableArrows J 0 ↦
      have : Mono (i.app σ.left ▷ (Δ[0] : SSet.{u})) := ⟨fun f g w ↦
        CartesianMonoidalCategory.hom_ext _ _
          ((cancel_mono (i.app σ.left)).1 (by simpa using w =≫ fst _ _))
          (by simpa using w =≫ snd _ _)⟩
      exists_extension_of_isWeakEquivalence (Z := Y.obj σ.right)
        (i.app σ.left ▷ (Δ[0] : SSet.{u})) ((hi _).whiskerRight _) (prism (u.app σ.left) σ (𝟙 _))
    exact ⟨g, hg, fun θ ↦ SimplexCategory.isTerminalZero.hom_ext θ (𝟙 _) ▸ Compatible.id g⟩
  let G : ∀ m, {g : Choice Y B m // Extends i u g ∧ ∀ θ, Compatible g g θ} := Nat.rec
    ⟨base.choose, base.choose_spec⟩ fun m g ↦
      ⟨(exists_next hi hY g.2.1 g.2.2).choose, (exists_next hi hY g.2.1 g.2.2).choose_spec.1,
        (exists_next hi hY g.2.1 g.2.2).choose_spec.2.1⟩
  have hG : ∀ {m N : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌), Compatible (G m).1 (G N).1 θ :=
    fun {_ _} θ ↦ compatible_of_generators (G := fun m ↦ (G m).1)
      (fun m ↦ (exists_next hi hY (G m).2.1 (G m).2.2).choose_spec.2.2.1)
      (fun m ↦ (exists_next hi hY (G m).2.1 (G m).2.2).choose_spec.2.2.2) θ
  let ext : ∀ {j : J} {C : SSet.{u}}, (C ⟶ B.obj j) → Family Y j C := fun c ↦
    ⟨fun m σ a ↦ (c ≫ B.map a) ▷ _ ≫ (G m).1 σ, fun m N σ a θ ↦ by
      dsimp only
      rw [whisker_exchange_assoc, hG θ σ, restrictedPrism, B.map_comp, ← Category.assoc c,
        comp_whiskerRight (c ≫ B.map a), Category.assoc, Category.assoc]⟩
  let v : B ⟶ obj Y :=
    { app := fun j ↦
        { app := fun l ↦ ↾fun x ↦ ext (SSet.yonedaEquiv.symm x)
          naturality := fun l l' f ↦ by
            refine ConcreteCategory.hom_ext _ _ fun x ↦ Family.ext' fun m σ a ↦ ?_
            change (SSet.yonedaEquiv.symm ((B.obj j).map f x) ≫ B.map a) ▷ _ ≫ _ =
              SSet.stdSimplex.map f.unop ▷ _ ≫ (SSet.yonedaEquiv.symm x ≫ B.map a) ▷ _ ≫ _
            rw [← comp_whiskerRight_assoc, ← Category.assoc]
            exact congrArg (fun t ↦ (t ≫ B.map a) ▷ _ ≫ (G m).1 σ)
              (SSet.yonedaEquiv_symm_naturality_left f.unop x).symm }
      naturality := fun j j' b ↦ by
        refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Family.ext' fun m σ a ↦ ?_
        change (SSet.yonedaEquiv.symm ((B.map b).app l x) ≫ B.map a) ▷ _ ≫ _ =
          (SSet.yonedaEquiv.symm x ≫ B.map (b ≫ a)) ▷ _ ≫ _
        rw [B.map_comp, ← Category.assoc (SSet.yonedaEquiv.symm x)]
        congr 3
        exact (SSet.yonedaEquiv_symm_comp x (B.map b)).symm }
  refine ⟨v, ?_⟩
  refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Family.ext' fun m σ a ↦ ?_)
  change (SSet.yonedaEquiv.symm ((i.app j).app l x) ≫ B.map a) ▷ _ ≫ _ = _
  rw [app_eq_prism u x σ a, ← (G m).2.1 σ, ← comp_whiskerRight_assoc]
  refine congrArg (fun t ↦ t ▷ (Δ[m] : SSet.{u}) ≫ (G m).1 σ) (SSet.yonedaEquiv.injective ?_)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality a) l) x).symm

end Extension

section Contraction

/-- Restriction of a family to the first vertex of a string. -/
theorem Family.app_first (y : Family Y j C) {m : ℕ} (σ : ComposableArrows J m)
    (a : j ⟶ σ.left) :
    C ◁ SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0) ≫ y.app σ a =
      y.app (ComposableArrows.mk₀ σ.left) a ≫
        Y.map (σ.map (homOfLE (Fin.zero_le (Fin.last m)))) := by
  have e : restrict σ (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0) = ComposableArrows.mk₀ σ.left :=
    ComposableArrows.ext₀ rfl
  rw [y.app_restrict, y.app_congr e, Category.assoc, ← Y.map_comp]
  congr 1
  · exact congrArg (y.app _) ((Category.comp_id _).trans
      ((congrArg (a ≫ ·) (σ.map_id _)).trans (Category.comp_id a)))
  · exact congrArg Y.map (Category.id_comp _)

/-- The map of the prism on a parameter simplex to the cone on the string which collapses the
part of the parameter over the first end of the interval. -/
def coneMap {a : SimplexCategory} (t : (Δ[1] : SSet.{u}).obj (op a)) (m : ℕ) :
    SSet.stdSimplex.obj a ⊗ (Δ[m] : SSet.{u}) ⟶ Δ[m + 1] where
  app l := ↾fun x ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ if SSet.stdSimplex.asOrderHom t
        ((SSet.stdSimplex.objEquiv x.1).toOrderHom i) = 0
      then 0 else (SSet.stdSimplex.asOrderHom x.2 i).succ,
    fun i i' h ↦ by
      have ht := (SSet.stdSimplex.asOrderHom t).monotone
        ((SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone h)
      dsimp only
      split_ifs with h₁ h₂ h₂
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd (le_antisymm (ht.trans (le_of_eq h₂)) (Fin.zero_le _)) h₁
      · exact Fin.succ_le_succ_iff.2 ((SSet.stdSimplex.asOrderHom x.2).monotone h)⟩)
  naturality _ _ _ := rfl

/-- The map of cones on ordinals given by a map of ordinals. -/
def coneHom {m N : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌) :
    (⦋m + 1⦌ : SimplexCategory) ⟶ ⦋N + 1⦌ :=
  SimplexCategory.Hom.mk ⟨Fin.cases 0 fun i ↦ (θ.toOrderHom i).succ, fun p q h ↦ by
    induction p using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ p =>
      induction q using Fin.cases with
      | zero => exact absurd h (not_le.2 (Fin.succ_pos p))
      | succ q => exact Fin.succ_le_succ_iff.2 (θ.toOrderHom.monotone (Fin.succ_le_succ_iff.1 h))⟩

/-- The cone maps are compatible with maps of ordinals. -/
theorem whiskerLeft_coneMap {a : SimplexCategory} (t : (Δ[1] : SSet.{u}).obj (op a)) {m N : ℕ}
    (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌) :
    SSet.stdSimplex.obj a ◁ SSet.stdSimplex.map θ ≫ coneMap t N =
      coneMap t m ≫ SSet.stdSimplex.map (coneHom θ) := by
  refine SSet.hom_ext fun l ↦ ?_
  ext ⟨s, v⟩
  refine SSet.stdSimplex.objEquiv.injective ?_
  ext i
  refine congrArg Fin.val (?_ : (if SSet.stdSimplex.asOrderHom t
      ((SSet.stdSimplex.objEquiv s).toOrderHom i) = 0
      then 0 else (θ.toOrderHom (SSet.stdSimplex.asOrderHom v i)).succ) =
    (coneHom θ).toOrderHom (if SSet.stdSimplex.asOrderHom t
      ((SSet.stdSimplex.objEquiv s).toOrderHom i) = 0
      then 0 else (SSet.stdSimplex.asOrderHom v i).succ))
  split_ifs <;> rfl

/-- The arrows of a cone from its tip. -/
theorem precomp_map_zero_succ {m : ℕ} (σ : ComposableArrows J m) (a : j ⟶ σ.left)
    (p : Fin (m + 1)) (h : (0 : Fin (m + 2)) ≤ p.succ) :
    (σ.precomp a).map (homOfLE h) = a ≫ σ.map (homOfLE (Fin.zero_le p)) := by
  obtain ⟨p, hp⟩ := p
  obtain _ | p := p
  · exact ((congrArg (a ≫ ·) (σ.map_id _)).trans (Category.comp_id a)).symm
  · rfl

/-- Restricting a cone along the cone on a map of ordinals is forming the cone of the
restriction. -/
theorem restrict_precomp {m N : ℕ} (σ : ComposableArrows J N) (a : j ⟶ σ.left)
    (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋N⦌) :
    restrict (σ.precomp a) (coneHom θ) = (restrict σ θ).precomp (a ≫ firstMap σ θ) := by
  refine ComposableArrows.ext (fun i ↦ ?_) fun i hi ↦ ?_
  · exact Fin.cases rfl (fun _ ↦ rfl) i
  · obtain _ | i := i
    · exact (precomp_map_zero_succ σ a (θ.toOrderHom 0) (Fin.zero_le _)).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The family of cones of a family, which interpolates between it and its value at the index. -/
def cone {a : SimplexCategory} (y : Family Y j (SSet.stdSimplex.obj a))
    (t : (Δ[1] : SSet.{u}).obj (op a)) : Family Y j (SSet.stdSimplex.obj a) :=
  ⟨fun m σ b ↦ lift (fst _ _) (coneMap t m) ≫ y.app (σ.precomp b) (𝟙 j), fun m N σ b θ ↦ by
    dsimp only
    have e : SSet.stdSimplex.obj a ◁ SSet.stdSimplex.map θ ≫ lift (fst _ _) (coneMap t N) =
        lift (fst _ _) (coneMap t m) ≫
          SSet.stdSimplex.obj a ◁ SSet.stdSimplex.map (coneHom θ) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [whiskerLeft_coneMap])
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans
      (Category.assoc _ _ _))).trans ?_
    refine (congrArg (_ ≫ ·) ((y.app_restrict (σ.precomp b) (𝟙 j) (coneHom θ)).trans
      (congrArg (· ≫ _) (y.app_congr (restrict_precomp σ b θ) _)))).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg₂ (· ≫ ·) ?_ ((Y.map_comp _ _).symm.trans (congrArg Y.map ?_))))
    · refine congrArg (y.app _) ((Category.assoc _ _ _).trans ((Category.id_comp _).trans ?_))
      exact (Category.comp_id _).trans ((σ.precomp b).map_id 0)
    · exact Category.id_comp _⟩

/-- The value of a family at the index. -/
def counit (Y : J ⥤ SSet.{u}) (j : J) : (obj Y).obj j ⟶ Y.obj j where
  app l := ↾fun y ↦ (y.app (ComposableArrows.mk₀ j) (𝟙 j)).app l
    (SSet.stdSimplex.objEquiv.symm (𝟙 l.unop),
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const l.unop ⦋0⦌ 0))
  naturality l l' f := by
    ext y
    refine Eq.trans ?_ (NatTrans.naturality_apply (y.app (ComposableArrows.mk₀ j) (𝟙 j)) f _)
    refine congrArg ((y.app (ComposableArrows.mk₀ j) (𝟙 j)).app l') (Prod.ext ?_ ?_)
    · exact SSet.stdSimplex.objEquiv.injective
        ((Category.id_comp f.unop).trans (Category.comp_id f.unop).symm)
    · rfl

/-- The contraction of the cobar construction to the diagram. -/
def contraction (Y : J ⥤ SSet.{u}) (j : J) : (obj Y).obj j ⊗ Δ[1] ⟶ (obj Y).obj j where
  app l := ↾fun p ↦ cone p.1 p.2
  naturality l l' f := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ Family.ext' fun m σ b ↦ ?_
    obtain ⟨y, t⟩ := p
    change lift (fst _ _) (coneMap _ m) ≫ SSet.stdSimplex.map f.unop ▷ _ ≫ _ =
      SSet.stdSimplex.map f.unop ▷ _ ≫ lift (fst _ _) (coneMap t m) ≫ _
    refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _))
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
      CartesianMonoidalCategory.lift_snd]
    rfl

/-- The value at the index of a constant family is its constant. -/
theorem unit_counit (Y : J ⥤ SSet.{u}) (j : J) : (unit Y).app j ≫ counit Y j = 𝟙 (Y.obj j) := by
  ext l y
  change (Y.map _).app l ((SSet.yonedaEquiv.symm y).app l _) = y
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app ((congrArg Y.map
    ((Category.id_comp _).trans ((ComposableArrows.mk₀ j).map_id _))).trans (Y.map_id j)) l)
      _).trans ?_
  exact (congrArg (fun s ↦ (Y.obj j).map s y) (op_id (X := l.unop))).trans
    ((Y.obj j).map_id_apply _ y)

/-- The constant families are injective. -/
instance mono_unit (Y : J ⥤ SSet.{u}) : Mono (unit Y) :=
  have : ∀ j, IsSplitMono ((unit Y).app j) := fun j ↦ ⟨⟨⟨counit Y j, unit_counit Y j⟩⟩⟩
  NatTrans.mono_of_mono_app _

/-- At its first end the contraction is the constant family on the value at the index. -/
theorem ι₀_contraction (Y : J ⥤ SSet.{u}) (j : J) :
    SSet.ι₀ ≫ contraction Y j = counit Y j ≫ (unit Y).app j := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ Family.ext' fun m σ b ↦ ?_
  change lift (fst _ _) (coneMap _ m) ≫ Family.app y (σ.precomp b) (𝟙 j) =
    fst _ _ ≫ SSet.yonedaEquiv.symm _ ≫ Y.map (b ≫ _)
  have e : lift (fst (SSet.stdSimplex.obj l.unop) (Δ[m] : SSet.{u}))
        (coneMap ((Δ[1] : SSet.{u}).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) m) =
      lift (fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
        SSet.stdSimplex.obj l.unop ◁ SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by
      simp only [CartesianMonoidalCategory.lift_snd, Category.assoc,
        CartesianMonoidalCategory.whiskerLeft_snd, CartesianMonoidalCategory.lift_snd_assoc]
      rfl)
  refine (congrArg (· ≫ _) e).trans ?_
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Family.app_first y (σ.precomp b) (𝟙 j))).trans ?_)
  change _ ≫ Family.app y (ComposableArrows.mk₀ j) (𝟙 j) ≫
    Y.map ((σ.precomp b).map (homOfLE (Fin.zero_le (Fin.last (m + 1))))) = _
  rw [← Category.assoc, ← Category.assoc (fst _ _)]
  refine congrArg₂ (· ≫ ·) ?_
    (congrArg Y.map (precomp_map_zero_succ σ b (Fin.last m) (Fin.zero_le _)))
  refine SSet.hom_ext fun k ↦ ?_
  ext ⟨s, v⟩
  refine Eq.trans ?_ (NatTrans.naturality_apply (Family.app y (ComposableArrows.mk₀ j) (𝟙 j))
    (SSet.stdSimplex.objEquiv s).op _)
  refine congrArg ((Family.app y (ComposableArrows.mk₀ j) (𝟙 j)).app k) (Prod.ext ?_ ?_)
  · exact SSet.stdSimplex.objEquiv.injective (Category.comp_id _).symm
  · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- At its second end the contraction is the identity. -/
theorem ι₁_contraction (Y : J ⥤ SSet.{u}) (j : J) : SSet.ι₁ ≫ contraction Y j = 𝟙 _ := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ Family.ext' fun m σ b ↦ ?_
  change lift (fst _ _) (coneMap _ m) ≫ Family.app y (σ.precomp b) (𝟙 j) = Family.app y σ b
  have e : lift (fst (SSet.stdSimplex.obj l.unop) (Δ[m] : SSet.{u}))
        (coneMap ((Δ[1] : SSet.{u}).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) m) =
      SSet.stdSimplex.obj l.unop ◁ SSet.stdSimplex.δ (0 : Fin (m + 2)) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by
      simp only [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.whiskerLeft_snd]
      rfl)
  refine (congrArg (· ≫ _) e).trans 
    ((Family.app_restrict y (σ.precomp b) (𝟙 j) (SimplexCategory.δ 0)).trans ?_)
  have e₀ : restrict (σ.precomp b) (SimplexCategory.δ (0 : Fin (m + 2))) = σ :=
    ComposableArrows.ext (fun _ ↦ rfl) fun i hi ↦
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [Family.app_congr y e₀, Category.assoc, ← Y.map_comp]
  conv_rhs => rw [← Category.comp_id (Family.app y σ b), ← Y.map_id]
  congr 1
  · refine congrArg (Family.app y σ) (((congrArg (· ≫ _) (Category.id_comp _)).trans
      (Category.comp_id _)).trans ?_)
    exact (precomp_map_zero_succ σ b 0 (Fin.zero_le _)).trans
      ((congrArg (b ≫ ·) (σ.map_id _)).trans (Category.comp_id _))
  · exact congrArg Y.map ((Category.id_comp _).trans (σ.map_id _))

/-- The constant families on Kan levels form a levelwise weak equivalence. -/
theorem isLevelwiseWeakEquivalence_unit (Y : J ⥤ SSet.{u}) :
    IsLevelwiseWeakEquivalence (unit Y) := fun j ↦
  IsWeakEquivalence.of_isHomotopic (g := counit Y j) (.of_eq (unit_counit Y j))
    (.of_homotopy (contraction Y j) (ι₀_contraction Y j) (ι₁_contraction Y j))

/-- The replacement of a levelwise weak equivalence is one. -/
theorem isLevelwiseWeakEquivalence_map {Z : J ⥤ SSet.{u}} {F : Y ⟶ Z}
    (hF : IsLevelwiseWeakEquivalence F) : IsLevelwiseWeakEquivalence (map F) := fun j ↦ by
  refine (IsWeakEquivalence.comp_iff_right (isLevelwiseWeakEquivalence_unit Y j)).1 ?_
  rw [← NatTrans.comp_app, unit_map, NatTrans.comp_app]
  exact (hF j).comp (isLevelwiseWeakEquivalence_unit Z j)

/-- A map from a product of simplices to a discrete space is constant. -/
theorem app_eq_app_of_discrete {T : Type u} {a : SimplexCategory} {m : ℕ}
    (g : SSet.stdSimplex.obj a ⊗ (Δ[m] : SSet.{u}) ⟶ discreteSSet T) {l : SimplexCategoryᵒᵖ}
    (x y : (SSet.stdSimplex.obj a ⊗ (Δ[m] : SSet.{u})).obj l) : g.app l x = g.app l y := by
  let o : (SSet.stdSimplex.obj a ⊗ (Δ[m] : SSet.{u})) _⦋0⦌ :=
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ a 0),
      SSet.stdSimplex.obj₀Equiv.symm 0)
  have key : ∀ z, g.app (op ⦋0⦌) z = g.app (op ⦋0⦌) o := fun z ↦ by
    let e : (SSet.stdSimplex.obj a ⊗ (Δ[m] : SSet.{u})) _⦋1⦌ :=
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe (0 : Fin (a.len + 1))
          ((SSet.stdSimplex.objEquiv z.1).toOrderHom 0) (Fin.zero_le _)),
        SSet.stdSimplex.edge m 0 (SSet.stdSimplex.obj₀Equiv z.2) (Fin.zero_le _))
    have h : ∀ d : Fin 2, g.app (op ⦋0⦌) ((SSet.stdSimplex.obj a ⊗ (Δ[m] : SSet.{u})).δ d e) =
        g.app (op ⦋1⦌) e := fun d ↦ NatTrans.naturality_apply g (SimplexCategory.δ d).op e
    refine ((congrArg (g.app _) (Prod.ext ?_ ?_)).trans ((h 0).trans (h 1).symm)).trans
      (congrArg (g.app _) (Prod.ext ?_ ?_))
    all_goals
      refine SSet.stdSimplex.objEquiv.injective ?_
      ext i
      fin_cases i
      rfl
  exact ((NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ l.unop 0).op x).symm.trans
    ((key _).trans (key _).symm)).trans
      (NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ l.unop 0).op y)

/-- The constant families in a diagram of discrete spaces are all the families. -/
theorem isIso_unit_of_discrete (Y : J ⥤ SSet.{u}) (hY : ∀ j, ∃ T : Type u, Y.obj
    j = discreteSSet T) :
    IsIso (unit Y) := by
  have : ∀ j, IsIso ((unit Y).app j) := fun j ↦ by
    refine ⟨counit Y j, unit_counit Y j, ?_⟩
    rw [← ι₀_contraction, ← ι₁_contraction]
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ Family.ext' fun m σ b ↦ ?_
    refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    change ((Family.app y (σ.precomp b) (𝟙 j))).app k _ = (Family.app y (σ.precomp b) (𝟙 j)).app k _
    obtain ⟨T, hT⟩ := hY (σ.precomp b).right
    revert y
    exact fun y ↦ by
      generalize Family.app y (σ.precomp b) (𝟙 j) = g
      revert g
      rw [hT]
      exact fun g ↦ app_eq_app_of_discrete g _ _
  exact NatIso.isIso_of_isIso_app _

/-- Over an index category with one arrow between any two indices, all isomorphic, the cobar
construction adds nothing. -/
theorem isIso_unit_of_unique (Y : J ⥤ SSet.{u}) [Subsingleton J] [∀ p q : J, Subsingleton (p ⟶ q)] :
    IsIso (unit Y) := by
  have : ∀ j, IsIso ((unit Y).app j) := fun j ↦ by
    refine ⟨counit Y j, unit_counit Y j, ?_⟩
    rw [← ι₀_contraction, ← ι₁_contraction]
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ Family.ext' fun m σ b ↦ ?_
    let τ := σ.precomp b
    have e : restrict (ComposableArrows.mk₀ j) (SimplexCategory.const ⦋m + 1⦌ ⦋0⦌ 0) = τ :=
      CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _)
        fun _ _ _ ↦ Subsingleton.elim _ _
    have key : ∀ (τ' : ComposableArrows J (m + 1)) (a : j ⟶ τ'.left) (r : τ'.right ⟶ j),
        τ' = restrict (ComposableArrows.mk₀ j) (SimplexCategory.const ⦋m + 1⦌ ⦋0⦌ 0) →
        Family.app y τ' a ≫ Y.map r =
          SSet.stdSimplex.obj l.unop ◁ SSet.stdSimplex.map
            (SimplexCategory.const ⦋m + 1⦌ ⦋0⦌ 0) ≫ Family.app y
                (ComposableArrows.mk₀ j) (𝟙 j) := by
      rintro τ' a r rfl
      refine Eq.trans ?_ (Family.app_restrict y (ComposableArrows.mk₀ j) (𝟙 j)
        (SimplexCategory.const ⦋m + 1⦌ ⦋0⦌ 0)).symm
      exact congrArg₂ (fun a r ↦ Family.app y _ a ≫ Y.map r) (Subsingleton.elim _ _)
        (Subsingleton.elim _ _)
    change lift (fst _ _) (coneMap _ m) ≫ Family.app y τ (𝟙 j) =
      lift (fst _ _) (coneMap _ m) ≫ Family.app y τ (𝟙 j)
    let r : τ.right ⟶ j := eqToHom (Subsingleton.elim _ _)
    refine (cancel_mono (Y.map r)).1 ?_
    rw [Category.assoc, Category.assoc, key τ (𝟙 j) r e.symm]
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  exact NatIso.isIso_of_isIso_app _

end Contraction

/-- A diagram of Kan complexes has an injectively fibrant replacement. -/
theorem exists_replacement (hY : ∀ j, SSet.KanComplex (Y.obj j)) :
    ∃ (Z : J ⥤ SSet.{u}) (η : Y ⟶ Z),
      Mono η ∧ IsInjectivelyFibrant Z ∧ IsLevelwiseWeakEquivalence η :=
  ⟨obj Y, unit Y, inferInstance, isInjectivelyFibrant hY, isLevelwiseWeakEquivalence_unit Y⟩

end Canon.InjectiveReplacement
