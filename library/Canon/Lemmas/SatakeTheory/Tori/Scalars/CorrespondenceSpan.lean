import Canon.InfinityCat.RestrictedFamily
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex

/-!
# Maps of families on correspondences over a span of operators

Let `Ψ₁ : O ⥤ O₁` and `Ψ₂ : O ⥤ O₂` be functors of categories of operators such that the positions
of a value of `Ψ₂` are some of those of the value of `Ψ₁`, with all that go to them.  A map from the
spaces over the operations of `O₂` to those over the operations of `O₁` restricts the sections over
the parts of a chain: it gives a map from the family over `O₁`, pulled back to `O`, to the one over
`O₂`.

## Main definitions

* `InfinityCat.Operation.along`: the operations of `O₁` of operations of `O`.
* `InfinityCat.correspondenceFamily.span`: the map of families, with `span_proj` and its value
  `span_app`.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

variable {O O₁ O₂ : Type w} [Category.{0} O] [Category.{0} O₁] [Category.{0} O₂] (Ψ₁ : O ⥤ O₁)
  {Ψ₂ : O ⥤ O₂} (π₁ : O₁ ⥤ FinPtd.{w}) {π₂ : O₂ ⥤ FinPtd.{w}} {n m : ℕ}

/-- The value of an operation. -/
def Operation.along : Operation (Ψ₁ ⋙ π₁) ⥤ Operation π₁ where
  obj ρ := ⟨Ψ₁.obj ρ.src, Ψ₁.obj ρ.tgt, Ψ₁.map ρ.hom, ρ.root⟩
  map f := ⟨Ψ₁.map f.pre, Ψ₁.map f.post, by rw [← Ψ₁.map_comp, ← Ψ₁.map_comp, f.fac], f.map_root⟩
  map_id _ := Operation.Hom.ext (Ψ₁.map_id _) (Ψ₁.map_id _)
  map_comp _ _ := Operation.Hom.ext (Ψ₁.map_comp _ _) (Ψ₁.map_comp _ _)

/-- The parts of a chain as parts of its value. -/
def SubOperation.along (σ : ComposableArrows O n) :
    SubOperation (Ψ₁ ⋙ π₁) σ ⥤ SubOperation π₁ (σ ⋙ Ψ₁) where
  obj x := ⟨x.first, x.level, x.last, x.first_le, x.le_last, x.root⟩
  map f := ⟨f.first_le, f.level_le, f.last_le, f.map_root⟩

variable {Ψ₁ π₁} (ι : PositionEmbedding Ψ₂ (Ψ₁ ⋙ π₁) π₂) {B E W₁ W₂ : SSet.{w}}
  {ω₁ : W₁ ⟶ nerve (Operation π₁)} {β₁ : W₁ ⟶ B} {ω₂ : W₂ ⟶ nerve (Operation π₂)} {β₂ : W₂ ⟶ B}
  (p : E ⟶ B ⊗ NFin.{w}) (α : pullback (nerveMap (KeptOperation.toKept ι)) ω₂ ⟶ W₁)
  (hω : α ≫ ω₁ =
    pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along Ψ₁ π₁))
  (hβ : α ≫ β₁ = pullback.snd _ _ ≫ β₂)

/-- A part of the second value of a chain as a part of the first. -/
abbrev SubOperation.span (σ : ComposableArrows O n) :
    SubOperation π₂ (σ ⋙ Ψ₂) ⥤ SubOperation π₁ (σ ⋙ Ψ₁) :=
  SubOperation.keep ι σ ⋙ SubOperation.along Ψ₁ π₁ σ

/-- The map from the points over the parts of the second value of a chain to those over the parts of
the first. -/
def partPoints.span (σ : ComposableArrows O n) :
    partPoints ω₂ (σ ⋙ Ψ₂) ⟶ partPoints ω₁ (σ ⋙ Ψ₁) :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (SubOperation.span ι σ)) (partPoints.toKept ι σ ≫ α)
    (by
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      rw [hω]
      refine Eq.trans ?_ (pullback.lift_fst_assoc _ _ _ _).symm
      exact (Category.assoc _ _ _).trans (Category.assoc _ _ _).symm)

lemma partPoints.span_fst (σ : ComposableArrows O n) :
    partPoints.span ι α hω σ ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ nerveMap (SubOperation.span ι σ) :=
  pullback.lift_fst _ _ _

lemma partPoints.span_snd (σ : ComposableArrows O n) :
    partPoints.span ι α hω σ ≫ pullback.snd _ _ = partPoints.toKept ι σ ≫ α :=
  pullback.lift_snd _ _ _

include hβ in
lemma partPoints.span_base (σ : ComposableArrows O n) :
    partPoints.span ι α hω σ ≫ partPoints.base ω₁ β₁ (σ ⋙ Ψ₁) =
      partPoints.base ω₂ β₂ (σ ⋙ Ψ₂) := by
  refine (comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_)
  · refine (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) hβ).trans (pullback.lift_snd_assoc _ _ _ _)
  · refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    exact congrArg (_ ≫ ·) (congrArg nerveMap (SubOperation.keep_toFinPtd ι σ))

lemma partPoints.restrict_span (σ : ComposableArrows O n) (τ : Fin (m + 1) →o Fin (n + 1)) :
    partPoints.span ι α hω (σ.whiskerLeft τ.monotone.functor) ≫
        partPoints.restrict ω₁ (σ ⋙ Ψ₁) τ =
      partPoints.restrict ω₂ (σ ⋙ Ψ₂) τ ≫ partPoints.span ι α hω σ := by
  refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation (σ ⋙ Ψ₁))) (g := ω₁) ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (partPoints.span ι α hω
      (σ.whiskerLeft τ.monotone.functor) ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (SubOperation.restrict _ τ))
      (partPoints.span_fst ι α hω _)).trans ?_)))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg
      (partPoints.restrict ω₂ (σ ⋙ Ψ₂) τ ≫ ·) (partPoints.span_fst ι α hω σ))).symm
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg
      (· ≫ nerveMap (SubOperation.span ι σ)) (pullback.lift_fst _ _ _))).symm
    exact (Category.assoc _ _ _).trans (Category.assoc _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (partPoints.span ι α hω
      (σ.whiskerLeft τ.monotone.functor) ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((partPoints.span_snd ι α hω _).trans ?_))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg
      (partPoints.restrict ω₂ (σ ⋙ Ψ₂) τ ≫ ·) (partPoints.span_snd ι α hω σ))).symm
    exact (congrArg (· ≫ α) (partPoints.restrict_toKept ι σ τ)).symm.trans (Category.assoc _ _ _)

include hβ in
lemma IsCorrespondenceSection.comp_span {σ : ComposableArrows O n}
    {s : partPoints ω₁ (σ ⋙ Ψ₁) ⟶ E} (h : IsCorrespondenceSection ω₁ β₁ p (σ ⋙ Ψ₁) s) :
    IsCorrespondenceSection ω₂ β₂ p (σ ⋙ Ψ₂) (partPoints.span ι α hω σ ≫ s) := by
  refine ⟨by rw [Category.assoc, h.1, partPoints.span_base ι α hω hβ], fun e he => h.2 _ ?_⟩
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (partPoints.span_fst ι α hω σ)
    (op ⦋1⦌)) e
  rw [NatTrans.comp_app_apply] at h₂
  exact (congrArg SubOperation.IsLevelEdge h₂).mpr he

include hβ in
lemma IsCorrespondenceSection.comp_span_eqToHom {σ : ComposableArrows O n}
    {τ : ComposableArrows O₁ n} (h : σ ⋙ Ψ₁ = τ) {s : partPoints ω₁ τ ⟶ E}
    (hs : IsCorrespondenceSection ω₁ β₁ p τ s) :
    IsCorrespondenceSection ω₂ β₂ p (σ ⋙ Ψ₂)
      (partPoints.span ι α hω σ ≫ eqToHom (congrArg (partPoints ω₁) h) ≫ s) := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  exact hs.comp_span ι p α hω hβ

variable {d d' : SimplexCategoryᵒᵖ}

/-- The simplex of the second family of a chain and a simplex of the first over its value. -/
def CorrespondenceSimplex.span (σ : ComposableArrows O d.unop.len)
    (x : CorrespondenceSimplex ω₁ β₁ p d) (h : σ ⋙ Ψ₁ = x.1) : CorrespondenceSimplex ω₂ β₂ p d :=
  ⟨σ ⋙ Ψ₂, _, x.2.2.comp_span_eqToHom ι p α hω hβ h⟩

lemma CorrespondenceSimplex.span_congr {σ σ' : ComposableArrows O d.unop.len}
    {x x' : CorrespondenceSimplex ω₁ β₁ p d} (hσ : σ = σ') (hx : x = x') (h : σ ⋙ Ψ₁ = x.1)
    (h' : σ' ⋙ Ψ₁ = x'.1) : CorrespondenceSimplex.span ι p α hω hβ σ x h =
      CorrespondenceSimplex.span ι p α hω hβ σ' x' h' := by
  subst hσ hx
  rfl

lemma CorrespondenceSimplex.span_map (θ : d ⟶ d') (σ : ComposableArrows O d.unop.len)
    (x : CorrespondenceSimplex ω₁ β₁ p d) (h : σ ⋙ Ψ₁ = x.1)
    (h' : σ.whiskerLeft θ.unop.toOrderHom.monotone.functor ⋙ Ψ₁ =
      ((correspondenceFamily ω₁ β₁ p).map θ x).1) :
    CorrespondenceSimplex.span ι p α hω hβ _ ((correspondenceFamily ω₁ β₁ p).map θ x) h' =
      (correspondenceFamily ω₂ β₂ p).map θ (CorrespondenceSimplex.span ι p α hω hβ σ x h) := by
  obtain ⟨τ, s⟩ := x
  change σ ⋙ Ψ₁ = τ at h
  subst h
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  change partPoints.span ι α hω (σ.whiskerLeft θ.unop.toOrderHom.monotone.functor) ≫ 𝟙 _ ≫
      partPoints.restrict ω₁ (σ ⋙ Ψ₁) θ.unop.toOrderHom ≫ s.1 =
    partPoints.restrict ω₂ (σ ⋙ Ψ₂) θ.unop.toOrderHom ≫ partPoints.span ι α hω σ ≫ 𝟙 _ ≫ s.1
  rw [Category.id_comp, Category.id_comp]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s.1)
    (partPoints.restrict_span ι α hω σ θ.unop.toOrderHom)).trans (Category.assoc _ _ _))

omit [Category.{0} O₂] in
lemma CorrespondenceSimplex.fst_comp
    (y : (pullback (nerveMap Ψ₁) (correspondenceFamily.proj ω₁ β₁ p)).obj d) :
    ((pullback.fst (nerveMap Ψ₁) (correspondenceFamily.proj ω₁ β₁ p)).app d y :
      ComposableArrows O d.unop.len) ⋙ Ψ₁ =
        ((pullback.snd (nerveMap Ψ₁) (correspondenceFamily.proj ω₁ β₁ p)).app d y).1 :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := nerveMap Ψ₁)
    (g := correspondenceFamily.proj ω₁ β₁ p)) d) y

/-- **The map of families over a span of operators**: a tuple of sections goes to the sections of
its kept colours, pulled back along the map of spaces. -/
def correspondenceFamily.span :
    pullback (nerveMap Ψ₁) (correspondenceFamily.proj ω₁ β₁ p) ⟶ correspondenceFamily ω₂ β₂ p where
  app d := ↾fun y => CorrespondenceSimplex.span ι p α hω hβ _ _ (CorrespondenceSimplex.fst_comp p y)
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun y => ?_
    have h₁ := ConcreteCategory.congr_hom ((pullback.fst (nerveMap Ψ₁)
      (correspondenceFamily.proj ω₁ β₁ p)).naturality θ) y
    have h₂ := ConcreteCategory.congr_hom ((pullback.snd (nerveMap Ψ₁)
      (correspondenceFamily.proj ω₁ β₁ p)).naturality θ) y
    have h := CorrespondenceSimplex.fst_comp p y
    exact (CorrespondenceSimplex.span_congr ι p α hω hβ h₁ h₂
      (CorrespondenceSimplex.fst_comp p ((pullback (nerveMap Ψ₁)
        (correspondenceFamily.proj ω₁ β₁ p)).map θ y))
      (congrArg ((nerve O₁).map θ) h)).trans
        (CorrespondenceSimplex.span_map ι p α hω hβ θ _ _ h (congrArg ((nerve O₁).map θ) h))

/-- The map lies over the second functor of operators. -/
lemma correspondenceFamily.span_proj :
    correspondenceFamily.span ι p α hω hβ ≫ correspondenceFamily.proj ω₂ β₂ p =
      pullback.fst _ _ ≫ nerveMap Ψ₂ :=
  rfl

/-- The value of the map at a section over the value of a chain. -/
lemma correspondenceFamily.span_app
    (y : (pullback (nerveMap Ψ₁) (correspondenceFamily.proj ω₁ β₁ p)).obj d)
    (σ : ComposableArrows O d.unop.len)
    (hσ : (pullback.fst (nerveMap Ψ₁) (correspondenceFamily.proj ω₁ β₁ p)).app d y = σ)
    (s : {s : partPoints ω₁ (σ ⋙ Ψ₁) ⟶ E // IsCorrespondenceSection ω₁ β₁ p (σ ⋙ Ψ₁) s})
    (hs : (pullback.snd (nerveMap Ψ₁) (correspondenceFamily.proj ω₁ β₁ p)).app d y =
      (⟨σ ⋙ Ψ₁, s⟩ : CorrespondenceSimplex ω₁ β₁ p d)) :
    (correspondenceFamily.span ι p α hω hβ).app d y =
      (⟨σ ⋙ Ψ₂, partPoints.span ι α hω σ ≫ s.1, s.2.comp_span ι p α hω hβ⟩ :
        CorrespondenceSimplex ω₂ β₂ p d) := by
  refine (CorrespondenceSimplex.span_congr ι p α hω hβ hσ hs
    (CorrespondenceSimplex.fst_comp p y) rfl).trans
    (congrArg (Sigma.mk _) (Subtype.ext ?_))
  exact congrArg (partPoints.span ι α hω σ ≫ ·) (Category.id_comp _)

end InfinityCat
