import Canon.Lemmas.SatakeTheory.Tori.Scalars.CorrespondenceSpan

/-!
# Maps of families over spans of operators, along a functor

A span of operators may be pulled back along a functor of categories of operators.  The map of
families over it is then the given one after a change of base.

## Main definitions and results

* `InfinityCat.PositionEmbedding.along`: the kept positions.
* `InfinityCat.correspondenceFamily.span_along`: the map of families.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

variable {P O O₁ O₂ : Type w} [Category.{0} P] [Category.{0} O] [Category.{0} O₁] [Category.{0} O₂]
  {Ψ₁ : O ⥤ O₁} {Ψ₂ : O ⥤ O₂} {π₁ : O₁ ⥤ FinPtd.{w}} {π₂ : O₂ ⥤ FinPtd.{w}}
  (ι : PositionEmbedding Ψ₂ (Ψ₁ ⋙ π₁) π₂) (G : P ⥤ O)

/-- The kept positions of the values of a functor. -/
def PositionEmbedding.along : PositionEmbedding (G ⋙ Ψ₂) ((G ⋙ Ψ₁) ⋙ π₁) π₂ where
  toFun X := ι.toFun (G.obj X)
  strictMono X := ι.strictMono (G.obj X)
  map_eq_some f := ι.map_eq_some (G.map f)

/-- The value of an operation. -/
def KeptOperation.along : KeptOperation (ι.along G) ⥤ KeptOperation ι where
  obj ρ := ⟨G.obj ρ.src, G.obj ρ.tgt, G.map ρ.hom, ρ.root⟩
  map {ρ ρ'} f := (⟨G.map f.pre, G.map f.post, by rw [← G.map_comp, ← G.map_comp, f.fac],
    f.map_root⟩ : Operation.Hom _ _)
  map_id _ := Operation.Hom.ext (G.map_id _) (G.map_id _)
  map_comp _ _ := Operation.Hom.ext (G.map_comp _ _) (G.map_comp _ _)

variable {B E W₁ W₂ : SSet.{w}}
  {ω₁ : W₁ ⟶ nerve (Operation π₁)} {β₁ : W₁ ⟶ B} {ω₂ : W₂ ⟶ nerve (Operation π₂)} {β₂ : W₂ ⟶ B}
  (p : E ⟶ B ⊗ NFin.{w}) (α : pullback (nerveMap (KeptOperation.toKept ι)) ω₂ ⟶ W₁)
  (hω : α ≫ ω₁ =
    pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along Ψ₁ π₁))
  (hβ : α ≫ β₁ = pullback.snd _ _ ≫ β₂)

/-- The map of families depends on the map of spaces. -/
lemma correspondenceFamily.span_congr
    {α' : pullback (nerveMap (KeptOperation.toKept ι)) ω₂ ⟶ W₁} (h : α = α')
    (hω' : α' ≫ ω₁ =
      pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along Ψ₁ π₁))
    (hβ' : α' ≫ β₁ = pullback.snd _ _ ≫ β₂) :
    correspondenceFamily.span ι p α hω hβ = correspondenceFamily.span ι p α' hω' hβ' := by
  subst h
  rfl

variable (ω₂) in
/-- The points over an operation as points over its value. -/
def alongPoints : pullback (nerveMap (KeptOperation.toKept (ι.along G))) ω₂ ⟶
    pullback (nerveMap (KeptOperation.toKept ι)) ω₂ :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (KeptOperation.along ι G)) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)

lemma alongPoints_fst : alongPoints ι G ω₂ ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ nerveMap (KeptOperation.along ι G) :=
  pullback.lift_fst _ _ _

lemma alongPoints_snd : alongPoints ι G ω₂ ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

include hω in
lemma alongPoints_operation : (alongPoints ι G ω₂ ≫ α) ≫ ω₁ = pullback.fst _ _ ≫
    nerveMap (KeptOperation.toWhole (ι.along G) ⋙ Operation.along (G ⋙ Ψ₁) π₁) := by
  rw [Category.assoc, hω, ← Category.assoc, alongPoints_fst, Category.assoc]
  rfl

include hβ in
lemma alongPoints_base : (alongPoints ι G ω₂ ≫ α) ≫ β₁ = pullback.snd _ _ ≫ β₂ := by
  rw [Category.assoc, hβ, ← Category.assoc, alongPoints_snd]

/-- The maps of the points over the parts of a chain. -/
lemma partPoints.span_along {n : ℕ} (σ : ComposableArrows P n) :
    partPoints.span (ι.along G) (alongPoints ι G ω₂ ≫ α) (alongPoints_operation ι G α hω) σ =
      partPoints.span ι α hω (σ ⋙ G) := by
  let A : partPoints ω₂ (σ ⋙ G ⋙ Ψ₂) ⟶ partPoints ω₁ (σ ⋙ G ⋙ Ψ₁) := partPoints.span ι α hω (σ ⋙ G)
  have hA₁ : A ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap (SubOperation.span ι (σ ⋙ G)) :=
    partPoints.span_fst _ _ _ _
  have hA₂ : A ≫ pullback.snd _ _ = partPoints.toKept ι (σ ⋙ G) ≫ α := partPoints.span_snd _ _ _ _
  change _ = A
  refine pullback.hom_ext ?_ ?_
  · refine Eq.trans ?_ hA₁.symm
    exact partPoints.span_fst _ _ _ _
  · refine Eq.trans ?_ hA₂.symm
    refine (partPoints.span_snd _ _ _ _).trans ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ α) (pullback.hom_ext ?_ ?_))
    · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (alongPoints_fst ι G)).trans
        (pullback.lift_fst_assoc _ _ _ _))).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)
      exact Category.assoc _ _ _
    · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (alongPoints_snd ι G)).trans
        (pullback.lift_snd _ _ _))).trans (pullback.lift_snd _ _ _).symm

/-- **The map of families over a span along a functor** is the given one after a change of base. -/
theorem correspondenceFamily.span_along :
    pullback.lift (pullback.fst _ _ ≫ nerveMap G) (pullback.snd _ _)
        ((Category.assoc _ _ _).trans pullback.condition) ≫ correspondenceFamily.span ι p α hω hβ =
      correspondenceFamily.span (ι.along G) p (alongPoints ι G ω₂ ≫ α)
        (alongPoints_operation ι G α hω) (alongPoints_base ι G α hβ) := by
  let L := pullback.lift (f := nerveMap Ψ₁) (g := correspondenceFamily.proj ω₁ β₁ p)
    (pullback.fst (nerveMap (G ⋙ Ψ₁)) (correspondenceFamily.proj ω₁ β₁ p) ≫ nerveMap G)
    (pullback.snd _ _) ((Category.assoc _ _ _).trans pullback.condition)
  have L₁ : L ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap G := pullback.lift_fst _ _ _
  have L₂ : L ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  let σ : ComposableArrows P d.unop.len :=
    (pullback.fst (nerveMap (G ⋙ Ψ₁)) (correspondenceFamily.proj ω₁ β₁ p)).app d y
  have hσ := CorrespondenceSimplex.fst_comp (Ψ₁ := G ⋙ Ψ₁) p y
  obtain ⟨⟨τ, s⟩, hx⟩ : ∃ x, (pullback.snd (nerveMap (G ⋙ Ψ₁))
    (correspondenceFamily.proj ω₁ β₁ p)).app _ y = x := ⟨_, rfl⟩
  rw [hx] at hσ
  change σ ⋙ G ⋙ Ψ₁ = τ at hσ
  subst hσ
  refine (correspondenceFamily.span_app ι p α hω hβ (L.app d y) (σ ⋙ G)
    (ConcreteCategory.congr_hom (NatTrans.congr_app L₁ d) y) s
    ((ConcreteCategory.congr_hom (NatTrans.congr_app L₂ d) y).trans hx)).trans
    (Eq.trans ?_ (correspondenceFamily.span_app (ι.along G) p _ _ _ y σ rfl s hx).symm)
  exact congrArg (Sigma.mk _) (Subtype.ext
    (congrArg (· ≫ s.1) (partPoints.span_along ι G α hω σ).symm))

end InfinityCat
