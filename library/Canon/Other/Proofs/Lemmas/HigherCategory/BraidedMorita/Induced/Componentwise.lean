import Canon.Other.Proofs.HigherCategory.BraidedMorita.InducedFunctor
import Canon.Other.Proofs.Lemmas.Category.Linear.RestrictLeftLinear
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPullback

/-!
# Componentwise balanced functors pulled back along centred bimodule functors

A componentwise balanced functor out of `M'` and `N'`, composed with centred bimodule functors
`M ⟶ M'` and `N ⟶ N'`, is componentwise balanced on `M` and `N`, and inherits the compatibility
of the actions with the outer centred structures.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 4.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxLeftLinear Functor.LaxRightLinear Functor.OplaxLeftLinear Functor.OplaxRightLinear
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

attribute [local instance] CenteredBimodule.outerRightAction CenteredBimodule.outerLeftAction

variable {k : Type w} [CommRing k] {A₁ A₂ A₃ : BraidedTensorCat.{w, v, u} k}
  {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
  {γ : CentralAlgebraComposition C₁ C₂ X} {γ' : CentralAlgebraComposition D₁ D₂ Y}
  {M M' : CenteredBimodule C₁ D₁} {N N' : CenteredBimodule C₂ D₂} {Z : CenteredBimodule X Y}

private theorem comp₄_comp {V : Type u} [Category.{v} V] {x₀ x₁ x₂ x₃ y₁ y₂ y₃ t t' : V}
    {a : x₀ ⟶ x₁} {b : x₁ ⟶ x₂} {c : x₂ ⟶ x₃} {d : x₃ ⟶ t} {a' : x₀ ⟶ y₁} {b' : y₁ ⟶ y₂}
    {c' : y₂ ⟶ y₃} {d' : y₃ ⟶ t} (e : a ≫ b ≫ c ≫ d = a' ≫ b' ≫ c' ≫ d') (h : t ⟶ t') :
    a ≫ b ≫ c ≫ d ≫ h = a' ≫ b' ≫ c' ≫ d' ≫ h := by
  rw [← reassoc_of% e]

private theorem left_middle_aux {V : Type u} [Category.{v} V]
    {a a₁ a₂ a₃ a₄ t₀ t₁ x₁ x₂ x₃ y₁ u₁ z z' : V}
    {A : a ⟶ a₁} {η₁ : a₁ ⟶ a₂} {l : a₂ ⟶ a₃} {δ₁ : a₃ ⟶ a₄} {b : a₄ ⟶ z} {g : z ⟶ z'}
    {t : a ⟶ t₀} {D : t₀ ⟶ t₁} {L : t₁ ⟶ z'} {l₂ : a₁ ⟶ x₁} {η₂ : x₁ ⟶ a₃} {A' : a ⟶ x₂}
    {l' : x₂ ⟶ x₃} {μ₁ : x₃ ⟶ x₁} {η' : x₃ ⟶ a₄} {η'' : x₂ ⟶ y₁} {l'' : y₁ ⟶ a₄}
    {D' : t₀ ⟶ u₁} {L' : u₁ ⟶ z}
    (e₁ : η₁ ≫ l = l₂ ≫ η₂) (e₂ : A ≫ l₂ = A' ≫ l' ≫ μ₁) (e₃ : μ₁ ≫ η₂ ≫ δ₁ = η')
    (e₄ : η'' ≫ l'' = l' ≫ η') (e₅ : D ≫ L = D' ≫ L' ≫ g)
    (hb : A' ≫ η'' ≫ l'' ≫ b = t ≫ D' ≫ L') :
    A ≫ η₁ ≫ l ≫ δ₁ ≫ b ≫ g = t ≫ D ≫ L := by
  rw [reassoc_of% e₁, reassoc_of% e₂, reassoc_of% e₃, ← reassoc_of% e₄, e₅, ← reassoc_of% hb]

private theorem right_middle_aux {V : Type u} [Category.{v} V]
    {a a₁ a₂ a₃ a₄ t₀ t₁ x₂ u₁ y₁ z z' : V}
    {A : a ⟶ a₁} {l : a₁ ⟶ a₂} {δ₁ : a₂ ⟶ a₃} {b : a₃ ⟶ a₄} {g : a₄ ⟶ y₁} {ν : y₁ ⟶ z'}
    {t : a ⟶ t₀} {D : t₀ ⟶ t₁} {L : t₁ ⟶ z'} {A' : a ⟶ x₂}
    {l' : x₂ ⟶ a₃} {μ₁ : a₃ ⟶ a₂} {ν' : a₄ ⟶ z} {h : z ⟶ z'}
    {D' : t₀ ⟶ u₁} {L' : u₁ ⟶ z}
    (e₁ : A ≫ l = A' ≫ l' ≫ μ₁) (e₂ : μ₁ ≫ δ₁ = 𝟙 _) (e₃ : g ≫ ν = ν' ≫ h)
    (e₄ : D ≫ L = D' ≫ L' ≫ h) (hb : A' ≫ l' ≫ b ≫ ν' = t ≫ D' ≫ L') :
    A ≫ l ≫ (δ₁ ≫ b ≫ g) ≫ ν = t ≫ D ≫ L := by
  simp only [Category.assoc]
  rw [reassoc_of% e₁, reassoc_of% e₂, e₃, e₄, ← reassoc_of% hb]

namespace ComponentwiseBalancedFunctor

variable (R : ComponentwiseBalancedFunctor γ γ' M N Z)

/-- The left comparison is natural in the object of `M`. -/
@[reassoc]
theorem leftIso_naturality_fst (p : C₁.carrier × C₂.carrier) {m m' : M.carrier} (g : m ⟶ m')
    (n : N.carrier) :
    γ.proj.obj p ⊴ₗ (R.toFunctor.map g).app n ≫ (R.leftIso p m' n).hom =
      (R.leftIso p m n).hom ≫ (R.toFunctor.map (p.1 ⊴ₗ g)).app (p.2 ⊙ₗ n) := by
  simpa using R.leftIso_naturality (𝟙 p) g (𝟙 n)

/-- The left comparison is natural in the object of `N`. -/
@[reassoc]
theorem leftIso_naturality_snd (p : C₁.carrier × C₂.carrier) (m : M.carrier) {n n' : N.carrier}
    (g : n ⟶ n') :
    γ.proj.obj p ⊴ₗ (R.toFunctor.obj m).map g ≫ (R.leftIso p m n').hom =
      (R.leftIso p m n).hom ≫ (R.toFunctor.obj (p.1 ⊙ₗ m)).map (p.2 ⊴ₗ g) := by
  simpa using R.leftIso_naturality (𝟙 p) (𝟙 m) g

/-- The right comparison is natural in the object of `M`. -/
@[reassoc]
theorem rightIso_naturality_fst {m m' : M.carrier} (g : m ⟶ m') (n : N.carrier)
    (q : D₁.carrier × D₂.carrier) :
    (R.toFunctor.map g).app n ⊵ᵣ γ'.proj.obj q ≫ (R.rightIso m' n q).hom =
      (R.rightIso m n q).hom ≫ (R.toFunctor.map (g ⊵ᵣ q.1)).app (n ⊙ᵣ q.2) := by
  simpa using R.rightIso_naturality g (𝟙 n) (𝟙 q)

/-- The right comparison is natural in the object of `N`. -/
@[reassoc]
theorem rightIso_naturality_snd (m : M.carrier) {n n' : N.carrier} (g : n ⟶ n')
    (q : D₁.carrier × D₂.carrier) :
    (R.toFunctor.obj m).map g ⊵ᵣ γ'.proj.obj q ≫ (R.rightIso m n' q).hom =
      (R.rightIso m n q).hom ≫ (R.toFunctor.obj (m ⊙ᵣ q.1)).map (g ⊵ᵣ q.2) := by
  simpa using R.rightIso_naturality (𝟙 m) g (𝟙 q)

/-- The conditions of a horizontal composition other than universality: the componentwise actions
are compatible with the outer centred structures. -/
structure IsCompatible : Prop where
  centeredLeft (a : A₁.carrier) (m : M.carrier) (n : N.carrier) :
    (Z.centeredLeft.iso a ((R.toFunctor.obj m).obj n)).hom ≫ _ ⊴ᵣ γ'.leftIso.hom.app a ≫
        (R.rightIso m n ((D₁.central.left.obj a).1, 𝟙_ D₂.carrier)).hom ≫
          (R.toFunctor.obj _).map (ρᵣ n).hom =
      γ.leftIso.hom.app a ⊵ₗ _ ≫
        (R.leftIso ((C₁.central.left.obj a).1, 𝟙_ C₂.carrier) m n).hom ≫
          (R.toFunctor.map (M.centeredLeft.iso a m).hom).app _ ≫
            (R.toFunctor.obj _).map (λₗ n).hom
  centeredRight (e : A₃.carrier) (m : M.carrier) (n : N.carrier) :
    (Z.centeredRight.iso e ((R.toFunctor.obj m).obj n)).hom ≫ _ ⊴ᵣ γ'.rightIso.hom.app e ≫
        (R.rightIso m n (𝟙_ D₁.carrier, (D₂.central.right.obj e).1)).hom ≫
          (R.toFunctor.map (ρᵣ m).hom).app _ =
      γ.rightIso.hom.app e ⊵ₗ _ ≫
        (R.leftIso (𝟙_ C₁.carrier, (C₂.central.right.obj e).1) m n).hom ≫
          (R.toFunctor.obj _).map (N.centeredRight.iso e n).hom ≫
            (R.toFunctor.map (λₗ m).hom).app _

end ComponentwiseBalancedFunctor

/-- A horizontal composition is compatible. -/
theorem HorizontalComposition.isCompatible (h : HorizontalComposition γ γ' M N Z) :
    h.toComponentwiseBalancedFunctor.IsCompatible where
  centeredLeft := h.centeredLeft
  centeredRight := h.centeredRight

namespace ComponentwiseBalancedFunctor

variable (R : ComponentwiseBalancedFunctor γ γ' M' N' Z)
  (F : CenteredBimodule.Hom M M') (G : CenteredBimodule.Hom N N')

private theorem pullback_leftIso_fst (c : C₁.carrier) (m : M.carrier) (n : N.carrier) :
    ((R.leftIso (c, 𝟙_ C₂.carrier) _ _).hom ≫
        (R.toFunctor.map (μₗ F.functor.toFunctor c m)).app _ ≫
          (R.toFunctor.obj _).map (μₗ G.functor.toFunctor (𝟙_ C₂.carrier) n)) ≫
        (R.toFunctor.obj (F.functor.toFunctor.obj (c ⊙ₗ m))).map
          (G.functor.toFunctor.map (λₗ n).hom) =
      (R.leftIso (c, 𝟙_ C₂.carrier) _ _).hom ≫
        (R.toFunctor.obj (c ⊙ₗ F.functor.toFunctor.obj m)).map
          (λₗ (G.functor.toFunctor.obj n)).hom ≫
          (R.toFunctor.map (μₗ F.functor.toFunctor c m)).app _ := by
  let F₀ := F.functor.toFunctor
  let G₀ := G.functor.toFunctor
  change ((R.leftIso (c, 𝟙_ C₂.carrier) (F₀.obj m) (G₀.obj n)).hom ≫
    (R.toFunctor.map (μₗ F₀ c m)).app _ ≫
    (R.toFunctor.obj _).map (μₗ G₀ (𝟙_ C₂.carrier) n)) ≫
      (R.toFunctor.obj _).map (G₀.map (λₗ n).hom) = _
  simp only [Category.assoc, ← Functor.map_comp, ← μₗ_unitality]
  rw [← NatTrans.naturality]


private theorem pullback_leftIso_snd (c : C₂.carrier) (m : M.carrier) (n : N.carrier) :
    ((R.leftIso (𝟙_ C₁.carrier, c) _ _).hom ≫
        (R.toFunctor.map (μₗ F.functor.toFunctor (𝟙_ C₁.carrier) m)).app _ ≫
          (R.toFunctor.obj _).map (μₗ G.functor.toFunctor c n)) ≫
        (R.toFunctor.map (F.functor.toFunctor.map (λₗ m).hom)).app
          (G.functor.toFunctor.obj (c ⊙ₗ n)) =
      (R.leftIso (𝟙_ C₁.carrier, c) _ _).hom ≫
        (R.toFunctor.map (λₗ (F.functor.toFunctor.obj m)).hom).app _ ≫
          (R.toFunctor.obj _).map (μₗ G.functor.toFunctor c n) := by
  let F₀ := F.functor.toFunctor
  let G₀ := G.functor.toFunctor
  change ((R.leftIso (𝟙_ C₁.carrier, c) (F₀.obj m) (G₀.obj n)).hom ≫
    (R.toFunctor.map (μₗ F₀ (𝟙_ C₁.carrier) m)).app _ ≫
    (R.toFunctor.obj _).map (μₗ G₀ c n)) ≫ (R.toFunctor.map (F₀.map (λₗ m).hom)).app _ = _
  simp only [Category.assoc, NatTrans.naturality, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
    ← μₗ_unitality]
  rfl

private theorem pullback_rightIso_fst (d : D₁.carrier) (m : M.carrier) (n : N.carrier) :
    ((R.rightIso _ _ (d, 𝟙_ D₂.carrier)).hom ≫
        (R.toFunctor.map (μᵣ F.functor.toFunctor m d)).app _ ≫
          (R.toFunctor.obj _).map (μᵣ G.functor.toFunctor n (𝟙_ D₂.carrier))) ≫
        (R.toFunctor.obj (F.functor.toFunctor.obj (m ⊙ᵣ d))).map
          (G.functor.toFunctor.map (ρᵣ n).hom) =
      (R.rightIso _ _ (d, 𝟙_ D₂.carrier)).hom ≫
        (R.toFunctor.obj (F.functor.toFunctor.obj m ⊙ᵣ d)).map
          (ρᵣ (G.functor.toFunctor.obj n)).hom ≫
          (R.toFunctor.map (μᵣ F.functor.toFunctor m d)).app _ := by
  let F₀ := F.functor.toFunctor
  let G₀ := G.functor.toFunctor
  change ((R.rightIso (F₀.obj m) (G₀.obj n) (d, 𝟙_ D₂.carrier)).hom ≫
    (R.toFunctor.map (μᵣ F₀ m d)).app _ ≫
    (R.toFunctor.obj _).map (μᵣ G₀ n (𝟙_ D₂.carrier))) ≫
      (R.toFunctor.obj _).map (G₀.map (ρᵣ n).hom) = _
  simp only [Category.assoc, ← Functor.map_comp, ← μᵣ_unitality]
  rw [← NatTrans.naturality]


private theorem pullback_rightIso_snd (d : D₂.carrier) (m : M.carrier) (n : N.carrier) :
    ((R.rightIso _ _ (𝟙_ D₁.carrier, d)).hom ≫
        (R.toFunctor.map (μᵣ F.functor.toFunctor m (𝟙_ D₁.carrier))).app _ ≫
          (R.toFunctor.obj _).map (μᵣ G.functor.toFunctor n d)) ≫
        (R.toFunctor.map (F.functor.toFunctor.map (ρᵣ m).hom)).app
          (G.functor.toFunctor.obj (n ⊙ᵣ d)) =
      (R.rightIso _ _ (𝟙_ D₁.carrier, d)).hom ≫
        (R.toFunctor.map (ρᵣ (F.functor.toFunctor.obj m)).hom).app _ ≫
          (R.toFunctor.obj _).map (μᵣ G.functor.toFunctor n d) := by
  let F₀ := F.functor.toFunctor
  let G₀ := G.functor.toFunctor
  change ((R.rightIso (F₀.obj m) (G₀.obj n) (𝟙_ D₁.carrier, d)).hom ≫
    (R.toFunctor.map (μᵣ F₀ m (𝟙_ D₁.carrier))).app _ ≫
    (R.toFunctor.obj _).map (μᵣ G₀ n d)) ≫ (R.toFunctor.map (F₀.map (ρᵣ m).hom)).app _ = _
  simp only [Category.assoc, NatTrans.naturality, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
    ← μᵣ_unitality]
  rfl

/-- The componentwise balanced functor `(m, n) ↦ R (F m) (G n)`. -/
noncomputable def pullback : ComponentwiseBalancedFunctor γ γ' M N Z where
  toBalancedFunctor :=
    letI := restrictRightLinear D₁.rightFunctor F.functor.toFunctor
    letI := restrictLeftLinear C₂.leftFunctor G.functor.toFunctor
    R.toBalancedFunctor.pullback F.functor.toFunctor G.functor.toFunctor
      F.functor.rightExactLinear G.functor.rightExactLinear
  leftIso p m n := R.leftIso p (F.functor.toFunctor.obj m) (G.functor.toFunctor.obj n) ≪≫
    (R.toFunctor.mapIso (Functor.LeftLinear.μₗIso F.functor.toFunctor p.1 m)).app _ ≪≫
      (R.toFunctor.obj _).mapIso (Functor.LeftLinear.μₗIso G.functor.toFunctor p.2 n)
  rightIso m n q := R.rightIso (F.functor.toFunctor.obj m) (G.functor.toFunctor.obj n) q ≪≫
    (R.toFunctor.mapIso (Functor.RightLinear.μᵣIso F.functor.toFunctor m q.1)).app _ ≪≫
      (R.toFunctor.obj _).mapIso (Functor.RightLinear.μᵣIso G.functor.toFunctor n q.2)
  leftIso_naturality {p p'} f {m m'} g {n n'} h := by
    let S := R.toFunctor
    let F₀ := F.functor.toFunctor
    let G₀ := G.functor.toFunctor
    change (γ.proj.map f ⊙ₗₘ ((S.map (F₀.map g)).app _ ≫ (S.obj _).map (G₀.map h))) ≫
        (R.leftIso p' _ _).hom ≫ (S.map (μₗ F₀ p'.1 m')).app _ ≫
          (S.obj _).map (μₗ G₀ p'.2 n') =
      ((R.leftIso p _ _).hom ≫ (S.map (μₗ F₀ p.1 m)).app _ ≫ (S.obj _).map (μₗ G₀ p.2 n)) ≫
        (S.map (F₀.map (f.1 ⊙ₗₘ g))).app _ ≫ (S.obj _).map (G₀.map (f.2 ⊙ₗₘ h))
    have hF : (f.1 ⊙ₗₘ F₀.map g) ≫ μₗ F₀ p'.1 m' = μₗ F₀ p.1 m ≫ F₀.map (f.1 ⊙ₗₘ g) := by
      simp [MonoidalLeftAction.actionHom_def]
    have hG : (f.2 ⊙ₗₘ G₀.map h) ≫ μₗ G₀ p'.2 n' = μₗ G₀ p.2 n ≫ G₀.map (f.2 ⊙ₗₘ h) := by
      simp [MonoidalLeftAction.actionHom_def]
    rw [reassoc_of% R.leftIso_naturality]
    simp only [Category.assoc, NatTrans.naturality_assoc, ← Functor.map_comp,
      ← NatTrans.comp_app_assoc, S, hF, hG]
  rightIso_naturality {m m'} g {n n'} h {q q'} f := by
    let S := R.toFunctor
    let F₀ := F.functor.toFunctor
    let G₀ := G.functor.toFunctor
    change (((S.map (F₀.map g)).app _ ≫ (S.obj _).map (G₀.map h)) ⊙ᵣₘ γ'.proj.map f) ≫
        (R.rightIso _ _ q').hom ≫ (S.map (μᵣ F₀ m' q'.1)).app _ ≫
          (S.obj _).map (μᵣ G₀ n' q'.2) =
      ((R.rightIso _ _ q).hom ≫ (S.map (μᵣ F₀ m q.1)).app _ ≫ (S.obj _).map (μᵣ G₀ n q.2)) ≫
        (S.map (F₀.map (g ⊙ᵣₘ f.1))).app _ ≫ (S.obj _).map (G₀.map (h ⊙ᵣₘ f.2))
    have hF : (F₀.map g ⊙ᵣₘ f.1) ≫ μᵣ F₀ m' q'.1 = μᵣ F₀ m q.1 ≫ F₀.map (g ⊙ᵣₘ f.1) := by
      simp [MonoidalRightAction.actionHom_def]
    have hG : (G₀.map h ⊙ᵣₘ f.2) ≫ μᵣ G₀ n' q'.2 = μᵣ G₀ n q.2 ≫ G₀.map (h ⊙ᵣₘ f.2) := by
      simp [MonoidalRightAction.actionHom_def]
    rw [reassoc_of% R.rightIso_naturality]
    simp only [Category.assoc, NatTrans.naturality_assoc, ← Functor.map_comp,
      ← NatTrans.comp_app_assoc, S, hF, hG]
  leftIso_assoc p p' m n := by
    let S := R.toFunctor
    let F₀ := F.functor.toFunctor
    let G₀ := G.functor.toFunctor
    change ((R.leftIso (p ⊗ p') _ _).hom ≫ (S.map (μₗ F₀ (p.1 ⊗ p'.1) m)).app _ ≫
        (S.obj _).map (μₗ G₀ (p.2 ⊗ p'.2) n)) ≫ (S.map (F₀.map (αₗ p.1 p'.1 m).hom)).app _ ≫
          (S.obj _).map (G₀.map (αₗ p.2 p'.2 n).hom) =
      δ γ.proj p p' ⊵ₗ _ ≫ (αₗ (γ.proj.obj p) (γ.proj.obj p') _).hom ≫
        γ.proj.obj p ⊴ₗ ((R.leftIso p' _ _).hom ≫ (S.map (μₗ F₀ p'.1 m)).app _ ≫
          (S.obj _).map (μₗ G₀ p'.2 n)) ≫
        (R.leftIso p _ _).hom ≫ (S.map (μₗ F₀ p.1 _)).app _ ≫ (S.obj _).map (μₗ G₀ p.2 _)
    simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp, S,
      reassoc_of% R.leftIso_naturality_snd, reassoc_of% R.leftIso_naturality_fst,
      ← reassoc_of% R.leftIso_assoc, NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc,
      ← Functor.map_comp, μₗ_associativity]
  rightIso_assoc m n q q' := by
    let S := R.toFunctor
    let F₀ := F.functor.toFunctor
    let G₀ := G.functor.toFunctor
    change ((R.rightIso _ _ (q ⊗ q')).hom ≫ (S.map (μᵣ F₀ m (q.1 ⊗ q'.1))).app _ ≫
        (S.obj _).map (μᵣ G₀ n (q.2 ⊗ q'.2))) ≫ (S.map (F₀.map (αᵣ m q.1 q'.1).hom)).app _ ≫
          (S.obj _).map (G₀.map (αᵣ n q.2 q'.2).hom) =
      _ ⊴ᵣ δ γ'.proj q q' ≫ (αᵣ _ (γ'.proj.obj q) (γ'.proj.obj q')).hom ≫
        ((R.rightIso _ _ q).hom ≫ (S.map (μᵣ F₀ m q.1)).app _ ≫
          (S.obj _).map (μᵣ G₀ n q.2)) ⊵ᵣ γ'.proj.obj q' ≫
        (R.rightIso _ _ q').hom ≫ (S.map (μᵣ F₀ _ q'.1)).app _ ≫ (S.obj _).map (μᵣ G₀ _ q'.2)
    simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft, S,
      reassoc_of% R.rightIso_naturality_snd, reassoc_of% R.rightIso_naturality_fst,
      ← reassoc_of% R.rightIso_assoc, NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc,
      ← Functor.map_comp, μᵣ_associativity]
  leftIso_unit m n := by
    let S := R.toFunctor
    let F₀ := F.functor.toFunctor
    let G₀ := G.functor.toFunctor
    change ((R.leftIso (𝟙_ _) _ _).hom ≫ (S.map (μₗ F₀ (𝟙_ C₁.carrier) m)).app _ ≫
        (S.obj _).map (μₗ G₀ (𝟙_ C₂.carrier) n)) ≫ (S.map (F₀.map (λₗ m).hom)).app _ ≫
          (S.obj _).map (G₀.map (λₗ n).hom) = _
    simp only [Category.assoc, S, NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc,
      ← Functor.map_comp, ← μₗ_unitality, R.leftIso_unit]
    rfl
  rightIso_unit m n := by
    let S := R.toFunctor
    let F₀ := F.functor.toFunctor
    let G₀ := G.functor.toFunctor
    change ((R.rightIso _ _ (𝟙_ _)).hom ≫ (S.map (μᵣ F₀ m (𝟙_ D₁.carrier))).app _ ≫
        (S.obj _).map (μᵣ G₀ n (𝟙_ D₂.carrier))) ≫ (S.map (F₀.map (ρᵣ m).hom)).app _ ≫
          (S.obj _).map (G₀.map (ρᵣ n).hom) = _
    simp only [Category.assoc, S, NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc,
      ← Functor.map_comp, ← μᵣ_unitality, R.rightIso_unit]
    rfl
  leftIso_balance p m a n := by
    let S := R.toFunctor
    let F₀ := F.functor.toFunctor
    let G₀ := G.functor.toFunctor
    let r := (D₁.central.right.obj a).1
    let l := (C₂.central.left.obj a).1
    have hF : p.1 ⊴ₗ δᵣ F₀ m r ≫
        (BimoduleCategory.middle k p.1 (F₀.obj m) r).inv ≫ μₗ F₀ p.1 m ⊵ᵣ r =
        μₗ F₀ p.1 (m ⊙ᵣ r) ≫ F₀.map (BimoduleCategory.middle k p.1 m r).inv ≫
          δᵣ F₀ (p.1 ⊙ₗ m) r := by
      rw [← cancel_mono (μᵣ F₀ (p.1 ⊙ₗ m) r ≫
        F₀.map (BimoduleCategory.middle k p.1 m r).hom)]
      simp [F₀, F.functor.μ_middle, ← MonoidalLeftAction.actionHomRight_comp_assoc,
        ← Functor.map_comp]
    let β : p.2 ⊗ l ≅ l ⊗ p.2 := ((C₂.central.left.obj a).2.β p.2).symm
    have hG : p.2 ⊴ₗ μₗ G₀ l n ≫ μₗ G₀ p.2 (l ⊙ₗ n) ≫
        G₀.map ((αₗ p.2 l n).inv ≫ β.hom ⊵ₗ n ≫ (αₗ l p.2 n).hom) =
        (αₗ p.2 l _).inv ≫ β.hom ⊵ₗ G₀.obj n ≫ (αₗ l p.2 _).hom ≫
          l ⊴ₗ μₗ G₀ p.2 n ≫ μₗ G₀ l (p.2 ⊙ₗ n) := by
      simp only [Functor.map_comp, μₗ_associativity_inv_assoc]
      rw [← μₗ_naturality_left_assoc, μₗ_associativity]
    let b : ∀ x y, (R.toFunctor.obj (x ⊙ᵣ r)).obj y ⟶ (R.toFunctor.obj x).obj (l ⊙ₗ y) :=
      fun x y ↦ (R.balance x a y).hom
    have hl : ∀ {x x' : M'.carrier} (f : x ⟶ x') y,
        (R.toFunctor.map (f ⊵ᵣ r)).app y ≫ b x' y = b x y ≫ (R.toFunctor.map f).app (l ⊙ₗ y) :=
      fun f y ↦ R.balance_naturality_left f a y
    have hr : ∀ x {y y' : N'.carrier} (g : y ⟶ y'),
        (R.toFunctor.obj (x ⊙ᵣ r)).map g ≫ b x y' = b x y ≫ (R.toFunctor.obj x).map (l ⊴ₗ g) :=
      fun x _ _ g ↦ R.balance_naturality_right x a g
    have hb : γ.proj.obj p ⊴ₗ b (F₀.obj m) (G₀.obj n) ≫ (R.leftIso p _ _).hom ≫
        (S.obj _).map ((αₗ p.2 l _).inv ≫ β.hom ⊵ₗ G₀.obj n ≫ (αₗ l p.2 _).hom) =
      (R.leftIso p _ _).hom ≫
        (S.map (BimoduleCategory.middle k p.1 (F₀.obj m) r).inv).app _ ≫
          b (p.1 ⊙ₗ F₀.obj m) (p.2 ⊙ₗ G₀.obj n) := R.leftIso_balance p _ a _
    change γ.proj.obj p ⊴ₗ ((S.map (δᵣ F₀ m r)).app _ ≫ b _ _ ≫
          (S.obj _).map (μₗ G₀ l n)) ≫
        ((R.leftIso p _ _).hom ≫ (S.map (μₗ F₀ p.1 m)).app _ ≫
          (S.obj _).map (μₗ G₀ p.2 (l ⊙ₗ n))) ≫
            (S.obj _).map (G₀.map ((αₗ p.2 l n).inv ≫ β.hom ⊵ₗ n ≫ (αₗ l p.2 n).hom)) =
      ((R.leftIso p _ _).hom ≫ (S.map (μₗ F₀ p.1 (m ⊙ᵣ r))).app _ ≫
          (S.obj _).map (μₗ G₀ p.2 n)) ≫
        (S.map (F₀.map (BimoduleCategory.middle k p.1 m r).inv)).app _ ≫
          (S.map (δᵣ F₀ (p.1 ⊙ₗ m) r)).app _ ≫ b _ _ ≫
            (S.obj _).map (μₗ G₀ l (p.2 ⊙ₗ n))
    simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp, S,
      reassoc_of% R.leftIso_naturality_snd, NatTrans.naturality_assoc, ← Functor.map_comp] at hb ⊢
    rw [hG, ← NatTrans.naturality]
    simp only [Functor.map_comp, Category.assoc] at hb ⊢
    rw [reassoc_of% hb, R.leftIso_naturality_fst_assoc]
    simp only [NatTrans.naturality, NatTrans.naturality_assoc, reassoc_of% hr]
    simp only [← reassoc_of% hl, ← NatTrans.comp_app_assoc, ← Functor.map_comp, hF]
  rightIso_balance m a n q := by
    let S := R.toFunctor
    let F₀ := F.functor.toFunctor
    let G₀ := G.functor.toFunctor
    let r := (D₁.central.right.obj a).1
    let l := (C₂.central.left.obj a).1
    let β : r ⊗ q.1 ≅ q.1 ⊗ r := (D₁.central.right.obj a).2.β q.1
    have hF : δᵣ F₀ m r ⊵ᵣ q.1 ≫ ((αᵣ (F₀.obj m) r q.1).inv ≫ F₀.obj m ⊴ᵣ β.hom ≫
          (αᵣ (F₀.obj m) q.1 r).hom) ≫ μᵣ F₀ m q.1 ⊵ᵣ r =
        μᵣ F₀ (m ⊙ᵣ r) q.1 ≫
          F₀.map ((αᵣ m r q.1).inv ≫ m ⊴ᵣ β.hom ≫ (αᵣ m q.1 r).hom) ≫
            δᵣ F₀ (m ⊙ᵣ q.1) r := by
      rw [← cancel_mono (μᵣ F₀ (m ⊙ᵣ q.1) r), ← cancel_epi (μᵣ F₀ m r ⊵ᵣ q.1)]
      simp [← MonoidalRightAction.comp_actionHomLeft_assoc]
      rw [← μᵣ_naturality_right_assoc, μᵣ_associativity]
    have hG : μₗ G₀ l n ⊵ᵣ q.2 ≫ μᵣ G₀ (l ⊙ₗ n) q.2 ≫
        G₀.map (BimoduleCategory.middle k l n q.2).hom =
        (BimoduleCategory.middle k l (G₀.obj n) q.2).hom ≫ l ⊴ₗ μᵣ G₀ n q.2 ≫
          μₗ G₀ l (n ⊙ᵣ q.2) := G.functor.μ_middle l n q.2
    let b : ∀ x y, (R.toFunctor.obj (x ⊙ᵣ r)).obj y ⟶ (R.toFunctor.obj x).obj (l ⊙ₗ y) :=
      fun x y ↦ (R.balance x a y).hom
    have hl : ∀ {x x' : M'.carrier} (f : x ⟶ x') y,
        (R.toFunctor.map (f ⊵ᵣ r)).app y ≫ b x' y = b x y ≫ (R.toFunctor.map f).app (l ⊙ₗ y) :=
      fun f y ↦ R.balance_naturality_left f a y
    have hr : ∀ x {y y' : N'.carrier} (g : y ⟶ y'),
        (R.toFunctor.obj (x ⊙ᵣ r)).map g ≫ b x y' = b x y ≫ (R.toFunctor.obj x).map (l ⊴ₗ g) :=
      fun x _ _ g ↦ R.balance_naturality_right x a g
    have hb : b (F₀.obj m) (G₀.obj n) ⊵ᵣ γ'.proj.obj q ≫ (R.rightIso _ _ q).hom ≫
        (S.obj _).map (BimoduleCategory.middle k l (G₀.obj n) q.2).hom =
      (R.rightIso _ _ q).hom ≫
        (S.map ((αᵣ (F₀.obj m) r q.1).inv ≫ F₀.obj m ⊴ᵣ β.hom ≫
          (αᵣ (F₀.obj m) q.1 r).hom)).app _ ≫
          b (F₀.obj m ⊙ᵣ q.1) (G₀.obj n ⊙ᵣ q.2) := R.rightIso_balance _ a _ q
    change ((S.map (δᵣ F₀ m r)).app _ ≫ b _ _ ≫ (S.obj _).map (μₗ G₀ l n)) ⊵ᵣ γ'.proj.obj q ≫
        ((R.rightIso _ _ q).hom ≫ (S.map (μᵣ F₀ m q.1)).app _ ≫
          (S.obj _).map (μᵣ G₀ (l ⊙ₗ n) q.2)) ≫
            (S.obj _).map (G₀.map (BimoduleCategory.middle k l n q.2).hom) =
      ((R.rightIso _ _ q).hom ≫ (S.map (μᵣ F₀ (m ⊙ᵣ r) q.1)).app _ ≫
          (S.obj _).map (μᵣ G₀ n q.2)) ≫
        (S.map (F₀.map ((αᵣ m r q.1).inv ≫ m ⊴ᵣ β.hom ≫ (αᵣ m q.1 r).hom))).app _ ≫
          (S.map (δᵣ F₀ (m ⊙ᵣ q.1) r)).app _ ≫ b _ _ ≫
            (S.obj _).map (μₗ G₀ l (n ⊙ᵣ q.2))
    simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft, S,
      reassoc_of% R.rightIso_naturality_snd, NatTrans.naturality_assoc,
      ← Functor.map_comp (R.toFunctor.obj _)] at hb ⊢
    rw [hG, ← NatTrans.naturality]
    simp only [Functor.map_comp (R.toFunctor.obj _), Category.assoc] at hb ⊢
    rw [reassoc_of% hb, R.rightIso_naturality_fst_assoc]
    simp only [NatTrans.naturality, NatTrans.naturality_assoc, reassoc_of% hr]
    simp only [← reassoc_of% hl, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
        Category.assoc] at hF ⊢
    rw [hF]
  actions_commute p m n q := by
    let F₀ := F.functor.toFunctor
    let G₀ := G.functor.toFunctor
    change ((R.leftIso p _ _).hom ≫ (R.toFunctor.map (μₗ F₀ p.1 m)).app _ ≫
          (R.toFunctor.obj _).map (μₗ G₀ p.2 n)) ⊵ᵣ γ'.proj.obj q ≫
        ((R.rightIso _ _ q).hom ≫ (R.toFunctor.map (μᵣ F₀ (p.1 ⊙ₗ m) q.1)).app _ ≫
          (R.toFunctor.obj _).map (μᵣ G₀ (p.2 ⊙ₗ n) q.2)) ≫
          (R.toFunctor.map (F₀.map (BimoduleCategory.middle k p.1 m q.1).hom)).app _ ≫
            (R.toFunctor.obj _).map (G₀.map (BimoduleCategory.middle k p.2 n q.2).hom) =
      (BimoduleCategory.middle k (γ.proj.obj p) _ (γ'.proj.obj q)).hom ≫
        γ.proj.obj p ⊴ₗ ((R.rightIso _ _ q).hom ≫ (R.toFunctor.map (μᵣ F₀ m q.1)).app _ ≫
          (R.toFunctor.obj _).map (μᵣ G₀ n q.2)) ≫
        (R.leftIso p _ _).hom ≫ (R.toFunctor.map (μₗ F₀ p.1 _)).app _ ≫
          (R.toFunctor.obj _).map (μₗ G₀ p.2 _)
    simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft,
      MonoidalLeftAction.actionHomRight_comp, reassoc_of% R.rightIso_naturality_snd,
      reassoc_of% R.rightIso_naturality_fst, reassoc_of% R.leftIso_naturality_snd,
      reassoc_of% R.leftIso_naturality_fst, ← reassoc_of% R.actions_commute,
      NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp, F₀, G₀,
      F.functor.μ_middle, G.functor.μ_middle]
  leftIso_middle a m n := by
    let c := (C₁.central.right.obj a).1
    let r := (D₁.central.right.obj a).1
    let l := (C₂.central.left.obj a).1
    refine left_middle_aux
      ((R.toFunctor.map (F.functor.toFunctor.map (M.centeredRight.iso a m).hom)).naturality
        (G.functor.toFunctor.map (λₗ n).hom)).symm
      (R.pullback_leftIso_fst F G c m n) ?_
      ((R.toFunctor.map (M'.centeredRight.iso a _).hom).naturality _).symm
      (R.pullback_leftIso_snd F G l m n) (R.leftIso_middle a _ _)
    have hF : μₗ F.functor.toFunctor c m ≫
        F.functor.toFunctor.map (M.centeredRight.iso a m).hom ≫ δᵣ F.functor.toFunctor m r =
        (M'.centeredRight.iso a (F.functor.toFunctor.obj m)).hom := by
      rw [reassoc_of% (F.centered_right a m)]
      simp [r]
    exact ((congrArg (_ ≫ ·) (congr_app (R.toFunctor.map_comp _ _) _).symm).trans
      (congr_app (R.toFunctor.map_comp _ _) _).symm).trans
        (congrArg (fun t ↦ (R.toFunctor.map t).app _) hF)
  rightIso_middle a m n := by
    let d := (D₂.central.left.obj a).1
    let r := (D₁.central.right.obj a).1
    refine right_middle_aux (R.pullback_rightIso_fst F G r m n) ?_ ?_
      (R.pullback_rightIso_snd F G d m n) (R.rightIso_middle a _ _)
    · refine (congr_app (R.toFunctor.map_comp _ _) _).symm.trans ?_
      refine (congrArg (fun t ↦ (R.toFunctor.map t).app _)
        (Functor.RightLinear.μᵣIso F.functor.toFunctor m r).hom_inv_id).trans ?_
      exact congr_app (R.toFunctor.map_id _) _
    · exact ((R.toFunctor.obj _).map_comp _ _).symm.trans
        ((congrArg _ (G.centered_left a n)).trans ((R.toFunctor.obj _).map_comp _ _))

variable {R}

/-- Pulling back along centred bimodule functors preserves compatibility. -/
theorem IsCompatible.pullback (hR : R.IsCompatible) : (R.pullback F G).IsCompatible where
  centeredLeft a m n := by
    let c := (C₁.central.left.obj a).1
    let d := (D₁.central.left.obj a).1
    let P := (R.pullback F G).toFunctor
    have hF := congrArg (fun t ↦ (R.toFunctor.map t).app (G.functor.toFunctor.obj n))
      (F.centered_left a m)
    simp only [Functor.map_comp, NatTrans.comp_app] at hF
    refine (congrArg (fun t ↦ (Z.centeredLeft.iso a _).hom ≫ _ ⊴ᵣ γ'.leftIso.hom.app a ≫ t)
      (R.pullback_rightIso_fst F G d m n)).trans ?_
    refine (comp₄_comp (hR.centeredLeft a _ _) _).trans ?_
    refine congrArg (fun t ↦ γ.leftIso.hom.app a ⊵ₗ _ ≫ t) (Eq.trans ?_
      (congrArg (fun t ↦ ((R.pullback F G).leftIso (c, 𝟙_ C₂.carrier) m n).hom ≫ t)
        ((P.map (M.centeredLeft.iso a m).hom).naturality (λₗ n).hom)))
    refine Eq.trans ?_
      ((congrArg (· ≫ _) (R.pullback_leftIso_fst F G c m n).symm).trans (Category.assoc _ _ _))
    refine Eq.trans (congrArg _ ?_) (Category.assoc _ _ _).symm
    refine Eq.trans ?_ ((congrArg (fun t ↦ (R.toFunctor.obj (c ⊙ₗ F.functor.toFunctor.obj m)).map
        (λₗ (G.functor.toFunctor.obj n)).hom ≫ t) hF.symm).trans
      (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
    exact ((R.toFunctor.map (M'.centeredLeft.iso a _).hom).naturality _).symm
  centeredRight e m n := by
    let c := (C₂.central.right.obj e).1
    let d := (D₂.central.right.obj e).1
    let P := (R.pullback F G).toFunctor
    have hG := congrArg (R.toFunctor.obj (F.functor.toFunctor.obj m)).map (G.centered_right e n)
    simp only [Functor.map_comp] at hG
    refine (congrArg (fun t ↦ (Z.centeredRight.iso e _).hom ≫ _ ⊴ᵣ γ'.rightIso.hom.app e ≫ t)
      (R.pullback_rightIso_snd F G d m n)).trans ?_
    refine (comp₄_comp (hR.centeredRight e _ _) _).trans ?_
    refine congrArg (fun t ↦ γ.rightIso.hom.app e ⊵ₗ _ ≫ t) (Eq.trans ?_
      (congrArg (fun t ↦ ((R.pullback F G).leftIso (𝟙_ C₁.carrier, c) m n).hom ≫ t)
        ((P.map (λₗ m).hom).naturality (N.centeredRight.iso e n).hom).symm))
    refine Eq.trans ?_
      ((congrArg (· ≫ _) (R.pullback_leftIso_snd F G c m n).symm).trans (Category.assoc _ _ _))
    refine Eq.trans (congrArg _ ?_) (Category.assoc _ _ _).symm
    refine Eq.trans ?_ ((congrArg (fun t ↦ (R.toFunctor.map (λₗ
        (F.functor.toFunctor.obj m)).hom).app (c ⊙ₗ G.functor.toFunctor.obj n) ≫ t) hG.symm).trans
      (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
    exact (R.toFunctor.map (λₗ (F.functor.toFunctor.obj m)).hom).naturality _

end ComponentwiseBalancedFunctor

end Canon
