import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.InducedModule.Left
import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraComposite.Induced
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleActions
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Induced.Componentwise
import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleComposition

/-!
# Horizontal composites with an identity as induced modules

For a centred bimodule `M` from `C₁` to `D₁`, a horizontal composite of `M` with the identity
bimodule of `D` is, as a left module category over a composite of `C₁` and `D`, induced from `M`
along the inclusion of `C₁`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6 and Section 4.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

attribute [local instance] CenteredBimodule.outerRightAction CenteredBimodule.outerLeftAction

variable {k : Type w} [CommRing k] {A₁ A₂ A₃ : BraidedTensorCat.{w, v, u} k}

namespace ComponentwiseBalancedFunctor

variable {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
  {γ : CentralAlgebraComposition C₁ C₂ X} {γ' : CentralAlgebraComposition D₁ D₂ Y}
  {M : CenteredBimodule C₁ D₁} {N : CenteredBimodule C₂ D₂} {Z : CenteredBimodule X Y}
  (R : ComponentwiseBalancedFunctor γ γ' M N Z)

theorem flipObjLeftLinear_assoc (c c' : C₁.carrier) (m : M.carrier) (x : N.carrier) :
    ((R.leftIso (c ⊗ c', 𝟙_ C₂.carrier) m x).hom ≫
        (R.toFunctor.obj ((c ⊗ c') ⊙ₗ m)).map (λₗ x).hom) ≫
        (R.toFunctor.map (αₗ c c' m).hom).app x =
      ((γ.proj.map ((𝟙 (c ⊗ c') ×ₘ (λ_ (𝟙_ C₂.carrier)).inv) :
          (c ⊗ c', 𝟙_ C₂.carrier) ⟶ (c, 𝟙_ C₂.carrier) ⊗ (c', 𝟙_ C₂.carrier)) ≫
          δ γ.proj (c, 𝟙_ C₂.carrier) (c', 𝟙_ C₂.carrier)) ⊵ₗ (R.toFunctor.obj m).obj x ≫
          (αₗ _ _ _).hom) ≫
        γ.proj.obj (c, 𝟙_ C₂.carrier) ⊴ₗ ((R.leftIso (c', 𝟙_ C₂.carrier) m x).hom ≫
          (R.toFunctor.obj (c' ⊙ₗ m)).map (λₗ x).hom) ≫
        (R.leftIso (c, 𝟙_ C₂.carrier) (c' ⊙ₗ m) x).hom ≫
          (R.toFunctor.obj (c ⊙ₗ c' ⊙ₗ m)).map (λₗ x).hom := by
  have hn := R.leftIso_naturality ((𝟙 (c ⊗ c') ×ₘ (λ_ (𝟙_ C₂.carrier)).inv) :
    (c ⊗ c', 𝟙_ C₂.carrier) ⟶ (c, 𝟙_ C₂.carrier) ⊗ (c', 𝟙_ C₂.carrier)) (𝟙 m) (𝟙 x)
  simp at hn
  simp only [MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.comp_actionHomLeft,
    Category.assoc]
  rw [R.leftIso_naturality_snd_assoc,
    ← reassoc_of% (R.leftIso_assoc (c, 𝟙_ C₂.carrier) (c', 𝟙_ C₂.carrier) m x)]
  erw [reassoc_of% hn]
  have key : ∀ {F G : N.carrier ⥤ Z.carrier} (t : F ⟶ G) {a₀ a₁ a₂ a₃ a₄ : N.carrier}
      {f₁ : a₀ ⟶ a₁} {f₂ : a₁ ⟶ a₂} {f₃ : a₂ ⟶ a₃} {f₄ : a₃ ⟶ a₄} {g : a₀ ⟶ a₄},
      f₁ ≫ f₂ ≫ f₃ ≫ f₄ = g →
        F.map g ≫ t.app a₄ = F.map f₁ ≫ t.app a₁ ≫ G.map f₂ ≫ G.map f₃ ≫ G.map f₄ :=
    by intro F G t a₀ a₁ a₂ a₃ a₄ f₁ f₂ f₃ f₄ g h; subst h; simp
  refine congrArg (_ ≫ ·) (key _ ?_)
  simp
  rw [← MonoidalLeftAction.leftUnitor_actionHom_assoc,
    ← MonoidalLeftAction.comp_actionHomLeft_assoc, Iso.inv_hom_id,
    MonoidalLeftAction.id_actionHomLeft, Category.id_comp]

/-- Fixing an object of the second factor is linear over the first algebra. -/
@[instance_reducible]
noncomputable def flipObjLeftLinear (x : N.carrier) :
    letI := restrictLeftAction (inclLeft C₁.carrier C₂.carrier ⋙ γ.proj) Z.carrier
    (R.toFunctor.flip.obj x).LeftLinear C₁.carrier :=
  letI := restrictLeftAction (inclLeft C₁.carrier C₂.carrier ⋙ γ.proj) Z.carrier
  leftLinearOfIso (fun c m ↦ R.leftIso (c, 𝟙_ C₂.carrier) m x ≪≫
      (R.toFunctor.obj (c ⊙ₗ m)).mapIso (λₗ x))
    (fun {c c'} f m ↦ by
      change γ.proj.map (f ×ₘ 𝟙 (𝟙_ C₂.carrier)) ⊵ₗ (R.toFunctor.obj m).obj x ≫
          (R.leftIso (c', 𝟙_ C₂.carrier) m x).hom ≫ (R.toFunctor.obj (c' ⊙ₗ m)).map (λₗ x).hom =
        ((R.leftIso (c, 𝟙_ C₂.carrier) m x).hom ≫ (R.toFunctor.obj (c ⊙ₗ m)).map (λₗ x).hom) ≫
          (R.toFunctor.map (f ⊵ₗ m)).app x
      have h := R.leftIso_naturality (f ×ₘ 𝟙 (𝟙_ C₂.carrier) :
        (c, 𝟙_ C₂.carrier) ⟶ (c', 𝟙_ C₂.carrier)) (𝟙 m) (𝟙 x)
      simp at h
      rw [reassoc_of% h, Category.assoc]
      simp)
    (fun c {m m'} g ↦ by
      change γ.proj.obj (c, 𝟙_ C₂.carrier) ⊴ₗ (R.toFunctor.map g).app x ≫
          (R.leftIso (c, 𝟙_ C₂.carrier) m' x).hom ≫ (R.toFunctor.obj (c ⊙ₗ m')).map (λₗ x).hom =
        ((R.leftIso (c, 𝟙_ C₂.carrier) m x).hom ≫ (R.toFunctor.obj (c ⊙ₗ m)).map (λₗ x).hom) ≫
          (R.toFunctor.map (c ⊴ₗ g)).app x
      rw [R.leftIso_naturality_fst_assoc, Category.assoc]
      simp)
    (fun c c' m ↦ by
      change ((R.leftIso (c ⊗ c', 𝟙_ C₂.carrier) m x).hom ≫
            (R.toFunctor.obj ((c ⊗ c') ⊙ₗ m)).map (λₗ x).hom) ≫
          (R.toFunctor.map (αₗ c c' m).hom).app x =
        (δ (inclLeft C₁.carrier C₂.carrier ⋙ γ.proj) c c' ⊵ₗ (R.toFunctor.obj m).obj x ≫
            (αₗ _ _ _).hom) ≫
          γ.proj.obj (c, 𝟙_ C₂.carrier) ⊴ₗ ((R.leftIso (c', 𝟙_ C₂.carrier) m x).hom ≫
            (R.toFunctor.obj (c' ⊙ₗ m)).map (λₗ x).hom) ≫
          (R.leftIso (c, 𝟙_ C₂.carrier) (c' ⊙ₗ m) x).hom ≫
            (R.toFunctor.obj (c ⊙ₗ c' ⊙ₗ m)).map (λₗ x).hom
      have hδ : δ (inclLeft C₁.carrier C₂.carrier) c c' =
          (𝟙 (c ⊗ c') ×ₘ (λ_ (𝟙_ C₂.carrier)).inv) := Prod.ext (by simp) (by simp; rfl)
      rw [comp_δ, hδ]
      exact R.flipObjLeftLinear_assoc c c' m x)
    (fun m ↦ by
      change η (inclLeft C₁.carrier C₂.carrier ⋙ γ.proj) ⊵ₗ _ ≫ (λₗ _).hom =
        ((R.leftIso (𝟙_ C₁.carrier, 𝟙_ C₂.carrier) m x).hom ≫
          (R.toFunctor.obj (𝟙_ C₁.carrier ⊙ₗ m)).map (λₗ x).hom) ≫
            (R.toFunctor.map (λₗ m).hom).app x
      have hη : η (inclLeft C₁.carrier C₂.carrier) = 𝟙 _ := Prod.ext (by simp) (by simp; rfl)
      rw [comp_η, hη]
      erw [CategoryTheory.Functor.map_id]
      erw [Category.id_comp, ← R.leftIso_unit m x]
      rw [Category.assoc, NatTrans.naturality]
      rfl)

end ComponentwiseBalancedFunctor

namespace HorizontalComposition

variable {C₁ D₁ : CentralAlgebra A₁ A₂} {M : CenteredBimodule C₁ D₁}

section

variable {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
  {γ : CentralAlgebraComposition C₁ C₂ X} {γ' : CentralAlgebraComposition D₁ D₂ Y}
  {N : CenteredBimodule C₂ D₂} {Z : CenteredBimodule X Y}

private theorem square {V : Type*} [Category V] {a b c d e f g : V} {p : a ⟶ b} {q : b ⟶ c}
    {l : c ⟶ d} {r' : d ⟶ e} {q₀ : a ⟶ f} {l₀ : f ⟶ g} {t : g ⟶ d} {u : V}
    {v : u ⟶ e} {ρ : g ⟶ u} (h : p ≫ q ≫ l = (q₀ ≫ l₀) ≫ t) (h' : t ≫ r' = ρ ≫ v) :
    p ≫ q ≫ l ≫ r' = (q₀ ≫ l₀ ≫ ρ) ≫ v := by
  rw [← Category.assoc q, ← Category.assoc p, h]
  simp [h']

private theorem key_square {V : Type*} [Category V]
    {x a b c e f f' g g' h u v y z : V} {P : x ⟶ a} {α : a ⟶ b} {K : b ⟶ c} {l : c ⟶ e}
    {lam : e ⟶ f} {ρ₁ : f ⟶ f'} {σ : f ⟶ g} {σ' : f' ⟶ g'} {ρ₂ : g ⟶ g'} {B : g ⟶ h}
    {B' : g' ⟶ u} {ρ₃ : h ⟶ u} {τ : u ⟶ z} {l' : x ⟶ v} {lam' : v ⟶ y} {W : y ⟶ h}
    {ρ₀ : y ⟶ z}
    (hk : P ≫ α ≫ K ≫ l ≫ lam ≫ σ ≫ B = l' ≫ lam' ≫ W) (hσ : ρ₁ ≫ σ' = σ ≫ ρ₂)
    (hB : ρ₂ ≫ B' = B ≫ ρ₃) (hW : W ≫ ρ₃ ≫ τ = ρ₀) :
    (P ≫ α ≫ K) ≫ (l ≫ lam ≫ ρ₁) ≫ σ' ≫ B' ≫ τ = l' ≫ lam' ≫ ρ₀ := by
  simp only [Category.assoc]
  rw [reassoc_of% hσ, reassoc_of% hB, reassoc_of% hk, hW]

/-- Acting on the images of `M` agrees with the balancing, read along the centred structures. -/
theorem inducedLeft_balance
    (n : HorizontalComposition γ γ' M N Z) (d : C₂.carrier) (b : A₂.carrier) (m : M.carrier)
    (x : N.carrier) :
    ((δ (inclRight C₁.carrier C₂.carrier ⋙ γ.proj) d (C₂.leftFunctor.obj b) ≫
          γ.proj.obj (𝟙_ C₁.carrier, d) ◁ γ.middle.inv.app b) ⊵ₗ
            (n.toFunctor.obj m).obj x) ≫
        (αₗ _ _ _).hom ≫
        γ.proj.obj (𝟙_ C₁.carrier, d) ⊴ₗ
          ((n.leftIso ((C₁.central.right.obj b).1, 𝟙_ C₂.carrier) m x).hom ≫
            (n.toFunctor.obj ((C₁.central.right.obj b).1 ⊙ₗ m)).map (λₗ x).hom) ≫
        (n.leftIso (𝟙_ C₁.carrier, d) ((C₁.central.right.obj b).1 ⊙ₗ m) x).hom ≫
          (n.toFunctor.map (λₗ ((C₁.central.right.obj b).1 ⊙ₗ m)).hom).app (d ⊙ₗ x) ≫
        (n.toFunctor.map (M.centeredRight.iso b m).hom).app (d ⊙ₗ x) ≫
          (n.balance m b (d ⊙ₗ x)).hom =
      (n.leftIso (𝟙_ C₁.carrier, d ⊗ (C₂.central.left.obj b).1) m x).hom ≫
        (n.toFunctor.map (λₗ m).hom).app _ ≫
          (n.toFunctor.obj m).map (((C₂.central.left.obj b).2.β d).inv ⊵ₗ x ≫ (αₗ _ _ x).hom) := by
  let p : C₁.carrier × C₂.carrier := (𝟙_ C₁.carrier, d)
  let L := (C₂.central.left.obj b).1
  let R := (C₁.central.right.obj b).1
  let S := (D₁.central.right.obj b).1
  let q : C₁.carrier × C₂.carrier := (R, 𝟙_ C₂.carrier)
  let q' : C₁.carrier × C₂.carrier := (𝟙_ C₁.carrier, L)
  let σ : R ⊙ₗ m ⟶ m ⊙ᵣ S := (M.centeredRight.iso b m).hom
  let mid : γ.proj.obj q' ⟶ γ.proj.obj q := γ.middle.inv.app b
  let bal (m' : M.carrier) (y : N.carrier) :
      (n.toFunctor.obj (m' ⊙ᵣ S)).obj y ≅ (n.toFunctor.obj m').obj (L ⊙ₗ y) := n.balance m' b y
  -- the middle isomorphism acts by the centred structure and the balancing
  have h₁ : mid ⊵ₗ (n.toFunctor.obj m).obj x ≫ (n.leftIso q m x).hom ≫
      (n.toFunctor.obj (R ⊙ₗ m)).map (λₗ x).hom ≫ (n.toFunctor.map σ).app x =
      (n.leftIso q' m x).hom ≫ (n.toFunctor.map (λₗ m).hom).app (L ⊙ₗ x) ≫
        (bal m x).inv := by
    have aux : ∀ {a a' c c' e z : Z.carrier} (u : a ≅ a') (v : z ≅ e) {l : a ⟶ c} {r : a' ⟶ e}
        {s : c ⟶ c'} {t : c' ⟶ z} {t' : c ⟶ z}, l ≫ s ≫ t ≫ v.hom = u.hom ≫ r → t' = s ≫ t →
        u.inv ≫ l ≫ t' = r ≫ v.inv := by
      intro a a' c c' e z u v l r s t t' h ht
      rw [ht, Iso.inv_comp_eq, ← reassoc_of% h]
      simp
    exact (aux ((MonoidalLeftAction.actionRight _ ((n.toFunctor.obj m).obj x)).mapIso
      (γ.middle.app b)) (bal m x) (n.leftIso_middle b m x)
      ((n.toFunctor.map σ).naturality (λₗ x).hom)).trans (Category.assoc _ _ _)
  -- acting on the balancing
  have h₂ : γ.proj.obj p ⊴ₗ (bal m x).inv ≫ (n.leftIso p (m ⊙ᵣ S) x).hom =
      (n.leftIso p m (L ⊙ₗ x)).hom ≫ (n.toFunctor.obj (𝟙_ C₁.carrier ⊙ₗ m)).map
        ((αₗ d L x).inv ≫ ((C₂.central.left.obj b).2.β d).inv ⊵ₗ x ≫ (αₗ L d x).hom) ≫
        (bal (𝟙_ C₁.carrier ⊙ₗ m) (d ⊙ₗ x)).inv ≫
        (n.toFunctor.map (BimoduleCategory.middle k (𝟙_ C₁.carrier) m S).hom).app (d ⊙ₗ x) := by
    have aux : ∀ {a a' z c d' y : Z.carrier} (u : a ≅ a') (v : z ≅ c) (μ : y ≅ z) {l : a' ⟶ d'}
        {w : d' ⟶ c} {l' : a ⟶ y}, u.hom ≫ l ≫ w = l' ≫ μ.hom ≫ v.hom →
        u.inv ≫ l' = l ≫ w ≫ v.inv ≫ μ.inv := by
      intro a a' z c d' y u v μ l w l' h
      rw [Iso.inv_comp_eq, reassoc_of% h]
      simp
    exact aux ((MonoidalLeftAction.actionLeft _ (γ.proj.obj p)).mapIso (bal m x))
      (bal (𝟙_ C₁.carrier ⊙ₗ m) (d ⊙ₗ x))
      ((n.toFunctor.mapIso (BimoduleCategory.middle k (𝟙_ C₁.carrier) m S).symm).app (d ⊙ₗ x))
      (n.leftIso_balance p m b x)
  -- the monoidal structure of the projection
  let e₀ : ((𝟙_ C₁.carrier, d ⊗ L) : C₁.carrier × C₂.carrier) ⟶ p ⊗ q' :=
    (λ_ (𝟙_ C₁.carrier)).inv ×ₘ 𝟙 _
  have hδ : δ (inclRight C₁.carrier C₂.carrier ⋙ γ.proj) d L =
      γ.proj.map e₀ ≫ δ γ.proj p q' := by
    rw [comp_δ]
    refine congrArg (γ.proj.map · ≫ _) (Prod.ext (by simp [e₀]; rfl) (by simp [e₀]))
  have hn := n.leftIso_naturality e₀ (𝟙 m) (𝟙 x)
  simp [e₀] at hn
  change ((δ (inclRight C₁.carrier C₂.carrier ⋙ γ.proj) d L :
      γ.proj.obj (𝟙_ C₁.carrier, d ⊗ L) ⟶ γ.proj.obj p ⊗ γ.proj.obj q') ≫
      γ.proj.obj p ◁ mid) ⊵ₗ (n.toFunctor.obj m).obj x ≫
    (αₗ (γ.proj.obj p) (γ.proj.obj q) _).hom ≫
    γ.proj.obj p ⊴ₗ ((n.leftIso q m x).hom ≫ (n.toFunctor.obj (R ⊙ₗ m)).map (λₗ x).hom) ≫
    (n.leftIso p (R ⊙ₗ m) x).hom ≫ (n.toFunctor.map (λₗ (R ⊙ₗ m)).hom).app (d ⊙ₗ x) ≫
      (n.toFunctor.map σ).app (d ⊙ₗ x) ≫ (bal m (d ⊙ₗ x)).hom = _
  have hl : (n.toFunctor.map (λₗ (R ⊙ₗ m)).hom).app (d ⊙ₗ x) ≫
      (n.toFunctor.map σ).app (d ⊙ₗ x) = (n.toFunctor.map (𝟙_ C₁.carrier ⊴ₗ σ)).app (d ⊙ₗ x) ≫
        (n.toFunctor.map (λₗ (m ⊙ᵣ S)).hom).app (d ⊙ₗ x) := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, ← NatTrans.comp_app, ← Functor.map_comp,
      MonoidalLeftAction.actionUnitIso_hom_naturality]
  rw [hδ]
  change ((γ.proj.map e₀ ≫ δ γ.proj p q') ≫ γ.proj.obj p ◁ mid) ⊵ₗ
    (n.toFunctor.obj m).obj x ≫
    (αₗ (γ.proj.obj p) (γ.proj.obj q) _).hom ≫
    γ.proj.obj p ⊴ₗ ((n.leftIso q m x).hom ≫ (n.toFunctor.obj (R ⊙ₗ m)).map (λₗ x).hom) ≫
    (n.leftIso p (R ⊙ₗ m) x).hom ≫ (n.toFunctor.map (λₗ (R ⊙ₗ m)).hom).app (d ⊙ₗ x) ≫
      (n.toFunctor.map σ).app (d ⊙ₗ x) ≫ (bal m (d ⊙ₗ x)).hom = _
  rw [reassoc_of% hl, ← n.leftIso_naturality_fst_assoc p σ x,
    MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
  simp only [MonoidalLeftAction.whiskerLeft_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc]
  simp only [← MonoidalLeftAction.actionHomRight_comp_assoc, Category.assoc]
  erw [h₁]
  simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [reassoc_of% h₂]
  have ht : (n.toFunctor.map (BimoduleCategory.middle k (𝟙_ C₁.carrier) m S).hom).app (d ⊙ₗ x) ≫
      (n.toFunctor.map (λₗ (m ⊙ᵣ S)).hom).app (d ⊙ₗ x) =
        (n.toFunctor.map ((λₗ m).hom ⊵ᵣ S)).app (d ⊙ₗ x) := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, BimoduleCategory.triangle_left]
  rw [reassoc_of% ht]
  rw [show (n.toFunctor.map ((λₗ m).hom ⊵ᵣ S)).app (d ⊙ₗ x) ≫ (bal m (d ⊙ₗ x)).hom =
      (bal (𝟙_ C₁.carrier ⊙ₗ m) (d ⊙ₗ x)).hom ≫ (n.toFunctor.map (λₗ m).hom).app (L ⊙ₗ d ⊙ₗ x)
    from n.balance_naturality_left (λₗ m).hom b (d ⊙ₗ x), Iso.inv_hom_id_assoc]
  rw [reassoc_of% (n.leftIso_naturality_fst p (λₗ m).hom (L ⊙ₗ x))]
  simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
  rw [
    ← reassoc_of% (n.leftIso_assoc p q' m x)]
  erw [reassoc_of% hn]
  have aux : ∀ {F₀ F₁ F₂ F₃ F₄ : N.carrier ⥤ Z.carrier} (t₁ : F₀ ⟶ F₁) (t₂ : F₁ ⟶ F₂)
      (t₃ : F₂ ⟶ F₃) (t₄ : F₃ ⟶ F₄) {t : F₀ ⟶ F₄} {a b c : N.carrier} {f : a ⟶ b} {g : b ⟶ c}
      {e : a ⟶ c}, t₁ ≫ t₂ ≫ t₃ ≫ t₄ = t → f ≫ g = e →
      t₁.app a ≫ t₂.app a ≫ F₂.map f ≫ t₃.app b ≫ F₃.map g ≫ t₄.app c = t.app a ≫ F₄.map e := by
    intro F₀ F₁ F₂ F₃ F₄ t₁ t₂ t₃ t₄ t a b c f g e ht he
    subst ht he
    simp
  refine congrArg (_ ≫ ·) (aux _ _ _ _ ?_ (Iso.hom_inv_id_assoc _ _))
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  refine congrArg n.toFunctor.map ?_
  change _ ≫ (αₗ (𝟙_ C₁.carrier) (𝟙_ C₁.carrier) m).hom ≫ 𝟙_ C₁.carrier ⊴ₗ (λₗ m).hom ≫ _ = _
  rw [← MonoidalLeftAction.actionUnitIso_hom_naturality,
    ← MonoidalLeftAction.leftUnitor_actionHom_assoc,
    ← MonoidalLeftAction.comp_actionHomLeft_assoc, Iso.inv_hom_id,
    MonoidalLeftAction.id_actionHomLeft, Category.id_comp]

/-- The comparison with the balanced functor is natural in the object of `M`. -/
theorem inducedLeft_naturality_fst
    (n : HorizontalComposition γ γ' M N Z) (d : C₂.carrier) {m m' : M.carrier} (f : m ⟶ m')
    (x : N.carrier) :
    γ.proj.obj (𝟙_ C₁.carrier, d) ⊴ₗ (n.toFunctor.map f).app x ≫
        (n.leftIso (𝟙_ C₁.carrier, d) m' x).hom ≫ (n.toFunctor.map (λₗ m').hom).app (d ⊙ₗ x) =
      ((n.leftIso (𝟙_ C₁.carrier, d) m x).hom ≫ (n.toFunctor.map (λₗ m).hom).app (d ⊙ₗ x)) ≫
        (n.toFunctor.map f).app (d ⊙ₗ x) := by
  rw [n.leftIso_naturality_fst_assoc, Category.assoc, ← NatTrans.comp_app, ← NatTrans.comp_app,
    ← Functor.map_comp, ← Functor.map_comp, MonoidalLeftAction.actionUnitIso_hom_naturality]

/-- The comparison with the balanced functor is natural in the object of the acting algebra. -/
theorem inducedLeft_naturality_snd
    (n : HorizontalComposition γ γ' M N Z) {d d' : C₂.carrier} (f : d ⟶ d') (m : M.carrier)
    (x : N.carrier) :
    γ.proj.map ((𝟙 (𝟙_ C₁.carrier) ×ₘ f) : (𝟙_ C₁.carrier, d) ⟶ (𝟙_ C₁.carrier, d')) ⊵ₗ
          (n.toFunctor.obj m).obj x ≫
        (n.leftIso (𝟙_ C₁.carrier, d') m x).hom ≫ (n.toFunctor.map (λₗ m).hom).app (d' ⊙ₗ x) =
      ((n.leftIso (𝟙_ C₁.carrier, d) m x).hom ≫ (n.toFunctor.map (λₗ m).hom).app (d ⊙ₗ x)) ≫
        (n.toFunctor.obj m).map (f ⊵ₗ x) := by
  have h := n.leftIso_naturality ((𝟙 (𝟙_ C₁.carrier) ×ₘ f) :
    (𝟙_ C₁.carrier, d) ⟶ (𝟙_ C₁.carrier, d')) (𝟙 m) (𝟙 x)
  simp at h
  rw [reassoc_of% h, Category.assoc, NatTrans.naturality]

end

variable {D : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
  {γ : CentralAlgebraComposition C₁ D X} {γ' : CentralAlgebraComposition D₁ D Y}
  {Z : CenteredBimodule X Y} (n : HorizontalComposition γ γ' M D.identityBimodule Z)

/-- A horizontal composite with an identity bimodule is induced from the other bimodule. -/
theorem isBalancedDeligneKellyProduct_inducedLeft :
    letI := MonoidalCategory.selRightfAction X.carrier
    letI := restrictRightAction (inclLeft C₁.carrier D.carrier ⋙ γ.proj) X.carrier
    ((BalancedFunctor.ofLeftAction
        (fun x ↦ (Z.toTensorCatBimodule.isCocontinuousLinear_left x).isRightExactLinear)
        fun z ↦ (Z.toTensorCatBimodule.isCocontinuousLinear_left' z).isRightExactLinear
      ).restrictAlongRight (inclLeft C₁.carrier D.carrier ⋙ γ.proj)
        (n.toFunctor.flip.obj (𝟙_ D.carrier))
        (n.toComponentwiseBalancedFunctor.flipObjLeftLinear (𝟙_ D.carrier))
        (n.rightExactLinear_right (𝟙_ D.carrier))).IsBalancedDeligneKellyProduct := by
  let := MonoidalCategory.selRightfAction X.carrier
  let := MonoidalCategory.selRightfAction D.carrier
  let := MonoidalCategory.selfLeftAction C₁.carrier
  let := MonoidalCategory.selfLeftAction D.carrier
  let g := inclLeft C₁.carrier D.carrier ⋙ γ.proj
  let := restrictRightAction g X.carrier
  let := restrictRightAction D.leftFunctor D.carrier
  let := restrictLeftAction D.leftFunctor D.carrier
  let := restrictLeftAction C₁.rightFunctor C₁.carrier
  let := restrictLeftAction C₁.rightFunctor M.carrier
  let XX := X.toTensorCat.regularBimodule
  have := X.toPresentableLinearCategory.isLocallyPresentable
  have := n.universal.isLocallyPresentable
  have hj := n.universal.isCocontinuousBilinear.cocontinuousLinear_right (𝟙_ D.carrier)
  have h₁ : ∀ c : C₁.carrier,
      IsCocontinuousLinear k (MonoidalRightAction.actionRight X.carrier c) :=
    fun c ↦ XX.isCocontinuousLinear_right (g.obj c)
  have h₂ : ∀ x : X.carrier, IsCocontinuousLinear k
      (MonoidalRightAction.actionLeft C₁.carrier x : C₁.carrier ⥤ X.carrier) :=
    fun x ↦ γ.isCocontinuousLinear_inclLeft.comp (XX.isCocontinuousLinear_right' x)
  let B := (BalancedFunctor.ofLeftAction
        (fun x ↦ (Z.toTensorCatBimodule.isCocontinuousLinear_left x).isRightExactLinear)
        fun z ↦ (Z.toTensorCatBimodule.isCocontinuousLinear_left' z).isRightExactLinear
      ).restrictAlongRight g (n.toFunctor.flip.obj (𝟙_ D.carrier))
        (n.toComponentwiseBalancedFunctor.flipObjLeftLinear (𝟙_ D.carrier))
        (n.rightExactLinear_right (𝟙_ D.carrier))
  let B' : CocontinuousBalancedFunctor k C₁.carrier X.carrier M.carrier Z.carrier :=
    ⟨B, fun x ↦ hj.comp (Z.toTensorCatBimodule.isCocontinuousLinear_left x),
      fun m ↦ Z.toTensorCatBimodule.isCocontinuousLinear_left'
        ((n.toFunctor.obj m).obj (𝟙_ D.carrier))⟩
  refine (BalancedFunctor.isBalancedDeligneKellyProduct_restrictAlong_iff
    (g := C₁.rightFunctor) (j := inclRight C₁.carrier D.carrier ⋙ γ.proj)
    (hj' := γ.isCocontinuousLinear_inclRight)
    (γ.isBalancedDeligneKellyProduct_inducedRight (fun c ↦ (h₁ c).isRightExactLinear)
      fun x ↦ (h₂ x).isRightExactLinear) h₁
    (fun m ↦ M.toTensorCatBimodule.isCocontinuousLinear_left' m)
    (fun c ↦ M.toTensorCatBimodule.isCocontinuousLinear_left c) B').1 ?_
  let σ : ActionSwap (fun a b : A₂.carrier ↦ (β_ b a).symm) M.carrier :=
    ActionSwap.ofCentered M.centeredRight _ fun a b ↦ congrArg Center.Hom.f
      (show (β_ (D₁.central.right.obj a) (D₁.central.right.obj b)).hom =
        μ D₁.central.right a b ≫ D₁.central.right.map (β_ b a).inv ≫
          δ D₁.central.right b a by
        rw [reassoc_of% (D₁.central.right_braided a b), Functor.Monoidal.μ_δ, Category.comp_id])
  let T : BalancedFunctor k A₂.carrier M.carrier D.carrier Z.carrier := n.toBalancedFunctor
  have hT : T.IsBalancedDeligneKellyProduct := n.universal
  have hE := hT.exchange σ D.leftSwap
  let R := ((BalancedFunctor.restrictAlongFunctor C₁.rightFunctor
    (inclRight C₁.carrier D.carrier ⋙ γ.proj) γ.secondLinear
    γ.isCocontinuousLinear_inclRight).obj B').obj
  let E := BalancedFunctor.exchange T σ D.leftSwap
  let comp (d : D.carrier) (m : M.carrier) :
      (R.toFunctor.obj d).obj m ≅ (E.toFunctor.obj d).obj m :=
    n.leftIso (𝟙_ C₁.carrier, d) m (𝟙_ D.carrier) ≪≫ (n.toFunctor.mapIso (λₗ m)).app _ ≪≫
      (T.toFunctor.obj m).mapIso (ρ_ d)
  let ψ : R.toFunctor ≅ E.toFunctor := NatIso.ofComponents
    (fun d ↦ NatIso.ofComponents (comp d) fun {m m'} f ↦
      square (inducedLeft_naturality_fst n d f (𝟙_ D.carrier))
        ((T.toFunctor.map f).naturality (ρ_ d).hom).symm)
    fun {d d'} f ↦ by
      refine NatTrans.ext (funext fun m ↦ ?_)
      refine square (inducedLeft_naturality_snd n f m (𝟙_ D.carrier)) ?_
      change (T.toFunctor.obj m).map (f ▷ 𝟙_ D.carrier) ≫ (T.toFunctor.obj m).map (ρ_ d').hom =
        (T.toFunctor.obj m).map (ρ_ d).hom ≫ (T.toFunctor.obj m).map f
      rw [← Functor.map_comp, ← Functor.map_comp, rightUnitor_naturality]
  have key : ∀ d b m, (R.balance d b m).hom ≫ (ψ.hom.app d).app (b ⊙ₗ m) =
      (ψ.hom.app (d ⊙ᵣ b)).app m ≫ (E.balance d b m).hom := fun d b m ↦ by
    refine (cancel_mono (E.balance d b m).inv).1 ?_
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    refine key_square (inducedLeft_balance n d b m (𝟙_ D.carrier))
      ((T.toFunctor.map (M.centeredRight.iso b m).hom).naturality (ρ_ d).hom)
      (T.balance_naturality_right m b (ρ_ d).hom) ?_
    let L := (D.central.left.obj b).1
    let β := (D.central.left.obj b).2.β d
    change (T.toFunctor.obj m).map (β.inv ▷ 𝟙_ D.carrier ≫ (α_ L d (𝟙_ D.carrier)).hom) ≫
      (T.toFunctor.obj m).map (L ◁ (ρ_ d).hom) ≫ (T.toFunctor.obj m).map β.hom =
        (T.toFunctor.obj m).map (ρ_ (d ⊗ L)).hom
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (T.toFunctor.obj m).map ?_
    rw [Category.assoc, ← rightUnitor_tensor_hom_assoc, rightUnitor_naturality_assoc,
      Iso.inv_hom_id, Category.comp_id]
  refine hE.of_iso
    { hom := { toNatTrans := ψ.inv
               comm := fun d b m ↦ (CommSq.horiz_inv (f := (ψ.app (d ⊙ᵣ b)).app m)
                 (i := (ψ.app d).app (b ⊙ₗ m)) ⟨(key d b m).symm⟩).w.symm }
      inv := { toNatTrans := ψ.hom, comm := key }
      hom_inv_id := BalancedFunctor.hom_ext ψ.inv_hom_id
      inv_hom_id := BalancedFunctor.hom_ext ψ.hom_inv_id }
    ((BalancedFunctor.restrictAlongFunctor C₁.rightFunctor
      (inclRight C₁.carrier D.carrier ⋙ γ.proj) γ.secondLinear
      γ.isCocontinuousLinear_inclRight).obj B').property

end HorizontalComposition

end Canon
