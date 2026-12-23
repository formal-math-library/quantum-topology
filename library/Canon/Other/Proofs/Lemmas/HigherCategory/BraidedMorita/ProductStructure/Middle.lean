import Canon.Other.Proofs.Lemmas.Category.Action.BimoduleDescent
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleActions
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductStructure.Componentwise

/-!
# Componentwise actions commute

Two products of tensor categories acting componentwise, from the left and from the right, on a
Deligne–Kelly product of two bimodules make it a bimodule category whose middle isomorphism is
componentwise on pairs.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 2.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

variable {k : Type w} [CommRing k] {C D E C₁ D₁ E₁ : TensorCat.{w, v, u} k}
  {π : TensorCatProduct C D E} {π₁ : TensorCatProduct C₁ D₁ E₁}
  {M : TensorCatBimodule C C₁} {N : TensorCatBimodule D D₁}
  {Z : PresentableLinearCategory.{w, v, u} k}
  [MonoidalLeftAction E.carrier Z.carrier] [MonoidalRightAction E₁.carrier Z.carrier]
  {box : M.carrier × N.carrier ⥤ Z.carrier}

omit [MonoidalLeftAction E.carrier Z.carrier] [MonoidalRightAction E₁.carrier Z.carrier] in
/-- A product of tensor categories descends along its pairs. -/
theorem TensorCatProduct.descendsAlong (π : TensorCatProduct C D E) :
    DescendsAlong π.box (fun x y f ↦ ∃ g : x ⟶ y, π.box.map g = f)
      (fun F : E.carrier ⥤ Z.carrier ↦ IsCocontinuousLinear k F)
      (fun G : Z.carrier ⥤ Z.carrier ↦ IsCocontinuousLinear k G) where
  map_mem f := ⟨f, rfl⟩
  exists_natTrans hF hG t ht :=
    have := Z.isLocallyPresentable
    π.isDeligneKellyProduct.exists_natTrans_pairs hF hG
      { app := t, naturality := fun _ _ f ↦ ht (π.box.map f) ⟨f, rfl⟩ }
  app_eq hF hG f g hf hg h p :=
    have := Z.isLocallyPresentable
    π.isDeligneKellyProduct.app_eq hF hG f g hf hg h p
  tensorLeft_comp A _ hF := (E.isCocontinuousLinear_tensorLeft A).comp hF
  tensorRight_comp A _ hF := (E.isCocontinuousLinear_tensorRight A).comp hF
  comp hF hG := hF.comp hG

/-- Componentwise actions on a Deligne–Kelly product of bimodules form a bimodule category with
componentwise middle isomorphisms. -/
theorem ComponentwiseLeft.exists_bimoduleCategory (L : ComponentwiseLeft π.box box)
    (R : ComponentwiseRight π₁.box box) (h : IsDeligneKellyProduct k (Functor.curry.obj box))
    (hl : ∀ p : E.carrier, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft Z.carrier p))
    (hl' : ∀ z : Z.carrier, IsCocontinuousLinear k (MonoidalLeftAction.actionRight E.carrier z))
    (hr : ∀ q : E₁.carrier, IsCocontinuousLinear k (MonoidalRightAction.actionRight Z.carrier q))
    (hr' : ∀ z : Z.carrier,
      IsCocontinuousLinear k (MonoidalRightAction.actionLeft E₁.carrier z)) :
    ∃ _ : BimoduleCategory k E.carrier E₁.carrier Z.carrier, ∀ p m n q,
      (L.iso p m n).hom ⊵ᵣ π₁.box.obj q ≫ (R.iso _ _ q).hom ≫
          box.map ((BimoduleCategory.middle k p.1 m q.1).hom ×ₘ
            (BimoduleCategory.middle k p.2 n q.2).hom) =
        (BimoduleCategory.middle k (π.box.obj p) _ (π₁.box.obj q)).hom ≫
          π.box.obj p ⊴ₗ (R.iso m n q).hom ≫ (L.iso p _ _).hom := by
  have := Z.isLocallyPresentable
  have hF : ∀ p q, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft Z.carrier (π.box.obj p) ⋙
      MonoidalRightAction.actionRight Z.carrier (π₁.box.obj q)) := fun p q ↦ (hl _).comp (hr _)
  have hG : ∀ p q, IsCocontinuousLinear k
      (MonoidalRightAction.actionRight Z.carrier (π₁.box.obj q) ⋙
      MonoidalLeftAction.actionLeft Z.carrier (π.box.obj p)) := fun p q ↦ (hr _).comp (hl _)
  have bm : ∀ {a₁ a₂ a₃ : M.carrier} {b₁ b₂ b₃ : N.carrier} (f : a₁ ⟶ a₂) (f' : a₂ ⟶ a₃)
      (g : b₁ ⟶ b₂) (g' : b₂ ⟶ b₃),
      box.map ((f ≫ f') ×ₘ (g ≫ g')) = box.map (f ×ₘ g) ≫ box.map (f' ×ₘ g') :=
    fun f f' g g' ↦ box.map_comp (f ×ₘ g) (f' ×ₘ g')
  -- the isomorphism on pairs
  let e : ∀ p q (y : M.carrier × N.carrier),
      (π.box.obj p ⊙ₗ box.obj y) ⊙ᵣ π₁.box.obj q ≅ π.box.obj p ⊙ₗ (box.obj y ⊙ᵣ π₁.box.obj q) :=
    fun p q y ↦ (MonoidalRightAction.actionRight Z.carrier (π₁.box.obj q)).mapIso
        (L.iso p y.1 y.2) ≪≫ R.iso _ _ q ≪≫
      box.mapIso (Iso.prod (BimoduleCategory.middle k p.1 y.1 q.1)
        (BimoduleCategory.middle k p.2 y.2 q.2)) ≪≫
      (L.iso p _ _).symm ≪≫
      (MonoidalLeftAction.actionLeft Z.carrier (π.box.obj p)).mapIso (R.iso y.1 y.2 q).symm
  have he : ∀ p q y, (e p q y).hom ≫ π.box.obj p ⊴ₗ (R.iso y.1 y.2 q).hom ≫ (L.iso p _ _).hom =
      (L.iso p y.1 y.2).hom ⊵ᵣ π₁.box.obj q ≫ (R.iso _ _ q).hom ≫
        box.map ((BimoduleCategory.middle k p.1 y.1 q.1).hom ×ₘ
          (BimoduleCategory.middle k p.2 y.2 q.2).hom) := fun p q y ↦ by
    change ((L.iso p y.1 y.2).hom ⊵ᵣ π₁.box.obj q ≫ (R.iso _ _ q).hom ≫
      box.map ((BimoduleCategory.middle k p.1 y.1 q.1).hom ×ₘ
        (BimoduleCategory.middle k p.2 y.2 q.2).hom) ≫ (L.iso p _ _).inv ≫
      π.box.obj p ⊴ₗ (R.iso y.1 y.2 q).inv) ≫ _ ≫ _ = _
    simp
  have henat : ∀ p q {y y' : M.carrier × N.carrier} (f : y ⟶ y'),
      (π.box.obj p ⊴ₗ box.map f) ⊵ᵣ π₁.box.obj q ≫ (e p q y').hom =
        (e p q y).hom ≫ π.box.obj p ⊴ₗ (box.map f ⊵ᵣ π₁.box.obj q) := fun p q {y y'} f ↦ by
    rw [← cancel_mono (π.box.obj p ⊴ₗ (R.iso y'.1 y'.2 q).hom ≫ (L.iso p _ _).hom),
      Category.assoc, Category.assoc, he, ← MonoidalRightAction.comp_actionHomLeft_assoc]
    erw [L.naturality_right p f.1 f.2]
    rw [MonoidalRightAction.comp_actionHomLeft_assoc, R.naturality_left_assoc,
      ← Functor.map_comp, prod_comp, BimoduleCategory.middle_naturality,
      BimoduleCategory.middle_naturality, ← MonoidalLeftAction.actionHomRight_comp_assoc]
    erw [R.naturality_left f.1 f.2 q]
    rw [MonoidalLeftAction.actionHomRight_comp_assoc, L.naturality_right]
    rw [bm]
    rw [reassoc_of% he]
  choose ψ hψ using fun p q ↦ h.exists_natIso_pairs (hF p q) (hG p q)
    (NatIso.ofComponents (e p q) (henat p q))
  obtain ⟨μ, hnat, hμ⟩ : ∃ μ : ∀ p (z : Z.carrier) q,
      (π.box.obj p ⊙ₗ z) ⊙ᵣ π₁.box.obj q ≅ π.box.obj p ⊙ₗ (z ⊙ᵣ π₁.box.obj q),
      (∀ p q {z z' : Z.carrier} (u : z ⟶ z'),
        (π.box.obj p ⊴ₗ u) ⊵ᵣ π₁.box.obj q ≫ (μ p z' q).hom =
          (μ p z q).hom ≫ π.box.obj p ⊴ₗ (u ⊵ᵣ π₁.box.obj q)) ∧
      ∀ p m n q, (μ p (box.obj (m, n)) q).hom ≫
        π.box.obj p ⊴ₗ (R.iso m n q).hom ≫ (L.iso p _ _).hom =
        (L.iso p m n).hom ⊵ᵣ π₁.box.obj q ≫ (R.iso _ _ q).hom ≫
          box.map ((BimoduleCategory.middle k p.1 m q.1).hom ×ₘ
            (BimoduleCategory.middle k p.2 n q.2).hom) :=
    ⟨fun p z q ↦ (ψ p q).app z, fun p q _ _ u ↦ (ψ p q).hom.naturality u, fun p m n q ↦ by
      rw [Iso.app_hom, hψ]
      exact he p q (m, n)⟩
  have ext : ∀ {F G : Z.carrier ⥤ Z.carrier}, IsCocontinuousLinear k F →
      IsCocontinuousLinear k G → ∀ f g : ∀ z, F.obj z ⟶ G.obj z,
      (∀ {z z'} (u : z ⟶ z'), F.map u ≫ f z' = f z ≫ G.map u) →
      (∀ {z z'} (u : z ⟶ z'), F.map u ≫ g z' = g z ≫ G.map u) →
      (∀ m n, f (box.obj (m, n)) = g (box.obj (m, n))) → ∀ z, f z = g z :=
    fun hF hG f g hf hg hfg z ↦ h.app_eq hF hG f g hf hg (fun y ↦ hfg y.1 y.2) z
  have ext₁ : ∀ p p' q q' (f g : ∀ z : Z.carrier, (π.box.obj p ⊙ₗ z) ⊙ᵣ π₁.box.obj q ⟶
        π.box.obj p' ⊙ₗ (z ⊙ᵣ π₁.box.obj q')),
      (∀ {z z'} (u : z ⟶ z'), (π.box.obj p ⊴ₗ u) ⊵ᵣ π₁.box.obj q ≫ f z' =
        f z ≫ π.box.obj p' ⊴ₗ (u ⊵ᵣ π₁.box.obj q')) →
      (∀ {z z'} (u : z ⟶ z'), (π.box.obj p ⊴ₗ u) ⊵ᵣ π₁.box.obj q ≫ g z' =
        g z ≫ π.box.obj p' ⊴ₗ (u ⊵ᵣ π₁.box.obj q')) →
      (∀ m n, f (box.obj (m, n)) = g (box.obj (m, n))) → ∀ z, f z = g z :=
    fun p p' q q' ↦ ext (hF p q) (hG p' q')
  have ext₂ : ∀ p p' p'' q (f g : ∀ z : Z.carrier, (π.box.obj p'' ⊙ₗ z) ⊙ᵣ π₁.box.obj q ⟶
        π.box.obj p ⊙ₗ (π.box.obj p' ⊙ₗ (z ⊙ᵣ π₁.box.obj q))),
      (∀ {z z'} (u : z ⟶ z'), (π.box.obj p'' ⊴ₗ u) ⊵ᵣ π₁.box.obj q ≫ f z' =
        f z ≫ π.box.obj p ⊴ₗ (π.box.obj p' ⊴ₗ (u ⊵ᵣ π₁.box.obj q))) →
      (∀ {z z'} (u : z ⟶ z'), (π.box.obj p'' ⊴ₗ u) ⊵ᵣ π₁.box.obj q ≫ g z' =
        g z ≫ π.box.obj p ⊴ₗ (π.box.obj p' ⊴ₗ (u ⊵ᵣ π₁.box.obj q))) →
      (∀ m n, f (box.obj (m, n)) = g (box.obj (m, n))) → ∀ z, f z = g z :=
    fun p p' p'' q ↦ ext (hF p'' q) ((hG p' q).comp (hl (π.box.obj p)))
  have ext₃ : ∀ p q q' q'' (f g : ∀ z : Z.carrier, (π.box.obj p ⊙ₗ z) ⊙ᵣ π₁.box.obj q'' ⟶
        π.box.obj p ⊙ₗ ((z ⊙ᵣ π₁.box.obj q) ⊙ᵣ π₁.box.obj q')),
      (∀ {z z'} (u : z ⟶ z'), (π.box.obj p ⊴ₗ u) ⊵ᵣ π₁.box.obj q'' ≫ f z' =
        f z ≫ π.box.obj p ⊴ₗ ((u ⊵ᵣ π₁.box.obj q) ⊵ᵣ π₁.box.obj q')) →
      (∀ {z z'} (u : z ⟶ z'), (π.box.obj p ⊴ₗ u) ⊵ᵣ π₁.box.obj q'' ≫ g z' =
        g z ≫ π.box.obj p ⊴ₗ ((u ⊵ᵣ π₁.box.obj q) ⊵ᵣ π₁.box.obj q')) →
      (∀ m n, f (box.obj (m, n)) = g (box.obj (m, n))) → ∀ z, f z = g z :=
    fun p q q' q'' ↦ ext (hF p q'') (((hr _).comp (hr _)).comp (hl (π.box.obj p)))
  have ext₄ : ∀ q (f g : ∀ z : Z.carrier, (π.box.obj (𝟙_ _) ⊙ₗ z) ⊙ᵣ π₁.box.obj q ⟶
        z ⊙ᵣ π₁.box.obj q),
      (∀ {z z'} (u : z ⟶ z'), (π.box.obj (𝟙_ _) ⊴ₗ u) ⊵ᵣ π₁.box.obj q ≫ f z' =
        f z ≫ u ⊵ᵣ π₁.box.obj q) →
      (∀ {z z'} (u : z ⟶ z'), (π.box.obj (𝟙_ _) ⊴ₗ u) ⊵ᵣ π₁.box.obj q ≫ g z' =
        g z ≫ u ⊵ᵣ π₁.box.obj q) →
      (∀ m n, f (box.obj (m, n)) = g (box.obj (m, n))) → ∀ z, f z = g z :=
    fun q ↦ ext (hF _ q) (hr (π₁.box.obj q))
  have ext₅ : ∀ p (f g : ∀ z : Z.carrier, (π.box.obj p ⊙ₗ z) ⊙ᵣ π₁.box.obj (𝟙_ _) ⟶
        π.box.obj p ⊙ₗ z),
      (∀ {z z'} (u : z ⟶ z'), (π.box.obj p ⊴ₗ u) ⊵ᵣ π₁.box.obj (𝟙_ _) ≫ f z' =
        f z ≫ π.box.obj p ⊴ₗ u) →
      (∀ {z z'} (u : z ⟶ z'), (π.box.obj p ⊴ₗ u) ⊵ᵣ π₁.box.obj (𝟙_ _) ≫ g z' =
        g z ≫ π.box.obj p ⊴ₗ u) →
      (∀ m n, f (box.obj (m, n)) = g (box.obj (m, n))) → ∀ z, f z = g z :=
    fun p ↦ ext (hF p _) (hl (π.box.obj p))
  let c : CommuteOnValues (Z := Z.carrier) π.box π₁.box
      (fun x y f ↦ ∃ g : x ⟶ y, π.box.map g = f) (fun x y f ↦ ∃ g : x ⟶ y, π₁.box.map g = f) :=
    { μ := μ
      naturality := fun p _ _ g q ↦ hnat p q g
      naturality_left := fun p p' f hf z q ↦ by
        obtain ⟨g, rfl⟩ := hf
        refine ext₁ p p' q q (fun z ↦ (π.box.map g ⊵ₗ z) ⊵ᵣ π₁.box.obj q ≫ (μ p' z q).hom)
          (fun z ↦ (μ p z q).hom ≫ π.box.map g ⊵ₗ (z ⊙ᵣ π₁.box.obj q))
          (fun {z z'} u ↦ ?_) (fun {z z'} u ↦ ?_) (fun m n ↦ ?_) z
        · rw [← MonoidalRightAction.comp_actionHomLeft_assoc,
            MonoidalLeftAction.action_exchange, MonoidalRightAction.comp_actionHomLeft_assoc,
            hnat, Category.assoc]
        · rw [reassoc_of% hnat, MonoidalLeftAction.action_exchange, Category.assoc]
        · rw [← cancel_mono (π.box.obj p' ⊴ₗ (R.iso m n q).hom ≫ (L.iso p' _ _).hom),
            Category.assoc, Category.assoc, hμ, ← MonoidalRightAction.comp_actionHomLeft_assoc,
            L.naturality_left, MonoidalRightAction.comp_actionHomLeft_assoc,
            R.naturality_left_assoc, ← Functor.map_comp, prod_comp,
            BimoduleCategory.middle_naturality_left, BimoduleCategory.middle_naturality_left,
            ← MonoidalLeftAction.action_exchange_assoc, L.naturality_left, bm, reassoc_of% hμ]
      naturality_right := fun p z q q' f hf ↦ by
        obtain ⟨g, rfl⟩ := hf
        refine ext₁ p p q q' (fun z ↦ (π.box.obj p ⊙ₗ z) ⊴ᵣ π₁.box.map g ≫ (μ p z q').hom)
          (fun z ↦ (μ p z q).hom ≫ π.box.obj p ⊴ₗ (z ⊴ᵣ π₁.box.map g))
          (fun {z z'} u ↦ ?_) (fun {z z'} u ↦ ?_) (fun m n ↦ ?_) z
        · rw [← MonoidalRightAction.action_exchange_assoc, hnat, Category.assoc]
        · rw [reassoc_of% hnat, ← MonoidalLeftAction.actionHomRight_comp,
            ← MonoidalRightAction.action_exchange, MonoidalLeftAction.actionHomRight_comp,
            Category.assoc]
        · rw [← cancel_mono (π.box.obj p ⊴ₗ (R.iso m n q').hom ≫ (L.iso p _ _).hom),
            Category.assoc, Category.assoc, hμ, MonoidalRightAction.action_exchange_assoc,
            R.naturality_right_assoc, ← Functor.map_comp, prod_comp,
            BimoduleCategory.middle_naturality_right, BimoduleCategory.middle_naturality_right,
            ← MonoidalLeftAction.actionHomRight_comp_assoc, R.naturality_right,
            MonoidalLeftAction.actionHomRight_comp_assoc, L.naturality_right, bm,
            reassoc_of% hμ]
      pentagon_left := fun p p' z q ↦ by
        refine ext₂ p p' (p ⊗ p') q
          (fun z ↦ (μ (p ⊗ p') z q).hom ≫ δ π.box p p' ⊵ₗ (z ⊙ᵣ π₁.box.obj q) ≫
            (αₗ _ _ _).hom)
          (fun z ↦ (δ π.box p p' ⊵ₗ z ≫ (αₗ _ _ _).hom) ⊵ᵣ π₁.box.obj q ≫
            (μ p (π.box.obj p' ⊙ₗ z) q).hom ≫ π.box.obj p ⊴ₗ (μ p' z q).hom)
          (fun {z z'} u ↦ ?_) (fun {z z'} u ↦ ?_) (fun m n ↦ ?_) z
        · rw [reassoc_of% hnat, MonoidalLeftAction.action_exchange_assoc,
            MonoidalLeftAction.tensor_actionHomRight]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        · rw [← MonoidalRightAction.comp_actionHomLeft_assoc,
            MonoidalLeftAction.action_exchange_assoc, MonoidalLeftAction.tensor_actionHomRight]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
            MonoidalRightAction.comp_actionHomLeft]
          rw [reassoc_of% hnat, ← MonoidalLeftAction.actionHomRight_comp, hnat,
            MonoidalLeftAction.actionHomRight_comp]
        · rw [← cancel_mono (π.box.obj p ⊴ₗ (π.box.obj p' ⊴ₗ (R.iso m n q).hom) ≫
            π.box.obj p ⊴ₗ (L.iso p' _ _).hom ≫ (L.iso p _ _).hom)]
          have ha : (αₗ (π.box.obj p) (π.box.obj p') (box.obj (m, n) ⊙ᵣ π₁.box.obj q)).hom ≫
              π.box.obj p ⊴ₗ (π.box.obj p' ⊴ₗ (R.iso m n q).hom) =
              (π.box.obj p ⊗ π.box.obj p') ⊴ₗ (R.iso m n q).hom ≫ (αₗ _ _ _).hom := by
            simp
          simp only [Category.assoc]
          rw [reassoc_of% ha, ← MonoidalLeftAction.action_exchange_assoc, ← L.assoc,
            reassoc_of% hμ, ← MonoidalLeftAction.actionHomRight_comp_assoc,
            ← MonoidalLeftAction.actionHomRight_comp_assoc, Category.assoc, hμ,
            MonoidalLeftAction.actionHomRight_comp_assoc, ← reassoc_of% hnat,
            MonoidalLeftAction.actionHomRight_comp_assoc, L.naturality_right, reassoc_of% hμ,
            ← bm]
          erw [BimoduleCategory.pentagon_left, BimoduleCategory.pentagon_left]
          rw [← MonoidalRightAction.comp_actionHomLeft_assoc,
            ← MonoidalRightAction.comp_actionHomLeft_assoc]
          simp only [Category.assoc]
          rw [← L.assoc, MonoidalRightAction.comp_actionHomLeft_assoc, R.naturality_left_assoc,
            ← bm, ← bm]
      pentagon_right := fun p z q q' ↦ by
        refine ext₃ p q q' (q ⊗ q')
          (fun z ↦ (μ p z (q ⊗ q')).hom ≫
            π.box.obj p ⊴ₗ (z ⊴ᵣ δ π₁.box q q' ≫ (αᵣ _ _ _).hom))
          (fun z ↦ (π.box.obj p ⊙ₗ z) ⊴ᵣ δ π₁.box q q' ≫ (αᵣ _ _ _).hom ≫
            (μ p z q).hom ⊵ᵣ π₁.box.obj q' ≫ (μ p (z ⊙ᵣ π₁.box.obj q) q').hom)
          (fun {z z'} u ↦ ?_) (fun {z z'} u ↦ ?_) (fun m n ↦ ?_) z
        · rw [reassoc_of% hnat, ← MonoidalLeftAction.actionHomRight_comp,
            ← MonoidalRightAction.action_exchange_assoc, MonoidalRightAction.actionHomLeft_tensor]
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
            MonoidalLeftAction.actionHomRight_comp]
        · rw [← MonoidalRightAction.action_exchange_assoc, MonoidalRightAction.actionHomLeft_tensor]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
          rw [← MonoidalRightAction.comp_actionHomLeft_assoc, hnat,
            MonoidalRightAction.comp_actionHomLeft_assoc, hnat]
        · rw [← cancel_mono (π.box.obj p ⊴ₗ (R.iso m n q).hom ⊵ᵣ π₁.box.obj q' ≫
            π.box.obj p ⊴ₗ (R.iso _ _ q').hom ≫ (L.iso p _ _).hom)]
          simp only [Category.assoc]
          rw [← MonoidalLeftAction.actionHomRight_comp_assoc,
            ← MonoidalLeftAction.actionHomRight_comp_assoc, Category.assoc, Category.assoc,
            ← R.assoc, MonoidalLeftAction.actionHomRight_comp_assoc, L.naturality_right,
            reassoc_of% hμ, ← bm]
          erw [BimoduleCategory.pentagon_right, BimoduleCategory.pentagon_right]
          rw [← reassoc_of% hnat, hμ, ← MonoidalRightAction.comp_actionHomLeft_assoc,
            ← MonoidalRightAction.comp_actionHomLeft_assoc, Category.assoc, hμ]
          simp only [MonoidalRightAction.comp_actionHomLeft_assoc]
          rw [R.naturality_left_assoc, ← bm]
          have hα : (αᵣ (π.box.obj p ⊙ₗ box.obj (m, n)) (π₁.box.obj q) (π₁.box.obj q')).hom ≫
              ((L.iso p m n).hom ⊵ᵣ π₁.box.obj q) ⊵ᵣ π₁.box.obj q' =
              (L.iso p m n).hom ⊵ᵣ (π₁.box.obj q ⊗ π₁.box.obj q') ≫ (αᵣ _ _ _).hom := by
            simp
          rw [reassoc_of% hα, MonoidalRightAction.action_exchange_assoc]
          rw [← reassoc_of% R.assoc]
          simp only [← bm]
      triangle_left := fun z q ↦ by
        refine ext₄ q
          (fun z ↦ (μ (𝟙_ _) z q).hom ≫ η π.box ⊵ₗ (z ⊙ᵣ π₁.box.obj q) ≫ (λₗ _).hom)
          (fun z ↦ (η π.box ⊵ₗ z ≫ (λₗ _).hom) ⊵ᵣ π₁.box.obj q)
          (fun {z z'} u ↦ ?_) (fun {z z'} u ↦ ?_) (fun m n ↦ ?_) z
        · rw [reassoc_of% hnat, MonoidalLeftAction.action_exchange_assoc]
          simp
        · rw [← MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.action_exchange_assoc]
          simp
        · rw [← cancel_mono (R.iso m n q).hom]
          simp only [Category.assoc]
          rw [MonoidalLeftAction.actionUnitIso_hom_naturality,
            ← MonoidalLeftAction.action_exchange_assoc, ← L.unit, reassoc_of% hμ, ← bm]
          erw [BimoduleCategory.triangle_left, BimoduleCategory.triangle_left]
          rw [← L.unit, MonoidalRightAction.comp_actionHomLeft_assoc, R.naturality_left]
      triangle_right := fun p z ↦ by
        refine ext₅ p
          (fun z ↦ (μ p z (𝟙_ _)).hom ≫ π.box.obj p ⊴ₗ (z ⊴ᵣ η π₁.box ≫ (ρᵣ _).hom))
          (fun z ↦ (π.box.obj p ⊙ₗ z) ⊴ᵣ η π₁.box ≫ (ρᵣ _).hom)
          (fun {z z'} u ↦ ?_) (fun {z z'} u ↦ ?_) (fun m n ↦ ?_) z
        · rw [reassoc_of% hnat, ← MonoidalLeftAction.actionHomRight_comp,
            ← MonoidalRightAction.action_exchange_assoc]
          simp
        · rw [← MonoidalRightAction.action_exchange_assoc]
          simp
        · rw [← cancel_mono (L.iso p m n).hom]
          simp only [Category.assoc]
          rw [← R.unit, MonoidalLeftAction.actionHomRight_comp_assoc, L.naturality_right,
            reassoc_of% hμ, ← bm]
          erw [BimoduleCategory.triangle_right, BimoduleCategory.triangle_right]
          rw [R.unit, ← MonoidalRightAction.action_exchange_assoc]
          simp }
  obtain ⟨B, hB⟩ := Canon.exists_bimoduleCategory π.descendsAlong π₁.descendsAlong
    hl' hr' hl hr c (k := k) (fun p ↦ (hl p).isRightExactLinear)
    (fun z ↦ (hl' z).isRightExactLinear) (fun q ↦ (hr q).isRightExactLinear)
    (fun z ↦ (hr' z).isRightExactLinear)
  refine ⟨B, fun p m n q ↦ ?_⟩
  rw [hB]
  exact (hμ p m n q).symm

end Canon
