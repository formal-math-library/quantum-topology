import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductFunctor.Comparison

/-!
# Coherence of the comparisons along a product of functors of centred bimodules

The comparisons of the extension of a pair of functors to products of centred bimodules with the
two actions are associative, unital, commute past the middle isomorphisms and carry the centred
structures to each other. Each equation is reduced to pairs by the universal property.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 4.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxLeftLinear Functor.LaxRightLinear
open scoped CategoryTheory.Prod

namespace Canon.CenteredBimoduleProduct

universe w v u

variable {k : Type w} [CommRing k] {A A' B B' PA PB : BraidedTensorCat.{w, v, u} k}
  {πA : BraidedTensorCatProduct A A' PA} {πB : BraidedTensorCatProduct B B' PB}
  {C C₁ : CentralAlgebra A B} {D D₁ : CentralAlgebra A' B'} {E E₁ : CentralAlgebra PA PB}
  {π : CentralAlgebraProduct πA πB C D E} {π₁ : CentralAlgebraProduct πA πB C₁ D₁ E₁}
  {M M' : CenteredBimodule C C₁} {N N' : CenteredBimodule D D₁} {Z Z' : CenteredBimodule E E₁}
  (b : CenteredBimoduleProduct π π₁ M N Z) (b' : CenteredBimoduleProduct π π₁ M' N' Z')
  (F : CenteredBimodule.Hom M M') (G : CenteredBimodule.Hom N N')
  {H : Z.carrier ⥤ Z'.carrier} (hH : IsCocontinuousLinear k H)
  (φ : ∀ (m : M.carrier) (n : N.carrier), H.obj (b.box.obj (m, n)) ≅
    b'.box.obj (F.functor.toFunctor.obj m, G.functor.toFunctor.obj n))
  (hφ : ∀ {m₁ m₂ : M.carrier} (f : m₁ ⟶ m₂) {n₁ n₂ : N.carrier} (g : n₁ ⟶ n₂),
    H.map (b.box.map (f ×ₘ g)) ≫ (φ m₂ n₂).hom =
      (φ m₁ n₁).hom ≫ b'.box.map (F.functor.toFunctor.map f ×ₘ G.functor.toFunctor.map g))

section Left

variable (μ' : ∀ (e : E.carrier) (z : Z.carrier), e ⊙ₗ H.obj z ≅ H.obj (e ⊙ₗ z))
  (hl : ∀ {e e'} (f : e ⟶ e') z, f ⊵ₗ H.obj z ≫ (μ' e' z).hom = (μ' e z).hom ≫ H.map (f ⊵ₗ z))
  (hr : ∀ e {z z'} (g : z ⟶ z'), e ⊴ₗ H.map g ≫ (μ' e z').hom = (μ' e z).hom ≫ H.map (e ⊴ₗ g))
  (hp : ∀ p m n, (μ' (π.box.obj p) (b.box.obj (m, n))).hom =
    (b.leftPairIso b' F G φ p m n).hom)

include hH hφ hl hr hp

/-- The comparison with the left action is associative. -/
theorem leftComparison_assoc (e e' : E.carrier) (z : Z.carrier) :
    (μ' (e ⊗ e') z).hom ≫ H.map (αₗ e e' z).hom =
      (αₗ e e' (H.obj z)).hom ≫ e ⊴ₗ (μ' e' z).hom ≫ (μ' e (e' ⊙ₗ z)).hom := by
  have := Z'.isLocallyPresentable
  revert z
  refine b.isDeligneKellyProduct.app_eq
    (hH.comp (Z'.isCocontinuousLinear_left (e ⊗ e')))
    (((Z.isCocontinuousLinear_left e').comp (Z.isCocontinuousLinear_left e)).comp hH) _ _
    (fun {z z'} u ↦ ?_) (fun {z z'} u ↦ ?_) fun y ↦ ?_
  · change (e ⊗ e') ⊴ₗ H.map u ≫ (μ' (e ⊗ e') z').hom ≫ H.map (αₗ e e' z').hom =
      ((μ' (e ⊗ e') z).hom ≫ H.map (αₗ e e' z).hom) ≫ H.map (e ⊴ₗ e' ⊴ₗ u)
    rw [reassoc_of% hr, Category.assoc, ← H.map_comp, ← H.map_comp]
    simp
  · change (e ⊗ e') ⊴ₗ H.map u ≫ (αₗ e e' (H.obj z')).hom ≫ e ⊴ₗ (μ' e' z').hom ≫
        (μ' e (e' ⊙ₗ z')).hom =
      ((αₗ e e' (H.obj z)).hom ≫ e ⊴ₗ (μ' e' z).hom ≫ (μ' e (e' ⊙ₗ z)).hom) ≫
        H.map (e ⊴ₗ e' ⊴ₗ u)
    simp only [Category.assoc]
    rw [← hr, ← MonoidalLeftAction.actionHomRight_comp_assoc e, ← hr]
    simp
  revert e'
  refine π.isDeligneKellyProduct.app_eq
    ((⟨inferInstance, inferInstance, E.preservesColimits_tensorLeft e⟩ :
      IsCocontinuousLinear k (tensorLeft e)).comp (Z'.isCocontinuousLinear_left' _))
    (((Z.isCocontinuousLinear_left' _).comp (Z.isCocontinuousLinear_left e)).comp hH) _ _
    (fun {c c'} u ↦ ?_) (fun {c c'} u ↦ ?_) fun p' ↦ ?_
  · change (e ◁ u) ⊵ₗ H.obj _ ≫ (μ' (e ⊗ c') _).hom ≫ H.map (αₗ e c' _).hom =
      ((μ' (e ⊗ c) _).hom ≫ H.map (αₗ e c _).hom) ≫ H.map (e ⊴ₗ u ⊵ₗ _)
    rw [reassoc_of% hl, Category.assoc, ← H.map_comp, ← H.map_comp]
    simp
  · change (e ◁ u) ⊵ₗ H.obj _ ≫ (αₗ e c' _).hom ≫ e ⊴ₗ (μ' c' _).hom ≫ (μ' e _).hom =
      ((αₗ e c _).hom ≫ e ⊴ₗ (μ' c _).hom ≫ (μ' e _).hom) ≫ H.map (e ⊴ₗ u ⊵ₗ _)
    simp only [Category.assoc]
    rw [← hr, ← MonoidalLeftAction.actionHomRight_comp_assoc e, ← hl]
    simp
  revert e
  refine π.isDeligneKellyProduct.app_eq
    ((⟨inferInstance, inferInstance, E.preservesColimits_tensorRight _⟩ :
      IsCocontinuousLinear k (tensorRight (π.box.obj p'))).comp (Z'.isCocontinuousLinear_left' _))
    ((Z.isCocontinuousLinear_left' _).comp hH) _ _
    (fun {c c'} u ↦ ?_) (fun {c c'} u ↦ ?_) fun p ↦ ?_
  · change (u ▷ π.box.obj p') ⊵ₗ H.obj _ ≫ (μ' (c' ⊗ _) _).hom ≫ H.map (αₗ c' _ _).hom =
      ((μ' (c ⊗ _) _).hom ≫ H.map (αₗ c _ _).hom) ≫ H.map (u ⊵ₗ (π.box.obj p' ⊙ₗ _))
    rw [reassoc_of% hl, Category.assoc, ← H.map_comp, ← H.map_comp]
    simp
  · change (u ▷ π.box.obj p') ⊵ₗ H.obj _ ≫ (αₗ c' _ _).hom ≫ c' ⊴ₗ (μ' _ _).hom ≫ (μ' c' _).hom =
      ((αₗ c _ _).hom ≫ c ⊴ₗ (μ' _ _).hom ≫ (μ' c _).hom) ≫
        H.map (u ⊵ₗ (π.box.obj p' ⊙ₗ _))
    simp only [Category.assoc]
    rw [← hl, MonoidalLeftAction.action_exchange_assoc]
    simp
  obtain ⟨m, n⟩ := y
  change (_ : (π.box.obj p ⊗ π.box.obj p') ⊙ₗ H.obj (b.box.obj (m, n)) ⟶
    H.obj (π.box.obj p ⊙ₗ π.box.obj p' ⊙ₗ b.box.obj (m, n))) = _
  rw [← cancel_epi (δ π.box p p' ⊵ₗ H.obj (b.box.obj (m, n))), reassoc_of% hl, hp, hp,
    ← cancel_mono (H.map (π.box.obj p ⊴ₗ (b.leftIso p' m n).hom) ≫
      H.map (b.leftIso p _ _).hom ≫ (φ (p.1 ⊙ₗ p'.1 ⊙ₗ m) (p.2 ⊙ₗ p'.2 ⊙ₗ n)).hom)]
  simp only [Category.assoc]
  rw [← H.map_comp_assoc, ← H.map_comp_assoc, ← H.map_comp_assoc, Category.assoc, Category.assoc,
    ← b.leftIso_assoc, H.map_comp_assoc, hφ, reassoc_of% (b.leftPairIso_spec b' F G φ),
    ← reassoc_of% hr, hp, b.leftPairIso_spec, ← MonoidalLeftAction.actionHomRight_comp_assoc,
    ← MonoidalLeftAction.actionHomRight_comp_assoc, Category.assoc, b.leftPairIso_spec]
  have hn := b'.leftIso_naturality (𝟙 p) (μₗ F.functor.toFunctor p'.1 m)
    (μₗ G.functor.toFunctor p'.2 n)
  simp at hn
  simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  have ht : (αₗ (π.box.obj p) (π.box.obj p') (H.obj (b.box.obj (m, n)))).hom ≫
      π.box.obj p ⊴ₗ π.box.obj p' ⊴ₗ (φ m n).hom =
      (π.box.obj p ⊗ π.box.obj p') ⊴ₗ (φ m n).hom ≫ (αₗ _ _ _).hom := by simp
  rw [reassoc_of% hn, reassoc_of% ht,
    ← MonoidalLeftAction.action_exchange_assoc, ← reassoc_of% (b'.leftIso_assoc p p'
      (F.functor.toFunctor.obj m) (G.functor.toFunctor.obj n)),
    ← b'.box.map_comp, ← b'.box.map_comp, ← b'.box.map_comp]
  refine congrArg (fun t ↦ _ ≫ _ ≫ b'.box.map t) (Prod.ext ?_ ?_)
  · simp
  · simp

/-- The comparison with the left action is unital. -/
theorem leftComparison_unit (z : Z.carrier) :
    (λₗ (H.obj z)).hom = (μ' (𝟙_ E.carrier) z).hom ≫ H.map (λₗ z).hom := by
  have := Z'.isLocallyPresentable
  revert z
  refine b.isDeligneKellyProduct.app_eq (hH.comp (Z'.isCocontinuousLinear_left (𝟙_ _))) hH _ _
    (fun {z z'} u ↦ ?_) (fun {z z'} u ↦ ?_) fun y ↦ ?_
  · change 𝟙_ E.carrier ⊴ₗ H.map u ≫ (λₗ (H.obj z')).hom = (λₗ (H.obj z)).hom ≫ H.map u
    simp
  · change 𝟙_ E.carrier ⊴ₗ H.map u ≫ (μ' _ z').hom ≫ H.map (λₗ z').hom =
      ((μ' _ z).hom ≫ H.map (λₗ z).hom) ≫ H.map u
    rw [reassoc_of% hr, Category.assoc, ← H.map_comp, ← H.map_comp]
    simp
  obtain ⟨m, n⟩ := y
  change (_ : 𝟙_ E.carrier ⊙ₗ H.obj (b.box.obj (m, n)) ⟶ H.obj (b.box.obj (m, n))) = _
  rw [← cancel_epi (η π.box ⊵ₗ H.obj (b.box.obj (m, n))), reassoc_of% hl, hp,
    ← cancel_mono (φ m n).hom]
  simp only [Category.assoc]
  rw [← H.map_comp_assoc, ← b.leftIso_unit, H.map_comp_assoc, hφ,
    reassoc_of% (b.leftPairIso_spec b' F G φ),
    MonoidalLeftAction.actionUnitIso_hom_naturality,
    ← MonoidalLeftAction.action_exchange_assoc, ← b'.leftIso_unit, ← b'.box.map_comp]
  refine congrArg (fun t ↦ _ ≫ _ ≫ b'.box.map t) (Prod.ext ?_ ?_)
  · exact μₗ_unitality F.functor.toFunctor m
  · exact μₗ_unitality G.functor.toFunctor n

end Left

section Right

variable (μ' : ∀ (z : Z.carrier) (e : E₁.carrier), H.obj z ⊙ᵣ e ≅ H.obj (z ⊙ᵣ e))
  (hr : ∀ z {e e'} (f : e ⟶ e'), H.obj z ⊴ᵣ f ≫ (μ' z e').hom = (μ' z e).hom ≫ H.map (z ⊴ᵣ f))
  (hl : ∀ {z z'} (g : z ⟶ z') e, H.map g ⊵ᵣ e ≫ (μ' z' e).hom = (μ' z e).hom ≫ H.map (g ⊵ᵣ e))
  (hp : ∀ m n q, (μ' (b.box.obj (m, n)) (π₁.box.obj q)).hom =
    (b.rightPairIso b' F G φ m n q).hom)

include hH hφ hl hr hp

/-- The comparison with the right action is associative. -/
theorem rightComparison_assoc (z : Z.carrier) (e e' : E₁.carrier) :
    (μ' z (e ⊗ e')).hom ≫ H.map (αᵣ z e e').hom =
      (αᵣ (H.obj z) e e').hom ≫ (μ' z e).hom ⊵ᵣ e' ≫ (μ' (z ⊙ᵣ e) e').hom := by
  have := Z'.isLocallyPresentable
  revert z
  refine b.isDeligneKellyProduct.app_eq
    (hH.comp (Z'.isCocontinuousLinear_right (e ⊗ e')))
    (((Z.isCocontinuousLinear_right e).comp (Z.isCocontinuousLinear_right e')).comp hH) _ _
    (fun {z z'} u ↦ ?_) (fun {z z'} u ↦ ?_) fun y ↦ ?_
  · change H.map u ⊵ᵣ (e ⊗ e') ≫ (μ' z' (e ⊗ e')).hom ≫ H.map (αᵣ z' e e').hom =
      ((μ' z (e ⊗ e')).hom ≫ H.map (αᵣ z e e').hom) ≫ H.map ((u ⊵ᵣ e) ⊵ᵣ e')
    rw [reassoc_of% hl, Category.assoc, ← H.map_comp, ← H.map_comp]
    simp
  · change H.map u ⊵ᵣ (e ⊗ e') ≫ (αᵣ (H.obj z') e e').hom ≫ (μ' z' e).hom ⊵ᵣ e' ≫
        (μ' (z' ⊙ᵣ e) e').hom =
      ((αᵣ (H.obj z) e e').hom ≫ (μ' z e).hom ⊵ᵣ e' ≫ (μ' (z ⊙ᵣ e) e').hom) ≫
        H.map ((u ⊵ᵣ e) ⊵ᵣ e')
    simp only [Category.assoc]
    rw [← hl, ← MonoidalRightAction.comp_actionHomLeft_assoc, ← hl]
    simp
  revert e
  refine π₁.isDeligneKellyProduct.app_eq
    ((⟨inferInstance, inferInstance, E₁.preservesColimits_tensorRight e'⟩ :
      IsCocontinuousLinear k (tensorRight e')).comp (Z'.isCocontinuousLinear_right' _))
    (((Z.isCocontinuousLinear_right' _).comp (Z.isCocontinuousLinear_right e')).comp hH) _ _
    (fun {c c'} u ↦ ?_) (fun {c c'} u ↦ ?_) fun q ↦ ?_
  · change H.obj _ ⊴ᵣ (u ▷ e') ≫ (μ' _ (c' ⊗ e')).hom ≫ H.map (αᵣ _ c' e').hom =
      ((μ' _ (c ⊗ e')).hom ≫ H.map (αᵣ _ c e').hom) ≫ H.map ((_ ⊴ᵣ u) ⊵ᵣ e')
    rw [reassoc_of% hr, Category.assoc, ← H.map_comp, ← H.map_comp]
    simp
  · change H.obj _ ⊴ᵣ (u ▷ e') ≫ (αᵣ _ c' e').hom ≫ (μ' _ c').hom ⊵ᵣ e' ≫ (μ' _ e').hom =
      ((αᵣ _ c e').hom ≫ (μ' _ c).hom ⊵ᵣ e' ≫ (μ' _ e').hom) ≫ H.map ((_ ⊴ᵣ u) ⊵ᵣ e')
    simp only [Category.assoc]
    rw [← hl, ← MonoidalRightAction.comp_actionHomLeft_assoc, ← hr]
    simp
  revert e'
  refine π₁.isDeligneKellyProduct.app_eq
    ((⟨inferInstance, inferInstance, E₁.preservesColimits_tensorLeft _⟩ :
      IsCocontinuousLinear k (tensorLeft (π₁.box.obj q))).comp (Z'.isCocontinuousLinear_right' _))
    ((Z.isCocontinuousLinear_right' _).comp hH) _ _
    (fun {c c'} u ↦ ?_) (fun {c c'} u ↦ ?_) fun q' ↦ ?_
  · change H.obj _ ⊴ᵣ (π₁.box.obj q ◁ u) ≫ (μ' _ (_ ⊗ c')).hom ≫ H.map (αᵣ _ _ c').hom =
      ((μ' _ (_ ⊗ c)).hom ≫ H.map (αᵣ _ _ c).hom) ≫ H.map ((_ ⊙ᵣ π₁.box.obj q) ⊴ᵣ u)
    rw [reassoc_of% hr, Category.assoc, ← H.map_comp, ← H.map_comp]
    simp
  · change H.obj _ ⊴ᵣ (π₁.box.obj q ◁ u) ≫ (αᵣ _ _ c').hom ≫ (μ' _ _).hom ⊵ᵣ c' ≫
        (μ' _ c').hom =
      ((αᵣ _ _ c).hom ≫ (μ' _ _).hom ⊵ᵣ c ≫ (μ' _ c).hom) ≫
        H.map ((_ ⊙ᵣ π₁.box.obj q) ⊴ᵣ u)
    simp only [Category.assoc]
    rw [← hr, ← MonoidalRightAction.action_exchange_assoc]
    simp
  obtain ⟨m, n⟩ := y
  change (_ : H.obj (b.box.obj (m, n)) ⊙ᵣ (π₁.box.obj q ⊗ π₁.box.obj q') ⟶
    H.obj ((b.box.obj (m, n) ⊙ᵣ π₁.box.obj q) ⊙ᵣ π₁.box.obj q')) = _
  rw [← cancel_epi (H.obj (b.box.obj (m, n)) ⊴ᵣ δ π₁.box q q'), reassoc_of% hr, hp, hp,
    ← cancel_mono (H.map ((b.rightIso m n q).hom ⊵ᵣ π₁.box.obj q') ≫
      H.map (b.rightIso _ _ q').hom ≫ (φ ((m ⊙ᵣ q.1) ⊙ᵣ q'.1) ((n ⊙ᵣ q.2) ⊙ᵣ q'.2)).hom)]
  simp only [Category.assoc]
  rw [← H.map_comp_assoc, ← H.map_comp_assoc, ← H.map_comp_assoc, Category.assoc, Category.assoc,
    ← b.rightIso_assoc, H.map_comp_assoc, hφ, reassoc_of% (b.rightPairIso_spec b' F G φ),
    ← reassoc_of% hl, hp, b.rightPairIso_spec, ← MonoidalRightAction.comp_actionHomLeft_assoc,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, Category.assoc, b.rightPairIso_spec]
  have hn := b'.rightIso_naturality (μᵣ F.functor.toFunctor m q.1)
    (μᵣ G.functor.toFunctor n q.2) (𝟙 q')
  simp at hn
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  have ht : (αᵣ (H.obj (b.box.obj (m, n))) (π₁.box.obj q) (π₁.box.obj q')).hom ≫
      ((φ m n).hom ⊵ᵣ π₁.box.obj q) ⊵ᵣ π₁.box.obj q' =
      (φ m n).hom ⊵ᵣ (π₁.box.obj q ⊗ π₁.box.obj q') ≫ (αᵣ _ _ _).hom := by simp
  rw [reassoc_of% hn, reassoc_of% ht,
    MonoidalRightAction.action_exchange_assoc, ← reassoc_of% (b'.rightIso_assoc
      (F.functor.toFunctor.obj m) (G.functor.toFunctor.obj n) q q'),
    ← b'.box.map_comp, ← b'.box.map_comp, ← b'.box.map_comp]
  refine congrArg (fun t ↦ _ ≫ _ ≫ b'.box.map t) (Prod.ext ?_ ?_)
  · simp
  · simp

/-- The comparison with the right action is unital. -/
theorem rightComparison_unit (z : Z.carrier) :
    (ρᵣ (H.obj z)).hom = (μ' z (𝟙_ E₁.carrier)).hom ≫ H.map (ρᵣ z).hom := by
  have := Z'.isLocallyPresentable
  revert z
  refine b.isDeligneKellyProduct.app_eq (hH.comp (Z'.isCocontinuousLinear_right (𝟙_ _))) hH _ _
    (fun {z z'} u ↦ ?_) (fun {z z'} u ↦ ?_) fun y ↦ ?_
  · change H.map u ⊵ᵣ 𝟙_ E₁.carrier ≫ (ρᵣ (H.obj z')).hom = (ρᵣ (H.obj z)).hom ≫ H.map u
    simp
  · change H.map u ⊵ᵣ 𝟙_ E₁.carrier ≫ (μ' z' _).hom ≫ H.map (ρᵣ z').hom =
      ((μ' z _).hom ≫ H.map (ρᵣ z).hom) ≫ H.map u
    rw [reassoc_of% hl, Category.assoc, ← H.map_comp, ← H.map_comp]
    simp
  obtain ⟨m, n⟩ := y
  change (_ : H.obj (b.box.obj (m, n)) ⊙ᵣ 𝟙_ E₁.carrier ⟶ H.obj (b.box.obj (m, n))) = _
  rw [← cancel_epi (H.obj (b.box.obj (m, n)) ⊴ᵣ η π₁.box), reassoc_of% hr, hp,
    ← cancel_mono (φ m n).hom]
  simp only [Category.assoc]
  rw [← H.map_comp_assoc, ← b.rightIso_unit, H.map_comp_assoc, hφ,
    reassoc_of% (b.rightPairIso_spec b' F G φ),
    MonoidalRightAction.actionUnitIso_hom_naturality,
    MonoidalRightAction.action_exchange_assoc, ← b'.rightIso_unit, ← b'.box.map_comp]
  refine congrArg (fun t ↦ _ ≫ _ ≫ b'.box.map t) (Prod.ext ?_ ?_)
  · exact μᵣ_unitality F.functor.toFunctor m
  · exact μᵣ_unitality G.functor.toFunctor n

end Right

section Middle

variable (μ₁ : ∀ (e : E.carrier) (z : Z.carrier), e ⊙ₗ H.obj z ≅ H.obj (e ⊙ₗ z))
  (hl₁ : ∀ {e e'} (f : e ⟶ e') z,
    f ⊵ₗ H.obj z ≫ (μ₁ e' z).hom = (μ₁ e z).hom ≫ H.map (f ⊵ₗ z))
  (hr₁ : ∀ e {z z'} (g : z ⟶ z'),
    e ⊴ₗ H.map g ≫ (μ₁ e z').hom = (μ₁ e z).hom ≫ H.map (e ⊴ₗ g))
  (hp₁ : ∀ p m n, (μ₁ (π.box.obj p) (b.box.obj (m, n))).hom =
    (b.leftPairIso b' F G φ p m n).hom)
  (μ₂ : ∀ (z : Z.carrier) (e : E₁.carrier), H.obj z ⊙ᵣ e ≅ H.obj (z ⊙ᵣ e))
  (hr₂ : ∀ z {e e'} (f : e ⟶ e'),
    H.obj z ⊴ᵣ f ≫ (μ₂ z e').hom = (μ₂ z e).hom ≫ H.map (z ⊴ᵣ f))
  (hl₂ : ∀ {z z'} (g : z ⟶ z') e,
    H.map g ⊵ᵣ e ≫ (μ₂ z' e).hom = (μ₂ z e).hom ≫ H.map (g ⊵ᵣ e))
  (hp₂ : ∀ m n q, (μ₂ (b.box.obj (m, n)) (π₁.box.obj q)).hom =
    (b.rightPairIso b' F G φ m n q).hom)

include hH hφ hl₁ hr₁ hp₁ hr₂ hl₂ hp₂

/-- The two comparisons commute past the middle isomorphisms. -/
theorem comparison_middle (e : E.carrier) (z : Z.carrier) (d : E₁.carrier) :
    (μ₁ e z).hom ⊵ᵣ d ≫ (μ₂ (e ⊙ₗ z) d).hom ≫ H.map (BimoduleCategory.middle k e z d).hom =
      (BimoduleCategory.middle k e (H.obj z) d).hom ≫ e ⊴ₗ (μ₂ z d).hom ≫
        (μ₁ e (z ⊙ᵣ d)).hom := by
  have := Z'.isLocallyPresentable
  revert z
  refine b.isDeligneKellyProduct.app_eq
    (hH.comp ((Z'.isCocontinuousLinear_left e).comp (Z'.isCocontinuousLinear_right d)))
    (((Z.isCocontinuousLinear_right d).comp (Z.isCocontinuousLinear_left e)).comp hH) _ _
    (fun {z z'} u ↦ ?_) (fun {z z'} u ↦ ?_) fun y ↦ ?_
  · change (e ⊴ₗ H.map u) ⊵ᵣ d ≫ (μ₁ e z').hom ⊵ᵣ d ≫ (μ₂ _ d).hom ≫ H.map _ =
      ((μ₁ e z).hom ⊵ᵣ d ≫ (μ₂ _ d).hom ≫ H.map _) ≫ H.map (e ⊴ₗ (u ⊵ᵣ d))
    rw [← MonoidalRightAction.comp_actionHomLeft_assoc, hr₁,
      MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% hl₂, Category.assoc,
      Category.assoc, ← H.map_comp, ← H.map_comp, BimoduleCategory.middle_naturality]
  · change (e ⊴ₗ H.map u) ⊵ᵣ d ≫ (BimoduleCategory.middle k e _ d).hom ≫ e ⊴ₗ (μ₂ z' d).hom ≫
        (μ₁ e _).hom =
      ((BimoduleCategory.middle k e _ d).hom ≫ e ⊴ₗ (μ₂ z d).hom ≫ (μ₁ e _).hom) ≫
        H.map (e ⊴ₗ (u ⊵ᵣ d))
    simp only [Category.assoc]
    rw [reassoc_of% (BimoduleCategory.middle_naturality (k := k) e (H.map u) d), ← hr₁,
      ← MonoidalLeftAction.actionHomRight_comp_assoc, hl₂,
      MonoidalLeftAction.actionHomRight_comp_assoc]
  revert e
  refine π.isDeligneKellyProduct.app_eq
    ((Z'.isCocontinuousLinear_left' _).comp (Z'.isCocontinuousLinear_right d))
    ((Z.isCocontinuousLinear_left' _).comp hH) _ _
    (fun {c c'} u ↦ ?_) (fun {c c'} u ↦ ?_) fun p ↦ ?_
  · change (u ⊵ₗ H.obj _) ⊵ᵣ d ≫ (μ₁ c' _).hom ⊵ᵣ d ≫ (μ₂ _ d).hom ≫ H.map _ =
      ((μ₁ c _).hom ⊵ᵣ d ≫ (μ₂ _ d).hom ≫ H.map _) ≫ H.map (u ⊵ₗ (_ ⊙ᵣ d))
    rw [← MonoidalRightAction.comp_actionHomLeft_assoc, hl₁,
      MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% hl₂, Category.assoc,
      Category.assoc, ← H.map_comp, ← H.map_comp, BimoduleCategory.middle_naturality_left]
  · change (u ⊵ₗ H.obj _) ⊵ᵣ d ≫ (BimoduleCategory.middle k c' _ d).hom ≫ c' ⊴ₗ (μ₂ _ d).hom ≫
        (μ₁ c' _).hom =
      ((BimoduleCategory.middle k c _ d).hom ≫ c ⊴ₗ (μ₂ _ d).hom ≫ (μ₁ c _).hom) ≫
        H.map (u ⊵ₗ (_ ⊙ᵣ d))
    simp only [Category.assoc]
    rw [reassoc_of% (BimoduleCategory.middle_naturality_left (k := k) u (H.obj (b.box.obj y)) d),
      ← hl₁, MonoidalLeftAction.action_exchange_assoc]
  revert d
  refine π₁.isDeligneKellyProduct.app_eq
    (Z'.isCocontinuousLinear_right' _)
    (((Z.isCocontinuousLinear_right' _).comp (Z.isCocontinuousLinear_left _)).comp hH) _ _
    (fun {c c'} u ↦ ?_) (fun {c c'} u ↦ ?_) fun q ↦ ?_
  · change (_ ⊙ₗ H.obj _) ⊴ᵣ u ≫ (μ₁ _ _).hom ⊵ᵣ c' ≫ (μ₂ _ c').hom ≫ H.map _ =
      ((μ₁ _ _).hom ⊵ᵣ c ≫ (μ₂ _ c).hom ≫ H.map _) ≫ H.map (_ ⊴ₗ (_ ⊴ᵣ u))
    rw [MonoidalRightAction.action_exchange_assoc, reassoc_of% hr₂, Category.assoc,
      Category.assoc, ← H.map_comp, ← H.map_comp, BimoduleCategory.middle_naturality_right]
  · change (_ ⊙ₗ H.obj _) ⊴ᵣ u ≫ (BimoduleCategory.middle k _ _ c').hom ≫
        _ ⊴ₗ (μ₂ _ c').hom ≫ (μ₁ _ _).hom =
      ((BimoduleCategory.middle k _ _ c).hom ≫ _ ⊴ₗ (μ₂ _ c).hom ≫ (μ₁ _ _).hom) ≫
        H.map (_ ⊴ₗ (_ ⊴ᵣ u))
    simp only [Category.assoc]
    rw [reassoc_of% (BimoduleCategory.middle_naturality_right (k := k) (π.box.obj p)
        (H.obj (b.box.obj y)) u), ← hr₁, ← MonoidalLeftAction.actionHomRight_comp_assoc, hr₂,
      MonoidalLeftAction.actionHomRight_comp_assoc]
  obtain ⟨m, n⟩ := y
  change (_ : (π.box.obj p ⊙ₗ H.obj (b.box.obj (m, n))) ⊙ᵣ π₁.box.obj q ⟶
    H.obj (π.box.obj p ⊙ₗ (b.box.obj (m, n) ⊙ᵣ π₁.box.obj q))) = _
  rw [← cancel_mono (H.map (π.box.obj p ⊴ₗ (b.rightIso m n q).hom) ≫
    H.map (b.leftIso p _ _).hom ≫ (φ (p.1 ⊙ₗ (m ⊙ᵣ q.1)) (p.2 ⊙ₗ (n ⊙ᵣ q.2))).hom)]
  simp only [Category.assoc]
  rw [← H.map_comp_assoc, ← H.map_comp_assoc, Category.assoc, ← b.leftIso_rightIso,
    H.map_comp_assoc, H.map_comp_assoc, ← reassoc_of% hl₂, hφ, hp₂, hp₁,
    reassoc_of% (b.rightPairIso_spec b' F G φ),
    ← MonoidalRightAction.comp_actionHomLeft_assoc,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, Category.assoc, b.leftPairIso_spec,
    ← reassoc_of% hr₁, hp₁, b.leftPairIso_spec,
    ← MonoidalLeftAction.actionHomRight_comp_assoc,
    ← MonoidalLeftAction.actionHomRight_comp_assoc, Category.assoc, hp₂, b.rightPairIso_spec]
  have hn := b'.rightIso_naturality (μₗ F.functor.toFunctor p.1 m) (μₗ G.functor.toFunctor p.2 n)
    (𝟙 q)
  have hn' := b'.leftIso_naturality (𝟙 p) (μᵣ F.functor.toFunctor m q.1)
    (μᵣ G.functor.toFunctor n q.2)
  simp at hn hn'
  simp only [MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
    Category.assoc]
  rw [reassoc_of% hn, reassoc_of% hn', ← reassoc_of% (BimoduleCategory.middle_naturality (k := k)
      (π.box.obj p) (φ m n).hom (π₁.box.obj q)),
    ← reassoc_of% (b'.leftIso_rightIso p (F.functor.toFunctor.obj m) (G.functor.toFunctor.obj n) q),
    ← b'.box.map_comp, ← b'.box.map_comp, ← b'.box.map_comp, ← b'.box.map_comp]
  refine congrArg (fun t ↦ _ ≫ _ ≫ _ ≫ b'.box.map t) (Prod.ext ?_ ?_)
  · exact F.functor.μ_middle p.1 m q.1
  · exact G.functor.μ_middle p.2 n q.2

omit hH hr₁ hl₂ in
/-- The equation between centred structures at a pair, from its components. -/
private theorem comparison_centered_pair {p : C.carrier × D.carrier}
    {q : C₁.carrier × D₁.carrier} {e : E.carrier} {e₁ : E₁.carrier} (li : e ⟶ π.box.obj p)
    (li₁ : e₁ ≅ π₁.box.obj q) {m : M.carrier} {n : N.carrier}
    (cM : p.1 ⊙ₗ m ⟶ m ⊙ᵣ q.1) (cN : p.2 ⊙ₗ n ⟶ n ⊙ᵣ q.2)
    (cM' : p.1 ⊙ₗ F.functor.toFunctor.obj m ⟶ F.functor.toFunctor.obj m ⊙ᵣ q.1)
    (cN' : p.2 ⊙ₗ G.functor.toFunctor.obj n ⟶ G.functor.toFunctor.obj n ⊙ᵣ q.2)
    (c : e ⊙ₗ b.box.obj (m, n) ⟶ b.box.obj (m, n) ⊙ᵣ e₁)
    (c' : ∀ w : Z'.carrier, e ⊙ₗ w ⟶ w ⊙ᵣ e₁)
    (hn : ∀ {w w'} (g : w ⟶ w'), e ⊴ₗ g ≫ c' w' = c' w ≫ g ⊵ᵣ e₁)
    (hc : c ≫ b.box.obj (m, n) ⊴ᵣ li₁.hom ≫ (b.rightIso m n q).hom =
      li ⊵ₗ _ ≫ (b.leftIso p m n).hom ≫ b.box.map (cM ×ₘ cN))
    (hc' : c' (b'.box.obj (F.functor.toFunctor.obj m, G.functor.toFunctor.obj n)) ≫
        _ ⊴ᵣ li₁.hom ≫ (b'.rightIso _ _ q).hom =
      li ⊵ₗ _ ≫ (b'.leftIso p _ _).hom ≫ b'.box.map (cM' ×ₘ cN'))
    (hM : μₗ F.functor.toFunctor p.1 m ≫ F.functor.toFunctor.map cM =
      cM' ≫ μᵣ F.functor.toFunctor m q.1)
    (hN : μₗ G.functor.toFunctor p.2 n ≫ G.functor.toFunctor.map cN =
      cN' ≫ μᵣ G.functor.toFunctor n q.2) :
    (μ₁ e (b.box.obj (m, n))).hom ≫ H.map c =
      c' (H.obj (b.box.obj (m, n))) ≫ (μ₂ (b.box.obj (m, n)) e₁).hom := by
  refine (cancel_mono (((MonoidalRightAction.actionLeft E₁.carrier (b.box.obj (m, n)) ⋙ H).mapIso
    li₁ ≪≫ H.mapIso (b.rightIso m n q) ≪≫ φ (m ⊙ᵣ q.1) (n ⊙ᵣ q.2)).hom)).1 ?_
  change ((μ₁ e _).hom ≫ H.map c) ≫ H.map (_ ⊴ᵣ li₁.hom) ≫ H.map (b.rightIso m n q).hom ≫ _ =
    (c' _ ≫ (μ₂ _ e₁).hom) ≫ H.map (_ ⊴ᵣ li₁.hom) ≫ H.map (b.rightIso m n q).hom ≫ _
  simp only [Category.assoc]
  rw [← H.map_comp_assoc, ← H.map_comp_assoc, Category.assoc, hc, H.map_comp_assoc,
    H.map_comp_assoc, ← reassoc_of% hl₁, hφ, hp₁, reassoc_of% (b.leftPairIso_spec b' F G φ),
    ← reassoc_of% hr₂, hp₂, b.rightPairIso_spec, MonoidalRightAction.action_exchange_assoc,
    ← reassoc_of% (hn (φ m n).hom), reassoc_of% hc',
    MonoidalLeftAction.action_exchange_assoc, ← b'.box.map_comp, ← b'.box.map_comp]
  refine congrArg (fun t ↦ _ ≫ _ ≫ _ ≫ b'.box.map t) (Prod.ext ?_ ?_)
  · exact hM
  · exact hN

/-- The comparisons carry the centred structures for the first product to each other. -/
theorem comparison_centeredLeft (a : PA.carrier) (z : Z.carrier) :
    (μ₁ (E.central.left.obj a).1 z).hom ≫ H.map (Z.centeredLeft.iso a z).hom =
      (Z'.centeredLeft.iso a (H.obj z)).hom ≫ (μ₂ z (E₁.central.left.obj a).1).hom := by
  have := Z'.isLocallyPresentable
  revert z
  refine b.isDeligneKellyProduct.app_eq (hH.comp (Z'.isCocontinuousLinear_left _))
    ((Z.isCocontinuousLinear_right _).comp hH) _ _
    (fun {z z'} u ↦ ?_) (fun {z z'} u ↦ ?_) fun y ↦ ?_
  · change _ ⊴ₗ H.map u ≫ (μ₁ _ z').hom ≫ H.map (Z.centeredLeft.iso a z').hom =
      ((μ₁ _ z).hom ≫ H.map (Z.centeredLeft.iso a z).hom) ≫ H.map (u ⊵ᵣ _)
    rw [reassoc_of% hr₁, Category.assoc, ← H.map_comp, ← H.map_comp,
      Z.centeredLeft.naturality_right]
  · change _ ⊴ₗ H.map u ≫ (Z'.centeredLeft.iso a _).hom ≫ (μ₂ z' _).hom =
      ((Z'.centeredLeft.iso a _).hom ≫ (μ₂ z _).hom) ≫ H.map (u ⊵ᵣ _)
    rw [reassoc_of% Z'.centeredLeft.naturality_right, Category.assoc, hl₂]
  revert a
  refine πA.isDeligneKellyProduct.app_eq
    ((⟨E.central.left_additive, E.central.left_linear, E.central.left_preservesColimits⟩ :
      IsCocontinuousLinear k (E.central.left ⋙ DrinfeldCenter.forget E.carrier)).comp
        (Z'.isCocontinuousLinear_left' _))
    (((⟨E₁.central.left_additive, E₁.central.left_linear,
      E₁.central.left_preservesColimits⟩ :
      IsCocontinuousLinear k (E₁.central.left ⋙ DrinfeldCenter.forget E₁.carrier)).comp
        (Z.isCocontinuousLinear_right' _)).comp hH) _ _
    (fun {c c'} u ↦ ?_) (fun {c c'} u ↦ ?_) fun x ↦ ?_
  · change (E.central.left.map u).f ⊵ₗ H.obj _ ≫ (μ₁ _ _).hom ≫ H.map _ =
      ((μ₁ _ _).hom ≫ H.map _) ≫ H.map (_ ⊴ᵣ (E₁.central.left.map u).f)
    rw [reassoc_of% hl₁, Category.assoc, ← H.map_comp, ← H.map_comp,
      Z.centeredLeft.naturality_left]
  · change (E.central.left.map u).f ⊵ₗ H.obj _ ≫ (Z'.centeredLeft.iso c' _).hom ≫ (μ₂ _ _).hom =
      ((Z'.centeredLeft.iso c _).hom ≫ (μ₂ _ _).hom) ≫
        H.map (_ ⊴ᵣ (E₁.central.left.map u).f)
    rw [reassoc_of% Z'.centeredLeft.naturality_left, Category.assoc, hr₂]
  obtain ⟨m, n⟩ := y
  change (_ : (E.central.left.obj (πA.box.obj x)).1 ⊙ₗ H.obj (b.box.obj (m, n)) ⟶
    H.obj (b.box.obj (m, n) ⊙ᵣ (E₁.central.left.obj (πA.box.obj x)).1)) = _
  exact b.comparison_centered_pair b' F G φ hφ μ₁ hl₁ hp₁ μ₂ hr₂ hp₂ _ (π₁.leftIso.app x) _ _ _ _
    _ (fun w ↦ (Z'.centeredLeft.iso (πA.box.obj x) w).hom)
    (fun g ↦ Z'.centeredLeft.naturality_right _ g) (b.centeredLeft x m n) (b'.centeredLeft x _ _)
    (F.centered_left x.1 m) (G.centered_left x.2 n)

/-- The comparisons carry the centred structures for the reverse of the second product to each
other. -/
theorem comparison_centeredRight (a : PB.carrier) (z : Z.carrier) :
    (μ₁ (E.central.right.obj a).1 z).hom ≫ H.map (Z.centeredRight.iso a z).hom =
      (Z'.centeredRight.iso a (H.obj z)).hom ≫ (μ₂ z (E₁.central.right.obj a).1).hom := by
  have := Z'.isLocallyPresentable
  revert z
  refine b.isDeligneKellyProduct.app_eq (hH.comp (Z'.isCocontinuousLinear_left _))
    ((Z.isCocontinuousLinear_right _).comp hH) _ _
    (fun {z z'} u ↦ ?_) (fun {z z'} u ↦ ?_) fun y ↦ ?_
  · change _ ⊴ₗ H.map u ≫ (μ₁ _ z').hom ≫ H.map (Z.centeredRight.iso a z').hom =
      ((μ₁ _ z).hom ≫ H.map (Z.centeredRight.iso a z).hom) ≫ H.map (u ⊵ᵣ _)
    rw [reassoc_of% hr₁, Category.assoc, ← H.map_comp, ← H.map_comp,
      Z.centeredRight.naturality_right]
  · change _ ⊴ₗ H.map u ≫ (Z'.centeredRight.iso a _).hom ≫ (μ₂ z' _).hom =
      ((Z'.centeredRight.iso a _).hom ≫ (μ₂ z _).hom) ≫ H.map (u ⊵ᵣ _)
    rw [reassoc_of% Z'.centeredRight.naturality_right, Category.assoc, hl₂]
  revert a
  refine πB.isDeligneKellyProduct.app_eq
    ((⟨E.central.right_additive, E.central.right_linear, E.central.right_preservesColimits⟩ :
      IsCocontinuousLinear k (E.central.right ⋙ DrinfeldCenter.forget E.carrier)).comp
        (Z'.isCocontinuousLinear_left' _))
    (((⟨E₁.central.right_additive, E₁.central.right_linear,
      E₁.central.right_preservesColimits⟩ :
      IsCocontinuousLinear k (E₁.central.right ⋙ DrinfeldCenter.forget E₁.carrier)).comp
        (Z.isCocontinuousLinear_right' _)).comp hH) _ _
    (fun {c c'} u ↦ ?_) (fun {c c'} u ↦ ?_) fun x ↦ ?_
  · change (E.central.right.map u).f ⊵ₗ H.obj _ ≫ (μ₁ _ _).hom ≫ H.map _ =
      ((μ₁ _ _).hom ≫ H.map _) ≫ H.map (_ ⊴ᵣ (E₁.central.right.map u).f)
    rw [reassoc_of% hl₁, Category.assoc, ← H.map_comp, ← H.map_comp,
      Z.centeredRight.naturality_left]
  · change (E.central.right.map u).f ⊵ₗ H.obj _ ≫ (Z'.centeredRight.iso c' _).hom ≫ (μ₂ _ _).hom =
      ((Z'.centeredRight.iso c _).hom ≫ (μ₂ _ _).hom) ≫
        H.map (_ ⊴ᵣ (E₁.central.right.map u).f)
    rw [reassoc_of% Z'.centeredRight.naturality_left, Category.assoc, hr₂]
  obtain ⟨m, n⟩ := y
  change (_ : (E.central.right.obj (πB.box.obj x)).1 ⊙ₗ H.obj (b.box.obj (m, n)) ⟶
    H.obj (b.box.obj (m, n) ⊙ᵣ (E₁.central.right.obj (πB.box.obj x)).1)) = _
  exact b.comparison_centered_pair b' F G φ hφ μ₁ hl₁ hp₁ μ₂ hr₂ hp₂ _ (π₁.rightIso.app x) _ _ _ _
    _ (fun w ↦ (Z'.centeredRight.iso (πB.box.obj x) w).hom)
    (fun g ↦ Z'.centeredRight.naturality_right _ g) (b.centeredRight x m n) (b'.centeredRight x _ _)
    (F.centered_right x.1 m) (G.centered_right x.2 n)

end Middle

end Canon.CenteredBimoduleProduct
