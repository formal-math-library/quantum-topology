import Canon.Other.Proofs.HigherCategory.BraidedMorita.InducedFunctor
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.BifunctorExtension
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.PairBifunctor
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleActions
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Induced.Vertical

/-!
# Comparisons of the actions along a product of functors of centred bimodules

For products of centred bimodules and functors `F` and `G` of the factors, the extension of
`(m, n) ↦ F m ⊠ G n` to the products commutes with both actions by natural isomorphisms which on
pairs are those of `F` and `G`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 4.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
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

/-- The pair of functors extends to a cocontinuous linear functor of the products. -/
theorem exists_functor : ∃ (H : Z.carrier ⥤ Z'.carrier), IsCocontinuousLinear k H ∧
    ∃ φ : ∀ (m : M.carrier) (n : N.carrier), H.obj (b.box.obj (m, n)) ≅
        b'.box.obj (F.functor.toFunctor.obj m, G.functor.toFunctor.obj n),
      ∀ {m₁ m₂ : M.carrier} (f : m₁ ⟶ m₂) {n₁ n₂ : N.carrier} (g : n₁ ⟶ n₂),
        H.map (b.box.map (f ×ₘ g)) ≫ (φ m₂ n₂).hom =
          (φ m₁ n₁).hom ≫ b'.box.map (F.functor.toFunctor.map f ×ₘ G.functor.toFunctor.map g) := by
  have := Z'.isLocallyPresentable
  obtain ⟨H, hH, ⟨e⟩⟩ := b.isDeligneKellyProduct.exists_functor_pairs
    (F.functor.toFunctor.prod G.functor.toFunctor ⋙ b'.box)
    (b'.isDeligneKellyProduct.isCocontinuousBilinear.prod_comp F.isCocontinuousLinear
      G.isCocontinuousLinear)
  exact ⟨H, hH, fun m n ↦ e.app (m, n), fun f _ _ g ↦ e.hom.naturality (f ×ₘ g)⟩

variable {H : Z.carrier ⥤ Z'.carrier} (hH : IsCocontinuousLinear k H)
  (φ : ∀ (m : M.carrier) (n : N.carrier), H.obj (b.box.obj (m, n)) ≅
    b'.box.obj (F.functor.toFunctor.obj m, G.functor.toFunctor.obj n))
  (hφ : ∀ {m₁ m₂ : M.carrier} (f : m₁ ⟶ m₂) {n₁ n₂ : N.carrier} (g : n₁ ⟶ n₂),
    H.map (b.box.map (f ×ₘ g)) ≫ (φ m₂ n₂).hom =
      (φ m₁ n₁).hom ≫ b'.box.map (F.functor.toFunctor.map f ×ₘ G.functor.toFunctor.map g))

/-- The comparison with the left action on pairs. -/
noncomputable def leftPairIso (p : C.carrier × D.carrier) (m : M.carrier) (n : N.carrier) :
    π.box.obj p ⊙ₗ H.obj (b.box.obj (m, n)) ≅ H.obj (π.box.obj p ⊙ₗ b.box.obj (m, n)) :=
  (actionLeft Z'.carrier (π.box.obj p)).mapIso (φ m n) ≪≫ b'.leftIso p _ _ ≪≫
    b'.box.mapIso (Iso.prod (Functor.LeftLinear.μₗIso F.functor.toFunctor p.1 m)
      (Functor.LeftLinear.μₗIso G.functor.toFunctor p.2 n)) ≪≫
    (φ (p.1 ⊙ₗ m) (p.2 ⊙ₗ n)).symm ≪≫ H.mapIso (b.leftIso p m n).symm

theorem leftPairIso_spec (p : C.carrier × D.carrier) (m : M.carrier) (n : N.carrier) :
    (b.leftPairIso b' F G φ p m n).hom ≫ H.map (b.leftIso p m n).hom ≫
        (φ (p.1 ⊙ₗ m) (p.2 ⊙ₗ n)).hom =
      π.box.obj p ⊴ₗ (φ m n).hom ≫ (b'.leftIso p _ _).hom ≫
        b'.box.map (μₗ F.functor.toFunctor p.1 m ×ₘ μₗ G.functor.toFunctor p.2 n) := by
  change (π.box.obj p ⊴ₗ (φ m n).hom ≫ (b'.leftIso p _ _).hom ≫
    b'.box.map (μₗ F.functor.toFunctor p.1 m ×ₘ μₗ G.functor.toFunctor p.2 n) ≫
      (φ (p.1 ⊙ₗ m) (p.2 ⊙ₗ n)).inv ≫ H.map (b.leftIso p m n).inv) ≫ _ = _
  simp [← Functor.map_comp_assoc]

include hH hφ in
/-- The comparison with the left action, natural in both variables. -/
theorem exists_leftComparison :
    ∃ μ : ∀ (e : E.carrier) (z : Z.carrier), e ⊙ₗ H.obj z ≅ H.obj (e ⊙ₗ z),
      (∀ {e e'} (f : e ⟶ e') z, f ⊵ₗ H.obj z ≫ (μ e' z).hom = (μ e z).hom ≫ H.map (f ⊵ₗ z)) ∧
      (∀ e {z z'} (g : z ⟶ z'), e ⊴ₗ H.map g ≫ (μ e z').hom = (μ e z).hom ≫ H.map (e ⊴ₗ g)) ∧
      ∀ p m n, (μ (π.box.obj p) (b.box.obj (m, n))).hom =
        (b.leftPairIso b' F G φ p m n).hom := by
  have := Z'.isLocallyPresentable
  obtain ⟨η, hη⟩ := π.isDeligneKellyProduct.exists_bifunctor_natIso b.isDeligneKellyProduct
    (T := curriedAction E.carrier Z'.carrier ⋙ (Functor.whiskeringLeft _ _ _).obj H)
    (T' := curriedAction E.carrier Z.carrier ⋙ (Functor.whiskeringRight _ _ _).obj H)
    (fun e ↦ hH.comp (Z'.isCocontinuousLinear_left e))
    (fun z ↦ Z'.isCocontinuousLinear_left' (H.obj z))
    (fun e ↦ (Z.isCocontinuousLinear_left e).comp hH)
    (fun z ↦ (Z.isCocontinuousLinear_left' z).comp hH)
    (fun p y ↦ b.leftPairIso b' F G φ p y.1 y.2)
    (fun {p p'} f y ↦ by
      obtain ⟨m, n⟩ := y
      change π.box.map f ⊵ₗ H.obj (b.box.obj (m, n)) ≫ (b.leftPairIso b' F G φ p' m n).hom =
        (b.leftPairIso b' F G φ p m n).hom ≫ H.map (π.box.map f ⊵ₗ b.box.obj (m, n))
      have hl := b.leftIso_naturality f (𝟙 m) (𝟙 n)
      have hl' := b'.leftIso_naturality f (𝟙 (F.functor.toFunctor.obj m))
        (𝟙 (G.functor.toFunctor.obj n))
      simp at hl hl'
      rw [← cancel_mono (H.map (b.leftIso p' m n).hom ≫ (φ (p'.1 ⊙ₗ m) (p'.2 ⊙ₗ n)).hom)]
      simp only [Category.assoc]
      rw [leftPairIso_spec, ← H.map_comp_assoc, hl, H.map_comp_assoc, hφ,
        reassoc_of% (b.leftPairIso_spec b' F G φ p m n),
        ← MonoidalLeftAction.action_exchange_assoc, reassoc_of% hl', ← b'.box.map_comp,
        ← b'.box.map_comp]
      simp)
    (fun p {y y'} g ↦ by
      obtain ⟨m, n⟩ := y
      obtain ⟨m', n'⟩ := y'
      obtain ⟨g, g'⟩ := g
      change π.box.obj p ⊴ₗ H.map (b.box.map (g ×ₘ g')) ≫ (b.leftPairIso b' F G φ p m' n').hom =
        (b.leftPairIso b' F G φ p m n).hom ≫ H.map (π.box.obj p ⊴ₗ b.box.map (g ×ₘ g'))
      have hl := b.leftIso_naturality (𝟙 p) g g'
      have hl' := b'.leftIso_naturality (𝟙 p) (F.functor.toFunctor.map g)
        (G.functor.toFunctor.map g')
      simp at hl hl'
      rw [← cancel_mono (H.map (b.leftIso p m' n').hom ≫ (φ (p.1 ⊙ₗ m') (p.2 ⊙ₗ n')).hom)]
      simp only [Category.assoc]
      rw [leftPairIso_spec, ← H.map_comp_assoc, hl, H.map_comp_assoc, hφ,
        reassoc_of% (b.leftPairIso_spec b' F G φ p m n),
        ← MonoidalLeftAction.actionHomRight_comp_assoc, hφ,
        MonoidalLeftAction.actionHomRight_comp_assoc, reassoc_of% hl', ← b'.box.map_comp,
        ← b'.box.map_comp]
      simp)
  refine ⟨fun e z ↦ (η.app e).app z, fun {e e'} f z ↦ congr_app (η.hom.naturality f) z,
    fun e {z z'} g ↦ (η.hom.app e).naturality g, fun p m n ↦ hη p (m, n)⟩

/-- The comparison with the right action on pairs. -/
noncomputable def rightPairIso (m : M.carrier) (n : N.carrier) (q : C₁.carrier × D₁.carrier) :
    H.obj (b.box.obj (m, n)) ⊙ᵣ π₁.box.obj q ≅ H.obj (b.box.obj (m, n) ⊙ᵣ π₁.box.obj q) :=
  (MonoidalRightAction.actionRight Z'.carrier (π₁.box.obj q)).mapIso (φ m n) ≪≫
    b'.rightIso _ _ q ≪≫
    b'.box.mapIso (Iso.prod (Functor.RightLinear.μᵣIso F.functor.toFunctor m q.1)
      (Functor.RightLinear.μᵣIso G.functor.toFunctor n q.2)) ≪≫
    (φ (m ⊙ᵣ q.1) (n ⊙ᵣ q.2)).symm ≪≫ H.mapIso (b.rightIso m n q).symm

theorem rightPairIso_spec (m : M.carrier) (n : N.carrier) (q : C₁.carrier × D₁.carrier) :
    (b.rightPairIso b' F G φ m n q).hom ≫ H.map (b.rightIso m n q).hom ≫
        (φ (m ⊙ᵣ q.1) (n ⊙ᵣ q.2)).hom =
      (φ m n).hom ⊵ᵣ π₁.box.obj q ≫ (b'.rightIso _ _ q).hom ≫
        b'.box.map (μᵣ F.functor.toFunctor m q.1 ×ₘ μᵣ G.functor.toFunctor n q.2) := by
  change ((φ m n).hom ⊵ᵣ π₁.box.obj q ≫ (b'.rightIso _ _ q).hom ≫
    b'.box.map (μᵣ F.functor.toFunctor m q.1 ×ₘ μᵣ G.functor.toFunctor n q.2) ≫
      (φ (m ⊙ᵣ q.1) (n ⊙ᵣ q.2)).inv ≫ H.map (b.rightIso m n q).inv) ≫ _ = _
  simp [← Functor.map_comp_assoc]

include hH hφ in
/-- The comparison with the right action, natural in both variables. -/
theorem exists_rightComparison :
    ∃ μ : ∀ (z : Z.carrier) (e : E₁.carrier), H.obj z ⊙ᵣ e ≅ H.obj (z ⊙ᵣ e),
      (∀ z {e e'} (f : e ⟶ e'), H.obj z ⊴ᵣ f ≫ (μ z e').hom = (μ z e).hom ≫ H.map (z ⊴ᵣ f)) ∧
      (∀ {z z'} (g : z ⟶ z') e, H.map g ⊵ᵣ e ≫ (μ z' e).hom = (μ z e).hom ≫ H.map (g ⊵ᵣ e)) ∧
      ∀ m n q, (μ (b.box.obj (m, n)) (π₁.box.obj q)).hom =
        (b.rightPairIso b' F G φ m n q).hom := by
  have := Z'.isLocallyPresentable
  obtain ⟨η, hη⟩ := π₁.isDeligneKellyProduct.exists_bifunctor_natIso b.isDeligneKellyProduct
    (T := MonoidalRightAction.curriedAction E₁.carrier Z'.carrier ⋙
      (Functor.whiskeringLeft _ _ _).obj H)
    (T' := MonoidalRightAction.curriedAction E₁.carrier Z.carrier ⋙
      (Functor.whiskeringRight _ _ _).obj H)
    (fun e ↦ hH.comp (Z'.isCocontinuousLinear_right e))
    (fun z ↦ Z'.isCocontinuousLinear_right' (H.obj z))
    (fun e ↦ (Z.isCocontinuousLinear_right e).comp hH)
    (fun z ↦ (Z.isCocontinuousLinear_right' z).comp hH)
    (fun q y ↦ b.rightPairIso b' F G φ y.1 y.2 q)
    (fun {q q'} f y ↦ by
      obtain ⟨m, n⟩ := y
      change H.obj (b.box.obj (m, n)) ⊴ᵣ π₁.box.map f ≫ (b.rightPairIso b' F G φ m n q').hom =
        (b.rightPairIso b' F G φ m n q).hom ≫ H.map (b.box.obj (m, n) ⊴ᵣ π₁.box.map f)
      have hr := b.rightIso_naturality (𝟙 m) (𝟙 n) f
      have hr' := b'.rightIso_naturality (𝟙 (F.functor.toFunctor.obj m))
        (𝟙 (G.functor.toFunctor.obj n)) f
      simp at hr hr'
      rw [← cancel_mono (H.map (b.rightIso m n q').hom ≫ (φ (m ⊙ᵣ q'.1) (n ⊙ᵣ q'.2)).hom)]
      simp only [Category.assoc]
      rw [rightPairIso_spec, ← H.map_comp_assoc, hr, H.map_comp_assoc, hφ,
        reassoc_of% (b.rightPairIso_spec b' F G φ m n q),
        MonoidalRightAction.action_exchange_assoc, reassoc_of% hr', ← b'.box.map_comp,
        ← b'.box.map_comp]
      simp)
    (fun q {y y'} g ↦ by
      obtain ⟨m, n⟩ := y
      obtain ⟨m', n'⟩ := y'
      obtain ⟨g, g'⟩ := g
      change H.map (b.box.map (g ×ₘ g')) ⊵ᵣ π₁.box.obj q ≫
          (b.rightPairIso b' F G φ m' n' q).hom =
        (b.rightPairIso b' F G φ m n q).hom ≫ H.map (b.box.map (g ×ₘ g') ⊵ᵣ π₁.box.obj q)
      have hr := b.rightIso_naturality g g' (𝟙 q)
      have hr' := b'.rightIso_naturality (F.functor.toFunctor.map g)
        (G.functor.toFunctor.map g') (𝟙 q)
      simp at hr hr'
      rw [← cancel_mono (H.map (b.rightIso m' n' q).hom ≫ (φ (m' ⊙ᵣ q.1) (n' ⊙ᵣ q.2)).hom)]
      simp only [Category.assoc]
      rw [rightPairIso_spec, ← H.map_comp_assoc, hr, H.map_comp_assoc, hφ,
        reassoc_of% (b.rightPairIso_spec b' F G φ m n q),
        ← MonoidalRightAction.comp_actionHomLeft_assoc, hφ,
        MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% hr', ← b'.box.map_comp,
        ← b'.box.map_comp]
      simp)
  refine ⟨fun z e ↦ (η.app e).app z, fun z {e e'} f ↦ congr_app (η.hom.naturality f) z,
    fun {z z'} g e ↦ (η.hom.app e).naturality g, fun m n q ↦ hη q (m, n)⟩

end Canon.CenteredBimoduleProduct
