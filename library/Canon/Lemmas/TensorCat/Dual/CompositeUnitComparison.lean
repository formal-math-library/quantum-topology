/-
Comparison of a composite bimodule category with its second factor, through the right adjoint
of the action on a projective object of the first one.
-/
import Canon.Lemmas.TensorCat.Dual.LeftBracketingExistence
import Canon.Lemmas.TensorCat.Dual.RelativeComparison
import Canon.Lemmas.TensorCat.Dual.UnitProjective
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjointChain
import Canon.Lemmas.TensorCat.ModuleAdjoint.RightAction

/-!
# Comparing a composite with its second factor

Let `Z` be a composite of finite bimodule categories `I`, from `A` to `W`, and `J`, from `W`
to `B`, and let `i₀` be a projective object of `I`. The functor `w ↦ i₀ ⊙ᵣ w` has a right
adjoint `H`, which is exact and commutes with the right actions of `W`, so
`(i, j) ↦ H i ⊙ₗ j` is balanced and factors through `Z`. Consequently, with `a = H i₀`:

* every object `y` of `W` has a natural morphism `y ⟶ a ⊗ y`, the unit, that annihilates only
  the morphisms `g` with `i₀ ⊴ᵣ g = 0`;
* there is a right exact linear functor `G : Z ⟶ J` with `G (i₀ ⊠ j) ≅ a ⊙ₗ j`, naturally in
  `j`.

The statement is `TensorCat.FinBimodCat.Composite.exists_unit_comparison`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k]

/-- The functor `w ↦ i ⊙ᵣ w` commutes with the right actions, by the associator of the
action. -/
@[instance_reducible]
def actionFlipRightLinear {W I : Type*} [Category W] [MonoidalCategory W] [Category I]
    [MonoidalRightAction W I] (i : I) :
    ((MonoidalRightAction.curriedAction W I).flip.obj i).RightLinear W where
  μᵣ a b := (αᵣ i a b).inv
  δᵣ a b := (αᵣ i a b).hom
  μᵣ_naturality_right a _ _ f := by
    change (i ⊙ᵣ a) ⊴ᵣ f ≫ (αᵣ i a _).inv = (αᵣ i a _).inv ≫ i ⊴ᵣ (a ◁ f)
    simp
  μᵣ_naturality_left f b := by
    change (i ⊴ᵣ f) ⊵ᵣ b ≫ (αᵣ i _ b).inv = (αᵣ i _ b).inv ≫ i ⊴ᵣ (f ▷ b)
    simp
  μᵣ_associativity a b c := by
    change (αᵣ i a (b ⊗ c)).inv ≫ i ⊴ᵣ (α_ a b c).inv =
      (αᵣ (i ⊙ᵣ a) b c).hom ≫ (αᵣ i a b).inv ⊵ᵣ c ≫ (αᵣ i (a ⊗ b) c).inv
    rw [← cancel_epi (αᵣ i a (b ⊗ c)).hom, Iso.hom_inv_id_assoc,
      ← cancel_epi (i ⊴ᵣ (α_ a b c).hom), ← MonoidalRightAction.actionHomRight_comp,
      Iso.hom_inv_id, MonoidalRightAction.actionHomRight_id,
      MonoidalRightAction.actionHom_associator_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, Iso.hom_inv_id,
      MonoidalRightAction.id_actionHomLeft, Category.id_comp, Iso.hom_inv_id]
  μᵣ_unitality a := by
    change (ρᵣ (i ⊙ᵣ a)).hom = (αᵣ i a (𝟙_ W)).inv ≫ i ⊴ᵣ (ρ_ a).hom
    simp
  δᵣ_naturality_right a _ _ f := by
    change i ⊴ᵣ (a ◁ f) ≫ (αᵣ i a _).hom = (αᵣ i a _).hom ≫ (i ⊙ᵣ a) ⊴ᵣ f
    simp
  δᵣ_naturality_left f b := by
    change i ⊴ᵣ (f ▷ b) ≫ (αᵣ i _ b).hom = (αᵣ i _ b).hom ≫ (i ⊴ᵣ f) ⊵ᵣ b
    simp
  δᵣ_associativity a b c := by
    change (αᵣ i a (b ⊗ c)).hom ≫ (αᵣ (i ⊙ᵣ a) b c).hom =
      i ⊴ᵣ (α_ a b c).inv ≫ (αᵣ i (a ⊗ b) c).hom ≫ (αᵣ i a b).hom ⊵ᵣ c
    rw [← MonoidalRightAction.actionHom_associator, ← MonoidalRightAction.actionHomRight_comp_assoc,
      Iso.inv_hom_id, MonoidalRightAction.actionHomRight_id, Category.id_comp]
  δᵣ_unitality_inv a := by
    change (ρᵣ (i ⊙ᵣ a)).inv = i ⊴ᵣ (ρ_ a).inv ≫ (αᵣ i a (𝟙_ W)).hom
    rw [← cancel_epi (i ⊴ᵣ (ρ_ a).hom), ← MonoidalRightAction.actionHomRight_comp_assoc,
      Iso.hom_inv_id, MonoidalRightAction.actionHomRight_id, Category.id_comp,
      MonoidalRightAction.actionHom_rightUnitor, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  μᵣ_comp_δᵣ a b := (αᵣ i a b).inv_hom_id
  δᵣ_comp_μᵣ a b := (αᵣ i a b).hom_inv_id

/-- A right exact linear functor between finite linear abelian categories that preserves
projective objects has a right exact linear right adjoint. -/
theorem IsFiniteAbelian.exists_rightAdjoint_of_projective {M N : Type (w + 1)} [Category.{w} M]
    [Preadditive M] [Linear k M] [IsFiniteAbelian k M] [Category.{w} N] [Preadditive N]
    [Linear k N] [IsFiniteAbelian k N] {L : M ⥤ N} (hL : IsRightExactLinear k L)
    (h : ∀ P : M, Projective P → Projective (L.obj P)) :
    ∃ H : N ⥤ M, Nonempty (L ⊣ H) ∧ IsRightExactLinear k H := by
  obtain ⟨aM, haM⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  obtain ⟨aN, haN⟩ := IsLocallyFinite.abelian (k := k) (C := N)
  subst haM haN
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := M)
  have := hL.isLeftAdjoint fun X Y => IsLocallyFinite.finite_hom (k := k) X Y
  have := hL.1
  have := hL.2.1
  let adj := Adjunction.ofIsLeftAdjoint L
  let H : N ⥤ M := L.rightAdjoint
  have : H.Additive := adj.right_adjoint_additive
  have : H.PreservesEpimorphisms := ⟨fun {X Y} f _ => by
    have := h (Projective.over (H.obj Y)) inferInstance
    let l : L.obj (Projective.over (H.obj Y)) ⟶ X :=
      Projective.factorThru ((adj.homEquiv _ _).symm (Projective.π _)) f
    have hl : adj.homEquiv _ _ l ≫ H.map f = Projective.π _ := by
      rw [← adj.homEquiv_naturality_right, Projective.factorThru_comp, Equiv.apply_symm_apply]
    exact epi_of_epi_fac hl⟩
  have hlim : PreservesFiniteLimits H := by
    have : PreservesLimitsOfSize.{0, 0} H := adj.rightAdjoint_preservesLimits
    exact ⟨fun _ _ _ => inferInstance⟩
  have hcol : PreservesFiniteColimits H :=
    (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi H).2 fun S hS =>
      ⟨((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono H).1 hlim S hS).1, by
        have := hS.epi_g
        infer_instance⟩
  exact ⟨H, ⟨adj⟩, inferInstance, linear_rightAdjoint adj, hcol⟩

namespace FinBimodCat

open FinTensorCat

/-- Let `Z` be a composite of `I` and `J` over `W` and let `i₀` be a projective object of `I`.
There are an object `a` of `W`, morphisms `μ y : y ⟶ a ⊗ y` such that `g ≫ μ y = 0` forces
`i₀ ⊴ᵣ g = 0`, and a right exact linear functor `G` from `Z` to `J` with natural isomorphisms
`G (i₀ ⊠ j) ≅ a ⊙ₗ j`. -/
theorem Composite.exists_unit_comparison {A W B : FinTensorCat.{w, w, w + 1} k}
    {I : FinBimodCat k A W} {J : FinBimodCat k W B} {Z : FinBimodCat k A B}
    (cZ : Composite I J Z) (i₀ : I.carrier) (hi₀ : Projective i₀) :
    ∃ (a : W.carrier) (μ : ∀ y : W.carrier, y ⟶ a ⊗ y) (G : Z.carrier ⥤ J.carrier)
      (e : ∀ j, G.obj ((cZ.functor.functor.obj i₀).obj j) ≅ a ⊙ₗ j),
      (∀ {z y : W.carrier} (g : z ⟶ y), g ≫ μ y = 0 → i₀ ⊴ᵣ g = 0) ∧
        IsRightExactLinear k G ∧ ∀ {j j' : J.carrier} (f : j ⟶ j'),
          G.map ((cZ.functor.functor.obj i₀).map f) ≫ (e j').hom = (e j).hom ≫ a ⊴ₗ f := by
  obtain ⟨_⟩ := W.rigid
  let L := (MonoidalRightAction.curriedAction W.carrier I.carrier).flip.obj i₀
  have hL : IsRightExactLinear k L := I.rightAction_bilinear.2 i₀
  obtain ⟨H, ⟨adj⟩, hH⟩ := IsFiniteAbelian.exists_rightAdjoint_of_projective hL fun P _ =>
    projective_rightActionObj (D := W.carrier) i₀ P
  let _ := actionFlipRightLinear (W := W.carrier) i₀
  let _ : H.RightLinear W.carrier := rightAdjointRightLinear adj
  let F := (BalancedFunctor.ofLeftAction k W.carrier J.carrier J.leftAction_bilinear).restrictLeft
    H hH
  obtain ⟨G, hG, e, -, he, -⟩ :=
    cZ.isRelativeDeligneProduct.exists_functor J.isFiniteAbelian.abelian F
  -- the unit
  let c : 𝟙_ W.carrier ⟶ H.obj i₀ := adj.homEquiv _ _ (ρᵣ i₀).hom
  let ε : i₀ ⊙ᵣ H.obj i₀ ⟶ i₀ := adj.counit.app i₀
  have hc : i₀ ⊴ᵣ c ≫ ε = (ρᵣ i₀).hom :=
    (adj.homEquiv_counit _ _ c).symm.trans ((adj.homEquiv _ _).symm_apply_apply _)
  refine ⟨H.obj i₀, fun y => (λ_ y).inv ≫ c ▷ y, G, fun n => e i₀ n, fun {z y} g hg => ?_, hG,
    fun f => he i₀ f⟩
  have h1 : i₀ ⊴ᵣ ((λ_ y).inv ≫ c ▷ y) ≫ (αᵣ i₀ (H.obj i₀) y).hom ≫
      ε ⊵ᵣ y = 𝟙 (i₀ ⊙ᵣ y) := by
    rw [MonoidalRightAction.actionHomRight_comp, MonoidalRightAction.actionHomRight_whiskerRight,
      Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← MonoidalRightAction.comp_actionHomLeft, hc, ← MonoidalRightAction.actionHom_leftUnitor,
      ← MonoidalRightAction.actionHomRight_comp, Iso.inv_hom_id,
      MonoidalRightAction.actionHomRight_id]
  have h2 : i₀ ⊴ᵣ g ≫ i₀ ⊴ᵣ ((λ_ y).inv ≫ c ▷ y) = 0 := by
    rw [← MonoidalRightAction.actionHomRight_comp, hg]
    have := hL.1
    exact L.map_zero _ _
  rw [← Category.comp_id (i₀ ⊴ᵣ g), ← h1, reassoc_of% h2, zero_comp]

end FinBimodCat

end TensorCat
