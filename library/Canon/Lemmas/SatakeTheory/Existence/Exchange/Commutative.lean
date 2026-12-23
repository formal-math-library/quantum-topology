import Canon.Lemmas.SatakeTheory.Braiding.Flip
import Canon.Lemmas.SatakeTheory.Existence.Exchange.Twist

/-!
# Monoidal functors from comodules are commutative

Let a monoidal functor from the finite-dimensional comodules over the functions on a connected
reductive group to the objects over one label be fully faithful, with rigid joins over two labels.
The convolutions in both orders are then compared by a symmetry of the category of comodules.  If it
fixes `v ⊗ v` for a non-zero vector `v` of each simple comodule `V`, it is equivalent to the
exchange of tensor factors, and changed convolutions make the functor commutative.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main results

* `SatakeTheory.OneLabelFunctor.exists_isExchanged`: a commutative functor with the same values.
-/

universe w u v₁ u₁ v₂ u₂

open scoped TensorProduct
open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FDComod
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}

section Twist

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- A monoidal functor whose convolutions are compared by a symmetry equivalent to the braiding
can be made commutative. -/
theorem exists_isExchanged_of_natural [BraidedCategory C] (hP : HasTuples P)
    (F : OneLabelFunctor C P) {c : ∀ V W : C, V ⊗ W ⟶ W ⊗ V} (hc : ∀ V W, F.IsExchangedBy (c V W))
    (μ : ∀ V W : C, V ⊗ W ≅ V ⊗ W)
    (h₁ : ∀ {V V' : C} (f : V ⟶ V') (W : C), f ▷ W ≫ (μ V' W).hom = (μ V W).hom ≫ f ▷ W)
    (h₂ : ∀ {W W' : C} (V : C) (g : W ⟶ W'), V ◁ g ≫ (μ V W').hom = (μ V W).hom ≫ V ◁ g)
    (h₃ : ∀ U V W : C, (μ U V).hom ▷ W ≫ (μ (U ⊗ V) W).hom ≫ (α_ U V W).hom =
      (α_ U V W).hom ≫ U ◁ (μ V W).hom ≫ (μ U (V ⊗ W)).hom)
    (hμ : ∀ V W : C, (β_ V W).hom ≫ (μ W V).hom = (μ V W).hom ≫ c V W) :
    ∃ F' : OneLabelFunctor C P, F'.toFunctor = F.toFunctor ∧ F'.IsExchanged := by
  have hn : ∀ {V V' W W' : C} (f : V ⟶ V') (g : W ⟶ W'),
      (μ V W).inv ≫ (f ⊗ₘ g) = (f ⊗ₘ g) ≫ (μ V' W').inv := by
    intro V V' W W' f g
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, tensorHom_def, Category.assoc, h₂,
      reassoc_of% h₁]
  have ha : ∀ U V W : C, (μ U V).inv ▷ W ≫ (μ (U ⊗ V) W).inv ≫ (α_ U V W).hom =
      (α_ U V W).hom ≫ U ◁ (μ V W).inv ≫ (μ U (V ⊗ W)).inv := by
    intro U V W
    have l := hn (μ U V).inv (𝟙 W)
    have r := hn (𝟙 U) (μ V W).inv
    rw [tensorHom_id] at l
    rw [id_tensorHom] at r
    have e := h₃ U V W
    rw [← reassoc_of% l, ← r, Iso.inv_comp_eq, ← cancel_epi ((μ U V).hom ▷ W), reassoc_of% e]
    simp
  refine ⟨F.twist hP (fun V W => (μ V W).symm) hn ha, rfl,
    fun V W (s : F.pair V W ⟶ F.pair W V) s₁ s₂ => ?_⟩
  obtain ⟨J, J', a, a', ρ, δ, ha, ha', hρ, hδ, haρ, haδ, hs⟩ := hc V W s s₁ s₂
  have hm := F.isHomLift_map (μ V W).inv
  have hm' : P.IsStronglyCocartesian (𝟙 (steps 1)) (F.toFunctor.map (μ V W).inv) := inferInstance
  refine ⟨J, J', a, a', ρ, δ ≫ F.toFunctor.map (μ V W).inv, ha, ha', hρ, ?_, haρ, ?_, ?_⟩
  · exact isStronglyCocartesian_comp hδ hm' (Category.comp_id _).symm
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) haδ)
  · change a' ≫ (δ ≫ F.toFunctor.map (μ V W).inv) ≫ F.toFunctor.map (β_ V W).hom =
      s ≫ F.mul W V ≫ F.toFunctor.map (μ W V).inv
    have e : (μ V W).inv ≫ (β_ V W).hom = c V W ≫ (μ W V).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hμ]
    rw [← Category.assoc s, ← hs]
    simp only [Category.assoc, ← Functor.map_comp, e]

end Twist

/-- **A monoidal functor from comodules to the objects over one label can be made commutative.** -/
theorem exists_isExchanged {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [HopfAlgebra k A] (hA : ∀ M : FDComod k A, IsActSemisimple M) (hP : HasTuples P)
    (F : OneLabelFunctor (FDComod k A) P) (hF : F.IsFullyFaithful) (hR : F.IsRigid)
    (hs : ∀ (V : FDComod k A) [Simple V] (c : V ⊗ V ⟶ V ⊗ V), F.IsExchangedBy c →
      ∃ v : V, v ≠ 0 ∧ Hom.toLinearMap (M := V ⊗ V) (N := V ⊗ V) c (v ⊗ₜ[k] v) = v ⊗ₜ[k] v) :
    ∃ F' : OneLabelFunctor (FDComod k A) P, F'.toFunctor = F.toFunctor ∧ F'.IsExchanged := by
  choose c hc using fun V W => exists_isExchangedBy (F := F) hP hF hR V W
  have h : IsExchange c := ⟨fun f g => (hc _ _).natural hP hF hR (hc _ _) f g,
    fun M N Q => IsExchangedBy.hexagon hP hF hR (hc M N) (hc M Q) (hc M (N ⊗ Q)),
    fun M N => (hc M N).comp_eq_id hP hF hR (hc N M)⟩
  obtain ⟨μ, hμ⟩ := h.exists_coreMonoidal hA fun V _ => hs V _ (hc V V)
  exact exists_isExchanged_of_natural hP F hc μ.μIso μ.μIso_hom_natural_left
    μ.μIso_hom_natural_right μ.associativity hμ

end SatakeTheory.OneLabelFunctor
