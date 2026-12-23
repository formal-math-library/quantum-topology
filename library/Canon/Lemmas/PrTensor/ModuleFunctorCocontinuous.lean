/-
Module functors between cocontinuous module categories preserve coproducts, so that right exact
ones are cocontinuous.
-/
import Canon.PrTensor.DeligneKelly
import Canon.TensorCat.LinearFunctor
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Right exact module functors are cocontinuous

Let a monoidal category `C` with coproducts act on `M` and `N`, and let the action on each fixed
object of `M` and of `N` preserve colimits. The coproduct of copies of an object `m` is then
`(∐ 𝟙) ⊙ₗ m`, so a functor `M ⥤ N` that commutes with the actions preserves it. Every coproduct
of objects of `M` is a retract of a coproduct of copies of one object, and so a module functor
preserves all coproducts.

* `PrTensorLemmas.preservesColimitsOfShape_discrete_of_leftLinear`: a module functor preserves
  coproducts.
* `PrTensorLemmas.preservesColimitsOfSize_of_leftLinear`: a module functor that preserves finite
  colimits preserves all small colimits.
* `PrTensorLemmas.isCocontinuousLinear_of_leftLinear`: the same for module categories in the
  presentable setting.
-/

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
variable {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction C N]

/-- If the action on `m` preserves the coproduct `P` of a family of copies of the unit object, then
a morphism out of `P ⊙ₗ m` is the same as a family of morphisms out of `𝟙 ⊙ₗ m`. -/
theorem existsUnique_desc_copower {I : Type w} {c : Cofan fun _ : I => 𝟙_ C} (hc : IsColimit c)
    (m : M) [PreservesColimitsOfShape (Discrete I) (MonoidalLeftAction.actionRight C m)] {Y : M}
    (f : I → ((𝟙_ C) ⊙ₗ m ⟶ Y)) :
    ∃! h : c.pt ⊙ₗ m ⟶ Y, ∀ i, c.inj i ⊵ₗ m ≫ h = f i := by
  have H := isColimitOfPreserves (MonoidalLeftAction.actionRight C m) hc
  let s : Cocone (Discrete.functor (fun _ : I => 𝟙_ C) ⋙ MonoidalLeftAction.actionRight C m) :=
    { pt := Y
      ι := Discrete.natTrans fun i => f i.as }
  exact ⟨H.desc s, fun i => H.fac s ⟨i⟩, fun g hg => H.uniq s g fun i => hg i.as⟩

/-- A functor that commutes with the actions of `C` on `M` and `N` sends the coproduct of copies of
an object to a coproduct of copies. -/
theorem existsUnique_desc_map_copower {I : Type w} {c : Cofan fun _ : I => 𝟙_ C} (hc : IsColimit c)
    (F : M ⥤ N) [F.LeftLinear C] (m : M)
    [PreservesColimitsOfShape (Discrete I) (MonoidalLeftAction.actionRight C (F.obj m))] {Y : N}
    (f : I → (F.obj ((𝟙_ C) ⊙ₗ m) ⟶ Y)) :
    ∃! h : F.obj (c.pt ⊙ₗ m) ⟶ Y, ∀ i, F.map (c.inj i ⊵ₗ m) ≫ h = f i := by
  obtain ⟨h, hh, hu⟩ := existsUnique_desc_copower hc (F.obj m)
    fun i => (Functor.LeftLinear.μₗIso F (𝟙_ C) m).hom ≫ f i
  refine ⟨(Functor.LeftLinear.μₗIso F c.pt m).inv ≫ h, fun i => ?_, fun g hg => ?_⟩
  · have := Functor.OplaxLeftLinear.δₗ_naturality_left_assoc F (c.inj i) m h
    exact this.trans ((congrArg (_ ≫ ·) (hh i)).trans
      ((Functor.LeftLinear.μₗIso F (𝟙_ C) m).inv_hom_id_assoc (f i)))
  · refine (Iso.eq_inv_comp _).2 (hu _ fun i => ?_)
    exact (Functor.LaxLeftLinear.μₗ_naturality_left_assoc F (c.inj i) m g).trans
      (congrArg (_ ≫ ·) (hg i))

variable [Preadditive M]

/-- A module functor between module categories preserves the coproducts of every shape `I` for which
`C` has coproducts and the actions preserve them in the acting variable. -/
theorem preservesColimitsOfShape_discrete_of_leftLinear {I : Type w}
    [HasColimitsOfShape (Discrete I) C] [HasColimitsOfShape (Discrete I) M] (F : M ⥤ N)
    [F.LeftLinear C]
    (hM : ∀ m : M, PreservesColimitsOfShape (Discrete I) (MonoidalLeftAction.actionRight C m))
    (hN : ∀ n : N, PreservesColimitsOfShape (Discrete I) (MonoidalLeftAction.actionRight C n)) :
    PreservesColimitsOfShape (Discrete I) F := by
  classical
  suffices h : ∀ X : I → M, PreservesColimit (Discrete.functor X) F from
    preservesColimitsOfShape_of_discrete F
  intro X
  refine preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct X)
    ((isColimitMapCoconeCofanMkEquiv F X (Sigma.ι X)).symm (Nonempty.some ?_))
  let c : Cofan fun _ : I => 𝟙_ C := Cofan.mk (∐ fun _ : I => 𝟙_ C) (Sigma.ι _)
  have hc : IsColimit c := coproductIsCoproduct _
  let m := ∐ X
  let π (i : I) : m ⟶ X i := Sigma.desc fun j => if h : j = i then eqToHom (congrArg X h) else 0
  have hπ (i : I) : Sigma.ι X i ≫ π i = 𝟙 (X i) := by simp [π]
  have := hM m
  have := hN (F.obj m)
  obtain ⟨ψ, hψ, -⟩ := existsUnique_desc_copower hc m
    fun i => (λₗ m).hom ≫ π i ≫ Sigma.ι X i
  let φ : m ⟶ c.pt ⊙ₗ m := Sigma.desc fun i => Sigma.ι X i ≫ (λₗ m).inv ≫ c.inj i ⊵ₗ m
  have hφ (i : I) : Sigma.ι X i ≫ φ = Sigma.ι X i ≫ (λₗ m).inv ≫ c.inj i ⊵ₗ m := by simp [φ]
  have hφψ : φ ≫ ψ = 𝟙 m := by
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [reassoc_of% hφ i, hψ, Iso.inv_hom_id_assoc, reassoc_of% hπ i, Category.comp_id]
  have hu {Y : N} (f g : F.obj m ⟶ Y)
      (h : ∀ i, F.map (Sigma.ι X i) ≫ f = F.map (Sigma.ι X i) ≫ g) : f = g := by
    have h' : F.map ψ ≫ f = F.map ψ ≫ g := by
      refine (existsUnique_desc_map_copower hc F m fun i =>
        F.map (c.inj i ⊵ₗ m) ≫ F.map ψ ≫ g).unique (fun i => ?_) fun i => rfl
      simp only [← F.map_comp_assoc, hψ]
      simp only [F.map_comp, Category.assoc, h]
    rw [← Category.id_comp f, ← Category.id_comp g, ← F.map_id, ← hφψ, F.map_comp, Category.assoc,
      Category.assoc, h']
  choose d hd _ using fun (t : Cofan fun i => F.obj (X i)) =>
    existsUnique_desc_map_copower hc F m fun i => F.map ((λₗ m).hom ≫ π i) ≫ t.inj i
  have hfac (t : Cofan fun i => F.obj (X i)) (i : I) :
      F.map (Sigma.ι X i) ≫ F.map φ ≫ d t = t.inj i := by
    rw [← F.map_comp_assoc, hφ, F.map_comp, F.map_comp, Category.assoc, Category.assoc, hd,
      ← F.map_comp_assoc, ← F.map_comp_assoc, Category.assoc, Iso.inv_hom_id_assoc, hπ, F.map_id,
      Category.id_comp]
  exact ⟨Cofan.IsColimit.mk _ (fun t => F.map φ ≫ d t) hfac fun t g hg =>
    hu _ _ fun i => (hg i).trans (hfac t i).symm⟩

/-- A module functor that preserves finite colimits preserves all small colimits, when the acting
category has coproducts and both actions preserve them in the acting variable. -/
theorem preservesColimitsOfSize_of_leftLinear [HasCoproducts.{w} C] [HasCoproducts.{w} M]
    [HasCoequalizers M] (F : M ⥤ N) [F.LeftLinear C] [PreservesFiniteColimits F]
    (hM : ∀ m : M, PreservesColimitsOfSize.{w, w} (MonoidalLeftAction.actionRight C m))
    (hN : ∀ n : N, PreservesColimitsOfSize.{w, w} (MonoidalLeftAction.actionRight C n)) :
    PreservesColimitsOfSize.{w, w} F := by
  have h (J : Type w) : PreservesColimitsOfShape (Discrete J) F :=
    preservesColimitsOfShape_discrete_of_leftLinear (C := C) F
      (fun m => (hM m).preservesColimitsOfShape) fun n => (hN n).preservesColimitsOfShape
  exact preservesColimits_of_preservesCoequalizers_and_coproducts F

section Presentable

universe u

variable {k : Type u} [Field k]
variable {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsLocallyPresentable.{u} C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [IsLocallyPresentable.{u} M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]

/-- Let `M` and `N` be module categories over a locally presentable monoidal category, with actions
that are cocontinuous and linear in each variable. A right exact linear functor from `M` to `N` that
commutes with the actions is cocontinuous. -/
theorem isCocontinuousLinear_of_leftLinear
    (hM : PrTensor.IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction C M))
    (hN : PrTensor.IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction C N))
    (F : M ⥤ N) [F.LeftLinear C] (hF : TensorCat.IsRightExactLinear k F) :
    PrTensor.IsCocontinuousLinear k F := by
  obtain ⟨κ, hκ, h₁⟩ := IsLocallyPresentable.exists_cardinal.{u} C
  obtain ⟨κ', hκ', h₂⟩ := IsLocallyPresentable.exists_cardinal.{u} M
  have hC : HasColimitsOfSize.{u, u} C := inferInstance
  have hM' : HasColimitsOfSize.{u, u} M := inferInstance
  obtain ⟨h₃, h₄, h₅⟩ := hF
  exact ⟨h₃, h₄, preservesColimitsOfSize_of_leftLinear (C := C) F (fun m => (hM.2 m).2.2)
    fun n => (hN.2 n).2.2⟩

end Presentable

end PrTensorLemmas
