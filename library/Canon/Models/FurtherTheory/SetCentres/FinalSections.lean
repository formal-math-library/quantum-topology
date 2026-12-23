import Canon.Lemmas.InfinityCat.CatTransfer.WeakEquivalence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SplitActions
import Canon.Models.NervePushoutLegs

/-!
# Final relative sections with values in the nerve of a category

## Main results

* `FurtherTheory.SetCentres.isHomTerminal_relativeSections`: a relative section is final when
  exactly one homotopy of relative sections goes to it from each relative section.
* `FurtherTheory.SetCentres.isCentre_of_existsUnique`: the same for actions on an algebra.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  ChainFactorization FieldTheoryResults.DefectTriple
open MonoidalClosed (curry uncurry)
open SSet (yonedaEquiv)

noncomputable section

namespace FurtherTheory.SetCentres

/-- A strictly Segal simplicial set is edge-separated. -/
theorem esep_of_isStrictSegal (V : SSet.{u}) [V.IsStrictSegal] : NervePushout.ESep V :=
  NervePushout.esep_of_simplex fun n x y h => by
    refine (StrictSegal.ofIsStrictSegal V).spineInjective (n := n) (SSet.Path.ext ?_ ?_)
    · funext i
      have e : SimplexCategory.const ⦋0⦌ ⦋n⦌ i =
          SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.const ⦋1⦌ ⦋n⦌ i := by
        ext j; fin_cases j; rfl
      change V.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x =
        V.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op y
      rw [e, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, h]
    · funext i
      exact h _

variable {A W V S : SSet.{u}} {q : V ⟶ S} {v : W ⟶ S} {P : (W ⟶ V) → Prop} {m : A ⟶ W}
  {B : A ⟶ V}

/-- A relative section with values in a strictly Segal simplicial set is final when exactly one
homotopy of relative sections goes to it from each relative section. -/
theorem isHomTerminal_relativeSections [V.IsStrictSegal]
    (F : (relativeSections q v P m B : SSet.{u}) _⦋0⦌)
    (h : ∀ F' : (relativeSections q v P m B : SSet.{u}) _⦋0⦌, ∃! H : W ⊗ Δ[1] ⟶ V,
      (ι₀ ≫ H = (homVertexEquiv W V).symm F'.1 ∧ ι₁ ≫ H = (homVertexEquiv W V).symm F.1) ∧
        H ≫ q = fst _ _ ≫ v ∧ m ▷ Δ[1] ≫ H = fst _ _ ≫ B) :
    IsHomTerminal (relativeSections q v P m B : SSet.{u}) F := by
  let K := relativeSections q v P m B
  have hK : NervePushout.ESep (K : SSet.{u}) := fun X f g hfg => (cancel_mono K.ι).1
    (NervePushout.esep_ihom W (esep_of_isStrictSegal V) _ _ fun a => congrArg Subtype.val (hfg a))
  refine NervePushout.isHomTerminal_of_esep hK F (fun F' e e' => ?_) fun F' => ?_
  · have key : ∀ e : Edge (X := (K : SSet.{u})) F' F,
        (ι₀ ≫ uncurry (yonedaEquiv.symm e.edge.1) = (homVertexEquiv W V).symm F'.1 ∧
          ι₁ ≫ uncurry (yonedaEquiv.symm e.edge.1) = (homVertexEquiv W V).symm F.1) ∧
        uncurry (yonedaEquiv.symm e.edge.1) ≫ q = fst _ _ ≫ v ∧
          m ▷ Δ[1] ≫ uncurry (yonedaEquiv.symm e.edge.1) = fst _ _ ≫ B := fun e => by
      have he : yonedaEquiv.symm e.edge.1 = yonedaEquiv.symm e.edge ≫ K.ι :=
        yonedaEquiv.injective (by rw [yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]; rfl)
      refine ⟨CatTransfer.homVertexEquiv_symm_ends (e.map K.ι), ?_, ?_⟩
      · rw [he, MonoidalClosed.uncurry_natural_left, Category.assoc, uncurry_relativeSections_comp,
          whiskerLeft_fst_assoc]
      · rw [he, MonoidalClosed.uncurry_natural_left, ← whisker_exchange_assoc,
          whiskerRight_uncurry_relativeSections, whiskerLeft_fst_assoc]
    exact Edge.ext (Subtype.ext (yonedaEquiv.symm.injective
      (MonoidalClosed.uncurry_injective ((h F').unique (key e) (key e')))))
  · obtain ⟨H, ⟨⟨h₀, h₁⟩, hq, hm⟩, -⟩ := h F'
    have hP : ∀ t : (Δ[1] : SSet.{u}) _⦋0⦌, P (lift (𝟙 W) (SSet.const t) ≫ H) := fun t => by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      match i with
      | 0 => exact (congrArg P h₀).mpr ((vertex_mem_fullSubcomplex_iff _).1 F'.2.1.2)
      | 1 => exact (congrArg P h₁).mpr ((vertex_mem_fullSubcomplex_iff _).1 F.2.1.2)
    let γ : (Δ[1] : SSet.{u}) ⟶ (K : SSet.{u}) :=
      Subcomplex.lift (curry H) (range_curry_le_relativeSections H hq hm hP)
    have hγ : uncurry (yonedaEquiv.symm (Edge.mk' (yonedaEquiv (curry H))).edge) = H := by
      rw [Edge.mk'_edge, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
    obtain ⟨e₀, e₁⟩ := CatTransfer.homVertexEquiv_symm_ends (Edge.mk' (yonedaEquiv (curry H)))
    rw [hγ, h₀] at e₀
    rw [hγ, h₁] at e₁
    exact ⟨Edge.mk (yonedaEquiv γ) (Subtype.ext ((homVertexEquiv W V).symm.injective e₀).symm)
      (Subtype.ext ((homVertexEquiv W V).symm.injective e₁).symm)⟩

/-- An action on an algebra in a strictly Segal simplicial set is a centre when exactly one
homotopy of actions goes to it from each action. -/
theorem isCentre_of_existsUnique {E : SSet.{u}} [V.IsStrictSegal] {p : E ⟶ NFin.{u}}
    {q : V ⟶ NFin.{u}} {B : (FunTensor p q : SSet.{u}) _⦋0⦌}
    (F : (algebraActions p q B : SSet.{u}) _⦋0⦌)
    (h : ∀ F' : (algebraActions p q B : SSet.{u}) _⦋0⦌,
      ∃! H : (nerve ModuleFamily.{u} ⊗ E) ⊗ Δ[1] ⟶ V,
        (ι₀ ≫ H = (homVertexEquiv _ V).symm F'.1 ∧ ι₁ ≫ H = (homVertexEquiv _ V).symm F.1) ∧
          H ≫ q = fst _ _ ≫ smashProj moduleEnvelope p ∧
            moduleInclusion E ▷ Δ[1] ≫ H = fst _ _ ≫ (homVertexEquiv E V).symm B.1) :
    IsCentre p q B F := by
  have key : ∀ K : ((ihom (nerve ModuleFamily.{u} ⊗ E)).obj V).Subcomplex,
      K = algebraActions p q B → ∀ F : (K : SSet.{u}) _⦋0⦌, (∀ F' : (K : SSet.{u}) _⦋0⦌,
        ∃! H : (nerve ModuleFamily.{u} ⊗ E) ⊗ Δ[1] ⟶ V,
          (ι₀ ≫ H = (homVertexEquiv _ V).symm F'.1 ∧ ι₁ ≫ H = (homVertexEquiv _ V).symm F.1) ∧
            H ≫ q = fst _ _ ≫ smashProj moduleEnvelope p ∧
              moduleInclusion E ▷ Δ[1] ≫ H = fst _ _ ≫ (homVertexEquiv E V).symm B.1) →
      IsHomTerminal (K : SSet.{u}) F := by
    rintro _ rfl
    rw [algebraActions_eq]
    exact fun F h => isHomTerminal_relativeSections F h
  exact key _ rfl F h

end FurtherTheory.SetCentres

end
