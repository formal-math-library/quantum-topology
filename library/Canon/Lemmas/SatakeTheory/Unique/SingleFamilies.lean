import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameFamilies
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.UniversalMapFactor

/-!
# Equivalent families of single modules

A map to the families of single modules is a family of modules with coCartesian edges.  Two such
maps with modules equivalent over the algebras are equivalent over the algebras.

## Main results

* `SatakeTheory.areNaturallyEquivalentOver_of_moduleValue`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Frame

namespace SatakeTheory

variable {k : Type u} [CommRing k]

/-- The modules of families lie over the position with one element. -/
theorem moduleValue_proj : moduleValue k ≫ moduleFamilyProj k =
    markedFamiliesProj (moduleFamilyProj k) (singlePosition k) Δ[0] ≫ singlePosition k := by
  rw [← Category.id_comp (moduleValue k), Category.assoc, comp_moduleValue_proj, Category.id_comp,
    comp_lift, Category.comp_id, comp_const]

variable [Algebra ℚ k] {K : SSet.{u + 1}} {a b : K ⟶ singleModuleFamilies k}

/-- **Families of single modules are equivalent when their modules are.** -/
theorem areNaturallyEquivalentOver_of_moduleValue
    (e : AreNaturallyEquivalentOver (moduleFamilyProj k) (a ≫ moduleValue k) (b ≫ moduleValue k)) :
    AreNaturallyEquivalentOver (markedFamiliesProj (moduleFamilyProj k) (singlePosition k) Δ[0])
      a b := by
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have := hq.1
  have := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  obtain ⟨l, h₀, h₁, hl, hi⟩ := e.exists_invertibleTransformation
  have hlp : l ≫ moduleFamilyProj k = fst _ _ ≫ lift (a ≫ markedFamiliesProj _ _ _)
      (SSet.const (NFin.pt.{u + 1} 1)) := by
    rw [hl, Category.assoc, comp_moduleValue_proj]
  -- every edge is coCartesian
  have hedge : ∀ z, IsCoCartesianEdge (moduleFamilyProj k) (l.app _ z) := fun z => by
    have hside : ∀ (j : K ⟶ K ⊗ (Δ[1] : SSet.{u + 1})) (g : K ⟶ singleModuleFamilies k),
        j ≫ l = g ≫ moduleValue k → ∀ x, IsCoCartesianEdge (moduleFamilyProj k)
          (l.app _ (j.app _ x)) := fun j g hg x => by
      rw [← NatTrans.comp_app_apply, hg, NatTrans.comp_app_apply]
      exact isCoCartesianEdge_moduleValue _
    obtain ⟨x, θ⟩ := z
    rcases cylinder_edge_cases (X := K) (x, θ) with hz | hz | hz
    · rw [hz]
      exact hside _ _ h₀ _
    · rw [hz]
      exact hside _ _ h₁ _
    · rw [hz]
      let ζ := SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))
      let τ : (K ⊗ Δ[1] : SSet.{u + 1}) _⦋2⦌ := (K.σ 0 x, (Δ[1] : SSet.{u + 1}).σ 1 ζ)
      have e₂ : (K ⊗ Δ[1] : SSet.{u + 1}).δ 2 τ = (K.σ 0 (K.δ 1 x), ζ) :=
        Prod.ext (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) x)
          (δ_comp_σ_succ_apply (1 : Fin 2) ζ)
      have e₀ : (K ⊗ Δ[1] : SSet.{u + 1}).δ 0 τ = (SSet.ι₁ : K ⟶ _).app _ x :=
        Prod.ext (δ_comp_σ_self_apply (0 : Fin 2) x) (SSet.stdSimplex.ext _ _ fun i => by
          fin_cases i <;> rfl)
      have e₁ : (K ⊗ Δ[1] : SSet.{u + 1}).δ 1 τ = (x, ζ) :=
        Prod.ext (δ_comp_σ_succ_apply (0 : Fin 2) x) (δ_comp_σ_self_apply (1 : Fin 2) ζ)
      have key := IsCoCartesianEdge.long_of_triangle hq.1 (l.app _ τ) (by
          rw [← SSet.δ_naturality_apply, e₂]
          refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mp
            (isCoCartesianEdge_of_isInvertibleEdge hq.1 _
              ((isInvertibleEdge_iff_edge _).1 (hi (K.δ 1 x))))
          exact (SSet.yonedaEquiv_comp _ _).trans
            (congrArg (l.app _) (Prod.ext (const_app_one (K.δ 1 x) ζ) rfl)))
        (by rw [← SSet.δ_naturality_apply, e₀]; exact hside _ _ h₁ _)
      rwa [← SSet.δ_naturality_apply, e₁] at key
  obtain ⟨H, hH⟩ := exists_comp_moduleValue_eq l
    (by
      have := hlp =≫ snd _ _
      simpa only [moduleFamilyProj, Category.assoc, lift_snd, comp_const] using this) hedge
  have hp : H ≫ markedFamiliesProj _ _ _ = fst _ _ ≫ a ≫ markedFamiliesProj _ _ _ := by
    have e := (comp_moduleValue_proj H) =≫ fst _ _
    simp only [Category.assoc, lift_fst] at e
    rw [← e, ← Category.assoc, hH, ← Category.assoc, hlp, Category.assoc, lift_fst]
  refine areNaturallyEquivalentOver_of_overHomotopy
    (T := Over.mk (a ≫ markedFamiliesProj (moduleFamilyProj k) (singlePosition k) Δ[0]))
    (Q := Over.mk (markedFamiliesProj (moduleFamilyProj k) (singlePosition k) Δ[0]))
    (leftFibrations_markedFamiliesProj hq (singlePosition k) Δ[0])
    H (hom_ext_moduleValue ?_) (hom_ext_moduleValue ?_) hp
  · rw [Category.assoc, hH, h₀]
  · rw [Category.assoc, hH, h₁]

end SatakeTheory

end
