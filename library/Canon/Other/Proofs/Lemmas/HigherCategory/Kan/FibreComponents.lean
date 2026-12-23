import Canon.Other.Proofs.Lemmas.HigherCategory.KanExtensionProperty
import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Components of fibres of Kan fibrations

A map of Kan fibrations over one base which meets every component of the total space of the target
meets every component of each fibre.

## Main results

* `Canon.exists_edge_over_of_surjective_π₀`
-/

open CategoryTheory Simplicial Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon

/-- A map over a base between Kan fibrations which is surjective on components reaches every point
of the target by an edge over a degenerate one, from the image of a point over the same point of
the base. -/
theorem exists_edge_over_of_surjective_π₀ {E E' B : SSet.{u}} [SSet.KanComplex E'] {p : E ⟶ B}
    {p' : E' ⟶ B} [Fibration p] [Fibration p'] {f : E ⟶ E'} (w : f ≫ p' = p)
    (hf : Function.Surjective (SSet.mapπ₀ f)) (y : E' _⦋0⦌) :
    ∃ (x : E _⦋0⦌) (e : E' _⦋1⦌), p.app _ x = p'.app _ y ∧ E'.δ 1 e = f.app _ x ∧ E'.δ 0 e = y ∧
      p'.app _ e = B.σ 0 (p'.app _ y) := by
  obtain ⟨a, ha⟩ := hf (SSet.π₀.mk y)
  obtain ⟨x, rfl⟩ := a.mk_surjective
  rw [SSet.mapπ₀_mk] at ha
  obtain ⟨ε⟩ := nonempty_edge_of_π₀_mk_eq ha
  let γ := p'.app _ ε.edge
  have hγ : B.δ 1 γ = p.app _ x := by
    refine (SSet.δ_naturality_apply p' 1 ε.edge).symm.trans ?_
    rw [ε.src_eq]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) x
  obtain ⟨l, hl, hl'⟩ := exists_lift_edge p x 1 γ hγ
  let l' := SSet.yonedaEquiv.symm (f.app _ l)
  let ε' := SSet.yonedaEquiv.symm ε.edge
  let d := SSet.horn₂₀.isPushout.{u}.desc l' ε' (by
    simp only [l', ε', SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    refine congrArg SSet.yonedaEquiv.symm (Eq.trans ?_ ε.src_eq.symm)
    exact (SSet.δ_naturality_apply f 1 l).symm.trans (congrArg _ hl))
  have hd₂ : SSet.horn.ι.{u} (0 : Fin 3) 2 (by simp) ≫ d = l' :=
    SSet.horn₂₀.isPushout.{u}.inl_desc _ _ _
  have hd₁ : SSet.horn.ι.{u} (0 : Fin 3) 1 (by simp) ≫ d = ε' :=
    SSet.horn₂₀.isPushout.{u}.inr_desc _ _ _
  let T : (Δ[2] : SSet.{u}) ⟶ B := SSet.stdSimplex.σ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm γ
  have sq : CommSq d (Λ[2, 0] : SSet.Subcomplex (Δ[2] : SSet.{u})).ι p' T := ⟨by
    have h₂ : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) =
        𝟙 (Δ[1] : SSet.{u}) := by
      refine SSet.yonedaEquiv.injective ?_
      decide
    have h₁ : SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) =
        𝟙 (Δ[1] : SSet.{u}) := by
      refine SSet.yonedaEquiv.injective ?_
      decide
    refine SSet.horn₂₀.isPushout.{u}.hom_ext ?_ ?_
    · refine ((reassoc_of% hd₂) p').trans ?_
      rw [SSet.horn.ι_ι_assoc, ← Category.assoc, h₂, Category.id_comp]
      exact (SSet.yonedaEquiv_symm_comp _ p').trans (congrArg SSet.yonedaEquiv.symm
        ((ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋1⦌)) l).trans hl'))
    · refine ((reassoc_of% hd₁) p').trans ?_
      rw [SSet.horn.ι_ι_assoc, ← Category.assoc, h₁, Category.id_comp]
      exact SSet.yonedaEquiv_symm_comp _ p'⟩
  have : HasLiftingProperty (Λ[2, 0] : SSet.Subcomplex (Δ[2] : SSet.{u})).ι p' :=
    SSet.anodyneExtensions.horn_ι (0 : Fin 3) p'
      ((HomotopicalAlgebra.fibration_iff p').1 inferInstance)
  let s := SSet.yonedaEquiv sq.lift
  have hs : ∀ (i : Fin 3) (hi : i ≠ 0), E'.δ i s =
      SSet.yonedaEquiv (SSet.horn.ι.{u} (0 : Fin 3) i hi ≫ d) := fun i hi ↦ by
    rw [← sq.fac_left, SSet.horn.ι_ι_assoc, SSet.stdSimplex.yonedaEquiv_δ_comp]
  have hs₂ : E'.δ 2 s = f.app _ l := by rw [hs 2 (by simp), hd₂, Equiv.apply_symm_apply]
  have hs₁ : E'.δ 1 s = ε.edge := by rw [hs 1 (by simp), hd₁, Equiv.apply_symm_apply]
  have hx : p.app _ (E.δ 0 l) = p'.app _ y := by
    rw [SSet.δ_naturality_apply, hl', ← SSet.δ_naturality_apply, ε.tgt_eq]
  refine ⟨E.δ 0 l, E'.δ 0 s, hx, ?_, ?_, ?_⟩
  · rw [SSet.δ_naturality_apply, ← hs₂]
    exact (SSet.δ_comp_δ_apply (S := E') (i := (0 : Fin 2)) (j := 1) (by decide) s).symm
  · refine Eq.trans ?_ ε.tgt_eq
    rw [← hs₁]
    exact (SSet.δ_comp_δ_apply (S := E') (i := (0 : Fin 2)) (j := 0) le_rfl s).symm
  · rw [SSet.δ_naturality_apply, ← SSet.yonedaEquiv_comp, sq.fac_right, ←
      SSet.stdSimplex.yonedaEquiv_δ_comp]
    have h₀ : SSet.stdSimplex.{u}.δ (0 : Fin 3) ≫ SSet.stdSimplex.{u}.σ (1 : Fin 2) =
        SSet.stdSimplex.σ (0 : Fin 1) ≫ SSet.stdSimplex.δ (0 : Fin 2) := by
      refine SSet.yonedaEquiv.injective ?_
      decide
    change SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ SSet.stdSimplex.σ 1 ≫ _) = _
    rw [← Category.assoc, h₀, Category.assoc, SSet.stdSimplex.yonedaEquiv_σ_comp,
      SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact congrArg _ ((SSet.δ_naturality_apply p' 0 ε.edge).symm.trans (congrArg _ ε.tgt_eq))

end Canon
