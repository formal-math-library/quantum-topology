import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SpecialHorn
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Lifting triangles along inner fibrations

An inner fibration of quasicategories lifts the third side of a triangle, given lifts of two sides
which meet at the middle vertex, or at the first one if the first of them is an equivalence.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace SSet

variable {P Q : SSet.{u}} {p : P ⟶ Q}

theorem δ_comp_symm_eq_of_src {x y : P _⦋0⦌} (e : Edge x y) :
    stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm e.edge = yonedaEquiv.symm x :=
  (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg yonedaEquiv.symm e.src_eq)

theorem δ_comp_symm_eq_of_tgt {x y : P _⦋0⦌} (e : Edge x y) :
    stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm e.edge = yonedaEquiv.symm y :=
  (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg yonedaEquiv.symm e.tgt_eq)

variable [InnerFibration p]

/-- An inner fibration lifts a composite of lifted edges. -/
theorem exists_composite_over {x y z : P _⦋0⦌} (a : Edge x y) (b : Edge y z)
    {d : Edge (p.app _ x) (p.app _ z)} (t : Edge.CompStruct (a.map p) (b.map p) d) :
    ∃ c : Edge x z, p.app _ c.edge = d.edge ∧ Nonempty (Edge.CompStruct a b c) := by
  have w : stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm a.edge =
      stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm b.edge := by
    rw [δ_comp_symm_eq_of_tgt, δ_comp_symm_eq_of_src]
  let σ := horn₂₁.isPushout.desc (yonedaEquiv.symm a.edge) (yonedaEquiv.symm b.edge) w
  have sq : CommSq σ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι p (yonedaEquiv.symm t.simplex) := by
    refine ⟨horn₂₁.isPushout.hom_ext ?_ ?_⟩
    · rw [horn₂₁.isPushout.inl_desc_assoc, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
        t.d₂, yonedaEquiv_symm_comp]
      rfl
    · rw [horn₂₁.isPushout.inr_desc_assoc, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
        t.d₀, yonedaEquiv_symm_comp]
      rfl
  have := mem_innerFibrations p _
    (horn_ι_mem_innerHornInclusions (n := 2) (i := 1) (by decide) (by decide))
  let s := yonedaEquiv sq.lift
  have h₂ : P.δ 2 s = a.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc 1 2 (by decide), sq.fac_left,
      horn₂₁.isPushout.inl_desc, Equiv.apply_symm_apply]
  have h₀ : P.δ 0 s = b.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc 1 0 (by decide), sq.fac_left,
      horn₂₁.isPushout.inr_desc, Equiv.apply_symm_apply]
  refine ⟨Edge.mk (P.δ 1 s) ?_ ?_, ?_, ⟨Edge.CompStruct.mk s h₂ h₀ rfl⟩⟩
  · rw [← a.src_eq, ← h₂]
    exact (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ P (le_refl (1 : Fin 2))) s).symm
  · rw [← b.tgt_eq, ← h₀]
    exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ P (le_refl (0 : Fin 2))) s
  · show p.app _ (P.δ 1 s) = _
    rw [δ_naturality_apply, ← t.d₁, show p.app _ s = t.simplex by
      rw [← yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]]

/-- An inner fibration of quasicategories lifts a triangle whose first side is lifted by an
equivalence. -/
theorem exists_second_over [Quasicategory Q] {x y z : P _⦋0⦌} (a : Edge x y)
    (ha : IsEquivalenceEdge_o a) (c : Edge x z) {d : Edge (p.app _ y) (p.app _ z)}
    (t : Edge.CompStruct (a.map p) d (c.map p)) :
    ∃ b : Edge y z, p.app _ b.edge = d.edge ∧ Nonempty (Edge.CompStruct a b c) := by
  have w : stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm a.edge =
      stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm c.edge := by
    rw [δ_comp_symm_eq_of_src, δ_comp_symm_eq_of_src]
  let σ := horn₂₀.isPushout.desc (yonedaEquiv.symm a.edge) (yonedaEquiv.symm c.edge) w
  have hσ : σ ≫ p = (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).ι ≫ yonedaEquiv.symm t.simplex := by
    refine horn₂₀.isPushout.hom_ext ?_ ?_
    · rw [horn₂₀.isPushout.inl_desc_assoc, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
        t.d₂, yonedaEquiv_symm_comp]
      rfl
    · rw [horn₂₀.isPushout.inr_desc_assoc, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
        t.d₁, yonedaEquiv_symm_comp]
      rfl
  obtain ⟨τ, hτ, hτp⟩ := hasEquivalenceHornLifts (F := p) σ _ hσ (by
    refine isEquivalenceEdge_of_edge_eq (e := a) ?_ ha
    have h := congrArg yonedaEquiv
      (horn₂₀.isPushout.inl_desc (yonedaEquiv.symm a.edge) (yonedaEquiv.symm c.edge) w)
    rw [Equiv.apply_symm_apply] at h
    refine h.symm.trans ((congrArg (σ.app _) (Subtype.ext ?_)))
    exact stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl)
  let s := yonedaEquiv τ
  have h₂ : P.δ 2 s = a.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc 0 2 (by decide), hτ,
      horn₂₀.isPushout.inl_desc, Equiv.apply_symm_apply]
  have h₁ : P.δ 1 s = c.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc 0 1 (by decide), hτ,
      horn₂₀.isPushout.inr_desc, Equiv.apply_symm_apply]
  refine ⟨Edge.mk (P.δ 0 s) ?_ ?_, ?_, ⟨Edge.CompStruct.mk s h₂ rfl h₁⟩⟩
  · rw [← a.tgt_eq, ← h₂]
    exact (ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_δ P (show (0 : Fin 2) ≤ 1 by decide)) s).symm
  · rw [← c.tgt_eq, ← h₁]
    exact (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ P (le_refl (0 : Fin 2))) s).symm
  · show p.app _ (P.δ 0 s) = _
    rw [δ_naturality_apply, ← t.d₀, show p.app _ s = t.simplex by
      rw [← yonedaEquiv_comp, hτp, Equiv.apply_symm_apply]]

end SSet
