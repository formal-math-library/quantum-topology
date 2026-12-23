/-
Deformations of ribbon diagrams keep the ribbons and the coupons.
-/
import Canon.Lemmas.RibbonDiagram.CouponRows
import Canon.Lemmas.RibbonGraph.EvalLaws.FigureCorrespondence

/-!
# The ribbons and the coupons of deformed diagrams

## Main result

* `RefinedNotions.TrivalentIsotopy.exists_equiv_of_isDeformableTo`: the ribbons and the coupons of two
  diagrams that can be deformed into each other correspond, with their colours.
-/

open CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram

universe v u

namespace RefinedNotions.TrivalentIsotopy

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D D' : Diagram A B}

/-- **A deformation keeps the ribbons and the coupons**, with their colours. -/
theorem exists_equiv_of_isDeformableTo (h : D.IsDeformableTo D') :
    ∃ (e : Fin D.graph.ribbons ≃ Fin D'.graph.ribbons)
      (f : Fin D.graph.coupons ≃ Fin D'.graph.coupons),
      (∀ r, D'.colouring.ribbon (e r) = D.colouring.ribbon r ∧
        D'.graph.annular (e r) = D.graph.annular r) ∧ ∀ c, D'.couponRow (f c) = D.couponRow c := by
  induction h with
  | rel E E' h =>
    obtain h | ⟨γ, ν, κ, -, -, -, -, -, h⟩ := h
    · exact ⟨ribbonEquiv h, couponEquiv h, fun r => ⟨ribbon_ribbonEquiv h r,
        annular_ribbonEquiv h r⟩, fun c => couponRow_eq_of_map (T := ⊥) differentiable_id
          Function.injective_id (by rw [Figure.map_id, sup_bot_eq, h])
          (fun _ h => (Set.notMem_empty _ h).elim) (couponEquiv_spec h c).symm⟩
    have key : ∀ p : Σ Γ : RibbonGraphB, Γ.Colouring C × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
        (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ),
        p = ⟨E.graph, E.colouring, fun r s => γ r (1, s), fun r s => ν r (1, s),
          fun c q => κ c (1, q)⟩ → ∃ (e : Fin E.graph.ribbons ≃ Fin p.1.ribbons)
          (f : Fin E.graph.coupons ≃ Fin p.1.coupons),
          (∀ r, p.2.1.ribbon (e r) = E.colouring.ribbon r ∧
            p.1.annular (e r) = E.graph.annular r) ∧ ∀ c,
            ((p.1.legs (f c) false).map fun b => (p.2.1.ribbon b.1, p.1.upward b true),
              (p.1.legs (f c) true).map fun b => (p.2.1.ribbon b.1, p.1.upward b false),
              Arrow.mk (p.2.1.coupon (f c))) = E.couponRow c := by
      rintro _ rfl
      exact ⟨.refl _, .refl _, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    exact key _ h
  | refl _ => exact ⟨.refl _, .refl _, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | symm _ _ _ ih =>
    obtain ⟨e, f, he, hf⟩ := ih
    refine ⟨e.symm, f.symm, fun r => ?_, fun c => ?_⟩
    · rw [← (he _).1, ← (he _).2, e.apply_symm_apply]
      exact ⟨rfl, rfl⟩
    · rw [← hf, f.apply_symm_apply]
  | trans _ _ _ _ _ ih ih' =>
    obtain ⟨e, f, he, hf⟩ := ih
    obtain ⟨e', f', he', hf'⟩ := ih'
    exact ⟨e.trans e', f.trans f', fun r => ⟨(he' _).1.trans (he r).1, (he' _).2.trans (he r).2⟩,
      fun c => (hf' _).trans (hf c)⟩

end RefinedNotions.TrivalentIsotopy
