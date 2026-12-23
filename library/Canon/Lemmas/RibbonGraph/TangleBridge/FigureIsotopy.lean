/-
Two tangles of one ribbon diagram without coupons are isotopic.
-/
import Canon.Lemmas.RibbonGraph.TangleBridge.Figure
import Canon.Lemmas.Tangle.FramedMapImage

/-!
# Tangles of one diagram

* `RibbonGraphB.Diagram.IsTangle.fixedEndIsotopic`: two tangles of a diagram are fixed-end
  isotopic.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable {A B : Boundary C}
variable {D : Diagram A B} {a c a' c' : ℕ}

namespace Diagram.IsTangle

/-- Two tangles of one diagram are fixed-end isotopic: they differ by a change of
parametrisation and by a deformation of the framing vectors inside their classes. -/
theorem fixedEndIsotopic {T T' : FramedTangleB a c} (h : D.IsTangle T) (h' : D.IsTangle T') :
    T.FixedEndIsotopic T' := by
  have hre : T.toTangleB.IsReparam T'.toTangleB :=
    TangleB.isReparam_of_orientedCarrier_eq (h.1.trans h'.1.symm) (h.2.1.trans h'.2.1.symm)
      (h.2.2.1.trans h'.2.2.1.symm)
  obtain ⟨T₁, hT₁, hTT₁⟩ := T.exists_isReparam_toTangle_eq hre
  -- the framing vectors of `T₁` and of `T'` over one point
  have key : ∀ p ν ν' v : ℝ × ℝ × ℝ, (p, ν) ∈ T.framing → (p, ν') ∈ T'.framing →
      (p, v) ∈ T.toTangleB.orientedCarrier → ∃ l r : ℝ, 0 < l ∧ ν' = l • ν + r • v := by
    intro p ν ν' v m1 m2 m3
    obtain ⟨z, hz, e1⟩ := h.2.2.2 _ m1
    obtain ⟨z', hz', e2⟩ := h'.2.2.2 _ m2
    rw [h.2.2.1] at m3
    obtain ⟨z'', hz'', e3⟩ := m3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
    obtain ⟨e4, rfl⟩ := Prod.mk.inj e2
    obtain ⟨e5, rfl⟩ := Prod.mk.inj e3
    have hzz' : z.1 = z'.1 := toBox_injective e4
    have hzz'' : z.1 = z''.1 := (toBox_injective e5).symm
    obtain ⟨-, l, r, hl, e6⟩ := D.exists_smul_of_mem_figure hz hz' hzz'
    obtain ⟨⟨k, hk, e7⟩, -⟩ := D.exists_smul_of_mem_figure hz hz'' hzz''
    refine ⟨l, -(r / k), hl, ?_⟩
    rw [e6, e7, map_add, map_smul, map_smul, map_smul, neg_smul, smul_neg, neg_neg, smul_smul,
      div_mul_cancel₀ _ hk.ne']
  have hfr : T₁.framing = T.framing := hTT₁.framing_eq.symm
  have hoc : T₁.toTangleB.orientedCarrier = T.toTangleB.orientedCarrier := by
    rw [hT₁]
    exact hre.orientedCarrier_eq
  refine hTT₁.fixedEndIsotopic.trans (FramedTangleB.fixedEndIsotopic_of_eq_smul_add hT₁ ?_ ?_)
  · intro i t ht
    have e : T'.arc i t = T₁.arc i t := congrArg (fun S : TangleB a c => S.arc i t) hT₁.symm
    refine key (T₁.arc i t) _ _ _ (hfr ▸ T₁.mem_framing_arc i ht) (e ▸ T'.mem_framing_arc i ht)
      (hoc ▸ ?_)
    simpa using T₁.toTangleB.mem_orientedCarrier_arc i ht one_pos
  · intro j t
    have e : T'.circle j t = T₁.circle j t :=
      congrArg (fun S : TangleB a c => S.circle j t) hT₁.symm
    refine key (T₁.circle j t) _ _ _ (hfr ▸ T₁.mem_framing_circle j t)
      (e ▸ T'.mem_framing_circle j t) (hoc ▸ ?_)
    simpa using T₁.toTangleB.mem_orientedCarrier_circle j t one_pos

end Diagram.IsTangle

end RibbonGraphB

end
