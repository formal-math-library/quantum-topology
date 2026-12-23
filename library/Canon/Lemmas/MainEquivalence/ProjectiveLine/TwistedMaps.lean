import Canon.Lemmas.MainEquivalence.ProjectiveLine.ChartPresentation
import Canon.Lemmas.MainEquivalence.ProjectiveLine.TwistedGenerator

/-!
# Twists and inverse images on the projective line

The line bundle of degree `-1` on the projective line has no cohomology, and it is its own Serre
dual. So there are no maps from the twist of degree one of the generators to the inverse image of
the sheaf of operators on the base, and none in the other direction.

## Main result

* `CategoryTheory.Triangulated.LineGenerators.Presentation.exists_eq_zero`
-/

noncomputable section

namespace CategoryTheory

open Category Limits Pretriangulated

namespace Pretriangulated.IsDerivationTriangle

variable {k D E C : Type*} [Field k] [Ring D] [Algebra k D] [Ring E] [Algebra k E] [Category* C]
  [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [Linear k C] {X Z : C} {φ : D →ₐ[k] E} {ρ : E →ₐ[k] (End X)ᵐᵒᵖ}
  {τ : D →ₐ[k] (End Z)ᵐᵒᵖ} {d : E} {q : X ⟶ Z} {δ : Z ⟶ X⟦(1 : ℤ)⟧}
  (h : IsDerivationTriangle φ ρ τ d q δ)

include h

/-- Maps from a generator to the cone of a derivation. -/
theorem exists_eq_comp
    (hρ : Function.Surjective ρ) (h0 : ∀ f : X ⟶ X⟦(1 : ℤ)⟧, f = 0) (x : X ⟶ Z) :
    ∃ Q, x = (ρ Q).unop ≫ q := by
  obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₃ _ h.distinguished x (h0 _)
  obtain ⟨Q, hQ⟩ := hρ (.op y)
  exact ⟨Q, by rw [hQ]; exact hy⟩

/-- The relations of the cone of a derivation. -/
theorem exists_eq_mul
    (hρ : Function.Bijective ρ) {Q : E} (hQ : (ρ Q).unop ≫ q = 0) : ∃ W, Q = W * d := by
  obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ h.distinguished _ hQ
  obtain ⟨W, hW⟩ := hρ.2 (.op y)
  refine ⟨W, hρ.1 (MulOpposite.unop_injective ?_)⟩
  rw [map_mul, hW]
  exact hy

end Pretriangulated.IsDerivationTriangle

namespace Triangulated.LineGenerators.Presentation

universe v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

variable {C : Type u₀} [Category.{v₀} C] {C₀ : Type u₁} [Category.{v₁} C₀] {C₁ : Type u₂}
  [Category.{v₂} C₁] {C₀₁ : Type u₃} [Category.{v₃} C₀₁] [Preadditive C₀] [Preadditive C₁]
  [Preadditive C₀₁] {R₀ : C ⥤ C₀} {R₁ : C ⥤ C₁} {S₀ : C₀ ⥤ C₀₁} {S₁ : C₁ ⥤ C₀₁}
  {k D E₀ E₁ E : Type*} [Field k] [CharZero k] [Ring D] [Algebra k D] [Ring E₀] [Algebra k E₀]
  [Ring E₁] [Algebra k E₁] [Ring E] [Algebra k E] {φ₀ : D →ₐ[k] E₀} {φ₁ : D →ₐ[k] E₁}
  {ψ₀ : E₀ →ₐ[k] E} {ψ₁ : E₁ →ₐ[k] E} {L : LineOperators φ₀ φ₁ ψ₀ ψ₁} [Linear k C₀] [Linear k C₁]
  [Linear k C₀₁] {V : LineGenerators S₀ S₁ L} {P : GluedPair R₀ R₁ S₀ S₁}
  [Preadditive C] [Linear k C] [HasZeroObject C₀] [HasShift C₀ ℤ]
  [∀ n : ℤ, (shiftFunctor C₀ n).Additive] [Pretriangulated C₀] [HasZeroObject C₁] [HasShift C₁ ℤ]
  [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁] [HasShift C₀₁ ℤ] [R₀.Additive]
  [R₀.Linear k] [R₁.Additive] [R₁.Linear k] [HasZeroObject C₀₁]
  [∀ n : ℤ, (shiftFunctor C₀₁ n).Additive] [Pretriangulated C₀₁] [S₀.CommShift ℤ] [S₀.Additive]
  [S₀.Linear k] [S₀.IsTriangulated] [S₁.Additive] [S₁.Linear k] {X : C} {σ : D →ₐ[k] (End X)ᵐᵒᵖ}
  (p : V.Presentation P σ) (hL : L.IsGenerated) (hV : V.IsFree)

include p hL hV

/-- **Maps from the twist** are given by their restrictions. -/
theorem bijective_difference {G : C} (hG : V.IsTwisted P G) :
    Function.Bijective (P.difference G X) := by
  obtain ⟨g₀, g₁, hg⟩ := hG
  let q : V.V ⟶ S₁.obj (R₁.obj X) := V.e₁.hom ≫ S₁.map p.q₁
  have hq₀ (Q : E₀) : V.e₀.hom ≫ S₀.map ((V.ρ₀ Q).unop ≫ p.q₀) ≫ (P.iso X).hom =
      (V.ρ (ψ₀ Q)).unop ≫ q := by
    have h := V.ρ_e₀ Q
    rw [S₀.map_comp, assoc, ← reassoc_of% h, p.e_q]
  have hq₁ (Q : E₁) : V.e₁.hom ≫ S₁.map ((V.ρ₁ Q).unop ≫ p.q₁) = (V.ρ (ψ₁ Q)).unop ≫ q := by
    have h := V.ρ_e₁ Q
    rw [S₁.map_comp, ← reassoc_of% h]
  have hq (W : E) (hW : (V.ρ W).unop ≫ q = 0) : ∃ W', W = W' * ψ₀ L.d₀ :=
    p.triangle.exists_eq_mul hV.bijective (by
      rw [← Preadditive.IsIso.comp_right_eq_zero _ (P.iso X).hom, assoc, assoc, p.e_q]
      exact hW)
  have hq' (w : V.V ⟶ S₁.obj (R₁.obj X)) : ∃ W, w = (V.ρ W).unop ≫ q := by
    obtain ⟨N, (x : V.V₀ ⟶ R₀.obj X), hx⟩ :=
      (V.lineSheaf P (Algebra.ofId k (End X))).exists_res₀ w
    obtain ⟨Q, rfl⟩ := p.triangle₀.exists_eq_comp hV.bijective₀.2 (hV.eq_zero₀ 1 one_ne_zero) x
    refine ⟨ψ₁ L.t₁ ^ N * ψ₀ Q, ?_⟩
    have h1 : (V.ρ (ψ₀ Q)).unop ≫ q = (V.ρ (ψ₀ L.t₀ ^ N)).unop ≫ w :=
      (hq₀ Q).symm.trans (hx.trans (V.coord_pow_apply P _ N w))
    rw [ActionHom.unop_mul_comp, h1, ← ActionHom.unop_mul_comp, pow_mul_pow_eq_one _ L.t₁_t₀,
      map_one]
    exact (id_comp w).symm
  have key (f₀ : R₀.obj G ⟶ R₀.obj X) (f₁ : R₁.obj G ⟶ R₁.obj X) :
      V.e₀.hom ≫ S₀.map g₀.hom ≫ P.difference G X (f₀, f₁) =
        V.e₀.hom ≫ S₀.map (g₀.hom ≫ f₀) ≫ (P.iso X).hom -
          (V.ρ (ψ₁ L.t₁)).unop ≫ V.e₁.hom ≫ S₁.map (g₁.hom ≫ f₁) := by
    rw [P.difference_apply, Preadditive.comp_sub, Preadditive.comp_sub, reassoc_of% hg, S₀.map_comp,
      S₁.map_comp, assoc]
  have hsub (W W' : E) : (V.ρ (W - W')).unop ≫ q = (V.ρ W).unop ≫ q - (V.ρ W').unop ≫ q := by
    rw [map_sub]
    exact Preadditive.sub_comp ((V.ρ W).unop : V.V ⟶ V.V) _ q
  have hd₀ : (V.ρ₀ L.d₀).unop ≫ p.q₀ = 0 := comp_distTriang_mor_zero₁₂ _ p.triangle₀.distinguished
  have hd₁ : (V.ρ₁ L.d₁).unop ≫ p.q₁ = 0 := comp_distTriang_mor_zero₁₂ _ p.triangle₁.distinguished
  refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨f₀, f₁⟩ hf => ?_, fun w => ?_⟩
  · obtain ⟨Q₀, h₀⟩ :=
      p.triangle₀.exists_eq_comp hV.bijective₀.2 (hV.eq_zero₀ 1 one_ne_zero) (g₀.hom ≫ f₀)
    obtain ⟨Q₁, h₁⟩ :=
      p.triangle₁.exists_eq_comp hV.bijective₁.2 (hV.eq_zero₁ 1 one_ne_zero) (g₁.hom ≫ f₁)
    have h2 := key f₀ f₁
    rw [hf, comp_zero, comp_zero, h₀, h₁, hq₀, hq₁, ← ActionHom.unop_mul_comp, ← map_mul,
      ← hsub] at h2
    obtain ⟨W, hW⟩ := hq _ h2.symm
    obtain ⟨⟨V₀, rfl⟩, V₁, hV₁⟩ := hL.exists_eq_mul (Q₀ := Q₀) (Q₁ := -Q₁) (W := W) (by
      rw [mul_neg, map_neg, ← sub_eq_add_neg]
      exact hW)
    rw [neg_eq_iff_eq_neg, ← neg_mul] at hV₁
    rw [ActionHom.unop_mul_comp, hd₀, comp_zero, Preadditive.IsIso.comp_left_eq_zero] at h₀
    rw [hV₁, ActionHom.unop_mul_comp, hd₁, comp_zero, Preadditive.IsIso.comp_left_eq_zero] at h₁
    exact Prod.ext h₀ h₁
  · obtain ⟨W, hW⟩ := hq' (V.e₀.hom ≫ S₀.map g₀.hom ≫ w)
    obtain ⟨Q₀, Q₁, W', rfl⟩ := hL.exists_eq_add W
    refine ⟨(g₀.inv ≫ (V.ρ₀ Q₀).unop ≫ p.q₀, g₁.inv ≫ (V.ρ₁ (-Q₁)).unop ≫ p.q₁), ?_⟩
    rw [← cancel_epi (S₀.map g₀.hom), ← cancel_epi V.e₀.hom, key, g₀.hom_inv_id_assoc,
      g₁.hom_inv_id_assoc, hq₀, hq₁, ← ActionHom.unop_mul_comp, ← map_mul, ← hsub, hW, mul_neg,
      map_neg, sub_neg_eq_add, ← sub_eq_zero, ← hsub, sub_add_cancel_left, ← neg_mul,
      ActionHom.unop_mul_comp, ← hq₀, hd₀]
    simp

section

variable [HasShift C ℤ] [(shiftFunctor C (1 : ℤ)).Additive] [(shiftFunctor C (1 : ℤ)).Linear k]
  [R₀.CommShift ℤ] [R₁.CommShift ℤ] [S₁.CommShift ℤ] [S₁.IsTriangulated]

/-- **Maps to the twist** are given by their restrictions. -/
theorem bijective_difference_shift (hP : P.CommutesWithShift) {B : C}
    (hB : V.IsTwisted P B ∨ V.IsAcyclic P B)
    (hB' : V.IsTwisted P (B⟦(1 : ℤ)⟧) ∨ V.IsAcyclic P (B⟦(1 : ℤ)⟧)) :
    Function.Bijective (P.difference X (B⟦(1 : ℤ)⟧)) := by
  let c := p.chartImages (Algebra.ofId k (End B)) hP
  obtain ⟨h₀, h₁, h⟩ := eq_zero_of_comp hL hV hB'
  have hi₀ (f : R₀.obj X ⟶ R₀.obj (B⟦(1 : ℤ)⟧)) : ∃ x : V.V₀ ⟶ R₀.obj B, c.i₀ x = f :=
    (c.exact_i_p₀ f).1 (h₀ _ ((c.exact_p_op₀ _).2 ⟨f, rfl⟩))
  have hi₁ (f : R₁.obj X ⟶ R₁.obj (B⟦(1 : ℤ)⟧)) : ∃ x : V.V₁ ⟶ R₁.obj B, c.i₁ x = f :=
    (c.exact_i_p₁ f).1 (h₁ _ ((c.exact_p_op₁ _).2 ⟨f, rfl⟩))
  have hi (f : S₀.obj (R₀.obj X) ⟶ S₁.obj (R₁.obj (B⟦(1 : ℤ)⟧))) :
      ∃ x : V.V ⟶ S₁.obj (R₁.obj B), c.i x = f :=
    (c.exact_i_p f).1 (h _ ((c.exact_p_op _).2 ⟨f, rfl⟩))
  have hc (x : V.V₀ ⟶ R₀.obj B) (y : V.V₁ ⟶ R₁.obj B) :
      P.difference X (B⟦(1 : ℤ)⟧) (c.i₀ x, c.i₁ y) =
        c.i (V.e₀.hom ≫ S₀.map x ≫ (P.iso B).hom +
          (V.ρ (ψ₁ L.t₁ ^ 2)).unop ≫ V.e₁.hom ≫ S₁.map y) := by
    rw [pow_two, ActionHom.unop_mul_comp]
    exact (congrArg₂ (· - ·) (c.r_i₀ x) (c.r_i₁ y)).trans
      ((sub_neg_eq_add _ _).trans (c.i.map_add _ _).symm)
  refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨f₀, f₁⟩ hf => ?_, fun w => ?_⟩
  · obtain ⟨x, rfl⟩ := hi₀ f₀
    obtain ⟨y, rfl⟩ := hi₁ f₁
    rw [hc] at hf
    obtain ⟨z, hz⟩ := (c.exact_op_i _).1 hf
    obtain ⟨⟨x, rfl⟩, y, rfl⟩ := exists_eq_comp hL hV hB hz.symm
    exact Prod.ext ((c.exact_op_i₀ _).2 ⟨x, rfl⟩) ((c.exact_op_i₁ _).2 ⟨y, rfl⟩)
  · obtain ⟨w, rfl⟩ := hi w
    obtain ⟨x, y, z, rfl⟩ := exists_eq_add hL hV hB w
    refine ⟨(c.i₀ x, c.i₁ y), (hc x y).trans ?_⟩
    exact (((c.i.map_add _ _).trans (congrArg (c.i _ + ·) ((c.exact_op_i _).2 ⟨z, rfl⟩))).trans
      (add_zero _)).symm

end

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [(shiftFunctor C (1 : ℤ)).Linear k] [R₀.CommShift ℤ] [R₁.CommShift ℤ]
  [R₀.IsTriangulated] [R₁.IsTriangulated] [R₀.IsLeftAdjoint] [R₁.IsLeftAdjoint] [S₁.CommShift ℤ]
  [S₁.IsTriangulated]

/-- **An object without maps to an inverse image and from it**, the twist of degree one. -/
theorem exists_eq_zero (hP : P.CommutesWithShift)
    (h₀ : ∀ n : ℤ, n ≠ 0 → ∀ f : V.V₀ ⟶ (R₀.obj X)⟦n⟧, f = 0)
    (h₁ : ∀ n : ℤ, n ≠ 0 → ∀ f : V.V₁ ⟶ (R₁.obj X)⟦n⟧, f = 0) :
    ∃ G : C, Nonempty (V.V₀ ≅ R₀.obj G) ∧ Nonempty (V.V₁ ≅ R₁.obj G) ∧
      (∀ (n : ℤ) (f : G ⟶ X⟦n⟧), f = 0) ∧ ∀ (n : ℤ) (f : X ⟶ G⟦n⟧), f = 0 := by
  obtain ⟨G, hG⟩ := V.exists_isTwisted P
  refine ⟨G, ⟨hG.choose⟩, ⟨hG.choose_spec.choose⟩, fun n f =>
    P.eq_zero_of_bijective_difference (fun n => ?_) f, fun n f =>
    P.eq_zero_of_bijective_difference (fun n => ?_) f⟩
  · obtain rfl | hn := eq_or_ne n 0
    · exact P.bijective_difference_of_iso ((shiftFunctorZero C ℤ).symm.app X)
        (p.bijective_difference hL hV hG)
    · refine hG.bijective_difference ⟨fun x => ?_, fun x => ?_⟩
      · rw [← Preadditive.IsIso.comp_right_eq_zero x ((R₀.commShiftIso n).hom.app X)]
        exact h₀ n hn _
      · rw [← Preadditive.IsIso.comp_right_eq_zero x ((R₁.commShiftIso n).hom.app X)]
        exact h₁ n hn _
  · let e := ((shiftFunctorAdd' C (n - 1) 1 n (by omega)).symm.app G)
    refine P.bijective_difference_of_iso e (p.bijective_difference_shift hL hV hP
      (hG.shift hV (n - 1)) ?_)
    exact (hG.shift hV n).imp (fun h => h.of_iso e.symm) fun h => h.of_iso e.symm

end Triangulated.LineGenerators.Presentation

end CategoryTheory

end
