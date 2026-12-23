import Canon.Other.Proofs.Lemmas.Category.Split.ComplexClasses
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.StrandPowers

/-!
# Split complexes of summands cut by a second idempotent

Let idempotents `E a` of paths be joined by 2-arrows `U a`, `V a` with `U ≫ U = 0` and
`U ≫ V + V ≫ U = E`, and let idempotents `F a` commute with the `E a` and the `U a`. Then the
summands of the products `E a ≫ F a` form a split complex, with `F ≫ V ≫ F` as homotopy, so the
alternating sum of their classes vanishes.

## Main statements

* `Canon.TwoPresentation.sum_of_pathSummand_cut_eq_zero`
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]

namespace TwoPresentation

variable {S : TwoPresentation.{w} k L X Γ} {lam mu : X}

lemma pathSummandHom_ext {M N : S.ShiftedPath lam mu} {e : M ⟶ M} {he : e ≫ e = e} {f : N ⟶ N}
    {hf : f ≫ f = f} {φ ψ : pathSummand e he ⟶ pathSummand f hf} {u v : M ⟶ N}
    (hφ : φ.f = (Mat_.embedding _).map u) (hψ : ψ.f = (Mat_.embedding _).map v) (h : u = v) :
    φ = ψ :=
  Karoubi.hom_ext _ _ (by rw [hφ, hψ, h])

/-- The alternating sum of the classes of the cut summands vanishes. -/
theorem sum_of_pathSummand_cut_eq_zero {m : ℕ} {M : ℕ → S.ShiftedPath lam mu}
    (E F : ∀ a, M a ⟶ M a) (U : ∀ a, M a ⟶ M (a + 1)) (V : ∀ a, M (a + 1) ⟶ M a)
    (hFF : ∀ a, F a ≫ F a = F a) (hEF : ∀ a, E a ≫ F a = F a ≫ E a)
    (hEU : ∀ a < m, E a ≫ U a = U a) (hUE : ∀ a < m, U a ≫ E (a + 1) = U a)
    (hEV : ∀ a < m, E (a + 1) ≫ V a = V a) (hVE : ∀ a < m, V a ≫ E a = V a)
    (hFU : ∀ a < m, F a ≫ U a = U a ≫ F (a + 1))
    (hUU : ∀ a, a + 1 < m → U a ≫ U (a + 1) = 0)
    (h₀ : 0 < m → U 0 ≫ V 0 = E 0)
    (hmid : ∀ a, a + 1 < m → V a ≫ U a + U (a + 1) ≫ V (a + 1) = E (a + 1))
    (hlast : ∀ a, a + 1 = m → V a ≫ U a = E (a + 1))
    (hm : 0 < m) (hP : ∀ a, (E a ≫ F a) ≫ E a ≫ F a = E a ≫ F a) :
    ∑ a ∈ Finset.range (m + 1), (-1 : ℤ) ^ a • K0.of (pathSummand (E a ≫ F a) (hP a)) = 0 := by
  let U' : ∀ a, M a ⟶ M (a + 1) := fun a => if a < m then F a ≫ U a else 0
  let V' : ∀ a, M (a + 1) ⟶ M a := fun a => if a < m then F (a + 1) ≫ V a ≫ F a else 0
  have hU₁ : ∀ a, (E a ≫ F a) ≫ U' a = U' a := fun a => by
    by_cases h : a < m
    · simp only [U', if_pos h]
      rw [Category.assoc, reassoc_of% hFF a, ← Category.assoc, hEF, Category.assoc, hEU a h]
    · simp [U', if_neg h]
  have hU₂ : ∀ a, U' a ≫ E (a + 1) ≫ F (a + 1) = U' a := fun a => by
    by_cases h : a < m
    · simp only [U', if_pos h]
      rw [Category.assoc, ← Category.assoc (U a), hUE a h, ← hFU a h, ← Category.assoc, hFF]
    · simp [U', if_neg h]
  have hV₁ : ∀ a, (E (a + 1) ≫ F (a + 1)) ≫ V' a = V' a := fun a => by
    by_cases h : a < m
    · simp only [V', if_pos h]
      rw [Category.assoc, reassoc_of% hFF (a + 1), ← Category.assoc, hEF, Category.assoc,
        reassoc_of% hEV a h]
    · simp [V', if_neg h]
  have hV₂ : ∀ a, V' a ≫ E a ≫ F a = V' a := fun a => by
    by_cases h : a < m
    · simp only [V', if_pos h]
      simp only [Category.assoc]
      rw [← Category.assoc (F a) (E a), ← hEF, Category.assoc, hFF, reassoc_of% hVE a h]
    · simp [V', if_neg h]
  have hUV : ∀ a < m, U' a ≫ V' a = F a ≫ (U a ≫ V a) ≫ F a := fun a h => by
    simp only [U', V', if_pos h, Category.assoc]
    rw [← Category.assoc (U a) (F (a + 1)), ← hFU a h, Category.assoc, reassoc_of% hFF a]
  have hVU : ∀ a < m, V' a ≫ U' a = F (a + 1) ≫ (V a ≫ U a) ≫ F (a + 1) := fun a h => by
    simp only [U', V', if_pos h, Category.assoc]
    rw [reassoc_of% hFF a, hFU a h]
  have hcut : ∀ a, F a ≫ E a ≫ F a = E a ≫ F a := fun a => by
    rw [← Category.assoc, ← hEF, Category.assoc, hFF]
  refine SplitK0.sum_range_of_eq_zero
    (fun a => pathSummandHom (U' a) (hU₁ a) (hU₂ a)) (fun a => pathSummandHom (V' a) (hV₁ a)
        (hV₂ a))
    (fun a _ => pathSummandHom_ext (u := U' a ≫ U' (a + 1)) (v := 0)
      ((Mat_.embedding _).map_comp _ _).symm (by rw [Functor.map_zero]; rfl) ?_)
    (pathSummandHom_ext (u := U' m) (v := 0) rfl (by rw [Functor.map_zero]; rfl)
      (by simp [U']))
    (pathSummandHom_ext (u := U' 0 ≫ V' 0) (v := E 0 ≫ F 0)
      ((Mat_.embedding _).map_comp _ _).symm rfl ?_)
    fun a ha => pathSummandHom_ext (u := V' a ≫ U' a + U' (a + 1) ≫ V' (a + 1))
      (v := E (a + 1) ≫ F (a + 1))
      ((congrArg₂ (· + ·) ((Mat_.embedding _).map_comp _ _).symm
        ((Mat_.embedding _).map_comp _ _).symm).trans (Functor.map_add _).symm) rfl ?_
  · by_cases h : a + 1 < m
    · simp only [U', if_pos h, if_pos (by omega : a < m), Category.assoc]
      rw [← Category.assoc (U a), ← hFU a (by omega), Category.assoc, hUU a h, Limits.comp_zero,
        Limits.comp_zero]
    · simp [U', if_neg h]
  · rw [hUV 0 hm, h₀ hm, hcut]
  · rcases Nat.lt_or_ge (a + 1) m with h | h
    · rw [hVU a ha, hUV (a + 1) h, ← Preadditive.comp_add, ← Preadditive.add_comp, hmid a h, hcut]
    · rw [hVU a ha, hlast a (by omega), hcut]
      simp [U', if_neg (not_lt.2 h)]

end TwoPresentation

end Canon

end
