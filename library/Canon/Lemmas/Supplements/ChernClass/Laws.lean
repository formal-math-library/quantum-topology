/-
Chern classes of complex vector bundles: existence, uniqueness and sums.
-/
import Canon.Lemmas.GromovWitten.ChernClass.CurveBundle
import Canon.Lemmas.Supplements.ChernClass.VectorBundle
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Laws of the Chern classes

A complex vector bundle over a compact complex manifold has exactly one sequence of Chern classes,
the coefficients of its equivariant Euler class.  So the Chern classes of a sum of bundles are given
by the Whitney sum formula.

## Main results

* `Supplements.ChernClass.isChernClasses_iff_coeff`: the Chern classes of an orbibundle.
* `Supplements.ChernClass.isChernClasses_sum`: the Whitney sum formula.
-/

open Bundle GromovWitten Set StableMappingClass.Moduli Topology Polynomial

noncomputable section

namespace Supplements.ChernClass

section Orbibundle

variable {D m : ℕ} {B : Type} [TopologicalSpace B] [CompactSpace B] [Nonempty B] [T2Space B]
  {chart : B → OrbifoldChart D B} {w : Fin (m + 1) → ℕ} (E : Orbibundle chart w)

/-- The Chern classes are the coefficients of the equivariant Euler class, in reverse order. -/
theorem isChernClasses_iff_coeff (hw : ∀ i, w i = 1) {c : ℕ → ComplexCohomology B} :
    IsChernClasses E.proj (m + 1) c ↔
      ∀ k, c k = (E.eulerPolynomial.reflect (m + 1)).coeff k := by
  have h0 {k : ℕ} (hk : m + 1 < k) : (E.eulerPolynomial.reflect (m + 1)).coeff k = 0 := by
    rw [coeff_reflect, revAt_eq_self_of_lt hk,
      coeff_eq_zero_of_natDegree_lt (E.natDegree_eulerPolynomial_le.trans_lt hk)]
  have h1 {k : ℕ} (hk : k ≤ m + 1) : (E.eulerPolynomial.reflect (m + 1)).coeff k =
      E.eulerPolynomial.coeff (m + 1 - k) := by
    rw [coeff_reflect, revAt_le hk]
  refine (E.isChernClasses_iff hw).trans ⟨fun ⟨h, e⟩ k => ?_, fun h =>
    ⟨fun k hk => (h k).trans (h0 hk), ?_⟩⟩
  · rcases le_or_gt k (m + 1) with hk | hk
    · rw [h1 hk, e, coeff_sum_sub c hk]
    · rw [h k hk, h0 hk]
  · ext1 k
    rcases le_or_gt k (m + 1) with hk | hk
    · have := coeff_sum_sub c (Nat.sub_le (m + 1) k)
      rw [Nat.sub_sub_self hk] at this
      rw [this, h, h1 (Nat.sub_le _ _), Nat.sub_sub_self hk]
    · rw [coeff_eq_zero_of_natDegree_lt (E.natDegree_eulerPolynomial_le.trans_lt hk),
        finsetSum_coeff, Finset.sum_eq_zero fun j _ => ?_]
      rw [coeff_C_mul_X_pow, if_neg (by omega)]

variable {D₁ D₂ m₁ m₂ : ℕ} {chart₁ : B → OrbifoldChart D₁ B} {chart₂ : B → OrbifoldChart D₂ B}
  {w₁ : Fin (m₁ + 1) → ℕ} {w₂ : Fin (m₂ + 1) → ℕ} (E₁ : Orbibundle chart₁ w₁)
  (E₂ : Orbibundle chart₂ w₂)

/-- **The Whitney sum formula**: for linear maps to two bundles that embed a bundle in their sum,
if the ranks add up. -/
theorem isChernClasses_sum (hw : ∀ i, w i = 1) (hw₁ : ∀ i, w₁ i = 1) (hw₂ : ∀ i, w₂ i = 1)
    (φ₁ : C(E.Total, E₁.Total)) (φ₂ : C(E.Total, E₂.Total)) (h₁ : ∀ x, E₁.proj (φ₁ x) = E.proj x)
    (h₂ : ∀ x, E₂.proj (φ₂ x) = E.proj x) (hs₁ : ∀ (t : ℂ) x, φ₁ (t • x) = t • φ₁ x)
    (hs₂ : ∀ (t : ℂ) x, φ₂ (t • x) = t • φ₂ x)
    (h0 : ∀ x, (0 : ℂ) • φ₁ x = φ₁ x → (0 : ℂ) • φ₂ x = φ₂ x → (0 : ℂ) • x = x)
    (hm : m₁ + 1 + m₂ = m) {c₁ c₂ : ℕ → ComplexCohomology B}
    (hc₁ : IsChernClasses E₁.proj (m₁ + 1) c₁) (hc₂ : IsChernClasses E₂.proj (m₂ + 1) c₂) :
    IsChernClasses E.proj (m + 1)
      fun k => ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k, c₁ a.1 * c₂ a.2 := by
  have e := E₁.map_eulerPolynomial_mul E E₂ (f₁ := ContinuousMap.id B) (f₂ := ContinuousMap.id B)
    (φ₁ := φ₁) (φ₂ := φ₂) h₁ h₂ hs₁ hs₂ (fun x hx₁ hx₂ => E.zero_smul_eq_iff.1
      (h0 x (E₁.zero_smul_eq_iff.2 hx₁) (E₂.zero_smul_eq_iff.2 hx₂))) hm
    (by simp only [hw, hw₁, hw₂, Finset.prod_const_one, one_mul])
  have hi : (ComplexCohomology.pullback (ContinuousMap.id B)).toRingHom = RingHom.id _ :=
    congrArg AlgHom.toRingHom (AlgebraicTopology.singularCohomologyRingMap_id ..)
  rw [hi, Polynomial.map_id, Polynomial.map_id] at e
  refine (isChernClasses_iff_coeff E hw).2 fun k => ?_
  rw [← e, ← hm, show m₁ + 1 + m₂ + 1 = m₁ + 1 + (m₂ + 1) from rfl,
    reflect_mul _ _ E₁.natDegree_eulerPolynomial_le E₂.natDegree_eulerPolynomial_le, coeff_mul]
  simp only [(isChernClasses_iff_coeff E₁ hw₁).1 hc₁, (isChernClasses_iff_coeff E₂ hw₂).1 hc₂]

end Orbibundle

section VectorBundle

variable {D m : ℕ} {B : Type} [TopologicalSpace B] {F F₁ F₂ : Type} [NormedAddCommGroup F]
  [NormedSpace ℂ F] {V : B → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [MulAction ℂ (TotalSpace F V)] [CompactSpace B] [Nonempty B] [T2Space B]
  [ChartedSpace (Fin D → ℂ) B]

/-- The Chern classes of a vector bundle are those of the orbibundle. -/
theorem isChernClasses_proj_iff (L : F ≃L[ℂ] (Fin (m + 1) → ℂ))
    (hV : ∀ (t : ℂ) (x : TotalSpace F V), t • x = ⟨x.proj, t • x.2⟩)
    {c : ℕ → ComplexCohomology B} :
    IsChernClasses ⟨π F V, FiberBundle.continuous_proj F V⟩ (m + 1) c ↔
      ∀ k, c k = ((orbibundle (D := D) (V := V) L).eulerPolynomial.reflect (m + 1)).coeff k := by
  obtain rfl : ‹MulAction ℂ (TotalSpace F V)› =
      inferInstanceAs (MulAction ℂ (orbibundle (D := D) (V := V) L).Total) :=
    MulAction.ext (funext₂ hV)
  exact isChernClasses_iff_coeff (orbibundle (D := D) (V := V) L) fun _ => rfl

variable {m₁ m₂ : ℕ} {V₁ V₂ : B → Type} [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]
  [∀ b, AddCommGroup (V₁ b)] [∀ b, Module ℂ (V₁ b)] [∀ b, TopologicalSpace (V₁ b)]
  [TopologicalSpace (TotalSpace F₁ V₁)] [FiberBundle F₁ V₁] [VectorBundle ℂ F₁ V₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
  [∀ b, AddCommGroup (V₂ b)] [∀ b, Module ℂ (V₂ b)] [∀ b, TopologicalSpace (V₂ b)]
  [TopologicalSpace (TotalSpace F₂ V₂)] [FiberBundle F₂ V₂] [VectorBundle ℂ F₂ V₂]
  [i₁ : MulAction ℂ (TotalSpace F₁ V₁)] [i₂ : MulAction ℂ (TotalSpace F₂ V₂)]
  [i : MulAction ℂ (TotalSpace (F₁ × F₂) (V₁ ×ᵇ V₂))]

include D in
/-- **The Whitney sum formula** for the sum of two vector bundles other than zero. -/
theorem isChernClasses_prod (L₁ : F₁ ≃L[ℂ] (Fin (m₁ + 1) → ℂ)) (L₂ : F₂ ≃L[ℂ] (Fin (m₂ + 1) → ℂ))
    (h₁ : ∀ (t : ℂ) (x : TotalSpace F₁ V₁), t • x = ⟨x.proj, t • x.2⟩)
    (h₂ : ∀ (t : ℂ) (x : TotalSpace F₂ V₂), t • x = ⟨x.proj, t • x.2⟩)
    (h : ∀ (t : ℂ) (x : TotalSpace (F₁ × F₂) (V₁ ×ᵇ V₂)), t • x = ⟨x.proj, t • x.2⟩)
    {c₁ c₂ : ℕ → ComplexCohomology B}
    (hc₁ : IsChernClasses ⟨π F₁ V₁, FiberBundle.continuous_proj F₁ V₁⟩ (m₁ + 1) c₁)
    (hc₂ : IsChernClasses ⟨π F₂ V₂, FiberBundle.continuous_proj F₂ V₂⟩ (m₂ + 1) c₂) :
    IsChernClasses ⟨π (F₁ × F₂) (V₁ ×ᵇ V₂), FiberBundle.continuous_proj (F₁ × F₂) (V₁ ×ᵇ V₂)⟩
      (m₁ + 1 + (m₂ + 1)) fun k =>
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k, c₁ a.1 * c₂ a.2 := by
  let L : (F₁ × F₂) ≃L[ℂ] (Fin (m₁ + 1 + m₂ + 1) → ℂ) := (L₁.prodCongr L₂).trans
    (.ofFinrankEq (by simp [add_assoc]))
  obtain rfl : i₁ = inferInstanceAs (MulAction ℂ (orbibundle (D := D) (V := V₁) L₁).Total) :=
    MulAction.ext (funext₂ h₁)
  obtain rfl : i₂ = inferInstanceAs (MulAction ℂ (orbibundle (D := D) (V := V₂) L₂).Total) :=
    MulAction.ext (funext₂ h₂)
  obtain rfl : i = inferInstanceAs (MulAction ℂ (orbibundle (D := D) (V := V₁ ×ᵇ V₂) L).Total) :=
    MulAction.ext (funext₂ h)
  have hd := (FiberBundle.Prod.isInducing_diag F₁ V₁ F₂ V₂).continuous
  exact isChernClasses_sum (orbibundle (D := D) (V := V₁ ×ᵇ V₂) L)
    (orbibundle (D := D) (V := V₁) L₁) (orbibundle (D := D) (V := V₂) L₂) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) ⟨fun x => ⟨x.proj, x.2.1⟩, continuous_fst.comp hd⟩
    ⟨fun x => ⟨x.proj, x.2.2⟩, continuous_snd.comp hd⟩ (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun x hx₁ hx₂ => congrArg (TotalSpace.mk x.proj)
      (Prod.ext (TotalSpace.mk_inj.1 hx₁) (TotalSpace.mk_inj.1 hx₂))) rfl hc₁ hc₂

end VectorBundle

end Supplements.ChernClass
