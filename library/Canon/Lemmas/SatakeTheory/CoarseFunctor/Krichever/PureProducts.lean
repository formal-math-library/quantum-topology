import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PureFamilies

/-!
# Combinations of products

Let the elements of finitely many modules be given by families of coefficients, and let these
families be pure.  Then the combinations of products of elements, in any group, are determined by
the products of their coefficients.

## Main results

* `SatakeTheory.CoarseFunctor.injective_and_range_of_products`
-/

noncomputable section

universe v

open TensorProduct Function

namespace SatakeTheory.CoarseFunctor

variable {R P C : Type*} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup C]

/-- Products of elements of pure modules have a universal target, whose elements are the families
spanned by products. -/
theorem exists_module_of_products {n : ℕ} {G : Fin n → Type v} [∀ i, AddCommGroup (G i)]
    [∀ i, Module R (G i)] (γ : ∀ i, G i →ₗ[R] P → R)
    (hγ : ∀ i (M' : Type v) [AddCommGroup M'] [Module R M'],
      Injective (tensorFamily M' (γ i))) :
    ∃ (T : Type v) (_ : AddCommGroup T) (_ : Module R T) (t : (∀ i, G i) → M → T)
      (δ : T →ₗ[R] (Fin n → P) → M), (∀ g x p, δ (t g x) p = (∏ i, γ i (g i) (p i)) • x) ∧
        Injective δ ∧ LinearMap.range δ = tupleSpan M (fun i => LinearMap.range (γ i)) ∧
          AddSubgroup.closure {c | ∃ g x, c = t g x} = ⊤ ∧ ∀ m : (∀ i, G i) → M → C,
            (∀ g x y, m g (x + y) = m g x + m g y) →
            (∀ g i a b x, m (update g i (a + b)) x = m (update g i a) x + m (update g i b) x) →
            (∀ g i (r : R) a x, m (update g i (r • a)) x = m (update g i a) (r • x)) →
              ∃ ψ : T →+ C, ∀ g x, ψ (t g x) = m g x := by
  induction n with
  | zero =>
    refine ⟨M, _, _, fun _ x => x, LinearMap.pi fun _ => LinearMap.id, fun g x p => by simp,
      fun x y h => congrFun h Fin.elim0, ?_, ?_, fun m h₁ _ _ =>
        ⟨AddMonoidHom.mk' (m fun i => i.elim0) (h₁ _), fun g x =>
          congrArg (m · x) (Subsingleton.elim _ g)⟩⟩
    · rw [tupleSpan_of_isEmpty]
      exact LinearMap.range_eq_top.2 fun f => ⟨f Fin.elim0, funext fun p =>
        congrArg f (Subsingleton.elim _ p)⟩
    · exact eq_top_iff.2 fun x _ => AddSubgroup.subset_closure ⟨fun i => i.elim0, x, rfl⟩
  | succ n ih =>
    obtain ⟨T, _, _, t, δ, h₁, h₂, h₃, h₄, h₅⟩ := ih (fun i => γ i.succ) fun i => hγ i.succ
    have h₆ := injective_and_range_consCoefficients (E := fun i => LinearMap.range (γ i)) rfl
      (hγ 0 T) h₂ h₃
    refine ⟨G 0 ⊗[R] T, _, _, fun g x => g 0 ⊗ₜ t (Fin.tail g) x, _, fun g x p => ?_, h₆.1, h₆.2,
      ?_, fun m m₁ m₂ m₃ => ?_⟩
    · simp [h₁, Fin.prod_univ_succ, mul_smul, Fin.tail]
    · refine eq_top_iff.2 fun z _ => ?_
      induction z with
      | zero => exact zero_mem _
      | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
      | tmul a τ =>
        refine ((AddSubgroup.closure_le ((AddSubgroup.closure _).comap
          (TensorProduct.mk R (G 0) T a).toAddMonoidHom)).2 ?_) (h₄ ▸ AddSubgroup.mem_top τ)
        rintro _ ⟨g, x, rfl⟩
        exact AddSubgroup.subset_closure ⟨Fin.cons a g, x, rfl⟩
    · have h₇ (a : G 0) := h₅ (fun g => m (Fin.cons a g)) (fun g => m₁ _)
        (fun g i b c x => by simpa only [Fin.cons_update] using m₂ (Fin.cons a g) i.succ b c x)
        fun g i r b x => by simpa only [Fin.cons_update] using m₃ (Fin.cons a g) i.succ r b x
      choose ψ hψ using h₇
      have key {f f' : T →+ C} (h : ∀ g x, f (t g x) = f' (t g x)) : f = f' :=
        AddMonoidHom.eq_of_eqOn_dense h₄ (by rintro _ ⟨g, x, rfl⟩; exact h g x)
      refine ⟨TensorProduct.liftAddHom (AddMonoidHom.mk' ψ fun a b => key fun g x => ?_)
        fun r a τ => ?_, fun g x => ?_⟩
      · rw [AddMonoidHom.add_apply, hψ, hψ, hψ]
        simpa only [Fin.update_cons_zero] using m₂ (Fin.cons a g) 0 a b x
      · refine DFunLike.congr_fun (key (f := ψ (r • a))
          (f' := (ψ a).comp (DistribSMul.toAddMonoidHom T r)) fun g x => ?_) τ
        have h₈ : t g (r • x) = r • t g x := h₂ (funext fun p => by simp [h₁, smul_comm r])
        rw [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply, ← h₈, hψ, hψ]
        simpa only [Fin.update_cons_zero] using m₃ (Fin.cons a g) 0 r a x
      · exact (hψ _ _ _).trans (by rw [Fin.cons_self_tail])

/-- **Combinations of products are determined by their coefficients** when the factors are pure; the
coefficients are the families spanned by products. -/
theorem injective_and_range_of_products {n : ℕ} {G : Fin n → Type v} [∀ i, AddCommGroup (G i)]
    [∀ i, Module R (G i)] (γ : ∀ i, G i →ₗ[R] P → R)
    (hγ : ∀ i (M' : Type v) [AddCommGroup M'] [Module R M'],
      Function.Injective (tensorFamily M' (γ i)))
    (m : (∀ i, G i) → M → C) (h₁ : ∀ g x y, m g (x + y) = m g x + m g y)
    (h₂ : ∀ g i a b x, m (update g i (a + b)) x = m (update g i a) x + m (update g i b) x)
    (h₃ : ∀ g i (r : R) a x, m (update g i (r • a)) x = m (update g i a) (r • x))
    (hm : AddSubgroup.closure {c | ∃ g x, c = m g x} = ⊤) (v : C →+ (Fin n → P) → M)
    (hv : ∀ g x p, v (m g x) p = (∏ i, γ i (g i) (p i)) • x) :
    Function.Injective v ∧ Set.range v = tupleSpan M fun i => LinearMap.range (γ i) := by
  obtain ⟨T, _, _, t, δ, h₄, h₅, h₆, h₇, h₈⟩ := exists_module_of_products (C := C) (M := M) γ hγ
  obtain ⟨ψ, hψ⟩ := h₈ m h₁ h₂ h₃
  have hs : Surjective ψ := AddMonoidHom.range_eq_top.1 (eq_top_iff.2 (hm ▸
    (AddSubgroup.closure_le _).2 (by rintro _ ⟨g, x, rfl⟩; exact ⟨t g x, hψ g x⟩)))
  have h : v.comp ψ = δ.toAddMonoidHom := AddMonoidHom.eq_of_eqOn_dense h₇ (by
    rintro _ ⟨g, x, rfl⟩
    exact funext fun p => by simp [hψ, hv, h₄])
  have h' : v ∘ ψ = δ := funext fun a => DFunLike.congr_fun h a
  refine ⟨?_, ?_⟩
  · exact Injective.of_comp_right (h' ▸ h₅) hs
  · rw [← h₆, ← hs.range_comp, h', LinearMap.coe_range]

end SatakeTheory.CoarseFunctor

end
