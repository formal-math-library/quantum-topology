import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SystemPresheaf

/-!
# Maps between schemes over a quotient stack and charts

A family of sections on the conjugates of a scheme is determined by one member. The maps between a
scheme and the schemes of its chart are compatible with maps and with the Frobenius automorphism.
-/

open CategoryTheory Opposite

noncomputable section

/-- A family indexed by the integers is determined by one member, if each member determines the next
and the last. -/
theorem WebsterWilliamson.existsUnique_family {M : ℤ → Type*}
    (ψ : ∀ {m n : ℤ}, m + 1 = n → M n → M m)
    (hψ : ∀ {m n : ℤ} (h : m + 1 = n), Function.Bijective (ψ h)) (x : M 0) :
    ∃! s : ∀ n, M n, s 0 = x ∧ ∀ {m n : ℤ} (h : m + 1 = n), ψ h (s n) = s m := by
  obtain ⟨s, hs₀, hs⟩ : ∃ s : ∀ n, M n, s 0 = x ∧ ∀ {m n : ℤ} (h : m + 1 = n), ψ h (s n) = s m := by
    refine ⟨fun n ↦ n.inductionOn' 0 x (fun k _ y ↦ (Equiv.ofBijective _ (hψ rfl)).symm y)
      fun k _ y ↦ ψ (sub_add_cancel k 1) y, Int.inductionOn'_self, fun {m n} h ↦ ?_⟩
    obtain hm | hn := le_or_gt 0 m
    · subst h
      dsimp only
      rw [Int.inductionOn'_add_one hm]
      exact (Equiv.ofBijective _ (hψ rfl)).apply_symm_apply _
    · obtain rfl : m = n - 1 := by lia
      exact (Int.inductionOn'_sub_one (by lia)).symm
  refine ⟨s, ⟨hs₀, hs⟩, fun t ⟨ht₀, ht⟩ ↦ funext fun n ↦ ?_⟩
  induction n with
  | zero => exact ht₀.trans hs₀.symm
  | succ n h => exact (hψ rfl).1 ((ht rfl).trans (h.trans (hs rfl).symm))
  | pred n h => exact (ht (sub_add_cancel _ 1)).symm.trans ((congrArg _ h).trans (hs _))

namespace WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

open QuotientStack

namespace QuotientStack.LisseEtale

variable {p q r : LisseEtale S F} {i j : ℕ}

/-- A scheme over a quotient stack is the scheme of its chart. -/
def toScheme (p : LisseEtale S F) (i : ℕ) : p ⟶ (p.toChart i).scheme 0 :=
  .mk (q := (p.toChart i).scheme 0) (AlgHom.id k p.ring) (AlgHom.ext fun c ↦ by
    have e : (Chart.frobenius k F ^ (0 : ℤ))⁻¹ = 1 := by rw [zpow_zero, inv_one]
    exact congrArg (fun σ : F ≃ₐ[k] F ↦ p.structureMap (σ c)) e) 1
    ((one_smul _ _).trans (mapPoint_id _).symm)

instance (p : LisseEtale S F) (i : ℕ) : IsIso (p.toScheme i) := by
  have e₁ : (AlgHom.id k p.ring).comp (AlgHom.id k p.ring) = AlgHom.id k p.ring := rfl
  have e₂ : mapGroup (AlgHom.id k p.ring) (1 : S.Group p.ring) * 1 = 1 :=
    (mul_one _).trans (map_one _)
  have e₃ : (1 : S.Group p.ring) • p.point = mapPoint (AlgHom.id k p.ring) p.point :=
    (one_smul _ _).trans (mapPoint_id _).symm
  let g : (p.toChart i).scheme 0 ⟶ p :=
    .mk (p := (p.toChart i).scheme 0) (AlgHom.id k p.ring)
      (p.toScheme i).comp_structureMap.symm 1 e₃
  exact ⟨g, Hom.ext e₁ e₂, Hom.ext e₁ e₂⟩

theorem toScheme_comp (f : p ⟶ q) (h : i ≤ j) (h₀ : (chartMap f h).power + 0 = 0) :
    p.toScheme i ≫ Chart.schemeMap (chartMap f h) h₀ = f ≫ q.toScheme j := by
  obtain ⟨a, ⟨t, ht⟩, ha⟩ := f
  have h₁ : (AlgHom.id k p.ring).comp a = a.comp (AlgHom.id k q.ring) := rfl
  let t' : S.Group p.ring := t
  have h₂ : mapGroup (AlgHom.id k p.ring) t' * 1 = mapGroup a 1 * t' := by
    rw [mapGroup_id, map_one, mul_one, one_mul]
  exact Hom.ext h₁ h₂

theorem conj_map_toScheme_comp (p : LisseEtale S F) (i : ℕ) (h : (p.chartConj i).power + 0 = 1) :
    (conj (Chart.frobenius k F).symm).map (p.toScheme i) ≫ Chart.succ (p.toChart i) (zero_add 1) ≫
      Chart.schemeMap (p.chartConj i) h = ((conj (Chart.frobenius k F).symm).obj p).toScheme i := by
  have e₁ : (AlgHom.id k p.ring).comp (AlgHom.id k p.ring) = AlgHom.id k p.ring := rfl
  have e₂ : mapGroup (AlgHom.id k p.ring) (1 : S.Group p.ring) * 1 = 1 :=
    (mul_one _).trans (map_one _)
  have e₃ : (1 : S.Group p.ring) • p.point = mapPoint (AlgHom.id k p.ring) p.point :=
    (one_smul _ _).trans (mapPoint_id _).symm
  let x := (p.toChart i).scheme 1
  let g : (conj (Chart.frobenius k F).symm).obj p ⟶ x :=
    .mk (p := (conj (Chart.frobenius k F).symm).obj p) (q := x) (AlgHom.id k p.ring)
      ((conj (Chart.frobenius k F).symm).map (p.toScheme i) ≫
        Chart.succ (p.toChart i) (zero_add 1)).comp_structureMap 1 e₃
  have e₄ : (conj (Chart.frobenius k F).symm).map (p.toScheme i) ≫
      Chart.succ (p.toChart i) (zero_add 1) = g := Hom.ext e₁ e₂
  rw [← Category.assoc, e₄]
  exact Hom.ext e₁ e₂

end QuotientStack.LisseEtale

end WebsterWilliamson
