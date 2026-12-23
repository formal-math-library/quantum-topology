/-
The size of the acyclic part of a space of residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.FieldDifferential

/-!
# Counting the acyclic part of residual fields

Over cohomological residual fields, the residual fields of a larger space are the sum of the former
and of pairs of a field and its differential.  An `A`-field of form degree `q` and a `B`-field that
is dual to one of form degree `3 - q` have the same degree, so the rank of the differential counts
the pairs of the degrees `q` and `2 - q` together.

## Main results

* `QuantisationTheory.BVBFV.exists_embedding_of_chainMap`: an injective map of residual fields that
  commutes with the differentials embeds the pairs, up to an exchange of the degrees `q` and
  `2 - q`.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {W W' W₀ : ResidualSpace P}
  {M : Bool → W₀.Res → W.Res → ℝ} {M' : Bool → W₀.Res → W'.Res → ℝ} {ι : Type} [Fintype ι]

/-- A residual field is closed if and only if its components are. -/
theorem fieldDifferential_eq_zero_iff {g : ℤ} {v : residualPart W ι g} :
    fieldDifferential W ι g v = 0 ↔ ∀ i, differentialA W (fun r => v.1 (true, i, r)) = 0 ∧
      differentialB W (fun r => v.1 (false, i, r)) = 0 := by
  refine ⟨fun h i => ⟨funext fun s => ?_, funext fun s => ?_⟩, fun h =>
    Subtype.ext (funext fun ⟨k, i, s⟩ => ?_)⟩
  · simpa [h] using fieldDifferential_apply v true i s
  · simpa [h] using fieldDifferential_apply v false i s
  · rw [fieldDifferential_apply, (h i).1, (h i).2]
    cases k <;> simp

namespace Splitting

/-- The number of lines of one degree. -/
theorem card_lineDegree (S : Splitting W W₀ M) (g : ℤ) :
    Fintype.card {y : Bool × ι × S.Index // S.lineDegree y = g} = Fintype.card ι *
      ((if g = 0 then 2 else 1) *
        Fintype.card {u // ((S.degree u : ℤ) - 1).natAbs = g.natAbs}) := by
  rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum, Finset.mul_sum]
  have h : ∀ a b : ℤ, ((if 1 - a = b then 1 else 0) + if a - 1 = b then 1 else 0) =
      (if b = 0 then 2 else 1) * if (a - 1).natAbs = b.natAbs then 1 else 0 := fun a b => by
    split_ifs <;> omega
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_congr rfl fun i _ => (Fintype.sum_bool _).trans (h (S.degree u) g),
    Finset.sum_const, Finset.card_univ, smul_eq_mul]

omit [Fintype ι] in
/-- The degree of a coordinate of a line. -/
theorem coordinateDegree_eq (S : Splitting W W₀ M) {k : Bool} {i : ι} {u : S.Index} {r : W.Res}
    (h : W.deg r = S.degree u + if k then 0 else 1) :
    coordinateDegree W.deg (k, i, r) = S.lineDegree (k, i, u) := by
  cases k <;> simp only [coordinateDegree, lineDegree, h, if_true, Bool.false_eq_true, if_false] <;>
    omega

/-- Over cohomological residual fields the differential is given by the pairs. -/
theorem differential_eq_sum (S : Splitting W W₀ M) (hM : IsResidualReduction W W₀ M)
    (h₀ : ∀ r s, W₀.differential r s = 0) (r s : W.Res) :
    W.differential r s =
      ∑ u, S.dual (Sum.inr (Sum.inl u)) r * S.basis (Sum.inr (Sum.inr u)) s := by
  have h : differentialA W = ∑ u, (S.basis.coord (Sum.inr (Sum.inl u))).smulRight
      (S.basis (Sum.inr (Sum.inr u))) := S.basis.ext fun x => by
    rcases x with t | u | u
    · rw [S.basis_inl]
      refine Eq.trans (funext fun s => ?_) (Eq.symm (b := 0) ?_)
      · rw [differentialA_apply, hM.2.2.1]
        exact Finset.sum_eq_zero fun _ _ => by rw [h₀, zero_mul]
      · simp [← S.basis_inl]
    · simp [S.differential_basis, Finsupp.single_apply]
    · rw [← S.differential_basis, differentialA_differentialA, S.differential_basis]
      simp
  simpa [differentialA_apply, Pi.single_apply, dual] using
    congrFun (LinearMap.congr_fun h (Pi.single r 1)) s

/-- Coordinates of residual fields that determine the differential. -/
theorem exists_coordinates (S : Splitting W W₀ M) (hM : IsResidualReduction W W₀ M)
    (h₀ : ∀ r s, W₀.differential r s = 0) (g : ℤ) :
    ∃ c : residualPart W ι g →ₗ[ℝ] {y : Bool × ι × S.Index // S.lineDegree y = g} → ℝ,
      ∀ v, c v = 0 → fieldDifferential W ι g v = 0 := by
  let a : Bool → S.Index → W.Res → ℝ := fun k u =>
    if k then S.dual (Sum.inr (Sum.inl u)) else S.basis (Sum.inr (Sum.inr u))
  have ha : ∀ k u, IsHomogeneous W (S.degree u + if k then 0 else 1) (a k u) := fun k u => by
    cases k
    · exact S.isHomogeneous_basis hM (Sum.inr (Sum.inr u))
    · exact S.isHomogeneous_dual hM (Sum.inr (Sum.inl u))
  refine ⟨LinearMap.pi fun y => (∑ r, a y.1.1 y.1.2.2 r • LinearMap.proj (y.1.1, y.1.2.1, r)) ∘ₗ
    Submodule.subtype _, fun v hv => ?_⟩
  have h : ∀ k i u, ∑ r, a k u r * v.1 (k, i, r) = 0 := fun k i u => by
    by_cases hg : S.lineDegree (k, i, u) = g
    · simpa using congrFun hv ⟨(k, i, u), hg⟩
    · refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : W.deg r = S.degree u + if k then 0 else 1
      · rw [v.2 (k, i, r) fun e => hg ((S.coordinateDegree_eq hr).symm.trans e), mul_zero]
      · rw [ha k u r hr, zero_mul]
  refine fieldDifferential_eq_zero_iff.2 fun i => ⟨funext fun s => ?_, funext fun s => ?_⟩
  · simp only [differentialA_apply, S.differential_eq_sum hM h₀, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun u _ => Eq.trans ?_ (mul_eq_zero_of_left (h true i u)
      (S.basis (Sum.inr (Sum.inr u)) s))
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by simp only [a, if_true]; ring
  · simp only [differentialB_apply, S.differential_eq_sum hM h₀, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun u _ => Eq.trans ?_ (mul_eq_zero_of_right
      (S.dual (Sum.inr (Sum.inl u)) s) (h false i u))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => mul_assoc _ _ _

/-- Combinations of the lines of a splitting are not closed. -/
theorem exists_lines (S : Splitting W W₀ M) (hM : IsResidualReduction W W₀ M) (g : ℤ) :
    ∃ e : ({y : Bool × ι × S.Index // S.lineDegree y = g} → ℝ) →ₗ[ℝ] residualPart W ι g,
      ∀ x, fieldDifferential W ι g (e x) = 0 → x = 0 := by
  let b : Bool → S.Index → W.Res → ℝ := fun k u =>
    if k then S.basis (Sum.inr (Sum.inl u)) else S.dual (Sum.inr (Sum.inr u))
  have hb : ∀ k u, IsHomogeneous W (S.degree u + if k then 0 else 1) (b k u) := fun k u => by
    cases k
    · exact S.isHomogeneous_dual hM (Sum.inr (Sum.inr u))
    · exact S.isHomogeneous_basis hM (Sum.inr (Sum.inl u))
  let f : ({y : Bool × ι × S.Index // S.lineDegree y = g} → ℝ) →ₗ[ℝ] Bool × ι × S.Index → ℝ :=
    Function.ExtendByZero.linearMap ℝ Subtype.val
  have hf : ∀ x y, S.lineDegree y ≠ g → f x y = 0 := fun x y hy =>
    Function.extend_apply' _ _ _ fun ⟨z, hz⟩ => hy (hz ▸ z.2)
  let e := LinearMap.pi fun z : Bool × ι × W.Res =>
    (∑ u, b z.1 u z.2.2 • LinearMap.proj (z.1, z.2.1, u)) ∘ₗ f
  have he : ∀ x k i r, e x (k, i, r) = ∑ u, b k u r * f x (k, i, u) := fun x k i r => by
    simp [e]
  refine ⟨e.codRestrict _ fun x ⟨k, i, r⟩ hz => (he x k i r).trans (Finset.sum_eq_zero
    fun u _ => ?_), fun x hx => ?_⟩
  · by_cases hr : W.deg r = S.degree u + if k then 0 else 1
    · rw [hf x _ fun h => hz ((S.coordinateDegree_eq hr).trans h), mul_zero]
    · rw [hb k u r hr, zero_mul]
  have h0 : ∀ k i u, f x (k, i, u) = 0 := fun k i u => by
    have h := fieldDifferential_eq_zero_iff.1 hx i
    cases k
    · calc f x (false, i, u)
        _ = ∑ s, S.basis (Sum.inr (Sum.inr u)) s * e x (false, i, s) := by
          simp only [he, b, Bool.false_eq_true, if_false, Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
          simp [← Finset.sum_mul, S.sum_basis_mul_dual]
        _ = ∑ r, S.basis (Sum.inr (Sum.inl u)) r *
              differentialB W (fun r => e x (false, i, r)) r := by
          simp only [← S.differential_basis, differentialA_apply, differentialB_apply,
            Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
          exact Finset.sum_comm
        _ = 0 := Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _ (congrFun h.2 r)
    · have h1 : S.basis.coord (Sum.inr (Sum.inr u))
          (differentialA W fun r => e x (true, i, r)) = 0 := (congrArg _ h.1).trans (map_zero _)
      rw [show (fun r => e x (true, i, r)) = ∑ v, f x (true, i, v) • S.basis (Sum.inr (Sum.inl v))
        from funext fun r => by simp [he, b, mul_comm, Finset.sum_apply]] at h1
      simpa [S.differential_basis, Finsupp.single_apply] using h1
  exact funext fun y => (Subtype.val_injective.extend_apply x 0 y).symm.trans (h0 _ _ _)

end Splitting

/-- **Counting pairs.** Let two spaces of residual fields be reduced to the same cohomological
residual fields.  An injective map between them that commutes with the differentials embeds the
pairs of the one into those of the other, up to an exchange of the degrees `q` and `2 - q`. -/
theorem exists_embedding_of_chainMap [Nonempty ι]
    (hM : IsResidualReduction W W₀ M) (hM' : IsResidualReduction W' W₀ M')
    (h₀ : ∀ r s, W₀.differential r s = 0) (S : Splitting W W₀ M) (S' : Splitting W' W₀ M')
    (Φ : ∀ g, residualPart W' ι g →ₗ[ℝ] residualPart W ι g) (hΦ : ∀ g, Function.Injective (Φ g))
    (hd : ∀ g x, fieldDifferential W ι g (Φ g x) = Φ (g - 1) (fieldDifferential W' ι g x)) :
    ∃ j : S'.Index ↪ S.Index, ∀ u, S.degree (j u) = S'.degree u ∨
      S.degree (j u) + S'.degree u = 2 := by
  have hcard : ∀ c : ℕ, Fintype.card {u // ((S'.degree u : ℤ) - 1).natAbs = c} ≤
      Fintype.card {u // ((S.degree u : ℤ) - 1).natAbs = c} := fun c => by
    obtain ⟨f, hf⟩ := S.exists_coordinates (ι := ι) hM h₀ c
    obtain ⟨e, he⟩ := S'.exists_lines (ι := ι) hM' c
    have h := LinearMap.finrank_le_finrank_of_injective (f := f ∘ₗ Φ c ∘ₗ e)
      ((injective_iff_map_eq_zero _).2 fun x hx => he x (hΦ _
        ((hd _ _).symm.trans ((hf _ hx).trans (map_zero _).symm))))
    rw [finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, S.card_lineDegree,
      S'.card_lineDegree] at h
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left h Fintype.card_pos)
      (by split_ifs <;> simp)
  have j := fun c => (Function.Embedding.nonempty_of_card_le (hcard c)).some
  refine ⟨⟨fun u => (j _ ⟨u, rfl⟩).1, fun u v h => ?_⟩, fun u => ?_⟩
  · have key : ∀ c (hc : ((S'.degree v : ℤ) - 1).natAbs = c),
        (j _ ⟨v, rfl⟩).1 = (j c ⟨v, hc⟩).1 := by
      rintro _ rfl
      rfl
    have hc : ((S'.degree v : ℤ) - 1).natAbs = ((S'.degree u : ℤ) - 1).natAbs := by
      rw [← (j _ ⟨v, rfl⟩).2, ← (j _ ⟨u, rfl⟩).2]
      exact congrArg (fun w => ((S.degree w : ℤ) - 1).natAbs) h.symm
    exact congrArg Subtype.val ((j _).injective (Subtype.ext (h.trans (key _ hc))))
  · have h : ((S.degree (j _ ⟨u, rfl⟩).1 : ℤ) - 1).natAbs = ((S'.degree u : ℤ) - 1).natAbs :=
      (j _ ⟨u, rfl⟩).2
    change S.degree (j _ ⟨u, rfl⟩).1 = _ ∨ S.degree (j _ ⟨u, rfl⟩).1 + _ = 2
    omega

end QuantisationTheory.BVBFV
