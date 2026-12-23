import Canon.Other.Proofs.FiniteType.Goussarov.NEquivalence
import Canon.Other.Proofs.Lemmas.FiniteType.BraidClosure.Descent
import Canon.Other.Proofs.Lemmas.FiniteType.BraidSymbol.ResolutionSum
import Canon.Other.Proofs.Lemmas.FiniteType.SingularBraiding.MarkedWord
import Canon.Other.Proofs.Lemmas.FiniteType.SingularKnot.ChordDiagram

/-!
# Vassiliev equivalence is equivalence by commutator moves

The class of a knot up to commutator moves of depth `k` is an invariant of order at most `k`, and
every such invariant is constant along these moves. So two knots have the same invariants of order
at most `k` exactly when commutator moves of depth `k` join them.

## Main results

* `Canon.isVassiliev_ofType`
* `Canon.isNEquivalent_iff_eqvGen_isCommutatorMove`
* `Canon.isNEquivalent_iff_reflTransGen_braidCommutator`
-/

noncomputable section

namespace Canon

open BraidGroup CommutatorClass
open MonoidAlgebra (single mapDomainAlgHom)

namespace BraidGroup

variable {m : ℕ} {A : Type*} [AddCommGroup A] (v : KnotType → A)

/-- Conjugation does not change the extended value. -/
theorem closureExtend_conj (a : BraidGroup m) (y : MonoidAlgebra ℤ (BraidGroup m)) :
    closureExtend v (single a 1 * y * single a⁻¹ 1) = closureExtend v y := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add b c hb hc => rw [mul_add, add_mul, map_add, map_add, hb, hc]
  | single g r =>
    simp [closureExtend, MonoidAlgebra.single_mul_single, closureValue_conj]

/-- Conjugation by a braid, on pure braids. -/
def conjPure (a : BraidGroup m) : pureBraidGroup m →* pureBraidGroup m :=
  ((MulAut.conj a).toMonoidHom.comp (pureBraidGroup m).subtype).codRestrict _ fun x =>
    (show (pureBraidGroup m).Normal from MonoidHom.normal_ker _).conj_mem _ x.2 a

theorem pureAlgHom_conjPure (a : BraidGroup m) (y : MonoidAlgebra ℤ (pureBraidGroup m)) :
    SingularWord.pureAlgHom m ℤ (mapDomainAlgHom ℤ ℤ (conjPure a) y) =
      single a 1 * SingularWord.pureAlgHom m ℤ y * single a⁻¹ 1 := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add b c hb hc => rw [map_add, map_add, map_add, hb, hc, mul_add, add_mul]
  | single g r =>
    simp [SingularWord.pureAlgHom, conjPure, MonoidAlgebra.single_mul_single]

end BraidGroup

/-- The class of the closure kills singular braids with one cycle and more than `k` double
points. -/
theorem closureExtend_resolution_ofType {k n : ℕ} (u : SingularWord (n + 1))
    (hu : ∀ i j, u.permutation.SameCycle i j) (hk : k < u.doublePoints) :
    closureExtend (ofType k) (u.resolution ℤ) = 0 := by
  obtain ⟨a, ha⟩ := exists_conj_mem_pure (β := SingularWord.underlyingBraid u)
    (by rwa [SingularWord.toPerm_underlyingBraid])
  set p := a⁻¹ * SingularWord.underlyingBraid u * a * (cycleBraid (n + 1))⁻¹ with hp
  set c := SingularWord.correction ℤ u
  have e : single a⁻¹ 1 * u.resolution ℤ * single a⁻¹⁻¹ 1 =
      SingularWord.pureAlgHom (n + 1) ℤ (single ⟨p, ha⟩ 1 *
        mapDomainAlgHom ℤ ℤ (conjPure (cycleBraid (n + 1) * a⁻¹)) c) *
          single (cycleBraid (n + 1)) 1 := by
    rw [SingularWord.resolution_eq, map_mul, pureAlgHom_conjPure,
      show SingularWord.pureAlgHom (n + 1) ℤ (single ⟨p, ha⟩ 1) = single p 1 by
        simp [SingularWord.pureAlgHom]]
    simp only [c, ← mul_assoc, MonoidAlgebra.single_mul_single, one_mul]
    simp only [mul_assoc, MonoidAlgebra.single_mul_single, one_mul, hp]
    group
  rw [← closureExtend_conj _ a⁻¹, e]
  show cycleValue k (n + 1) (SingularWord.pureAlgHom (n + 1) ℤ _) = 0
  obtain ⟨s, hs⟩ : ∃ s, u.doublePoints = s + 1 := ⟨u.doublePoints - 1, by omega⟩
  refine cycleValue_eq_zero s (D := u.doublePoints) hk (hs ▸ pureAlgHom_mem_deepProducts _ ?_)
  exact mul_mem_augmentationPower_of_mem _
    (mapDomain_mem_augmentationPower _ (SingularWord.realizes_correction ℤ u).mem)

/-- The class up to commutator moves of depth `k` is an invariant of order at most `k`. -/
theorem isVassiliev_ofType (k : ℕ) : IsVassiliev (k : ℤ) (ofType k) := by
  intro S hS K hK
  obtain ⟨D, hD⟩ := S.exists_hasChordDiagram_numDoublePoints
  obtain ⟨m, u, l, e, hu, hπ, -, hres⟩ := S.exists_markedBraidWord hD
  have hd : u.doublePoints = S.numDoublePoints := by
    rw [← SingularWord.length_chordList, hu, List.length_ofFn]
  have hk : k < u.doublePoints := by rw [hd]; exact_mod_cast hS
  obtain ⟨n, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by
    cases u with
    | nil => simp [SingularWord.doublePoints] at hk
    | cons x u => have := x.1.isLt; omega⟩
  refine Eq.trans ?_ (closureExtend_resolution_ofType u hπ hk)
  rw [← one_mul (u.resolution ℤ), MonoidAlgebra.one_def, ← SingularWord.switchingSum_eq_map,
    SingularWord.switchingSum_eq_sum _ u _ hd, SingularKnot.resolutionSum]
  refine Fintype.sum_equiv ((Equiv.arrowCongr e.symm (Equiv.refl _)).trans
    (Equiv.piCongrRight fun _ => ?_)) _ _ fun ε => ?_
  · exact ⟨fun a => decide (a = 1), fun b => if b then 1 else -1, fun a => by
      rcases Int.units_eq_one_or a with rfl | rfl <;> simp, fun b => by cases b <;> simp⟩
  · obtain ⟨J, hJ, hcl⟩ := hres ε (K ε) (hK ε)
    rw [one_mul, ← hJ]
    refine congr_arg₂ (· • ·) ?_ ?_
    · rw [Units.coe_prod, ← e.prod_comp]
      refine Finset.prod_congr rfl fun j _ => ?_
      rcases Int.units_eq_one_or (ε (e j)) with h | h <;> simp [h]
    · simpa [closureExtend] using (closureValue_eq (ofType k) hcl).symm

/-- An invariant of order at most `k` does not see a commutator move of depth `k`. -/
theorem IsVassiliev.eq_of_isCommutatorMove {A : Type*} [AddCommGroup A] {k : ℕ}
    {v : KnotType → A} (hv : IsVassiliev (k : ℤ) v) {s t : KnotType}
    (h : IsCommutatorMove k s t) : v s = v t := by
  obtain ⟨K₁, K₂, n, β, c, rfl, rfl, hc, h₁, h₂⟩ := h
  rw [← Subgroup.top_subtype_lowerCentralSeries] at hc
  obtain ⟨c, hc, rfl⟩ := hc
  have key : ∀ {y : MonoidAlgebra ℤ (pureBraidGroup n)},
      y ∈ augmentationPower ℤ (pureBraidGroup n) (k + 1) →
        closureExtend v (single β 1 * SingularWord.pureAlgHom n ℤ y) = 0 := by
    intro y hy
    rw [SingularWord.augmentationPower_eq_span] at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, hw, hd, rfl⟩ := hy
      obtain ⟨b, hb₀, hb₁, hb₂⟩ := SingularWord.exists_word β
      rw [SingularWord.pureAlgHom_pureResolution ℤ hw, ← hb₂ ℤ,
        ← SingularWord.resolution_append]
      refine linearCombination_closureValue_resolution hv _ ?_
        (by rw [SingularWord.doublePoints_append, hb₀, hd]; omega)
      rw [SingularWord.permutation_append, hb₁, hw, mul_one]
      exact h₁.sameCycle.2
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, mul_add, map_add, ha, hb, add_zero]
    | smul r a _ ha => rw [map_smul, mul_smul_comm, map_smul, ha, smul_zero]
  have h0 := key (groupDelta_mem_of_mem_lowerCentralSeries (R := ℤ) k hc)
  rw [SingularWord.pureAlgHom, mapDomain_groupDelta, groupDelta, mul_sub, mul_one,
    MonoidAlgebra.single_mul_single, one_mul, map_sub, sub_eq_zero] at h0
  rw [← closureValue_eq v h₁, ← closureValue_eq v h₂]
  simpa [closureExtend] using h0.symm

/-- Knots have the same invariants of order at most `k` exactly when commutator moves of depth `k`
join them. -/
theorem isNEquivalent_iff_eqvGen_isCommutatorMove {k : ℕ} {K K' : Knot} :
    IsNEquivalent k K K' ↔ Relation.EqvGen (IsCommutatorMove k) K.type K'.type := by
  refine ⟨fun h => eqvGen_of_mk_eq (h (CommutatorClass k) (ofType k) (isVassiliev_ofType k)),
    fun h A _ v hv => ?_⟩
  suffices key : ∀ {s t : KnotType}, Relation.EqvGen (IsCommutatorMove k) s t → v s = v t from
    key h
  intro s t h
  induction h with
  | rel s t h => exact hv.eq_of_isCommutatorMove h
  | refl s => rfl
  | symm s t _ ih => exact ih.symm
  | trans s t u _ _ ih ih' => exact ih.trans ih'

/-- Knots have the same invariants of order at most `k` exactly when a chain of knots joins them
in which neighbours close braids `β` and `β c`, with `c` in the term `k` of the lower central
series of the pure braid group. -/
theorem isNEquivalent_iff_reflTransGen_braidCommutator {k : ℕ} {K K' : Knot} :
    IsNEquivalent k K K' ↔ Relation.ReflTransGen
      (fun k₁ k₂ : KnotType => ∃ (K₁ K₂ : Knot) (n : ℕ) (β : BraidGroup n)
        (c : pureBraidGroup n), K₁.type = k₁ ∧ K₂.type = k₂ ∧ 1 ≤ n ∧
          c ∈ (⊤ : Subgroup (pureBraidGroup n)).lowerCentralSeries k ∧
          ((IsClosure β K₁.1 ∧ IsClosure (β * (c : BraidGroup n)) K₂.1) ∨
            (IsClosure β K₂.1 ∧ IsClosure (β * (c : BraidGroup n)) K₁.1)))
      K.type K'.type := by
  rw [isNEquivalent_iff_eqvGen_isCommutatorMove]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have step : ∀ {s t : KnotType}, IsCommutatorMove k s t →
        ∃ (K₁ K₂ : Knot) (n : ℕ) (β : BraidGroup n) (c : pureBraidGroup n),
          K₁.type = s ∧ K₂.type = t ∧ 1 ≤ n ∧
          c ∈ (⊤ : Subgroup (pureBraidGroup n)).lowerCentralSeries k ∧
          IsClosure β K₁.1 ∧ IsClosure (β * (c : BraidGroup n)) K₂.1 := by
      rintro s t ⟨K₁, K₂, n, β, c, e₁, e₂, hc, h₁, h₂⟩
      rw [← Subgroup.top_subtype_lowerCentralSeries] at hc
      obtain ⟨c, hc, rfl⟩ := hc
      exact ⟨K₁, K₂, n, β, c, e₁, e₂, h₁.sameCycle.1, hc, h₁, h₂⟩
    suffices key : ∀ {r : KnotType → KnotType → Prop},
        (∀ s t, IsCommutatorMove k s t → r s t ∧ r t s) →
        ∀ {s t : KnotType}, Relation.EqvGen (IsCommutatorMove k) s t →
          Relation.ReflTransGen r s t ∧ Relation.ReflTransGen r t s by
      refine (key (fun s t hst => ?_) h).1
      obtain ⟨K₁, K₂, n, β, c, e₁, e₂, hn, hc, h₁, h₂⟩ := step hst
      exact ⟨⟨K₁, K₂, n, β, c, e₁, e₂, hn, hc, Or.inl ⟨h₁, h₂⟩⟩,
        ⟨K₂, K₁, n, β, c, e₂, e₁, hn, hc, Or.inr ⟨h₁, h₂⟩⟩⟩
    intro r hr s t h
    induction h with
    | rel s t h => exact ⟨.single (hr s t h).1, .single (hr s t h).2⟩
    | refl s => exact ⟨.refl, .refl⟩
    | symm s t _ ih => exact ih.symm
    | trans s t u _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih'.2.trans ih.2⟩
  · generalize K'.type = t at h ⊢
    induction h with
    | refl => exact .refl _
    | tail _ h ih =>
      obtain ⟨K₁, K₂, n, β, c, rfl, rfl, -, hc, hor⟩ := h
      have hc' : (c : BraidGroup n) ∈ (pureBraidGroup n).lowerCentralSeries k := by
        rw [← Subgroup.top_subtype_lowerCentralSeries]; exact ⟨c, hc, rfl⟩
      refine ih.trans _ _ _ ?_
      rcases hor with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact .rel _ _ ⟨K₁, K₂, n, β, c, rfl, rfl, hc', h₁, h₂⟩
      · exact .symm _ _ (.rel _ _ ⟨K₂, K₁, n, β, c, rfl, rfl, hc', h₁, h₂⟩)

end Canon

end
