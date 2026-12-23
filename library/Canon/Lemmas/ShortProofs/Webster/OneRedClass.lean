import Canon.Lemmas.FloerLinks.Webster.ClassIndex
import Canon.Lemmas.FloerLinks.Webster.LinkHomology
import Canon.Lemmas.FloerLinks.Webster.MinusculeWeights
import Canon.Lemmas.FloerLinks.Webster.TopFunctional
import Canon.Lemmas.KLR.TensorProductBlocks
import Canon.Lemmas.QuantumGroup.LusztigRep.Grading
import Canon.Lemmas.ShortProofs.Webster.ClassExamples

/-!
# Classes on one red strand

On one upward strand the vector of a triple is the highest weight vector with the operators `F_i`
of the black strands applied, of the weight that these strands determine. For `𝔰𝔩₂` and the vector
representation every object has exactly one class, the combination by the Euler characteristics
of its blocks. In every type, on the block `k[y]/(y²)` the multiples of the vector that are the
class of the module on which `y` acts by zero are those by the inverse of the graded dimension of
the block, so the vector itself is not one.

## Main results

* `ShortProofs.WebsterClass.existsUnique_isClass_vector`
* `ShortProofs.WebsterClass.isClass_moduleObject_trivialOne_iff`
* `ShortProofs.WebsterClass.not_isClass_moduleObject_trivialOne_one`
-/

noncomputable section

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

namespace ShortProofs.WebsterClass

open KLR KLR.CupCap KLR.TensorProductAlgebra FoamCat.Webster QuantumGroup FloerLinks.Webster

/-- The series of a Laurent polynomial determines it. -/
theorem algebraMap_qSeries_inj {p p' : ℤ[T;T⁻¹]}
    (h : algebraMap ℤ[T;T⁻¹] QSeries p = algebraMap ℤ[T;T⁻¹] QSeries p') : p = p' := by
  have key : ∀ a : ℤ[T;T⁻¹],
      shiftHom (LaurentPolynomial.invert a) = algebraMap ℤ[T;T⁻¹] QSeries a := fun a =>
    congrArg (fun b => QSeries.ofPolynomial b)
      (LaurentPolynomial.involutive_invert a)
  exact LaurentPolynomial.invert.injective
    (shiftHom_injective ((key p).trans (h.trans (key p').symm)))

/-- An idempotent that is zero cuts every Euler characteristic. -/
theorem eulerSeries_eq_zero {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
    {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)] [NeZero D]
    {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I} {s : StendhalTriple ls ν}
    (hs : idem Q ls s = 0) (X : ScaledDerivedCategory C Q D ls ν) : eulerSeries s X = 0 := by
  obtain ⟨K, rfl⟩ := (Localization.Construction.objEquiv (scaledQuasiIso C Q D ls ν)).surjective X
  refine qSeries_ext fun j => ?_
  refine ((coeff_eulerSeries s _ j).trans (eulerCoeff_Q_obj s K j)).trans
    ((finsum_eq_zero_of_forall_eq_zero fun a => ?_).trans HahnSeries.coeff_zero.symm)
  have : Subsingleton ((piece C Q D ls s j).obj (K.obj.X a)) :=
    ⟨fun x y => Subtype.ext (x.2.2.symm.trans
      ((show _ = _ by rw [hs, zero_smul, zero_smul]).trans y.2.2))⟩
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

section OneRed

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w : List I} {S : STData C hC hN w} (col : Colouring C hC hN S.q w)
  (μ : I → ℕ)

/-- With one upward red strand and the black strands on its right, the vector is the highest
weight vector with their operators applied. -/
theorem projectiveVector_oneRed {ν : Multiset I}
    (t : StendhalTriple (labels C w ![(μ, true)]) ν) (ht : (t.kappa 0 : ℕ) = 0) :
    projectiveVector col ![(μ, true)] t =
      applyF (col.obj μ).obj (List.ofFn t.seq.1) (col.vec μ) := by
  have h0 : kappaOrCard t 0 = 0 := (dif_pos Nat.one_pos).trans ht
  have h1 : blacksAfter t 0 = List.ofFn t.seq.1 := by
    rw [blacksAfter, h0, kappaOrCard, dif_neg (by omega), List.drop_zero, Nat.sub_zero,
      List.take_of_length_le (List.length_ofFn).le]
  unfold projectiveVector
  refine (if_pos h0).trans ?_
  show applyF (col.obj μ).obj (blacksAfter t 0) (col.vec μ) = _
  rw [h1]

/-- With a black strand on the left of the red one the vector is zero. -/
theorem projectiveVector_oneRed_left {ν : Multiset I}
    (t : StendhalTriple (labels C w ![(μ, true)]) ν) (ht : (t.kappa 0 : ℕ) ≠ 0) :
    projectiveVector col ![(μ, true)] t = 0 := by
  have h0 : kappaOrCard t 0 = (t.kappa 0 : ℕ) := dif_pos Nat.one_pos
  unfold projectiveVector
  exact if_neg (by rw [h0]; exact ht)

/-- The operators of a list of labels lower the weight by their roots. -/
theorem applyF_mem_weight (X : LusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] S.q) :
    ∀ (L : List I) (x : I → ℤ) (v : X.V), v ∈ X.weight x →
      applyF X L v ∈ X.weight (x - (L.map C.simpleRoot).sum)
  | [], x, v, hv => by rw [List.map_nil, List.sum_nil, sub_zero]; exact hv
  | i :: L, x, v, hv => by
    have h := applyF_mem_weight X L _ _ (X.F_mem i 1 x v hv)
    rw [one_smul, sub_sub] at h
    rw [List.map_cons, List.sum_cons]
    exact h

/-- The vector of a triple has the weight of the colour less the roots of its black strands. -/
theorem projectiveVector_oneRed_mem {ν : Multiset I}
    (t : StendhalTriple (labels C w ![(μ, true)]) ν) :
    projectiveVector col ![(μ, true)] t ∈
      (col.obj μ).obj.weight ((fun i => (μ i : ℤ)) - (ν.map C.simpleRoot).sum) := by
  by_cases ht : (t.kappa 0 : ℕ) = 0
  · have h := applyF_mem_weight (col.obj μ).obj (List.ofFn t.seq.1) _ _ (col.vec_mem μ)
    have hν : ((List.ofFn t.seq.1 : List I) : Multiset I) = ν :=
      (Fin.univ_val_map t.seq.1).symm.trans t.seq.2
    have hsum : (ν.map C.simpleRoot).sum = ((List.ofFn t.seq.1).map C.simpleRoot).sum := by
      conv_lhs => rw [← hν]
      rw [Multiset.map_coe, Multiset.sum_coe]
    rw [projectiveVector_oneRed col μ t ht, hsum]
    exact h
  · rw [projectiveVector_oneRed_left col μ t ht]
    exact Submodule.zero_mem _

include hC in
/-- The roots of the black strands determine them. -/
theorem eq_of_sum_simpleRoot_eq {ν ν' : Multiset I}
    (h : (ν.map C.simpleRoot).sum = (ν'.map C.simpleRoot).sum) : ν = ν' := by
  have key : ∀ α : Multiset I,
      (α.map C.simpleRoot).sum = C.toWeight fun i => (α.count i : ℤ) := fun α => by
    induction α using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero, Multiset.sum_zero,
        show (fun i => (((0 : Multiset I).count i : ℕ) : ℤ)) = 0 from funext fun i => by simp,
        CartanDatum.toWeight_zero]
    | cons i α ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih,
        show (fun j => (((i ::ₘ α).count j : ℕ) : ℤ)) =
          Pi.single i 1 + fun j => ((α.count j : ℕ) : ℤ) from funext fun j => by
            rw [Pi.add_apply, Pi.single_apply, Multiset.count_cons]
            push_cast
            ring,
        CartanDatum.toWeight_add, CartanDatum.toWeight_single]
  rw [key, key] at h
  exact Multiset.ext.2 fun i => Nat.cast_injective (congrFun (hC.toWeight_injective h) i)

/-- For `μ_i ≠ 0` the vector `F_i v` is not zero. -/
theorem F_vec_ne_zero (i : I) (hi : μ i ≠ 0) :
    (col.obj μ).obj.ρ (RestrictedUq.F (ReductiveDatum.simplyConnected C hC hN).latticeDatum
      ℤ[T;T⁻¹] S.q i 1) (col.vec μ) ≠ 0 := fun h => by
  have hm := E_F_apply_sub (col.obj μ).obj i (col.vec_mem μ)
  rw [h, map_zero, col.E_vec μ i 1 one_ne_zero, map_zero, sub_zero] at hm
  have : Module.Free ℤ[T;T⁻¹] (col.obj μ).obj.V := (col.obj μ).property.2
  exact (smul_eq_zero.1 hm.symm).elim (qInt_ne_zero _ (Nat.cast_ne_zero.2 hi))
    (col.vec_ne_zero μ)

end OneRed

section Vector

variable {hC : (CartanDatum.typeA 1).IsFiniteType} {hN : (CartanDatum.typeA 1).IsNormalized}
  {S : STData (CartanDatum.typeA 1) hC hN [0]}
  (col : Colouring (CartanDatum.typeA 1) hC hN S.q [0]) {k : Type v} [Field k]
  (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k) (D : ℕ) [NeZero D]
  [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)]

/-- Example. On the vector representation of `𝔰𝔩₂` every object has exactly one class. -/
theorem existsUnique_isClass_vector (hD : (D : ℤ) = (CartanDatum.typeA 1).index)
    (X : Cat (CartanDatum.typeA 1) Q D
      (labels (CartanDatum.typeA 1) [0] ![((fun _ => 1 : Fin 1 → ℕ), true)])) :
    ∃! x, IsClass Q D col X x := by
  classical
  let r : Fin 1 → (Fin 1 → ℕ) × Bool := ![((fun _ => 1 : Fin 1 → ℕ), true)]
  let ls := labels (CartanDatum.typeA 1) [0] r
  have hsub : ∀ (ν : Multiset (Fin 1)) (t : StendhalTriple ls ν),
      idem Q ls t = 0 → projectiveVector col r t = 0 ∨ Multiset.card ν ≤ 1 ∧ (t.kappa 0 : ℕ) = 0 :=
    fun ν t _ => by
      by_cases ht : (t.kappa 0 : ℕ) = 0
      · by_cases hc : Multiset.card ν ≤ 1
        · exact Or.inr ⟨hc, ht⟩
        · refine Or.inl ?_
          obtain ⟨m, hm⟩ : ∃ m : ℕ, Multiset.card ν = m + 2 := ⟨Multiset.card ν - 2, by omega⟩
          refine (lowVector_mem_and_eq_zero_below S col fun _ => 1).2 0 (m + 1) _
            (Nat.succ_ne_zero m) ?_ _ (projectiveVector_oneRed_mem col _ t)
          have hrep : ν = Multiset.replicate (m + 2) (0 : Fin 1) :=
            Multiset.eq_replicate.2 ⟨hm, fun a _ => Subsingleton.elim a 0⟩
          have hdual : dualWeight (CartanDatum.typeA 1) [0] (fun _ => 1) (0 : Fin 1) = 1 := by
            decide
          funext j
          obtain rfl : j = 0 := Subsingleton.elim j 0
          rw [hrep, hdual]
          show ((1 : ℕ) : ℤ) - ((Multiset.replicate (m + 2) (0 : Fin 1)).map
              (CartanDatum.typeA 1).simpleRoot).sum 0 +
            (m + 1) • (CartanDatum.typeA 1).cartan 0 0 = _
          rw [Multiset.map_replicate, Multiset.sum_replicate, Pi.smul_apply,
            show (CartanDatum.typeA 1).simpleRoot 0 0 = 2 by decide,
            show (CartanDatum.typeA 1).cartan 0 0 = 2 by decide, nsmul_eq_mul, nsmul_eq_mul]
          push_cast
          ring
      · exact Or.inl (projectiveVector_oneRed_left col _ t ht)
  have hnz : ∀ (ν : Multiset (Fin 1)) (t : StendhalTriple ls ν), idem Q ls t ≠ 0 →
      (t.kappa 0 : ℕ) = 0 ∧ Multiset.card ν ≤ 1 := fun ν t h => by
    refine ⟨by_contra fun hk => h (idem_eq_zero_of_isViolated Q _ ⟨⟨0, ?_⟩, fun m => ?_⟩),
      by_contra fun hc => h (idem_eq_zero_of_two_le Q ls (fun _ => le_refl 1) (by omega) t)⟩
    · exact Nat.pos_of_ne_zero fun h0 => hk (by have := (t.kappa 0).isLt; omega)
    · rw [Subsingleton.elim m 0]
      exact Nat.pos_of_ne_zero hk
  have huniq : ∀ (ν : Multiset (Fin 1)) (s t : StendhalTriple ls ν), Multiset.card ν ≤ 1 →
      (s.kappa 0 : ℕ) = 0 → (t.kappa 0 : ℕ) = 0 → s = t := fun ν s t hc hs ht => by
    refine StendhalTriple.ext ?_ (OrderHom.ext _ _ (funext fun m => Fin.ext ?_))
    · exact Subtype.ext (funext fun a => Subsingleton.elim _ _)
    · rw [Subsingleton.elim m 0, hs, ht]
  have hone : ∀ (ν : Multiset (Fin 1)) (s : StendhalTriple ls ν), Multiset.card ν ≤ 1 →
      (s.kappa 0 : ℕ) = 0 → gram (CartanDatum.typeA 1) Q D ls s s = 1 ∧ idem Q ls s ≠ 0 :=
    fun ν s hc hs => by
      have hg : gram (CartanDatum.typeA 1) Q D ls s s = 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with h | h
        · obtain rfl := Multiset.card_eq_zero.1 h
          exact gram_zero ls s s
        · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 h
          rw [StendhalTriple.eq_oneRight (i := a) (Fin.ext hs), gram_oneRight]
          refine (Fin.sum_univ_eq_sum_range (fun b : ℕ => algebraMap ℤ[T;T⁻¹] QSeries
            (LaurentPolynomial.T
              (-(2 * symmetrizer (CartanDatum.typeA 1) D a * (b : ℤ))))) _).trans ?_
          rw [show ls 0 a = 1 from rfl, Finset.sum_range_one]
          simp
      refine ⟨hg, fun h => ?_⟩
      have := gram_eq_zero (CartanDatum.typeA 1) Q D ls s s (Or.inl h)
      rw [hg] at this
      exact one_ne_zero (α := LaurentSeries ℤ) this
  let a : ∀ ν : Multiset (Fin 1), StendhalTriple ls ν → QSeries := fun ν t => eulerSeries t (X ν)
  have hfin : {ν | ∃ t, a ν t ≠ 0}.Finite := by
    refine ((Set.finite_singleton {0}).insert 0).subset fun ν ⟨t, ht⟩ => ?_
    obtain ⟨-, hc⟩ := hnz ν t fun h => ht (eulerSeries_eq_zero h (X ν))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with h | h
    · exact Or.inl (Multiset.card_eq_zero.1 h)
    · obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 h
      exact Or.inr (show ({b} : Multiset (Fin 1)) = {0} by rw [Subsingleton.elim b 0])
  have hdiag : ∀ (b : ∀ ν : Multiset (Fin 1), StendhalTriple ls ν → QSeries) ν s,
      idem Q ls s ≠ 0 →
        ∑ᶠ t, b ν t * gram (CartanDatum.typeA 1) Q D ls s t = b ν s := fun b ν s hs => by
    rw [finsum_eq_single _ s fun t hts => ?_, (hone ν s (hnz ν s hs).2 (hnz ν s hs).1).1, mul_one]
    rw [gram_eq_zero _ _ _ _ _ _ (Or.inr (by_contra fun h =>
      hts (huniq ν t s (hnz ν s hs).2 (hnz ν t h).1 (hnz ν s hs).1))), mul_zero]
  refine ⟨∑ᶠ ν, ∑ᶠ t, (a ν t ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r),
    (isClass_iff_of_eq_index hD).2 ⟨a, hfin, fun ν s j => ?_, rfl⟩, fun y hy => ?_⟩
  · by_cases hs : idem Q ls s = 0
    · rw [finsum_eq_zero_of_forall_eq_zero fun t => by
        rw [gram_eq_zero _ _ _ _ _ _ (Or.inl hs), mul_zero], ← coeff_eulerSeries,
        eulerSeries_eq_zero hs]
    · rw [hdiag a ν s hs, ← coeff_eulerSeries]
  · obtain ⟨b, -, hb, rfl⟩ := (isClass_iff_of_eq_index hD).1 hy
    refine finsum_congr fun ν => finsum_congr fun t => ?_
    by_cases ht : idem Q ls t = 0
    · rcases hsub ν t ht with h | ⟨hc, hk⟩
      · rw [h]
        exact (TensorProduct.tmul_zero _ _).trans (TensorProduct.tmul_zero _ _).symm
      · exact absurd ht (hone ν t hc hk).2
    · rw [show b ν t = a ν t from qSeries_ext fun j => by
        rw [← hdiag b ν t ht, hb, ← coeff_eulerSeries]]

end Vector

section Trivial

variable {I k : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w : List I} {S : STData C hC hN w} (col : Colouring C hC hN S.q w)
  [Field k] (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [NeZero D]
  [Fact (IsParameterPolynomials C Q)] (μ : I → ℕ) (i : I) (hm : labels C w ![(μ, true)] 0 i = 2)

/-- Property. On `k[y]/(y²)` the multiple `g ⊗ F_i v` of the vector is the class of the module on
which `y` acts by zero exactly when `g` is inverse to the graded dimension of the block. -/
theorem isClass_moduleObject_trivialOne_iff (hD : (D : ℤ) = C.index) (g : QSeries) :
    IsClass Q D col
        (moduleObject C Q D (labels C w ![(μ, true)])
          (trivialOne (form C D) (symmetrizer C D) Q (labels C w ![(μ, true)]) i hm))
        (g ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col ![(μ, true)]
          (StendhalTriple.oneRight (labels C w ![(μ, true)]) i) : Completion col ![(μ, true)]) ↔
      g * gram C Q D (labels C w ![(μ, true)]) (StendhalTriple.oneRight _ i)
        (StendhalTriple.oneRight _ i) = 1 := by
  classical
  let r : Fin 1 → (I → ℕ) × Bool := ![(μ, true)]
  let ls := labels C w r
  let t₀ : StendhalTriple ls ({i} : Multiset I) := StendhalTriple.oneRight ls i
  obtain ⟨f, -, -, hinv, hcl⟩ := isClass_moduleObject_trivialOne col Q D r i hm hD
  constructor
  · intro hcls
    obtain ⟨b, hfin, hb, heq⟩ := (isClass_iff_of_eq_index hD).1 hcls
    -- the block determines the coefficient
    have hbt : b {i} t₀ = f := by
      have h : b {i} t₀ * gram C Q D ls t₀ t₀ = 1 := by
        refine qSeries_ext fun j => ?_
        have h := (hb {i} t₀ j).trans ((eulerCoeff_moduleObject C Q D ls _ t₀ j).trans
          (coeff_pieceSeries_trivialOne Q D r i hm j))
        rw [finsum_eq_single _ t₀ fun t ht => by
          rw [gram_eq_zero C Q _ ls _ t (Or.inr (idem_eq_zero_of_isViolated Q _
            (StendhalTriple.isViolated_of_kappa_ne fun h => ht (StendhalTriple.eq_oneRight h)))),
            mul_zero]] at h
        exact h.trans (Eq.trans (by congr) (HahnSeries.coeff_one (Γ := ℤ) (R := ℤ)).symm)
      calc b {i} t₀ = b {i} t₀ * (f * gram C Q D ls t₀ t₀) := by rw [hinv, mul_one]
        _ = f * (b {i} t₀ * gram C Q D ls t₀ t₀) := by ring
        _ = f := by rw [h, mul_one]
    -- a functional of the weight of the block
    let X := (col.obj μ).obj
    let v₁ : X.V := projectiveVector col r t₀
    have : Module.Free ℤ[T;T⁻¹] X.V := (col.obj μ).property.2
    have hv₁ : v₁ ≠ 0 := by
      show projectiveVector col r t₀ ≠ 0
      rw [projectiveVector_oneRed col μ t₀ rfl]
      show applyF X (List.ofFn fun _ : Fin (Multiset.card ({i} : Multiset I)) => i) (col.vec μ) ≠ 0
      rw [show (List.ofFn fun _ : Fin (Multiset.card ({i} : Multiset I)) => i) = [i] from by
        simp]
      exact F_vec_ne_zero col μ i (by
        have h2 : μ i = 2 := hm
        omega)
    let B := Module.Free.chooseBasis ℤ[T;T⁻¹] X.V
    obtain ⟨m, hc⟩ : ∃ m, B.repr v₁ m ≠ 0 := by
      by_contra h
      push Not at h
      exact hv₁ (B.repr.map_eq_zero_iff.1 (Finsupp.ext h))
    let x₁ : I → ℤ := (fun a => (μ a : ℤ)) - (({i} : Multiset I).map C.simpleRoot).sum
    let ψ : X.V →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] := B.coord m ∘ₗ X.proj x₁
    let Φ : Completion col r →+ QSeries :=
      ((TensorProduct.rid ℤ[T;T⁻¹] QSeries).toLinearMap ∘ₗ
        LinearMap.lTensor QSeries ψ).toAddMonoidHom
    have hΦ : ∀ (a : QSeries) (v : X.V), Φ (a ⊗ₜ[ℤ[T;T⁻¹]] v : Completion col r) =
        algebraMap ℤ[T;T⁻¹] QSeries (ψ v) * a := fun a v => Algebra.smul_def (ψ v) a
    have hψ₀ : ψ v₁ = B.repr v₁ m := by
      show B.coord m (X.proj x₁ v₁) = _
      rw [X.proj_of_mem (projectiveVector_oneRed_mem col μ t₀)]
      rfl
    have hψ : ∀ ν (t : StendhalTriple ls ν), ν ≠ {i} →
        ψ (projectiveVector col r t) = 0 := fun ν t hne => by
      show B.coord m (X.proj x₁ (projectiveVector col r t)) = 0
      rw [X.proj_of_mem_of_ne (projectiveVector_oneRed_mem col μ t) fun h =>
        hne (eq_of_sum_simpleRoot_eq (hC := hC) (sub_right_injective h)), map_zero]
    let F : ∀ ν, StendhalTriple ls ν → Completion col r := fun ν t =>
      b ν t ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t
    have hF : (Function.support fun ν => ∑ᶠ t, F ν t).Finite := hfin.subset fun ν hν => by
      by_contra h
      refine hν (finsum_eq_zero_of_forall_eq_zero fun t => ?_)
      show (b ν t ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r) = 0
      rw [not_not.1 fun ht => h ⟨t, ht⟩]
      exact TensorProduct.zero_tmul _ _
    have hin : ∀ ν, Φ (∑ᶠ t, F ν t) =
        ∑ᶠ t, algebraMap ℤ[T;T⁻¹] QSeries (ψ (projectiveVector col r t)) * b ν t := fun ν =>
      (Φ.map_finsum (Set.toFinite _)).trans (finsum_congr fun t => hΦ _ _)
    have hrest : ∀ ν, ν ≠ {i} → Φ (∑ᶠ t, F ν t) = 0 := fun ν hne =>
      (hin ν).trans (finsum_eq_zero_of_forall_eq_zero fun t => by
        rw [hψ ν t hne, map_zero, zero_mul])
    have hleft : ∀ t : StendhalTriple ls ({i} : Multiset I), t ≠ t₀ →
        algebraMap ℤ[T;T⁻¹] QSeries (ψ (projectiveVector col r t)) * b {i} t = 0 := fun t ht => by
      have hpv : projectiveVector col r t = 0 := projectiveVector_oneRed_left col μ t fun h =>
        ht (StendhalTriple.eq_oneRight (Fin.ext h))
      have h0 : ψ (projectiveVector col r t) = 0 := (congrArg ψ hpv).trans (map_zero ψ)
      rw [h0, map_zero, zero_mul]
    have hval : algebraMap ℤ[T;T⁻¹] QSeries (ψ v₁) * g =
        algebraMap ℤ[T;T⁻¹] QSeries (ψ v₁) * f :=
      ((hΦ g v₁).symm.trans (congrArg Φ heq)).trans ((Φ.map_finsum hF).trans
        ((finsum_eq_single _ _ hrest).trans ((hin {i}).trans
          ((finsum_eq_single _ t₀ hleft).trans (congrArg (_ * ·) hbt)))))
    rw [hψ₀] at hval
    have : IsDomain QSeries := inferInstanceAs (IsDomain (LaurentSeries ℤ))
    have hgf : g = f := mul_left_cancel₀
      (fun h => hc (algebraMap_qSeries_inj (h.trans (map_zero _).symm))) hval
    rw [hgf]
    exact hinv
  · intro hg
    have hgf : g = f := by
      calc g = g * (f * gram C Q D ls t₀ t₀) := by rw [hinv, mul_one]
        _ = f * (g * gram C Q D ls t₀ t₀) := by ring
        _ = f := by rw [hg, mul_one]
    rw [hgf]
    exact hcl

/-- Non-example. The vector of the triple is not the class of the module on which `y` acts by
zero: it is that of the projective module. -/
theorem not_isClass_moduleObject_trivialOne_one (hD : (D : ℤ) = C.index) :
    ¬ IsClass Q D col
        (moduleObject C Q D (labels C w ![(μ, true)])
          (trivialOne (form C D) (symmetrizer C D) Q (labels C w ![(μ, true)]) i hm))
        ((1 : QSeries) ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col ![(μ, true)]
          (StendhalTriple.oneRight (labels C w ![(μ, true)]) i) :
            Completion col ![(μ, true)]) := fun h => by
  rw [isClass_moduleObject_trivialOne_iff col Q D μ i hm hD, one_mul] at h
  have h1 := congrArg (fun f => QSeries.coeff f (2 * symmetrizer C D i)) h
  simp only [coeff_gram_oneRight] at h1
  have h2 : QSeries.coeff (1 : QSeries) (2 * symmetrizer C D i) = 0 := by
    show HahnSeries.coeff (1 : LaurentSeries ℤ) _ = 0
    rw [HahnSeries.coeff_one]
    exact if_neg (mul_pos two_pos (mul_pos (Int.natCast_pos.2 (NeZero.pos D))
      (by exact_mod_cast C.d_pos i))).ne'
  have h3 : 0 < (Finset.univ.filter fun a : Fin (labels C w ![(μ, true)] 0 i) =>
      2 * symmetrizer C D i * (a : ℕ) = 2 * symmetrizer C D i).card :=
    Finset.card_pos.2 ⟨⟨1, by rw [hm]; norm_num⟩, by simp⟩
  omega

end Trivial

end ShortProofs.WebsterClass
