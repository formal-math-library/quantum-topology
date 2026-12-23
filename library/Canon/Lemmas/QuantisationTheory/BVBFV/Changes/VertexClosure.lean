/-
Sums, multiples and composites of operators that raise the order with the vertices.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.VertexComposition
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualImage

/-!
# Operators that raise the order with the vertices are closed under composition

The identity, the sums, the real multiples and the composites of operators that raise the order
with the vertices raise it too, and their images of Laurent series are linear in the operator.

## Main results

* `QuantisationTheory.BVBFV.isVertexRaising_id`, `QuantisationTheory.BVBFV.IsVertexRaising.add`,
  `QuantisationTheory.BVBFV.IsVertexRaising.smul`, `QuantisationTheory.BVBFV.IsVertexRaising.sum`
* `QuantisationTheory.BVBFV.IsVertexRaising.comp`: composites.
* `QuantisationTheory.BVBFV.isFormalImage_operator_sum`: the image of a combination of operators.
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Image

variable {W : GradedSpace.{0}}

/-- A functional is its image under the identity. -/
theorem isFormalImage_operator_id (F : List W.Point → LaurentSeries ℂ) :
    IsFormalImage (fun f => f) F F := fun l e => by
  have hval : ∀ p : ℤ × ℕ, (PowerSeries.coeff p.2 (orderPart F p.1 l)).coeff e =
      if p = (e, 0) then (F l).coeff e else 0 := by
    rintro ⟨a, j⟩
    simp only [orderPart, coeff_coeff_constantCoefficient, Prod.mk.injEq]
    by_cases hj : j = 0 <;> by_cases ha : a = e <;> simp_all [eq_comm]
  refine ⟨(Set.finite_singleton (e, 0)).subset fun p hp => ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, hval] at hp
    exact (ite_ne_right_iff.1 hp).1
  · rw [finsum_eq_single _ (e, 0) fun p hp => by rw [hval, if_neg hp], hval, if_pos rfl]

/-- **The image of a combination of operators** is that combination of the images. -/
theorem isFormalImage_operator_sum {β : Type*} {s : Finset β}
    {T : β → (List W.Point → StateRing) → List W.Point → StateRing}
    {F : List W.Point → LaurentSeries ℂ} {F' : β → List W.Point → LaurentSeries ℂ}
    (h : ∀ b ∈ s, IsFormalImage (T b) F (F' b)) (r : ℝ) :
    IsFormalImage (fun f => r • ∑ b ∈ s, T b f) F
      ((HahnSeries.C (r : ℂ) : LaurentSeries ℂ) • ∑ b ∈ s, F' b) := fun l e => by
  classical
  set Q := s.attach.biUnion fun b => (h b.1 b.2 l e).1.toFinset with hQ
  have hval : ∀ p : ℤ × ℕ,
      (PowerSeries.coeff p.2 ((r • ∑ b ∈ s, T b (orderPart F p.1)) l)).coeff e =
        (r : ℂ) * ∑ b ∈ s, (PowerSeries.coeff p.2 (T b (orderPart F p.1) l)).coeff e :=
    fun p => by
      simp [Finset.sum_apply, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul,
        Complex.real_smul]
  have hzero : ∀ b ∈ s, ∀ p ∉ Q,
      (PowerSeries.coeff p.2 (T b (orderPart F p.1) l)).coeff e = 0 := fun b hb p hp => by
    by_contra hne
    exact hp (Finset.mem_biUnion.2
      ⟨⟨b, hb⟩, Finset.mem_attach _ _, (h b hb l e).1.mem_toFinset.2 hne⟩)
  refine ⟨Q.finite_toSet.subset fun p hp => ?_, ?_⟩
  · by_contra hn
    simp only [Set.mem_ofPred_eq, hval] at hp
    exact hp (by rw [Finset.sum_eq_zero fun b hb => hzero b hb p hn, mul_zero])
  · rw [coeff_const_smul, finsum_congr hval, ← mul_finsum' _ _ ?fin,
      finsum_sum_comm _ _ fun b hb => (h b hb l e).1, Finset.sum_apply, HahnSeries.coeff_sum,
      Finset.sum_congr rfl fun b hb => (h b hb l e).2]
    case fin =>
      refine Q.finite_toSet.subset fun p hp => ?_
      by_contra hn
      exact hp (Finset.sum_eq_zero fun b hb => hzero b hb p hn)

end Image

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {G : GaugeData n M N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- The identity raises the order with the vertices by nothing. -/
theorem isVertexRaising_id :
    IsVertexRaising 0
      (fun f => f : (List (G.variables ι).Point → StateRing) →
        List (G.variables ι).Point → StateRing) where
  mem _ hf := hf
  combinations K l := ⟨[(1, l)], fun f _ j _ => by simp [listKernelValue]⟩
  range j l := ⟨0, fun F _ a e hne => by
    simp only [orderPart, coeff_coeff_constantCoefficient] at hne
    rw [(ite_ne_right_iff.1 hne).1.2, sub_self, abs_zero]⟩
  raise F _ c hc a j l e hne := by
    simp only [orderPart, coeff_coeff_constantCoefficient] at hne
    obtain ⟨⟨rfl, rfl⟩, hne⟩ := ite_ne_right_iff.1 hne
    by_contra hlt
    exact hne (by simpa using hc l e (by omega))

namespace IsVertexRaising

variable {r s : ℤ}
  {T S : (List (G.variables ι).Point → StateRing) → List (G.variables ι).Point → StateRing}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- A sum raises the order if both terms do. -/
theorem add (hT : IsVertexRaising r T) (hS : IsVertexRaising r S) :
    IsVertexRaising r fun f => T f + S f where
  mem f hf := (hT.mem f hf).add (hS.mem f hf)
  combinations K l := by
    obtain ⟨p, hp⟩ := hT.combinations K l
    obtain ⟨q, hq⟩ := hS.combinations K l
    refine ⟨p ++ q, fun f hf j hj => ?_⟩
    rw [Pi.add_apply, map_add, hp f hf j hj, hq f hf j hj, ← map_add]
    simp [listKernelValue]
  range j l := by
    obtain ⟨R, hR⟩ := hT.range j l
    obtain ⟨R', hR'⟩ := hS.range j l
    refine ⟨max R R', fun F hF a e hne => ?_⟩
    simp only [Pi.add_apply, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hne
    by_cases h : (PowerSeries.coeff j (T (orderPart F a) l)).coeff e = 0
    · rw [h, zero_add] at hne
      exact (hR' F hF a e hne).trans (le_max_right _ _)
    · exact (hR F hF a e h).trans (le_max_left _ _)
  raise F hF c hc a j l e hne := by
    simp only [Pi.add_apply, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hne
    by_cases h : (PowerSeries.coeff j (T (orderPart F a) l)).coeff e = 0
    · rw [h, zero_add] at hne
      exact hS.raise F hF c hc a j l e hne
    · exact hT.raise F hF c hc a j l e h

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- So do the real multiples. -/
theorem smul (hT : IsVertexRaising r T) (u : ℝ) : IsVertexRaising r fun f => u • T f where
  mem f hf := by
    have h := (hT.mem f hf).smul (algebraMap ℝ StateRing u)
    rwa [algebraMap_smul] at h
  combinations K l := by
    obtain ⟨p, hp⟩ := hT.combinations K l
    refine ⟨p.map fun c => (u • c.1, c.2), fun f hf j hj => ?_⟩
    rw [Pi.smul_apply, PowerSeries.coeff_smul, hp f hf j hj, ← PowerSeries.coeff_smul]
    simp [listKernelValue, List.smul_sum, List.map_map, Function.comp_def]
  range j l := (hT.range j l).imp fun R hR F hF a e hne => hR F hF a e fun h => by
    simp [h] at hne
  raise F hF c hc a j l e hne := hT.raise F hF c hc a j l e fun h => by
    simp [h] at hne

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- So do the finite sums. -/
theorem sum {β : Type*} {A : Finset β}
    {U : β → (List (G.variables ι).Point → StateRing) → List (G.variables ι).Point → StateRing}
    (h : ∀ b ∈ A, IsVertexRaising r (U b)) : IsVertexRaising r fun f => ∑ b ∈ A, U b f := by
  induction A using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun f hf => by simpa using hf.smul 0,
      fun K l => ⟨[], fun f _ j _ => by simp [listKernelValue]⟩,
      fun j l => ⟨0, fun F _ a e hne => by simp at hne⟩,
      fun F _ c _ a j l e hne => by simp at hne⟩
  | cons b A hb ih =>
    simp only [Finset.sum_cons]
    exact (h b (Finset.mem_cons_self b A)).add (ih fun x hx => h x (Finset.mem_cons_of_mem hx))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space N] [CompactSpace N] in
/-- **A composite raises the order by the sum.** -/
theorem comp (hT : IsVertexRaising r T) (hS : IsVertexRaising s S) :
    IsVertexRaising (r + s) fun f => T (S f) := by
  classical
  choose q hq using hT.combinations
  choose p hp using hS.combinations
  choose RT hRT using hT.range
  choose RS hRS using hS.range
  -- a contribution comes from a part of one vertex number and order
  have hpart : ∀ F ∈ boundedSymmetricFunctionals n N ι G.Res G.aPart G.deg, ∀ c,
      HasOrderAtLeast listWeight c F → ∀ (a : ℤ) (K : ℕ) (l : List (G.variables ι).Point) (e : ℤ),
      (PowerSeries.coeff K (T (S (orderPart F a)) l)).coeff e ≠ 0 →
        c + K + (r + s) ≤ 2 * e + listWeight l ∧ ∃ j ∈ Finset.range (K + 1),
          ∃ k ∈ Finset.range (K + 1), ∃ x ∈ q j l,
            |e - a| ≤ |RT j l| + |RS k x.2| := by
    intro F hF c hc a K l e hne
    have hg := hS.mem _ (isSymmetricFunctional_orderPart hF.1.1 hF.2 a)
    obtain ⟨B, hB⟩ := hT.coeff_eq_sum_antidiagonal hg K l
    rw [hB B subset_rfl] at hne
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hne
    obtain ⟨y, hy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨b, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨j, k⟩ := y
    have hjk : j + k = K := Finset.HasAntidiagonal.mem_antidiagonal.1 hy
    set H : List (G.variables ι).Point → LaurentSeries ℂ := fun m =>
      HahnSeries.single b ((PowerSeries.coeff k (S (orderPart F a) m)).coeff b)
    have hH : HasOrderAtLeast listWeight (c + k + s) H := hasOrderAtLeast_singleOrder fun m e' hm =>
      hS.raise F hF c hc a k m e' hm
    have hHmem : H ∈ boundedSymmetricFunctionals n N ι G.Res G.aPart G.deg :=
      ⟨⟨(singleOrder_mem hg k b).1, _, hH⟩, (singleOrder_mem hg k b).2⟩
    rw [← orderPart_monomialPart] at hne
    have hraise := hT.raise H hHmem _ hH b j l e hne
    have hrange := hRT j l H hHmem b e hne
    obtain ⟨x, hx, hxne⟩ : ∃ x ∈ q j l,
        (PowerSeries.coeff k (S (orderPart F a) x.2)).coeff b ≠ 0 := by
      by_contra h
      simp only [not_exists, not_and, not_not] at h
      refine hne ?_
      rw [orderPart_monomialPart, hq j l _ (isSymmetricFunctional_monomialPart hg k b) j le_rfl,
        listKernelValue_congr (g := fun _ => 0) fun x hx => by
          simp [monomialPart, h x hx, constantCoefficient, hbarMonomial]]
      simp [listKernelValue]
    refine ⟨by omega, j, Finset.mem_range.2 (by omega), k, Finset.mem_range.2 (by omega), x, hx, ?_⟩
    have hab := hRS k x.2 F hF a b hxne
    calc |e - a| = |(e - b) + (b - a)| := by ring_nf
      _ ≤ |e - b| + |b - a| := abs_add_le _ _
      _ ≤ |RT j l| + |RS k x.2| :=
          add_le_add (hrange.trans (le_abs_self _)) (hab.trans (le_abs_self _))
  refine ⟨fun f hf => hT.mem _ (hS.mem f hf), fun K l => ?_, fun K l => ?_,
    fun F hF c hc a K l e hne => (hpart F hF c hc a K l e hne).1⟩
  · refine ⟨(q K l).flatMap fun x => (p K x.2).map fun y => (x.1 * y.1, y.2),
      fun f hf j hj => ?_⟩
    rw [hq K l _ (hS.mem f hf) j hj]
    refine (AgreeUpTo.list_sum (q K l) (fun x _ => (hp K x.2 f hf).mul_left x.1) j hj).trans ?_
    rw [listKernelValue_flatMap]
    simp only [listKernelValue, List.map_map, Function.comp_def, ← List.sum_map_mul_left,
      mul_assoc]
  · let A : Finset ℤ := (Finset.range (K + 1)).biUnion fun j => (Finset.range (K + 1)).biUnion
      fun k => (q j l).toFinset.image fun x => |RT j l| + |RS k x.2|
    refine ⟨∑ y ∈ A, |y|, fun F hF a e hne => ?_⟩
    obtain ⟨c, hc⟩ := hF.1.2
    obtain ⟨-, j, hj, k, hk, x, hx, hle⟩ := hpart F hF c hc a K l e hne
    have hmem : |RT j l| + |RS k x.2| ∈ A := Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_biUnion.2
      ⟨k, hk, Finset.mem_image.2 ⟨x, List.mem_toFinset.2 hx, rfl⟩⟩⟩
    exact hle.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun y : ℤ => |y|) (fun y _ => abs_nonneg y) hmem))

end IsVertexRaising

end QuantisationTheory.BVBFV
