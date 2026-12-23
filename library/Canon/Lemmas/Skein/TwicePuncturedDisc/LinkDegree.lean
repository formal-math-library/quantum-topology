/-
The degree of a link of the thickened twice-punctured disc is bounded by its crossings with two
arcs.
-/
import Canon.Lemmas.Skein.CurveClassProduct
import Canon.Lemmas.Skein.FiniteGeneration.LocalResolution
import Canon.Lemmas.Skein.TwicePuncturedDisc.CurveDegree

/-!
# The degree of a link of the thickened twice-punctured disc

The skein algebra of the twice-punctured disc is the polynomial algebra in the loops `x₁`, `x₂` and
`y`.  A framed link whose projection to the disc meets the arc `α₁` between the left hole and the
outer circle in at most `k` points and the arc `α₂` between the right hole and the outer circle in
at most `l` points is a combination of monomials `x₁ ^ a x₂ ^ b y ^ c` with `a + c ≤ k` and
`b + c ≤ l`: the crossings of the projection, which lie off the two arcs, are resolved one after
the other, and the disjoint simple closed curves which remain meet the arcs in the same points.

## Main results

* `Skein.TwicePuncturedDisc.coreSpan_le_degreeSpan`: the bound.
-/

open Set Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TwicePuncturedDisc

open Fibred

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- A product of elements of bounded degrees. -/
theorem prod_mem_degreeSpan {n : ℕ} {x : Fin n → SkeinAlgebra orientation R A} {k l : Fin n → ℕ}
    (h : ∀ i, x i ∈ degreeSpan R A (k i) (l i)) :
    (List.ofFn x).prod ∈ degreeSpan R A (∑ i, k i) (∑ i, l i) := by
  induction n with
  | zero => simpa using one_mem_degreeSpan 0 0
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact mul_mem_degreeSpan (h 0) (ih fun i => h i.succ)

/-- The number of the disjoint sets which meet a set `B` is at most the number of their points in
`B`. -/
theorem sum_ite_le_of_encard_le {X : Type*} {n : ℕ} {C : Fin n → Set X} {B : Set X}
    (hC : Pairwise (Disjoint on C)) {k : ℕ} (hk : {y | y ∈ B ∧ ∃ i, y ∈ C i}.encard ≤ k)
    [∀ i, Decidable (C i ∩ B).Nonempty] :
    (∑ i, if (C i ∩ B).Nonempty then 1 else 0) ≤ k := by
  classical
  rw [Finset.sum_boole, Nat.cast_id]
  have h : ∀ i : {i // (C i ∩ B).Nonempty}, ∃ y, y ∈ C i.1 ∧ y ∈ B := fun i => i.2
  choose f hf using h
  have hinj : Injective f := fun i j hij => by
    by_contra hne
    exact Set.disjoint_left.1 (hC fun h => hne (Subtype.ext h)) (hf i).1 (hij ▸ (hf j).1)
  have h1 := (encard_le_encard (s := range f) (t := {y | y ∈ B ∧ ∃ i, y ∈ C i}) (by
    rintro _ ⟨i, rfl⟩
    exact ⟨(hf i).2, i.1, (hf i).1⟩)).trans hk
  rw [← image_univ, hinj.injOn.encard_image, encard_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_subtype] at h1
  exact_mod_cast h1

/-- **Disjoint simple closed curves.** -/
theorem curveClass_iUnion_mem_degreeSpan {n : ℕ} {γ : Fin n → ℝ → Opens.interior twicePuncturedDisc}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (γ i)) (hγp : ∀ i, Periodic (γ i) 1)
    (himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ i) t ≠ 0)
    (hinj : ∀ i j t t', γ i t = γ j t' → i = j ∧ ∃ k : ℤ, t' = t + k) {k l : ℕ}
    (hk : {y : Opens.interior twicePuncturedDisc | (y : EuclideanSpace ℝ (Fin 2)) ∈ standardArc 1 ∧
      ∃ i, y ∈ range (γ i)}.encard ≤ k)
    (hl : {y : Opens.interior twicePuncturedDisc | (y : EuclideanSpace ℝ (Fin 2)) ∈ standardArc 2 ∧
      ∃ i, y ∈ range (γ i)}.encard ≤ l) :
    curveClass orientation R A (⋃ i, range (γ i)) ∈ degreeSpan R A k l := by
  classical
  have hd : Pairwise (Disjoint on fun i => range (γ i)) := fun i j hij => by
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨t', h⟩
    exact hij (hinj j i t' t h).1.symm
  rw [curveClass_iUnion_range orientation R A hγ hγp himm hinj
    fun _ _ => BoundarylessManifold.isInteriorPoint]
  refine degreeSpan_mono (sum_ite_le_of_encard_le hd hk) (sum_ite_le_of_encard_le hd hl)
    (prod_mem_degreeSpan R A fun i => ?_)
  refine curveClass_mem_degreeSpan R A (hγ i) (hγp i) (himm i) (fun t t' h => (hinj i i t t' h).2)
    (fun ⟨t, ht⟩ => ?_) fun ⟨t, ht⟩ => ?_
  · rw [if_pos ⟨γ i t, mem_range_self t, ht⟩]
  · rw [if_pos ⟨γ i t, mem_range_self t, ht⟩]

/-- **Links without crossings.**  The framed links whose cores project to disjoint simple closed
curves which meet the arc `α₁` in at most `k` points and the arc `α₂` in at most `l` points. -/
theorem coreSpan_le_degreeSpan_of_crossingSet_eq_empty {n : ℕ}
    {c : Fin n → ℝ → Opens.interior twicePuncturedDisc × ℝ}
    (hc : IsCoreSystem ((𝓡 2).prod 𝓘(ℝ, ℝ)) c)
    (hreg : IsRegularOver (thickenedOrientation orientation) Prod.fst c univ)
    (h0 : crossingSet Prod.fst c = ∅) {k l : ℕ}
    (hk : {y : Opens.interior twicePuncturedDisc | (y : EuclideanSpace ℝ (Fin 2)) ∈ standardArc 1 ∧
      ∃ i s, (c i s).1 = y}.encard ≤ k)
    (hl : {y : Opens.interior twicePuncturedDisc | (y : EuclideanSpace ℝ (Fin 2)) ∈ standardArc 2 ∧
      ∃ i s, (c i s).1 = y}.encard ≤ l) :
    coreSpan (thickenedOrientation orientation) R A c ≤ degreeSpan R A k l := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hE3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by
    rw [Module.finrank_prod, hE, Module.finrank_self]
  obtain ⟨hlev, heq⟩ := coreSpan_eq_coreSpan_level (isFibred_fst hE orientation) R A hc hreg h0
  obtain ⟨γ, hγc⟩ : ∃ γ : Fin n → ℝ → Opens.interior twicePuncturedDisc,
      γ = fun i t => (c i t).1 := ⟨_, rfl⟩
  have hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (γ i) := fun i => hγc ▸ contMDiff_fst.comp (hc.1 i)
  have hγp : ∀ i, Periodic (γ i) 1 := fun i t => hγc ▸ congrArg Prod.fst (hc.2.1 i t)
  have hinj : ∀ i j t t', γ i t = γ j t' → i = j ∧ ∃ k : ℤ, t' = t + k := fun i j t t' h =>
    hlev.2.2.2.1 i j t t' (Prod.ext (by rwa [hγc] at h) rfl)
  have himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ i) t ≠ 0 := fun i t h => by
    have h1 : Injective (mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun t => (γ i t, (0 : ℝ))) t) :=
      hγc ▸ hlev.2.2.1 i t
    rw [mfderiv_prodMk ((hγ i).mdifferentiableAt (by simp)) mdifferentiableAt_const, h,
      mfderiv_const] at h1
    have h2 : (1 : ℝ) = 0 := h1 (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) rfl
    exact one_ne_zero h2
  have hb : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun i => verticalBand (γ i) (fun _ => 0) 1 :=
    isBandFamily_verticalBand_const (m := fun _ => 0) (r := fun _ => 1) (fun _ => one_pos) hγ hγp
      himm (fun i t t' h => (hinj i i t t' h).2)
      (fun i j hij ⟨t, t', h⟩ => absurd (hinj i j t t' h).1 hij)
      fun _ _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨L, hL⟩ : ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ),
      (L : Set (Opens.interior twicePuncturedDisc × ℝ)) =
        bandSet fun i => verticalBand (γ i) (fun _ => 0) 1 := ⟨⟨_, n, _, hb, rfl⟩, rfl⟩
  rw [heq, coreSpan_eq_span_singleton (thickenedOrientation orientation) hE3 R A hb
    (fun i s => by simp [verticalBand, hγc]) hL, Submodule.span_singleton_le_iff_mem,
    ← curveClass_eq_mk_of_coe_eq orientation R A (C := ⋃ i, range (γ i)) (by
      rw [hL, bandSet_verticalBand_const_const γ 0 one_pos, zero_sub, zero_add])]
  refine curveClass_iUnion_mem_degreeSpan R A hγ hγp himm hinj ?_ ?_
  · simpa only [hγc, mem_range] using hk
  · simpa only [hγc, mem_range] using hl

/-- **The degree of a link from its crossings with the two arcs.**  Let the shadows of a core
system of the thickened twice-punctured disc be regular, with crossings off the arcs `α₁` and
`α₂`.  If they meet `α₁` in at most `k` points and `α₂` in at most `l` points, every framed link
with these cores is a combination of monomials `x₁ ^ a x₂ ^ b y ^ c` with `a + c ≤ k` and
`b + c ≤ l`. -/
theorem coreSpan_le_degreeSpan {n : ℕ} {c : Fin n → ℝ → Opens.interior twicePuncturedDisc × ℝ}
    (hc : IsCoreSystem ((𝓡 2).prod 𝓘(ℝ, ℝ)) c)
    (hreg : IsRegularOver (thickenedOrientation orientation) Prod.fst c univ)
    (hoff : ∀ y ∈ crossingSet Prod.fst c, (y : EuclideanSpace ℝ (Fin 2)) ∉ standardArc 1 ∧
      (y : EuclideanSpace ℝ (Fin 2)) ∉ standardArc 2) {k l : ℕ}
    (hk : {y : Opens.interior twicePuncturedDisc | (y : EuclideanSpace ℝ (Fin 2)) ∈ standardArc 1 ∧
      ∃ i s, (c i s).1 = y}.encard ≤ k)
    (hl : {y : Opens.interior twicePuncturedDisc | (y : EuclideanSpace ℝ (Fin 2)) ∈ standardArc 2 ∧
      ∃ i s, (c i s).1 = y}.encard ≤ l) :
    coreSpan (thickenedOrientation orientation) R A c ≤ degreeSpan R A k l := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hE3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by
    rw [Module.finrank_prod, hE, Module.finrank_self]
  have hclosed : IsClosed (standardArc 1 ∪ standardArc 2) := by
    have hD : IsClosed twicePuncturedDisc :=
      (isClosed_le continuous_norm continuous_const).inter
        ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
          (isClosed_le continuous_const (continuous_id.dist continuous_const)))
    have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 0 :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 1 :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact (hD.inter ((isClosed_eq h1 continuous_const).inter
      (isClosed_le h0 continuous_const))).union (hD.inter
        ((isClosed_eq h1 continuous_const).inter (isClosed_le continuous_const h0)))
  refine coreSpan_le_of_forall_crossingSet_eq_empty (isFibred_fst hE orientation) hE3 R A
    (G := Subtype.val ⁻¹' (standardArc 1 ∪ standardArc 2))
    (hclosed.preimage continuous_subtype_val) _ hc hreg
    (Set.disjoint_left.2 fun y hy h => h.elim (hoff y hy).1 (hoff y hy).2)
    fun n' c' hc' hreg' h0 ⟨W, hW, hGW, hpts⟩ => ?_
  have hpt : ∀ y : Opens.interior twicePuncturedDisc, (y : EuclideanSpace ℝ (Fin 2)) ∈
      standardArc 1 ∪ standardArc 2 → ((∃ i s, (c' i s).1 = y) ↔ ∃ i s, (c i s).1 = y) := by
    intro y hy
    constructor
    · rintro ⟨i, s, rfl⟩
      obtain ⟨j, t, h⟩ := (hpts _ (hGW hy)).1 ⟨i, s, rfl⟩
      exact ⟨j, t, by rw [h]⟩
    · rintro ⟨i, s, rfl⟩
      obtain ⟨j, t, h⟩ := (hpts _ (hGW hy)).2 ⟨i, s, rfl⟩
      exact ⟨j, t, by rw [h]⟩
  refine coreSpan_le_degreeSpan_of_crossingSet_eq_empty R A hc' hreg' h0 ?_ ?_
  · refine (encard_le_encard fun y hy => ?_).trans hk
    exact ⟨hy.1, (hpt y (Or.inl hy.1)).1 hy.2⟩
  · refine (encard_le_encard fun y hy => ?_).trans hl
    exact ⟨hy.1, (hpt y (Or.inr hy.1)).1 hy.2⟩

end Skein.TwicePuncturedDisc
