import Canon.Other.Proofs.FiniteType.ConnectSumAt
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.LinkRenormalized
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Ring.GeomSum

/-!
# Rational series of diagrams on circles

Connected sums of rational combinations of diagrams are rational, and so are the quotients by a
rational series that starts with the empty circle and the roots of such a series.

## Main results

* `Canon.FiniteType.UnframedCircleSeries.mem_span_of_connectSumAt`: quotients.
* `Canon.FiniteType.UnframedCircleSeries.mem_span_of_pow`: roots.
-/

noncomputable section

namespace Canon.FiniteType

attribute [local instance 2000] instBEqOfDecidableEq

variable {R : Type*} [CommRing R] [Algebra ℚ R] {X : Skeleton} {i j n : ℕ}

namespace ChordSpace

/-- The connected sum of rational combinations of diagrams is one. -/
theorem connectSumAt_mem_span (c : X.Component) (hn : i + j = n) {x : ChordSpace R X i}
    (hx : x ∈ Submodule.span ℚ (Set.range (ofDiagram R))) {y : ChordSpace R Skeleton.circle j}
    (hy : y ∈ Submodule.span ℚ (Set.range (ofDiagram R))) :
    connectSumAt c hn x y ∈ Submodule.span ℚ (Set.range (ofDiagram R)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D, rfl⟩ := hx
      obtain ⟨E, rfl⟩ := hy
      obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
      obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective E
      rw [← ofFramed_ofDiagram, ← ofFramed_ofDiagram, connectSumAt_ofFramed,
        FramedChordSpace.connectSumAt_mk]
      let u : ChordWord X (Fin i ⊕ Fin j) :=
        ⟨ChordWord.spliceWord c w.word (v.word (.inl 0)), fun a => by
          rcases a with a | a
          · rw [ChordWord.count_spliceWord_inl, w.count_eq_two]
          · rw [ChordWord.count_spliceWord_inr]
            simpa [Fintype.sum_sum_type] using v.count_eq_two a⟩
      rw [show ChordWord.spliceWord c w.word (v.word (.inl 0)) = u.word from rfl,
        ChordWord.classOf_word u (by simpa using hn), ofFramed_ofDiagram]
      exact Submodule.subset_span ⟨_, rfl⟩
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | smul q u _ hu => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ q hu
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, LinearMap.add_apply]; exact add_mem hu hv
  | smul q u _ hu =>
    rw [LinearMap.map_smul_of_tower, LinearMap.smul_apply]
    exact Submodule.smul_mem _ q hu

theorem circleOne_mem_span :
    (circleOne : ChordSpace R Skeleton.circle 0) ∈ Submodule.span ℚ (Set.range (ofDiagram R)) :=
  Submodule.subset_span ⟨(ChordDiagram.empty _).closeUp, by
    rw [circleOne, FramedChordSpace.circleOne, FramedChordSpace.one,
      FramedChordSpace.closeUpEquiv_ofDiagram, ofFramed_ofDiagram]⟩

end ChordSpace

namespace UnframedCircleSeries

open ChordSpace (ofDiagram)

/-- A product is rational in an order if the factors are up to it. -/
theorem component_mul_mem_span {x y : UnframedCircleSeries R} {m : ℕ}
    (hx : ∀ l ≤ m, component R l x ∈ Submodule.span ℚ (Set.range (ofDiagram R)))
    (hy : ∀ l ≤ m, component R l y ∈ Submodule.span ℚ (Set.range (ofDiagram R))) :
    component R m (x * y) ∈ Submodule.span ℚ (Set.range (ofDiagram R)) := by
  rw [component_mul']
  refine sum_mem fun p _ => ?_
  have := Finset.mem_antidiagonal.1 p.2
  exact ChordSpace.connectSumAt_mem_span _ _ (hx _ (by omega)) (hy _ (by omega))

theorem component_one_mem_span (m : ℕ) :
    component R m (1 : UnframedCircleSeries R) ∈ Submodule.span ℚ (Set.range (ofDiagram R)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [component, LinearMap.comp_apply, GradedCompletion.component_one, if_pos rfl]
    exact (DirectSum.component.lof_self R (M := ChordSpace R Skeleton.circle) 0 _).symm ▸
      ChordSpace.circleOne_mem_span
  · rw [component, LinearMap.comp_apply, GradedCompletion.component_one, if_neg hm, map_zero]
    exact zero_mem _

/-- A power is rational in an order if the series is up to it. -/
theorem component_pow_mem_span {z : UnframedCircleSeries R} {m : ℕ}
    (hz : ∀ l ≤ m, component R l z ∈ Submodule.span ℚ (Set.range (ofDiagram R))) :
    ∀ k : ℕ, ∀ l ≤ m, component R l (z ^ k) ∈ Submodule.span ℚ (Set.range (ofDiagram R))
  | 0, l, _ => by
    rw [pow_zero]
    exact component_one_mem_span l
  | k + 1, l, hl => by
    rw [pow_succ]
    exact component_mul_mem_span (fun l' h => component_pow_mem_span hz k l' (h.trans hl))
      fun l' h => hz l' (h.trans hl)

/-- The action of a rational series keeps rational series rational. -/
theorem connectSumAt_mem_span (c : X.Component) {z : UnframedCircleSeries R}
    (hz : ∀ l, component R l z ∈ Submodule.span ℚ (Set.range (ofDiagram R)))
    {Y : ∀ m, ChordSpace R X m}
    (hY : ∀ m, Y m ∈ Submodule.span ℚ (Set.range (ofDiagram R))) (m : ℕ) :
    connectSumAt c z Y m ∈ Submodule.span ℚ (Set.range (ofDiagram R)) :=
  sum_mem fun _ _ => ChordSpace.connectSumAt_mem_span _ _ (hY _) (hz _)

/-- A series is rational if its connected sum with a rational series that starts with the empty
circle is rational. -/
theorem mem_span_of_connectSumAt (c : X.Component) {z : UnframedCircleSeries R}
    (hz₀ : component R 0 z = ChordSpace.circleOne)
    (hz : ∀ l, component R l z ∈ Submodule.span ℚ (Set.range (ofDiagram R)))
    {Y : ∀ m, ChordSpace R X m}
    (h : ∀ m, connectSumAt c z Y m ∈ Submodule.span ℚ (Set.range (ofDiagram R))) (m : ℕ) :
    Y m ∈ Submodule.span ℚ (Set.range (ofDiagram R)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hm := h m
    rw [connectSumAt_eq_add c hz₀] at hm
    exact (Submodule.add_mem_iff_left _ (sum_mem fun p hp =>
      ChordSpace.connectSumAt_mem_span _ _ (ih _ (Finset.mem_filter.1 hp).2) (hz _))).1 hm

/-- A root of a rational series that starts with the empty circle is rational. -/
theorem mem_span_of_pow {z : UnframedCircleSeries R} {k : ℕ} (hk : k ≠ 0)
    (hz₀ : component R 0 z = ChordSpace.circleOne)
    (h : ∀ l, component R l (z ^ k) ∈ Submodule.span ℚ (Set.range (ofDiagram R))) (m : ℕ) :
    component R m z ∈ Submodule.span ℚ (Set.range (ofDiagram R)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · rw [hz₀]
      exact ChordSpace.circleOne_mem_span
    set S := ∑ i ∈ Finset.range k, z ^ i
    have h1 : component R 0 (1 : UnframedCircleSeries R) = ChordSpace.circleOne := by
      simpa using component_zero_pow hz₀ 0
    have h1m : component R m (1 : UnframedCircleSeries R) = 0 := by
      rw [component, LinearMap.comp_apply, GradedCompletion.component_one, if_neg hm, map_zero]
    have hS₀ : component R 0 S = k • ChordSpace.circleOne := by
      simp [S, map_sum, component_zero_pow hz₀]
    have hd : ∀ l < m, component R l (z - 1) ∈ Submodule.span ℚ (Set.range (ofDiagram R)) :=
      fun l hl => by
        rw [map_sub]
        exact sub_mem (ih l hl) (component_one_mem_span l)
    have hS : ∀ l < m, component R l S ∈ Submodule.span ℚ (Set.range (ofDiagram R)) :=
      fun l hl => by
        rw [map_sum]
        exact sum_mem fun i _ =>
          component_pow_mem_span (fun l' h' => ih l' (lt_of_le_of_lt h' hl)) i l le_rfl
    have key : component R m ((z - 1) * S) ∈ Submodule.span ℚ (Set.range (ofDiagram R)) := by
      rw [mul_geom_sum, map_sub, h1m, sub_zero]
      exact h m
    let p₀ : {p // p ∈ Finset.antidiagonal m} := ⟨(m, 0), by simp⟩
    rw [component_mul', ← Finset.add_sum_erase _ _ (Finset.mem_attach _ p₀)] at key
    have hrest := (Submodule.add_mem_iff_left _ (sum_mem fun p hp => ?_)).1 key
    swap
    · obtain ⟨⟨a, b⟩, hab⟩ := p
      have hsum : a + b = m := Finset.mem_antidiagonal.1 hab
      have hne : a ≠ m := fun e => (Finset.mem_erase.1 hp).1
        (Subtype.ext (Prod.ext e (show b = 0 by omega)))
      by_cases ha : a = 0
      · subst ha
        simp [map_sub, hz₀, h1]
      · exact ChordSpace.connectSumAt_mem_span _ _ (hd a (by omega)) (hS b (by omega))
    rw [hS₀, map_nsmul, map_sub, h1m, sub_zero, ChordSpace.connectSumAt_circleOne,
      ← Nat.cast_smul_eq_nsmul ℚ] at hrest
    have := Submodule.smul_mem _ ((k : ℚ)⁻¹) hrest
    rwa [inv_smul_smul₀ (by exact_mod_cast hk)] at this

end UnframedCircleSeries

end Canon.FiniteType
