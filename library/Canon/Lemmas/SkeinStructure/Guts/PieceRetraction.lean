/-
A manifold cut along slabs of discs retracts onto each of the pieces.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.LocallyFinite

/-!
# Retractions onto the pieces of a cut along discs

Cut a space along finitely many closed slabs of discs and let `A` be a closed path-connected part
of the cut with closed rest. The half of a slab next to `A` shrinks onto a point of its end in `A`
and runs from there to a base point, and everything else goes to the base point. So loops of `A`
that die in the space die in `A`.

## Main results

* `SkeinStructure.Guts.exists_retraction_piece`
* `SkeinStructure.Guts.homotopic_refl_piece`
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {m : ℕ} {s : Fin m → closedBall (0 : ℂ) 1 × ℝ → X}
  {A : Set X}

/-- A map of half a slab into `A` that is the identity on the outer end if that lies in `A`, the
base point if not, and the base point on the middle. -/
private theorem exists_halfSlab {e : closedBall (0 : ℂ) 1 → X} (he : Continuous e)
    (hA : IsPathConnected A) {a₀ : X} (ha₀ : a₀ ∈ A) (hend : (∀ z, e z ∈ A) ∨ ∀ z, e z ∉ A) :
    ∃ R : C(closedBall (0 : ℂ) 1 × ℝ, X), (∀ q, R q ∈ A) ∧
      (∀ z, e z ∈ A → R (z, 1) = e z) ∧ (∀ z, e z ∉ A → R (z, 1) = a₀) ∧
      ∀ z, R (z, 0) = a₀ := by
  rcases hend with hend | hend
  swap
  · exact ⟨ContinuousMap.const _ a₀, fun q => ha₀, fun z hz => absurd hz (hend z), fun z _ => rfl,
      fun z => rfl⟩
  let o : closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
  obtain ⟨γ, hγ⟩ := hA.joinedIn a₀ ha₀ (e o) (hend o)
  let shrink : closedBall (0 : ℂ) 1 × ℝ → closedBall (0 : ℂ) 1 := fun q =>
    ⟨(max 0 (min 1 (2 * q.2 - 1)) : ℝ) • (q.1 : ℂ), mem_closedBall_zero_iff.2 (by
      rw [norm_smul, Real.norm_of_nonneg (le_max_left _ _)]
      exact mul_le_one₀ (max_le zero_le_one (min_le_left _ _)) (norm_nonneg _)
        (mem_closedBall_zero_iff.1 q.1.2))⟩
  have hshrink : Continuous shrink := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  refine ⟨⟨fun q => if q.2 ≤ 1 / 2 then γ.extend (2 * q.2) else e (shrink q),
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_snd continuous_const fun q hq => ?_⟩,
    fun q => ?_, fun z _ => ?_, fun z hz => absurd (hend z) hz, fun z => ?_⟩
  · rw [hq, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Path.extend_one]
    exact congrArg e (Subtype.ext (by simp [shrink, hq, o]))
  · simp only [ContinuousMap.coe_mk]
    split_ifs
    · exact hγ _
    · exact hend _
  · simp only [ContinuousMap.coe_mk]
    rw [if_neg (by norm_num)]
    exact congrArg e (Subtype.ext (by norm_num [shrink]))
  · simp only [ContinuousMap.coe_mk]
    rw [if_pos (by norm_num), mul_zero, Path.extend_zero]

/-- **A space cut along slabs retracts onto each closed piece with closed rest.** -/
theorem exists_retraction_piece [T2Space X] (hs : ∀ i, IsOpenEmbedding (s i))
    (hd : Pairwise fun i j => Disjoint (range (s i)) (range (s j)))
    (hA : IsPathConnected A) (hAY : ∀ a ∈ A, ∀ i, a ∉ s i '' {q | q.2 ∈ Ioo (-1 : ℝ) 1})
    (hAc : IsClosed A)
    (hrest : IsClosed ({y | ∀ i, y ∉ s i '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}} \ A)) :
    ∃ r : C(X, A), ∀ a : A, r a = a := by
  classical
  set Y := {y | ∀ i, y ∉ s i '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}} with hY
  have hsY : ∀ i z t, |t| = 1 → s i (z, t) ∈ Y := by
    rintro i z t ht j ⟨q, hq, he⟩
    obtain rfl : j = i := by
      by_contra hji
      exact disjoint_left.1 (hd hji) ⟨q, he⟩ ⟨_, rfl⟩
    obtain rfl := (hs j).injective he
    exact (abs_lt.2 hq).ne ht
  obtain ⟨a₀, ha₀, -⟩ := id hA
  have hend : ∀ i t, |t| = 1 → (∀ z, s i (z, t) ∈ A) ∨ ∀ z, s i (z, t) ∉ A := by
    intro i t ht
    have hpre : IsPreconnected (range fun z => s i (z, t)) := by
      have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_closedBall 0 1).isPreconnected
      exact isPreconnected_range ((hs i).continuous.comp (by fun_prop))
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre A (Y \ A) hAc hrest
      (by
        rintro _ ⟨z, rfl⟩
        by_cases h : s i (z, t) ∈ A
        exacts [Or.inl h, Or.inr ⟨hsY i z t ht, h⟩])
      (by simp) with h | h
    · exact .inl fun z => h ⟨z, rfl⟩
    · exact .inr fun z => (h ⟨z, rfl⟩).2
  choose Rp hRpA hRp1 hRp1' hRp0 using fun i =>
    exists_halfSlab ((hs i).continuous.comp (Continuous.prodMk_left (1 : ℝ))) hA ha₀
      (hend i 1 (abs_one))
  choose Rm hRmA hRm1 hRm1' hRm0 using fun i =>
    exists_halfSlab ((hs i).continuous.comp (Continuous.prodMk_left (-1 : ℝ))) hA ha₀
      (hend i (-1) (by simp))
  let R : Fin m → closedBall (0 : ℂ) 1 × ℝ → X := fun i q =>
    if 0 ≤ q.2 then Rp i q else Rm i (q.1, -q.2)
  have hR : ∀ i, Continuous (R i) := fun i =>
    Continuous.if_le (Rp i).continuous (by fun_prop) continuous_const continuous_snd
      fun q (hq : 0 = q.2) => by
        obtain ⟨z, t⟩ := q
        obtain rfl : 0 = t := hq
        simp [hRp0, hRm0]
  let f : X → X := fun x =>
    if x ∈ A then x else
      if h : ∃ i q, |(q : closedBall (0 : ℂ) 1 × ℝ).2| ≤ 1 ∧ s i q = x then
        R h.choose h.choose_spec.choose else a₀
  have hfA : ∀ x, f x ∈ A := fun x => by
    simp only [f]
    split_ifs with h1 h2
    · exact h1
    · simp only [R]
      split_ifs
      exacts [hRpA _ _, hRmA _ _]
    · exact ha₀
  -- on a closed slab the map is the model one
  have hfs : ∀ i q, |(q : closedBall (0 : ℂ) 1 × ℝ).2| ≤ 1 → f (s i q) = R i q := by
    intro i q hq
    by_cases h : s i q ∈ A
    · simp only [f, if_pos h]
      have h1 : |q.2| = 1 := le_antisymm hq (not_lt.1 fun hlt =>
        hAY _ h i ⟨q, abs_lt.1 hlt, rfl⟩)
      obtain ⟨z, t⟩ := q
      rcases eq_or_eq_neg_of_abs_eq (h1 : |t| = 1) with rfl | rfl
      · simp only [R, zero_le_one, if_true]
        exact (hRp1 i z h).symm
      · simp only [R, neg_nonneg, not_le.2 zero_lt_one, if_false, neg_neg]
        exact (hRm1 i z h).symm
    · have hex : ∃ i' q', |(q' : closedBall (0 : ℂ) 1 × ℝ).2| ≤ 1 ∧ s i' q' = s i q :=
        ⟨i, q, hq, rfl⟩
      have hmatch : hex.choose = i := by
        by_contra hne
        exact disjoint_left.1 (hd hne) ⟨_, hex.choose_spec.choose_spec.2⟩ ⟨q, rfl⟩
      have hinj : ∀ (j : Fin m) (q' : closedBall (0 : ℂ) 1 × ℝ), j = i → s j q' = s i q → q' = q :=
        fun j q' hj he => (hs i).injective (hj ▸ he)
      simp only [f, if_neg h, dif_pos hex]
      rw [hinj _ _ hmatch hex.choose_spec.choose_spec.2, hmatch]
  have hY0 : ∀ x ∈ Y \ A, f x = a₀ := by
    rintro x ⟨hxY, hxA⟩
    by_cases h : ∃ i q, |(q : closedBall (0 : ℂ) 1 × ℝ).2| ≤ 1 ∧ s i q = x
    · obtain ⟨i, ⟨z, t⟩, hq, rfl⟩ := h
      rw [hfs i _ hq]
      have h1 : |t| = 1 := le_antisymm hq (not_lt.1 fun hlt =>
        hxY i ⟨_, abs_lt.1 hlt, rfl⟩)
      rcases eq_or_eq_neg_of_abs_eq h1 with rfl | rfl
      · simp only [R, zero_le_one, if_true]
        exact hRp1' i z hxA
      · simp only [R, neg_nonneg, not_le.2 zero_lt_one, if_false, neg_neg]
        exact hRm1' i z hxA
    · simp only [f, if_neg hxA, dif_neg h]
  let C : Option (Option (Fin m)) → Set X := fun k =>
    k.elim A fun k' => k'.elim (Y \ A) fun i => s i '' {q | |q.2| ≤ 1}
  have hf : Continuous f := by
    refine (locallyFinite_of_finite C).continuous ?_ ?_ ?_
    · refine eq_univ_of_forall fun x => ?_
      by_cases hxA : x ∈ A
      · exact mem_iUnion.2 ⟨none, hxA⟩
      by_cases hxY : x ∈ Y
      · exact mem_iUnion.2 ⟨some none, hxY, hxA⟩
      · simp only [hY, mem_ofPred_eq, not_forall, not_not] at hxY
        obtain ⟨i, q, hq, rfl⟩ := hxY
        exact mem_iUnion.2 ⟨some (some i), q, (abs_lt.2 hq).le, rfl⟩
    · rintro (_ | _ | i)
      · exact hAc
      · exact hrest
      · refine IsCompact.isClosed (IsCompact.image ?_ (hs i).continuous)
        rw [show {q : closedBall (0 : ℂ) 1 × ℝ | |q.2| ≤ 1} = univ ×ˢ Icc (-1 : ℝ) 1 by
          ext q; simp [abs_le]]
        exact isCompact_univ.prod isCompact_Icc
    · rintro (_ | _ | i)
      · exact continuousOn_id.congr fun x hx => if_pos hx
      · exact continuousOn_const.congr hY0
      · refine ContinuousOn.congr (f := Function.extend (s i) (R i) fun _ => a₀) ?_ ?_
        · have h : ContinuousOn (Function.extend (s i) (R i) fun _ => a₀) (range (s i)) := by
            rintro _ ⟨q, rfl⟩
            exact ((hs i).continuousAt_iff.1 (by
              rw [Function.extend_comp (hs i).injective]
              exact (hR i).continuousAt)).continuousWithinAt
          exact h.mono (image_subset_range _ _)
        · rintro _ ⟨q, hq, rfl⟩
          rw [hfs i q hq, (hs i).injective.extend_apply]
  exact ⟨⟨fun x => ⟨f x, hfA x⟩, hf.subtype_mk _⟩, fun a => Subtype.ext (if_pos a.2)⟩

/-- A loop of a piece that dies in the space dies in the piece. -/
theorem homotopic_refl_piece [T2Space X] (hs : ∀ i, IsOpenEmbedding (s i))
    (hd : Pairwise fun i j => Disjoint (range (s i)) (range (s j)))
    (hA : IsPathConnected A) (hAY : ∀ a ∈ A, ∀ i, a ∉ s i '' {q | q.2 ∈ Ioo (-1 : ℝ) 1})
    (hAc : IsClosed A)
    (hrest : IsClosed ({y | ∀ i, y ∉ s i '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}} \ A)) {a : A}
    (p : Path a a) (h : (p.map continuous_subtype_val).Homotopic (Path.refl (a : X))) :
    p.Homotopic (Path.refl a) := by
  obtain ⟨r, hr⟩ := exists_retraction_piece hs hd hA hAY hAc hrest
  have h' := (h.map r).pathCast (hr a).symm (hr a).symm
  convert h' using 1
  · exact Path.ext (funext fun t => (hr (p t)).symm)
  · exact Path.ext (funext fun t => (hr a).symm)

end SkeinStructure.Guts

end
