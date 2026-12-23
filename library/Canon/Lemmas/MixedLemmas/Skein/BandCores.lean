/-
The centre lines of bands on a surface are a diagram without crossings.
-/
import Canon.Lemmas.SurfaceDiagram.SmoothArc
import Canon.Lemmas.SurfaceDiagram.HalfPlane
import Canon.Skein.BoundaryTangle
import Canon.Skein.Relative

/-!
# The centre lines of bands on a surface

The centre lines of disjoint embedded bands on a surface form a compact set, which is a smooth arc
near each of its interior points.

## Main results

* `MixedLemmas.Skein.isCompact_relCoreSet`: the centre lines form a compact set.
* `MixedLemmas.Skein.isArcAt_relCoreSet`: near an interior point they are an arc.
-/

open scoped Manifold ContDiff Topology
open Set _root_.Skein _root_.Skein.SurfaceDiagram

noncomputable section

namespace MixedLemmas.Skein

/-- The centre lines of the bands are the union of the single centre lines. -/
theorem relCoreSet_eq {F : Type*} {n m : ℕ} (c : Fin n → ℝ × ℝ → F) (a : Fin m → ℝ × ℝ → F) :
    relCoreSet c a =
      (⋃ i, range fun t => c i (t, 0)) ∪ ⋃ j, (fun t => a j (t, 0)) '' Icc (0 : ℝ) 1 := by
  ext x
  simp only [relCoreSet, mem_union, mem_iUnion, mem_range, mem_image, mem_ofPred_eq, mem_Icc,
    and_assoc]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {n m : ℕ} {c : Fin n → ℝ × ℝ → F} {a : Fin m → ℝ × ℝ → F}

/-- The centre line of a closed band is swept out by every segment of length `1`. -/
theorem range_core_eq (h : IsBandFamily (𝓡∂ 2) c) (i : Fin n) (s : ℝ) :
    range (fun t => c i (t, 0)) = (fun t => c i (t, 0)) '' Icc s (s + 1) := by
  have hper : Function.Periodic (fun t => c i (t, 0)) 1 := fun t => h.2.1 i t 0
  rw [hper.image_Icc one_pos]

/-- The centre line of a closed band is smooth. -/
theorem contMDiff_core (h : IsBandFamily (𝓡∂ 2) c) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t => c i (t, 0) :=
  (h.1 i).comp (contDiff_id.prodMk contDiff_const).contMDiff

/-- The centre line of a rectangle is smooth. -/
theorem contMDiffOn_core (h : IsBandSystem (𝓡∂ 2) c a) (j : Fin m) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t => a j (t, 0)) (Icc 0 1) :=
  (h.2.1 j).comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
    fun _ ht => ⟨ht, by norm_num⟩

/-- The centre line of a closed band is compact. -/
theorem isCompact_range_core (h : IsBandFamily (𝓡∂ 2) c) (i : Fin n) :
    IsCompact (range fun t => c i (t, 0)) := by
  rw [range_core_eq h i 0]
  exact isCompact_Icc.image (contMDiff_core h i).continuous

/-- The centre line of a rectangle is compact. -/
theorem isCompact_image_core (h : IsBandSystem (𝓡∂ 2) c a) (j : Fin m) :
    IsCompact ((fun t => a j (t, 0)) '' Icc (0 : ℝ) 1) :=
  isCompact_Icc.image_of_continuousOn (contMDiffOn_core h j).continuousOn

/-- The centre lines of bands form a compact set. -/
theorem isCompact_relCoreSet (h : IsBandSystem (𝓡∂ 2) c a) : IsCompact (relCoreSet c a) := by
  rw [relCoreSet_eq]
  exact (isCompact_iUnion fun i => isCompact_range_core h.1 i).union
    (isCompact_iUnion fun j => isCompact_image_core h j)

variable [T2Space F] [IsManifold (𝓡∂ 2) ∞ F]

/-- Near each point of the centre line of a closed band the centre lines are an arc. -/
theorem isArcAt_relCoreSet_of_closed (h : IsBandSystem (𝓡∂ 2) c a) (i : Fin n) (s : ℝ) :
    IsArcAt (relCoreSet c a) (c i (s, 0)) := by
  set γ : ℝ → F := fun t => c i (t, 0) with hγ
  have hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k := fun t t' e =>
    (h.1.2.2.2.1 i i t 0 t' 0 (by simp) (by simp) e).2.2
  -- the rest of the centre lines
  set K : Set F := γ '' Icc (s + 1 / 4) (s + 3 / 4) ∪
    ((⋃ i' ∈ {i' | i' ≠ i}, range fun t => c i' (t, 0)) ∪
      ⋃ j, (fun t => a j (t, 0)) '' Icc (0 : ℝ) 1) with hK
  have hKc : IsClosed K := by
    refine (isCompact_Icc.image (contMDiff_core h.1 i).continuous).isClosed.union
      (IsClosed.union ?_ ?_)
    · exact (Set.toFinite _).isClosed_biUnion fun i' _ => (isCompact_range_core h.1 i').isClosed
    · exact isClosed_iUnion_of_finite fun j => (isCompact_image_core h j).isClosed
  have hKs : c i (s, 0) ∉ K := by
    rintro (⟨t, ht, e⟩ | hx | hx)
    · obtain ⟨k, hk⟩ := hinj t s e
      have h1 : (-1 : ℝ) < k := by linarith [ht.2]
      have h2 : (k : ℝ) < 0 := by linarith [ht.1]
      have h3 : (-1 : ℤ) < k := by exact_mod_cast h1
      have h4 : k < 0 := by exact_mod_cast h2
      omega
    · obtain ⟨i', hi', t, e⟩ := mem_iUnion₂.1 hx
      exact hi' (h.1.2.2.2.1 i' i t 0 s 0 (by simp) (by simp) e).1
    · obtain ⟨j, t, ht, e⟩ := mem_iUnion.1 hx
      exact disjoint_left.1 h.2.2.2.2.2 ⟨i, s, 0, by simp, rfl⟩
        (mem_iUnion.2 ⟨j, (t, 0), ⟨ht, by norm_num⟩, e⟩)
  have hunion : relCoreSet c a = γ '' Icc (s - 1 / 4) (s + 1 / 4) ∪ K := by
    have h1 : (⋃ i', range fun t => c i' (t, 0)) =
        range γ ∪ ⋃ i' ∈ {i' | i' ≠ i}, range fun t => c i' (t, 0) := by
      ext x
      simp only [mem_iUnion, mem_union, mem_ofPred_eq, exists_prop]
      constructor
      · rintro ⟨i', hi'⟩
        by_cases e : i' = i
        · subst e
          exact Or.inl hi'
        · exact Or.inr ⟨i', e, hi'⟩
      · rintro (hx | ⟨i', -, hx⟩)
        exacts [⟨i, hx⟩, ⟨i', hx⟩]
    have h2 : range γ = γ '' Icc (s - 1 / 4) (s + 1 / 4) ∪ γ '' Icc (s + 1 / 4) (s + 3 / 4) := by
      rw [hγ, range_core_eq h.1 i (s - 1 / 4), ← image_union, Icc_union_Icc_eq_Icc (by linarith)
        (by linarith), show s - 1 / 4 + 1 = s + 3 / 4 by ring]
    rw [relCoreSet_eq, h1, h2, hK, union_assoc, union_assoc]
  rw [hunion]
  refine isArcAt_union_left hKc hKs (isArcAt_image_Icc (contMDiff_core h.1 i).contMDiffOn ?_
    ⟨by linarith, by linarith⟩ ?_ (h.1.2.2.2.2 i s 0 (by simp)))
  · intro t ht t' ht' e
    obtain ⟨k, hk⟩ := hinj t t' e
    have h1 : (-1 : ℝ) < k := by linarith [ht.2, ht'.1]
    have h2 : (k : ℝ) < 1 := by linarith [ht.1, ht'.2]
    have h3 : (-1 : ℤ) < k := by exact_mod_cast h1
    have h4 : k < 1 := by exact_mod_cast h2
    obtain rfl : k = 0 := by omega
    simpa using hk.symm
  · intro h0
    have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc (s - 1 / 4) (s + 1 / 4)) s _ :=
      (((h.1.1 i).mdifferentiable (by simp) (s, 0)).hasMFDerivAt.comp s
        ((hasFDerivAt_id s).prodMk (hasFDerivAt_const (0 : ℝ) s)).hasMFDerivAt).hasMFDerivWithinAt
    rw [hd.mfderivWithin (uniqueDiffOn_Icc (by linarith) s
      ⟨by linarith, by linarith⟩).uniqueMDiffWithinAt] at h0
    have h1 := congrArg (fun f => f (1 : ℝ)) h0
    have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (c i) (s, 0) ((1, 0) : ℝ × ℝ) = 0 := h1
    have h3 := h.1.2.2.1 i s 0 (by simp) (h2.trans (map_zero _).symm)
    exact one_ne_zero (congrArg (Prod.fst : ℝ × ℝ → ℝ) h3)

/-- Near each point of the centre line of a rectangle, its ends excepted, the centre lines are an
arc. -/
theorem isArcAt_relCoreSet_of_rect (h : IsBandSystem (𝓡∂ 2) c a) (j : Fin m) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : IsArcAt (relCoreSet c a) (a j (t, 0)) := by
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, ((t, 0) : ℝ × ℝ) ∈ bandRect := fun t ht => ⟨ht, by norm_num⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  -- the rest of the centre lines
  set K : Set F := (⋃ i, range fun t => c i (t, 0)) ∪
    ⋃ j' ∈ {j' | j' ≠ j}, (fun t => a j' (t, 0)) '' Icc (0 : ℝ) 1 with hK
  have hKc : IsClosed K :=
    (isClosed_iUnion_of_finite fun i => (isCompact_range_core h.1 i).isClosed).union
      ((Set.toFinite _).isClosed_biUnion fun j' _ => (isCompact_image_core h j').isClosed)
  have hKt : a j (t, 0) ∉ K := by
    rintro (hx | hx)
    · obtain ⟨i, s, e⟩ := mem_iUnion.1 hx
      exact disjoint_left.1 h.2.2.2.2.2 ⟨i, s, 0, by simp, e⟩
        (mem_iUnion.2 ⟨j, (t, 0), hm t htI, rfl⟩)
    · obtain ⟨j', hj', t', ht', e⟩ := mem_iUnion₂.1 hx
      exact hj' (h.2.2.2.1 j' j _ (hm t' ht') _ (hm t htI) e).1
  have hunion : relCoreSet c a = (fun t => a j (t, 0)) '' Icc (0 : ℝ) 1 ∪ K := by
    have h1 : (⋃ j', (fun t => a j' (t, 0)) '' Icc (0 : ℝ) 1) = (fun t => a j (t, 0)) '' Icc 0 1 ∪
        ⋃ j' ∈ {j' | j' ≠ j}, (fun t => a j' (t, 0)) '' Icc (0 : ℝ) 1 := by
      ext x
      simp only [mem_iUnion, mem_union, mem_ofPred_eq, exists_prop]
      constructor
      · rintro ⟨j', hj'⟩
        by_cases e : j' = j
        · subst e
          exact Or.inl hj'
        · exact Or.inr ⟨j', e, hj'⟩
      · rintro (hx | ⟨j', -, hx⟩)
        exacts [⟨j, hx⟩, ⟨j', hx⟩]
    rw [relCoreSet_eq, h1, hK, union_left_comm]
  rw [hunion]
  refine isArcAt_union_left hKc hKt (isArcAt_image_Icc (contMDiffOn_core h j) ?_ ht ?_ ?_)
  · intro t ht t' ht' e
    exact congrArg Prod.fst (h.2.2.2.1 j j _ (hm t ht) _ (hm t' ht') e).2
  · intro h0
    have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => a j (t, 0)) (Icc (0 : ℝ) 1) t _ :=
      (((h.2.1 j).mdifferentiableOn (by simp) (t, 0) (hm t htI)).hasMFDerivWithinAt.comp t
        ((hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : ℝ) t)).hasMFDerivAt.hasMFDerivWithinAt
        fun t ht => hm t ht)
    rw [hd.mfderivWithin (uniqueDiffOn_Icc one_pos t htI).uniqueMDiffWithinAt] at h0
    have h1 := congrArg (fun f => f (1 : ℝ)) h0
    have h2 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (a j) bandRect (t, 0) ((1, 0) : ℝ × ℝ) = 0 := h1
    have h3 := h.2.2.1 j _ (hm t htI) (h2.trans (map_zero _).symm)
    exact one_ne_zero (congrArg (Prod.fst : ℝ × ℝ → ℝ) h3)
  · refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
    rcases (h.2.2.2.2.1 j _ (hm t htI)).1 hb with e | e
    exacts [ht.1.ne' e, ht.2.ne e]

/-- **The centre lines of bands are a diagram without crossings.**  Near each of their interior
points the centre lines of disjoint embedded bands are an arc. -/
theorem isArcAt_relCoreSet (h : IsBandSystem (𝓡∂ 2) c a) {p : F} (hp : p ∈ relCoreSet c a)
    (hi : (𝓡∂ 2).IsInteriorPoint p) : IsArcAt (relCoreSet c a) p := by
  rcases hp with ⟨i, s, rfl⟩ | ⟨j, t, h0, h1, rfl⟩
  · exact isArcAt_relCoreSet_of_closed h i s
  · refine isArcAt_relCoreSet_of_rect h j ⟨h0.lt_of_ne fun e => ?_, h1.lt_of_ne fun e => ?_⟩ <;>
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi
        ((h.2.2.2.2.1 j (t, 0) ⟨⟨h0, h1⟩, by norm_num⟩).2 (by simp [← e]))

end MixedLemmas.Skein
