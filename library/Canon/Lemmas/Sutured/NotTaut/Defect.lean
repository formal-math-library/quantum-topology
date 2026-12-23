/-
The defects of a generator at the closed pieces of a finger system.
-/
import Canon.Lemmas.Sutured.FloerDataExists
import Canon.Lemmas.Sutured.NotTaut.DefectForest
import Canon.Lemmas.Sutured.NotTaut.FingerDomains
import Canon.Lemmas.Sutured.NotTaut.PieceEnds
import Canon.Lemmas.SymmetricProduct.Basic
import Canon.Sutured.GeneratorSpinc

/-!
# The defects of a generator

The defect of a tuple at a closed piece is twice the number of its points in the piece less twice
the number of its points at the crossings of the finger of the piece.  A generator has one point
on every circle, and a point on a pushed circle is a crossing of its finger or lies on the old
circle, so the defects sum to at most twice the size less twice the number of the circles of the
two separated families, which is negative.  A piece of negative defect has a used crossing of its
finger among the points.

## Main definitions

* `Sutured.FingerSystem.edgeSet`: the crossings of a finger.
* `Sutured.FingerSystem.defect`: the defect.
* `Sutured.FingerSystem.pieceIndex`: the defect plus the capped Euler characteristic of the piece.

## Main results

* `Sutured.FingerSystem.sum_defect_neg`: the defects have negative sum.
* `Sutured.FingerSystem.exists_isUsed_of_defect_neg`: a used crossing.
* `Sutured.FingerSystem.exists_pivot`: a piece of negative defect that makes negative the index
  of every rooted part of the forest below it.
-/

open Set Function
open Manifold3 (circleSet)
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {E : BalancedDiagram γ} {Pl Pu : Finset (Fin E.size)}

namespace FingerSystem

variable (F : FingerSystem E Pl Pu)

/-- The crossings of the finger of a piece. -/
def edgeSet (C : Fin F.count) : Set E.Surface :=
  {p | ∃ c ∈ F.levels C, ∃ b, p = F.edge C c b}

/-- What one point adds to the defect at a piece. -/
def defectAt (C : Fin F.count) (p : E.Surface) : ℤ :=
  2 * (F.piece C).indicator 1 p - 2 * (F.edgeSet C).indicator 1 p

/-- The defect of a tuple at a piece. -/
def defect (x : E.SymProduct) (C : Fin F.count) : ℤ :=
  ((SymmetricProductSpace.points x).map (F.defectAt C)).sum

/-- The index of the periodic domain of a piece at a tuple: the Euler characteristic of the piece,
its ends, and the defect. -/
def pieceIndex (x : E.SymProduct) (C : Fin F.count) : ℤ :=
  AlgebraicTopology.eulerCharacteristic ↥(F.piece C) +
    pieceEnds E.lower F.source Pl Pu (F.piece C) + F.defect x C

/-- A crossing of a finger is on the pushed circle. -/
theorem edgeSet_subset_arc (C : Fin F.count) : F.edgeSet C ⊆ range (E.upper (F.arc C)) := by
  rintro p ⟨c, hc, b, rfl⟩
  exact (F.edge_mem_crossing C hc b).2

/-- A crossing outside the piece of its finger, or on a circle of the first family, is used. -/
theorem isUsed_of_edge {C : Fin F.count} {c : ℝ} (hc : c ∈ F.levels C) {b : Bool}
    (h : F.edge C c b ∉ F.piece C) : F.IsUsed C c := by
  by_contra hu
  rw [FingerPush.IsUsed, not_or, not_not] at hu
  obtain ⟨hPl, hC⟩ := hu
  have hbox : ∀ y ∈ Ioo (-1 : ℝ) 1, (⟨c, y⟩ : ℂ) ∈ fingerBox := fun y hy =>
    ⟨⟨by linarith [(F.levels_subset C hc).1], by linarith [(F.levels_subset C hc).2]⟩, hy⟩
  set f : ℝ → E.Surface := fun y => F.chart C ⟨c, y⟩ with hf
  have hcont : ContinuousOn f (Ioo (-1) 1) :=
    (F.isDisc C).contMDiffOn.continuousOn.comp
      (show Continuous fun y : ℝ => (⟨c, y⟩ : ℂ) by
        simp_rw [Complex.mk_eq_add_mul_I]; fun_prop).continuousOn hbox
  have hseg : IsPreconnected (f '' Ioo (-1) 1) := isPreconnected_Ioo.image f hcont
  have hlow : f '' Ioo (-1) 1 ⊆ circleSet E.lower := by
    rintro _ ⟨y, hy, rfl⟩
    exact (F.mem_lower C _ (hbox y hy)).2 hc
  have h0 : f 0 = F.chart C (c : ℂ) := congrArg (F.chart C) (Complex.ext rfl rfl)
  have hfam := E.isCurveFamily_lower
  obtain ⟨i, hi⟩ : ∃ i, f '' Ioo (-1) 1 ⊆ range (E.lower i) := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hlow ⟨0, by norm_num, rfl⟩)
    refine ⟨i, ?_⟩
    have hcl : IsClosed (⋃ k ∈ ({i}ᶜ : Set (Fin E.size)), range (E.lower k)) :=
      (toFinite _).isClosed_biUnion fun k _ => (isCompact_range (hfam.continuous k)).isClosed
    have hsub : f '' Ioo (-1) 1 ⊆ range (E.lower i) ∪
        ⋃ k ∈ ({i}ᶜ : Set (Fin E.size)), range (E.lower k) := fun p hp => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hlow hp)
      rcases eq_or_ne k i with rfl | hne
      · exact Or.inl hk
      · exact Or.inr (mem_iUnion₂.2 ⟨k, hne, hk⟩)
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hseg _ _
      (isCompact_range (hfam.continuous i)).isClosed hcl hsub
      (eq_empty_iff_forall_notMem.2 fun p hp => ?_)).resolve_right fun h' => ?_
    · obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 hp.2.2
      exact disjoint_left.1 (hfam.disjoint hk) hpk hp.2.1
    · obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 (h' ⟨0, by norm_num, rfl⟩)
      exact disjoint_left.1 (hfam.disjoint hk) hpk hi
  have hoff : f '' Ioo (-1) 1 ⊆ F.wallsᶜ := by
    rintro p hp (hw | hw)
    · obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 hw
      obtain rfl : k = i := by
        by_contra hne
        exact disjoint_left.1 (hfam.disjoint hne) hpk (hi hp)
      exact hPl (mem_iUnion₂.2 ⟨k, hk, h0 ▸ hi ⟨0, by norm_num, rfl⟩⟩)
    · obtain ⟨y, hy, rfl⟩ := hp
      obtain ⟨k, -, hpk⟩ := mem_iUnion₂.1 hw
      exact (F.levels_subset C hc).1.ne' ((F.mem_source C _ (hbox y hy) k).1 hpk).2
  refine h ?_
  rw [F.piece_eq C] at hC ⊢
  rw [connectedComponentIn_eq hC]
  refine hseg.subset_connectedComponentIn (x := F.chart C (c : ℂ)) ⟨0, by norm_num, h0⟩ hoff ?_
  refine ⟨if b then -fingerHeight c else fingerHeight c, ?_, rfl⟩
  obtain ⟨h0, h1⟩ := (fingerHeight_spec (c := c) ⟨(F.levels_subset C hc).1,
    by linarith [(F.levels_subset C hc).2]⟩).1
  constructor <;> split_ifs <;> linarith

/-- A piece with negative defect has a used crossing of its finger among the points. -/
theorem exists_isUsed_of_defect_neg {x : E.SymProduct} {C : Fin F.count} (h : F.defect x C < 0) :
    ∃ c ∈ F.levels C, ∃ b, F.IsUsed C c ∧ F.edge C c b ∈ SymmetricProductSpace.points x := by
  by_contra hno
  push Not at hno
  refine h.not_ge (Multiset.sum_nonneg fun r hr => ?_)
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hr
  by_cases he : p ∈ F.edgeSet C
  · obtain ⟨c, hc, b, rfl⟩ := he
    have hC : F.edge C c b ∈ F.piece C :=
      by_contra fun hC => hno c hc b (F.isUsed_of_edge hc hC) hp
    rw [defectAt, indicator_of_mem hC, indicator_of_mem (show F.edge C c b ∈ F.edgeSet C from ⟨c, hc, b, rfl⟩)]
    simp
  · rw [defectAt, indicator_of_notMem he]
    simp [indicator_nonneg]

open scoped Classical in
/-- What one point adds to all defects. -/
theorem sum_defectAt_le {p : E.Surface} (hl : p ∈ circleSet E.lower) (hu : p ∈ circleSet E.upper) :
    ∑ C, F.defectAt C p ≤ 2 * (1 - (⋃ i ∈ Pl, range (E.lower i)).indicator 1 p -
      (⋃ j ∈ Pu, range (E.upper j)).indicator 1 p) := by
  have hpiece : ∑ C, (F.piece C).indicator (1 : E.Surface → ℤ) p ≤
      if p ∈ F.walls then 0 else 1 := by
    by_cases h : ∃ C, p ∈ F.piece C
    · obtain ⟨C, hC⟩ := h
      rw [Finset.sum_eq_single C
        (fun C' _ hne => indicator_of_notMem (fun hC' => hne (F.eq_of_mem_piece hC' hC)) _)
        fun h' => absurd (Finset.mem_univ C) h', indicator_of_mem hC, if_neg (F.piece_subset C hC)]
      rfl
    · push Not at h
      rw [Finset.sum_eq_zero fun C _ => indicator_of_notMem (h C) _]
      split_ifs <;> norm_num
  obtain ⟨j, hj⟩ := mem_iUnion.1 hu
  have hju : ∀ k, p ∈ range (E.upper k) → k = j := fun k hk => by
    by_contra hne
    exact disjoint_left.1 (E.isCurveFamily_upper.disjoint hne) hk hj
  have hPl : p ∈ (⋃ i ∈ Pl, range (E.lower i)) → p ∈ F.walls := fun h => Or.inl h
  simp only [defectAt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rcases F.mem_crossing_cases hl hj with ⟨C₀, c, hc, b, -, hp⟩ | ⟨-, hs, hsep⟩
  · have hC₀ : p ∈ F.edgeSet C₀ := ⟨c, hc, b, hp⟩
    have hPu : p ∈ ⋃ k ∈ Pu, range (E.upper k) :=
      mem_iUnion₂.2 ⟨_, F.arc_mem C₀, F.edgeSet_subset_arc C₀ hC₀⟩
    have hedge : (1 : ℤ) ≤ ∑ C, (F.edgeSet C).indicator 1 p := by
      refine le_trans ?_ (Finset.single_le_sum (fun C _ => indicator_nonneg (fun _ _ => zero_le_one) _)
        (Finset.mem_univ C₀))
      rw [indicator_of_mem hC₀]
    simp only [indicator_of_mem hPu, Pi.one_apply]
    by_cases h : p ∈ ⋃ i ∈ Pl, range (E.lower i)
    · rw [if_pos (hPl h)] at hpiece
      simp only [indicator_of_mem h, Pi.one_apply]
      linarith
    · simp only [indicator_of_notMem h]
      split_ifs at hpiece <;> linarith
  · have hedge : 0 ≤ ∑ C, (F.edgeSet C).indicator (1 : E.Surface → ℤ) p :=
      Finset.sum_nonneg fun C _ => indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases hPu : j ∈ Pu
    · have hw : p ∈ F.walls := Or.inr (mem_iUnion₂.2 ⟨j, hPu, hs⟩)
      have hn := hsep hPu
      rw [if_pos hw] at hpiece
      simp only [indicator_of_notMem hn, indicator_of_mem (mem_iUnion₂.2 ⟨j, hPu, hj⟩ :
        p ∈ ⋃ k ∈ Pu, range (E.upper k)), Pi.one_apply]
      linarith
    · have hn : p ∉ ⋃ k ∈ Pu, range (E.upper k) := fun h => by
        obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 h
        exact hPu (hju k hpk ▸ hk)
      simp only [indicator_of_notMem hn]
      by_cases h : p ∈ ⋃ i ∈ Pl, range (E.lower i)
      · rw [if_pos (hPl h)] at hpiece
        simp only [indicator_of_mem h, Pi.one_apply]
        linarith
      · simp only [indicator_of_notMem h]
        split_ifs at hpiece <;> linarith

omit F in
/-- A tuple on the torus of a curve family has one point on each circle. -/
theorem sum_indicator_points {a : Fin E.size → Circle → E.Surface}
    (ha : HeegaardFloer.CurveFamily.IsCurveFamily a) (P : Finset (Fin E.size)) {x : E.SymProduct}
    (hx : x ∈ HeegaardFloer.torus (range ∘ a)) :
    ((SymmetricProductSpace.points x).map fun p =>
      (⋃ i ∈ P, range (a i)).indicator (1 : E.Surface → ℤ) p).sum = P.card := by
  classical
  obtain ⟨q, hq, rfl⟩ := hx
  have hmem : ∀ k, q k ∈ (⋃ i ∈ P, range (a i)) ↔ k ∈ P := fun k => by
    refine ⟨fun h => ?_, fun h => mem_iUnion₂.2 ⟨k, h, hq k⟩⟩
    obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 h
    by_contra hk
    exact disjoint_left.1 (ha.disjoint (fun e => hk (e ▸ hi) : i ≠ k)) hqi (hq k)
  rw [SymmetricProductSpace.points_mk, Multiset.map_coe, List.map_ofFn, Multiset.sum_coe,
    List.sum_ofFn]
  simp only [Function.comp_apply, indicator_apply, hmem, Pi.one_apply]
  simp

/-- **The defects of a generator have negative sum.** -/
theorem sum_defect_neg {x : E.SymProduct}
    (hx : x ∈ HeegaardFloer.torus (range ∘ E.lower) ∩ HeegaardFloer.torus (range ∘ E.upper)) :
    ∑ C, F.defect x C < 0 := by
  set m := SymmetricProductSpace.points x
  set f : E.Surface → ℤ := fun p => 2 * (1 - (⋃ i ∈ Pl, range (E.lower i)).indicator 1 p -
    (⋃ j ∈ Pu, range (E.upper j)).indicator 1 p) with hf
  have hle : (m.map fun p => ∑ C, F.defectAt C p).sum ≤ (m.map f).sum := by
    refine Multiset.sum_map_le_sum_map _ _ fun p hp => ?_
    obtain ⟨⟨q, hq, hqx⟩, q', hq', he⟩ := hx
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1
      (show p ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk q) from hqx ▸ hp)
    change q k ∈ SymmetricProductSpace.points x at hp
    rw [← he] at hp
    obtain ⟨l, hl⟩ := SymmetricProductSpace.mem_points_mk.1 hp
    exact F.sum_defectAt_le (mem_iUnion.2 ⟨k, hq k⟩) (mem_iUnion.2 ⟨l, hl ▸ hq' l⟩)
  have hval : (m.map f).sum = 2 * ((E.size : ℤ) - Pl.card - Pu.card) := by
    have h1 := sum_indicator_points E.isCurveFamily_lower Pl hx.1
    have h2 := sum_indicator_points E.isCurveFamily_upper Pu hx.2
    have hc : Multiset.card m = E.size := SymmetricProductSpace.card_points x
    simp only [hf, Multiset.sum_map_mul_left, Multiset.sum_map_sub]
    simp [m, h1, h2, SymmetricProductSpace.card_points]
  have hsz := F.size_lt
  calc ∑ C, F.defect x C = (m.map fun p => ∑ C, F.defectAt C p).sum := by
        rw [Multiset.sum_map_sum]; rfl
    _ ≤ (m.map f).sum := hle
    _ < 0 := by rw [hval]; omega

/-- **The pivot of a generator.**  When no capped piece has positive Euler characteristic, some
piece has negative defect and negative index of every rooted part of the forest below it. -/
theorem exists_pivot
    (hχ : ∀ C, AlgebraicTopology.eulerCharacteristic ↥(F.piece C) +
      pieceEnds E.lower F.source Pl Pu (F.piece C) ≤ 0)
    {x : E.SymProduct}
    (hx : x ∈ HeegaardFloer.torus (range ∘ E.lower) ∩ HeegaardFloer.torus (range ∘ E.upper)) :
    ∃ C, F.defect x C < 0 ∧ ∀ T : Finset (Fin F.count), C ∈ T →
      (∀ C' ∈ T, C' ≠ C → ∃ p ∈ T, F.parent C' = some p) → ∑ C' ∈ T, F.pieceIndex x C' < 0 :=
  NotTaut.exists_pivot F.parent_wellFounded hχ (F.sum_defect_neg hx)

end FingerSystem

end Sutured

end
