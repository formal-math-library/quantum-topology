/-
Lemmas only: the levels of signed discs and triangles in a model of the surgery triangle.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExact
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.UnitDiagonal

/-!
# Levels of signed counts

In a model of the surgery triangle every disc and every triangle with an edge on the first family
that counts lowers compatible levels strictly, unless its generators lie in the same windows.  So
the signed numbers of discs and triangles are triangular for the levels, as they are modulo two.

## Main results

* `RefinedNotions.SignedNaturality.level_lt_or_windows_of_triangles`: triangles.
* `RefinedNotions.SignedNaturality.level_lt_or_windows_of_discs`: discs.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Surgery Manifold3
open scoped ENNReal Manifold

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {M : MultiDiagram 4} {Δ : MultiAnalyticData M} {e : ℕ} {c : Fin e → Circle → M.Surface}
  {Q K : Set M.Surface} {circ : M.Surface → Fin M.d} {lo hi : M.Surface → ℝ}
  {ch : M.Surface → OpenPartialHomeomorph (univ : Set M.Surface) ℂ}
  {q : M.Surface → ZMod 4 → M.Surface} {z : Finset M.Surface} {O : Set M.PathOn}
  {θ : M.Generator 1 2} {θ' : M.Generator 2 3}
  {g : M.Generator 0 1 ⊕ M.Generator 0 3 ≃ M.Generator 0 2}
  (H : TriangleModel Δ c Q K circ lo hi ch q z O θ θ' g) {A : ∀ i j, M.Generator i j → ℚ}
  (hA : M.IsLevelSystem z A) (hk : M.k = 1) {m : Fin M.k} {σ : SignRule M.Surface M.d}
include H hA hk

/-- **Triangles that count** lower the levels or keep the windows. -/
theorem level_lt_or_windows_of_triangles {j l : Fin 4} (hj : 0 < j) (hjl : j < l)
    {J₁ J₂ J₃ : M.PathOn} {T : ℝ} {L : M.FamilyOn}
    (hL : IsTriangleFamily (range ∘ M.curve 0) (range ∘ M.curve j) (range ∘ M.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T L) {x : M.Generator 0 j} {y : M.Generator j l}
    {v : M.Generator 0 l} (h : σ.triangles m L x y v ≠ 0) :
    A 0 l v < A 0 j x + A j l y ∨ ∃ s s' : Fin M.d → ℝ,
      SymmetricProductSpace.mk (fun k => M.curve 0 k (Circle.exp (s k))) = x.1 ∧
      SymmetricProductSpace.mk (fun k => M.curve 0 k (Circle.exp (s' k))) = v.1 ∧
      SameWindows (circleSet (M.curve 0) ∩ circleSet c) circ lo hi s s' := by
  have hz : ∀ p ∈ z, ∀ i, p ∉ circleSet (M.curve i) := fun p hp i h =>
    H.notMem p hp (mem_iUnion.2 ⟨i, h⟩)
  obtain ⟨u, ψ, hψ, -, hu⟩ := SignRule.nonempty_rigidTriangles hk hj.ne hjl.ne (hj.trans hjl).ne h
  obtain ⟨f, hf, -, hnn, hmult⟩ := HS.exists_nonneg_domain_of_mem_moduli Δ hL hψ hu
  have hlev := hA.2 0 j l hj hjl x y v ψ hψ f fun p hp =>
    (hmult p (hz p hp 0) (hz p hp j) (hz p hp l) _).2 rfl
  have hnn' : ∀ p ∈ z, 0 ≤ f p := fun p hp =>
    hnn p ⟨⟨trivial, fun h => h.elim (hz p hp 0) (hz p hp j)⟩, hz p hp l⟩
  rcases (Finset.sum_nonneg hnn').lt_or_eq with hpos | hzero
  · left
    have : (0 : ℚ) < ∑ p ∈ z, (f p : ℚ) := by exact_mod_cast hpos
    linarith
  right
  obtain ⟨s, s', hs, hs', hjump⟩ := hf.lower
  have hDc : IsClosed (circleSet (M.curve j) ∪ circleSet (M.curve l)) :=
    (isClosed_circleSet_curve j).union (isClosed_circleSet_curve l)
  have hDK : Disjoint (circleSet (M.curve j) ∪ circleSet (M.curve l)) K :=
    (H.miss j hj.ne').union_left (H.miss l (hj.trans hjl).ne')
  have hconst : ∀ u ∈ (univ \ (circleSet (M.curve 0) ∪ circleSet c)) \
        (circleSet (M.curve j) ∪ circleSet (M.curve l)),
      ∀ v ∈ connectedComponentIn ((univ \ (circleSet (M.curve 0) ∪ circleSet c)) \
        (circleSet (M.curve j) ∪ circleSet (M.curve l))) u, f v = f u := by
    have hsub : (univ \ (circleSet (M.curve 0) ∪ circleSet c)) \
          (circleSet (M.curve j) ∪ circleSet (M.curve l)) ⊆
        (univ \ (circleSet (M.curve 0) ∪ circleSet (M.curve j))) \ circleSet (M.curve l) :=
      fun w hw => ⟨⟨trivial, fun h => h.elim (fun h => hw.1.2 (Or.inl h))
        fun h => hw.2 (Or.inl h)⟩, fun h => hw.2 (Or.inr h)⟩
    exact fun u hu v hv => hf.const u (hsub hu) v (connectedComponentIn_mono u hsub hv)
  exact ⟨s, s', hs, hs', windowCount_eq_of_eq_zero H.isFarData hDc hDK hconst
    (fun k θ hD _ => hjump k θ hD)
    fun w hw => eq_zero_on_far H.isFarData H.subset H.meets hDK hconst hnn' hzero.symm hw⟩

/-- **Discs that count** lower the levels or keep the windows. -/
theorem level_lt_or_windows_of_discs {j : Fin 4} (hj : 0 < j) {J : M.PathOn}
    (hJ : (Δ.pairData 0 j hj.ne).IsPath J) {x y : M.Generator 0 j} (h : σ.discs m J x y ≠ 0) :
    A 0 j y < A 0 j x ∨ ∃ s s' : Fin M.d → ℝ,
      SymmetricProductSpace.mk (fun k => M.curve 0 k (Circle.exp (s k))) = x.1 ∧
      SymmetricProductSpace.mk (fun k => M.curve 0 k (Circle.exp (s' k))) = y.1 ∧
      SameWindows (circleSet (M.curve 0) ∩ circleSet c) circ lo hi s s' := by
  have hz : ∀ p ∈ z, ∀ i, p ∉ circleSet (M.curve i) := fun p hp i h =>
    H.notMem p hp (mem_iUnion.2 ⟨i, h⟩)
  have : Subsingleton (Fin M.k) := by rw [hk]; infer_instance
  obtain ⟨t, ht⟩ : ∃ t : Degeneration.Disc (M.curve 0) (M.curve j) J x y,
      IsClassMultiplicity (range ∘ M.curve 0) (range ∘ M.curve j) (M.w m) t.1.1 0 := by
    by_contra hno
    exact h (finsum_eq_zero_of_forall_eq_zero fun t => (hno ⟨t.1, t.2⟩).elim)
  obtain ⟨-, u, hu, -⟩ := t.2
  have hfamily := M.isCurveFamily_curve
  have hac : ∀ (i : Fin 4) k, IsClosed (range (M.curve i k)) := fun i k =>
    (isCompact_range ((hfamily i).continuous k)).isClosed
  have hoff' : ∀ {p}, (∀ i, p ∉ circleSet (M.curve i)) →
      p ∈ offCurves (range ∘ M.curve 0) (range ∘ M.curve j) := fun hp => by
    simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists,
      Function.comp_apply]
    exact ⟨fun k hk => hp 0 (mem_iUnion.2 ⟨k, hk⟩), fun k hk => hp j (mem_iUnion.2 ⟨k, hk⟩)⟩
  have hw : IsWFree (range ∘ M.curve 0) (range ∘ M.curve j) M.w t.1.1 :=
    (isWFree_iff fun i => hoff' fun a => M.w_notMem i a).2 fun i => Subsingleton.elim m i ▸ ht
  set P := (Δ.pairData 0 j hj.ne).toNearlySymmetricData
  obtain ⟨J₀, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := P.exists_isNearlySymmetric
  obtain ⟨f, hf, hpos⟩ := exists_nonneg_isDomain (hac 0) (hac j) P.meetsEveryRegion hV hBV
    hJ.2.1 hu
  have hoff := fun p hp => hoff' (hz p hp)
  have hlev := hA.1 0 j hj x y t.1.1 hw f fun p hp => (hf p (hoff p hp) _).2 rfl
  have hnn' : ∀ p ∈ z, 0 ≤ f p := fun p hp => hpos p (hoff p hp)
  rcases (Finset.sum_nonneg hnn').lt_or_eq with hlt | hzero
  · left
    have : (0 : ℚ) < ∑ p ∈ z, (f p : ℚ) := by exact_mod_cast hlt
    linarith
  right
  obtain ⟨s, s', -, -, hs, hs', -, -, hjump, -⟩ :=
    exists_boundary_jumps (hfamily 0) (hfamily j) hf
  have hconst : ∀ u ∈ (univ \ (circleSet (M.curve 0) ∪ circleSet c)) \ circleSet (M.curve j),
      ∀ v ∈ connectedComponentIn ((univ \ (circleSet (M.curve 0) ∪ circleSet c)) \
        circleSet (M.curve j)) u, f v = f u := by
    intro u hu v hv
    refine hf.eq_of_mem_connectedComponentIn (hac 0) (hac j) (fun h => h.elim
      (fun h => hu.1.2 (Or.inl h)) hu.2) ?_
    refine connectedComponentIn_mono u (fun w hw => ?_) hv
    exact fun h => h.elim (fun h => hw.1.2 (Or.inl h)) hw.2
  exact ⟨s, s', hs, hs', windowCount_eq_of_eq_zero H.isFarData (isClosed_circleSet_curve j)
    (H.miss j hj.ne') hconst (fun k θ hD _ => hjump k θ fun i hi => hD (mem_iUnion.2 ⟨i, hi⟩))
    fun w hw => eq_zero_on_far H.isFarData H.subset H.meets (H.miss j hj.ne') hconst hnn'
      hzero.symm hw⟩

end RefinedNotions.SignedNaturality
