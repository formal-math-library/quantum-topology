/-
A functional on the skein module of a marked surface that detects arcs between different marked
points.
-/
import Canon.Skein.Muller
import Canon.Lemmas.Skein.TangleEnds

/-!
# The simple-ends functional on the skein module of a marked surface

A tangle containing a trivial arc has two ends over one component of the set of marked points.
Hence, when `q + q⁻¹ = 1`, the indicator function of the tangles with at most one end over each
component of the marked points respects all the defining relations of the skein module of a
marked surface, and induces a linear functional on it.  It shows that the class of the empty
tangle, and the class of an arc joining two different components, are not zero.

## Main definitions and statements

* `Skein.StatedTangle.IsContractibleArcUnion.not_hasSimpleEnds`: a tangle with a trivial arc does
  not have simple ends.
* `Skein.IsTangleParam.exists_notMem_between`: between two different ends over one point of the
  surface there is a point of the vertical segment which is not on the tangle.
* `Skein.MullerSkein.simpleEndsFunctional`: the functional, for `q + q⁻¹ = 1`.
* `Skein.MullerSkein.mk_ne_zero_of_hasSimpleEnds`: the class of a tangle with simple ends is not
  zero, over a nontrivial ring with `q + q⁻¹ = 1`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A tangle with a trivial arc has two ends over one component of the end locus: the bottom
path of the disc joins the points under the two ends of the arc inside the end locus. -/
theorem StatedTangle.IsContractibleArcUnion.not_hasSimpleEnds [T2Space S] {X : Set S}
    {L : Type*} {T T' : StatedTangle I X L} (h : T.IsContractibleArcUnion T') :
    ¬T'.HasSimpleEnds := by
  obtain ⟨n, m, c, a, σ, j, D, hca, hT', -, hD, htop, hside, -, -⟩ := h
  exact StatedTangle.not_hasSimpleEnds_of_disc hca hT' j hD (fun t ht => (htop t ht).2) hside

/-- Between two different ends of a boundary tangle that lie over the same point `x` of the
surface there is a gap: some point of the vertical segment over `x` between the two ends is not
a point of the tangle. -/
theorem IsTangleParam.exists_notMem_between [T2Space S] {X : Set S} {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a)
    {e e' : Fin m × Bool} (hne : e ≠ e')
    (hx : (a e'.1 (endParam e'.2, 0)).1 = (a e.1 (endParam e.2, 0)).1) :
    ∃ t ∈ uIcc (a e.1 (endParam e.2, 0)).2 (a e'.1 (endParam e'.2, 0)).2,
      ((a e.1 (endParam e.2, 0)).1, t) ∉ bandSystemSet c a := by
  by_contra hcon
  push Not at hcon
  set x := (a e.1 (endParam e.2, 0)).1 with hxdef
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem0 : ∀ e'' : Fin m × Bool, a e''.1 (endParam e''.2, 0) ∈ endSegment a e'' :=
    fun e'' => ⟨0, hz, rfl⟩
  have hxb : x ∈ I.boundary S :=
    Height.mem_boundary_prod_real_iff.1
      ((h.1.2.2.2.2.1 e.1 (endParam e.2, 0) (endParam_mem_bandRect e.2 hz)).2 (endParam_mem e.2))
  have hB : IsClosed (⋃ e'' ∈ {e'' : Fin m × Bool | e'' ≠ e}, endSegment a e'') :=
    (Set.toFinite _).isClosed_biUnion fun e'' _ => (h.isCompact_endSegment e'').isClosed
  have hpre : IsPreconnected ((fun t : ℝ => (x, t)) ''
      uIcc (a e.1 (endParam e.2, 0)).2 (a e'.1 (endParam e'.2, 0)).2) :=
    isPreconnected_uIcc.image _ (by fun_prop)
  have hcover : (fun t : ℝ => (x, t)) ''
      uIcc (a e.1 (endParam e.2, 0)).2 (a e'.1 (endParam e'.2, 0)).2 ⊆
        endSegment a e ∪ ⋃ e'' ∈ {e'' : Fin m × Bool | e'' ≠ e}, endSegment a e'' := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨j, t', ht', s, hs, hp⟩ := h.exists_end_of_mem_boundary (hcon t ht)
      (Height.mem_boundary_prod_real_iff.2 hxb)
    have hp'' : ∃ e'' : Fin m × Bool, (x, t) ∈ endSegment a e'' := by
      rcases ht' with rfl | rfl
      · exact ⟨(j, false), s, hs, hp⟩
      · exact ⟨(j, true), s, hs, hp⟩
    obtain ⟨e'', hp''⟩ := hp''
    by_cases he : e'' = e
    · exact Or.inl (he ▸ hp'')
    · exact Or.inr (mem_biUnion (x := e'') he hp'')
  obtain ⟨p, -, hpA, hpB⟩ := isPreconnected_closed_iff.1 hpre _ _
    (h.isCompact_endSegment e).isClosed hB hcover
    ⟨_, ⟨_, left_mem_uIcc, rfl⟩, hmem0 e⟩
    ⟨_, ⟨_, right_mem_uIcc, Prod.ext hx.symm rfl⟩, mem_biUnion (x := e') (Ne.symm hne) (hmem0 e')⟩
  obtain ⟨e'', he'', hp''⟩ := mem_iUnion₂.1 hpB
  exact he'' (h.eq_of_mem_endSegment hp'' hpA)

namespace MullerSkein

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S]
  (o : Manifold.Orientation I S) (P : Set S) {R : Type*} [CommRing R] {q : Rˣ}

/-- The indicator of simple ends kills every generator of the submodule of relations of the
skein module of a marked surface, when `q + q⁻¹ = 1`. -/
theorem linearCombination_simpleEndsWeight (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1)
    {ρ : StatedTangle.Class I P Unit →₀ R} (hρ : ρ ∈ mullerRelators o P R q) :
    Finsupp.linearCombination R (StatedTangle.simpleEndsWeight R) ρ = 0 := by
  rcases hρ with hρ | ⟨T, T', h, rfl⟩
  · exact StatedTangle.linearCombination_simpleEndsWeight o hq hρ
  · refine (Finsupp.linearCombination_single R (v := StatedTangle.simpleEndsWeight R) (1 : R)
      (Quot.mk _ T')).trans ?_
    rw [one_smul, StatedTangle.simpleEndsWeight_mk, if_neg h.not_hasSimpleEnds]

/-- The simple-ends functional on the skein module of a marked surface, for `q + q⁻¹ = 1`: it
sends the class of a tangle to `1` if the tangle has at most one end over each component of the
set of marked points, and to `0` otherwise. -/
def simpleEndsFunctional (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1) : MullerSkein o P R q →ₗ[R] R :=
  RelatorFunctional.lift (mullerRelators o P R q) (StatedTangle.simpleEndsWeight R)
    fun _ hρ => linearCombination_simpleEndsWeight o P hq hρ

open Classical in
/-- The value of the simple-ends functional on the class of a tangle. -/
theorem simpleEndsFunctional_mk (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1)
    (T : StatedTangle I P Unit) :
    simpleEndsFunctional o P hq (mk o P R q T) = if T.HasSimpleEnds then 1 else 0 := by
  refine (RelatorFunctional.lift_mk_single _ (Quot.mk _ T) 1).trans ?_
  rw [one_mul, StatedTangle.simpleEndsWeight_mk]

/-- Over a nontrivial ring with `q + q⁻¹ = 1`, the class of a tangle with at most one end over
each component of the set of marked points is not zero. -/
theorem mk_ne_zero_of_hasSimpleEnds [Nontrivial R] (hq : (q : R) + ((q⁻¹ : Rˣ) : R) = 1)
    {T : StatedTangle I P Unit} (hT : T.HasSimpleEnds) : mk o P R q T ≠ 0 := by
  intro h
  have := congrArg (simpleEndsFunctional o P hq) h
  rw [simpleEndsFunctional_mk, if_pos hT, map_zero] at this
  exact one_ne_zero this

end MullerSkein

end Skein
