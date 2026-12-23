/-
Small changes of the rectangles of a smooth family of systems of bands.
-/
import Canon.Lemmas.Skein.HelixBand
import Canon.Lemmas.Skein.Wall.ThinArc

/-!
# Small changes of systems of bands

The rectangles of a smooth family of systems of bands are changed, with a further parameter, so
that no new points of them come to lie on the boundary.  For small values of the parameter the
changed rectangles and the annuli are still systems of bands.

## Main results

* `Published3.Links.Tangles.exists_pos_forall_isBandSystem`.
-/

noncomputable section

open Set Filter Skein
open scoped Manifold ContDiff Topology

namespace Published3.Links.Tangles

/-- **Small changes of systems of bands.**  Let `C u`, `Φ (0, u)` be systems of bands for `u` in
`[0, 1]`, depending smoothly on `u`, and let `Φ (ε, u)` be smooth rectangles which depend smoothly
on `(ε, u)` and meet the boundary in their ends only.  Then `C u`, `Φ (ε, u)` are systems of bands
for all small `ε`. -/
theorem exists_pos_forall_isBandSystem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {n m : ℕ} {C : ℝ → Fin n → ℝ × ℝ → M}
    (hC : ∀ i, Continuous fun x : ℝ × ℝ × ℝ => C x.1 i x.2) {Φ : Fin m → (ℝ × ℝ) × ℝ × ℝ → M}
    (hΦ : ∀ j, ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × ℝ × ℝ) J ∞ (Φ j) (univ ×ˢ bandRect))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsBandSystem J (C u) fun j p => Φ j ((0, u), p))
    (hwall : ∀ j e, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect,
      Φ j ((e, u), p) ∈ J.boundary M ↔ p.1 = 0 ∨ p.1 = 1) :
    ∃ κ > 0, ∀ ε : ℝ, |ε| ≤ κ → ∀ u ∈ Icc (0 : ℝ) 1,
      IsBandSystem J (C u) fun j p => Φ j ((ε, u), p) := by
  have hrect : IsCompact bandRect := isCompact_Icc.prod isCompact_Icc
  -- the differentials
  choose δ hδ0 hδ using fun j => KRel.exists_pos_forall_injective_mfderivWithin_slice_prod
    uniqueDiffOn_bandRect (hΦ j) (K₀ := ({0} ×ˢ Icc 0 1) ×ˢ bandRect)
    ((isCompact_singleton.prod isCompact_Icc).prod hrect) (fun x hx => ⟨mem_univ _, hx.2⟩) (by
      rintro ⟨⟨e, u⟩, p⟩ ⟨⟨he, hu⟩, hp⟩
      obtain rfl : e = 0 := he
      exact (h u hu).2.2.1 j p hp)
  -- the rectangles among themselves
  obtain ⟨η, hη0, hη⟩ := KRel.exists_pos_forall_eq_slice_prod uniqueDiffOn_bandRect
    convex_bandRect hΦ (K := (Icc (-1) 1 ×ˢ Icc 0 1) ×ˢ bandRect)
    ((isCompact_Icc.prod isCompact_Icc).prod hrect) (fun x hx => ⟨mem_univ _, hx.2⟩)
    (h := fun x => |x.1.1|) continuous_fst.fst.abs
    (by
      rintro i j ⟨⟨e, u⟩, p⟩ ⟨⟨-, hu⟩, hp⟩ ⟨⟨e', u'⟩, p'⟩ ⟨-, hp'⟩ he he' h1 heq
      obtain rfl : e = 0 := abs_nonpos_iff.1 he
      obtain rfl : e' = 0 := abs_nonpos_iff.1 he'
      obtain rfl : u = u' := (Prod.ext_iff.1 h1).2
      obtain ⟨rfl, rfl⟩ := (h u hu).2.2.2.1 i j p hp p' hp' heq
      exact ⟨rfl, rfl⟩)
    (by
      rintro j ⟨⟨e, u⟩, p⟩ ⟨⟨-, hu⟩, hp⟩ he
      obtain rfl : e = 0 := abs_nonpos_iff.1 he
      exact (h u hu).2.2.1 j p hp)
  -- the rectangles and the annuli
  set Z : Set (((ℝ × ℝ) × ℝ × ℝ) × ℝ × ℝ) :=
    ((Icc (-1) 1 ×ˢ Icc 0 1) ×ˢ bandRect) ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)
  have hZc : IsCompact Z := ((isCompact_Icc.prod isCompact_Icc).prod hrect).prod
    (isCompact_Icc.prod isCompact_Icc)
  set S : Set (((ℝ × ℝ) × ℝ × ℝ) × ℝ × ℝ) := ⋃ i, ⋃ j,
    Z ∩ (fun z => (Φ j z.1, C z.1.1.2 i z.2)) ⁻¹' diagonal M
  have hScl : IsClosed S := isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
    (((hΦ j).continuousOn.comp continuousOn_fst fun z hz => ⟨mem_univ _, hz.1.2⟩).prodMk
      ((hC i).comp (continuous_fst.fst.snd.prodMk
        continuous_snd)).continuousOn).preimage_isClosed_of_isClosed hZc.isClosed isClosed_diagonal
  have hSc : IsCompact ((fun z : ((ℝ × ℝ) × ℝ × ℝ) × ℝ × ℝ => z.1.1.1) '' S) :=
    (hZc.of_isClosed_subset hScl
      (iUnion₂_subset fun _ _ => inter_subset_left)).image continuous_fst.fst.fst
  have hS0 : (0 : ℝ) ∉ (fun z : ((ℝ × ℝ) × ℝ × ℝ) × ℝ × ℝ => z.1.1.1) '' S := by
    rintro ⟨⟨⟨⟨e, u⟩, p⟩, s, t⟩, hz, rfl : e = 0⟩
    obtain ⟨i, j, ⟨⟨⟨-, hu⟩, hp⟩, -, ht⟩, heq⟩ := mem_iUnion₂.1 hz
    exact Set.disjoint_left.1 (h u hu).2.2.2.2.2 ⟨i, s, t, abs_le.2 ht, rfl⟩
      (mem_iUnion.2 ⟨j, p, hp, heq⟩)
  obtain ⟨ρ, hρ0, hρ⟩ := Metric.isOpen_iff.1 hSc.isClosed.isOpen_compl 0 hS0
  -- one bound
  obtain ⟨κ, hκ, hκ0⟩ : ∃ κ : ℝ, ((κ ≤ 1 ∧ κ ≤ η ∧ κ < ρ) ∧ ∀ j, κ < δ j) ∧ 0 < κ :=
    ((((eventually_le_nhds zero_lt_one).and ((eventually_le_nhds hη0).and
      (eventually_lt_nhds hρ0))).and (eventually_all.2 fun j =>
        eventually_lt_nhds (hδ0 j))).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  obtain ⟨⟨hκ1, hκη, hκρ⟩, hκδ⟩ := hκ
  refine ⟨κ, hκ0, fun ε hε u hu => ?_⟩
  have hεI : ε ∈ Icc (-1 : ℝ) 1 := abs_le.1 (hε.trans hκ1)
  have hB := (h u hu).1
  refine ⟨hB, fun j => KRel.contMDiffOn_slice_prod (hΦ j) (ε, u),
    fun j p hp => hδ j ((ε, u), p) ⟨Metric.mem_thickening_iff.2
      ⟨((0, u), p), ⟨⟨rfl, hu⟩, hp⟩, by simpa [Prod.dist_eq, hδ0 j] using hε.trans_lt (hκδ j)⟩,
      mem_univ _, hp⟩,
    fun i j p hp p' hp' e => (hη i j ((ε, u), p) ⟨⟨hεI, hu⟩, hp⟩ ((ε, u), p') ⟨⟨hεI, hu⟩, hp'⟩
      (hε.trans hκη) (hε.trans hκη) rfl e).imp id fun e => (Prod.ext_iff.1 e).2,
    fun j => hwall j ε u hu, ?_⟩
  rw [Set.disjoint_left]
  rintro y ⟨i, s, t, ht, rfl⟩ hy
  obtain ⟨j, p, hp, hy⟩ := mem_iUnion.1 hy
  refine hρ (show ε ∈ Metric.ball 0 ρ by simpa using hε.trans_lt hκρ)
    ⟨(((ε, u), p), Int.fract s, t), mem_iUnion₂.2 ⟨i, j, ⟨⟨⟨hεI, hu⟩, hp⟩,
      ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, abs_le.1 ht⟩, ?_⟩, rfl⟩
  have hper : Function.Periodic (fun x => C u i (x, t)) 1 := fun x => hB.2.1 i x t
  show Φ j ((ε, u), p) = C u i (Int.fract s, t)
  rw [show C u i (Int.fract s, t) = C u i (s, t) by
    have := hper.sub_int_mul_eq ⌊s⌋ (x := s)
    rwa [mul_one] at this]
  exact hy

end Published3.Links.Tangles
