/-
Pushing compact subsets of a topological manifold off the boundary.
-/
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.TopManifold.ProdRat
import Mathlib.Topology.UrysohnsLemma

/-!
# Compact subsets are pushed off the boundary

A topological manifold with boundary, compact or not, is deformed so that a given compact subset
ends in the interior, while interior points stay in the interior all the time.  The deformation is
a composition of finitely many slides along charts of the boundary.

## Main results

* `MixedLemmas.exists_push_off_boundary_of_isCompact`
-/

open Set Topology TopManifold
open scoped unitInterval

namespace MixedLemmas

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]

/-- **The slide along one chart of the boundary.**  It moves exactly the points over a
neighbourhood of a given boundary point, and those of the boundary into the interior. -/
theorem exists_push_of_isCollarChart [T2Space X] [LocallyCompactSpace X] {Y B W C : Set X}
    {c : X × ℝ → X} (h : IsCollarChart Y B W C c) (hW : IsOpen W) {x : X} (hx : x ∈ Y ∩ W) :
    ∃ G : C(X × I, X), (∀ z, G (z, 0) = z) ∧ (∀ z ∉ Y, ∀ s, G (z, s) ∉ Y) ∧
      (∀ z, G (z, 1) = z ∨ G (z, 1) ∉ Y) ∧ ∀ᶠ z in 𝓝[Y] x, G (z, 1) ∉ Y := by
  classical
  obtain ⟨ρ, hρx, hρW, -, hρ⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := x)) hW.isClosed_compl
    (disjoint_compl_right_iff_subset.2 (singleton_subset_iff.2 hx.2))
  set P : (X × ℝ) × I → X × I := fun q => (c q.1, q.2) with hP
  set D : Set ((X × ℝ) × I) := (B ×ˢ Icc (0 : ℝ) 1) ×ˢ univ with hD
  set lift : (X × ℝ) × I → X := fun q => c (q.1.1, max q.1.2 (q.2 * ρ q.1.1 / 2)) with hlift
  have hmem : ∀ {y : X} {r : ℝ} {s : I}, y ∈ B → r ∈ Icc (0 : ℝ) 1 →
      (y, max r (s * ρ y / 2)) ∈ B ×ˢ Icc (0 : ℝ) 1 := fun {y r s} hy hr =>
    ⟨hy, le_max_of_le_left hr.1, max_le hr.2 (by nlinarith [s.2.1, s.2.2, (hρ y).1, (hρ y).2])⟩
  set F : X × I → X := fun z =>
    if hz : ∃ q ∈ B ×ˢ Icc (0 : ℝ) 1, c q = z.1 then lift (hz.choose, z.2) else z.1 with hF
  have hFc : ∀ {q : X × ℝ} (s : I), q ∈ B ×ˢ Icc (0 : ℝ) 1 → F (c q, s) = lift (q, s) := by
    intro q s hq
    have hz : ∃ q' ∈ B ×ˢ Icc (0 : ℝ) 1, c q' = (c q, s).1 := ⟨q, hq, rfl⟩
    rw [hF]
    simp only [dif_pos hz]
    rw [h.injOn hz.choose_spec.1 hq hz.choose_spec.2]
  have hFr : ∀ {y : X} {r : ℝ} (s : I), (y, r) ∈ B ×ˢ Icc (0 : ℝ) 1 →
      F (c (y, r), s) = c (y, max r (s * ρ y / 2)) := fun s hq => hFc s hq
  have hFout : ∀ {z : X} {s : I}, (¬ ∃ q ∈ B ×ˢ Icc (0 : ℝ) 1, c q = z) → F (z, s) = z :=
    fun hz => dif_neg hz
  have hDc : IsCompact D := (h.isCompact.prod isCompact_Icc).prod isCompact_univ
  have hPc : ContinuousOn P D :=
    (h.continuousOn.comp continuous_fst.continuousOn fun _ hq => hq.1).prodMk
      continuous_snd.continuousOn
  have hliftc : ContinuousOn lift D :=
    h.continuousOn.comp (by fun_prop) fun q hq => hmem hq.1.1 hq.1.2
  have h1 : ContinuousOn F (P '' D) := continuousOn_image_of_isCompact hDc hPc
    (hliftc.congr fun q hq => hFc q.2 hq.1)
  have h2 : ContinuousOn F (Cᶜ ×ˢ univ) := by
    refine continuous_fst.continuousOn.congr ?_
    rintro ⟨z, s⟩ ⟨hz, -⟩
    by_cases hzr : ∃ q ∈ B ×ˢ Icc (0 : ℝ) 1, c q = z
    · obtain ⟨⟨y, r⟩, hq, rfl⟩ := hzr
      rw [hFr s hq]
      have hmax : max r (s * ρ y / 2) = r := by
        refine max_eq_left ?_
        by_cases hy : y ∈ W
        · have hr : r = 1 := le_antisymm hq.2.2
            (not_lt.1 fun h' => hz ((h.mem_iff _).2 ⟨y, ⟨hq.1, hy⟩, r, ⟨hq.2.1, h'⟩, rfl⟩))
          rw [hr]
          nlinarith [s.2.1, s.2.2, (hρ y).1, (hρ y).2]
        · rw [hρW hy]
          simpa using hq.2.1
      rw [hmax]
    · exact hFout hzr
  have hFcont : Continuous F := continuousOn_univ.1 ((h1.union_of_isClosed h2
    (hDc.image_of_continuousOn hPc).isClosed (h.isOpen.isClosed_compl.prod isClosed_univ)).mono
      (by
        rintro ⟨z, s⟩ -
        by_cases hz : z ∈ C
        · obtain ⟨y, hy, r, hr, rfl⟩ := (h.mem_iff z).1 hz
          exact Or.inl ⟨((y, r), s), ⟨⟨hy.1, Ico_subset_Icc_self hr⟩, trivial⟩, rfl⟩
        · exact Or.inr ⟨hz, trivial⟩))
  refine ⟨⟨F, hFcont⟩, fun z => ?_, fun z hz s (hs : F (z, s) ∈ Y) => ?_, fun z => ?_, ?_⟩
  · show F (z, 0) = z
    by_cases hzr : ∃ q ∈ B ×ˢ Icc (0 : ℝ) 1, c q = z
    · obtain ⟨⟨y, r⟩, hq, rfl⟩ := hzr
      rw [hFr 0 hq, max_eq_left (by simpa using hq.2.1)]
    · exact hFout hzr
  · by_cases hzr : ∃ q ∈ B ×ˢ Icc (0 : ℝ) 1, c q = z
    · obtain ⟨⟨y, r⟩, hq, rfl⟩ := hzr
      rw [hFr s hq] at hs
      have h0 := h.eq_zero y hq.1 _ (hmem hq.1 hq.2).2 hs
      obtain rfl : r = 0 := le_antisymm ((le_max_left _ _).trans h0.le) hq.2.1
      exact hz (by rw [h.map_zero y hq.1]; exact h.subset hq.1)
    · rw [hFout hzr] at hs
      exact hz hs
  · show F (z, 1) = z ∨ F (z, 1) ∉ Y
    by_cases hzr : ∃ q ∈ B ×ˢ Icc (0 : ℝ) 1, c q = z
    · obtain ⟨⟨y, r⟩, hq, rfl⟩ := hzr
      rw [hFr 1 hq]
      by_cases h0 : ρ y = 0
      · exact Or.inl (by rw [max_eq_left (by rw [h0]; simpa using hq.2.1)])
      · refine Or.inr fun hs => ?_
        have h2 := (le_max_right _ _).trans (h.eq_zero y hq.1 _ (hmem hq.1 hq.2).2 hs).le
        rw [Icc.coe_one, one_mul] at h2
        linarith [lt_of_le_of_ne (hρ y).1 (Ne.symm h0)]
    · exact Or.inl (hFout hzr)
  · have hpos : ∀ᶠ z in 𝓝 x, 0 < ρ z :=
      ρ.continuous.continuousAt.eventually
        (lt_mem_nhds (by rw [hρx (mem_singleton x)]; exact one_pos))
    filter_upwards [nhdsWithin_le_nhds hpos, nhdsWithin_le_nhds (hW.mem_nhds hx.2),
      self_mem_nhdsWithin] with z hz hzW hzY (hs : F (z, 1) ∈ Y)
    have hzB := h.inter_subset ⟨hzY, hzW⟩
    have hq : (z, (0 : ℝ)) ∈ B ×ˢ Icc (0 : ℝ) 1 := ⟨hzB, left_mem_Icc.2 zero_le_one⟩
    have h' := hFr 1 hq
    rw [h.map_zero z hzB] at h'
    rw [h'] at hs
    have h2 := (le_max_right _ _).trans (h.eq_zero z hzB _ (hmem hzB hq.2).2 hs).le
    rw [Icc.coe_one, one_mul] at h2
    linarith

/-- A topological manifold with boundary is locally compact. -/
theorem locallyCompactSpace_of_isTopologicalManifold (hX : IsTopologicalManifold n X) :
    LocallyCompactSpace X := by
  have := hX.2.1
  have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} :=
    isClosed_le continuous_const (by fun_prop)
  have : LocallyCompactSpace (EuclideanHalfSpace n) := hclosed.locallyCompactSpace
  have : WeaklyLocallyCompactSpace X := ⟨fun x => by
    obtain ⟨Φ, hΦ⟩ := hX.exists_halfSpace_chart x
    obtain ⟨K, hK, hc⟩ := exists_isCompact_mem_nhds_of_chart Φ hΦ
    exact ⟨K, hc, hK⟩⟩
  infer_instance

/-- **Compact subsets are pushed off the boundary.**  A manifold is deformed so that interior
points stay in the interior and a given compact subset ends there. -/
theorem exists_push_off_boundary_of_isCompact (hX : IsTopologicalManifold n X) {L : Set X}
    (hL : IsCompact L) :
    ∃ G : C(X × I, X), (∀ z, G (z, 0) = z) ∧ (∀ z ∉ boundary n X, ∀ s, G (z, s) ∉ boundary n X) ∧
      ∀ z ∈ L, G (z, 1) ∉ boundary n X := by
  have := hX.2.1
  have := locallyCompactSpace_of_isTopologicalManifold hX
  have hclosed := isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  suffices h : ∃ G : C(X × I, X), (∀ z, G (z, 0) = z) ∧
      (∀ z ∉ boundary n X, ∀ s, G (z, s) ∉ boundary n X) ∧
      (∀ z, G (z, 1) = z ∨ G (z, 1) ∉ boundary n X) ∧ ∀ z ∈ L, G (z, 1) ∉ boundary n X by
    obtain ⟨G, h0, h1, -, h2⟩ := h
    exact ⟨G, h0, h1, h2⟩
  refine hL.induction_on (p := fun L => ∃ G : C(X × I, X), (∀ z, G (z, 0) = z) ∧
      (∀ z ∉ boundary n X, ∀ s, G (z, s) ∉ boundary n X) ∧
      (∀ z, G (z, 1) = z ∨ G (z, 1) ∉ boundary n X) ∧ ∀ z ∈ L, G (z, 1) ∉ boundary n X)
    ⟨⟨Prod.fst, continuous_fst⟩, fun _ => rfl, fun _ hz _ => hz, fun _ => Or.inl rfl,
      fun _ h => h.elim⟩
    (fun L L' hLL' ⟨G, h0, h1, h2, h3⟩ => ⟨G, h0, h1, h2, fun z hz => h3 z (hLL' hz)⟩) ?_ ?_
  · rintro L L' ⟨G, h0, h1, h2, h3⟩ ⟨G', h0', h1', h2', h3'⟩
    refine ⟨⟨fun q => G' (G q, q.2), by fun_prop⟩, fun z => ?_, fun z hz s => h1' _ (h1 z hz s) s,
      fun z => ?_, fun z hz => ?_⟩
    · show G' (G (z, 0), 0) = z
      rw [h0', h0]
    · rcases h2 z with h | h
      · show G' (G (z, 1), 1) = z ∨ G' (G (z, 1), 1) ∉ _
        rw [h]
        exact h2' z
      · exact Or.inr (h1' _ h 1)
    · rcases hz with hz | hz
      · exact h1' _ (h3 z hz) 1
      · rcases h2 z with h | h
        · show G' (G (z, 1), 1) ∉ _
          rw [h]
          exact h3' z hz
        · exact h1' _ h 1
  · intro x _
    by_cases hx : x ∈ boundary n X
    · obtain ⟨B, W, C, c, hW, hxW, hc⟩ := exists_isCollarChart hX hx
      obtain ⟨G, h0, h1, h2, h3⟩ := exists_push_of_isCollarChart hc hW ⟨hx, hxW⟩
      refine ⟨{z | G (z, 1) ∉ boundary n X}, nhdsWithin_le_nhds ?_, G, h0, h1, h2, fun z hz => hz⟩
      filter_upwards [eventually_nhdsWithin_iff.1 h3] with z hz
      by_cases hzY : z ∈ boundary n X
      · exact hz hzY
      · exact h1 z hzY 1
    · exact ⟨(boundary n X)ᶜ, nhdsWithin_le_nhds (hclosed.isOpen_compl.mem_nhds hx),
        ⟨Prod.fst, continuous_fst⟩, fun _ => rfl, fun _ hz _ => hz, fun _ => Or.inl rfl,
        fun _ hz => hz⟩

end MixedLemmas
