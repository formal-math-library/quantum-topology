/-
Surgery along a disc turns properly embedded surfaces into properly embedded surfaces.
-/
import Canon.Published5.DiscSurgery
import Canon.TopManifold.Witnesses.ClosedSurface
import Canon.Lemmas.TopManifold.FullDimensionClopen
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The surface after surgery along a disc

In coordinates near the disc the new surface consists of two cups: the parts of the cylinder above
height `1` and below height `-1`, each closed by a unit disc.  A cup is locally the boundary of a
convex body, so it is locally flat.

## Main results

* `Published5.mem_surgered_iff`: the new surface in coordinates.
* `Published5.isProperSubmanifold_surgery`: it is a properly embedded surface.
-/

open Set Topology Metric TopManifold

namespace Published5

variable {M : Type*} [TopologicalSpace M] {S D S' : Set M} {e : ℂ × ℝ → M}

theorem IsDiscChart.mem_iff (h : IsDiscChart S D e) (p : ℂ × ℝ) : e p ∈ S ↔ ‖p.1‖ = 1 := by
  change p ∈ e ⁻¹' S ↔ _
  rw [h.2.2]
  rfl

theorem IsDiscChart.mem_disc_iff (h : IsDiscChart S D e) (p : ℂ × ℝ) :
    e p ∈ D ↔ ‖p.1‖ ≤ 1 ∧ p.2 = 0 := by
  rw [← h.2.1, h.1.injective.mem_set_image]
  rfl

/-- The surface after surgery in the coordinates `e`. -/
def surgered (S : Set M) (e : ℂ × ℝ → M) : Set M :=
  S \ e '' {p | |p.2| < 1} ∪ e '' {p | ‖p.1‖ ≤ 1 ∧ |p.2| = 1}

/-- The two cups: the cylinder above height `1` and below height `-1`, closed by discs. -/
def cups : Set (ℂ × ℝ) := {p | ‖p.1‖ = 1 ∧ 1 ≤ |p.2| ∨ ‖p.1‖ ≤ 1 ∧ |p.2| = 1}

/-- Near the disc the new surface consists of the cups. -/
theorem mem_surgered_iff (h : IsDiscChart S D e) (p : ℂ × ℝ) : e p ∈ surgered S e ↔ p ∈ cups := by
  simp only [surgered, cups, mem_union, mem_sdiff, h.1.injective.mem_set_image, h.mem_iff,
    mem_ofPred_eq, not_lt]

/-- Away from the disc nothing changes. -/
theorem mem_surgered_of_notMem (h : IsDiscChart S D e) {w : M}
    (hw : w ∉ e '' (closedBall 0 1 ×ˢ Icc (-1) 1)) : w ∈ surgered S e ↔ w ∈ S := by
  constructor
  · rintro (h | ⟨p, ⟨hp, hp'⟩, rfl⟩)
    · exact h.1
    · exact (hw ⟨p, ⟨by simpa using hp, abs_le.1 hp'.le⟩, rfl⟩).elim
  · refine fun hS => Or.inl ⟨hS, ?_⟩
    rintro ⟨p, hp, rfl⟩
    have hp : |p.2| < 1 := hp
    exact hw ⟨p, ⟨by simpa using ((h.mem_iff p).1 hS).le, abs_le.1 hp.le⟩, rfl⟩

/-- Surgery along a disc turns closed sets into closed sets. -/
theorem isClosed_surgery [T2Space M] (hS : IsClosed S) (h : IsDiscSurgery S D S') :
    IsClosed S' := by
  obtain ⟨e, he, rfl⟩ := h
  refine (hS.sdiff (he.1.isOpenMap _
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const))).union ?_
  refine (IsCompact.image (((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset ?_ fun q hq => ?_)
      he.1.continuous).isClosed
  · exact (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      (isClosed_eq (continuous_abs.comp continuous_snd) continuous_const)
  · exact ⟨by simpa using hq.1, abs_le.1 hq.2.le⟩

/-- A homeomorphism of `ℂ × ℝ` with `ℝ³` that carries the boundary of a solid cylinder onto the unit
sphere. -/
theorem exists_homeomorph_frontier {a b : ℝ} (hab : a < b) :
    ∃ g : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3),
      g '' frontier (closedBall (0 : ℂ) 1 ×ˢ Icc a b) = sphere 0 1 := by
  let L : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hconv : Convex ℝ (closedBall (0 : ℂ) 1 ×ˢ Icc a b) :=
    (convex_closedBall 0 1).prod (convex_Icc a b)
  have hint : (interior (closedBall (0 : ℂ) 1 ×ˢ Icc a b)).Nonempty := by
    rw [interior_prod_eq, interior_closedBall _ one_ne_zero, interior_Icc]
    exact ⟨(0, (a + b) / 2), by simp, by constructor <;> linarith⟩
  have hcomp : IsCompact (closedBall (0 : ℂ) 1 ×ˢ Icc a b) :=
    (isCompact_closedBall 0 1).prod isCompact_Icc
  obtain ⟨h, -, -, hh⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := L '' (closedBall (0 : ℂ) 1 ×ˢ Icc a b)) (hconv.linear_image L.toLinearEquiv.toLinearMap)
    (by
      have := L.toHomeomorph.image_interior (closedBall (0 : ℂ) 1 ×ˢ Icc a b)
      change (interior (L.toHomeomorph '' _)).Nonempty
      rw [← this]
      exact hint.image _)
    (hcomp.image L.continuous).isBounded
  refine ⟨L.toHomeomorph.trans h, ?_⟩
  rw [← hh]
  have := L.toHomeomorph.image_frontier (closedBall (0 : ℂ) 1 ×ˢ Icc a b)
  change (h ∘ L.toHomeomorph) '' _ = h '' frontier (L.toHomeomorph '' _)
  rw [← this, image_comp]

/-- The boundary of a solid cylinder is locally flat. -/
theorem hasFlatChartAt_frontier {a b : ℝ} (hab : a < b) {p : ℂ × ℝ}
    (hp : p ∈ frontier (closedBall (0 : ℂ) 1 ×ˢ Icc a b)) :
    HasFlatChartAt 3 2 (frontier (closedBall (0 : ℂ) 1 ×ˢ Icc a b)) p := by
  obtain ⟨g, hg⟩ := exists_homeomorph_frontier hab
  have hgp : g p ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := hg ▸ ⟨p, hp, rfl⟩
  have h := hasFlatChartAt_of_bicollar (k := 2) (isOpenEmbedding_sphereCollar 2) ⟨g p, hgp⟩
  rw [range_sphereCollar_zero,
    show sphereCollar 2 (⟨g p, hgp⟩, 0) = g p by simp [sphereCollar]] at h
  have := h.image_homeomorph g.symm
  rwa [g.symm_apply_apply, ← hg, ← image_comp, g.symm_comp_self, image_id] at this

/-- The boundary of a solid cylinder: its side, its bottom and its top. -/
theorem mem_frontier_iff {a b : ℝ} (hab : a < b) (p : ℂ × ℝ) :
    p ∈ frontier (closedBall (0 : ℂ) 1 ×ˢ Icc a b) ↔
      ‖p.1‖ = 1 ∧ a ≤ p.2 ∧ p.2 ≤ b ∨ ‖p.1‖ ≤ 1 ∧ (p.2 = a ∨ p.2 = b) := by
  rw [frontier_prod_eq, frontier_closedBall _ one_ne_zero, frontier_Icc hab.le,
    isClosed_closedBall.closure_eq, isClosed_Icc.closure_eq]
  simp only [mem_union, mem_prod, mem_closedBall, dist_zero_right, mem_insert_iff,
    mem_singleton_iff, mem_sphere, mem_Icc]
  tauto

/-- The cups are locally flat. -/
theorem hasFlatChartAt_cups {p : ℂ × ℝ} (hp : p ∈ cups) : HasFlatChartAt 3 2 cups p := by
  have key : ∀ p : ℂ × ℝ, p ∈ cups → 0 < p.2 → HasFlatChartAt 3 2 cups p := by
    intro p hp h0
    have hp1 : 1 ≤ p.2 := by
      rcases hp with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [abs_of_pos h0] at h
      · exact h
      · exact h.ge
    have hab : 1 < p.2 + 1 := by linarith
    refine (hasFlatChartAt_frontier hab ((mem_frontier_iff hab p).2 ?_)).of_inter_eq
      (W := {q | 0 < q.2 ∧ q.2 < p.2 + 1}) ?_ ⟨h0, by linarith⟩ ?_
    · rcases hp with ⟨h, -⟩ | ⟨h, h'⟩
      · exact Or.inl ⟨h, hp1, by linarith⟩
      · rw [abs_of_pos h0] at h'
        exact Or.inr ⟨h, Or.inl h'⟩
    · exact (isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)
    · ext q
      refine and_congr_left fun hq => ?_
      rw [mem_frontier_iff hab]
      change _ ↔ _ ∨ _
      rw [abs_of_pos hq.1]
      have := hq.2.ne
      have := hq.2.le
      tauto
  rcases lt_trichotomy p.2 0 with h | h | h
  · let g : ℂ × ℝ ≃ₜ ℂ × ℝ := (Homeomorph.refl ℂ).prodCongr (Homeomorph.neg ℝ)
    have hg : g '' cups = cups := by
      ext q
      constructor
      · rintro ⟨q, hq, rfl⟩
        simpa [cups, g] using hq
      · intro hq
        exact ⟨(q.1, - q.2), by simpa [cups] using hq, by simp [g]⟩
    have := (key (p.1, - p.2) (by simpa [cups] using hp) (by simpa using h)).image_homeomorph g
    rwa [hg, show g (p.1, - p.2) = p by simp [g]] at this
  · exfalso
    rcases hp with ⟨-, h'⟩ | ⟨-, h'⟩ <;> rw [h, abs_zero] at h' <;> linarith
  · exact key p hp h

/-- **Surgery along a disc turns a properly embedded surface into a properly embedded surface.** -/
theorem isProperSubmanifold_surgery [T2Space M] (hS : IsProperSubmanifold 3 2 S)
    (h : IsDiscSurgery S D S') : IsProperSubmanifold 3 2 S' := by
  obtain ⟨e, he, rfl⟩ := h
  change IsProperSubmanifold 3 2 (surgered S e)
  refine ⟨hS.1, isClosed_surgery hS.2.1 ⟨e, he, rfl⟩, fun w hw => ?_⟩
  by_cases hwe : w ∈ range e
  · obtain ⟨p, rfl⟩ := hwe
    refine Or.inl (HasFlatChartAt.of_isOpenEmbedding he.1 ?_)
    rw [show e ⁻¹' surgered S e = cups from ext (mem_surgered_iff he)]
    exact hasFlatChartAt_cups ((mem_surgered_iff he p).1 hw)
  · have hK : IsClosed (e '' (closedBall 0 1 ×ˢ Icc (-1) 1)) :=
      (((isCompact_closedBall 0 1).prod isCompact_Icc).image he.1.continuous).isClosed
    have hwK : w ∈ (e '' (closedBall 0 1 ×ˢ Icc (-1) 1))ᶜ := fun ⟨p, _, hp⟩ => hwe ⟨p, hp⟩
    have hd : S ∩ (e '' (closedBall 0 1 ×ˢ Icc (-1) 1))ᶜ =
        surgered S e ∩ (e '' (closedBall 0 1 ×ˢ Icc (-1) 1))ᶜ :=
      ext fun v => and_congr_left fun hv => (mem_surgered_of_notMem he hv).symm
    exact (hS.2.2 w ((mem_surgered_of_notMem he hwK).1 hw)).imp
      (fun h => h.of_inter_eq hK.isOpen_compl hwK hd) fun h => h.of_inter_eq hK.isOpen_compl hwK hd

end Published5
