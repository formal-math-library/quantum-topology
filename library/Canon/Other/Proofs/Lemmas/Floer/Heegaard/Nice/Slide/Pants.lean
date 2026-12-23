import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Examples.PlanePants
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Curve
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Parallel
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.PantsModel
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.FibreHomeomorph

/-!
# The pants of a band slide

At a site the image of the strip outside the model loops is a pair of pants bounded by the
parallel of the circle that is slid, the circle over which it is slid and the new circle.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.SlideSite.nonempty_homeomorph_pantsImage`;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.image_manifoldBoundary_pantsImage`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Canon.Floer.Heegaard.Slide

variable {r δ : ℝ}

/-- Outside the insides of the loops the strip lies in the domain of a site. -/
theorem pants_subset (hr : 0 < r) (hr' : r ≤ 1 / 8) : pants r δ ⊆ bridgeDomain r := by
  rintro q ⟨-, hq⟩
  by_cases h1 : q.2 < 1
  · exact Or.inl h1
  by_cases h2 : 2 < q.2
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  by_contra hn
  simp only [not_exists, not_lt] at hn
  obtain ⟨hh, hl⟩ := loopHigh_eq_of_forall hr hr' fun n => (by linarith [hn n] : r / 2 ≤ |q.1 - n|)
  exact hq ⟨by rw [hl]; linarith, by rw [hh]; linarith⟩

/-- The open holes have period one. -/
theorem add_int_mem_openHole {x y : ℝ} (n : ℤ) :
    ((x + n, y) : ℝ × ℝ) ∈ openHole r ↔ (x, y) ∈ openHole r := by
  simp [openHole, loopHigh_add_int, loopLow_add_int]

/-- A point of the pants is brought into one period by the integral part. -/
theorem fract_mem_pantsPeriod {q : ℝ × ℝ} (hq : q ∈ pants r δ) :
    (Int.fract q.1, q.2) ∈ pantsPeriod r δ := by
  refine ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hq.1, fun h => hq.2 ?_⟩
  rw [show q = (Int.fract q.1 + ⌊q.1⌋, q.2) by rw [Int.fract_add_floor]]
  exact (add_int_mem_openHole _).2 h

end Canon.Floer.Heegaard.Slide

namespace Canon.Floer.Heegaard.CurveSystem.SlideSite

open Slide
open Examples (complexToE2)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k} {o : ManifoldOrientation (𝓡 2) S}
  (site : H.SlideSite o) {δ : ℝ}

/-- Two points of a site agree when they differ by an integer along the circles. -/
theorem map_eq_map_iff {p q : ℝ × ℝ} (hp : p ∈ bridgeDomain site.width)
    (hq : q ∈ bridgeDomain site.width) :
    site.map p = site.map q ↔ p.2 = q.2 ∧ ∃ n : ℤ, q.1 = p.1 + n := by
  refine ⟨site.injective_mod p hp q hq, fun ⟨hy, n, hn⟩ => ?_⟩
  rw [show q = (p.1 + n, p.2) from Prod.ext hn hy.symm, site.map_add_int]

/-- The pants: the image of the strip outside the insides of the loops. -/
def pantsImage (δ : ℝ) : Set S := site.map '' pants site.width δ

/-- The pants lie in the domain of the site. -/
theorem pants_subset_bridgeDomain : pants site.width δ ⊆ bridgeDomain site.width :=
  pants_subset site.width_pos site.width_le

/-- The pants in the surface are the image of one period. -/
theorem pantsImage_eq : site.pantsImage δ = site.map '' pantsPeriod site.width δ := by
  refine Subset.antisymm ?_ (image_mono fun q hq => hq.2)
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨_, fract_mem_pantsPeriod hq, by
    rw [← site.map_add_int (Int.fract q.1) q.2 ⌊q.1⌋, Int.fract_add_floor]⟩

/-- A site is continuous on one period of the pants. -/
theorem continuousOn_map_pantsPeriod : ContinuousOn site.map (pantsPeriod site.width δ) :=
  site.continuousOn_map.mono fun _ hq => site.pants_subset_bridgeDomain hq.2

variable [T2Space S]

omit [T2Space S] in
/-- The pants in the surface are compact. -/
theorem isCompact_pantsImage : IsCompact (site.pantsImage δ) :=
  site.pantsImage_eq ▸
    (isCompact_pantsPeriod site.width_le).image_of_continuousOn site.continuousOn_map_pantsPeriod

/-- One period of the pants, closed up, is the model pants of the plane. -/
theorem exists_homeomorph_planePants (hδ : 0 < δ) :
    ∃ e : site.pantsImage δ ≃ₜ Examples.planePants, ∀ q (hq : q ∈ pantsPeriod site.width δ),
      (e ⟨site.map q, mem_image_of_mem _ hq.2⟩ : Examples.E2) =
        complexToE2 (pantsMap site.width δ q) := by
  obtain ⟨e, he⟩ := exists_homeomorph_image_of_fibres (isCompact_pantsPeriod site.width_le)
    site.continuousOn_map_pantsPeriod (continuousOn_pantsMap site.width_pos site.width_le hδ)
    fun p hp q hq => (site.map_eq_map_iff (site.pants_subset_bridgeDomain hp.2)
      (site.pants_subset_bridgeDomain hq.2)).trans
        (pantsMap_eq_iff site.width_pos site.width_le hδ hp hq).symm
  refine ⟨(Homeomorph.setCongr site.pantsImage_eq).trans (e.trans ((Homeomorph.setCongr
    (image_pantsMap site.width_pos site.width_le hδ)).trans
      Examples.planePantsHomeomorph.symm)), fun q hq => ?_⟩
  exact congrArg complexToE2 (he q hq)

/-- The pants in the surface are a pair of pants. -/
theorem nonempty_homeomorph_pantsImage (hδ : 0 < δ) :
    Nonempty (site.pantsImage δ ≃ₜ discWithHoles 2) := by
  obtain ⟨e, -⟩ := site.exists_homeomorph_planePants hδ
  exact ⟨e.trans Examples.planePantsHomeomorph⟩

/-- The three circles of the pants. -/
theorem image_manifoldBoundary_pantsImage (hδ : 0 < δ) :
    Subtype.val '' manifoldBoundary 2 (site.pantsImage δ) =
      H.beta site.over ∪ range (fun x => site.map (x, -δ)) ∪ site.slidCircle := by
  obtain ⟨e, he⟩ := site.exists_homeomorph_planePants hδ
  have hr := site.width_pos
  have hr' := site.width_le
  have hcentre : ∀ (z c : ℂ) (R : ℝ), complexToE2 z ∈ Metric.sphere (complexToE2 c) R ↔
      z ∈ Metric.sphere c R := fun z c R => by simp [← map_sub]
  have hcircle : ∀ q, q ∈ pantsPeriod site.width δ → (complexToE2 (pantsMap site.width δ q) ∈
      Metric.sphere (Examples.holeCentre 0) 1 ∪ Metric.sphere (Examples.holeCentre 1) 1 ∪
        Metric.sphere (0 : Examples.E2) 8 ↔
      q.2 = -δ ∨ (q.1 ∈ Icc (site.width / 4) (1 - site.width / 4) ∧
        (q.2 = loopHigh site.width q.1 ∨ q.2 = loopLow site.width q.1)) ∨ q.2 = 3) := fun q hq => by
    obtain ⟨h1, h2, h3⟩ := pantsMap_mem_spheres_iff hr hr' hδ hq
    rw [← h1, ← h2, ← h3]
    simp only [mem_union, Examples.holeCentre, or_assoc]
    rw [hcentre, hcentre, ← map_zero complexToE2, hcentre]
    norm_num
  have hmem : ∀ q (hq : q ∈ pantsPeriod site.width δ),
      site.map q ∈ Subtype.val '' manifoldBoundary 2 (site.pantsImage δ) ↔
      q.2 = -δ ∨ (q.1 ∈ Icc (site.width / 4) (1 - site.width / 4) ∧
        (q.2 = loopHigh site.width q.1 ∨ q.2 = loopLow site.width q.1)) ∨ q.2 = 3 := fun q hq => by
    rw [← hcircle q hq, ← Examples.image_manifoldBoundary_planePants]
    constructor
    · rintro ⟨p, hp, hpq⟩
      refine ⟨e p, (image_manifoldBoundary e).subset ⟨p, hp, rfl⟩, ?_⟩
      rw [show p = ⟨site.map q, mem_image_of_mem _ hq.2⟩ from Subtype.ext hpq, he q hq]
    · rintro ⟨p, hp, hpq⟩
      refine ⟨⟨site.map q, mem_image_of_mem _ hq.2⟩, ?_, rfl⟩
      rw [← image_manifoldBoundary e] at hp
      obtain ⟨p', hp', rfl⟩ := hp
      rwa [← e.injective (Subtype.ext (hpq.trans (he q hq).symm))]
  have hline : ∀ c : ℝ, c = -δ ∨ c = 3 → ∀ x, (Int.fract x, c) ∈ pantsPeriod site.width δ :=
    fun c hc x => by
      refine ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_, fun h => ?_⟩
      · rcases hc with rfl | rfl <;> constructor <;> linarith
      · have := (loopLow_mem_Icc hr (Int.fract x)).1
        have := (loopHigh_mem_Icc hr (Int.fract x)).2
        rcases hc with rfl | rfl <;> linarith [h.1, h.2]
  ext z
  constructor
  · intro hz
    obtain ⟨p, -, hp⟩ := id hz
    obtain ⟨q, hq, rfl⟩ : z ∈ site.map '' pantsPeriod site.width δ :=
      site.pantsImage_eq ▸ hp ▸ p.2
    rcases (hmem q hq).1 hz with h | ⟨hx, h⟩ | h
    · exact Or.inl (Or.inr ⟨q.1, by rw [← h]⟩)
    · refine Or.inr ((site.mem_slidCircle_iff (site.pants_subset_bridgeDomain hq.2)).2 ⟨0, ?_⟩)
      exact (exists_loop_eq_sub_int_iff hr hr' (by simpa using hx)).2 h
    · refine Or.inl (Or.inl ?_)
      rw [show q = (q.1, 3) from Prod.ext rfl h]
      exact site.map_mem_beta_over
  · rintro ((hz | ⟨x, rfl⟩) | hz)
    · rw [← site.range_over] at hz
      obtain ⟨x, rfl⟩ := hz
      show site.map (x, 3) ∈ _
      rw [← Int.fract_add_floor x, site.map_add_int]
      exact (hmem _ (hline 3 (Or.inr rfl) x)).2 (Or.inr (Or.inr rfl))
    · show site.map (x, -δ) ∈ _
      rw [← Int.fract_add_floor x, site.map_add_int]
      exact (hmem _ (hline (-δ) (Or.inl rfl) x)).2 (Or.inl rfl)
    · obtain ⟨u, rfl⟩ := hz
      set s := 2 * π * u
      have hx := loopX_mem_Icc hr' s
      have hh := (exists_loop_eq_sub_int_iff hr hr' (x := loopX site.width s)
        (y := loopY site.width s) (n := 0) (by simpa using hx)).1 ⟨s, by simp [loop]⟩
      obtain ⟨h1, h2⟩ := loopY_mem_Icc site.width s
      refine (hmem (loop site.width s) ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun h => ?_⟩).2
        (Or.inr (Or.inl ⟨hx, hh⟩))
      · show 0 ≤ loopX site.width s; linarith [hx.1]
      · show loopX site.width s ≤ 1; linarith [hx.2]
      · show -δ ≤ loopY site.width s; linarith
      · show loopY site.width s ≤ 3; linarith
      · rcases hh with hh | hh
        · exact (show loopY site.width s < loopHigh site.width _ from h.2).ne hh
        · exact (show loopLow site.width _ < loopY site.width s from h.1).ne' hh

omit [T2Space S] in
/-- The pants miss the base points. -/
theorem base_notMem_pantsImage (i : Fin k) : H.base i ∉ site.pantsImage δ :=
  fun h => site.base_notMem i (image_mono site.pants_subset_bridgeDomain h)

omit [T2Space S] in
/-- The pants miss the other beta circles. -/
theorem disjoint_pantsImage_beta (hd : Pairwise (Disjoint on H.beta)) {l : Fin m}
    (hs : l ≠ site.src) (ho : l ≠ site.over) : Disjoint (site.pantsImage δ) (H.beta l) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ hl
  rcases (site.beta_iff q (site.pants_subset_bridgeDomain hq)).1 (mem_iUnion.2 ⟨l, hl⟩) with h | h
  · refine Set.disjoint_left.1 (hd hs) hl ?_
    rw [show q = (q.1, 0) from Prod.ext rfl h]
    exact site.map_mem_beta_src
  · refine Set.disjoint_left.1 (hd ho) hl ?_
    rw [show q = (q.1, 3) from Prod.ext rfl h]
    exact site.map_mem_beta_over

end Canon.Floer.Heegaard.CurveSystem.SlideSite

end
