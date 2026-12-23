/-
A slab of the cube between two parallel squares.
-/
import Canon.Lemmas.Manifold3.ProductDiscExamples.Ends

/-!
# Slabs of the cube

Two parallel squares at the levels `1/4` and `3/4` of a coordinate of the cube leave a slab whose
closure they bound.  With the ends and a half open strip up to the first square marked, the slab
across the cube is a prism and the first square cannot be moved into the second; with the middle
level marked, the horizontal slab is no prism and the lower square cannot be moved into the upper.

## Main results

* `Manifold3.ProductDiscWitness.slab_facts`.
* `Manifold3.ProductDiscWitness.exists_prism_slab`.
* `Manifold3.ProductDiscWitness.not_isIsotopicInto_wall`,
  `Manifold3.ProductDiscWitness.not_isIsotopicInto_shelf`.
-/

namespace Manifold3.ProductDiscWitness

open Set TopManifold

/-- The square at the level `r` of the first coordinate. -/
def wall (r : ℝ) : Set Cube := {q | (q.1.1 : ℝ) = r}

/-- The square at the height `r`. -/
def shelf (r : ℝ) : Set Cube := {q | (q.2 : ℝ) = r}

/-- The ends and a half open strip that stops short of the wall at `1/4`. -/
def endsAndStrip : Set Cube :=
  ends (unitInterval × unitInterval) ∪ {q | (q.1.1 : ℝ) < 1 / 4 ∧ (q.1.2 : ℝ) = 1 / 2}

/-- The point `1/2` of the interval. -/
noncomputable def halfway : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The point `1/4` of the interval. -/
noncomputable def quarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

/-- The point `3/4` of the interval. -/
noncomputable def threeQuarters : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩

/-- A quarter is a limit from below. -/
theorem quarter_mem_closure : quarter ∈ closure (Iio quarter) := by
  have h : (0 : unitInterval) < quarter := by
    rw [← Subtype.coe_lt_coe]
    norm_num [quarter]
  rw [closure_Iio' (a := quarter) ⟨0, h⟩]
  exact self_mem_Iic

/-- Three quarters are a limit from above. -/
theorem threeQuarters_mem_closure : threeQuarters ∈ closure (Ioi threeQuarters) := by
  have h : threeQuarters < (1 : unitInterval) := by
    rw [← Subtype.coe_lt_coe]
    norm_num [threeQuarters]
  rw [closure_Ioi' (a := threeQuarters) ⟨1, h⟩]
  exact self_mem_Ici

/-- The middle of the interval: its closure, connectedness and frontier. -/
theorem middle_facts :
    IsPreconnected (Ioo quarter threeQuarters) ∧
      closure (Ioo quarter threeQuarters) = Icc quarter threeQuarters ∧
      frontier (Icc quarter threeQuarters) = {quarter, threeQuarters} := by
  have hlt : quarter < threeQuarters := Subtype.mk_lt_mk.2 (by norm_num)
  have hi : interior (Icc quarter threeQuarters) = Ioo quarter threeQuarters := by
    refine Subset.antisymm (fun s hs => ?_) (interior_maximal Ioo_subset_Icc_self isOpen_Ioo)
    refine ⟨(interior_subset hs).1.lt_of_ne fun h => ?_,
      (interior_subset hs).2.lt_of_ne fun h => ?_⟩
    · subst h
      obtain ⟨u, hu, hu'⟩ := mem_closure_iff.1 quarter_mem_closure _ isOpen_interior hs
      exact absurd (interior_subset hu).1 (not_le.2 hu')
    · subst h
      obtain ⟨u, hu, hu'⟩ := mem_closure_iff.1 threeQuarters_mem_closure _ isOpen_interior hs
      exact absurd (interior_subset hu).2 (not_le.2 hu')
  refine ⟨isPreconnected_Ioo, closure_Ioo hlt.ne, ?_⟩
  rw [isClosed_Icc.frontier_eq, hi, Icc_sdiff_Ioo_same hlt.le]

/-- **A slab between two levels of a coordinate**: it is a part into which the two levels cut the
cube, and they bound its closure. -/
theorem slab_facts (e : Cube ≃ₜ unitInterval × (unitInterval × unitInterval)) {a b : Set Cube}
    (ha : ∀ q, q ∈ a ↔ (e q).1 = quarter) (hb : ∀ q, q ∈ b ↔ (e q).1 = threeQuarters)
    {y : Cube} (hy : (e y).1 = halfway) :
    y ∉ ⋃₀ {a, b} ∧
      closure (connectedComponentIn (⋃₀ {a, b})ᶜ y) =
        e ⁻¹' (Icc quarter threeQuarters ×ˢ univ) ∧
      frontier (e ⁻¹' (Icc quarter threeQuarters ×ˢ univ)) = a ∪ b := by
  obtain ⟨hpre, hcl, hfr⟩ := middle_facts
  have hU : (⋃₀ {a, b})ᶜ = e ⁻¹' (({quarter, threeQuarters} : Set unitInterval)ᶜ ×ˢ univ) := by
    ext q
    simp [ha, hb]
  have hy' : y ∈ e ⁻¹' (Ioo quarter threeQuarters ×ˢ univ) :=
    ⟨show (e y).1 ∈ Ioo quarter threeQuarters from hy ▸
      ⟨Subtype.mk_lt_mk.2 (by norm_num), Subtype.mk_lt_mk.2 (by norm_num)⟩, trivial⟩
  have hcomp : connectedComponentIn (⋃₀ {a, b})ᶜ y =
      e ⁻¹' (Ioo quarter threeQuarters ×ˢ univ) := by
    rw [hU]
    refine Subset.antisymm (fun q hq => ⟨?_, trivial⟩)
      ((e.isPreconnected_preimage.2 (hpre.prod isPreconnected_univ)).subset_connectedComponentIn hy'
        (preimage_mono (prod_mono (fun s hs => ?_) subset_rfl)))
    · have hc : IsPreconnected ((fun q => (e q).1) '' connectedComponentIn
          (e ⁻¹' (({quarter, threeQuarters} : Set unitInterval)ᶜ ×ˢ univ)) y) :=
        isPreconnected_connectedComponentIn.image _ (by fun_prop)
      have hsub : (fun q => (e q).1) '' connectedComponentIn
          (e ⁻¹' (({quarter, threeQuarters} : Set unitInterval)ᶜ ×ˢ univ)) y ⊆
            ({quarter, threeQuarters} : Set unitInterval)ᶜ := by
        rintro _ ⟨z, hz, rfl⟩
        exact (connectedComponentIn_subset _ _ hz).1
      have hmid : halfway ∈ (fun q => (e q).1) '' connectedComponentIn
          (e ⁻¹' (({quarter, threeQuarters} : Set unitInterval)ᶜ ×ˢ univ)) y := by
        refine ⟨y, mem_connectedComponentIn ⟨?_, trivial⟩, hy⟩
        simp [hy, halfway, quarter, threeQuarters, Subtype.ext_iff]
        norm_num
      by_contra hout
      rcases not_and_or.1 hout with h | h
      · exact hsub (hc.Icc_subset (mem_image_of_mem _ hq) hmid
          ⟨not_lt.1 h, Subtype.mk_le_mk.2 (by norm_num)⟩) (Or.inl rfl)
      · exact hsub (hc.Icc_subset hmid (mem_image_of_mem _ hq)
          ⟨Subtype.mk_le_mk.2 (by norm_num), not_lt.1 h⟩) (Or.inr rfl)
    · rintro (rfl | rfl)
      · exact lt_irrefl _ hs.1
      · exact lt_irrefl _ hs.2
  refine ⟨fun h => ?_, ?_, ?_⟩
  · simp only [sUnion_insert, sUnion_singleton, mem_union, ha, hb, hy] at h
    rcases h with h | h <;>
      exact absurd (congrArg Subtype.val h) (by norm_num [halfway, quarter, threeQuarters])
  · rw [hcomp, ← e.preimage_closure, closure_prod_eq, closure_univ, hcl]
  · rw [← e.preimage_frontier, frontier_prod_univ_eq, hfr]
    ext q
    simp [ha, hb]

/-- The first coordinate first. -/
def across : Cube ≃ₜ unitInterval × (unitInterval × unitInterval) :=
  Homeomorph.prodAssoc _ _ _

/-- The height first. -/
def upward : Cube ≃ₜ unitInterval × (unitInterval × unitInterval) :=
  Homeomorph.prodComm _ _

/-- The wall at `1/4` is the first level across. -/
theorem mem_wall_quarter (q : Cube) : q ∈ wall (1 / 4) ↔ (across q).1 = quarter :=
  Subtype.coe_inj (a := q.1.1) (b := quarter)

/-- The wall at `3/4` is the second level across. -/
theorem mem_wall_threeQuarters (q : Cube) :
    q ∈ wall (3 / 4) ↔ (across q).1 = threeQuarters :=
  Subtype.coe_inj (a := q.1.1) (b := threeQuarters)

/-- The shelf at `1/4` is the first level upward. -/
theorem mem_shelf_quarter (q : Cube) : q ∈ shelf (1 / 4) ↔ (upward q).1 = quarter :=
  Subtype.coe_inj (a := q.2) (b := quarter)

/-- The shelf at `3/4` is the second level upward. -/
theorem mem_shelf_threeQuarters (q : Cube) :
    q ∈ shelf (3 / 4) ↔ (upward q).1 = threeQuarters :=
  Subtype.coe_inj (a := q.2) (b := threeQuarters)

/-- The slab across the cube, with the ends and the strip marked, is a prism. -/
theorem exists_prism_slab :
    ∃ g : Metric.closedBall (0 : ℂ) 1 × unitInterval → Cube, Topology.IsEmbedding g ∧
      range g = across ⁻¹' (Icc quarter threeQuarters ×ˢ univ) ∧
      ∀ p, g p ∈ endsAndStrip ↔ p.2 = 0 ∨ p.2 = 1 := by
  obtain ⟨s⟩ := exists_homeomorph_square
  let squash : unitInterval → unitInterval := fun u =>
    ⟨(1 + 2 * (u : ℝ)) / 4, by
      have := u.2.1
      positivity, by linarith [u.2.2]⟩
  have hval : ∀ u, (squash u : ℝ) = (1 + 2 * (u : ℝ)) / 4 := fun u => rfl
  let g : Metric.closedBall (0 : ℂ) 1 × unitInterval → Cube :=
    fun p => ((squash (s p.1).1, (s p.1).2), p.2)
  have hgc : Continuous g := by fun_prop
  refine ⟨g, (hgc.isClosedEmbedding fun p q h => ?_).isEmbedding, ?_, fun p => ?_⟩
  · have h1 := congrArg (fun r : Cube => (r.1.1 : ℝ)) h
    simp only [g, hval] at h1
    refine Prod.ext (s.injective (Prod.ext (Subtype.ext (by linarith)) ?_))
      (congrArg (fun r : Cube => r.2) h)
    exact congrArg (fun r : Cube => r.1.2) h
  · ext q
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨⟨?_, ?_⟩, trivial⟩ <;>
        refine Subtype.mk_le_mk.2 ?_ <;> linarith [(s p.1).1.2.1, (s p.1).1.2.2]
    · rintro ⟨⟨h1, h2⟩, -⟩
      have h1' : (1 : ℝ) / 4 ≤ q.1.1 := h1
      have h2' : (q.1.1 : ℝ) ≤ 3 / 4 := h2
      refine ⟨(s.symm (⟨(4 * (q.1.1 : ℝ) - 1) / 2, by linarith, by linarith⟩, q.1.2), q.2), ?_⟩
      refine Prod.ext (Prod.ext (Subtype.ext ?_) ?_) rfl
      · simp [g, hval]
        ring
      · simp [g]
  · refine ⟨fun h => ?_, fun h => Or.inl h⟩
    rcases h with h | ⟨h, -⟩
    · exact h
    · simp only [g, hval] at h
      linarith [(s p.1).1.2.1]

/-- The middle level between the shelves meets only in one piece, so their slab is no prism. -/
theorem not_prism_slab :
    ¬ ∃ g : Metric.closedBall (0 : ℂ) 1 × unitInterval → Cube, Topology.IsEmbedding g ∧
      range g = upward ⁻¹' (Icc quarter threeQuarters ×ˢ univ) ∧
      ∀ p, g p ∈ shelf (1 / 2) ↔ p.2 = 0 ∨ p.2 = 1 := by
  rintro ⟨g, hg, hr, hP⟩
  have hlevel : IsPreconnected (shelf (1 / 2)) := by
    have h : shelf (1 / 2) = univ ×ˢ {halfway} := by
      ext q
      simp [shelf, halfway, Subtype.ext_iff]
    exact h ▸ isPreconnected_univ.prod isPreconnected_singleton
  have hsub : shelf (1 / 2) ⊆ range g := fun q (hq : (q.2 : ℝ) = 1 / 2) => by
    rw [hr]
    refine ⟨⟨?_, ?_⟩, trivial⟩ <;>
      refine Subtype.mk_le_mk.2 ?_ <;> norm_num [hq]
  have hpre : IsPreconnected (g ⁻¹' shelf (1 / 2)) := by
    rw [← hg.isInducing.isPreconnected_image, image_preimage_eq_of_subset hsub]
    exact hlevel
  let o : Metric.closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
  have h01 := (hpre.image Prod.snd continuous_snd.continuousOn).Icc_subset
    (mem_image_of_mem Prod.snd ((hP (o, 0)).2 (Or.inl rfl)))
    (mem_image_of_mem Prod.snd ((hP (o, 1)).2 (Or.inr rfl)))
    (show halfway ∈ Icc 0 1 from ⟨unitInterval.nonneg', unitInterval.le_one'⟩)
  obtain ⟨p, hp, hp2⟩ := h01
  rcases (hP p).1 hp with h | h <;>
    exact absurd (congrArg Subtype.val (hp2.symm.trans h)) (by norm_num [halfway])

/-- The wall at `1/4` stays on the open end of the strip, so it does not move into the wall at
`3/4`. -/
theorem not_isIsotopicInto_wall :
    ¬ IsIsotopicInto endsAndStrip (wall (1 / 4)) (wall (3 / 4)) := by
  rintro ⟨h, -, -, hP, hsub⟩
  let q : Cube := ((quarter, halfway), halfway)
  have hcl : closure endsAndStrip ⊆
      ends (unitInterval × unitInterval) ∪ {q | (q.1.1 : ℝ) ≤ 1 / 4 ∧ (q.1.2 : ℝ) = 1 / 2} :=
    closure_minimal (union_subset_union_right _ fun x hx => ⟨hx.1.le, hx.2⟩)
      ((isClosed_ends _).union (by
        rw [ofPred_and]
        exact (isClosed_le (by fun_prop) continuous_const).inter
          (isClosed_eq (by fun_prop) continuous_const)))
  have hq : q ∈ closure endsAndStrip := by
    refine map_mem_closure (f := fun u : unitInterval => (((u, halfway), halfway) : Cube))
      (by fun_prop) quarter_mem_closure fun u hu => Or.inr ⟨?_, rfl⟩
    exact hu
  have hqP : q ∉ endsAndStrip := by
    rintro ((h | h) | ⟨h, -⟩)
    · exact absurd (congrArg Subtype.val h) (by norm_num [q, halfway])
    · exact absurd (congrArg Subtype.val h) (by norm_num [q, halfway])
    · exact lt_irrefl _ h
  have hmem : h 1 q ∈ closure endsAndStrip := by
    rw [← hP 1, ← (h 1).image_closure]
    exact mem_image_of_mem _ hq
  have hout : h 1 q ∉ endsAndStrip := by
    rw [← hP 1, (h 1).injective.mem_set_image]
    exact hqP
  have hat : ((h 1 q).1.1 : ℝ) = 3 / 4 :=
    hsub (mem_image_of_mem _ (show ((quarter : unitInterval) : ℝ) = 1 / 4 from rfl))
  rcases hcl hmem with h' | ⟨h', -⟩
  · exact hout (Or.inl h')
  · linarith

/-- The lower shelf stays below the marked middle level, so it does not move into the upper one. -/
theorem not_isIsotopicInto_shelf :
    ¬ IsIsotopicInto (shelf (1 / 2)) (shelf (1 / 4)) (shelf (3 / 4)) := by
  rintro ⟨h, hcont, h0, hP, hsub⟩
  let q : Cube := ((halfway, halfway), quarter)
  have hoff : ∀ t, h t q ∉ shelf (1 / 2) := fun t ht => by
    rw [← hP t, (h t).injective.mem_set_image] at ht
    exact absurd (show (quarter : ℝ) = 1 / 2 from ht) (by norm_num [quarter])
  have hc : Continuous fun t => ((h t q).2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp (hcont.comp (continuous_id.prodMk
      continuous_const)))
  have h1 : ((h 1 q).2 : ℝ) = 3 / 4 :=
    hsub (mem_image_of_mem _ (show ((quarter : unitInterval) : ℝ) = 1 / 4 from rfl))
  obtain ⟨t, -, ht⟩ := isPreconnected_univ.intermediate_value (mem_univ (0 : unitInterval))
    (mem_univ 1) hc.continuousOn (show (1 / 2 : ℝ) ∈ Icc ((h 0 q).2 : ℝ) ((h 1 q).2 : ℝ) by
      rw [h0, h1]
      constructor <;> norm_num [q, quarter])
  exact hoff t ht

end Manifold3.ProductDiscWitness
