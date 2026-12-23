import Canon.Lemmas.Topology.Conical.Folds.Basic

/-!
# The topology of open mapping cylinders

An open mapping cylinder of parts of finite-dimensional spaces is second countable.  Without the
points of a closed part of the target it is again an open mapping cylinder.

## Main results

* `Topology.Fold.IsOpenCylinder.secondCountableTopology`
* `Topology.Fold.IsOpenCylinder.of_isOpenEmbedding`: open parts of an open mapping cylinder.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Topology.Fold

variable {V V' S T : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [TopologicalSpace S] [TopologicalSpace T] {X₀ A₀ Z : Set V'} {X₁ U : Set V}
  {p : V → V'} {i₀ : X₀ → S} {i₁ : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) → S}

omit [NormedSpace ℝ V] [NormedSpace ℝ V'] in
/-- The points of `X₁ × (0, 1)` that are near a given open part of `X₀` form an open set. -/
theorem isOpen_setOf_near (hU : ∃ O, IsOpen O ∧ X₁ ∩ O = U) (hp : ContinuousOn p U) {O : Set V'}
    (hO : IsOpen O) (r : ℝ) : IsOpen {z : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) |
      z.1.1 ∈ U ∧ p z.1.1 ∈ O ∧ z.1.2 < r} := by
  obtain ⟨W, hW, rfl⟩ := hU
  obtain ⟨W', hW', h⟩ := continuousOn_iff'.1 hp O hO
  have he : {z : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) |
      z.1.1 ∈ X₁ ∩ W ∧ p z.1.1 ∈ O ∧ z.1.2 < r} =
        (fun z => (z.1.1, z.1.2)) ⁻¹' ((W ∩ W') ×ˢ Iio r) := by
    ext z
    have h₁ : z.1.1 ∈ X₁ ∩ W ∧ p z.1.1 ∈ O ↔ z.1.1 ∈ W ∩ W' :=
      ⟨fun h' => ⟨h'.1.2, (h.le ⟨h'.2, h'.1⟩).1⟩, fun h' =>
        ⟨⟨z.2.1, h'.1⟩, (h.ge ⟨h'.2, z.2.1, h'.1⟩).1⟩⟩
    exact and_assoc.symm.trans (and_congr_left fun _ => h₁)
  rw [he]
  exact ((hW.inter hW').prod isOpen_Iio).preimage (by fun_prop)

omit [NormedSpace ℝ V] [NormedSpace ℝ V'] in
/-- An open mapping cylinder is second countable. -/
theorem IsOpenCylinder.secondCountableTopology [SecondCountableTopology V]
    [SecondCountableTopology V'] (h : IsOpenCylinder X₀ X₁ U p i₀ i₁)
    (hU : ∃ O, IsOpen O ∧ X₁ ∩ O = U) (hp : ContinuousOn p U) : SecondCountableTopology S := by
  let N (q : Set V' × ℕ) : Set S := i₀ '' {y | y.1 ∈ q.1} ∪
    i₁ '' {z | z.1.1 ∈ U ∧ p z.1.1 ∈ q.1 ∧ z.1.2 < 1 / ((q.2 : ℝ) + 1)}
  let B : Set (Set S) := image i₁ '' TopologicalSpace.countableBasis _ ∪
    N '' (TopologicalSpace.countableBasis V' ×ˢ univ)
  have hN {q} (hq : IsOpen q.1) : IsOpen (N q) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ (⟨y, hy, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact (h.hasBasis y).mem_of_mem (i := (q.1, 1 / ((q.2 : ℝ) + 1)))
        ⟨hq.mem_nhds hy, by positivity⟩
    · exact mem_of_superset (h.isOpenEmbedding.isOpenMap.image_mem_nhds
        ((isOpen_setOf_near hU hp hq _).mem_nhds hz)) subset_union_right
  have hB : TopologicalSpace.IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun x O hx hO => ?_
    · rintro _ (⟨b, hb, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact h.isOpenEmbedding.isOpenMap _ (TopologicalSpace.isOpen_of_mem_countableBasis hb)
      · exact hN (TopologicalSpace.isOpen_of_mem_countableBasis hq.1)
    · by_cases hx' : x ∈ range i₁
      · obtain ⟨z, rfl⟩ := hx'
        obtain ⟨b, hb, hzb, hbO⟩ :=
          (TopologicalSpace.isBasis_countableBasis _).exists_subset_of_mem_open
            (show z ∈ i₁ ⁻¹' O from hx) (hO.preimage h.isOpenEmbedding.continuous)
        exact ⟨_, .inl ⟨b, hb, rfl⟩, mem_image_of_mem _ hzb, image_subset_iff.2 hbO⟩
      · obtain ⟨y, rfl⟩ := h.range_eq.ge hx'
        obtain ⟨O', ⟨h₁, h₂⟩, h₃⟩ := (h.hasBasis y).mem_iff.1 (hO.mem_nhds hx)
        obtain ⟨b, hb, hyb, hbO⟩ := (TopologicalSpace.isBasis_countableBasis V').mem_nhds_iff.1 h₁
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt h₂
        refine ⟨_, .inr ⟨(b, n), ⟨hb, trivial⟩, rfl⟩, .inl ⟨y, hyb, rfl⟩, Subset.trans ?_ h₃⟩
        exact union_subset_union (image_mono fun y hy => hbO hy) (image_mono fun z hz =>
          ⟨hz.1, hbO hz.2.1, hz.2.2.trans hn⟩)
  exact hB.secondCountableTopology ((TopologicalSpace.countable_countableBasis _).image _ |>.union
    (((TopologicalSpace.countable_countableBasis V').prod countable_univ).image _))

omit [NormedSpace ℝ V] [NormedSpace ℝ V'] in
/-- **An open mapping cylinder without a closed part of the target** is an open mapping cylinder. -/
theorem IsOpenCylinder.of_isOpenEmbedding (h : IsOpenCylinder X₀ X₁ U p i₀ i₁) (hp : MapsTo p U X₀)
    (hZ : IsClosed Z) (hA : X₀ ∩ Z = A₀) {ι : T → S} (hι : IsOpenEmbedding ι)
    {j₀ : (X₀ \ A₀ : Set V') → T} {j₁ : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) → T}
    (h₀ : ∀ x, ι (j₀ x) = i₀ ⟨x, x.2.1⟩) (h₁ : ∀ z, ι (j₁ z) = i₁ z)
    (hr : ∀ x, i₀ x ∈ range ι → x.1 ∉ A₀) :
    IsOpenCylinder (X₀ \ A₀) X₁ (U ∩ p ⁻¹' (X₀ \ A₀)) p j₀ j₁ where
  isOpenEmbedding := .of_comp _ hι ((funext h₁ : ι ∘ j₁ = i₁) ▸ h.isOpenEmbedding)
  injective x y e := by
    have := h.injective ((h₀ x).symm.trans ((congrArg ι e).trans (h₀ y)))
    exact Subtype.ext (Subtype.ext_iff.1 this :)
  range_eq := by
    refine Subset.antisymm ?_ fun t ht => ?_
    · rintro _ ⟨x, rfl⟩ ⟨z, e⟩
      exact h.range_eq.le ⟨_, rfl⟩ ⟨z, (h₁ z).symm.trans ((congrArg ι e).trans (h₀ x))⟩
    · obtain ⟨x, hx⟩ := h.range_eq.ge fun ⟨z, hz⟩ => ht ⟨z, hι.injective ((h₁ z).trans hz)⟩
      exact ⟨⟨x, x.2, hr x ⟨t, hx.symm⟩⟩, hι.injective ((h₀ _).trans hx)⟩
  hasBasis x := by
    have hx : x.1 ∉ Z := fun hx => x.2.2 (hA.le ⟨x.2.1, hx⟩)
    have hb := (h.hasBasis ⟨x, x.2.1⟩).comap ι
    rw [← h₀, ← hι.nhds_eq_comap] at hb
    refine hasBasis_iff.2 fun t => ⟨fun ht => ?_, fun ⟨O, hO, ht⟩ => ?_⟩
    · obtain ⟨O, hO, ht⟩ := hb.mem_iff.1 ht
      refine ⟨O, hO, Subset.trans ?_ ht⟩
      rintro _ (⟨y, hy, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact .inl ⟨_, hy, (h₀ y).symm⟩
      · exact .inr ⟨z, ⟨hz.1.1, hz.2⟩, (h₁ z).symm⟩
    · refine hb.mem_iff.2 ⟨(O.1 ∩ Zᶜ, O.2), ⟨inter_mem hO.1 (hZ.isOpen_compl.mem_nhds hx), hO.2⟩,
        Subset.trans ?_ ht⟩
      rintro w (⟨y, hy, e⟩ | ⟨z, hz, e⟩)
      · exact .inl ⟨⟨y, y.2, fun hy' => hy.2 (hA.ge hy').2⟩, hy.1,
          hι.injective ((h₀ _).trans e)⟩
      · exact .inr ⟨z, ⟨⟨hz.1, hp hz.1, fun hz' => hz.2.1.2 (hA.ge hz').2⟩, hz.2.1.1,
          hz.2.2⟩, hι.injective ((h₁ z).trans e)⟩

omit [NormedSpace ℝ V] [NormedSpace ℝ V'] in
/-- The part over an open part of the target is open. -/
theorem exists_isOpen_inter_preimage (hU : ∃ O, IsOpen O ∧ X₁ ∩ O = U) (hp : ContinuousOn p U)
    (hpX : MapsTo p U X₀) (hZ : IsClosed Z) (hA : X₀ ∩ Z = A₀) :
    ∃ O, IsOpen O ∧ X₁ ∩ O = U ∩ p ⁻¹' (X₀ \ A₀) := by
  obtain ⟨O, hO, rfl⟩ := hU
  obtain ⟨W, hW, h⟩ := continuousOn_iff'.1 hp Zᶜ hZ.isOpen_compl
  refine ⟨O ∩ W, hO.inter hW, Set.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · have hy' := h.ge ⟨hy.2.2, hy.1, hy.2.1⟩
    exact ⟨hy'.2, hpX hy'.2, fun h' => hy'.1 (hA.ge h').2⟩
  · exact ⟨hy.1.1, hy.1.2, (h.le ⟨fun h' => hy.2.2 (hA.le ⟨hy.2.1, h'⟩), hy.1⟩).1⟩

/-- Over an open part of the target the map is a finite covering as well. -/
theorem IsEvenAt.sdiff {m : ℕ} {x : V'} (h : IsEvenAt m X₀ U p x) (hZ : IsClosed Z)
    (hA : X₀ ∩ Z = A₀) (hx : x ∉ A₀) :
    IsEvenAt m (X₀ \ A₀) (U ∩ p ⁻¹' (X₀ \ A₀)) p x := by
  obtain ⟨a, v, k, σ, ha, hv, hva, ⟨O, hO, hOa⟩, ⟨q₀, rfl⟩, hσ, hσi, hσU⟩ := h
  have haX (q) : a q ∈ X₀ := (hOa.ge ⟨q, rfl⟩).1
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (ha.continuous.continuousAt.preimage_mem_nhds
    (hZ.isOpen_compl.mem_nhds fun h' => hx (hA.le ⟨haX q₀, h'⟩)))
  let β := OpenPartialHomeomorph.univBall q₀ r
  have hβ : ContDiff ℝ ∞ β := OpenPartialHomeomorph.contDiff_univBall
  have hs (q) : q ∈ β.source := by simp [β]
  have ht : β.target = Metric.ball q₀ r := OpenPartialHomeomorph.univBall_target _ hr
  have hβb (q) : β q ∈ Metric.ball q₀ r := ht ▸ β.map_source (hs q)
  have haA (q) : a (β q) ∈ X₀ \ A₀ := ⟨haX _, fun h' => hball (hβb q) (hA.ge h').2⟩
  refine ⟨a ∘ β, β.symm ∘ v, k, fun j => σ j ∘ β, ha.comp hβ, ?_, fun q => ?_, ?_,
    ⟨0, by simp [β]⟩, fun j => (hσ j).comp hβ, fun q => hσi _, fun y q => ?_⟩
  · refine OpenPartialHomeomorph.contDiffOn_univBall_symm.comp
      (hv.mono (range_comp_subset_range β a)) ?_
    rintro _ ⟨q, rfl⟩
    exact hva (β q) ▸ hβb q
  · simp [hva, β.left_inv (hs q)]
  · obtain ⟨u, hu, huv⟩ := continuousOn_iff'.1 hv.continuousOn _
      (Metric.isOpen_ball (x := q₀) (ε := r))
    refine ⟨O ∩ u, hO.inter hu, Set.ext fun y => ⟨fun hy => ?_, ?_⟩⟩
    · obtain ⟨q, rfl⟩ := hOa.le ⟨hy.1.1, hy.2.1⟩
      have hq : q ∈ Metric.ball q₀ r := hva q ▸ (huv.ge ⟨hy.2.2, q, rfl⟩).1
      exact ⟨β.symm q, congrArg a (β.right_inv (ht.ge hq))⟩
    · rintro ⟨q, rfl⟩
      refine ⟨haA q, (hOa.ge ⟨β q, rfl⟩).2, (huv.le ⟨?_, β q, rfl⟩).1⟩
      exact (congrArg (· ∈ Metric.ball q₀ r) (hva (β q))).mpr (hβb q)
  · refine Iff.trans ?_ (hσU y (β q))
    exact ⟨fun h' => ⟨h'.1.1, h'.2⟩, fun h' =>
      ⟨⟨h'.1, show p y ∈ X₀ \ A₀ from h'.2.symm ▸ haA q⟩, h'.2⟩⟩

end Topology.Fold

end
