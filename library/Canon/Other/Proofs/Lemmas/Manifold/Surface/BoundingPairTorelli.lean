import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandDisplacement
import Canon.Other.Proofs.Lemmas.Manifold.Loop.CycleClass
import Canon.Other.Proofs.Lemmas.Manifold.SubsurfaceInterior
import Canon.Other.Proofs.Manifold.Surface.BoundingPair

/-!
# Bounding pair maps lie in the Torelli group

A bounding pair map changes the value of a character of paths in the complement of the marked
points by the increment of a function, which on the two bands is the value of a track and elsewhere
the value of the first core on the subsurface and `1` off it. So it does not change the values of
loops, and acts as the identity on first homology of the complement of the marked points.

## Main results

* `Canon.IsBoundingPair.value_map_loop`: the values of loops do not change;
* `Canon.IsBoundingPair.homologyClass_map`: the classes of loops in first homology do not change.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology
open Path.Homotopic (Quotient)

namespace Canon.IsBoundingPair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {P : Set M} {h : ℕ} {a b : ℝ × ℝ → M}

/-- The bounding pair map as a map of the complement of the marked points to itself. -/
def complMap (hab : IsBoundingPair o P h a b) : C(↥Pᶜ, ↥Pᶜ) :=
  ⟨fun x => ⟨(hab.map : M ≃ₜ M) x, fun hx => x.2 (by
      obtain ⟨y, hy, e⟩ : ((hab.map : M ≃ₜ M) x : M) ∈ (hab.map : M ≃ₜ M) '' P := by
        rw [hab.map.2.2.2]
        exact hx
      rwa [← (hab.map : M ≃ₜ M).injective e])⟩,
    ((hab.map : M ≃ₜ M).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The first band lies in the complement of the marked points. -/
lemma subset_compl_left (hab : IsBoundingPair o P h a b) : range a ⊆ Pᶜ :=
  subset_compl_iff_disjoint_right.2 hab.disjoint_left_marked

/-- The second band lies in the complement of the marked points. -/
lemma subset_compl_right (hab : IsBoundingPair o P h a b) : range b ⊆ Pᶜ :=
  subset_compl_iff_disjoint_right.2 hab.disjoint_right_marked

/-- The map moves the first band forwards by the step. -/
lemma complMap_left (hab : IsBoundingPair o P h a b) (q : ℝ × ℝ) :
    hab.complMap (Band.point hab.subset_compl_left q) =
      Band.point hab.subset_compl_left (q.1 + Band.step q.2, q.2) := by
  refine Subtype.ext ?_
  show Band.twist a 1 (Band.twist b (-1) (a q)) = a (q.1 + Band.step q.2, q.2)
  rw [Band.twist_of_notMem (disjoint_left.1 hab.disjoint (mem_range_self q)),
    Band.twist_apply hab.isBand_left]
  simp [Band.shear]

/-- The map moves the second band backwards by the step, that is forwards by one turn less the
step. -/
lemma complMap_right (hab : IsBoundingPair o P h a b) (q : ℝ × ℝ) :
    hab.complMap (Band.point hab.subset_compl_right q) =
      Band.point hab.subset_compl_right (q.1 + (1 - Band.step q.2), q.2) := by
  refine Subtype.ext ?_
  show Band.twist a 1 (Band.twist b (-1) (b q)) = b (q.1 + (1 - Band.step q.2), q.2)
  rw [Band.twist_apply hab.isBand_right, Band.twist_of_notMem
      (disjoint_right.1 hab.disjoint (mem_range_self _))]
  show b (q.1 + (-1 : ℤ) * Band.step q.2, q.2) = _
  rw [show q.1 + (1 - Band.step q.2) = q.1 + (-1 : ℤ) * Band.step q.2 + ((1 : ℤ) : ℝ) by
    push_cast; ring, hab.isBand_right.apply_add_int]

variable {G : Type} [CommGroup G] {Φ : ∀ {x y : ↥Pᶜ}, Quotient x y → G}

/-- The cores of the two bands have one value. -/
lemma value_core_eq (hab : IsBoundingPair o P h a b) (hΦ : IsPathCharacter Φ) :
    Φ (Path.Homotopic.Quotient.mk (Band.turn hab.isBand_left hab.subset_compl_left (0, 0))) =
      Φ (Path.Homotopic.Quotient.mk (Band.turn hab.isBand_right hab.subset_compl_right (0, 0))) :=
          by
  have e := hΦ.value_eq_of_loopCycleClass_eq hab.homologous
  rwa [pathValue_congr (Φ := Φ) (Band.coreLoop hab.isBand_left hab.disjoint_left_marked)
      (Band.turn hab.isBand_left hab.subset_compl_left (0, 0))
      fun t => Subtype.ext (by show a (t, 0) = a (0 + (t : ℝ), 0); rw [zero_add]),
    pathValue_congr (Φ := Φ) (Band.coreLoop hab.isBand_right hab.disjoint_right_marked)
      (Band.turn hab.isBand_right hab.subset_compl_right (0, 0))
      fun t => Subtype.ext (by show b (t, 0) = b (0 + (t : ℝ), 0); rw [zero_add])] at e

/-- Outside the middle strips of the bands the map fixes every point. -/
lemma complMap_of_notMem (hab : IsBoundingPair o P h a b) {y : ↥Pᶜ}
    (ha : (y : M) ∉ a '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)))
    (hb : (y : M) ∉ b '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) : hab.complMap y = y := by
  refine Subtype.ext ?_
  show Band.twist a 1 (Band.twist b (-1) y) = y
  have h1 : Band.twist b (-1) (y : M) = y := by
    by_cases hy : (y : M) ∈ range b
    · obtain ⟨q, hq⟩ := hy
      rw [← hq]
      exact Band.twist_apply_of_notMem_Icc hab.isBand_right (-1) fun hs =>
        hb ⟨q, ⟨trivial, hs⟩, hq⟩
    · exact Band.twist_of_notMem hy _
  rw [h1]
  by_cases hy : (y : M) ∈ range a
  · obtain ⟨q, hq⟩ := hy
    rw [← hq]
    exact Band.twist_apply_of_notMem_Icc hab.isBand_left 1 fun hs =>
      ha ⟨q, ⟨trivial, hs⟩, hq⟩
  · exact Band.twist_of_notMem hy _

variable (hfin : Module.finrank ℝ E = 2)

include hfin in
/-- **A bounding pair map does not change the values of loops.** -/
theorem value_map_loop (hab : IsBoundingPair o P h a b) (hΦ : IsPathCharacter Φ) {x : ↥Pᶜ}
    (p : Path x x) : Φ (Path.Homotopic.Quotient.mk (p.map hab.complMap.continuous)) = Φ
        (Path.Homotopic.Quotient.mk p) := by
  classical
  obtain ⟨S, hS, hbd, hSa, hSb⟩ := hab.bounds
  have := hS.compactSpace
  have hSc : IsClosed S := (isCompact_iff_compactSpace.2 hS.compactSpace).isClosed
  let Ta : ℝ × ℝ → G := fun q =>
    Φ (Path.Homotopic.Quotient.mk (Band.track hab.isBand_left hab.subset_compl_left Band.step q))
  let Tb : ℝ × ℝ → G := fun q =>
    Φ (Path.Homotopic.Quotient.mk (Band.track hab.isBand_right hab.subset_compl_right (fun s => 1 -
        Band.step s) q))
  set c : G := Φ (Path.Homotopic.Quotient.mk (Band.turn hab.isBand_left hab.subset_compl_left (0,
      0))) with hc
  let D : ↥Pᶜ → G := fun y =>
    if hy : (y : M) ∈ range a then Ta hy.choose
    else if hy' : (y : M) ∈ range b then Tb hy'.choose
    else if (y : M) ∈ S then c else 1
  have hDa : ∀ q, D (Band.point hab.subset_compl_left q) = Ta q := fun q => by
    have hy : a q ∈ range a := mem_range_self q
    simp only [D, Band.point, dif_pos hy]
    exact Band.value_track_congr hab.isBand_left hab.subset_compl_left _ hy.choose_spec
  have hDb : ∀ q, D (Band.point hab.subset_compl_right q) = Tb q := fun q => by
    have hy : b q ∈ range b := mem_range_self q
    simp only [D, Band.point, dif_neg (disjoint_right.1 hab.disjoint hy), dif_pos hy]
    exact Band.value_track_congr hab.isBand_right hab.subset_compl_right _ hy.choose_spec
  set K : Set M := a '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) ∪
    b '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) with hK
  have hKc : IsClosed K :=
    (Band.isClosed_image_strip hab.isBand_left).union (Band.isClosed_image_strip hab.isBand_right)
  have step_low : ∀ {s : ℝ}, s < -(1 / 2) → Band.step s = 0 := fun hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have step_high : ∀ {s : ℝ}, 1 / 2 < s → Band.step s = 1 := fun hs =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hDK : ∀ y : ↥Pᶜ, (y : M) ∉ K → D y = if (y : M) ∈ S then c else 1 := by
    intro y hy
    by_cases hya : (y : M) ∈ range a
    · obtain ⟨q, hq⟩ := hya
      obtain rfl : Band.point hab.subset_compl_left q = y := Subtype.ext hq
      rw [hDa]
      have hs : ¬ q.2 ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := fun hs =>
        hy (Or.inl ⟨q, ⟨trivial, hs⟩, rfl⟩)
      rcases lt_or_ge q.2 (-(1 / 2)) with hl | hl
      · refine Eq.trans ?_ (if_neg (fun hm => absurd ((hSa q).1 hm) (by linarith))).symm
        exact Band.value_track_zero hΦ _ _ (step_low hl)
      · have hh : 1 / 2 < q.2 := not_le.1 fun hh => hs ⟨hl, hh⟩
        refine Eq.trans ?_ (if_pos ((hSa q).2 (by linarith))).symm
        exact Band.value_track_one hΦ _ _ (step_high hh)
    by_cases hyb : (y : M) ∈ range b
    · obtain ⟨q, hq⟩ := hyb
      obtain rfl : Band.point hab.subset_compl_right q = y := Subtype.ext hq
      rw [hDb]
      have hs : ¬ q.2 ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := fun hs =>
        hy (Or.inr ⟨q, ⟨trivial, hs⟩, rfl⟩)
      rcases lt_or_ge q.2 (-(1 / 2)) with hl | hl
      · refine Eq.trans ?_ (if_pos ((hSb q).2 (by linarith))).symm
        rw [hc, hab.value_core_eq hΦ]
        exact Band.value_track_one hΦ _ _ (by simp [step_low hl])
      · have hh : 1 / 2 < q.2 := not_le.1 fun hh => hs ⟨hl, hh⟩
        refine Eq.trans ?_ (if_neg (fun hm => absurd ((hSb q).1 hm) (by linarith))).symm
        exact Band.value_track_zero hΦ _ _ (by simp [step_high hh])
    simp only [D, dif_neg hya, dif_neg hyb]
  have hopen : IsOpen (S \ K) := by
    refine isOpen_iff_mem_nhds.2 fun y ⟨hyS, hyK⟩ => ?_
    refine Filter.inter_mem ?_ (hKc.isOpen_compl.mem_nhds hyK)
    refine mem_nhds_of_mem_manifoldInterior I hfin (x := (⟨y, hyS⟩ : S)) ?_
    by_contra hni
    have hm : y ∈ Band.core a ∪ Band.core b := by
      rw [← hbd]
      exact ⟨⟨y, hyS⟩, hni, rfl⟩
    rcases hm with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact hyK (Or.inl ⟨(t, 0), ⟨trivial, by norm_num⟩, ht⟩)
    · exact hyK (Or.inr ⟨(t, 0), ⟨trivial, by norm_num⟩, ht⟩)
  let U : ↥Pᶜ → Set ↥Pᶜ := fun z =>
    if hy : (z : M) ∈ range a then
      Subtype.val ⁻¹' (a '' (Ioo (hy.choose.1 - 1 / 4) (hy.choose.1 + 1 / 4) ×ˢ univ))
    else if hy' : (z : M) ∈ range b then
      Subtype.val ⁻¹' (b '' (Ioo (hy'.choose.1 - 1 / 4) (hy'.choose.1 + 1 / 4) ×ˢ univ))
    else if (z : M) ∈ S then Subtype.val ⁻¹' (S \ K)
    else Subtype.val ⁻¹' (Sᶜ ∩ Kᶜ)
  have hU : ∀ z, IsOpen (U z) := fun z => by
    simp only [U]
    split_ifs
    · exact (Band.isOpenMap_band hab.isBand_left _ (isOpen_Ioo.prod isOpen_univ)).preimage
        continuous_subtype_val
    · exact (Band.isOpenMap_band hab.isBand_right _ (isOpen_Ioo.prod isOpen_univ)).preimage
        continuous_subtype_val
    · exact hopen.preimage continuous_subtype_val
    · exact (hSc.isOpen_compl.inter hKc.isOpen_compl).preimage continuous_subtype_val
  have hoff : ∀ z : M, z ∉ range a → z ∉ range b → z ∉ K := fun z h1 h2 hz =>
    hz.elim (fun hz => h1 (image_subset_range _ _ hz)) fun hz => h2 (image_subset_range _ _ hz)
  have hmem : ∀ z, z ∈ U z := fun z => by
    simp only [U]
    split_ifs with h1 h2 h3
    · exact ⟨h1.choose, ⟨⟨by linarith, by linarith⟩, trivial⟩, h1.choose_spec⟩
    · exact ⟨h2.choose, ⟨⟨by linarith, by linarith⟩, trivial⟩, h2.choose_spec⟩
    · exact ⟨h3, hoff _ h1 h2⟩
    · exact ⟨h3, hoff _ h1 h2⟩
  have main := hΦ.value_map_of_displacement hab.complMap D hU hmem (fun z u v r hr => by
    simp only [U] at hr
    split_ifs at hr with h1 h2 h3
    · exact Band.value_map_of_range_subset hΦ hab.isBand_left hab.subset_compl_left
        Band.contDiff_step.continuous hab.complMap hab.complMap_left D hDa _ r hr
    · exact Band.value_map_of_range_subset hΦ hab.isBand_right hab.subset_compl_right
        (continuous_const.sub Band.contDiff_step.continuous) hab.complMap hab.complMap_right D
        hDb _ r hr
    all_goals
      have hu := hr ⟨0, r.source⟩
      have hv := hr ⟨1, r.target⟩
      have hfix : ∀ t, hab.complMap (r t) = r t := fun t =>
        hab.complMap_of_notMem (fun hk => (hr ⟨t, rfl⟩).2 (Or.inl hk))
          (fun hk => (hr ⟨t, rfl⟩).2 (Or.inr hk))
      rw [pathValue_congr (Φ := Φ) (r.map hab.complMap.continuous) r hfix, hDK u hu.2, hDK v hv.2]
    · rw [if_pos hu.1, if_pos hv.1, mul_comm]
    · rw [if_neg hu.1, if_neg hv.1, mul_one, one_mul]) p
  rw [mul_comm] at main
  exact (mul_left_cancel main).symm

include hfin in
/-- **Bounding pair maps act trivially on first homology.** In a path-connected complement of the
marked points, a loop and its image under the map have equal classes, compared at the base point
of the loop through any path to that of the image. -/
theorem homologyClass_map [PathConnectedSpace ↥Pᶜ] (hab : IsBoundingPair o P h a b) {x : ↥Pᶜ}
    (p : Path x x) (γ : Path x (hab.complMap x)) :
    Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((γ.trans (p.map hab.complMap.continuous)).trans γ.symm)))) =
      Additive.ofMul (Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))
          := by
  let Ψ : ∀ {u v : ↥Pᶜ}, Quotient u v → Abelianization (FundamentalGroup (↥Pᶜ) x) :=
    fun {u v} q => Abelianization.of (FundamentalGroup.fromPath
      (((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x u)).trans q).trans
        (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x v)).symm))
  have hΨ : IsPathCharacter Ψ := fun {u v w} q q' => by
    show Abelianization.of (FundamentalGroup.fromPath _) = _
    rw [mul_comm, ← map_mul]
    refine congrArg Abelianization.of ?_
    show _ = Quotient.trans
      (((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x u)).trans q).trans
        (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x v)).symm)
      (((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x v)).trans q').trans
        (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x w)).symm)
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc _ (Path.Homotopic.Quotient.mk _)
      (q'.trans _), Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  have hloop : ∀ r : Path x x, Ψ (Path.Homotopic.Quotient.mk r) = Abelianization.of
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r)) :=
    fun r => by
      have e : FundamentalGroup.fromPath
          (((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x x)).trans
              (Path.Homotopic.Quotient.mk r)).trans
            (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x x)).symm) =
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x
              x)))⁻¹ *
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r) *
              FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x
                  x))) := rfl
      show Abelianization.of _ = _
      rw [e, map_mul, map_mul, map_inv, mul_comm (Abelianization.of (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk r))), ← mul_assoc, inv_mul_cancel, one_mul]
  refine congrArg Additive.ofMul ?_
  rw [← hloop, ← hloop, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    hΨ.value_trans, hΨ.value_trans, hab.value_map_loop (Φ := Ψ) hfin hΨ p]
  have h1 : Ψ (Path.Homotopic.Quotient.mk γ) * Ψ (Path.Homotopic.Quotient.mk γ.symm) = 1 := by
    rw [← hΨ.value_trans, ← Path.Homotopic.Quotient.mk_trans]
    refine (congrArg Ψ ?_).trans (hΨ.value_refl x)
    exact Path.Homotopic.Quotient.eq.2 (Path.Homotopic.symm ⟨Path.Homotopy.reflTransSymm γ⟩)
  rw [mul_right_comm, h1, one_mul]

end Canon.IsBoundingPair

end
