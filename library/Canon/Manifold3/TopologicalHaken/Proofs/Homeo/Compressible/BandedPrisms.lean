/-
The prisms of a banded list as bands of discs.
-/
import Canon.Lemmas.LowDimensionalTopology.Topology.Prism
import Canon.Manifold3.SphereRecognition.Proofs.SpanComplex
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.BandedCorners
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscSystem
import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody
import Mathlib.Topology.Order.IntermediateValue

/-!
# The prisms of a banded list

The prisms of a banded list, read over the disc, are disjoint closed cylinders in its space; each
meets the list in its two ends alone.  Their open levels are a system of discs.

## Main definitions and results

* `LowDimensionalTopology.DiscDatum.bandPoint`, `LowDimensionalTopology.DiscDatum.prismMap`.
* `LowDimensionalTopology.DiscDatum.prismMap_injective`, `range_bandMap`.
* `LowDimensionalTopology.DiscDatum.bandedDiscs`: the system.
-/

open Set Metric Function Topology AbstractSimplicialComplex
open Canon (manifoldBoundary)
open Manifold3 (tetrahedraSpace IsTetrahedronList)
open LowDimensionalTopology.TriangleDisc (weight)

noncomputable section

namespace LowDimensionalTopology

open CylinderPush (Disc)

/-- The boundary of a product of the disc and the line lies over the circle. -/
theorem mem_manifoldBoundary_disc_prod_real_iff (p : Disc × ℝ) :
    p ∈ manifoldBoundary 3 (Disc × ℝ) ↔ ‖(p.1 : ℂ)‖ = 1 := by
  let π : EuclideanSpace ℝ (Fin 3) → ℂ := fun y => ⟨y 0, y 1⟩
  have hπ : Continuous π := by
    have h : π = fun y : EuclideanSpace ℝ (Fin 3) => Complex.equivRealProdCLM.symm (y 0, y 1) :=
      funext fun y => Complex.ext (by simp [π]) (by simp [π])
    rw [h]
    exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
      Continuous fun y : EuclideanSpace ℝ (Fin 3) => (y 0, y 1))
  have hadd : ∀ a b, π (a + b) = π a + π b := fun a b => by
    apply Complex.ext <;> simp [π]
  have hsmul : ∀ (c : ℝ) a, π (c • a) = c • π a := fun c a => by
    apply Complex.ext <;> simp [π]
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    ⟨{ toFun := π, map_add' := hadd, map_smul' := hsmul }, hπ⟩
  let Z : Set (EuclideanSpace ℝ (Fin 3)) := L ⁻¹' closedBall 0 1
  have hZc : IsClosed Z := isClosed_closedBall.preimage L.continuous
  have hopen : IsOpenMap L := L.isOpenMap fun w =>
    ⟨!₂[w.re, w.im, 0], Complex.ext (by simp [L, π]) (by simp [L, π])⟩
  have hint : interior Z = L ⁻¹' ball 0 1 := by
    rw [← hopen.preimage_interior_eq_interior_preimage L.continuous, interior_closedBall _
      one_ne_zero]
  let ψ : Disc × ℝ ≃ₜ Z :=
    { toFun := fun q => ⟨!₂[(q.1 : ℂ).re, (q.1 : ℂ).im, q.2], by
        show L _ ∈ closedBall (0 : ℂ) 1
        convert q.1.2 using 1
        exact Complex.ext (by simp [L, π]) (by simp [L, π])⟩
      invFun := fun y => (⟨L y.1, y.2⟩, y.1 2)
      left_inv := fun q => Prod.ext (Subtype.ext (Complex.ext (by simp [L, π]) (by simp [L, π])))
        (by simp)
      right_inv := fun y => Subtype.ext (by ext i; fin_cases i <;> simp [L, π])
      continuous_toFun := by
        refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp
          (continuous_pi fun i => ?_)) _
        fin_cases i <;> simp <;> fun_prop
      continuous_invFun := by fun_prop }
  rw [← ψ.injective.mem_set_image, Canon.image_manifoldBoundary,
    Canon.mem_manifoldBoundary_convex_iff (C := Z) (show Convex ℝ Z from
      (convex_closedBall (0 : ℂ) 1).linear_preimage L.toLinearMap) hZc
      ⟨0, hint.ge (by simp [L, π, Complex.norm_def])⟩, hZc.frontier_eq,
    mem_sdiff, hint]
  have hL : L (ψ p).1 = p.1 := congrArg (fun q : Disc × ℝ => (q.1 : ℂ)) (ψ.symm_apply_apply p)
  simp only [mem_preimage, hL, Z, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

namespace DiscDatum

/-- The height in the prism of a level of a band. -/
def level (t : ℝ) : ℝ := (1 + t / (1 + |t|)) / 2

theorem level_facts : IsEmbedding level ∧ StrictMono level ∧ range level = Ioo 0 1 ∧
    level 1 = 3 / 4 ∧ level (-1) = 1 / 4 := by
  let g : ℝ → ℝ := fun x => (orderIsoIooNegOneOne ℝ x : ℝ)
  have hg : ∀ x, g x = x / (1 + |x|) := fun x => by
    simp only [g, orderIsoIooNegOneOne]
    rfl
  have hlev : level = fun t => (1 + g t) / 2 := funext fun t => by rw [level, hg]
  have hm : StrictMono level := fun x y h => by
    have : g x < g y := (orderIsoIooNegOneOne ℝ).strictMono h
    rw [hlev]
    show (1 + g x) / 2 < (1 + g y) / 2
    linarith
  refine ⟨?_, hm, ?_, by norm_num [level], by norm_num [level]⟩
  · rw [hlev]
    exact ((Homeomorph.addLeft (1 : ℝ)).trans
      (Homeomorph.mulRight₀ (2 : ℝ)⁻¹ (by norm_num))).isEmbedding.comp
        (IsEmbedding.subtypeVal.comp (orderIsoIooNegOneOne ℝ).toHomeomorph.isEmbedding)
  · ext s
    rw [hlev]
    constructor
    · rintro ⟨t, rfl⟩
      have h := (orderIsoIooNegOneOne ℝ t).2
      have h1 : -1 < g t := h.1
      have h2 : g t < 1 := h.2
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h0, h1⟩
      refine ⟨(orderIsoIooNegOneOne ℝ).symm ⟨2 * s - 1, by linarith, by linarith⟩, ?_⟩
      simp only [g, OrderIso.apply_symm_apply]
      ring

variable {P : ℕ × List (List ℕ)} {bands : List (List ℕ)}

/-- The point of a prism at a height. -/
def bandPoint (P : ℕ × List (List ℕ)) (bands : List (List ℕ)) (i : Fin bands.length) (z : ℂ)
    (s : ℝ) : Fin (P.1 + 1) → ℝ :=
  Prism.point (corner P bands i) z s

theorem corner_injective' (hP : IsTetrahedronList P) (hB : isBands P bands = true)
    (i : Fin bands.length) : Injective (corner P bands i) := fun j j' h =>
  congrArg Prod.snd (@corner_injective _ _ hP hB (i, j) (i, j') h)

theorem image_bandPoint (hP : IsTetrahedronList P) (hB : isBands P bands = true)
    (i : Fin bands.length) :
    (fun p : ℂ × ℝ => bandPoint P bands i p.1 p.2) '' (closedBall 0 1 ×ˢ Icc 0 1) =
      {x | ∃ F ∈ [({0, 1, 2, 5} : Finset (Fin 6)), {0, 1, 4, 5}, {0, 3, 4, 5}],
        x ∈ closedFace (F.image (corner P bands i))} := by
  refine (Prism.image_point (corner_injective' hP hB i)).trans ?_
  ext x
  simp only [mem_iUnion, mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k
    exacts [⟨_, Or.inl rfl, hk⟩, ⟨_, Or.inr (Or.inl rfl), hk⟩, ⟨_, Or.inr (Or.inr rfl), hk⟩]
  · rintro ⟨F, rfl | rfl | rfl, h⟩
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

theorem bandPoint_mem (hP : IsTetrahedronList P) (hB : isBands P bands = true)
    (i : Fin bands.length) {z : ℂ} (hz : ‖z‖ ≤ 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    bandPoint P bands i z s ∈ tetrahedraSpace (banded P bands) := by
  refine (mem_tetrahedraSpace_banded hP hB).2 (Or.inr ⟨i, ?_⟩)
  exact (image_bandPoint hP hB i).le ⟨(z, s), ⟨mem_closedBall_zero_iff.2 hz, hs⟩, rfl⟩

/-- Where a point of a prism has mass. -/
theorem bandPoint_support (hP : IsTetrahedronList P) (hB : isBands P bands = true)
    (i : Fin bands.length) {z : ℂ} (hz : ‖z‖ ≤ 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (0 < s → ∃ j, 0 < bandPoint P bands i z s (endCorner P bands (i, true) j)) ∧
    (s < 1 → ∃ j, 0 < bandPoint P bands i z s (endCorner P bands (i, false) j)) ∧
    ∀ v, bandPoint P bands i z s v ≠ 0 → ∃ j, corner P bands i j = v := by
  obtain ⟨h0, h1, h2, h3⟩ := Prism.point_apply (corner_injective' hP hB i) hz hs.1 hs.2
  have hsum := TriangleDisc.sum_weight 1 z
  rw [Fin.sum_univ_three] at hsum
  refine ⟨fun h => ?_, fun h => ?_, fun v hv => ?_⟩
  · by_contra! hno
    have := hno 0
    have := hno 1
    have := hno 2
    simp [bandPoint, endCorner, endPlace] at *
    linarith
  · by_contra! hno
    have := hno 0
    have := hno 1
    have := hno 2
    simp [bandPoint, endCorner, endPlace] at *
    linarith
  · by_contra! hno
    exact hv (Prism.weighted_off _ hno)

theorem tetrahedraSpace_subset_banded (hP : IsTetrahedronList P) (hB : isBands P bands = true) :
    tetrahedraSpace P ⊆ tetrahedraSpace (banded P bands) := fun _ hx =>
  (mem_tetrahedraSpace_banded hP hB).2 (Or.inl hx)

/-- A member with a point of mass at a label contains the label. -/
theorem exists_member_of_mem {x : Fin (P.1 + 1) → ℝ} (hx : x ∈ tetrahedraSpace P) :
    ∃ M ∈ P.2, ∀ v : Fin (P.1 + 1), x v ≠ 0 → (v : ℕ) ∈ M := by
  obtain ⟨M, hM, -, h⟩ := mem_iUnion₂.1 hx
  exact ⟨M, hM, fun v hv => by_contra fun h' => hv (h v (by simpa using h'))⟩

/-- Between the ends a prism is off the list. -/
theorem bandPoint_notMem (hP : IsTetrahedronList P) (hB : isBands P bands = true)
    (i : Fin bands.length) {z : ℂ} (hz : ‖z‖ ≤ 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    bandPoint P bands i z s ∉ tetrahedraSpace P := by
  intro hx
  obtain ⟨M, hM, hmem⟩ := exists_member_of_mem hx
  obtain ⟨ht, hf, -⟩ := bandPoint_support hP hB i hz ⟨hs.1.le, hs.2.le⟩
  obtain ⟨j, hj⟩ := ht hs.1
  obtain ⟨j', hj'⟩ := hf hs.2
  have := eq_of_mem_endCorner hP hB hM (hmem _ hj.ne') (hmem _ hj'.ne')
  simp at this

/-- A point of a face of a member lies in the list. -/
theorem mem_tetrahedraSpace_of_member {M : List ℕ} (hM : M ∈ P.2) {x : Fin (P.1 + 1) → ℝ}
    (hx : x ∈ closedFace (Finset.univ.filter fun v : Fin (P.1 + 1) => (v : ℕ) ∈ M)) :
    x ∈ tetrahedraSpace P :=
  mem_iUnion₂.2 ⟨M, hM, hx⟩

/-- The end of a prism is its triangle. -/
theorem bandPoint_end (P : ℕ × List (List ℕ)) (bands : List (List ℕ))
    (k : Fin bands.length × Bool) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    bandPoint P bands k.1 z (if k.2 then 1 else 0) = Prism.corner (endCorner P bands k) z := by
  obtain ⟨h0, h1⟩ := Prism.point_eq_corner (corner P bands k.1) hz
  obtain ⟨i, b⟩ := k
  cases b
  · refine h0.trans (congrArg (fun v => Prism.corner v z) ?_)
    funext j
    fin_cases j <;> rfl
  · refine h1.trans (congrArg (fun v => Prism.corner v z) ?_)
    funext j
    fin_cases j <;> rfl

/-- The norm of a point of the disc. -/
theorem norm_disc_le (z : Disc) : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2

variable (hP : IsTetrahedronList P) (hB : isBands P bands = true)

/-- The closed prisms over the disc. -/
def prismMap (q : Fin bands.length × Disc × Icc (0 : ℝ) 1) : tetrahedraSpace (banded P bands) :=
  ⟨bandPoint P bands q.1 q.2.1 q.2.2,
    bandPoint_mem hP hB q.1 (norm_disc_le q.2.1) q.2.2.2⟩

theorem continuous_prismMap : Continuous (prismMap hP hB) := by
  have h : Continuous fun q : Fin bands.length × Disc × Icc (0 : ℝ) 1 =>
      bandPoint P bands q.1 q.2.1 q.2.2 := by
    rw [continuous_prod_of_discrete_left]
    intro i
    have h2 : Continuous fun q : Disc × Icc (0 : ℝ) 1 => ((q.1 : ℂ), (q.2 : ℝ)) := by fun_prop
    simpa only [bandPoint, Function.comp_def] using
      (Prism.continuous_point (corner P bands i)).comp h2
  exact h.subtype_mk fun q => bandPoint_mem hP hB q.1 (norm_disc_le q.2.1) q.2.2.2

/-- The prisms are disjoint and each is embedded. -/
theorem prismMap_injective : Injective (prismMap hP hB) := by
  intro q r h
  have he : bandPoint P bands q.1 q.2.1 q.2.2 = bandPoint P bands r.1 r.2.1 r.2.2 :=
    congrArg Subtype.val h
  have hr := bandPoint_support hP hB r.1 (norm_disc_le r.2.1) r.2.2.2
  obtain ⟨v, hv⟩ : ∃ v, bandPoint P bands r.1 r.2.1 r.2.2 v ≠ 0 := by
    rcases lt_or_ge (r.2.2 : ℝ) 1 with h1 | h1
    · exact (hr.2.1 h1).elim fun j hj => ⟨_, hj.ne'⟩
    · exact (hr.1 (by linarith)).elim fun j hj => ⟨_, hj.ne'⟩
  obtain ⟨j', hj'⟩ := hr.2.2 v hv
  obtain ⟨j, hj⟩ := (bandPoint_support hP hB q.1 (norm_disc_le q.2.1) q.2.2.2).2.2 v (he ▸ hv)
  have hqr : (q.1, j) = (r.1, j') := corner_injective hP hB (hj.trans hj'.symm)
  have hq1 : q.1 = r.1 := (Prod.ext_iff.1 hqr).1
  obtain ⟨hz, hs⟩ := Prism.point_injective (corner_injective' hP hB r.1) (norm_disc_le q.2.1)
    (norm_disc_le r.2.1) q.2.2.2.1 q.2.2.2.2 r.2.2.2.1 r.2.2.2.2 (by
      rw [hq1] at he
      exact he)
  exact Prod.ext hq1 (Prod.ext (Subtype.ext hz) (Subtype.ext hs))

theorem level_mem_Ioo (t : ℝ) : level t ∈ Ioo (0 : ℝ) 1 :=
  level_facts.2.2.1.le (mem_range_self t)

/-- The height in the prism as a point of the interval. -/
def levelPoint (t : ℝ) : Icc (0 : ℝ) 1 := ⟨level t, Ioo_subset_Icc_self (level_mem_Ioo t)⟩

/-- The bands. -/
def bandMap : Fin bands.length × Disc × ℝ → tetrahedraSpace (banded P bands) :=
  prismMap hP hB ∘ Prod.map id (Prod.map id levelPoint)

theorem isEmbedding_bandMap : IsEmbedding (bandMap hP hB) :=
  ((continuous_prismMap hP hB).isClosedEmbedding (prismMap_injective hP hB)).isEmbedding.comp
    (IsEmbedding.id.prodMap (IsEmbedding.id.prodMap (IsEmbedding.of_comp
      (level_facts.1.continuous.subtype_mk _) continuous_subtype_val level_facts.1)))

/-- The bands are off the list. -/
theorem bandMap_notMem (q : Fin bands.length × Disc × ℝ) :
    (bandMap hP hB q).1 ∉ tetrahedraSpace P :=
  bandPoint_notMem hP hB q.1 (norm_disc_le q.2.1) (level_mem_Ioo q.2.2)

/-- **The bands are everything off the list.** -/
theorem range_bandMap : range (bandMap hP hB) = (Subtype.val ⁻¹' tetrahedraSpace P)ᶜ := by
  refine subset_antisymm (range_subset_iff.2 (bandMap_notMem hP hB)) fun x hx => ?_
  obtain ⟨i, hi⟩ := ((mem_tetrahedraSpace_banded hP hB).1 x.2).resolve_left hx
  obtain ⟨⟨z, s⟩, ⟨hz, hs⟩, hpx⟩ := (image_bandPoint hP hB i).ge hi
  have hend : ∀ b : Bool, s = (if b then 1 else 0) → x.1 ∈ tetrahedraSpace P := fun b hb => by
    obtain ⟨M, w, hM, -, -, hset, -⟩ := exists_endMember hP hB (i, b)
    have hz' := mem_closedBall_zero_iff.1 hz
    rw [← hpx]
    show bandPoint P bands i z s ∈ _
    rw [hb, bandPoint_end P bands (i, b) hz']
    refine mem_tetrahedraSpace_of_member hM ?_
    have hq := TriangleDisc.weight_nonneg_iff.2 hz'
    refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
    · simp only [Prism.corner, Prism.weighted_apply]
      exact Finset.sum_nonneg fun j _ => by split_ifs <;> simp [hq j]
    · simp only [Prism.corner, Prism.weighted_apply]
      rw [Finset.sum_comm]
      simp [TriangleDisc.sum_weight]
    · refine Prism.weighted_off _ fun j h => hv ?_
      rw [hset, ← h]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  obtain ⟨t, ht⟩ : s ∈ range level := by
    rw [level_facts.2.2.1]
    exact ⟨hs.1.lt_of_ne fun h => hx (hend false (by simp [h])),
      hs.2.lt_of_ne fun h => hx (hend true (by simpa using h))⟩
  refine ⟨(i, ⟨z, hz⟩, t), Subtype.ext ?_⟩
  show bandPoint P bands i z (level t) = x.1
  rw [ht, ← hpx]

/-- The list is compact. -/
theorem isCompact_listSpace (P : ℕ × List (List ℕ)) : IsCompact (tetrahedraSpace P) :=
  isCompact_iff_compactSpace.2 NormalSurfaces.compactSpace_tetrahedraSpace

theorem isOpenEmbedding_bandMap : IsOpenEmbedding (bandMap hP hB) :=
  ⟨isEmbedding_bandMap hP hB, range_bandMap hP hB ▸
    ((isCompact_listSpace P).isClosed.preimage continuous_subtype_val).isOpen_compl⟩

/-- **The system of discs of a banded list**: the open levels of the prisms. -/
def bandedDiscs : DiscSystem (tetrahedraSpace (banded P bands)) where
  num := bands.length
  band := bandMap hP hB
  isOpenEmbedding := isOpenEmbedding_bandMap hP hB
  band_mem_boundary q := by
    have hsl : IsOpenEmbedding (Prod.mk q.1 : Disc × ℝ → Fin bands.length × Disc × ℝ) :=
      ⟨isEmbedding_prodMkRight q.1, by
        have h : range (Prod.mk q.1 : Disc × ℝ → Fin bands.length × Disc × ℝ) =
            Prod.fst ⁻¹' {q.1} := by
          ext r
          exact ⟨fun ⟨s, hs⟩ => hs ▸ rfl, fun h => ⟨r.2, Prod.ext h.symm rfl⟩⟩
        rw [h]
        exact (isOpen_discrete _).preimage continuous_fst⟩
    exact (Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 3)
      ((isOpenEmbedding_bandMap hP hB).comp hsl) q.2).trans
        (mem_manifoldBoundary_disc_prod_real_iff _)

end DiscDatum

end LowDimensionalTopology

end
