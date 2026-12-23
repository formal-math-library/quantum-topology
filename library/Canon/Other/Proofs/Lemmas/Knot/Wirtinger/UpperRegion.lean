import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.FrameChart
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The part of the complement of a link that is seen from above

A point of the complement is seen from above when no strand lies over it. These points form a
dense open set, and lifting them straight up contracts it, so it is simply connected.

## Main results

* `Canon.Link.eventually_overlies`: near a point, only strands near those over it lie over.
* `Canon.Link.isOpen_upperRegion`, `Canon.Link.dense_upperRegion`,
  `Canon.Link.isSimplyConnected_upperRegion`.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval ContDiff

namespace Canon

namespace Link

variable (L : Link)

/-- The strand of component `i` at parameter `t` lies over the point `q`, or passes through it. -/
def Overlies (i : Fin L.numComponents) (t : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : Prop :=
  L.shadow i t = groundPoint q ∧ q 2 ≤ L.curve i t 2

lemma overlies_add_int_iff (i : Fin L.numComponents) (t : ℝ) (k : ℤ)
    (q : EuclideanSpace ℝ (Fin 3)) : L.Overlies i (t + k) q ↔ L.Overlies i t q := by
  simp [Overlies, shadow_add_int, curve_add_int]

/-- A strand over a point off the link is strictly higher. -/
lemma Overlies.lt {L : Link} {i : Fin L.numComponents} {t : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (h : L.Overlies i t q) (hq : q ∈ L.complement) : q 2 < L.curve i t 2 := by
  refine h.2.lt_of_ne fun he => hq (mem_iUnion.2 ⟨i, t, ?_⟩)
  have h' := Prod.ext_iff.1 h.1
  ext j
  fin_cases j
  exacts [h'.1, h'.2, he.symm]

/-- The points of the complement with no strand over them. -/
def upperRegion : Set ↥L.complement := {q | ∀ i t, ¬ L.Overlies i t q.1}

/-- Near a point, only strands near the ones over it lie over. -/
lemma eventually_overlies {q : EuclideanSpace ℝ (Fin 3)} {U : Fin L.numComponents → Set ℝ}
    (hU : ∀ i, IsOpen (U i)) (hper : ∀ i t (k : ℤ), t ∈ U i → t + k ∈ U i)
    (hq : ∀ i t, L.Overlies i t q → t ∈ U i) :
    ∀ᶠ q' in 𝓝 q, ∀ i t, L.Overlies i t q' → t ∈ U i := by
  refine eventually_all.2 fun i => ?_
  have hc : Continuous (L.curve i) := (L.smooth i).continuous
  let C : Set (EuclideanSpace ℝ (Fin 3) × Icc (0 : ℝ) 1) :=
    {z | L.shadow i z.2 = groundPoint z.1} ∩ {z | z.1 2 ≤ L.curve i z.2 2} ∩
      {z | (z.2 : ℝ) ∈ (U i)ᶜ}
  have hsh : Continuous (L.shadow i) := by unfold shadow; fun_prop
  have hC : IsClosed C :=
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))).inter
        ((hU i).isClosed_compl.preimage (by fun_prop))
  filter_upwards [(isClosedMap_fst_of_compactSpace _ hC).isOpen_compl.mem_nhds
    (show q ∈ (Prod.fst '' C)ᶜ from fun ⟨⟨p, u⟩, hu, hp⟩ =>
      hu.2 (hq i u ⟨by simpa [show p = q from hp] using hu.1.1,
        by simpa [show p = q from hp] using hu.1.2⟩))] with q' hq' t ht
  by_contra hn
  have ht' : L.Overlies i (Int.fract t) q' := by
    rw [← L.overlies_add_int_iff i _ ⌊t⌋]
    rwa [Int.fract_add_floor]
  refine hq' ⟨(q', ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩),
    ⟨⟨ht'.1, ht'.2⟩, fun hf => hn ?_⟩, rfl⟩
  simpa [Int.fract_add_floor] using hper i _ ⌊t⌋ hf

lemma isOpen_upperRegion : IsOpen L.upperRegion := by
  refine isOpen_iff_eventually.2 fun q hq => ?_
  have := L.eventually_overlies (q := q.1) (U := fun _ => ∅) (fun _ => isOpen_empty)
    (fun _ _ _ h => h) fun i t h => (hq i t h).elim
  exact (continuous_subtype_val.tendsto q).eventually this

lemma dense_upperRegion : Dense L.upperRegion := by
  let g : Fin L.numComponents → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun i z => !₂[(L.shadow i z.1).1, (L.shadow i z.1).2, z.2]
  have hd : Dense (⋃ i, range (g i))ᶜ := by
    refine dense_compl_of_dimH_lt_finrank ?_
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (iSup_le fun i => ?_) (show (2 : ENNReal) < _ by simp; norm_num)
    refine le_trans (ContDiff.dimH_range_le (contDiff_euclidean.2 fun j => ?_)) (le_of_eq (by simp))
    have hs : ∀ j, ContDiff ℝ 1 fun z : ℝ × ℝ => L.curve i z.1 j := fun j =>
      (((contDiff_euclidean.1 (L.smooth i)) j).of_le (by simp)).comp contDiff_fst
    fin_cases j
    exacts [hs 0, hs 1, contDiff_snd]
  refine Dense.mono ?_ (hd.preimage L.isCompact_image.isClosed.isOpen_compl.isOpenMap_subtype_val)
  intro q hq i t h
  refine hq (mem_iUnion.2 ⟨i, (t, q.1 2), ?_⟩)
  ext j
  fin_cases j <;> simp [g, h.1, groundPoint]

lemma exists_forall_curve_lt : ∃ Z : ℝ, ∀ i t, L.curve i t 2 < Z := by
  obtain ⟨B, hB⟩ := L.isCompact_image.bddAbove_image
    (f := fun p : EuclideanSpace ℝ (Fin 3) => p 2) (by fun_prop)
  exact ⟨B + 1, fun i t => by
    linarith [hB ⟨L.curve i t, mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩]⟩

lemma isSimplyConnected_upperRegion : IsSimplyConnected L.upperRegion := by
  obtain ⟨Z, hZ⟩ := L.exists_forall_curve_lt
  have hmem : ∀ q : EuclideanSpace ℝ (Fin 3), Z ≤ q 2 →
      ∃ h : q ∈ L.complement, (⟨q, h⟩ : ↥L.complement) ∈ L.upperRegion := fun q hq => by
    refine ⟨fun h => ?_, fun i t h => absurd (hZ i t) (not_lt.2 (hq.trans h.2))⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
    exact absurd (hZ i t) (not_lt.2 hq)
  -- the point lifted to height at least `Z`
  let up : ↥L.upperRegion → EuclideanSpace ℝ (Fin 3) := fun q =>
    planeHeightHomeomorph (groundPoint q.1.1, max (q.1.1 2) Z)
  let P : EuclideanSpace ℝ (Fin 3) := planeHeightHomeomorph ((0, 0), Z)
  have hPin := hmem P (by simp [P, planeHeightHomeomorph])
  let P' : ↥L.upperRegion := ⟨⟨P, hPin.1⟩, hPin.2⟩
  -- lifting straight up stays among the points seen from above
  have hlift : ∀ (q : ↥L.upperRegion) (z : ℝ), q.1.1 2 ≤ z →
      ∃ h : planeHeightHomeomorph (groundPoint q.1.1, z) ∈ L.complement,
        (⟨_, h⟩ : ↥L.complement) ∈ L.upperRegion := fun q z hz => by
    have hno : ∀ i t, ¬ L.Overlies i t (planeHeightHomeomorph (groundPoint q.1.1, z)) :=
      fun i t h =>
      q.2 i t ⟨by simpa [planeHeightHomeomorph, groundPoint] using h.1,
        hz.trans (by simpa [planeHeightHomeomorph] using h.2)⟩
    refine ⟨fun h => ?_, hno⟩
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
    refine hno i t ⟨?_, by rw [ht]⟩
    rw [← L.groundPoint_curve, ht]
  let z₁ : I × ↥L.upperRegion → ℝ := fun w =>
    w.2.1.1 2 + (w.1 : ℝ) * (max (w.2.1.1 2) Z - w.2.1.1 2)
  have hz₁ : ∀ w, w.2.1.1 2 ≤ z₁ w := fun w => by
    have := mul_nonneg w.1.2.1 (sub_nonneg.2 (le_max_left (w.2.1.1 2) Z))
    simp only [z₁]; linarith
  let H₁ : C(I × ↥L.upperRegion, ↥L.upperRegion) :=
    ⟨fun w => ⟨⟨_, (hlift w.2 (z₁ w) (hz₁ w)).1⟩, (hlift w.2 (z₁ w) (hz₁ w)).2⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      unfold z₁; fun_prop⟩
  let c₂ : I × ↥L.upperRegion → EuclideanSpace ℝ (Fin 3) := fun w =>
    (1 - (w.1 : ℝ)) • up w.2 + (w.1 : ℝ) • P
  have hc₂ : ∀ w, Z ≤ c₂ w 2 := fun w => by
    have h0 : (0 : ℝ) ≤ 1 - w.1 := sub_nonneg.2 w.1.2.2
    have h1 := mul_le_mul_of_nonneg_left (le_max_right (w.2.1.1 2) Z) h0
    simp [c₂, up, P, planeHeightHomeomorph]
    linarith
  let H₂ : C(I × ↥L.upperRegion, ↥L.upperRegion) :=
    ⟨fun w => ⟨⟨_, (hmem _ (hc₂ w)).1⟩, (hmem _ (hc₂ w)).2⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      unfold c₂ up; fun_prop⟩
  have h0 : ∀ q, H₁ (0, q) = q := fun q => Subtype.ext <| Subtype.ext <| by
    ext j; fin_cases j <;> simp [H₁, z₁, planeHeightHomeomorph, groundPoint]
  have h1 : ∀ q, H₁ (1, q) = H₂ (0, q) := fun q => Subtype.ext <| Subtype.ext <| by
    simp [H₁, H₂, z₁, c₂, up]
  have h2 : ∀ q, H₂ (1, q) = P' := fun q => Subtype.ext <| Subtype.ext <| by
    simp [H₂, c₂, P']
  have : ContractibleSpace ↥L.upperRegion := by
    refine (contractible_iff_id_nullhomotopic _).2 ⟨P', ?_⟩
    exact ContinuousMap.Homotopic.trans
      (g := ⟨fun q => H₂ (0, q), by fun_prop⟩) ⟨⟨H₁, h0, h1⟩⟩ ⟨⟨H₂, fun q => rfl, h2⟩⟩
  exact SimplyConnectedSpace.ofContractible _

lemma isPathConnected_upperRegion : IsPathConnected L.upperRegion :=
  L.isSimplyConnected_upperRegion.isPathConnected

end Link

end Canon
