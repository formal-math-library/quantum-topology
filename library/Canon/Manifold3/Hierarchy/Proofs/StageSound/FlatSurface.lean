/-
The flat surface of numbers in a listed manifold with boundary.
-/
import Canon.Manifold3.Hierarchy.Proofs.StageSound.FlatHalf
import Canon.Manifold3.Hierarchy.Proofs.StageSound.LevelChart
import Canon.Manifold3.TopologicalHaken.Proofs.FlatCut
import Canon.Lemmas.TopManifold.FlatChart

/-!
# The flat surface is a proper submanifold

Near a point of the flat discs the signed offsets from the discs of the tetrahedra there are the
restrictions of one linear function of the weights, which vanishes at no vertex there.  So the
flat discs form a proper submanifold wherever the listed space is a manifold.

## Main results

* `NormalSurfaces.Haken.Hierarchy.isProperSubmanifold_flatSet`.
-/

open Set Function Topology Filter AbstractSimplicialComplex TetrahedralGluing NormalSurface
open NormalSurfaces.Retriangulate

namespace NormalSurfaces.Haken.Hierarchy

/-- A sign commutes with a positive factor. -/
theorem signedBy_mul (e : ZMod 2) (c r : ℝ) : signedBy e (c * r) = c * signedBy e r := by
  unfold signedBy
  split_ifs <;> ring

variable {d : ℕ × List (List ℕ)} {m : ℕ} {V : Fin m → Fin 4 → Fin (d.1 + 1)}
  {x : Fin m × Fin 10 → ℕ} {g : TetrahedralGluing (Fin (m + m))}
  {z : Fin (m + m) × Fin 10 → ℕ} {μ : Fin (m + m) × Fin 10 × ℕ → ZMod 2}
  {i : Manifold3.tetrahedraSpace d → g.space}
  (hspace : Manifold3.tetrahedraSpace d =
    ⋃ t, (fun v : stdSimplex ℝ (Fin 4) => placeMap V t v) '' univ)
  (hx : IsLabelledNumbers V x) (hz : IsFlatCoordinates g z) (hμ : IsSideChoice g z μ)
  (hzx : ∀ t k, z (Fin.castAdd m t, k) = x (t, k))
  (hi : ∀ (t : Fin m) (v : stdSimplex ℝ (Fin 4)) (p : Manifold3.tetrahedraSpace d),
    placeMap V t v = (p : Fin (d.1 + 1) → ℝ) → i p = toSpace g (Fin.castAdd m t) v)

include hx in
/-- A point of the flat discs is on a disc in every tetrahedron at it. -/
theorem exists_disc_of_mem_flatSet {p : Manifold3.tetrahedraSpace d} (hp : p ∈ flatSet V x)
    {t : Fin m} {v : stdSimplex ℝ (Fin 4)} (hv : placeMap V t v = (p : Fin (d.1 + 1) → ℝ)) :
    ∃ k j, j < x (t, k.castLE (by norm_num)) ∧ discLevel x t k v - (j + 1) = 0 := by
  obtain ⟨u, w, hw, hu⟩ := hp
  obtain ⟨k, j, hj, h⟩ := (hx.mem_flatBand_iff (by simp) (by simp) (hv.trans hu.symm)).1 hw
  exact ⟨k, j, hj, h⟩

omit hspace in
include hx in
/-- The offsets from a disc are nowhere zero at the corners of its tetrahedron. -/
theorem discWeight_sub_ne_zero {t : Fin m} {k : Fin 7} {j : ℕ}
    (hj : j < x (t, k.castLE (by norm_num))) (b : Fin 4) :
    discWeight x t k b - (j + 1) ≠ 0 := by
  have hsplit := hx.numbers.isFlatCoordinates.isLevelSplit (t, false) k
  have hw : discWeight (fun s : (Fin m × Bool) × Fin 10 => x (s.1.1, s.2)) (t, false) k b =
      discWeight x t k b := by
    simp [discWeight, edgeGaps, edgeCount, arcSum]
  have hj' : (j : ℝ) + 1 ≤ x (t, k.castLE (by norm_num)) := by exact_mod_cast hj
  by_cases hb : b ∈ separatedCorners k
  · have := hsplit.nonpos b hb
    rw [hw] at this
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    intro h
    linarith
  · have h' := hsplit.le b hb
    rw [hw] at h'
    intro h
    simp only at h'
    linarith

include hspace hz hμ hzx hi in
/-- Two discs through one point have equal signed offsets at a common corner. -/
theorem signedBy_discWeight_congr {p : Fin (d.1 + 1) → ℝ} {t t' : Fin m}
    {v v' : stdSimplex ℝ (Fin 4)} (hv : placeMap V t v = p) (hv' : placeMap V t' v' = p)
    {k k' : Fin 7} {j j' : ℕ} (hj : j < x (t, k.castLE (by norm_num)))
    (hj' : j' < x (t', k'.castLE (by norm_num))) (hlev : discLevel x t k v - (j + 1) = 0)
    (hlev' : discLevel x t' k' v' - (j' + 1) = 0) {b b' : Fin 4} (hb : V t b = V t' b') :
    signedBy (μ (Fin.castAdd m t, k.castLE (by norm_num), j)) (discWeight x t k b - (j + 1)) =
      signedBy (μ (Fin.castAdd m t', k'.castLE (by norm_num), j'))
        (discWeight x t' k' b' - (j' + 1)) := by
  set A : ℝ := discWeight x t k b - (j + 1) with hA
  set A' : ℝ := discWeight x t' k' b' - (j' + 1) with hA'
  let ε : ℝ := 1 / (2 * (|A| + |A'| + 1))
  have hpos : 0 < |A| + |A'| + 1 := by positivity
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [abs_nonneg A, abs_nonneg A']
  have hsmall : ∀ B : ℝ, |B| ≤ |A| + |A'| → |ε * B| < 1 / 2 := fun B hB => by
    rw [abs_mul, abs_of_pos hε, div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity)
      two_pos]
    linarith
  let mv : stdSimplex ℝ (Fin 4) → Fin 4 → stdSimplex ℝ (Fin 4) := fun w c =>
    ⟨(1 - ε) • (w : Fin 4 → ℝ) + ε • Pi.single c 1,
      convex_stdSimplex ℝ (Fin 4) w.2 (single_mem_stdSimplex ℝ c) (sub_nonneg.2 hε1) hε.le
        (sub_add_cancel 1 ε)⟩
  have hmv : ∀ (s : Fin m) (w : stdSimplex ℝ (Fin 4)), placeMap V s w = p → ∀ c,
      placeMap V s (mv w c) = (1 - ε) • p + ε • Pi.single (V s c) 1 := fun s w hw c => by
    show placeMap V s ((1 - ε) • (w : Fin 4 → ℝ) + ε • Pi.single c 1) = _
    rw [map_add, map_smul, map_smul, hw]
    congr 2
    funext u
    simp [placeMap, Pi.single_apply, ite_apply]
  have hoff : ∀ (s : Fin m) (l : Fin 7) (i : ℕ) (w : stdSimplex ℝ (Fin 4)),
      discLevel x s l w - (i + 1) = 0 → ∀ c,
        discLevel x s l (mv w c) - (i + 1) = ε * (discWeight x s l c - (i + 1)) :=
    fun s l i w h0 c => by
      rw [discLevel_eq_sum] at h0 ⊢
      show ∑ b, ((1 - ε) • (w : Fin 4 → ℝ) + ε • Pi.single c 1 : Fin 4 → ℝ) b *
        discWeight x s l b - _ = _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        mul_assoc, ← Finset.mul_sum, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      linear_combination (1 - ε) * h0
  have hzlev : ∀ s l (w : Fin 4 → ℝ), discLevel z (Fin.castAdd m s) l w = discLevel x s l w :=
    fun s l w => discLevel_congr (hzx s) l w
  have hpe : placeMap V t (mv v b) = placeMap V t' (mv v' b') := by
    rw [hmv t v hv, hmv t' v' hv', hb]
  let P : Manifold3.tetrahedraSpace d :=
    ⟨placeMap V t (mv v b), hspace.symm.subset (mem_iUnion.2 ⟨_, _, mem_univ _, rfl⟩)⟩
  have h1 := hz.flatOffset_toSpace hμ (t := Fin.castAdd m t) (by rw [hzx]; exact hj)
    (y := mv v b) (by
      rw [hzlev, hoff t k j v hlev]
      exact hsmall _ (le_add_of_nonneg_right (abs_nonneg A')))
  have h2 := hz.flatOffset_toSpace hμ (t := Fin.castAdd m t') (by rw [hzx]; exact hj')
    (y := mv v' b') (by
      rw [hzlev, hoff t' k' j' v' hlev']
      exact hsmall _ (le_add_of_nonneg_left (abs_nonneg A)))
  rw [← hi _ _ P rfl, hzlev, hoff t k j v hlev, signedBy_mul] at h1
  rw [← hi _ _ P hpe.symm, hzlev, hoff t' k' j' v' hlev', signedBy_mul, h1] at h2
  exact mul_left_cancel₀ hε.ne' h2

include hspace hx hz hμ hzx hi in
/-- **The signed offsets near a point of the discs are one linear function.** -/
theorem exists_offsetWeights {p : Manifold3.tetrahedraSpace d} (hp : p ∈ flatSet V x) :
    ∃ w : Fin (d.1 + 1) → ℝ, ∀ (t : Fin m) (v : stdSimplex ℝ (Fin 4)),
      placeMap V t v = (p : Fin (d.1 + 1) → ℝ) → ∃ (k : Fin 7) (j : ℕ) (e : ZMod 2),
        j < x (t, k.castLE (by norm_num)) ∧ discLevel x t k v - (j + 1) = 0 ∧
          ∀ b, w (V t b) ≠ 0 ∧ w (V t b) = signedBy e (discWeight x t k b - (j + 1)) := by
  classical
  let At := {q : Fin m × stdSimplex ℝ (Fin 4) // placeMap V q.1 q.2 = (p : Fin (d.1 + 1) → ℝ)}
  choose K J hJ hlev using fun q : At => exists_disc_of_mem_flatSet hx hp q.2
  let r : At → Fin 4 → ℝ := fun q b => signedBy
    (μ (Fin.castAdd m q.1.1, (K q).castLE (by norm_num), J q))
    (discWeight x q.1.1 (K q) b - (J q + 1))
  -- towards a common vertex the offsets agree
  have hcons : ∀ (q q' : At) b b', V q.1.1 b = V q'.1.1 b' → r q b = r q' b' :=
    fun q q' b b' h => signedBy_discWeight_congr hspace hz hμ hzx hi q.2 q'.2 (hJ q) (hJ q')
      (hlev q) (hlev q') h
  have hr0 : ∀ (q : At) b, r q b ≠ 0 := fun q b h => by
    apply discWeight_sub_ne_zero hx (hJ q) b
    have := congrArg abs h
    simpa [r, abs_signedBy] using this
  refine ⟨fun v => if h : ∃ (q : At) (b : Fin 4), V q.1.1 b = v then r h.choose h.choose_spec.choose
    else 1, fun t v hv => ⟨K ⟨(t, v), hv⟩, J ⟨(t, v), hv⟩,
      μ (Fin.castAdd m t, (K ⟨(t, v), hv⟩).castLE (by norm_num), J ⟨(t, v), hv⟩),
      hJ ⟨(t, v), hv⟩, hlev ⟨(t, v), hv⟩,
      fun b => ?_⟩⟩
  have h : ∃ (q : At) (c : Fin 4), V q.1.1 c = V t b := ⟨⟨(t, v), hv⟩, b, rfl⟩
  beta_reduce
  rw [dif_pos h, hcons _ ⟨(t, v), hv⟩ _ b h.choose_spec.choose_spec]
  exact ⟨hr0 _ b, rfl⟩

/-- A linear function with the signed offsets at the corners has them in the tetrahedron. -/
theorem linear_placeMap_eq_signedBy (L : (Fin (d.1 + 1) → ℝ) →L[ℝ] ℝ) {t : Fin m} {k : Fin 7}
    {c : ℝ} {e : ZMod 2}
    (hL : ∀ b, L (Pi.single (V t b) 1) = signedBy e (discWeight x t k b - c))
    (u : stdSimplex ℝ (Fin 4)) :
    L (placeMap V t u) = signedBy e (discLevel x t k u - c) := by
  have hplace : placeMap V t u = ∑ b, (u : Fin 4 → ℝ) b • Pi.single (V t b) (1 : ℝ) := by
    simp [placeMap]
  rw [hplace, map_sum, discLevel_eq_sum, show c = ∑ b, (u : Fin 4 → ℝ) b * c by
    rw [← Finset.sum_mul, coord_sum, one_mul], ← Finset.sum_sub_distrib]
  simp only [map_smul, hL, smul_eq_mul, ← mul_sub]
  unfold signedBy
  split_ifs
  · rfl
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring

/-- Near a point every tetrahedron at a point is at that point. -/
theorem eventually_forall_mem_image_placeMap (p : Manifold3.tetrahedraSpace d) :
    ∀ᶠ q : Manifold3.tetrahedraSpace d in 𝓝 p, ∀ t,
      (q : Fin (d.1 + 1) → ℝ) ∈ (fun v : stdSimplex ℝ (Fin 4) => placeMap V t v) '' univ →
        (p : Fin (d.1 + 1) → ℝ) ∈ (fun v : stdSimplex ℝ (Fin 4) => placeMap V t v) '' univ := by
  refine eventually_all.2 fun t => ?_
  by_cases hp : (p : Fin (d.1 + 1) → ℝ) ∈
      (fun v : stdSimplex ℝ (Fin 4) => placeMap V t v) '' univ
  · exact Eventually.of_forall fun q _ => hp
  · have hcl : IsClosed ((fun v : stdSimplex ℝ (Fin 4) => placeMap V t v) '' univ) :=
      (isCompact_univ.image ((placeMap V t).continuous_of_finiteDimensional.comp
        continuous_subtype_val)).isClosed
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (hcl.isOpen_compl.mem_nhds hp)] with q hq hqt using absurd hqt hq

include hspace hx hz hμ hzx hi in
/-- **The flat surface is a proper submanifold.** -/
theorem isProperSubmanifold_flatSet
    (hM : TopManifold.IsTopologicalManifold 3 (Manifold3.tetrahedraSpace d))
    (hcl : IsClosed (flatSet V x)) :
    TopManifold.IsProperSubmanifold 3 2 (flatSet V x) := by
  classical
  have hV := hx.label_injective
  have hX : (tetraSpan V).space = Manifold3.tetrahedraSpace d := by
    rw [hspace, space_tetraSetComplex]
    exact iUnion_congr fun t => (image_placeMap_eq_closedFace hV t).symm
  have hK := finite_faces_spanComplex (F := Set.range (tetraSet V))
  have hPL := Canon.isPLManifoldSet_of_isTopologicalManifoldWithBoundary hK
    (hM.toOther.of_homeomorph (Homeomorph.setCongr hX.symm))
  refine ⟨by norm_num, hcl, fun p hp => ?_⟩
  obtain ⟨w, hw⟩ := exists_offsetWeights hspace hx hz hμ hzx hi hp
  let L : (Fin (d.1 + 1) → ℝ) →L[ℝ] ℝ :=
    ∑ v, w v • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d.1 + 1) => ℝ) v
  have hLv : ∀ u, L u = ∑ v, w v * u v := fun u => by simp [L]
  let P : (Fin (d.1 + 1) → ℝ) → ℝ := fun u => L u
  have hmap : ∀ u ∈ (tetraSpan V).space, Canon.vertexMap (tetraSpan V) P u = L u := fun u hu => by
    obtain ⟨f, hf, huf⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hu
    exact Canon.vertexMap_eq_affine hf huf (g := L.toContinuousAffineMap) fun v _ => rfl
  -- the function in a tetrahedron at the point
  have hLt : ∀ (t : Fin m) (v : stdSimplex ℝ (Fin 4)),
      placeMap V t v = (p : Fin (d.1 + 1) → ℝ) → ∃ k j e,
      j < x (t, k.castLE (by norm_num)) ∧ discLevel x t k v - (j + 1) = 0 ∧
        ∀ u : stdSimplex ℝ (Fin 4),
          L (placeMap V t u) = signedBy e (discLevel x t k u - (j + 1)) := by
    intro t v hv
    obtain ⟨k, j, e, hj, hlev, hwb⟩ := hw t v hv
    refine ⟨k, j, e, hj, hlev, linear_placeMap_eq_signedBy L fun b => ?_⟩
    rw [← (hwb b).2]
    simp [hLv, Pi.single_apply]
  have hpX : (p : Fin (d.1 + 1) → ℝ) ∈ (tetraSpan V).space := hX.symm.subset p.2
  refine hasFlatChartAt_or_hasBoundaryChartAt_level hX hK hPL (P := P) (x := p) ?_ ?_ ?_
  · obtain ⟨u, v, -, hv⟩ := id hp
    obtain ⟨k, j, e, -, hlev, hL⟩ := hLt u v hv
    rw [hmap _ hpX, ← hv, hL, hlev]
    simp [signedBy]
  · intro f hf hpf v hvf
    obtain ⟨s, ⟨-, -, ⟨t, rfl⟩, hs⟩, rfl⟩ := hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hvf
    obtain ⟨b, rfl⟩ := (mem_tetraSet V).1 (hs ha)
    have hpt := convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.2 (Finset.map_subset_map.2 hs))
      (Canon.openFace_subset_convexHull _ hpf)
    rw [Canon.convexHull_map_unitVertex] at hpt
    obtain ⟨v, hv⟩ :=
      IsPairingOf.exists_toRealisation_eq hV (show _ ∈ closedFace (tetraSet V t) from
      ⟨hpt.1, hpt.2⟩)
    rw [toRealisation_eq_placeMap] at hv
    obtain ⟨_, _, _, -, -, hwb⟩ := hw t v hv
    show L (Pi.single (V t b) 1) ≠ 0
    rw [hLv]
    simpa [Pi.single_apply] using (hwb b).1
  -- near the point the discs are the level
  · have hsm : ∀ᶠ q : Manifold3.tetrahedraSpace d in 𝓝 p, |L q| < 1 / 2 := by
      refine (isOpen_lt (L.continuous.comp continuous_subtype_val).abs
        continuous_const).mem_nhds ?_
      obtain ⟨u, v, -, hv⟩ := id hp
      obtain ⟨k, j, e, -, hlev, hL⟩ := hLt u v hv
      show |L p| < 1 / 2
      rw [← hv, hL, hlev]
      simp [signedBy]
    filter_upwards [hsm, eventually_forall_mem_image_placeMap (V := V) p] with q hLq hqp
    obtain ⟨t, u, -, hu⟩ := by simpa only [hspace, mem_iUnion, mem_image] using q.2
    obtain ⟨v, -, hv⟩ := hqp t ⟨u, mem_univ _, hu⟩
    obtain ⟨k, j, e, hj, -, hL⟩ := hLt t v hv
    rw [hmap _ (hX.symm.subset q.2), ← hu, hL]
    have hlt : |discLevel x t k u - (j + 1)| < 1 / 2 := by
      rwa [← hu, hL, abs_signedBy] at hLq
    constructor
    · intro hqS
      obtain ⟨k', j', hj', h'⟩ := exists_disc_of_mem_flatSet hx hqS hu
      obtain ⟨rfl, rfl⟩ := hx.numbers.eq_of_near hj' hj (by rw [h']; norm_num) hlt
      rw [h']
      simp [signedBy]
    · intro h0
      refine ⟨t, u, ⟨k, j, hj, mem_singleton_iff.2 ?_⟩, hu⟩
      have := congrArg abs h0
      simpa [abs_signedBy] using this

end NormalSurfaces.Haken.Hierarchy
