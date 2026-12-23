import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.PlacedOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingFramedSurgery
import Canon.Other.Proofs.Lemmas.Topology.InverseOn

/-!
# The orientations of the pieces

Maps of the three pieces into the result of surgery that are, on an open band of each, the
placement followed by the gluing preserve or reverse orientation as the band does: each point of a
piece off the cells is joined to the band inside a chamber, along a convex set that misses the
cells.

## Main results

* `Canon.ChainMail.IsOrientedCellChart.firstPiece_preserving`, `secondPiece_reversing`,
  `Canon.ChainMail.thirdPiece_preserving`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.ChainMail

/-- The list of the point of height `2/3` with least coordinate zero and no lead. -/
theorem rimPoint_mem_chamber : (![4 / 9, 4 / 9, 1 / 9, 0] : Fin 4 → ℝ) ∈ chamber := by
  simp [chamber]; norm_num

/-- A point off the cells of the tetrahedra lies in a convex set of lists off them which holds all
lists of height over `2/5` with least coordinate zero. -/
theorem exists_convex_off_tetCells {a : Fin 4 → ℝ}
    (ha : ¬(a 0 + a 1 - 2 * a 2 ≤ 2 / 5 ∧ 3 / 32 ≤ a 3)) :
    ∃ Q : Set (Fin 4 → ℝ), Convex ℝ Q ∧ a ∈ Q ∧
      (∀ c ∈ Q, ¬(c 0 + c 1 - 2 * c 2 ≤ 2 / 5 ∧ 3 / 32 ≤ c 3)) ∧
      ∀ c : Fin 4 → ℝ, 2 / 5 < c 0 + c 1 - 2 * c 2 → c 3 = 0 → c ∈ Q := by
  rcases lt_or_ge (2 / 5) (a 0 + a 1 - 2 * a 2) with h | h
  · exact ⟨_, convex_halfSpace_gt isLinearMap_chamberHeight _, h,
      fun c hc hcc => hcc.1.not_gt hc, fun c hc _ => hc⟩
  · refine ⟨_, convex_halfSpace_lt (f := fun c : Fin 4 → ℝ => c 3)
      ⟨fun u v => rfl, fun r u => rfl⟩ (3 / 32), not_le.1 (not_and.1 ha h),
      fun c hc hcc => hcc.2.not_gt hc, fun c _ hc => show c 3 < 3 / 32 by rw [hc]; norm_num⟩

variable {n : ℕ} [Nontrivial (Fin n)] {T : OrientedSingularManifold (Fin n)}
  {L : SpatialFramedLink} {P : Placement T L} {M : ClosedOrientedManifold 3}
  {h : Space T → M.carrier} {g' : M.carrier → Space T} {N : ClosedOrientedManifold 3}
  {ψ : SphereThree → N.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → N.carrier}

/-- Every point of the first piece lies in a chamber. -/
theorem exists_chamberMap_eq_of_mem_firstPiece {x : Space T} (hx : x ∈ firstPiece T) :
    ∃ (t : T.Simplex 3) (σ : Equiv.Perm (Fin 4)) (a : chamber), chamberMap t σ a = x := by
  rcases hx with hx | hx
  · exact exists_chamberMap_eq_of_height_lt
      (((mem_lowSet_iff_cutHeight (by norm_num) x).1 hx).trans_lt (by norm_num))
  · obtain ⟨e, he⟩ := mem_iUnion.1 hx
    obtain ⟨h₀, h₁⟩ := pos_of_mem_handle_inl he
    exact exists_chamberMap_eq (fun h => zero_ne_one (e.injective h)) h₀ h₁

/-- A placed point off the heights of the rings is off the link. -/
theorem sphereMap_notMem_sphereImage {x : Space T} (hx : x ∈ lowSet T (2 / 3))
    (h₁ : height x ≠ 1 / 2) (h₂ : height x ≠ 3 / 5) : sphereMap P x ∉ L.toLink.sphereImage := by
  rintro ⟨p, hp, e⟩
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hp
  obtain ⟨c, rfl⟩ := P.comp.surjective i
  obtain ⟨z, hz, hze⟩ := (P.range_curve c).subset (mem_range_self s)
  rw [sphereMap_of_mem hx, ← hze] at e
  obtain rfl : z = ⟨x, hx⟩ := P.injective (toSphereThree_injective e)
  rcases c with c | c
  · obtain ⟨hl, hh⟩ := edgeRing_subset_levelSet c hz
    exact h₁ (le_antisymm ((mem_lowSet_iff_cutHeight (by norm_num) x).1 hl)
      ((mem_highSet_iff_cutHeight (by norm_num) x).1 hh))
  · obtain ⟨hl, hh⟩ := triangleRing_subset_levelSet c hz
    exact h₂ (le_antisymm ((mem_lowSet_iff_cutHeight (by norm_num) x).1 hl)
      ((mem_highSet_iff_cutHeight (by norm_num) x).1 hh))

omit [Nontrivial (Fin n)] in
/-- Off the link the gluing map preserves orientation. -/
theorem exterior_preserving (g : L.toLink.IsSurgeryGluing N.orientation P.tube ψ σ)
    {q : SphereThree} (hq : q ∉ L.toLink.sphereImage) :
    IsTopologicallyOrientationPreservingAt (ManifoldOrientation.sphere 3) N.orientation ψ q :=
  isTopologicallyOrientationPreservingAt_of_preservesOrientation
    L.toLink.isClosed_sphereImage.isOpen_compl hq
    (fun p hp => (g.exterior_localDiffeomorph p hp).contMDiffAt.continuousAt.continuousWithinAt)
    g.exterior_injective ((g.exterior_localDiffeomorph q hq).mdifferentiableAt (by simp))
    (g.preservesOrientationAt_exterior hq L.toLink.isClosed_sphereImage)

omit [Nontrivial (Fin n)] in
/-- A map which near a point is a map into the sphere followed by the gluing carries there the
orientation as the former does. -/
theorem at_of_eq_exterior (g : L.toLink.IsSurgeryGluing N.orientation P.tube ψ σ)
    {G : M.carrier → SphereThree} {F : M.carrier → N.carrier} {O : Set M.carrier} (hO : IsOpen O)
    {y : M.carrier} (hy : y ∈ O) (hGc : ContinuousOn G O) (hGi : InjOn G O)
    (hq : G y ∉ L.toLink.sphereImage) (hF : ∀ z ∈ O, F z = ψ (G z))
    {o : ManifoldOrientation (𝓡 3) M.carrier}
    (hG : IsTopologicallyOrientationPreservingAt o (ManifoldOrientation.sphere 3) G y) :
    IsTopologicallyOrientationPreservingAt o N.orientation F y :=
  ((isTopologicallyOrientationPreservingAt_comp_iff hO hy hGc hGi
    L.toLink.isClosed_sphereImage.isOpen_compl hq
    (fun p hp => (g.exterior_localDiffeomorph p hp).contMDiffAt.continuousAt.continuousWithinAt)
    g.exterior_injective hG).2 (exterior_preserving g hq)).congr
    (eventuallyEq_of_mem (hO.mem_nhds hy) fun z hz => (hF z hz).symm)

namespace IsOrientedCellChart

variable (hh : IsOrientedCellChart P M h g')
include hh

/-- A map of the first piece which below height `23/50` is the placement followed by the gluing
preserves orientation off the cells. -/
theorem firstPiece_preserving (g : L.toLink.IsSurgeryGluing N.orientation P.tube ψ σ)
    {f : Space T → N.carrier} (hc : ContinuousOn f (firstPiece T))
    (hi : InjOn f (firstPiece T)) (hf : ∀ x, height x < 23 / 50 → f x = ψ (sphereMap P x))
    {x : Space T} (hx : x ∈ offCells T) :
    IsTopologicallyOrientationPreservingAt M.orientation N.orientation (f ∘ g') (h x) := by
  have hsub : offCells T ⊆ firstPiece T := fun z hz =>
    mem_firstPiece_iff.2 fun v hv => hz v (interior_subset hv)
  obtain ⟨hfc, hfi⟩ := hh.cellChart.continuousOn_injOn_comp hh.leftInvOn subset_rfl (hc.mono hsub)
    (hi.mono hsub)
  obtain ⟨t, σ', a, rfl⟩ := exists_chamberMap_eq_of_mem_firstPiece (hsub hx)
  let b : chamber := ⟨_, centre_mem_chamber⟩
  obtain ⟨Q, hQ, haQ, hQoff, hQmem⟩ := exists_convex_off_vertexCells (not_cell_of_mem_offCells hx)
  have hbQ : b.1 ∈ Q := hQmem _ (by simp [b]; norm_num) (by simp [b])
  set O : Set (Space T) := offCells T ∩ {z | height z < 23 / 50}
  have hbO : chamberMap t σ' b ∈ O := ⟨chamberMap_mem_offCells (hQoff _ hbQ), by
    show height _ < _
    rw [height_chamberMap]
    simp [b]; norm_num⟩
  have hlow : O ⊆ lowSet T (2 / 3) := fun z hz =>
    mem_lowSet_of_height_lt (by norm_num : (23 : ℝ) / 50 ≤ 2 / 3) hz.2
  obtain ⟨hGc, hGi⟩ := hh.cellChart.continuousOn_injOn_comp hh.leftInvOn (O := O) inter_subset_left
    ((continuousOn_sphereMap (P := P)).mono hlow) ((injOn_sphereMap (P := P)).mono hlow)
  have hKU : chamberMap t σ' '' (Subtype.val ⁻¹' Q) ⊆ offCells T := by
    rintro _ ⟨c, hc, rfl⟩
    exact chamberMap_mem_offCells (hQoff _ hc)
  refine (at_iff_of_isPreconnected (hh.cellChart.isOpen_image isOpen_offCells subset_rfl) hfc hfi
    ((isPreconnected_image_chamberMap t σ' hQ).image h (hh.cellChart.continuousOn.mono hKU))
    (image_mono hKU) (mem_image_of_mem h (mem_image_of_mem _ (x := a) haQ))
    (mem_image_of_mem h (mem_image_of_mem _ (x := b) hbQ))).2
    (at_of_eq_exterior g (hh.cellChart.isOpen_image
      (isOpen_offCells.inter (isOpen_lt continuous_height continuous_const)) inter_subset_left)
      (mem_image_of_mem h hbO) hGc hGi ?_ ?_
      (hh.sphereMap_preserving hbO.1 (lt_trans hbO.2 (by norm_num))))
  · show sphereMap P (g' (h _)) ∉ _
    rw [hh.leftInvOn hbO.1]
    exact sphereMap_notMem_sphereImage (hlow hbO) (lt_trans hbO.2 (by norm_num)).ne
      (lt_trans hbO.2 (by norm_num)).ne
  · rintro _ ⟨z, hz, rfl⟩
    show f (g' (h z)) = _
    rw [comp_apply, hh.leftInvOn hz.1]
    exact hf _ hz.2

/-- A map of the second piece which between the heights `11/25` and `23/50` is the placement
upside down followed by the gluing reverses orientation off the cells. -/
theorem secondPiece_reversing (g : L.toLink.IsSurgeryGluing N.orientation P.tube ψ σ)
    {f : Space T → N.carrier} (hc : ContinuousOn f (secondPiece T))
    (hi : InjOn f (secondPiece T))
    (hf : ∀ x, 11 / 25 < height x → height x < 23 / 50 → f x = ψ (middleMap P x))
    {x : Space T} (hx : x ∈ offCells T) (hx' : ∀ t, x ∉ tetCell T t) :
    IsTopologicallyOrientationPreservingAt (-M.orientation) N.orientation (f ∘ g') (h x) := by
  set U : Set (Space T) := offCells T ∩ {z | ∀ t, z ∉ tetCell T t}
  have hU : IsOpen U := by
    refine isOpen_offCells.inter ?_
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun t => (isClosed_tetCell t).isOpen_compl
  have hsub : U ⊆ secondPiece T := fun z hz => mem_secondPiece_iff.2
    ⟨fun v hv => hz.1 v (interior_subset hv), fun t ht => hz.2 t (interior_subset ht)⟩
  obtain ⟨hfc, hfi⟩ := hh.cellChart.continuousOn_injOn_comp hh.leftInvOn (O := U) inter_subset_left
    (hc.mono hsub) (hi.mono hsub)
  obtain ⟨t, σ', a, rfl⟩ := exists_chamberMap_eq_of_mem_firstPiece
    (mem_firstPiece_iff.2 fun v hv => hx v (interior_subset hv))
  let b : chamber := ⟨_, bandPoint_mem_chamber⟩
  obtain ⟨Q, hQ, haQ, hQoff, hQmem⟩ := exists_convex_off_vertexCells (not_cell_of_mem_offCells hx)
  obtain ⟨Q', hQ', haQ', hQoff', hQmem'⟩ := exists_convex_off_tetCells (a := a.1) fun hcell =>
    let ⟨t', ht'⟩ := exists_mem_tetCell_chamberMap_iff.2 hcell
    hx' t' ht'
  have hbQ : b.1 ∈ Q ∩ Q' := ⟨hQmem _ (by simp [b]; norm_num) (by simp [b]),
    hQmem' _ (by simp [b]; norm_num) (by simp [b])⟩
  set O : Set (Space T) := offCells T ∩ {z | 11 / 25 < height z ∧ height z < 23 / 50}
  have hOband : O ⊆ {z | 2 / 5 < height z ∧ height z < 3 / 5} := fun z hz =>
    ⟨lt_trans (by norm_num) hz.2.1, hz.2.2.trans (by norm_num)⟩
  have hb : chamberMap t σ' b ∈ O := ⟨chamberMap_mem_offCells (hQoff _ hbQ.1), by
    show _ ∧ _
    rw [height_chamberMap]
    simp [b]; norm_num⟩
  have hO : IsOpen O := isOpen_offCells.inter ((isOpen_lt continuous_const continuous_height).inter
    (isOpen_lt continuous_height continuous_const))
  obtain ⟨hGc, hGi⟩ := hh.cellChart.continuousOn_injOn_comp hh.leftInvOn (O := O) inter_subset_left
    ((continuousOn_middleMap_band P).mono hOband) ((injOn_middleMap_band P).mono hOband)
  have hKU : chamberMap t σ' '' (Subtype.val ⁻¹' (Q ∩ Q')) ⊆ U := by
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨chamberMap_mem_offCells (hQoff _ hc.1),
      fun t' ht' => hQoff' _ hc.2 (exists_mem_tetCell_chamberMap_iff.1 ⟨t', ht'⟩)⟩
  have hz := height_levelShift_middle (hOband hb).1.le (hOband hb).2.le
  refine (at_iff_of_isPreconnected (hh.cellChart.isOpen_image hU inter_subset_left) hfc hfi
    ((isPreconnected_image_chamberMap t σ' (hQ.inter hQ')).image h
      (hh.cellChart.continuousOn.mono (hKU.trans inter_subset_left))) (image_mono hKU)
    (mem_image_of_mem h (mem_image_of_mem _ (x := a) ⟨haQ, haQ'⟩))
    (mem_image_of_mem h (mem_image_of_mem _ (x := b) hbQ))).2
    (at_of_eq_exterior g (hh.cellChart.isOpen_image hO inter_subset_left)
      (mem_image_of_mem h hb) hGc hGi ?_ ?_
      ((neg_neg (ManifoldOrientation.sphere 3)) ▸
        (hh.middleMap_reversing hb.1 (hOband hb).1 (hOband hb).2).neg))
  · show middleMap P (g' (h _)) ∉ _
    rw [hh.leftInvOn hb.1]
    exact sphereMap_notMem_sphereImage
      (mem_lowSet_of_height_lt le_rfl (hz.trans_lt (by linarith [hb.2.1])))
      (by rw [hz]; linarith [hb.2.2]) (by rw [hz]; linarith [hb.2.1])
  · rintro _ ⟨z, hz', rfl⟩
    show f (g' (h z)) = _
    rw [comp_apply, hh.leftInvOn hz'.1]
    exact hf _ hz'.2.1 hz'.2.2

end IsOrientedCellChart

/-- A map of the third piece which off the placed dual handlebody is the gluing preserves
orientation off the placed cells. -/
theorem thirdPiece_preserving (hh : IsCellChart h)
    (g : L.toLink.IsSurgeryGluing N.orientation P.tube ψ σ)
    {f : SphereThree → N.carrier} (hc : ContinuousOn f (thirdPiece P))
    (hi : InjOn f (thirdPiece P)) (hf : ∀ q ∉ sphereMap P '' lowSet T (2 / 3), f q = ψ q)
    {q : SphereThree} (hq : ∀ t, q ∉ sphereMap P '' tetCell T t) :
    IsTopologicallyOrientationPreservingAt (ManifoldOrientation.sphere 3) N.orientation f q := by
  have hcell : ∀ t, tetCell T t ⊆ lowSet T (2 / 3) := fun t =>
    inter_subset_left.trans (lowSet_mono (by norm_num))
  set U := {p : SphereThree | ∀ t, p ∉ sphereMap P '' tetCell T t}
  have hU : IsOpen U := by
    simp only [U, ofPred_forall]
    exact isOpen_iInter_of_finite fun t => (((isClosed_tetCell t).isCompact.image_of_continuousOn
      (continuousOn_sphereMap.mono (hcell t))).isClosed).isOpen_compl
  have hsub : ∀ p ∈ U, p ∈ thirdPiece P := fun p hp => (mem_thirdPiece_iff P).2 fun t ht => by
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := ht
    exact hp t ⟨x.1, interior_subset hx, sphereMap_of_mem x.2⟩
  have hfc := hc.mono hsub
  have hfi := hi.mono hsub
  set A := sphereMap P '' lowSet T (2 / 3)
  have hA : IsOpen Aᶜ := ((isClosed_lowSet _).isCompact.image_of_continuousOn
    continuousOn_sphereMap).isClosed.isOpen_compl
  have hout : ∀ p ∉ A, IsTopologicallyOrientationPreservingAt (ManifoldOrientation.sphere 3)
      N.orientation f p := fun p hp => by
    refine (exterior_preserving g fun hm => hp ?_).congr
      (eventuallyEq_of_mem (hA.mem_nhds hp) fun z hz => (hf z hz).symm)
    obtain ⟨r, hr, rfl⟩ := hm
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hr
    obtain ⟨c, rfl⟩ := P.comp.surjective i
    obtain ⟨z, -, hze⟩ := (P.range_curve c).subset (mem_range_self s)
    exact ⟨z.1, z.2, (sphereMap_of_mem z.2).trans (congrArg toSphereThree hze)⟩
  by_cases hqA : q ∉ A
  · exact hout q hqA
  obtain ⟨x, hx, rfl⟩ := not_not.1 hqA
  obtain ⟨t, σ', a, rfl⟩ := exists_chamberMap_eq_of_height_lt
    (((mem_lowSet_iff_cutHeight (by norm_num) x).1 hx).trans_lt (by norm_num))
  let b : chamber := ⟨_, rimPoint_mem_chamber⟩
  obtain ⟨Q, hQ, haQ, hQoff, hQmem⟩ := exists_convex_off_tetCells (a := a.1) fun hcell' =>
    let ⟨t', ht'⟩ := exists_mem_tetCell_chamberMap_iff.2 hcell'
    hq t' (mem_image_of_mem _ ht')
  set Q' := {c : Fin 4 → ℝ | c 0 + c 1 - 2 * c 2 ≤ 2 / 3} ∩ Q
  have hlow : ∀ c : chamber, c.1 0 + c.1 1 - 2 * c.1 2 ≤ 2 / 3 →
      chamberMap t σ' c ∈ lowSet T (2 / 3) := fun c hc' =>
    (mem_lowSet_iff_cutHeight (by norm_num) _).2 (height_chamberMap.trans_le hc')
  have haQ' : a.1 ∈ Q' :=
    ⟨(height_chamberMap (t := t) (σ := σ')).symm.trans_le
      ((mem_lowSet_iff_cutHeight (by norm_num) _).1 hx), haQ⟩
  have hbQ' : b.1 ∈ Q' :=
    ⟨show b.1 0 + b.1 1 - 2 * b.1 2 ≤ 2 / 3 by simp [b]; norm_num,
      hQmem _ (by simp [b]; norm_num) (by simp [b])⟩
  have hKU : ∀ c : chamber, c.1 ∈ Q' → sphereMap P (chamberMap t σ' c) ∈ U := by
    rintro c hc' t' ⟨z, hz, hze⟩
    rw [injOn_sphereMap (hcell t' hz) (hlow c hc'.1) hze] at hz
    exact hQoff _ hc'.2 (exists_mem_tetCell_chamberMap_iff.1 ⟨t', hz⟩)
  refine (at_iff_of_isPreconnected hU hfc hfi ((isPreconnected_image_chamberMap t σ'
    ((convex_halfSpace_le isLinearMap_chamberHeight _).inter hQ)).image (sphereMap P)
    (continuousOn_sphereMap.mono ?_)) ?_
    (mem_image_of_mem _ (mem_image_of_mem _ (x := a) haQ'))
    (mem_image_of_mem _ (mem_image_of_mem _ (x := b) hbQ'))).2 ?_
  · rintro _ ⟨c, hc', rfl⟩
    exact hlow c hc'.1
  · rintro _ ⟨_, ⟨c, hc', rfl⟩, rfl⟩
    exact hKU c hc'
  -- the rim is approached from outside the placed handlebody
  obtain ⟨V, hV, hVo, hbV⟩ := eventually_nhds_iff.1
    (IsTopologicallyOrientationPreservingAt.eventually_iff (o := ManifoldOrientation.sphere 3)
      (o' := N.orientation) hU hfc hfi (hKU b hbQ'))
  by_contra hneg
  have hVA : V ⊆ A := fun p hp => by_contra fun hpA => hneg ((hV p hp).1 (hout p hpA))
  have : Nonempty (Space T) := ⟨chamberMap t σ' b⟩
  have : Nonempty SphereThree := ⟨toSphereThree 0⟩
  -- shrink the neighbourhood off the placed cells of the vertices
  set C := sphereMap P '' (lowSet T (2 / 3) ∩ ⋃ v, vertexCell T v)
  have hCc : IsClosed C := ((isClosed_lowSet _).inter
    (isClosed_iUnion_of_finite fun v => isClosed_vertexCell v)).isCompact.image_of_continuousOn
      (continuousOn_sphereMap.mono inter_subset_left) |>.isClosed
  have hbC : sphereMap P (chamberMap t σ' b) ∉ C := by
    rintro ⟨z, ⟨hz, hzc⟩, hze⟩
    obtain rfl := injOn_sphereMap hz (hlow b hbQ'.1) hze
    obtain ⟨v, hv⟩ := mem_iUnion.1 hzc
    have := (exists_mem_vertexCell_chamberMap_iff.1 ⟨v, hv⟩).2
    simp [b] at this
    linarith
  set V' := V ∩ Cᶜ
  have hV'o : IsOpen V' := hVo.inter hCc.isOpen_compl
  have hV'A : V' ⊆ A := inter_subset_left.trans hVA
  have hmaps : MapsTo (invFunOn (sphereMap P) (lowSet T (2 / 3))) V' (offCells T) :=
    fun p hp v hv => hp.2 ⟨_, ⟨invFunOn_mem (hV'A hp), mem_iUnion.2 ⟨v, hv⟩⟩,
      invFunOn_eq (hV'A hp)⟩
  set F := h ∘ invFunOn (sphereMap P) (lowSet T (2 / 3))
  have hFc : ContinuousOn F V' := hh.continuousOn.comp
    ((continuousOn_invFunOn (isClosed_lowSet _).isCompact continuousOn_sphereMap
      injOn_sphereMap).mono hV'A) hmaps
  have hFi : InjOn F V' := fun p hp p' hp' e => by
    rw [← invFunOn_eq (hV'A hp), ← invFunOn_eq (hV'A hp'), hh.injOn (hmaps hp) (hmaps hp') e]
  obtain ⟨S, hSs, hSf⟩ := PLSmoothing.exists_openPartialHomeomorph_of_injOn (n := 3)
    (fun y : SphereThree => by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact mem_univ y)
    (fun y : M.carrier => by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact mem_univ y)
    hV'o hFc hFi
  have hmem : chamberMap t σ' b ∈ interior (lowSet T (2 / 3)) := by
    refine interior_maximal (t := offCells T ∩ h ⁻¹' S.target) (fun z hz => ?_)
      (hh.continuousOn.isOpen_inter_preimage isOpen_offCells S.open_target) ?_
    · have hm := S.map_target hz.2
      rw [hSs] at hm
      have e := S.right_inv hz.2
      rw [hSf] at e
      exact hh.injOn (hmaps hm) hz.1 e ▸ invFunOn_mem (hV'A hm)
    · have hbV' : sphereMap P (chamberMap t σ' b) ∈ S.source := hSs ▸ ⟨hbV, hbC⟩
      have hinv := (injOn_sphereMap (P := P)).leftInvOn_invFunOn (hlow b hbQ'.1)
      refine ⟨hinv ▸ hmaps (show sphereMap P (chamberMap t σ' b) ∈ V' from ⟨hbV, hbC⟩), ?_⟩
      have := S.map_source hbV'
      rwa [hSf, show F (sphereMap P (chamberMap t σ' b)) = h (chamberMap t σ' b) from
        congrArg h hinv] at this
  refine notMem_interior_of_segment edgeMiddle_mem_chamber (a := b) (fun r hr _ c hc' hcl => ?_)
    hmem
  have hh := height_chamberMap.symm.trans_le ((mem_lowSet_iff_cutHeight (by norm_num) _).1 hcl)
  rw [hc'] at hh
  simp [b] at hh
  linarith

end Canon.ChainMail

end
