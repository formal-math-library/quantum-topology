/-
Cutting a surface along wide strips.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.EndComponents
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Part
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.StripCollars
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Sides
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Structures

/-!
# Cutting a surface along strips

A surface that contains wide holomorphic strips off its collars is glued from these strips, together
with thin strips at its incoming boundaries, and from the rest, which is the surface without the
middle arcs of the strips.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.IsWideStrips`: wide strips in a surface.
* `StatementNotions.OpenModuli.SurfaceFamily.seam`: the collars along which it is cut.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsWideStrips.exists_isComposite`
-/

open ChainFactorization Set Filter Function Topology Manifold TopologicalSpace
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

attribute [local instance] inhabitedExtendedSimplex

/-- Every point off the half-circle of radius `3` lies in one of the two halves. -/
theorem exists_seamMap_eq {z : EuclideanHalfSpace 2} (h : 3 / 8 < ‖z.1‖) (h' : ‖z.1‖ < 24)
    (h3 : ‖z.1‖ ≠ 3) : ∃ (s : Bool) (y : halfAnnulus), seamMap s y.1 = z := by
  have h0 : 0 < ‖z.1‖ := by linarith
  rcases h3.lt_or_gt with h3 | h3
  · have h1 : ‖(dilation (t := 8 / 3) (by norm_num) z).1‖ = 8 / 3 * ‖z.1‖ := by
      rw [coe_dilation, norm_smul]
      norm_num
    have h2 := norm_halfTurn (dilation (t := 8 / 3) (by norm_num) z)
    rw [h1] at h2
    refine ⟨true, ⟨halfTurn (dilation (t := 8 / 3) (by norm_num) z), ?_, ?_⟩, ?_⟩
    · rw [h2, lt_div_iff₀ (by positivity)]
      linarith
    · rw [h2, div_lt_iff₀ (by positivity)]
      linarith
    · rw [seamMap, if_pos rfl, halfTurn_halfTurn (norm_pos_iff.1 (h1 ▸ by positivity))]
      refine Subtype.ext ?_
      rw [coe_dilation, coe_dilation, smul_smul]
      norm_num
  · have h1 : ‖(dilation (t := 1 / 3) (by norm_num) z).1‖ = 1 / 3 * ‖z.1‖ := by
      rw [coe_dilation, norm_smul]
      norm_num
    refine ⟨false, ⟨dilation (t := 1 / 3) (by norm_num) z, ?_, ?_⟩, Subtype.ext ?_⟩
    · rw [h1]
      linarith
    · rw [h1]
      linarith
    · simp [seamMap, coe_dilation, smul_smul]

namespace SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {ι : Type}

/-- Disjoint embeddings of the half-plane without the origin in the rest of a surface off its
collars that are holomorphic between the radii `3 / 8` and `24`. -/
structure IsWideStrips (Z : SurfaceFamily α β 0) (w : ι → EuclideanHalfSpace 2 → Z.carrier) :
    Prop where
  isLocalDiffeomorphAt : ∀ i z, z.1 ≠ 0 → IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (w i) z
  eq_of_eq : ∀ {i j z z'}, z.1 ≠ 0 → z'.1 ≠ 0 → w i z = w j z' → i = j ∧ z = z'
  notMem_collars : ∀ i z, z.1 ≠ 0 → w i z ∉ Z.collars
  holomorphic : ∀ i b z, 3 / 8 < ‖z.1‖ → ‖z.1‖ < 24 → ∀ v : Plane,
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (w i) z (planeI v) = Z.J b (w i z) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (w i) z v)

variable {Z : SurfaceFamily α β 0} {w : ι → EuclideanHalfSpace 2 → Z.carrier}

/-- The collars along which a surface with wide strips is cut: the incoming ones and the two halves
of the strips. -/
def seam (Z : SurfaceFamily α β 0) (w : ι → EuclideanHalfSpace 2 → Z.carrier) :
    Fin α.numOpen ⊕ ι × Bool → halfAnnulus → Z.carrier :=
  Sum.elim (fun k => Z.incoming k default) fun p z => w p.1 (seamMap p.2 z.1)

/-- The incoming collars and the parts of the strips between the radii `3 / 8` and `24`. -/
def stripPart (Z : SurfaceFamily α β 0) (w : ι → EuclideanHalfSpace 2 → Z.carrier) :
    Fin α.numOpen ⊕ ι → Set Z.carrier :=
  Sum.elim (fun k => range (Z.incoming k default)) fun k =>
    w k '' {z | 3 / 8 < ‖z.1‖ ∧ ‖z.1‖ < 24}

/-- The middle arcs of the strips. -/
def cuts (Z : SurfaceFamily α β 0) (w : ι → EuclideanHalfSpace 2 → Z.carrier) : Set Z.carrier :=
  ⋃ k, w k '' {z | ‖z.1‖ = 3}

/-- A surface that is cut along wide strips into these strips, together with thin strips at the
incoming boundaries, and the rest. -/
structure StripCut (Z : SurfaceFamily α β 0) (w : ι → EuclideanHalfSpace 2 → Z.carrier) where
  /-- The boundaries along which the two parts are glued. -/
  middle : OpenClosedBoundary L
  /-- The seams of these boundaries. -/
  index : Fin middle.numOpen ≃ Fin α.numOpen ⊕ ι × Bool
  /-- The strips. -/
  strips : SurfaceFamily α middle 0
  /-- The rest. -/
  rest : SurfaceFamily middle β 0
  /-- The inclusion of the strips. -/
  left : ExtendedSimplex 0 → strips.carrier → Z.carrier
  /-- The inclusion of the rest. -/
  right : ExtendedSimplex 0 → rest.carrier → Z.carrier
  isComposite : IsComposite strips rest Z left right
  range_left : ∀ b, range (left b) = ⋃ k, Z.stripPart w k
  range_right : ∀ b, range (right b) = (Z.cuts w)ᶜ
  left_outgoing : ∀ b k z, left b (strips.outgoing k b z) = Z.seam w (index k) z

namespace IsWideStrips

/-- The seams are collars. -/
theorem isCollar_seam (h : Z.IsWideStrips w) (k : Fin α.numOpen ⊕ ι × Bool) :
    IsCollar Z.J (fun _ => Z.seam w k) univ := by
  rcases k with k | ⟨k, s⟩
  · have h1 := Z.isCollar_incoming k
    have h2 : (fun _ => Z.incoming k default) = Z.incoming k :=
      funext fun b => congrArg (Z.incoming k) (Subsingleton.elim _ b)
    show IsCollar Z.J (fun _ => Z.incoming k default) univ
    rw [h2]
    exact ⟨h1.1, h1.2.1, fun b b' _ _ => by rw [Subsingleton.elim b b']⟩
  · exact isCollar_seamMap (h.isLocalDiffeomorphAt k) (fun z z' hz hz' e =>
      (h.eq_of_eq hz hz' e).2) (h.holomorphic k) s

/-- Different points of the seams are different points of the surface. -/
theorem seam_eq_seam (h : Z.IsWideStrips w) {k k' : Fin α.numOpen ⊕ ι × Bool} {z z' : halfAnnulus}
    (e : Z.seam w k z = Z.seam w k' z') : k = k' := by
  have h1 : ∀ k p z z', Z.seam w (.inl k) z ≠ Z.seam w (.inr p) z' := fun k p z z' e =>
    h.notMem_collars p.1 (seamMap p.2 z'.1) (seamMap_ne_zero p.2 z')
      (.inl (mem_iUnion.2 ⟨k, z, e⟩))
  rcases k with k | ⟨k, s⟩ <;> rcases k' with k' | ⟨k', s'⟩
  · rw [((incoming_eq_incoming_iff Z).1 e).1]
  · exact (h1 _ _ _ _ e).elim
  · exact (h1 _ _ _ _ e.symm).elim
  · obtain ⟨rfl, e'⟩ := h.eq_of_eq (seamMap_ne_zero s z) (seamMap_ne_zero s' z') e
    have h2 := norm_seamMap_lt_or_gt s z
    have h3 := norm_seamMap_lt_or_gt s' z'
    rw [← e'] at h3
    rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> rcases h3 with ⟨rfl, h3⟩ | ⟨rfl, h3⟩
    exacts [rfl, (lt_asymm h2 h3).elim, (lt_asymm h2 h3).elim, rfl]

/-- The strips are open. -/
theorem isOpen_image (h : Z.IsWideStrips w) (k : ι) {O : Set (EuclideanHalfSpace 2)} (hO : IsOpen O)
    (h0 : ∀ z ∈ O, z.1 ≠ 0) : IsOpen (w k '' O) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [← (h.isLocalDiffeomorphAt k z (h0 z hz)).map_nhds_eq']
  exact image_mem_map (hO.mem_nhds hz)

/-- The compact parts of the strips are compact. -/
theorem isCompact_image (h : Z.IsWideStrips w) (k : ι) {a b : ℝ} (ha : 0 < a) :
    IsCompact (w k '' {z | a ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ b}) := by
  have h1 := (CappedSurface.isCompact_halfPlane b).inter_right
    (isClosed_le continuous_const continuous_subtype_val.norm : IsClosed
      {z : EuclideanHalfSpace 2 | a ≤ ‖z.1‖})
  rw [show {z : EuclideanHalfSpace 2 | a ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ b} =
    {z | ‖z.1‖ ≤ b} ∩ {z | a ≤ ‖z.1‖} from inter_comm _ _]
  exact h1.image_of_continuousOn fun z hz => (h.isLocalDiffeomorphAt k z
    (norm_pos_iff.1 (ha.trans_le hz.2))).contMDiffAt.continuousAt.continuousWithinAt

/-- The strips are open. -/
theorem isOpen_stripPart (h : Z.IsWideStrips w) (k : Fin α.numOpen ⊕ ι) :
    IsOpen (Z.stripPart w k) := by
  rcases k with k | k
  · exact ((Z.isCollar_incoming k).isEmbeddingFamily.isOpenEmbedding default).isOpen_range
  · exact h.isOpen_image k ((isOpen_lt continuous_const continuous_subtype_val.norm).inter
      (isOpen_lt continuous_subtype_val.norm continuous_const)) fun z hz =>
        norm_pos_iff.1 ((by norm_num : (0 : ℝ) < 3 / 8).trans hz.1)

/-- The strips are disjoint. -/
theorem eq_of_mem_stripPart (h : Z.IsWideStrips w) {k k' : Fin α.numOpen ⊕ ι} {x : Z.carrier}
    (hx : x ∈ Z.stripPart w k) (hx' : x ∈ Z.stripPart w k') : k = k' := by
  have h0 : ∀ z : EuclideanHalfSpace 2, 3 / 8 < ‖z.1‖ ∧ ‖z.1‖ < 24 → z.1 ≠ 0 := fun z hz =>
    norm_pos_iff.1 ((by norm_num : (0 : ℝ) < 3 / 8).trans hz.1)
  have h1 : ∀ k l, x ∈ Z.stripPart w (.inl k) → x ∉ Z.stripPart w (.inr l) := by
    rintro k l ⟨z, rfl⟩ ⟨y, hy, e⟩
    exact h.notMem_collars l y (h0 y hy) (.inl (mem_iUnion.2 ⟨k, z, e.symm⟩))
  rcases k with k | k <;> rcases k' with k' | k'
  · obtain ⟨z, rfl⟩ := hx
    obtain ⟨z', e⟩ := hx'
    rw [((incoming_eq_incoming_iff Z).1 e).1]
  · exact (h1 _ _ hx hx').elim
  · exact (h1 _ _ hx' hx).elim
  · obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨z', hz', e⟩ := hx'
    rw [(h.eq_of_eq (h0 z' hz') (h0 z hz) e).1]

/-- The strips are simply connected. -/
theorem isSimplyConnected_stripPart (h : Z.IsWideStrips w) (k : Fin α.numOpen ⊕ ι) :
    IsSimplyConnected (Z.stripPart w k) := by
  rcases k with k | k
  · have h1 := isSimplyConnected_between le_rfl (by norm_num : (1 : ℝ) < 8) le_rfl
    rw [show between 1 8 = univ from eq_univ_of_forall fun z => z.2] at h1
    have h2 := ((Z.isCollar_incoming k).isEmbeddingFamily.isOpenEmbedding
      default).isEmbedding.isSimplyConnected_image.2 h1
    rwa [image_univ] at h2
  · have h1 := isSimplyConnected_punctured (by norm_num : (0 : ℝ) < 3 / 8)
      (by norm_num : (3 / 8 : ℝ) < 24)
    have h2 : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ fun p : punctured => w k p.1 := fun p =>
      IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorph_subtype_val punctured p)
        (hg := h.isLocalDiffeomorphAt k p.1 p.2)
    have h3 := (isOpenEmbedding_of_isLocalDiffeomorph h2 fun p q e =>
      Subtype.ext (h.eq_of_eq p.2 q.2 e).2).isEmbedding.isSimplyConnected_image.2 h1
    convert h3 using 1
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, norm_pos_iff.1 ((by norm_num : (0 : ℝ) < 3 / 8).trans hz.1)⟩, hz, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, hp, rfl⟩

/-- The middle arcs are closed. -/
theorem isClosed_cuts [Finite ι] (h : Z.IsWideStrips w) : IsClosed (Z.cuts w) := by
  refine isClosed_iUnion_of_finite fun k => ?_
  rw [show {z : EuclideanHalfSpace 2 | ‖z.1‖ = 3} = {z | 3 ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ 3} from
    Set.ext fun z => ⟨fun hz => ⟨hz.ge, hz.le⟩, fun hz => hz.2.antisymm hz.1⟩]
  exact (h.isCompact_image k (by norm_num)).isClosed

/-- The seams lie in the strips. -/
theorem seam_mem_stripPart (k : Fin α.numOpen ⊕ ι × Bool) (z : halfAnnulus) :
    Z.seam w k z ∈ Z.stripPart w (k.map id Prod.fst) := by
  rcases k with k | ⟨k, s⟩
  exacts [⟨z, rfl⟩, ⟨_, norm_seamMap_mem s z, rfl⟩]

/-- The seams avoid the middle arcs. -/
theorem seam_notMem_cuts (h : Z.IsWideStrips w) (k : Fin α.numOpen ⊕ ι × Bool) (z : halfAnnulus) :
    Z.seam w k z ∉ Z.cuts w := fun h1 => by
  obtain ⟨i, y, hy, e⟩ := mem_iUnion.1 h1
  have hy' : ‖y.1‖ = 3 := hy
  have hy0 : y.1 ≠ 0 := norm_pos_iff.1 (by rw [hy']; norm_num)
  rcases k with k | ⟨k, s⟩
  · exact h.notMem_collars i y hy0 (.inl (mem_iUnion.2 ⟨k, z, e.symm⟩))
  · have h2 := (h.eq_of_eq hy0 (seamMap_ne_zero s z) e).2
    have h3 := norm_seamMap_lt_or_gt s z
    rw [← h2, hy'] at h3
    rcases h3 with h3 | h3 <;> exact h3.2.false

/-- The strips without the middle arcs consist of the seams. -/
theorem exists_seam_eq {k : Fin α.numOpen ⊕ ι} {x : Z.carrier} (hx : x ∈ Z.stripPart w k)
    (hx' : x ∉ Z.cuts w) : ∃ k z, Z.seam w k z = x := by
  rcases k with k | k
  · obtain ⟨z, rfl⟩ := hx
    exact ⟨.inl k, z, rfl⟩
  · obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨s, y, rfl⟩ := exists_seamMap_eq hz.1 hz.2 fun h => hx' (mem_iUnion.2 ⟨k, z, h, rfl⟩)
    exact ⟨.inr (k, s), y, rfl⟩

/-- The seams run out of the strips as the radius tends to `8`. -/
theorem exists_radius_seam_le (h : Z.IsWideStrips w) (k : Fin α.numOpen ⊕ ι × Bool)
    {i : Fin α.numOpen ⊕ ι} {x : Z.carrier} (hx : x ∈ Z.stripPart w i) :
    ∃ s < 8, ∀ᶠ y in 𝓝 x, ∀ z, Z.seam w k z = y → radius z ≤ s := by
  rcases i with i | i
  · obtain ⟨y, rfl⟩ := hx
    obtain ⟨s, hs, hs'⟩ := exists_between (radius_lt_eight y)
    have hi := (Z.isCollar_incoming i).isEmbeddingFamily.isOpenEmbedding default
    refine ⟨s, hs', eventually_of_mem ((hi.isOpenMap _ (isOpen_lt continuous_radius
      continuous_const)).mem_nhds (mem_image_of_mem _ hs)) ?_⟩
    rintro _ ⟨y', hy', rfl⟩ z hz
    obtain rfl := h.seam_eq_seam (k' := .inl i) hz
    exact (congrArg radius (hi.injective hz)).trans_le hy'.le
  · obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨a, ha, ha'⟩ := exists_between hy.1
    obtain ⟨b, hb, hb'⟩ := exists_between hy.2
    have ha0 : 0 < a := by linarith
    have h0 : ∀ z : EuclideanHalfSpace 2, a < ‖z.1‖ ∧ ‖z.1‖ < b → z.1 ≠ 0 := fun z hz =>
      norm_pos_iff.1 (ha0.trans hz.1)
    refine ⟨max (b / 3) (3 / a), max_lt (by linarith) ((div_lt_iff₀ ha0).2 (by linarith)),
      eventually_of_mem ((h.isOpen_image i ((isOpen_lt continuous_const
        continuous_subtype_val.norm).inter (isOpen_lt continuous_subtype_val.norm
          continuous_const)) h0).mem_nhds ⟨y, ⟨ha', hb⟩, rfl⟩) ?_⟩
    rintro _ ⟨y', hy', rfl⟩ z hz
    rcases k with k | ⟨k, s⟩
    · exact (h.notMem_collars i y' (h0 _ hy') (.inl (mem_iUnion.2 ⟨k, z, hz⟩))).elim
    have h1 := (h.eq_of_eq (seamMap_ne_zero s z) (h0 _ hy') hz).2
    have h2 := norm_seamMap s z.1
    have h3 : 0 < ‖z.1.1‖ := one_pos.trans z.2.1
    rw [h1] at h2
    have h4 : a < ‖y'.1‖ := hy'.1
    have h5 : ‖y'.1‖ < b := hy'.2
    rw [h2] at h4 h5
    cases s
    · exact le_max_of_le_left ((le_div_iff₀ (by norm_num)).2
        ((mul_comm _ _).trans_le (by simpa [radius] using h5.le)))
    · rw [if_pos rfl, lt_div_iff₀ h3] at h4
      exact le_max_of_le_right ((le_div_iff₀ ha0).2 ((mul_comm _ _).trans_le h4.le))

/-- The seams run out of the surface without the middle arcs as the radius tends to `1`. -/
theorem exists_le_radius_seam (h : Z.IsWideStrips w) (k : Fin α.numOpen ⊕ ι × Bool) {x : Z.carrier}
    (hx : x ∉ Z.cuts w) : ∃ s > 1, ∀ᶠ y in 𝓝 x, ∀ z, Z.seam w k z = y → s ≤ radius z := by
  rcases k with k | ⟨k, s⟩
  · exact Z.exists_le_radius k default x
  obtain ⟨t, ht, hxt⟩ : ∃ t > 1, x ∉ w k '' {z | 3 / t ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ 3 * t} := by
    by_cases h1 : ∃ z, z.1 ≠ 0 ∧ w k z = x
    · obtain ⟨y, hy, rfl⟩ := h1
      have hy0 : 0 < ‖y.1‖ := norm_pos_iff.2 hy
      have h2 : 1 < max (‖y.1‖ / 3) (3 / ‖y.1‖) := by
        rw [lt_max_iff, lt_div_iff₀ (by norm_num), lt_div_iff₀ hy0, one_mul, one_mul]
        exact (Ne.lt_or_gt fun h3 => hx (mem_iUnion.2 ⟨k, y, h3.symm, rfl⟩))
      obtain ⟨t, ht, ht'⟩ := exists_between h2
      have ht0 : 0 < t := one_pos.trans ht
      refine ⟨t, ht, fun ⟨z, hz, e⟩ => ?_⟩
      have hz0 : z.1 ≠ 0 := norm_pos_iff.1 ((div_pos (by norm_num) ht0).trans_le hz.1)
      obtain rfl := (h.eq_of_eq hz0 hy e).2
      rcases lt_max_iff.1 ht' with h3 | h3
      · rw [lt_div_iff₀ (by norm_num)] at h3
        linarith [hz.2]
      · rw [lt_div_iff₀ hy0] at h3
        have h4 := (div_le_iff₀ ht0).1 hz.1
        linarith
    · exact ⟨2, by norm_num, fun ⟨z, hz, e⟩ => h1 ⟨z, norm_pos_iff.1
        ((by norm_num : (0 : ℝ) < 3 / 2).trans_le hz.1), e⟩⟩
  have ht0 : 0 < t := one_pos.trans ht
  refine ⟨t, ht, eventually_of_mem ((h.isCompact_image k (div_pos (by norm_num)
    ht0)).isClosed.isOpen_compl.mem_nhds hxt) fun y hy z hz => not_lt.1 fun h1 => hy ?_⟩
  have h2 : 1 < ‖z.1.1‖ := z.2.1
  have h3 : ‖z.1.1‖ < t := h1
  refine ⟨_, ?_, hz⟩
  show _ ∧ _
  rw [norm_seamMap]
  cases s
  · simp only [Bool.false_eq_true, if_false]
    exact ⟨(div_le_iff₀ ht0).2 (by nlinarith), by linarith⟩
  · simp only [if_true]
    exact ⟨div_le_div_of_nonneg_left (by norm_num) (by linarith) h3.le,
      (div_le_iff₀ (by linarith)).2 (by nlinarith)⟩

/-- Sets that contain a seam contain boundary points next to it. -/
theorem nonempty_inter_boundary (h : Z.IsWideStrips w) (k : Fin α.numOpen ⊕ ι × Bool)
    {s : Set Z.carrier} {x : Z.carrier} (hs : ∀ z, Z.seam w k z ∈ s) {z : halfAnnulus}
    (hz : Z.seam w k z ∈ connectedComponentIn s x) :
    (connectedComponentIn s x ∩ (𝓡∂ 2).boundary Z.carrier).Nonempty := by
  have hc := (h.isCollar_seam k).isEmbeddingFamily
  rw [connectedComponentIn_eq hz]
  exact ⟨Z.seam w k (middlePoint 0), (isPreconnected_range
    (hc.isOpenEmbedding default).continuous).subset_connectedComponentIn ⟨z, rfl⟩
      (range_subset_iff.2 hs) ⟨_, rfl⟩, (hc.mem_boundary_iff default).2 middleArc.2.1⟩

/-- The components of the strips. -/
theorem connectedComponentIn_strips (h : Z.IsWideStrips w) {k : Fin α.numOpen ⊕ ι} {x : Z.carrier}
    (hx : x ∈ Z.stripPart w k) :
    connectedComponentIn (⋃ k, Z.stripPart w k) x = Z.stripPart w k := by
  refine Subset.antisymm ?_ ((h.isSimplyConnected_stripPart
    k).isPathConnected.isConnected.isPreconnected.subset_connectedComponentIn hx
      (subset_iUnion _ k))
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (h.isOpen_stripPart k)
    (isOpen_iUnion fun l : {l // l ≠ k} => h.isOpen_stripPart l) ?_
    ((connectedComponentIn_subset _ _).trans fun y hy => ?_)
    ⟨x, mem_connectedComponentIn (mem_iUnion.2 ⟨k, hx⟩), hx⟩
  · exact disjoint_iUnion_right.2 fun l => disjoint_left.2 fun y hy hy' =>
      l.2 (h.eq_of_mem_stripPart hy' hy)
  · obtain ⟨l, hy⟩ := mem_iUnion.1 hy
    by_cases hl : l = k
    · exact .inl (hl ▸ hy)
    · exact .inr (mem_iUnion.2 ⟨⟨l, hl⟩, hy⟩)

/-- The components of the strips have boundary points. -/
theorem nonempty_strips (h : Z.IsWideStrips w) {x : Z.carrier} (hx : x ∈ ⋃ k, Z.stripPart w k) :
    (connectedComponentIn (⋃ k, Z.stripPart w k) x ∩ (𝓡∂ 2).boundary Z.carrier).Nonempty := by
  obtain ⟨k, hx⟩ := mem_iUnion.1 hx
  obtain ⟨l, rfl⟩ : ∃ l : Fin α.numOpen ⊕ ι × Bool, l.map id Prod.fst = k := by
    rcases k with k | k
    exacts [⟨.inl k, rfl⟩, ⟨.inr (k, false), rfl⟩]
  have h1 := seam_mem_stripPart (Z := Z) (w := w) l
  refine h.nonempty_inter_boundary l (fun z => mem_iUnion.2 ⟨_, h1 z⟩) (z := middlePoint 0) ?_
  rw [h.connectedComponentIn_strips hx]
  exact h1 _

/-- The components of the surface without the middle arcs have boundary points. -/
theorem nonempty_compl_cuts [Finite ι] (h : Z.IsWideStrips w) {x : Z.carrier} (hx : x ∉ Z.cuts w) :
    (connectedComponentIn (Z.cuts w)ᶜ x ∩ (𝓡∂ 2).boundary Z.carrier).Nonempty := by
  have : LocallyConnectedSpace Z.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) Z.carrier
  by_contra h0
  have hO := h.isClosed_cuts.isOpen_compl
  have h1 : IsClopen (connectedComponentIn (Z.cuts w)ᶜ x) := by
    refine ⟨closure_subset_iff_isClosed.1 fun y hy => ?_, hO.connectedComponentIn⟩
    by_cases hyc : y ∈ Z.cuts w
    · obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hyc
      have hz : ‖z.1‖ = 3 := hz
      obtain ⟨y', hy', hyx⟩ := mem_closure_iff.1 hy _ (h.isOpen_stripPart (.inr k))
        ⟨z, ⟨by rw [hz]; norm_num, by rw [hz]; norm_num⟩, rfl⟩
      obtain ⟨k', z', rfl⟩ := exists_seam_eq hy' (connectedComponentIn_subset _ _ hyx)
      exact (h0 (h.nonempty_inter_boundary k' (h.seam_notMem_cuts k') hyx)).elim
    · obtain ⟨y', hy', hyx⟩ := mem_closure_iff.1 hy _ hO.connectedComponentIn
        (mem_connectedComponentIn hyc)
      rw [connectedComponentIn_eq hyx, ← connectedComponentIn_eq hy']
      exact mem_connectedComponentIn hyc
  exact h0 ((Z.nonempty_freeBoundary x).mono (inter_subset_inter_left _
    (isPreconnected_connectedComponent.subset_isClopen h1
      ⟨x, mem_connectedComponent, mem_connectedComponentIn hx⟩)))

/-- The label next to a seam. -/
theorem label_seam (h : Z.IsWideStrips w) (k : Fin α.numOpen ⊕ ι × Bool) {z : halfAnnulus}
    {x x₀ x₁ : (𝓡∂ 2).boundary Z.carrier} (hx : x.1 = Z.seam w k z)
    (hx₀ : x₀.1 = Z.seam w k (middlePoint 0)) (hx₁ : x₁.1 = Z.seam w k (middlePoint 1)) :
    Z.label x = if z.1.1 1 < 0 then Z.label x₁ else Z.label x₀ := by
  have hc := (h.isCollar_seam k).isEmbeddingFamily
  have hz : z ∈ (𝓡∂ 2).boundary halfAnnulus := (hc.mem_boundary_iff default).1 (hx ▸ x.2)
  have key : ∀ {y : (𝓡∂ 2).boundary Z.carrier} {z' : (𝓡∂ 2).boundary halfAnnulus},
      y.1 = Z.seam w k z' → ConnectedComponents.mk z' = .mk ⟨z, hz⟩ → Z.label x = Z.label y :=
    fun {y z'} hy e => Z.isLocallyConstant_label.apply_eq_of_isPreconnected
      isPreconnected_connectedComponent mem_connectedComponent
      (ConnectedComponents.coe_eq_coe'.1 ((hc.mapParts_mk default hy.symm).symm.trans
        ((congrArg hc.mapParts e).trans (hc.mapParts_mk default (x := ⟨z, hz⟩) hx.symm))))
  have h1 := mk_eq_annulusSide ⟨z, hz⟩
  split_ifs with h2
  · exact key (z' := ⟨_, middleArc.2.2⟩) hx₁
      (by rw [h1, annulusSide, if_neg (by simpa using h2.le)]; rfl)
  · have h3 : 0 < z.1.1 1 := (not_lt.1 h2).lt_of_ne fun h3 => by
      have h4 : z.1.1 = 0 := by
        ext i
        fin_cases i
        exacts [mem_boundary_halfAnnulus.1 hz, h3.symm]
      have h5 : 1 < ‖z.1.1‖ := z.2.1
      rw [h4, norm_zero] at h5
      linarith
    exact key (z' := ⟨_, middleArc.2.1⟩) hx₀
      (by rw [h1, annulusSide, if_pos (by simpa using h3)]; rfl)

/-- **Cutting a surface along wide strips.** -/
theorem nonempty_stripCut [Finite ι] (h : Z.IsWideStrips w) : Nonempty (Z.StripCut w) := by
  classical
  have := Fintype.ofFinite ι
  let E := (Fintype.equivFin (Fin α.numOpen ⊕ ι × Bool)).symm
  have hc := h.isCollar_seam
  have hb : ∀ k z, z ∈ (𝓡∂ 2).boundary halfAnnulus → Z.seam w k z ∈ (𝓡∂ 2).boundary Z.carrier :=
    fun k z => ((hc k).isEmbeddingFamily.mem_boundary_iff default).2
  let γ : OpenClosedBoundary L :=
    { numClosed := 0
      numOpen := Fintype.card (Fin α.numOpen ⊕ ι × Bool)
      src := fun k => Z.label ⟨_, hb (E k) (middlePoint 1) middleArc.2.2⟩
      tgt := fun k => Z.label ⟨_, hb (E k) (middlePoint 0) middleArc.2.1⟩ }
  have hout : ∀ b k z, Z.outgoing k b z ∉ Z.cuts w := fun b k z h1 => by
    obtain rfl := Subsingleton.elim default b
    obtain ⟨i, y, hy, e⟩ := mem_iUnion.1 h1
    exact h.notMem_collars i y (norm_pos_iff.1 ((by norm_num : (0 : ℝ) < 3).trans_eq hy.symm))
      (.inr (mem_iUnion.2 ⟨k, z, e.symm⟩))
  have hin : ∀ b k z, Z.incoming k b z ∈ ⋃ k, Z.stripPart w k := fun b k z => by
    obtain rfl := Subsingleton.elim default b
    exact mem_iUnion.2 ⟨.inl k, z, rfl⟩
  have hUV : ∀ x, x ∈ ⋃ k, Z.stripPart w k ∨ x ∉ Z.cuts w := fun x =>
    or_iff_not_imp_right.2 fun hx => by
      obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.1 (not_not.1 hx)
      have hy : ‖y.1‖ = 3 := hy
      exact mem_iUnion.2 ⟨.inr k, y, ⟨by rw [hy]; norm_num, by rw [hy]; norm_num⟩, rfl⟩
  have hcx : ∀ x ∈ ⋃ k, Z.stripPart w k, x ∉ Z.cuts w → ∃ k z, Z.seam w (E k) z = x :=
    fun x hx hx' => by
      obtain ⟨i, hx⟩ := mem_iUnion.1 hx
      obtain ⟨k, z, e⟩ := exists_seam_eq hx hx'
      exact ⟨E.symm k, z, by rwa [E.apply_symm_apply]⟩
  have hri : ∀ b k k' z y, Z.incoming k b z = Z.seam w (E k') y → radius y ≤ radius z :=
    fun b k k' z y e => by
      obtain rfl := Subsingleton.elim default b
      rw [← h.seam_eq_seam (k := .inl k) e] at e
      exact (congrArg radius ((hc (.inl k)).isEmbeddingFamily.injective default e)).ge
  have hro : ∀ b k k' z y, Z.seam w (E k) z = Z.outgoing k' b y → radius y ≤ radius z :=
    fun b k k' z y e => by
      obtain rfl := Subsingleton.elim default b
      generalize E k = k₀ at e
      rcases k₀ with i | ⟨i, s⟩
      · exact Z.radius_le_radius i k' default z y e
      · exact (h.notMem_collars i _ (seamMap_ne_zero s z)
          (.inr (mem_iUnion.2 ⟨k', y, e.symm⟩))).elim
  obtain ⟨B, D, i, j, h1, h2, h3, h4, -⟩ := exists_isComposite_of_cover (Z := Z) (γ := γ) rfl
    (U := ⟨⋃ k, Z.stripPart w k, isOpen_iUnion h.isOpen_stripPart⟩)
    (V := ⟨(Z.cuts w)ᶜ, h.isClosed_cuts.isOpen_compl⟩) hUV
    (c := fun k => Z.seam w (E k)) (fun k => hc (E k))
    (fun k k' z z' e => E.injective (h.seam_eq_seam e))
    (fun k z => mem_iUnion.2 ⟨_, seam_mem_stripPart (E k) z⟩)
    (fun k => h.seam_notMem_cuts (E k)) hcx
    (fun k x hx => h.exists_radius_seam_le (E k) (mem_iUnion.1 hx).choose_spec)
    (fun k x => h.exists_le_radius_seam (E k)) hin hout hri hro (fun x => h.nonempty_strips)
    (fun x => h.nonempty_compl_cuts) fun k z x hx => h.label_seam (E k) hx rfl rfl
  exact ⟨⟨γ, E, B, D, i, j, h1, h2, h3, h4⟩⟩

end IsWideStrips

end SurfaceFamily

end StatementNotions.OpenModuli
