/-
Open parts of surfaces that are bounded by collars.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.StatementNotions.OpenModuli.ComplexFamilies
import Canon.Lemmas.StatementNotions.OpenModuli.Pullback
import Canon.Lemmas.StatementNotions.OpenModuli.Strips

/-!
# Parts of a surface

An open part of a surface that is bounded by collars is a surface with open boundaries. Two parts
that cover a surface and overlap in collars give the surface when they are glued.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.exists_part`
* `StatementNotions.OpenModuli.SurfaceFamily.exists_isComposite_of_cover`
-/

open ChainFactorization Set Filter Topology Function Manifold TopologicalSpace
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- A map runs out of a space if it leaves a neighbourhood of every point. -/
theorem tendsto_cocompact_of_forall {W Q : Type*} [TopologicalSpace W] {l : Filter Q} {c : Q → W}
    (h : ∀ x, ∃ t ∈ l, ∀ᶠ y in 𝓝 x, ∀ z ∈ t, c z ≠ y) : Tendsto c l (cocompact W) := by
  refine hasBasis_cocompact.tendsto_right_iff.2 fun K hK => ?_
  refine hK.induction_on (p := fun t => ∀ᶠ z in l, c z ∈ tᶜ) (by simp)
    (fun s t hst ht => ht.mono fun z hz => compl_subset_compl.2 hst hz)
    (fun s t hs ht => hs.mp (ht.mono fun z h1 h2 => by simp_all)) fun x _ => ?_
  obtain ⟨t, ht, h⟩ := h x
  exact ⟨_, mem_nhdsWithin_of_mem_nhds h, mem_of_superset ht fun z hz h' => h' z hz rfl⟩

namespace SurfaceFamily

variable {L : Type u} {α β γ δ : OpenClosedBoundary L} (Z : SurfaceFamily α β 0)

/-- **An open part of a surface** that is bounded by collars is a surface. -/
theorem exists_part (hγ : γ.numClosed = 0) (hδ : δ.numClosed = 0) (U : Opens Z.carrier)
    {a : Fin γ.numOpen → halfAnnulus → Z.carrier} {c : Fin δ.numOpen → halfAnnulus → Z.carrier}
    (ha : ∀ k, IsCollar Z.J (fun _ => a k) univ) (hc : ∀ k, IsCollar Z.J (fun _ => c k) univ)
    (haU : ∀ k z, a k z ∈ U) (hcU : ∀ k z, c k z ∈ U)
    (ha1 : ∀ k, ∀ x ∈ U, ∃ s > 1, ∀ᶠ y in 𝓝 x, ∀ z, a k z = y → s ≤ radius z)
    (hc8 : ∀ k, ∀ x ∈ U, ∃ s < 8, ∀ᶠ y in 𝓝 x, ∀ z, c k z = y → radius z ≤ s)
    (haa : ∀ k k' z z', a k z = a k' z' → k = k') (hcc : ∀ k k' z z', c k z = c k' z' → k = k')
    (hac : ∀ k k' z w, a k z = c k' w → radius w ≤ radius z)
    (hK : IsCompact ((U : Set Z.carrier) \ ((⋃ k, a k '' {z | radius z < 2}) ∪
      ⋃ k, c k '' {z | 4 < radius z})))
    (hb : ∀ x ∈ U, (connectedComponentIn U x ∩ (𝓡∂ 2).boundary Z.carrier).Nonempty)
    (hla : ∀ k z (x : (𝓡∂ 2).boundary Z.carrier), x.1 = a k z →
      Z.label x = if z.1.1 1 < 0 then γ.src k else γ.tgt k)
    (hlc : ∀ k z (x : (𝓡∂ 2).boundary Z.carrier), x.1 = c k z →
      Z.label x = if z.1.1 1 < 0 then δ.src k else δ.tgt k) :
    ∃ (Y : SurfaceFamily γ δ 0) (f : ExtendedSimplex 0 → Y.carrier → Z.carrier),
      IsEmbedding Y Z f ∧ (∀ b, range (f b) = U) ∧ (∀ b k z, f b (Y.incoming k b z) = a k z) ∧
      ∀ b k z, f b (Y.outgoing k b z) = c k z := by
  have hv : IsEmbeddingFamily fun _ : ExtendedSimplex 0 => (Subtype.val : U → Z.carrier) :=
    .const 0 (isLocalDiffeomorph_subtype_val U) Subtype.val_injective
  have b₀ : ExtendedSimplex 0 := Classical.arbitrary _
  have hcol : ∀ {c : halfAnnulus → Z.carrier} (hc : IsCollar Z.J (fun _ => c) univ)
      (h : ∀ z, c z ∈ U) (E : Set halfAnnulus),
      IsCollar (pullbackEnd (fun _ => (Subtype.val : U → Z.carrier)) Z.J)
        (fun _ z => ⟨c z, h z⟩) E := fun {c} hc h E => by
    obtain ⟨C, hC, hC'⟩ := hv.exists_lift hc.isEmbeddingFamily fun b z => ⟨⟨c z, h z⟩, rfl⟩
    obtain rfl : C = fun _ z => ⟨c z, h z⟩ := funext fun b => funext fun z => Subtype.ext (hC' b z)
    refine ⟨hC, fun b z v => (hv.isInvertible_mfderiv b _).injective ?_, fun _ _ _ _ => rfl⟩
    have h1 := mfderiv_comp z (hv.mdifferentiableAt b _) (hC.mdifferentiableAt b z)
    rw [mfderiv_pullbackEnd hv]
    exact (DFunLike.congr_fun h1 _).symm.trans ((hc.holomorphic b z v).trans
      (congrArg _ (DFunLike.congr_fun h1 v)))
  have hb' : ∀ x : U, x.1 ∈ (𝓡∂ 2).boundary Z.carrier ↔ x ∈ (𝓡∂ 2).boundary U := fun x =>
    hv.mem_boundary_iff b₀
  let Y : SurfaceFamily γ δ 0 :=
    { numClosed_in := hγ
      numClosed_out := hδ
      carrier := U
      J := pullbackEnd (fun _ => Subtype.val) Z.J
      isComplexFamily := Z.isComplexFamily.pullback hv
      incoming := fun k _ z => ⟨a k z, haU k z⟩
      isCollar_incoming := fun k => hcol (ha k) (haU k) _
      tendsto_incoming := fun k b => tendsto_cocompact_of_forall fun x => by
        obtain ⟨s, hs, h⟩ := ha1 k x.1 x.2
        refine ⟨_, preimage_mem_comap (Ioo_mem_nhdsGT hs),
          (continuous_subtype_val.continuousAt.eventually h).mono fun y hy z hz e => ?_⟩
        exact (hy z (congrArg Subtype.val e)).not_gt hz.2
      incoming_ne := fun k k' hk b z z' h => hk (haa k k' z z' (congrArg Subtype.val h))
      outgoing := fun k _ z => ⟨c k z, hcU k z⟩
      isCollar_outgoing := fun k => hcol (hc k) (hcU k) _
      tendsto_outgoing := fun k b => tendsto_cocompact_of_forall fun x => by
        obtain ⟨s, hs, h⟩ := hc8 k x.1 x.2
        refine ⟨_, preimage_mem_comap (Ioo_mem_nhdsLT hs),
          (continuous_subtype_val.continuousAt.eventually h).mono fun y hy z hz e => ?_⟩
        exact (hy z (congrArg Subtype.val e)).not_gt hz.1
      outgoing_ne := fun k k' hk b z z' h => hk (hcc k k' z z' (congrArg Subtype.val h))
      radius_le_radius := fun k k' b z w h => hac k k' z w (congrArg Subtype.val h)
      isCompact_core := fun b => by
        rw [Subtype.isCompact_iff]
        convert hK using 1
        ext x
        constructor
        · rintro ⟨x, hx, rfl⟩
          simp_all [Subtype.ext_iff]
        · rintro ⟨hx, hx'⟩
          exact ⟨⟨x, hx⟩, by simp_all [Subtype.ext_iff], rfl⟩
      nonempty_freeBoundary := fun x => by
        obtain ⟨y, hy, hy'⟩ := hb x.1 x.2
        rw [connectedComponentIn_eq_image x.2] at hy
        obtain ⟨y, hy, rfl⟩ := hy
        exact ⟨y, hy, (hb' y).1 hy'⟩
      label := fun x => Z.label ⟨x.1.1, (hb' x.1).2 x.2⟩
      isLocallyConstant_label := Z.isLocallyConstant_label.comp_continuous (by fun_prop)
      label_incoming := fun k b z x hx => hla k z _ (congrArg Subtype.val hx)
      label_outgoing := fun k b z x hx => hlc k z _ (congrArg Subtype.val hx) }
  refine ⟨Y, fun _ => Subtype.val, ⟨⟨hv, fun b x v => ⟨0, 1, one_pos, ?_⟩, fun b x y h => ?_⟩,
    fun b x v => mfderiv_pullbackEnd hv b x v⟩, fun b => Subtype.range_coe, fun _ _ _ => rfl,
    fun _ _ _ => rfl⟩
  · rw [zero_smul, one_smul, zero_add]
    exact mfderiv_pullbackEnd hv b x v
  · exact congrArg Z.label (Subtype.ext h.symm)

/-- Of two open parts that overlap in strips, one is closed without an open set and the parts of the
strips next to the other. -/
theorem isClosed_of_cover {S ι : Type*} [TopologicalSpace S] [T2Space S] [Finite ι]
    {U V O : Set S} (hV : IsOpen V) (hO : IsOpen O) (hUV : ∀ x, x ∈ U ∨ x ∈ V)
    {c : ι → halfAnnulus → S} (hc : ∀ k, Continuous (c k))
    (hcc : ∀ k k' z z', c k z = c k' z' → z = z') (hcU : ∀ k z, c k z ∈ U) (hcV : ∀ k z, c k z ∈ V)
    (hcx : ∀ x ∈ U, x ∈ V → ∃ k z, c k z = x) {r : Set halfAnnulus} (hr : IsOpen r)
    (h : ∀ k, ∀ x ∈ V, ∃ K, IsCompact K ∧ ∀ᶠ y in 𝓝 x, ∀ z ∉ r, c k z = y → z ∈ K) :
    IsClosed (U \ (O ∪ ⋃ k, c k '' r)) := by
  have h1 : IsOpen (V \ ⋃ k, c k '' rᶜ) := isOpen_iff_mem_nhds.2 fun x hx => by
    have h1 : ∀ k, ∀ᶠ y in 𝓝 x, y ∉ c k '' rᶜ := fun k => by
      obtain ⟨K, hK, h⟩ := h k x hx.1
      have h2 : x ∉ c k '' (K ∩ rᶜ) := fun ⟨z, hz, e⟩ => hx.2 (mem_iUnion.2 ⟨k, z, hz.2, e⟩)
      filter_upwards [h, ((hK.inter_right hr.isClosed_compl).image
        (hc k)).isClosed.isOpen_compl.mem_nhds h2] with y hy hy'
      rintro ⟨z, hz, rfl⟩
      exact hy' ⟨z, ⟨hy z hz rfl, hz⟩, rfl⟩
    filter_upwards [hV.mem_nhds hx.1, eventually_all.2 h1] with y hy hy'
    exact ⟨hy, fun h => by
      obtain ⟨k, h⟩ := mem_iUnion.1 h
      exact hy' k h⟩
  convert (hO.union h1).isClosed_compl using 1
  ext x
  constructor
  · rintro ⟨hx, hx'⟩ (h | ⟨h, h'⟩)
    · exact hx' (.inl h)
    · obtain ⟨k, z, rfl⟩ := hcx x hx h
      exact h' (mem_iUnion.2 ⟨k, z, fun hz => hx' (.inr (mem_iUnion.2 ⟨k, z, hz, rfl⟩)), rfl⟩)
  · refine fun hx => ⟨(hUV x).elim id fun h => by_contra fun hU => hx (.inr ⟨h, fun h' => ?_⟩), ?_⟩
    · obtain ⟨k, z, -, rfl⟩ := mem_iUnion.1 h'
      exact hU (hcU k z)
    · rintro (h | h)
      · exact hx (.inl h)
      · obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 h
        refine hx (.inr ⟨hcV k z, fun h' => ?_⟩)
        obtain ⟨k', z', hz', e⟩ := mem_iUnion.1 h'
        exact hz' (hcc _ _ _ _ e ▸ hz)

/-- The incoming collars leave a neighbourhood of every point as the radius tends to `1`. -/
theorem exists_le_radius (k : Fin α.numOpen) (b : ExtendedSimplex 0) (x : Z.carrier) :
    ∃ s > 1, ∀ᶠ y in 𝓝 x, ∀ z, Z.incoming k b z = y → s ≤ radius z := by
  have : LocallyCompactSpace Z.carrier := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
  obtain ⟨t, ht, h⟩ := mem_comap.1 (Z.tendsto_incoming k b hK.compl_mem_cocompact)
  obtain ⟨s, hs, hst⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (show (1 : ℝ) < 8 by norm_num)).1 ht
  refine ⟨s, hs, mem_of_superset hx fun y hy z hz => not_lt.1 fun hs => ?_⟩
  exact h (hst ⟨one_lt_radius z, hs⟩) (show Z.incoming k b z ∈ K from hz ▸ hy)

/-- The outgoing collars leave a neighbourhood of every point as the radius tends to `8`. -/
theorem exists_radius_le (k : Fin β.numOpen) (b : ExtendedSimplex 0) (x : Z.carrier) :
    ∃ s < 8, ∀ᶠ y in 𝓝 x, ∀ z, Z.outgoing k b z = y → radius z ≤ s := by
  have : LocallyCompactSpace Z.carrier := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
  obtain ⟨t, ht, h⟩ := mem_comap.1 (Z.tendsto_outgoing k b hK.compl_mem_cocompact)
  obtain ⟨s, hs, hst⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show (1 : ℝ) < 8 by norm_num)).1 ht
  refine ⟨s, hs, mem_of_superset hx fun y hy z hz => not_lt.1 fun hs => ?_⟩
  exact h (hst ⟨hs, radius_lt_eight z⟩) (show Z.outgoing k b z ∈ K from hz ▸ hy)

variable {Z} in
/-- **Cutting a surface along collars**: a surface that is covered by two open parts which overlap
in collars is glued from two surfaces. -/
theorem exists_isComposite_of_cover (hγ : γ.numClosed = 0) {U V : Opens Z.carrier}
    (hUV : ∀ x, x ∈ U ∨ x ∈ V) {c : Fin γ.numOpen → halfAnnulus → Z.carrier}
    (hc : ∀ k, IsCollar Z.J (fun _ => c k) univ) (hcc : ∀ k k' z z', c k z = c k' z' → k = k')
    (hcU : ∀ k z, c k z ∈ U) (hcV : ∀ k z, c k z ∈ V) (hcx : ∀ x ∈ U, x ∈ V → ∃ k z, c k z = x)
    (hU : ∀ k, ∀ x ∈ U, ∃ s < 8, ∀ᶠ y in 𝓝 x, ∀ z, c k z = y → radius z ≤ s)
    (hV : ∀ k, ∀ x ∈ V, ∃ s > 1, ∀ᶠ y in 𝓝 x, ∀ z, c k z = y → s ≤ radius z)
    (hin : ∀ b k z, Z.incoming k b z ∈ U) (hout : ∀ b k z, Z.outgoing k b z ∈ V)
    (hri : ∀ b k k' z w, Z.incoming k b z = c k' w → radius w ≤ radius z)
    (hro : ∀ b k k' z w, c k z = Z.outgoing k' b w → radius w ≤ radius z)
    (hbU : ∀ x ∈ U, (connectedComponentIn U x ∩ (𝓡∂ 2).boundary Z.carrier).Nonempty)
    (hbV : ∀ x ∈ V, (connectedComponentIn V x ∩ (𝓡∂ 2).boundary Z.carrier).Nonempty)
    (hl : ∀ k z (x : (𝓡∂ 2).boundary Z.carrier), x.1 = c k z →
      Z.label x = if z.1.1 1 < 0 then γ.src k else γ.tgt k) :
    ∃ (B : SurfaceFamily α γ 0) (D : SurfaceFamily γ β 0)
      (i : ExtendedSimplex 0 → B.carrier → Z.carrier)
      (j : ExtendedSimplex 0 → D.carrier → Z.carrier), IsComposite B D Z i j ∧
      (∀ b, range (i b) = U) ∧ (∀ b, range (j b) = V) ∧
      (∀ b k z, i b (B.outgoing k b z) = c k z) ∧ ∀ b k z, j b (D.incoming k b z) = c k z := by
  have b₀ : ExtendedSimplex 0 := Classical.arbitrary _
  have hcol : ∀ {E : Set halfAnnulus} {d : ExtendedSimplex 0 → halfAnnulus → Z.carrier},
      IsCollar Z.J d E → IsCollar Z.J (fun _ => d b₀) univ := fun {E d} hd => by
    have h : (fun _ => d b₀) = d := funext fun b => congrArg d (Subsingleton.elim b₀ b)
    rw [h]
    exact ⟨hd.1, hd.2.1, fun b b' _ _ => by rw [Subsingleton.elim b b']⟩
  have hcol' : ∀ {E : Set halfAnnulus} {d : ExtendedSimplex 0 → halfAnnulus → Z.carrier},
      IsCollar Z.J d E → ∀ {r : Set halfAnnulus}, IsOpen r → IsOpen (d b₀ '' r) := fun hd r hr =>
    (hd.isEmbeddingFamily.isOpenEmbedding b₀).isOpenMap _ hr
  have hcc' : ∀ k, Continuous (c k) := fun k =>
    ((hc k).isEmbeddingFamily.isOpenEmbedding b₀).continuous
  have hcc2 : ∀ k k' z z', c k z = c k' z' → z = z' := fun k k' z z' h => by
    obtain rfl := hcc k k' z z' h
    exact (hc k).isEmbeddingFamily.injective b₀ h
  have hB : IsCompact ((U : Set Z.carrier) \ ((⋃ k, Z.incoming k b₀ '' {z | radius z < 2}) ∪
      ⋃ k, c k '' {z | 4 < radius z})) := by
    refine (Z.isCompact_core b₀).of_isClosed_subset (isClosed_of_cover V.isOpen
      (isOpen_iUnion fun k => hcol' (Z.isCollar_incoming k) (isOpen_lt continuous_radius
        continuous_const)) hUV hcc' hcc2 hcU hcV hcx (isOpen_lt continuous_const continuous_radius)
      fun k x hx => ?_) fun x hx h => ?_
    · obtain ⟨s, hs, h⟩ := hV k x hx
      exact ⟨_, isCompact_radius_mem_Icc hs (by norm_num : (4 : ℝ) < 8),
        h.mono fun y hy z hz e => ⟨hy z e, not_lt.1 hz⟩⟩
    · rcases h with h | h
      · exact hx.2 (.inl h)
      · obtain ⟨k', w, hw, rfl⟩ := mem_iUnion.1 h
        obtain ⟨k, z, hz⟩ := hcx _ hx.1 (hout b₀ k' w)
        exact hx.2 (.inr (mem_iUnion.2 ⟨k, z, hw.trans_le (hro b₀ k k' z w hz), hz⟩))
  have hD : IsCompact ((V : Set Z.carrier) \ ((⋃ k, c k '' {z | radius z < 2}) ∪
      ⋃ k, Z.outgoing k b₀ '' {z | 4 < radius z})) := by
    rw [union_comm]
    refine (Z.isCompact_core b₀).of_isClosed_subset (isClosed_of_cover U.isOpen
      (isOpen_iUnion fun k => hcol' (Z.isCollar_outgoing k) (isOpen_lt continuous_const
        continuous_radius)) (fun x => (hUV x).symm) hcc' hcc2 hcV hcU (fun x hx hx' => hcx x hx' hx)
      (isOpen_lt continuous_radius continuous_const) fun k x hx => ?_) fun x hx h => ?_
    · obtain ⟨s, hs, h⟩ := hU k x hx
      exact ⟨_, isCompact_radius_mem_Icc (by norm_num : (1 : ℝ) < 2) hs,
        h.mono fun y hy z hz e => ⟨not_lt.1 hz, hy z e⟩⟩
    · rcases h with h | h
      · obtain ⟨k', w, hw, rfl⟩ := mem_iUnion.1 h
        obtain ⟨k, z, hz⟩ := hcx _ (hin b₀ k' w) hx.1
        exact hx.2 (.inr (mem_iUnion.2 ⟨k, z, (hri b₀ k' k w z hz.symm).trans_lt hw, hz⟩))
      · exact hx.2 (.inl h)
  obtain ⟨B, i, hi, hiU, hiin, hiout⟩ := Z.exists_part Z.numClosed_in hγ U
    (fun k => hcol (Z.isCollar_incoming k)) hc (hin b₀) hcU
    (fun k x _ => Z.exists_le_radius k b₀ x) hU
    (fun k k' z z' h => by_contra fun hk => Z.incoming_ne k k' hk b₀ z z' h) hcc (hri b₀) hB hbU
    (fun k => Z.label_incoming k b₀) hl
  obtain ⟨D, j, hj, hjV, hjin, hjout⟩ := Z.exists_part hγ Z.numClosed_out V hc
    (fun k => hcol (Z.isCollar_outgoing k)) hcV (hout b₀) hV
    (fun k x _ => Z.exists_radius_le k b₀ x) hcc
    (fun k k' z z' h => by_contra fun hk => Z.outgoing_ne k k' hk b₀ z z' h) (hro b₀) hD hbV hl
    fun k => Z.label_outgoing k b₀
  refine ⟨B, D, i, j, ⟨hi, hj, fun b z => ?_, fun b x y => ⟨fun h => ?_, ?_⟩, fun k b z => ?_,
    fun k b z => ?_⟩, hiU, hjV, hiout, hjin⟩
  · rw [hiU, hjV]
    exact hUV z
  · obtain ⟨k, z, hz⟩ := hcx (i b x) ((hiU b).le (mem_range_self x))
      (h ▸ (hjV b).le (mem_range_self y))
    exact ⟨k, z, hi.injective b ((hiout b k z).trans hz),
      hj.injective b ((hjin b k z).trans (hz.trans h))⟩
  · rintro ⟨k, z, rfl, rfl⟩
    rw [hiout, hjin]
  · rw [hiin, Subsingleton.elim b b₀]
  · rw [hjout, Subsingleton.elim b b₀]

end SurfaceFamily

end StatementNotions.OpenModuli
