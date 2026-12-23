/-
Injective piecewise-linear maps of compact manifolds.
-/
import Canon.Lemmas.StatementNotions.PLTopology.Germs
import Canon.StatementNotions.PLManifold

/-!
# Embeddings of compact piecewise-linear manifolds

An injective piecewise-linear map on a compact manifold is a piecewise-linear homeomorphism onto its
image.

## Main results

* `PLTopology.isPLOn_of_isCompact`: on a compact set, being piecewise linear is a local property.
* `PLTopology.exists_plHomeo_range`: injective maps are homeomorphisms onto the image.
-/

open Set Filter Topology PLBlob PiecewiseLinear

namespace PLTopology

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {k : ℕ}

/-- On a compact set finitely many affine maps suffice. -/
theorem isPLOn_of_isCompact {f : V → W} {s : Set V} (hs : IsCompact s)
    (h : ∀ x ∈ s, ∃ U ∈ 𝓝[s] x, IsPLOn f U) : IsPLOn f s := by
  classical
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨U, hU, hf⟩ := h x hx
    exact (hf.1 x (mem_of_mem_nhdsWithin hx hU)).mono_of_mem_nhdsWithin hU
  choose! U hU hf using h
  obtain ⟨t, hts, ht⟩ := hs.elim_nhdsWithin_subcover U hU
  choose! A hA using fun x hx => (hf x hx).2
  refine ⟨t.biUnion A, fun p hp => ?_⟩
  obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 (ht hp)
  obtain ⟨a, ha, hfa⟩ := hA x (hts x hx) p hpx
  exact ⟨a, Finset.mem_biUnion.2 ⟨x, hx, ha⟩, hfa⟩

/-- An injective piecewise-linear map on a compact manifold is a homeomorphism onto its image. -/
theorem exists_plHomeo_range [FiniteDimensional ℝ W] {X : Manifold k} {Q : Set W} {i : X → Q}
    (hi : IsPL i) (hinj : Function.Injective i) :
    ∃ e : PLHomeo X.carrier (Subtype.val '' range i), ∀ x, (e x : W) = i x := by
  classical
  let j : X → ↥(Subtype.val '' range i : Set W) := fun x => ⟨i x, i x, mem_range_self x, rfl⟩
  have hj : IsPL j := (isPL_iff_val fun _ => rfl).1 hi
  have hbij : Function.Bijective j := by
    refine ⟨fun x y h => hinj (Subtype.ext ?_), ?_⟩
    · exact congrArg (fun z : ↥(Subtype.val '' range i : Set W) => (z : W)) h
    rintro ⟨_, _, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩
  let h : X ≃ₜ ↥(Subtype.val '' range i : Set W) :=
    hj.continuous.homeoOfEquivCompactToT2 (f := .ofBijective j hbij)
  have hh : ∀ x, (h x : W) = i x := fun _ => rfl
  refine ⟨{ h with isPL_toFun := hj, isPL_invFun := ?_ }, fun _ => rfl⟩
  obtain ⟨G, hG⟩ := exists_extension h.symm
  refine (isPL_iff_isPLOn hG).2 fun w hw => ?_
  obtain ⟨B, hBX, hB, ⟨e⟩⟩ := X.isLocallyCube _ (h.symm ⟨w, hw⟩).2
  obtain ⟨Ψ, hΨ⟩ := exists_extension e.symm
  obtain ⟨F, hF⟩ := exists_extension (i ∘ inclusion hBX ∘ e.symm)
  have hc : IsCompact (cube k) := isCompact_Icc
  have h1 : IsPLOn Ψ (cube k) := isPLOn_of_isCompact hc ((isPL_iff_isPLOn hΨ).1 e.symm.isPL)
  have h2 : IsPLOn F (cube k) := isPLOn_of_isCompact hc
    ((isPL_iff_isPLOn hF).1 (hi.comp ((isPL_inclusion hBX).comp e.symm.isPL)))
  let L := Manifold.coordinates W
  have h3 : IsPLOn (L ∘ F) (cube k) :=
    (isPLOn_of_isLinearMap L.toLinearMap.isLinear univ).comp h2 (mapsTo_univ _ _)
  have hFi : ∀ x (hx : x ∈ B), F (e ⟨x, hx⟩) = i ⟨x, hBX hx⟩ := fun x hx => by simp [hF]
  have hinj' : InjOn (L ∘ F) (cube k) := fun z hz z' hz' hzz => by
    have := L.injective hzz
    rw [hF ⟨z, hz⟩, hF ⟨z', hz'⟩] at this
    have := inclusion_injective hBX (hinj (Subtype.ext this))
    exact congrArg Subtype.val (EquivLike.injective e.symm this)
  obtain ⟨A, hA⟩ := exists_inverse_selection (S := cube k) (C := fun _ : Unit => cube k)
    (fun _ => convex_Icc 0 1) (iUnion_const _).symm h3.1 hinj' h3.2
  obtain ⟨C, hC⟩ := h1.2
  refine ⟨Subtype.val '' (h '' (Subtype.val ⁻¹' B)), ?_, ?_,
    Finset.image₂ (fun c a => c.comp (a.comp L.toLinearMap.toAffineMap)) C A, ?_⟩
  · have := h.isOpenMap.image_mem_nhds (preimage_coe_mem_nhds_subtype.2 hB)
    rw [h.apply_symm_apply] at this
    exact mem_nhds_subtype_iff_nhdsWithin.1 this
  · have : ContinuousOn G (Subtype.val '' range i) := continuousOn_iff_continuous_domRestrict.2
      ((continuous_subtype_val.comp h.symm.continuous).congr fun y => (hG y).symm)
    exact this.mono (Subtype.coe_image_subset _ _)
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨a, ha, hax⟩ := hA _ (e ⟨x, hx⟩).2
    obtain ⟨c, hc, hcx⟩ := hC _ (e ⟨x, hx⟩).2
    refine ⟨_, Finset.mem_image₂_of_mem hc ha, ?_⟩
    rw [Function.comp_apply, hFi x hx] at hax
    rw [hG, h.symm_apply_apply, AffineMap.comp_apply, AffineMap.comp_apply]
    change (x : Fin X.ambientDim → ℝ) = c (a (L (i x)))
    rw [hax, ← hcx, hΨ, e.symm_apply_apply]

/-- An injective piecewise-linear map of the ambient spaces restricts to a homeomorphism onto the
image. -/
theorem exists_plHomeo_image [FiniteDimensional ℝ W] {X : Manifold k}
    {F : (Fin X.ambientDim → ℝ) → W} (hF : IsPLOn F X.carrier) (hinj : InjOn F X.carrier) :
    ∃ e : PLHomeo X.carrier (F '' X.carrier), ∀ x, (e x : W) = F x := by
  let i (x : X) : (univ : Set W) := ⟨F x, mem_univ _⟩
  obtain ⟨e, he⟩ := exists_plHomeo_range (i := i)
    ((isPL_iff_isPLOn (f' := F) fun _ => rfl).2 fun _ _ => ⟨_, self_mem_nhdsWithin, hF⟩)
    fun x y h => Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val h))
  have himage : Subtype.val '' range i = F '' X.carrier := by
    ext w
    exact ⟨by rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, x.2, rfl⟩,
      by rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩⟩
  exact ⟨e.trans (.ofEq himage), he⟩

end PLTopology
