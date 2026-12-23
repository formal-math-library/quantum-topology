/-
The push off the source at interior points.
-/
import Canon.Lemmas.Bordism.CylinderReparam
import Canon.Lemmas.BordismPresentation.Model.FoldExists.PlaneProduct
import Canon.Lemmas.FusionFieldTheory.Closed.SeamOrientation
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.SourcePush
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The push off the source at interior points

At the interior points the push of a cobordism with corners off its source and the map of the
cylinder over the source are local diffeomorphisms that preserve orientation: both are read in the
coordinates near the side and near the source, and both are joined to points at which the first is
the identity and the second is the collar of the source.

## Main results

* `exists_of_isInteriorPoint_sideCoord`, `exists_of_isInteriorPoint_faceCoord`: interior points in
  the coordinates.
* `IsPushData.isLocalDiffeomorphAt_sourcePush`, `IsPushData.preservesAt_sourcePush`: the push.
* `IsPushData.isLocalDiffeomorphAt_sourceSink`, `IsPushData.preservesAt_sourceSink`: the map of
  the cylinder.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

open BordismB

section Fibred

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y]

/-- A map of the plane over the first coordinate with nonzero partial derivative is a local
diffeomorphism of the product with a manifold. -/
theorem isLocalDiffeomorphAt_fibred {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.1 p.2) {t u d : ℝ} (hd : HasDerivAt (f t) d u)
    (hd0 : d ≠ 0) (y : Y) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) ∞
      (fun q : ℝ × ℝ × Y => (q.1, f q.1 q.2.1, q.2.2)) (t, u, y) := by
  set g : ℝ × ℝ → ℝ := fun p => f p.1 p.2 with hg
  have hgd : HasFDerivAt g (fderiv ℝ g (t, u)) (t, u) :=
    (hf.differentiable (by simp) (t, u)).hasFDerivAt
  have hpart : fderiv ℝ g (t, u) (0, 1) = d :=
    (hgd.comp_hasDerivAt u (HasDerivAt.prodMk (hasDerivAt_const u t) (hasDerivAt_id' u))).unique hd
  have hb : Bijective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ g (t, u))) := by
    have hi : Injective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ g (t, u))) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨a, b⟩ := v
      obtain ⟨rfl, h₂⟩ := Prod.mk.inj (show (a, fderiv ℝ g (t, u) (a, b)) = (0, 0) from hv)
      rw [show ((0 : ℝ), b) = b • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, hpart, smul_eq_mul] at h₂
      rw [(mul_eq_zero.1 h₂).resolve_right hd0]
      rfl
    exact ⟨hi, LinearMap.surjective_of_injective (f :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ g (t, u))).toLinearMap) hi⟩
  obtain ⟨Φ, hΦ, heq⟩ := isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (f := fun p : ℝ × ℝ => (p.1, g p)) (.of_forall fun _ => (contDiff_fst.prodMk hf).contDiffAt)
    (hasFDerivAt_fst.prodMk hgd) hb
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq
    (isRealCoord_real.isLocalDiffeomorphAt_plane isRealCoord_real isRealCoord_real isRealCoord_real
      Φ.open_source Φ.open_target (contMDiffOn_iff_contDiffOn.1 Φ.contMDiffOn_toFun)
      (contMDiffOn_iff_contDiffOn.1 Φ.contMDiffOn_invFun)
      (fun z hz _ => ⟨Φ.map_source hz, mem_univ _, mem_univ _⟩)
      (fun z hz _ => ⟨Φ.map_target hz, mem_univ _, mem_univ _⟩)
      (fun z hz _ => Φ.left_inv hz) (fun z hz _ => Φ.right_inv hz) (p := (t, u, y)) hΦ) ?_
  filter_upwards [(Φ.open_source.preimage (continuous_fst.prodMk
    (continuous_fst.comp continuous_snd))).mem_nhds (show (t, u) ∈ Φ.source from hΦ)] with q hq
  have h := heq hq
  simp only [id_eq]
  rw [show Φ.toPartialEquiv (q.1, q.2.1) = (q.1, g (q.1, q.2.1)) from h.symm]

/-- The exchange of the two real coordinates is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_exchange (q : ℝ × ℝ × Y) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) ∞
      (fun q : ℝ × ℝ × Y => (q.2.1, q.1, q.2.2)) q :=
  isRealCoord_real.isLocalDiffeomorphAt_plane isRealCoord_real isRealCoord_real isRealCoord_real
    isOpen_univ isOpen_univ (φ := fun z => (z.2, z.1)) (ψ := fun z => (z.2, z.1))
    (contDiff_snd.prodMk contDiff_fst).contDiffOn (contDiff_snd.prodMk contDiff_fst).contDiffOn
    (fun _ _ _ => ⟨mem_univ _, mem_univ _, mem_univ _⟩)
    (fun _ _ _ => ⟨mem_univ _, mem_univ _, mem_univ _⟩) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (mem_univ _)

end Fibred

variable {M N : ClosedOrientedManifold 1} {S S' : BordismB M N}
variable {W : BordismB.TwoBordism S S'} {e a δ : ℝ}

/-- An interior point near the side has positive distance from it and height between the ends. -/
theorem exists_of_isInteriorPoint_sideCoord {t u : ℝ} {y : N.carrier} (ht : 0 ≤ t)
    (hu : u ∈ Icc (0 : ℝ) 1)
    (h : ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).IsInteriorPoint (sideCoord W (t, u, y))) :
    0 < t ∧ u ∈ Ioo (0 : ℝ) 1 := by
  have h' := ((W.isLocalDiffeomorph_outCollar _).isInteriorPoint_iff (by simp)).2 h
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at h'
  refine ⟨ht.lt_of_ne fun h0 => h' ((mem_boundary_halfLine_prod_iff _).2 (Or.inl ?_)), ?_⟩
  · subst h0
    exact halfLineCoord_mk_of_nonneg le_rfl
  by_contra hu'
  refine h' ((mem_boundary_halfLine_prod_iff _).2 (Or.inr ?_))
  show (cylinderDiffeomorph N).symm _ ∈ _
  rw [← Diffeomorph.image_boundary (by simp) (cylinderDiffeomorph N).symm]
  refine mem_image_of_mem _ ?_
  rw [ModelWithCorners.boundary_of_boundaryless_right]
  refine ⟨?_, mem_univ _⟩
  show projIcc 0 1 zero_le_one u ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1)
  rw [boundary_Icc]
  rcases hu.1.eq_or_lt with rfl | hu0
  · exact Or.inl (projIcc_left _)
  · obtain rfl : u = 1 := hu.2.eq_or_lt.resolve_right fun hu1 => hu' ⟨hu0, hu1⟩
    exact Or.inr (projIcc_right _)

/-- An interior point near the source has positive height over an interior point. -/
theorem exists_of_isInteriorPoint_faceCoord {u : ℝ} {p : S.carrier} (hu : u ∈ Ico (0 : ℝ) (1 / 2))
    (h : ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).IsInteriorPoint (faceCoord W (u, p))) :
    0 < u ∧ (𝓡∂ (1 + 1)).IsInteriorPoint p := by
  have h' := ((W.isLocalDiffeomorph_sourceCollar _).isInteriorPoint_iff (by simp)).2 h
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at h' ⊢
  refine ⟨hu.1.lt_of_ne fun h0 => h' ((mem_boundary_halfLine_prod_iff _).2 (Or.inl ?_)),
    fun hp => h' ((mem_boundary_halfLine_prod_iff _).2 (Or.inr hp))⟩
  subst h0
  show halfLineCoord (halfLineMk (collarProfileInv 0)) = 0
  rw [show collarProfileInv 0 = 0 by simp [collarProfileInv], halfLineCoord_mk_of_nonneg le_rfl]

/-- An interior point of the end collar has positive distance from the end. -/
theorem pos_of_isInteriorPoint_endCoord {t : ℝ} {y : N.carrier} (ht : 0 ≤ t)
    (h : (𝓡∂ (1 + 1)).IsInteriorPoint (endCoord S (t, y))) : 0 < t := by
  have h' := ((S.isLocalDiffeomorph_outCollar _).isInteriorPoint_iff (by simp)).2 h
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at h'
  refine ht.lt_of_ne fun h0 => h' ((mem_boundary_halfLine_prod_iff _).2 (Or.inl ?_))
  subst h0
  exact halfLineCoord_mk_of_nonneg le_rfl

/-- The coordinates of the end are a local diffeomorphism away from the end. -/
theorem isLocalDiffeomorphAt_endCoord {t : ℝ} (ht : 0 < t) (y : N.carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ (1 + 1)) ∞ (endCoord S) (t, y) :=
  IsLocalDiffeomorphAt.comp _ _
    (isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓡 1) (N := N.carrier) isRealCoord_halfLine
      (U := Ioi 0) (V := Ioi 0) isOpen_Ioi isOpen_Ioi (φ := id) (ψ := id) contDiffOn_id
      contDiffOn_id (fun s (hs : 0 < s) _ => ⟨hs, hs.le⟩) (fun _ hs _ => ⟨hs, mem_univ _⟩)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (p := (t, y)) ht)
    (S.isLocalDiffeomorph_outCollar _)

namespace IsPushData

variable (h : IsPushData W e a δ)
include h

omit h in
theorem isClosed_endCoord_image : IsClosed (endCoord S '' (Icc 0 a ×ˢ univ)) :=
  ((isCompact_Icc.prod isCompact_univ).image (continuous_endCoord S)).isClosed

theorem mem_Ioo_bend {t u : ℝ} (ht : 0 < t) (hu : u ∈ Ioo (0 : ℝ) 1) :
    bendProfile a δ t u ∈ Ioo (0 : ℝ) 1 := by
  have hmono := bendProfile_strictMono h.pos h.delta_pos ht
  refine ⟨lt_of_le_of_lt ?_ (hmono hu.1), ?_⟩
  · rw [bendProfile_zero_right h.delta_pos]
    exact h.delta_pos.le.trans (le_bendDepth h.delta_le_one)
  · exact (hmono hu.2).trans_eq (bendProfile_one h.delta_pos h.three_mul_le_one)

/-- Near the side the push is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_sourcePush_side {t u : ℝ} (ht : t ∈ Ioo 0 e)
    (hu : u ∈ Ioo (0 : ℝ) 1) (y : N.carrier) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
      (sourcePush W e a δ) (sideCoord W (t, u, y)) := by
  have hs : 0 < Real.smoothTransition (t / a) :=
    Real.smoothTransition.pos_of_pos (div_pos ht.1 h.pos)
  have hd : HasDerivAt (bendProfile a δ t)
      (Real.smoothTransition (t / a) * deriv (pushProfile δ) u) u :=
    ((((contDiff_pushProfile δ).differentiable (by simp) u).hasDerivAt).const_mul _).const_add _
  refine isLocalDiffeomorphAt_of_eventually_comp_eq (isLocalDiffeomorphAt_sideCoord W ht.1 hu y)
    (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_fibred (contDiff_bendProfile a δ) hd
      (mul_ne_zero hs.ne' (deriv_pushProfile_pos h.delta_pos u).ne') y)
      (isLocalDiffeomorphAt_sideCoord W ht.1 (h.mem_Ioo_bend ht.1 hu) y)) ?_
  filter_upwards [(isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)).mem_nhds
    (show (t, u, y) ∈ Ioo 0 e ×ˢ (Ioo (0 : ℝ) 1 ×ˢ univ) from ⟨ht, hu, mem_univ _⟩)] with q hq
  exact sourcePush_side q.2.2 (Ioo_subset_Icc_self hq.1) (Ioo_subset_Icc_self hq.2.1)

/-- Near the source, away from the side, the push is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_sourcePush_face {u : ℝ} {p : S.carrier} (hu : u ∈ Ioo 0 (4 * δ))
    (hp : p ∉ endCoord S '' (Icc 0 a ×ˢ univ)) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
      (sourcePush W e a δ) (faceCoord W (u, p)) := by
  have hg := h.pushProfile_mem (Ioo_subset_Icc_self hu)
  have hd : HasDerivAt (pushProfile δ) (deriv (pushProfile δ) u) u :=
    ((contDiff_pushProfile δ).differentiable (by simp) u).hasDerivAt
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (pushProfile δ) u :=
    isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (f' := ((ContinuousLinearEquiv.unitsEquivAut ℝ
        (Units.mk0 _ (deriv_pushProfile_pos h.delta_pos u).ne') : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ))
      (.of_forall fun _ => (contDiff_pushProfile δ).contDiffAt)
      (hd.hasFDerivAt_equiv (deriv_pushProfile_pos h.delta_pos u).ne')
      (ContinuousLinearEquiv.bijective _)
  refine isLocalDiffeomorphAt_of_eventually_comp_eq
    (isLocalDiffeomorphAt_faceCoord W ⟨hu.1, by linarith [hu.2, h.delta_le]⟩ p)
    (IsLocalDiffeomorphAt.comp _ _
      (h1.prodMap ((Diffeomorph.refl (𝓡∂ (1 + 1)) S.carrier ∞).isLocalDiffeomorph p))
      (isLocalDiffeomorphAt_faceCoord W
        ⟨h.delta_pos.trans_le hg.1, by linarith [hg.2, h.delta_le]⟩ p)) ?_
  filter_upwards [(isOpen_Ioo.prod isClosed_endCoord_image.isOpen_compl).mem_nhds
    (show (u, p) ∈ Ioo 0 (4 * δ) ×ˢ (endCoord S '' (Icc 0 a ×ˢ univ))ᶜ from ⟨hu, hp⟩)]
    with q hq
  exact h.sourcePush_face (Ioo_subset_Icc_self hq.1) fun t y ht e' =>
    hq.2 ⟨(t, y), ⟨⟨ht.1, ht.2.le⟩, mem_univ _⟩, e'.symm⟩

/-- The part of the cobordism moved by the push. -/
theorem isClosed_moved : IsClosed (sideCoord W '' (Icc 0 a ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) ∪
    faceCoord W '' (Icc 0 (3 * δ) ×ˢ univ)) :=
  ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_univ)).image
    (continuous_sideCoord W)).isClosed.union
    (((isCompact_Icc.prod isCompact_univ).image_of_continuousOn ((continuousOn_faceCoord W).mono
      fun q hq => show q.1 < 1 / 2 by linarith [hq.1.2, h.delta_le, h.delta_pos]))).isClosed

/-- Outside that part the push is the identity. -/
theorem sourcePush_eventuallyEq_id {x : W.carrier}
    (hx : x ∉ sideCoord W '' (Icc 0 a ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) ∪
      faceCoord W '' (Icc 0 (3 * δ) ×ˢ univ)) :
    sourcePush W e a δ =ᶠ[𝓝 x] id := by
  filter_upwards [h.isClosed_moved.isOpen_compl.mem_nhds hx] with z hz
  rcases h.cases_point z with ⟨t, u, y, ht, hu, rfl⟩ | ⟨u, p, hu, hp, rfl⟩ | ⟨-, -, hfix⟩
  · have hta : a ≤ t := (not_le.1 fun hle =>
      hz (Or.inl ⟨(t, u, y), ⟨⟨ht.1, hle⟩, hu, mem_univ _⟩, rfl⟩)).le
    have hu3 : 3 * δ ≤ u := (not_le.1 fun hle => hz (Or.inr ⟨(u, endCoord S (t, y)),
      ⟨⟨hu.1, hle⟩, mem_univ _⟩,
      (h.corner t u y ht.1 ht.2 hu.1 (by linarith [h.delta_pos])).symm⟩)).le
    rw [sourcePush_side y ht hu, bendProfile_of_le h.pos hta, pushProfile_of_le h.delta_pos hu3]
    rfl
  · have hu3 : 3 * δ ≤ u :=
      (not_le.1 fun hle => hz (Or.inr ⟨(u, p), ⟨⟨hu.1, hle⟩, mem_univ _⟩, rfl⟩)).le
    rw [h.sourcePush_face_of_ne hu hp, pushProfile_of_le h.delta_pos hu3]
    rfl
  · exact hfix

/-- Interior points are of three kinds. -/
theorem cases_interior {x : W.carrier}
    (hx : ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).IsInteriorPoint x) :
    (∃ t u y, t ∈ Ioo 0 e ∧ u ∈ Ioo (0 : ℝ) 1 ∧ x = sideCoord W (t, u, y)) ∨
      (∃ u p, u ∈ Ioo 0 (4 * δ) ∧ p ∉ endCoord S '' (Icc 0 a ×ˢ univ) ∧ x = faceCoord W (u, p)) ∨
      x ∉ sideCoord W '' (Icc 0 a ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) ∪
        faceCoord W '' (Icc 0 (3 * δ) ×ˢ univ) := by
  by_cases hA : x ∈ sideCoord W '' (Icc 0 a ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ))
  · obtain ⟨⟨t, u, y⟩, ⟨ht, hu, -⟩, rfl⟩ := hA
    obtain ⟨h₁, h₂⟩ := exists_of_isInteriorPoint_sideCoord ht.1 hu hx
    exact Or.inl ⟨t, u, y, ⟨h₁, ht.2.trans_lt h.lt⟩, h₂, rfl⟩
  by_cases hB : x ∈ faceCoord W '' (Icc 0 (3 * δ) ×ˢ univ)
  · obtain ⟨⟨u, p⟩, ⟨hu, -⟩, rfl⟩ := hB
    have hu4 : u < 4 * δ := by linarith [hu.2, h.delta_pos]
    obtain ⟨h₁, -⟩ :=
      exists_of_isInteriorPoint_faceCoord ⟨hu.1, by linarith [h.delta_le]⟩ hx
    refine Or.inr (Or.inl ⟨u, p, ⟨h₁, hu4⟩, ?_, rfl⟩)
    rintro ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩
    exact hA ⟨(t, u, y), ⟨ht, ⟨hu.1, by linarith [h.delta_le]⟩, mem_univ _⟩,
      h.corner t u y ht.1 (ht.2.trans h.lt.le) hu.1 hu4.le⟩
  exact Or.inr (Or.inr fun hm => hm.elim hA hB)

/-- At interior points the push is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_sourcePush {x : W.carrier}
    (hx : ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).IsInteriorPoint x) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
      (sourcePush W e a δ) x := by
  rcases h.cases_interior hx with ⟨t, u, y, ht, hu, rfl⟩ | ⟨u, p, hu, hp, rfl⟩ | hm
  · exact h.isLocalDiffeomorphAt_sourcePush_side ht hu y
  · exact h.isLocalDiffeomorphAt_sourcePush_face hu hp
  · exact isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((Diffeomorph.refl ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) W.carrier ∞).isLocalDiffeomorph x)
      (h.sourcePush_eventuallyEq_id hm).symm

/-- At interior points the push preserves orientation. -/
theorem preservesAt_sourcePush {x : W.carrier}
    (hx : ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).IsInteriorPoint x) :
    W.orientation.PreservesAt W.orientation (sourcePush W e a δ) x := by
  have hid : ∀ {z : W.carrier}, z ∉ sideCoord W '' (Icc 0 a ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) ∪
      faceCoord W '' (Icc 0 (3 * δ) ×ˢ univ) →
      W.orientation.PreservesAt W.orientation (sourcePush W e a δ) z := fun hz =>
    (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq
      (h.sourcePush_eventuallyEq_id hz).symm
  rcases h.cases_interior hx with ⟨t, u, y, ht, hu, rfl⟩ | ⟨u, p, hu, hp, rfl⟩ | hm
  · have hmid : (a + e) / 2 ∈ Ioo 0 e :=
      ⟨by linarith [h.pos, h.lt], by linarith [h.lt]⟩
    refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
      (by simp) (U := (fun z : ℝ × ℝ => sideCoord W (z.1, z.2, y)) '' (Ioo 0 e ×ˢ Ioo (0 : ℝ) 1))
      (((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected.image _
        ((continuous_sideCoord W).comp (continuous_fst.prodMk
          (continuous_snd.prodMk continuous_const))).continuousOn) ?_
      (x₀ := sideCoord W ((a + e) / 2, 1 / 2, y))
      ⟨((a + e) / 2, 1 / 2), ⟨hmid, by norm_num, by norm_num⟩, rfl⟩ (hid ?_)
      ⟨(t, u), ⟨ht, hu⟩, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact h.isLocalDiffeomorphAt_sourcePush_side hz.1 hz.2 y
    rintro (⟨⟨t', u', y'⟩, ⟨ht', hu', -⟩, hq⟩ | ⟨⟨u', p'⟩, ⟨hu', -⟩, hq⟩)
    · have := (sideCoord_inj W ht'.1 hmid.1.le hu' ⟨by norm_num, by norm_num⟩ hq).1
      linarith [ht'.2, h.lt]
    · have := (h.meet _ _ _ _ _ (Ioo_subset_Icc_self hmid) ⟨by norm_num, by norm_num⟩
        ⟨hu'.1, by linarith [hu'.2, h.delta_pos]⟩ hq.symm).1
      linarith [hu'.2, h.delta_pos, h.delta_le]
  · refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
      (by simp) (U := (fun v : ℝ => faceCoord W (v, p)) '' Ioo 0 (4 * δ))
      (isPreconnected_Ioo.image _ ((continuousOn_faceCoord W).comp
        (continuous_id.prodMk continuous_const).continuousOn fun v hv => show v < 1 / 2 by
          linarith [hv.2, h.delta_le])) ?_ (x₀ := faceCoord W (7 * δ / 2, p))
      ⟨7 * δ / 2, ⟨by linarith [h.delta_pos], by linarith [h.delta_pos]⟩, rfl⟩ (hid ?_)
      ⟨u, hu, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact h.isLocalDiffeomorphAt_sourcePush_face hv hp
    rintro (⟨⟨t', u', y'⟩, ⟨ht', hu', -⟩, hq⟩ | ⟨⟨u', p'⟩, ⟨hu', -⟩, hq⟩)
    · have := (h.meet _ _ _ _ _ ⟨ht'.1, ht'.2.trans h.lt.le⟩ hu'
        ⟨by linarith [h.delta_pos], by linarith [h.delta_pos]⟩ hq).2
      exact hp ⟨(t', y'), ⟨ht', mem_univ _⟩, this.symm⟩
    · have := (faceCoord_inj W ⟨hu'.1, by linarith [hu'.2, h.delta_pos, h.delta_le]⟩
        ⟨by linarith [h.delta_pos], by linarith [h.delta_pos, h.delta_le]⟩ hq).1
      linarith [hu'.2, h.delta_pos]
  · exact hid hm

/-- Near the end the map of the cylinder is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_sourceSink_side {t : ℝ} (ht : t ∈ Ioo 0 e) {v : Icc (0 : ℝ) 1}
    (hv : (v : ℝ) ∈ Ioo (0 : ℝ) 1) (y : N.carrier) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
      (sourceSink W e a δ) (v, endCoord S (t, y)) := by
  have hψ : 0 < bendDepth a δ t := h.delta_pos.trans_le (le_bendDepth h.delta_le_one)
  have hproj : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 1)))
      ((𝓡∂ 1).prod (𝓘(ℝ, ℝ).prod (𝓡 1))) ∞
      (Prod.map (projIcc (0 : ℝ) 1 zero_le_one) id) ((v : ℝ), t, y) :=
    isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓘(ℝ, ℝ).prod (𝓡 1)) (N := ℝ × N.carrier)
      (isRealCoord_Icc (a := 0) (b := 1)) (U := Ioo 0 1) (V := Ioo 0 1) isOpen_Ioo isOpen_Ioo
      (φ := id) (ψ := id) contDiffOn_id contDiffOn_id
      (fun s hs _ => ⟨hs, Ioo_subset_Icc_self hs⟩) (fun s hs _ => ⟨hs, mem_univ _⟩)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (p := ((v : ℝ), t, y)) hv
  have hL : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 1)))
      ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
      (fun q : ℝ × ℝ × N.carrier => (projIcc (0 : ℝ) 1 zero_le_one q.2.1, endCoord S (q.1, q.2.2)))
      (t, (v : ℝ), y) :=
    IsLocalDiffeomorphAt.comp
      (g := Prod.map (Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞) (endCoord S)) _ _
      (IsLocalDiffeomorphAt.comp (g := Prod.map (projIcc (0 : ℝ) 1 zero_le_one) id) _ _
        (isLocalDiffeomorphAt_exchange (t, (v : ℝ), y)) hproj)
      (((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph _).prodMap
        (isLocalDiffeomorphAt_endCoord ht.1 y))
  have hv' : (v : ℝ) * bendDepth a δ t ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hv.1 hψ, (mul_le_of_le_one_right hv.1.le (bendDepth_le_one h.delta_le_one)).trans_lt
      hv.2⟩
  have key := isLocalDiffeomorphAt_of_eventually_comp_eq hL
    (j' := fun q : ℝ × ℝ × N.carrier => sideCoord W (q.1, q.2.1 * bendDepth a δ q.1, q.2.2))
    (ψ := sourceSink W e a δ)
    (IsLocalDiffeomorphAt.comp _ _
      (isLocalDiffeomorphAt_fibred (f := fun t v => v * bendDepth a δ t)
        (contDiff_snd.mul ((contDiff_bendDepth a δ).comp contDiff_fst))
        ((hasDerivAt_id (v : ℝ)).mul_const _) (by simpa using hψ.ne') y)
      (isLocalDiffeomorphAt_sideCoord W ht.1 hv' y)) ?_
  · rw [show projIcc (0 : ℝ) 1 zero_le_one (v : ℝ) = v from projIcc_val _ v] at key
    exact key
  filter_upwards [(isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_univ)).mem_nhds
    (show (t, (v : ℝ), y) ∈ Ioo 0 e ×ˢ (Ioo (0 : ℝ) 1 ×ˢ univ) from ⟨ht, hv, mem_univ _⟩)]
    with q hq
  rw [sourceSink_side _ _ (Ioo_subset_Icc_self hq.1), projIcc_of_mem _ (Ioo_subset_Icc_self hq.2.1)]

/-- Away from the end the map of the cylinder is the collar of the source at a lower height. -/
theorem sourceSink_eventuallyEq {v : Icc (0 : ℝ) 1} {p : S.carrier}
    (hp : p ∉ endCoord S '' (Icc 0 a ×ˢ univ)) :
    sourceSink W e a δ =ᶠ[𝓝 (v, p)] fun q => faceCoord W (q.1 * δ, q.2) := by
  filter_upwards [(isOpen_univ.prod isClosed_endCoord_image.isOpen_compl).mem_nhds
    (show (v, p) ∈ (univ : Set (Icc (0 : ℝ) 1)) ×ˢ _ from ⟨mem_univ _, hp⟩)] with q hq
  exact h.sourceSink_face q.1 fun t y ht e' =>
    hq.2 ⟨(t, y), ⟨⟨ht.1, ht.2.le⟩, mem_univ _⟩, e'.symm⟩

/-- At interior points the map of the cylinder is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_sourceSink {v : Icc (0 : ℝ) 1} (hv : (v : ℝ) ∈ Ioo (0 : ℝ) 1)
    {p : S.carrier} (hp : (𝓡∂ (1 + 1)).IsInteriorPoint p) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
      (sourceSink W e a δ) (v, p) := by
  by_cases hE : p ∈ endCoord S '' (Icc 0 a ×ˢ univ)
  · obtain ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩ := hE
    exact h.isLocalDiffeomorphAt_sourceSink_side
      ⟨pos_of_isInteriorPoint_endCoord ht.1 hp, ht.2.trans_lt h.lt⟩ hv y
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq ?_ (h.sourceSink_eventuallyEq hE).symm
  exact IsLocalDiffeomorphAt.comp _ _
    ((isRealCoord_Icc (a := 0) (b := 1)).isLocalDiffeomorphAt_prod (I := 𝓡∂ (1 + 1))
      (N := S.carrier) isRealCoord_real (U := Ioo 0 1) (V := Ioo 0 δ) isOpen_Ioo isOpen_Ioo
      (φ := fun s => s * δ) (ψ := fun s => s / δ) (contDiff_id.mul contDiff_const).contDiffOn
      (contDiff_id.div_const _).contDiffOn
      (fun s hs _ => ⟨⟨mul_pos hs.1 h.delta_pos, mul_lt_of_lt_one_left h.delta_pos hs.2⟩,
        mem_univ _⟩)
      (fun s hs _ => ⟨⟨div_pos hs.1 h.delta_pos, (div_lt_one h.delta_pos).2 hs.2⟩,
        div_nonneg hs.1.le h.delta_pos.le, (div_le_one h.delta_pos).2 hs.2.le⟩)
      (fun s _ _ => mul_div_cancel_right₀ s h.delta_pos.ne')
      (fun s _ _ => div_mul_cancel₀ s h.delta_pos.ne') (p := (v, p)) hv)
    (isLocalDiffeomorphAt_faceCoord W ⟨mul_pos hv.1 h.delta_pos,
      by linarith [mul_lt_of_lt_one_left h.delta_pos hv.2, h.delta_le, h.delta_pos]⟩ p)

/-- Away from the end the map of the cylinder preserves orientation. -/
theorem preservesAt_sourceSink_face {v : Icc (0 : ℝ) 1} (hv : (v : ℝ) ∈ Ioo (0 : ℝ) 1)
    {p : S.carrier} (hp : p ∉ endCoord S '' (Icc 0 a ×ˢ univ)) :
    ((Manifold.Orientation.icc 0 1).prod S.orientation).PreservesAt W.orientation
      (sourceSink W e a δ) (v, p) := by
  have hlt : (v : ℝ) * δ < 1 / 2 := by
    linarith [mul_lt_of_lt_one_left h.delta_pos hv.2, h.delta_le, h.delta_pos]
  have hpos : 0 < collarProfileInv ((v : ℝ) * δ) :=
    div_pos (mul_pos hv.1 h.delta_pos) (by linarith)
  have hd : HasDerivAt (fun s => collarProfileInv (s * δ))
      (1 / (1 - 2 * ((v : ℝ) * δ)) ^ 2 * (1 * δ)) v :=
    HasDerivAt.comp (h := fun s : ℝ => s * δ) (v : ℝ) (hasDerivAt_collarProfileInv hlt)
      ((hasDerivAt_id' (v : ℝ)).mul_const δ)
  have hdpos : 0 < 1 / (1 - 2 * ((v : ℝ) * δ)) ^ 2 * (1 * δ) := by
    rw [one_mul]
    exact mul_pos (one_div_pos.2 (pow_pos (by linarith) 2)) h.delta_pos
  have hd₁ : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) v :=
    (contMDiff_subtypeVal_Icc (n := 1) v).mdifferentiableAt one_ne_zero
  have hd₂ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => collarProfileInv (s * δ)) (v : ℝ) :=
    hd.differentiableAt.mdifferentiableAt
  have hd₃ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) halfLineMk (collarProfileInv ((v : ℝ) * δ)) :=
    (hasMFDerivAt_halfLineMk hpos).mdifferentiableAt
  have hf : (Manifold.Orientation.icc 0 1).PreservesAt halfLine
      (halfLineMk ∘ (fun s => collarProfileInv (s * δ)) ∘
        (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) v :=
    Manifold.Orientation.PreservesAt.comp (g := halfLineMk)
      (f := (fun s => collarProfileInv (s * δ)) ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ))
      (FusionFieldTheory.preservesAt_halfLineMk hpos)
      (Manifold.Orientation.PreservesAt.comp (g := fun s => collarProfileInv (s * δ))
        (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hd hdpos _)
        (Manifold.Orientation.preservesAt_subtypeVal_icc hv.2) hd₂ hd₁) hd₃ (hd₂.comp v hd₁)
  have hfd := hd₃.comp v (hd₂.comp v hd₁)
  exact ((W.preserves_sourceCollar _).comp
    (hf.prodMap (g := id) (Manifold.Orientation.preservesAt_id S.orientation p) hfd
      mdifferentiableAt_id)
    (W.isLocalDiffeomorph_sourceCollar.mdifferentiable (by simp) _)
    (MDifferentiableAt.prodMap' hfd mdifferentiableAt_id)).congr_of_eventuallyEq
      (h.sourceSink_eventuallyEq hp).symm

/-- At interior points the map of the cylinder preserves orientation. -/
theorem preservesAt_sourceSink {v : Icc (0 : ℝ) 1} (hv : (v : ℝ) ∈ Ioo (0 : ℝ) 1)
    {p : S.carrier} (hp : (𝓡∂ (1 + 1)).IsInteriorPoint p) :
    ((Manifold.Orientation.icc 0 1).prod S.orientation).PreservesAt W.orientation
      (sourceSink W e a δ) (v, p) := by
  by_cases hE : p ∈ endCoord S '' (Icc 0 a ×ˢ univ)
  swap
  · exact h.preservesAt_sourceSink_face hv hE
  obtain ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩ := hE
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) (U := (fun s : ℝ => (v, endCoord S (s, y))) '' Ioo 0 e)
    (isPreconnected_Ioo.image _ (continuous_const.prodMk ((continuous_endCoord S).comp
      (continuous_id.prodMk continuous_const))).continuousOn) ?_
    (x₀ := (v, endCoord S ((a + e) / 2, y)))
    ⟨(a + e) / 2, ⟨by linarith [h.pos, h.lt], by linarith [h.lt]⟩, rfl⟩
    (h.preservesAt_sourceSink_face hv ?_)
    ⟨t, ⟨pos_of_isInteriorPoint_endCoord ht.1 hp, ht.2.trans_lt h.lt⟩, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact h.isLocalDiffeomorphAt_sourceSink_side hs hv y
  rintro ⟨⟨t', y'⟩, ⟨ht', -⟩, hq⟩
  have := congrArg Prod.fst (endCoord_inj ht'.1 (by linarith [h.pos, h.lt]) hq)
  linarith [ht'.2, h.lt, show t' = (a + e) / 2 from this]

end IsPushData

end ShortProofs.TuraevViroExtended
