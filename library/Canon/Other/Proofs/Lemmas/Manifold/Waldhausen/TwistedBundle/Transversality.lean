import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Replacement
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.SeamChart
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Shrink
import Canon.Other.Proofs.Lemmas.Topology.Plane.ColourChangingArc
import Canon.Other.Proofs.Lemmas.Topology.Plane.ColourCrossings

/-!
# Carvings made transverse

The slabs of a carving can be changed, keeping the band and the number of slabs, so that their
rims cross the seam at finitely many points and straight.

Route: the slabs are not moved by a general position isotopy. In the rim of a thinned slab a circle
round it that changes colour where it meets the seam has a band in which the seam is straight, and
the slab on this band takes the place of the slab.

## Main results

* `Canon.Carving.exists_isTransverse`
-/

noncomputable section

open Set Metric Function Topology Filter

namespace Canon

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A disc times an interval. -/
private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

/-- The plane as the complex numbers. -/
private abbrev planeEquiv : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr

/-- The ring `1 ≤ ‖z‖ ≤ 3` as the upper half of the rim of the standard slab, pushed over the
plane. -/
private def rimPoint (z : ℂ) : Slab :=
  (⟨(max 1 ‖z‖)⁻¹ • planeEquiv z, mem_closedBall_zero_iff.2 (by
    rw [norm_smul, norm_inv, LinearIsometryEquiv.norm_map,
      Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _)),
      inv_mul_le_iff₀ (zero_lt_one.trans_le (le_max_left _ _)), mul_one]
    exact le_max_right _ _)⟩,
    projIcc (-1) 1 (by norm_num) ((‖z‖ - 1) / 2))

/-- The plane coordinate of a point of the standard slab. -/
private def rimCoord (w : Slab) : ℂ := (1 + 2 * (w.2 : ℝ)) • planeEquiv.symm (w.1 : E2)

private theorem continuous_rimPoint : Continuous rimPoint :=
  (Continuous.subtype_mk (((by fun_prop : Continuous fun z : ℂ => max 1 ‖z‖).inv₀
    fun _ => (zero_lt_one.trans_le (le_max_left _ _)).ne').smul planeEquiv.continuous) _).prodMk
      (continuous_projIcc.comp (by fun_prop))

private theorem continuous_rimCoord : Continuous rimCoord :=
  (by fun_prop : Continuous fun w : Slab => 1 + 2 * (w.2 : ℝ)).smul
    (planeEquiv.symm.continuous.comp (continuous_subtype_val.comp continuous_fst))

private theorem rimPoint_spec {z : ℂ} (h1 : 1 ≤ ‖z‖) (h3 : ‖z‖ ≤ 3) :
    ‖((rimPoint z).1 : E2)‖ = 1 ∧ ((rimPoint z).2 : ℝ) = (‖z‖ - 1) / 2 ∧
      rimCoord (rimPoint z) = z := by
  have hz : 0 < ‖z‖ := zero_lt_one.trans_le h1
  have ht : ((rimPoint z).2 : ℝ) = (‖z‖ - 1) / 2 := by
    simp only [rimPoint]
    rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
  have hu : ((rimPoint z).1 : E2) = ‖z‖⁻¹ • planeEquiv z := by simp [rimPoint, max_eq_right h1]
  refine ⟨?_, ht, ?_⟩
  · rw [hu, norm_smul, norm_inv, norm_norm, LinearIsometryEquiv.norm_map, inv_mul_cancel₀ hz.ne']
  · rw [rimCoord, ht, hu, map_smul, planeEquiv.symm_apply_apply, smul_smul,
      show (1 + 2 * ((‖z‖ - 1) / 2)) * ‖z‖⁻¹ = 1 by field_simp; ring, one_smul]

private theorem rimPoint_rimCoord {w : Slab} (h1 : ‖(w.1 : E2)‖ = 1) (ht : 0 ≤ (w.2 : ℝ)) :
    rimPoint (rimCoord w) = w := by
  have hs : 0 < 1 + 2 * (w.2 : ℝ) := by linarith
  have hn : ‖rimCoord w‖ = 1 + 2 * (w.2 : ℝ) := by
    rw [rimCoord, norm_smul, Real.norm_of_nonneg hs.le, LinearIsometryEquiv.norm_map, h1, mul_one]
  obtain ⟨-, ht', -⟩ := rimPoint_spec (z := rimCoord w) (by linarith)
    (by linarith [w.2.2.2])
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · show (max 1 ‖rimCoord w‖)⁻¹ • planeEquiv (rimCoord w) = (w.1 : E2)
    rw [hn, max_eq_right (by linarith), rimCoord, map_smul, planeEquiv.apply_symm_apply, smul_smul,
      inv_mul_cancel₀ hs.ne', one_smul]
  · rw [ht', hn]
    ring

namespace Carving

variable {W : Type} [TopologicalSpace W] [T2Space W] (K : Carving W)

/-- The rim of a slab is straight at the seam and meets it finitely often. -/
private def StraightAt (i : Fin K.numSlabs) : Prop :=
  (K.crossings i).Finite ∧ ∀ (z : closedBall (0 : E2) 1) (t : Icc (-1 : ℝ) 1),
    ‖(z : E2)‖ = 1 → (K.slab i (z, t) ∈ K.seam ↔ K.slab i (z, ⟨0, by norm_num⟩) ∈ K.seam)

/-- The upper half of the rim of a slab in plane coordinates. -/
private def rimMap (j : Fin K.numSlabs) (z : ℂ) : W := K.slab j (rimPoint z)

omit [T2Space W] in
private theorem continuous_rimMap (j : Fin K.numSlabs) : Continuous (K.rimMap j) :=
  (K.slabsInBody.isEmbedding j).continuous.comp continuous_rimPoint

omit [T2Space W] in
private theorem rimMap_mem_paint {j : Fin K.numSlabs} {z : ℂ} (h1 : 1 ≤ ‖z‖) (h3 : ‖z‖ ≤ 3) :
    K.rimMap j z ∈ K.paint :=
  (K.slabsInBody'.mem_iff _ _).2 (rimPoint_spec h1 h3).1

omit [T2Space W] in
private theorem rimMap_injOn (j : Fin K.numSlabs) :
    InjOn (K.rimMap j) {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 3} := fun z hz z' hz' e => by
  rw [← (rimPoint_spec hz.1 hz.2).2.2, ← (rimPoint_spec hz'.1 hz'.2).2.2,
    (K.slabsInBody.isEmbedding j).injective e]

omit [T2Space W] in
/-- Open sets of the open half rim are open in the paint. -/
private theorem exists_isOpen_inter_paint (j : Fin K.numSlabs) {T : Set ℂ} (hT : IsOpen T)
    (hT13 : ∀ z ∈ T, 1 < ‖z‖ ∧ ‖z‖ < 3) :
    ∃ O, IsOpen O ∧ O ∩ K.paint = K.rimMap j '' T := by
  have h := K.slabsInBody'
  obtain ⟨V, hV, hVi⟩ := h.exists_isOpen_slabInterior j
  obtain ⟨O', hO', hOM⟩ : ∃ O', IsOpen O' ∧
      K.slab j ⁻¹' O' = {w | rimCoord w ∈ T ∧ 0 < (w.2 : ℝ)} :=
    (h.isEmbedding j).isInducing.isOpen_iff.1 ((hT.preimage continuous_rimCoord).inter
      (isOpen_lt continuous_const (by fun_prop : Continuous fun w : Slab => (w.2 : ℝ))))
  refine ⟨O' ∩ V, hO'.inter hV, Subset.antisymm ?_ ?_⟩
  · rintro y ⟨⟨hyO, hyV⟩, hyF⟩
    obtain ⟨w, -, rfl⟩ := hVi.superset ⟨hyV, h.subset hyF⟩
    obtain ⟨hwT, hwt⟩ := hOM.subset hyO
    exact ⟨rimCoord w, hwT,
      congrArg (K.slab j) (rimPoint_rimCoord ((h.mem_iff _ _).1 hyF) hwt.le)⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h3⟩ := hT13 z hz
    obtain ⟨-, ht, hc⟩ := rimPoint_spec h1.le h3.le
    exact ⟨⟨hOM.superset ⟨show rimCoord (rimPoint z) ∈ T from hc.symm ▸ hz,
      show 0 < ((rimPoint z).2 : ℝ) by rw [ht]; linarith⟩,
        (hVi.subset ⟨rimPoint z, show |((rimPoint z).2 : ℝ)| < 1 by
          rw [ht, abs_lt]; constructor <;> linarith, rfl⟩).1⟩, K.rimMap_mem_paint h1.le h3.le⟩

variable [CompactSpace W]

/-- In plane coordinates of the outer half of a half rim the colours have charts to half planes. -/
private theorem exists_rimChart (hW : IsTopologicalManifoldWithBoundary 3 W) (j : Fin K.numSlabs)
    {x : ℂ} (h2 : 2 < ‖x‖) (h3 : ‖x‖ < 3) (hx : K.rimMap j x ∈ K.seam) :
    ∃ ψ : ℂ → ℂ, IsOpenEmbedding ψ ∧ ψ 0 = x ∧ (∀ v, 2 < ‖ψ v‖ ∧ ‖ψ v‖ < 3) ∧
      (∀ v, K.rimMap j (ψ v) ∈ K.outer ↔ 0 ≤ v.im) ∧
      ∀ v, K.rimMap j (ψ v) ∈ K.bandSides ↔ v.im ≤ 0 := by
  obtain ⟨φ, hφ, hφ0, hφp, -, -, hφA, hφB⟩ := exists_seamChart hW hx
  set T := {z : ℂ | 2 < ‖z‖ ∧ ‖z‖ < 3}
  obtain ⟨O, hO, hOT⟩ := K.exists_isOpen_inter_paint j (T := T)
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
    fun z hz => ⟨by linarith [hz.1], hz.2⟩
  obtain ⟨e, he, hes⟩ := Metric.isOpen_iff.1 (hO.preimage hφ.continuous) 0
    (show φ 0 ∈ O from hφ0 ▸ (hOT.superset ⟨x, ⟨h2, h3⟩, rfl⟩).1)
  obtain ⟨q, hq, hq0, hqe, hqs⟩ := exists_squash_plane he
  have hmem : ∀ v, ∃ z ∈ T, K.rimMap j z = φ (q v) := fun v =>
    hOT.subset ⟨hes (hqe (mem_range_self v)), hφp (mem_range_self _)⟩
  choose ψ hψT hψ using hmem
  have hclosed : ∀ z ∈ T, z ∈ {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 3} := fun z hz =>
    ⟨by linarith [hz.1], hz.2.le⟩
  have hwc : Continuous fun v => rimPoint (ψ v) := by
    rw [(K.slabsInBody.isEmbedding j).isInducing.continuous_iff]
    exact (hφ.continuous.comp hq.continuous).congr fun v => (hψ v).symm
  have hψc : Continuous ψ := (continuous_rimCoord.comp hwc).congr fun v =>
    (rimPoint_spec (hclosed _ (hψT v)).1 (hclosed _ (hψT v)).2).2.2
  have hψi : Injective ψ := fun v v' e' => hq.injective (hφ.injective (by rw [← hψ, ← hψ, e']))
  refine ⟨ψ, .of_continuous_injective_isOpenMap hψc hψi fun U hU =>
    isOpen_image_of_continuousOn_injOn hU hψc.continuousOn hψi.injOn, ?_, hψT,
    fun v => by rw [hψ, hφA]; exact (hqs v).1, fun v => by rw [hψ, hφB]; exact (hqs v).2⟩
  exact K.rimMap_injOn j (hclosed _ (hψT 0)) (hclosed _ ⟨h2, h3⟩) (by rw [hψ, hq0, hφ0])

/-- A band in the outer half of a half rim, in which the seam is straight and meets the middle
finitely often, with the region inside its middle. -/
private theorem exists_rimBand (hW : IsTopologicalManifoldWithBoundary 3 W) (j : Fin K.numSlabs) :
    ∃ (b : E2 × ℝ → ℂ) (Ω : Set ℂ), ContinuousOn b (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
      InjOn b (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
      (∀ q ∈ sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1, 2 < ‖b q‖ ∧ ‖b q‖ < 3) ∧
      {u ∈ sphere (0 : E2) 1 | K.rimMap j (b (u, 0)) ∈ K.seam}.Finite ∧
      (∀ u ∈ sphere (0 : E2) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
        K.rimMap j (b (u, t)) ∈ K.seam ↔ K.rimMap j (b (u, 0)) ∈ K.seam) ∧
      IsOpen Ω ∧ closedBall 0 2 ⊆ Ω ∧ Ω ⊆ ball 0 3 ∧
      frontier Ω = (fun u => b (u, 0)) '' sphere (0 : E2) 1 := by
  classical
  set ring := {z : ℂ | 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 3}
  have hring : IsClosed ring :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  set A := ring ∩ K.rimMap j ⁻¹' K.outer
  set B := ring ∩ K.rimMap j ⁻¹' K.bandSides
  have hA : IsClosed A := hring.inter (K.isClosed_outer.preimage (K.continuous_rimMap j))
  have hB : IsClosed B := hring.inter (K.isClosed_bandSides.preimage (K.continuous_rimMap j))
  have hAB : ∀ z, z ∈ A ∩ B ↔ z ∈ ring ∧ K.rimMap j z ∈ K.seam := fun z => by
    rw [← K.outer_inter_bandSides]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩⟩
  have hchart : ∀ x ∈ A ∩ B, 2 < ‖x‖ → ‖x‖ < 3 → ∃ φ : ℂ → ℂ, IsOpenEmbedding φ ∧ φ 0 = x ∧
      (∀ z, φ z ∈ A ↔ 0 ≤ z.im) ∧ ∀ z, φ z ∈ B ↔ z.im ≤ 0 := by
    intro x hx h2 h3
    obtain ⟨ψ, hψ, hψ0, hψT, hψA, hψB⟩ := K.exists_rimChart hW j h2 h3 ((hAB x).1 hx).2
    exact ⟨ψ, hψ, hψ0, fun z => (and_iff_right ⟨(hψT z).1.le, (hψT z).2.le⟩).trans (hψA z),
      fun z => (and_iff_right ⟨(hψT z).1.le, (hψT z).2.le⟩).trans (hψB z)⟩
  obtain ⟨γ, hγ, hγi, hγring, hfin, hchange, Ω, hΩo, hin, hout, hfr⟩ :=
    exists_colourChangingCircle hA hB (by norm_num) (by norm_num) hchart
  set U := {z : ℂ | 2 < ‖z‖ ∧ ‖z‖ < 3}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hγU : range γ ⊆ U := range_subset_iff.2 hγring
  obtain ⟨a, ha, haU, hrow, hstraight⟩ := exists_crossedBand_of_colours hγ hγi hA hB
    (hA.inter hB) subset_rfl hU hγU hfin
    (fun x hx => eventually_of_mem (hU.mem_nhds (hγU hx.2)) fun y hy => by
      have hy' : y ∈ ring := ⟨hy.1.le, hy.2.le⟩
      exact (K.rimMap_mem_paint (j := j) (by linarith [hy.1]) hy.2.le).imp
        (fun h => ⟨hy', h⟩) fun h => ⟨hy', h⟩)
    (fun x hx => by
      obtain ⟨φ, hφ, hφ0, hφA, hφB⟩ := hchart x hx.1 (hγU hx.2).1 (hγU hx.2).2
      have hC : ∀ z, φ z ∈ A ∩ B ↔ z.im = 0 := fun z => by
        rw [mem_inter_iff, hφA, hφB]
        exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
      refine ⟨fun s => φ (s : ℂ), (hφ.continuous.comp Complex.continuous_ofReal).continuousOn,
        fun s _ t _ e => Complex.ofReal_injective (hφ.injective e), by simp [hφ0],
        image_subset_iff.2 fun s _ => (hC _).2 (Complex.ofReal_im s), ?_⟩
      filter_upwards [(hφ.isOpenMap _ isOpen_ball).mem_nhds
        (hφ0 ▸ mem_image_of_mem φ (mem_ball_self (x := (0 : ℂ)) zero_lt_one))] with z ⟨v, hv, e⟩ hz
      subst e
      have him := (hC v).1 hz
      refine ⟨v.re, abs_le.1 ((Complex.abs_re_le_norm v).trans (mem_ball_zero_iff.1 hv).le), ?_⟩
      exact congrArg φ (Complex.ext (by simp) (by simp [him])))
    hchange
  have hseam : ∀ p, a p ∈ A ∩ B ↔ K.rimMap j (a p) ∈ K.seam := fun p =>
    (hAB _).trans (and_iff_right ⟨(haU (mem_range_self p)).1.le, (haU (mem_range_self p)).2.le⟩)
  -- the band over the circle of the slab
  let b : E2 × ℝ → ℂ := fun q => if hq : planeEquiv.symm q.1 ∈ sphere (0 : ℂ) 1 then
    a (⟨_, hq⟩, projIcc (-1) 1 (by norm_num) q.2) else 0
  have hsph : ∀ {u}, u ∈ sphere (0 : E2) 1 → planeEquiv.symm u ∈ sphere (0 : ℂ) 1 := fun hu => by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.1 hu
  have hb : ∀ {u} (hu : u ∈ sphere (0 : E2) 1) t,
      b (u, t) = a (⟨_, hsph hu⟩, projIcc (-1) 1 (by norm_num) t) := fun hu t => dif_pos (hsph hu)
  have hb₀ : ∀ {u} (hu : u ∈ sphere (0 : E2) 1),
      b (u, 0) = a (⟨_, hsph hu⟩, ⟨0, by norm_num⟩) := fun hu => by
    rw [hb hu, projIcc_of_mem _ (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)]
  have himage : (fun u => b (u, 0)) '' sphere (0 : E2) 1 = range γ := by
    rw [← hrow]
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, (hb₀ hu).symm⟩
    · rintro ⟨v, rfl⟩
      have hv : planeEquiv (v : ℂ) ∈ sphere (0 : E2) 1 := by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.1 v.2
      exact ⟨_, hv, (hb₀ hv).trans (by simp only [planeEquiv.symm_apply_apply])⟩
  have hbi : InjOn b (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    rintro ⟨u, t⟩ ⟨hu, ht⟩ ⟨v, s⟩ ⟨hv, hs⟩ e
    rw [hb hu, hb hv] at e
    obtain ⟨h1, h2⟩ := Prod.mk.inj (ha.injective e)
    rw [projIcc_of_mem _ ht, projIcc_of_mem _ hs] at h2
    exact Prod.ext (planeEquiv.symm.injective (congrArg Subtype.val h1)) (congrArg Subtype.val h2)
  refine ⟨b, Ω, ?_, hbi, fun q hq => ?_, ?_, fun u hu t _ => ?_, hΩo, hin, hout,
    hfr.trans himage.symm⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (ha.continuous.comp
      (((planeEquiv.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
        fun q => hsph q.2.1).prodMk ((continuous_projIcc (h := by norm_num)).comp
          (continuous_snd.comp continuous_subtype_val)))).congr fun q => ?_
    exact (hb q.2.1 q.1.2).symm
  · obtain ⟨u, t⟩ := q
    rw [hb hq.1]
    exact haU (mem_range_self _)
  · refine Finite.of_finite_image (f := fun u => b (u, 0)) (hfin.subset ?_) ?_
    · rintro _ ⟨u, ⟨hu, hus⟩, rfl⟩
      refine ⟨?_, himage.subset ⟨u, hu, rfl⟩⟩
      simp only [hb₀ hu] at hus ⊢
      exact (hseam _).2 hus
    · exact fun u hu v hv e => congrArg Prod.fst (hbi (show (u, (0 : ℝ)) ∈ _ from ⟨hu.1, by norm_num⟩)
        (show (v, (0 : ℝ)) ∈ _ from ⟨hv.1, by norm_num⟩) e)
  · rw [hb hu, hb₀ hu, ← hseam, ← hseam]
    exact hstraight _ _

omit [CompactSpace W] in
/-- The outer half of a half rim is in the ball of the thinned slab. -/
private theorem rimMap_mem_ball (hr : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (j : Fin K.numSlabs) (z₀ : closedBall (0 : E2) 1) {z : ℂ} (h2 : 2 ≤ ‖z‖) (h3 : ‖z‖ ≤ 3) :
    K.rimMap j z ∈ connectedComponentIn (K.shrink hr).balls
      (slabFace (K.shrink hr).slab (j, true) z₀) := by
  have h := K.slabsInBody'
  set K₁ := K.shrink hr
  set L := {w : Slab | 1 / 2 ≤ (w.2 : ℝ)}
  have hL : IsPreconnected (K.slab j '' L) := by
    refine IsPreconnected.image ?_ _ (h.isEmbedding j).continuous.continuousOn
    have : PreconnectedSpace (closedBall (0 : E2) 1) :=
      Subtype.preconnectedSpace (convex_closedBall (0 : E2) 1).isPreconnected
    have hI : IsPreconnected {t : Icc (-1 : ℝ) 1 | 1 / 2 ≤ (t : ℝ)} := by
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      convert isPreconnected_Icc (a := (1 / 2 : ℝ)) (b := 1) using 1
      ext t
      exact ⟨fun ⟨s, hs, e⟩ => e ▸ ⟨hs, s.2.2⟩,
        fun ht => ⟨⟨t, by linarith [ht.1], ht.2⟩, ht.1, rfl⟩⟩
    convert (isPreconnected_univ (α := closedBall (0 : E2) 1)).prod hI using 1
    ext w
    simp [L]
  have hLb : K.slab j '' L ⊆ K₁.balls := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨h.range_subset j (mem_range_self w), fun hm => ?_⟩
    obtain ⟨l, v, hv, e⟩ := mem_iUnion.1 hm
    obtain ⟨-, hvw⟩ := slab_apply_eq h.isEmbedding h.disjoint
      (show K.slab l (v.1, scaleLevel _ v.2) = K.slab j w from e)
    have e2 : 1 / 2 * (v.2 : ℝ) = w.2 := congrArg (fun q : Slab => (q.2 : ℝ)) hvw
    linarith [(abs_lt.1 (show |(v.2 : ℝ)| < 1 from hv)).2, show 1 / 2 ≤ (w.2 : ℝ) from hw]
  refine hL.subset_connectedComponentIn ⟨(z₀, scaleLevel _ (faceLevel true)), ?_, rfl⟩ hLb ?_
  · show 1 / 2 ≤ (1 / 2 : ℝ) * (faceLevel true : ℝ)
    simp [faceLevel]
  · refine ⟨_, ?_, rfl⟩
    show 1 / 2 ≤ ((rimPoint z).2 : ℝ)
    rw [(rimPoint_spec (by linarith) h3).2.1]
    linarith

omit [CompactSpace W] in
/-- The part of a half rim inside a curve round it, beyond the middle, is a region for the thinned
slabs on one side of the middle rim. -/
private theorem exists_rimRegion (hr : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (j : Fin K.numSlabs) {Ω : Set ℂ} (hΩo : IsOpen Ω) (hin : closedBall 0 2 ⊆ Ω)
    (hout : Ω ⊆ ball 0 3) :
    ∃ P O : Set W, IsClosed P ∧ IsOpen O ∧
      O ∩ (K.shrink hr).paint = P \ (K.rimMap j '' frontier Ω ∪
        ⋃ i, (K.shrink hr).slab i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0}) ∧
      (K.shrink hr).slab j '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} ⊆ P ∧
      ((K.shrink hr).slab j '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} ∩
        closure (P \ (K.shrink hr).slab j '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0})).Nonempty ∧
      ((K.shrink hr).slab j '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0} ∩
        closure ((K.shrink hr).paint \ P)).Nonempty := by
  classical
  have h := K.slabsInBody'
  set K₁ := K.shrink hr
  set P := K.rimMap j
  have hγ : ∀ v ∈ frontier Ω, 1 ≤ ‖v‖ ∧ ‖v‖ ≤ 3 := fun v hv => by
    rw [hΩo.frontier_eq] at hv
    refine ⟨?_, mem_closedBall_zero_iff.1
      (closure_minimal (hout.trans ball_subset_closedBall) isClosed_closedBall hv.1)⟩
    by_contra! hlt
    exact hv.2 (hin (mem_closedBall_zero_iff.2 (by linarith)))
  set c : Fin K.numSlabs → Set W :=
    fun i => K₁.slab i '' {w | ‖(w.1 : E2)‖ = 1 ∧ (w.2 : ℝ) = 0}
  set R := {z : ℂ | 1 ≤ ‖z‖} ∩ closure Ω
  have hR3 : ∀ z ∈ R, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 := fun z hz => ⟨hz.1, mem_closedBall_zero_iff.1
    (closure_minimal (hout.trans ball_subset_closedBall) isClosed_closedBall hz.2)⟩
  have hRc : IsClosed (P '' R) := ((isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter isClosed_closure)
    fun z hz => mem_closedBall_zero_iff.2 (hR3 z hz).2).image (K.continuous_rimMap j) |>.isClosed
  obtain ⟨O, hO, hOT⟩ := K.exists_isOpen_inter_paint j (T := Ω ∩ {z | 1 < ‖z‖})
    (hΩo.inter (isOpen_lt continuous_const continuous_norm))
    fun z hz => ⟨hz.2, mem_ball_zero_iff.1 (hout hz.1)⟩
  have hmid : ∀ {z}, 1 ≤ ‖z‖ → ‖z‖ ≤ 3 → (P z ∈ ⋃ i, c i ↔ ‖z‖ = 1) := fun {z} h1 h3 => by
    obtain ⟨hu, ht, -⟩ := rimPoint_spec h1 h3
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨i, w, ⟨-, hw⟩, e⟩ := mem_iUnion.1 hz
      obtain ⟨-, hwz⟩ := slab_apply_eq h.isEmbedding h.disjoint
        (show K.slab i (w.1, scaleLevel _ w.2) = K.slab j (rimPoint z) from e)
      have e2 : 1 / 2 * (w.2 : ℝ) = _ := congrArg (fun q : Slab => (q.2 : ℝ)) hwz
      rw [ht, hw] at e2
      linarith
    · refine mem_iUnion.2 ⟨j, ((rimPoint z).1, ⟨0, by norm_num⟩), ⟨hu, rfl⟩, ?_⟩
      show K.slab j (_, scaleLevel _ _) = K.slab j (rimPoint z)
      rw [scaleLevel_zero]
      exact congrArg (K.slab j) (Prod.ext rfl (Subtype.ext (by rw [ht, hz]; norm_num)))
  have hOP : O ∩ K₁.paint = P '' R \ (P '' frontier Ω ∪ ⋃ i, c i) := by
    refine hOT.trans (Subset.antisymm ?_ ?_)
    · rintro _ ⟨z, ⟨hzΩ, (hz1 : 1 < ‖z‖)⟩, rfl⟩
      refine ⟨⟨z, ⟨(le_of_lt hz1 :), subset_closure hzΩ⟩, rfl⟩, fun hm => ?_⟩
      have hz3 := (hR3 z ⟨(le_of_lt hz1 :), subset_closure hzΩ⟩).2
      rcases hm with ⟨v, hv, e⟩ | hm
      · obtain rfl := K.rimMap_injOn j ⟨(hγ v hv).1, (hγ v hv).2⟩
          ⟨le_of_lt hz1, hz3⟩ e
        exact (hΩo.frontier_eq ▸ hv : v ∈ closure Ω \ Ω).2 hzΩ
      · exact (ne_of_gt hz1) ((hmid (le_of_lt hz1) hz3).1 hm)
    · rintro _ ⟨⟨z, hz, rfl⟩, hzn⟩
      obtain ⟨h1, h3⟩ := hR3 z hz
      refine ⟨z, ⟨?_, h1.lt_of_ne fun e => hzn (.inr ((hmid h1 h3).2 e.symm))⟩, rfl⟩
      by_contra hzΩ
      exact hzn (.inl ⟨z, hΩo.frontier_eq ▸ ⟨hz.2, hzΩ⟩, rfl⟩)
  obtain ⟨θ, hθ⟩ : ∃ θ : closedBall (0 : E2) 1, ‖(θ : E2)‖ = 1 := by
    obtain ⟨θ, hθ⟩ := (NormedSpace.sphere_nonempty (x := (0 : E2)) (r := 1)).2 zero_le_one
    exact ⟨⟨θ, sphere_subset_closedBall hθ⟩, mem_sphere_zero_iff_norm.1 hθ⟩
  have hjP : c j ⊆ P '' R := by
    rintro _ ⟨w, ⟨hw1, hw0⟩, rfl⟩
    have e : K₁.slab j w = K.slab j (w.1, ⟨0, by norm_num⟩) := by
      show K.slab j (_, scaleLevel _ _) = _
      rw [show w.2 = ⟨0, by norm_num⟩ from Subtype.ext hw0, scaleLevel_zero]
      rfl
    refine ⟨rimCoord (w.1, ⟨0, by norm_num⟩), ?_, ?_⟩
    · have : ‖rimCoord (w.1, (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1))‖ = 1 := by
        rw [rimCoord, mul_zero, add_zero, one_smul, LinearIsometryEquiv.norm_map, hw1]
      exact ⟨this.ge, subset_closure (hin (mem_closedBall_zero_iff.2 (by linarith)))⟩
    · rw [e]
      exact congrArg (K.slab j) (rimPoint_rimCoord hw1 le_rfl)
  have hlim : ∀ σ : ℝ, |σ| = 1 → K.slab j (θ, ⟨0, by norm_num⟩) ∈ closure (K.slab j ''
      {w | ‖(w.1 : E2)‖ = 1 ∧ 0 < σ * w.2 ∧ σ * w.2 ≤ 1 / 4}) := fun σ hσ => by
    have hc : Continuous fun t : ℝ => K.slab j (θ, projIcc (-1) 1 (by norm_num) (σ * t)) :=
      (h.isEmbedding j).continuous.comp (by fun_prop)
    refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
      ((hc.tendsto' 0 _ ?_).mono_left nhdsWithin_le_nhds) ?_
    · rw [mul_zero, projIcc_of_mem _ (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)]
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with t ht
    have hσσ : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
    refine ⟨(θ, projIcc (-1) 1 (by norm_num) (σ * t)), ⟨hθ, ?_⟩, rfl⟩
    rw [projIcc_of_mem _ (abs_le.1 (by rw [abs_mul, hσ, one_mul, abs_of_pos ht.1]; linarith [ht.2]))]
    show 0 < σ * (σ * t) ∧ σ * (σ * t) ≤ 1 / 4
    rw [← mul_assoc, hσσ, one_mul]
    exact ⟨ht.1, ht.2.le⟩
  have hmc : K.slab j (θ, ⟨0, by norm_num⟩) ∈ c j := by
    refine ⟨(θ, ⟨0, by norm_num⟩), ⟨hθ, rfl⟩, ?_⟩
    show K.slab j (_, scaleLevel _ _) = _
    rw [scaleLevel_zero]
    rfl
  have hnc : ∀ w : Slab, (w.2 : ℝ) ≠ 0 → K.slab j w ∉ c j := fun w hw hm => by
    obtain ⟨v, ⟨-, hv⟩, e⟩ := hm
    obtain ⟨-, hvw⟩ := slab_apply_eq h.isEmbedding h.disjoint
      (show K.slab j (v.1, scaleLevel _ v.2) = K.slab j w from e)
    exact hw ((congrArg (fun q : Slab => (q.2 : ℝ)) hvw).symm.trans (by simp [scaleLevel, hv]))
  have hin' : (c j ∩ closure (P '' R \ c j)).Nonempty := by
    refine ⟨_, hmc, closure_mono ?_ (hlim 1 abs_one)⟩
    rintro _ ⟨w, ⟨hw1, hwp, hwq⟩, rfl⟩
    rw [one_mul] at hwp hwq
    refine ⟨⟨rimCoord w, ?_, congrArg (K.slab j) (rimPoint_rimCoord hw1 hwp.le)⟩, hnc w hwp.ne'⟩
    have : ‖rimCoord w‖ = 1 + 2 * (w.2 : ℝ) := by
      rw [rimCoord, norm_smul, Real.norm_of_nonneg (by linarith), LinearIsometryEquiv.norm_map,
        hw1, mul_one]
    exact ⟨show 1 ≤ ‖rimCoord w‖ by linarith,
      subset_closure (hin (mem_closedBall_zero_iff.2 (by linarith)))⟩
  have hout' : (c j ∩ closure (K₁.paint \ P '' R)).Nonempty := by
    refine ⟨_, hmc, closure_mono ?_ (hlim (-1) (by norm_num))⟩
    rintro _ ⟨w, ⟨hw1, hwp, -⟩, rfl⟩
    refine ⟨(h.mem_iff j w).2 hw1, fun ⟨z, hz, e⟩ => ?_⟩
    have e2 := congrArg (fun q : Slab => (q.2 : ℝ)) ((h.isEmbedding j).injective e)
    simp only [(rimPoint_spec (hR3 z hz).1 (hR3 z hz).2).2.1] at e2
    linarith [(hR3 z hz).1]
  exact ⟨P '' R, O, hRc, hO, hOP, hjP, hin', hout'⟩

/-- One more slab is made straight at the seam. -/
private theorem exists_straighten (hW : IsTopologicalManifoldWithBoundary 3 W) (n : ℕ)
    (hn : n < K.numSlabs) (hK : ∀ i : Fin K.numSlabs, (i : ℕ) < n → K.StraightAt i) :
    ∃ K' : Carving W, (K.IsLean → K'.IsLean) ∧ K'.numSlabs = K.numSlabs ∧ K'.body = K.body ∧
      K'.bandSides = K.bandSides ∧ K'.seam = K.seam ∧ K'.complexity = K.complexity ∧
      ∀ i : Fin K'.numSlabs, (i : ℕ) < n + 1 → K'.StraightAt i := by
  classical
  set j : Fin K.numSlabs := ⟨n, hn⟩
  have h := K.slabsInBody'
  obtain ⟨b, Ω, hbc, hbi, hb23, hfin, hstraight, hΩo, hin, hout, hfr⟩ := K.exists_rimBand hW j
  have hr : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  set K₁ := K.shrink hr
  set P := K.rimMap j
  have hring : ∀ q ∈ sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1, 1 ≤ ‖b q‖ ∧ ‖b q‖ ≤ 3 := fun q hq =>
    ⟨by linarith [(hb23 q hq).1], (hb23 q hq).2.le⟩
  have hrow : (fun u => P (b (u, 0))) '' sphere (0 : E2) 1 = P '' frontier Ω := by
    rw [hfr, image_image]
  have hoff : ∀ q ∈ sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ (l : Fin K.numSlabs) (w : Slab),
      ‖(w.1 : E2)‖ = 1 → P (b q) ≠ K₁.slab l w := by
    intro q hq l w _ e
    obtain ⟨-, hw⟩ := slab_apply_eq h.isEmbedding h.disjoint
      (show K.slab j (rimPoint (b q)) = K.slab l (w.1, scaleLevel _ w.2) from e)
    have h1 := congrArg (fun q : Slab => (q.2 : ℝ)) hw
    simp only [(rimPoint_spec (hring q hq).1 (hring q hq).2).2.1] at h1
    change (‖b q‖ - 1) / 2 = 1 / 2 * (w.2 : ℝ) at h1
    linarith [w.2.2.2, (hb23 q hq).1]
  obtain ⟨z₀⟩ : Nonempty (closedBall (0 : E2) 1) := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  obtain ⟨R, O, hR, hO, hOP, hjR, hin', hout'⟩ := K.exists_rimRegion hr j hΩo hin hout
  rw [← hrow] at hOP
  obtain ⟨s, hsb, hslabs, hballs, hball⟩ := K₁.exists_update_of_band
    (a := fun q => P (b q)) ((K.continuous_rimMap j).comp_continuousOn hbc)
    ((K.rimMap_injOn j).comp hbi fun q hq => hring q hq)
    (fun q hq => K.rimMap_mem_paint (hring q hq).1 (hring q hq).2) hoff
    (fun u hu => K.rimMap_mem_ball hr j z₀ (hb23 (u, 0) ⟨hu, by norm_num⟩).1.le
      (hring (u, 0) ⟨hu, by norm_num⟩).2)
    hR hO hOP hjR hin' hout'
  let K' : Carving W :=
    { K₁ with
      slab := update K₁.slab j s
      slabsInBody := hslabs
      nonempty_homeomorph_ball := hballs
      subset_ball := hball }
  refine ⟨K', fun hl => hl, rfl, rfl, rfl, rfl, rfl, fun i hi => ?_⟩
  rcases eq_or_ne i j with rfl | hij
  · have hs : ∀ (v : closedBall (0 : E2) 1) (t : Icc (-1 : ℝ) 1), ‖(v : E2)‖ = 1 →
        (s (v, t) ∈ K.seam ↔ P (b ((v : E2), 0)) ∈ K.seam) := fun v t hv => by
      rw [hsb (v, t) hv]
      exact hstraight (v : E2) (mem_sphere_zero_iff_norm.2 hv) ((t : ℝ) / 2)
        ⟨by linarith [t.2.1, t.2.2], by linarith [t.2.1, t.2.2]⟩
    have hs' : ∀ (v : closedBall (0 : E2) 1) (t : Icc (-1 : ℝ) 1), ‖(v : E2)‖ = 1 →
        (K'.slab j (v, t) ∈ K'.seam ↔ P (b ((v : E2), 0)) ∈ K.seam) := fun v t hv => by
      rw [show K'.slab j = s from Function.update_self (j : Fin K₁.numSlabs) s K₁.slab]
      exact hs v t hv
    refine ⟨Finite.of_finite_image (hfin.subset ?_) Subtype.val_injective.injOn,
      fun v t hv => (hs' v t hv).trans (hs' v _ hv).symm⟩
    rintro _ ⟨v, ⟨hv, hv'⟩, rfl⟩
    exact ⟨mem_sphere_zero_iff_norm.2 hv, (hs' v _ hv).1 hv'⟩
  · have hlt : (i : ℕ) < n := lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) fun e => hij (Fin.ext e)
    obtain ⟨hf, hst⟩ := hK i hlt
    have hslab : K'.slab i = K₁.slab i := update_of_ne hij _ _
    refine ⟨?_, fun v t hv => ?_⟩
    · have : K'.crossings i = K₁.crossings i := by
        ext v
        show _ ∧ K'.slab i _ ∈ _ ↔ _
        rw [hslab]
        rfl
      rw [this, K.crossings_shrink hr i]
      exact hf
    · show K'.slab i _ ∈ K.seam ↔ K'.slab i _ ∈ K.seam
      rw [hslab]
      show K.slab i (v, scaleLevel _ t) ∈ K.seam ↔ K.slab i (v, scaleLevel _ _) ∈ K.seam
      rw [scaleLevel_zero]
      exact hst v _ hv

/-- **Transversality**: a carving has a transverse one with the same band and as many slabs. -/
theorem exists_isTransverse (hW : IsTopologicalManifoldWithBoundary 3 W) :
    ∃ K' : Carving W, (K.IsLean → K'.IsLean) ∧ K'.numSlabs = K.numSlabs ∧ K'.body = K.body ∧
      K'.bandSides = K.bandSides ∧ K'.seam = K.seam ∧ K'.complexity = K.complexity ∧
      K'.IsTransverse := by
  have key : ∀ n, n ≤ K.numSlabs → ∃ K' : Carving W, (K.IsLean → K'.IsLean) ∧
      K'.numSlabs = K.numSlabs ∧ K'.body = K.body ∧ K'.bandSides = K.bandSides ∧
      K'.seam = K.seam ∧ K'.complexity = K.complexity ∧
      ∀ i : Fin K'.numSlabs, (i : ℕ) < n → K'.StraightAt i := by
    intro n hn
    induction n with
    | zero => exact ⟨K, id, rfl, rfl, rfl, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨K₁, hl, hm, hb, hs, hsm, hc, hst⟩ := ih (by omega)
      obtain ⟨K₂, hl', hm', hb', hs', hsm', hc', hst'⟩ :=
        K₁.exists_straighten hW n (by omega) hst
      exact ⟨K₂, hl' ∘ hl, hm'.trans hm, hb'.trans hb, hs'.trans hs, hsm'.trans hsm,
        hc'.trans hc, hst'⟩
  obtain ⟨K', hl, hm, hb, hs, hsm, hc, hst⟩ := key _ le_rfl
  exact ⟨K', hl, hm, hb, hs, hsm, hc,
    ⟨fun i => (hst i (hm ▸ i.2)).1, fun i => (hst i (hm ▸ i.2)).2⟩⟩

end Carving

end Canon

end
