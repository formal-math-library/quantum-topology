/-
Orbifolds without finitely many points at which they are cones.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ChangedMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ConformalMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OnPart
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.RegaugePieces
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TimeOnEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Conformal

/-!
# Orbifolds without some of their points

Let a four-orbifold be a cone over a closed three-orbifold near each of finitely many points, with a
bundle which comes from the link.  In polar coordinates the metric is that of a cylinder up to a
conformal factor.  So without these points the orbifold has, for a conformal metric, one more
cylindrical end for each of them.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.ConeAt F Q r q`: polar coordinates near `q`.
* `FurtherProofs.Orbifold.punctured q`: the orbifold without the points `q k`.
* `FurtherProofs.Orbifold.Puncture W c`: it has the ends `W` and one more for each point.

## Main result

* `FurtherProofs.Orbifold.nonempty_puncture`: there is such a structure.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Filter TopologicalSpace
open FurtherProofs.InstantonKnot (translate)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}

/-- Polar coordinates near the point `q`.  There the orbifold is a cone over the slice of the bundle
`Q`, and the distance from `q` at the time `t` is `r * exp (-t)`. -/
structure QuaternionBundle.ConeAt {Y : Type*} [TopologicalSpace Y] [OrbifoldSpace J Y]
    {S : MetricFrame J Y 3} (F : QuaternionBundle T) (Q : QuaternionBundle S) (r : ℝ) (q : M) where
  /-- The polar coordinates. -/
  map : OpenPartialHomeomorph (ℝ × Y) M
  mem_source_map (p : ℝ × Y) : p ∈ map.source ↔ -1 < p.1
  map_comap_atTop : Filter.map map (comap Prod.fst atTop) = 𝓝[≠] q
  /-- The isomorphisms of the fibres. -/
  turn : ℝ × Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]
  /-- The frames of the cylinder in those of the cone. -/
  rotation : ℝ × Y → Matrix (Fin 4) (Fin 4) ℝ
  rotation_mem (p : ℝ × Y) : rotation p ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ
  isBundleMap : Q.cylinder.IsBundleMap F map turn (fun p => (r * Real.exp (-p.1)) • rotation p) 0

namespace QuaternionBundle.ConeAt

variable {Y : Type*} [TopologicalSpace Y] [OrbifoldSpace J Y] {S : MetricFrame J Y 3}
  {F : QuaternionBundle T} {Q : QuaternionBundle S} {r : ℝ} {q : M} (c : F.ConeAt Q r q)

/-- The times at which the polar coordinates are near the point. -/
theorem tendsto_map : Tendsto c.map (comap Prod.fst atTop) (𝓝 q) :=
  c.map_comap_atTop.le.trans nhdsWithin_le_nhds

/-- The point together with a smaller punctured ball is compact. -/
theorem isCompact_insert [CompactSpace Y] {t : ℝ} (ht : -1 < t) :
    IsCompact (insert q (c.map '' {p | t ≤ p.1})) := by
  have h1 : Tendsto (fun p : {p : ℝ × Y | t ≤ p.1} => p.1.1) (cocompact _) atTop := by
    refine tendsto_atTop.2 fun s => ?_
    have h2 : IsCompact (Subtype.val ⁻¹' Icc t s ×ˢ (univ : Set Y) : Set {p : ℝ × Y | t ≤ p.1}) :=
      (isClosed_le continuous_const continuous_fst).isClosedEmbedding_subtypeVal.isCompact_preimage
        (isCompact_Icc.prod isCompact_univ)
    filter_upwards [h2.compl_mem_cocompact] with p hp
    by_contra! h
    exact hp ⟨⟨p.2, h.le⟩, trivial⟩
  rw [image_eq_range]
  exact (c.tendsto_map.comp (tendsto_comap_iff.2 h1)).isCompact_insert_range_of_cocompact
    (continuousOn_iff_continuous_domRestrict.1 (c.map.continuousOn.mono fun p hp =>
      (c.mem_source_map p).2 (ht.trans_le hp)))

/-- Smaller punctured balls are punctured neighbourhoods. -/
theorem image_mem_nhdsNE (t : ℝ) : c.map '' {p | t < p.1} ∈ 𝓝[≠] q := by
  rw [← c.map_comap_atTop]
  exact image_mem_map (preimage_mem_comap (Ioi_mem_atTop t))

/-- The point is not in the punctured ball. -/
theorem notMem_target : q ∉ c.map.target := fun hq => by
  have hs := (c.mem_source_map _).1 (c.map.map_target hq)
  have h1 : ∀ᶠ x in 𝓝 q, (c.map.symm x).1 < (c.map.symm q).1 + 1 :=
    (continuous_fst.continuousAt.comp (c.map.continuousAt_symm hq)).eventually_lt
      continuousAt_const (lt_add_one _)
  have : Nonempty Y := ⟨(c.map.symm q).2⟩
  have : (𝓝[≠] q).NeBot := c.map_comap_atTop ▸ inferInstance
  obtain ⟨_, ⟨p, hp, rfl⟩, h⟩ := Filter.nonempty_of_mem (inter_mem
    (c.image_mem_nhdsNE ((c.map.symm q).1 + 1)) (h1.filter_mono nhdsWithin_le_nhds))
  have h2 : (c.map.symm (c.map p)).1 < (c.map.symm q).1 + 1 := h
  rw [c.map.left_inv ((c.mem_source_map p).2 (hs.trans ((lt_add_one _).trans hp)))] at h2
  exact lt_asymm h2 hp

end QuaternionBundle.ConeAt

variable [MeasurableSpace E'] [BorelSpace E'] {F : QuaternionBundle T} {κ κ' : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {L : κ' → SliceDatum J} {r : ℝ} {q : κ' → M}

section

variable [T1Space M] [Finite κ']

/-- The orbifold without the points `q k`. -/
def punctured (q : κ' → M) : Opens M := ⟨(range q)ᶜ, (finite_range q).isClosed.isOpen_compl⟩

/-- The orbifold without the points `q k`, with a metric in the same conformal class for which it
has one more cylindrical end for each of them. -/
structure Puncture (W : F.Ends N ε) (c : ∀ k, F.ConeAt (L k).bundle r (q k)) where
  /-- The metric. -/
  frame : MetricFrame I (punctured q) 4
  /-- The bundle. -/
  bundle : QuaternionBundle frame
  /-- The inclusion. -/
  inclusion : OpenPartialHomeomorph (punctured q) M
  source_inclusion : inclusion.source = univ
  inclusion_apply (x : punctured q) : inclusion x = x
  /-- The function by which the frames are multiplied. -/
  factor : punctured q → ℝ
  isSmoothFunction_factor : IsSmoothFunction I factor
  factor_pos (x : punctured q) : 0 < factor x
  /-- The change of the fibres. -/
  turn : punctured q → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]
  /-- The change of the frames. -/
  rotation : punctured q → Matrix (Fin 4) (Fin 4) ℝ
  rotation_mem (x : punctured q) : rotation x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ
  isBundleMap : bundle.IsBundleMap F inclusion turn (fun x => factor x • rotation x) 0
  eq_of_forall (x : punctured q) : (∀ k, (x : M) ∉ (c k).map.target) →
    factor x = 1 ∧ turn x = .refl ℝ ℍ[ℝ] ∧ rotation x = 1
  /-- The ends. -/
  ends : bundle.Ends (Sum.elim N L) (Sum.elim ε fun _ => 1)
  ends_inl (k : κ) (p : ℝ × (N k).Slice) : 0 < ε k * p.1 →
    ((ends.endAt (.inl k)).map p : M) = (W.endAt k).map p
  ends_inr (k : κ') (p : ℝ × (L k).Slice) : 0 < p.1 →
    ((ends.endAt (.inr k)).map p : M) = (c k).map (p.1 + 1, p.2)

end

private theorem smul_mul_inv {n : ℕ} {a : ℝ} (ha : a ≠ 0) (R : Matrix (Fin n) (Fin n) ℝ) :
    a • R * (a • 1)⁻¹ = R := by
  rw [Matrix.inv_eq_right_inv (B := a⁻¹ • 1) (by simp [smul_smul, ha])]
  simp [smul_smul, ha]

/-- A map of bundles keeps the orientation if its matrices have positive determinants. -/
private theorem isPositive {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
    {T' : MetricFrame I X 4} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph X M}
    {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : X → Matrix (Fin 4) (Fin 4) ℝ}
    {b : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (h : F'.IsBundleMap F j U B b)
    (hB : ∀ x, 0 < (B x).det) : T'.IsPositive T j :=
  MetricFrame.isPositive_of_det_pos fun x hx => by
    obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
    exact ⟨e, he.toIsLift, he.derivMatrix_eq ▸ hB x⟩

variable [T2Space M] [Finite κ'] [I.Boundaryless] [J.Boundaryless] (W : F.Ends N ε)
  (c : ∀ k, F.ConeAt (L k).bundle r (q k))

/-- **Cone points may be taken out**: then the orbifold has one more end for each of them. -/
theorem nonempty_puncture [Nonempty (punctured q)] (hr : 0 < r)
    (hd : Pairwise (onFun Disjoint fun k => insert (q k) (c k).map.target))
    (hτ : ∀ k, ∀ x ∈ insert (q k) (c k).map.target, W.time x ≤ 0) : Nonempty (Puncture W c) := by
  set O := punctured q with hO
  have hqO (k : κ') {x : M} (hx : x ∈ (c k).map.target) : x ∈ O := by
    rintro ⟨l, rfl⟩
    obtain rfl | h := eq_or_ne k l
    · exact (c k).notMem_target hx
    · exact disjoint_left.1 (hd h) (.inr hx) (.inl rfl)
  let i : OpenPartialHomeomorph O M := O.openPartialHomeomorphSubtypeCoe ‹_›
  have hit : i.target = O := O.openPartialHomeomorphSubtypeCoe_target ‹_›
  have hi {x : M} (hx : x ∈ O) : (i.symm x : M) = x := i.right_inv (hit.ge hx)
  have h0 : (F.onPart O).toMetricBundle.IsIdentification F.toMetricBundle i :=
    F.toMetricBundle.isIdentification_onPart fun _ _ => rfl
  -- the polar coordinates
  let j (k : κ') : OpenPartialHomeomorph (ℝ × (L k).Slice) O := (c k).map.trans i.symm
  have hj (k : κ') (p : ℝ × (L k).Slice) : p ∈ (j k).source ↔ -1 < p.1 := by
    refine ⟨fun h => ((c k).mem_source_map p).1 h.1, fun h => ?_⟩
    have h1 := ((c k).mem_source_map p).2 h
    exact ⟨h1, hit.ge (hqO k ((c k).map.map_source h1))⟩
  have hjc (k : κ') {p : ℝ × (L k).Slice} (hp : -1 < p.1) : (j k p : M) = (c k).map p :=
    hi (hqO k ((c k).map.map_source (((c k).mem_source_map p).2 hp)))
  have hjd : Pairwise (onFun Disjoint fun k => (j k).target) := fun k l h =>
    disjoint_left.2 fun x hx hx' => disjoint_left.1 (hd h) (.inr hx.2) (.inr hx'.2)
  have hb (k : κ') : (L k).bundle.cylinder.IsBundleMap (F.onPart O) (j k) (c k).turn
      (fun p => (r * Real.exp (-p.1)) • (c k).rotation p) 0 := by
    have h1 := (c k).isBundleMap.trans (QuaternionBundle.isBundleMap_of_isIdentification h0.symm)
    simp only [LinearIsometryEquiv.trans_refl, mul_one, Pi.zero_apply, map_zero, add_zero] at h1
    exact h1
  have hjC (k : κ') : IsClosed (j k '' {p | -(1 / 2) ≤ 1 * p.1}) := by
    have h1 : j k '' {p | -(1 / 2) ≤ 1 * p.1} =
        Subtype.val ⁻¹' insert (q k) ((c k).map '' {p | -(1 / 2) ≤ p.1}) := by
      simp only [one_mul]
      refine Subset.antisymm ?_ fun x hx => ?_
      · rintro _ ⟨p, hp, rfl⟩
        exact .inr ⟨p, hp, (hjc k (lt_of_lt_of_le (by norm_num) hp)).symm⟩
      · obtain hx | ⟨p, hp, hx⟩ := hx
        · exact absurd ⟨k, hx.symm⟩ x.2
        · exact ⟨p, hp, Subtype.ext ((hjc k (lt_of_lt_of_le (by norm_num) hp)).trans hx)⟩
    rw [h1]
    exact ((c k).isCompact_insert (by norm_num)).isClosed.preimage continuous_subtype_val
  obtain ⟨σ, hσ, hσ1, hσ2⟩ := exists_timeOnEnds (I := I) (ε := fun _ : κ' => 1) (j := j)
    (δ := 1 / 2) (by norm_num) (fun k x hx => by
      obtain ⟨e, _, _, _, he⟩ := (hb k).exists_lift hx
      exact ⟨e, he.toIsLift⟩) hjd (fun k p hp => (hj k p).2 (by linarith)) hjC
  simp only [one_mul] at hσ1 hσ2
  -- the metric
  let φ (s : ℝ) : ℝ := Real.exp (Real.smoothTransition s * (Real.log r - s))
  have hφ : ContDiff ℝ ∞ φ := (Real.smoothTransition.contDiff.mul
    (contDiff_const.sub contDiff_id)).exp
  have hρ : IsSmoothFunction I (φ ∘ σ) := hφ.contMDiff.comp hσ
  have hρ0 (x : O) : 0 < (φ ∘ σ) x := Real.exp_pos _
  have hρ1 {x : O} (hx : σ x ≤ 0) : (φ ∘ σ) x = 1 := by
    simp [φ, Real.smoothTransition.zero_of_nonpos hx]
  have hρ2 (k : κ') {p : ℝ × (L k).Slice} (hp : 1 ≤ p.1) :
      (φ ∘ σ) (j k p) = r * Real.exp (-p.1) := by
    simp only [φ, comp_apply, hσ1 k p (zero_le_one.trans hp),
      Real.smoothTransition.one_of_one_le hp, one_mul, sub_eq_add_neg, Real.exp_add,
      Real.exp_log hr]
  let G := (T.onPart O).conformal hρ hρ0
  have hG := (F.onPart O).isBundleMap_stretch G
  have hGp := isPositive hG G.det_pos
  -- the ends
  let m (k : κ') : OpenPartialHomeomorph (ℝ × (L k).Slice) O :=
    (j k).restrOpen {p | 1 < p.1} (isOpen_lt continuous_const continuous_fst)
  have hm (k : κ') : (L k).bundle.cylinder.IsBundleMap ((F.onPart O).stretch G) (m k) (c k).turn
      (c k).rotation 0 := by
    have h1 := ((hb k).restrOpen (isOpen_lt continuous_const continuous_fst :
      IsOpen {p : ℝ × (L k).Slice | 1 < p.1})).trans (hG.symm hGp)
    simp only [Pi.zero_apply, map_zero, neg_zero, add_zero, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.trans_refl, OpenPartialHomeomorph.refl_apply] at h1
    refine QuaternionBundle.IsBundleMap.congr h1 (fun p hp => ⟨rfl, ?_⟩) (c k).isBundleMap.map_mul
    have h2 : G.toFun (j k p) = (r * Real.exp (-p.1)) • 1 :=
      congrArg (fun a : ℝ => a • (1 : Matrix (Fin 4) (Fin 4) ℝ)) (hρ2 k (le_of_lt hp.2))
    exact (congrArg (fun B => (r * Real.exp (-p.1)) • (c k).rotation p * B⁻¹) h2).trans
      (smul_mul_inv (by positivity) _) |>.symm
  have hmd : Pairwise (onFun Disjoint fun k => (m k).target) := fun k l h =>
    (hjd h).mono inter_subset_left inter_subset_left
  obtain ⟨S, hS, hSm, R, hR, hRm, hid, hRU, hoff⟩ :=
    ((F.onPart O).stretch G).exists_forall_isBundleMap (F' := fun k => (L k).bundle.cylinder)
      (j := m) (U := fun k => (c k).turn)
      (fun k => (hm k).isIsometry fun p _ => (c k).rotation_mem p)
      (fun k => (c k).isBundleMap.map_mul) (fun k => (hm k).isCovered) hmd
  set F₁ := ((F.onPart O).stretch G).regauge hS hSm R hR hRm
  have hid (k : κ') : (L k).bundle.cylinder.toMetricBundle.IsIdentification F₁.toMetricBundle
      (m k) := by
    obtain ⟨b, hb⟩ := hid k
    refine hb.isIdentification fun p hp => ⟨rfl, rfl, hb.shift_eq_zero hp ?_⟩
    filter_upwards [(m k).open_source.mem_nhds hp] with x hx hxr
    refine (hb.eq_of_regular hx ((hm k).regauge hS hSm hR hRm) hxr fun y hy hyr => ?_).2
    have h1 := hRU k (lift y) hyr (by rwa [proj_lift])
    rw [proj_lift] at h1
    rw [h1, LinearIsometryEquiv.self_trans_symm]
  have hF₁ : F₁.IsBundleMap F i (fun x => (R x).symm) (fun x => (φ ∘ σ) x • S x) 0 := by
    have h1 := ((((F.onPart O).stretch G).isBundleMap_regauge hS hSm hR hRm).trans hG).trans
      (QuaternionBundle.isBundleMap_of_isIdentification h0)
    have h2 (x : O) : G.toFun x = (φ ∘ σ) x • 1 := rfl
    simp only [Pi.zero_apply, map_zero, add_zero, OpenPartialHomeomorph.refl_trans,
      LinearIsometryEquiv.trans_refl, mul_one, OpenPartialHomeomorph.refl_apply, h2,
      mul_smul_comm] at h1
    exact h1
  -- the old ends
  have hW {x : M} (hx : 0 < W.time x) : x ∈ O := by
    rintro ⟨k, rfl⟩
    exact (hτ k _ (.inl rfl)).not_gt hx
  have hWσ {x : O} (hx : 0 < W.time x) : σ x < 0 := by
    by_contra! h
    obtain ⟨k, p, hp, rfl⟩ := hσ2 x h
    have h1 := (j k).map_source ((hj k p).2 (by linarith))
    exact (hτ k _ (.inr h1.2)).not_gt hx
  have hSR {x : O} (hx : σ x ≤ 0) : (φ ∘ σ) x = 1 ∧ (R x).symm = .refl ℝ ℍ[ℝ] ∧ S x = 1 := by
    have h1 := hoff x fun k hk => by
      have h2 := ((m k).map_target hk).2
      have h3 : σ (m k ((m k).symm x)) = _ := hσ1 k _ (zero_le_one.trans (le_of_lt h2))
      rw [(m k).right_inv hk] at h3
      exact absurd (h3 ▸ hx) (not_le.2 (zero_lt_one.trans h2))
    rw [h1.1, h1.2]
    exact ⟨hρ1 hx, rfl, rfl⟩
  have hF₁p := isPositive hF₁ fun x => by
    rw [Matrix.det_smul, (Matrix.mem_specialOrthogonalGroup_iff.1 (hS x)).2, mul_one]
    exact pow_pos (hρ0 x) _
  have hWp (k : κ) {p : ℝ × (N k).Slice} (hp : p ∈ (W.endAt k).map.source) :
      0 < W.time ((W.endAt k).map p) :=
    (((W.endAt k).mem_source_map p).1 hp).trans_eq (W.isEndSystem.apply_map k p hp).symm
  have hold (k : κ) : (N k).bundle.toMetricBundle.cylinder.IsIdentification F₁.toMetricBundle
      ((W.endAt k).map.trans i.symm) := by
    have h1 := (QuaternionBundle.isBundleMap_of_isIdentification (F' := (N k).bundle.cylinder)
      (W.endAt k).isIdentification).trans (hF₁.symm hF₁p)
    refine h1.isIdentification fun p hp => ?_
    have h2 := hWp k hp.1
    rw [← hi (hW h2)] at h2
    obtain ⟨h3, h4, h5⟩ := hSR (hWσ h2).le
    refine ⟨?_, ?_, by simp⟩
    · exact (congrArg (fun U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => (LinearIsometryEquiv.refl ℝ ℍ[ℝ]).trans U.symm)
        h4).trans rfl
    · show 1 * ((φ ∘ σ) (i.symm _) • S (i.symm _))⁻¹ = 1
      rw [h3, h5, one_smul, inv_one, one_mul]
  have hnew (k : κ') : (L k).bundle.toMetricBundle.cylinder.IsIdentification F₁.toMetricBundle
      ((translate (L k).Slice 1).trans (m k)) :=
    ((L k).bundle.toMetricBundle.isIdentification_translate 1).trans (hid k)
  -- the time
  let τ (x : O) : ℝ := (1 - Real.smoothTransition (2 * σ x)) * W.time x +
    Real.smoothTransition (2 * σ x) * (σ x - 1)
  have hτ0 {x : O} (hx : σ x ≤ 0) : τ x = W.time x := by
    simp [τ, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * σ x ≤ 0)]
  have hτ1 {x : O} (hx : 1 ≤ σ x) : τ x = σ x - 1 := by
    simp [τ, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * σ x)]
  have hτ2 {x : O} (hx : 0 ≤ σ x) (hx' : σ x ≤ 1) : τ x ≤ 0 := by
    obtain ⟨k, p, hp, rfl⟩ := hσ2 x hx
    have h1 := (j k).map_source ((hj k p).2 (by linarith))
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (Real.smoothTransition.le_one _))
      (hτ k _ (.inr h1.2))) (mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg _)
        (sub_nonpos.2 hx'))
  have hτs : IsSmoothFunction I τ := by
    have h1 : IsSmoothFunction I fun x => Real.smoothTransition (2 * σ x) :=
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).contMDiff.comp hσ
    have h2 : IsSmoothFunction I fun x : O => W.time x :=
      W.isEndSystem.contMDiff.comp contMDiff_subtype_val
    exact ((contMDiff_const.sub h1).mul h2).add (h1.mul (hσ.sub contMDiff_const))
  let e (k : κ) : OpenPartialHomeomorph (ℝ × (N k).Slice) O := (W.endAt k).map.trans i.symm
  let e' (k : κ') : OpenPartialHomeomorph (ℝ × (L k).Slice) O :=
    (translate (L k).Slice 1).trans (m k)
  have he (k : κ) (p : ℝ × (N k).Slice) : p ∈ (e k).source ↔ 0 < ε k * p.1 := by
    refine ⟨fun h => ((W.endAt k).mem_source_map p).1 h.1, fun h => ?_⟩
    have h1 := ((W.endAt k).mem_source_map p).2 h
    exact ⟨h1, hit.ge (hW (hWp k h1))⟩
  have he' (k : κ') (p : ℝ × (L k).Slice) : p ∈ (e' k).source ↔ 0 < 1 * p.1 := by
    refine ⟨fun h => ?_, fun h => ⟨mem_univ _, (hj k _).2 ?_, ?_⟩⟩
    · have h1 : 1 < p.1 + 1 := h.2.2
      linarith
    · show -1 < p.1 + 1
      linarith
    · show 1 < p.1 + 1
      linarith
  have hec (k : κ) {p : ℝ × (N k).Slice} (hp : p ∈ (e k).source) :
      (e k p : M) = (W.endAt k).map p := hi (hW (hWp k hp.1))
  have hτe (k : κ) (p : ℝ × (N k).Slice) (hp : p ∈ (e k).source) : τ (e k p) = ε k * p.1 := by
    have h1 := hWp k hp.1
    rw [← hec k hp] at h1
    rw [hτ0 (hWσ h1).le, hec k hp]
    exact W.isEndSystem.apply_map k p hp.1
  have hτe' (k : κ') (p : ℝ × (L k).Slice) (hp : p ∈ (e' k).source) : τ (e' k p) = 1 * p.1 := by
    have h1 := (he' k p).1 hp
    have h2 : σ (e' k p) = p.1 + 1 := hσ1 k (p.1 + 1, p.2) (show 0 ≤ p.1 + 1 by linarith)
    rw [hτ1 (by linarith), h2, one_mul, add_sub_cancel_right]
  have hec' (k : κ) {x : O} (hx : x ∈ (e k).target) :
      0 < W.time x ∧ (x : M) ∈ (W.endAt k).map.target := by
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (e k).source, e k p = x :=
      ⟨_, (e k).map_target hx, (e k).right_inv hx⟩
    exact hec k hp ▸ ⟨hWp k hp.1, (W.endAt k).map.map_source hp.1⟩
  have hjc' (k : κ') {x : O} (hx : x ∈ (e' k).target) : (x : M) ∈ (c k).map.target := hx.1.1.2
  refine ⟨{
    frame := _
    bundle := F₁
    inclusion := i
    source_inclusion := rfl
    inclusion_apply := fun _ => rfl
    factor := φ ∘ σ
    isSmoothFunction_factor := hρ
    factor_pos := hρ0
    turn := fun x => (R x).symm
    rotation := S
    rotation_mem := hS
    isBundleMap := hF₁
    eq_of_forall := fun x hx => hSR ?_
    ends :=
      { endAt := fun
          | .inl k => ⟨e k, he k, hold k⟩
          | .inr k => ⟨e' k, he' k, hnew k⟩
        sign_mul_self := fun
          | .inl k => W.sign_mul_self k
          | .inr k => one_mul 1
        time := τ
        isEndSystem := ⟨hτs, fun a => ?_, fun
          | .inl k => hτe k
          | .inr k => hτe' k, ?_, ?_⟩ }
    ends_inl := fun k p hp => hec k ((he k p).2 hp)
    ends_inr := fun k p hp => hjc k (p := (p.1 + 1, p.2)) (show -1 < p.1 + 1 by linarith) }⟩
  · by_contra! h
    obtain ⟨k, p, hp, rfl⟩ := hσ2 x h.le
    exact hx k ((j k).map_source ((hj k p).2 (by linarith))).2
  · let B (k : κ') : Set M := interior (insert (q k) ((c k).map '' {p | max a 0 + 1 < p.1}))
    have h1 : IsCompact ({x | W.time x ≤ max a 0} \ ⋃ k, B k) :=
      (W.isEndSystem.isCompact_le _).diff (isOpen_iUnion fun _ => isOpen_interior)
    have h2 : {x | W.time x ≤ max a 0} \ ⋃ k, B k ⊆ range ((↑) : O → M) := fun x hx =>
      ⟨⟨x, fun ⟨k, hk⟩ => hx.2 (mem_iUnion.2 ⟨k, hk ▸ mem_interior_iff_mem_nhds.2
        (insert_mem_nhds_iff.2 ((c k).image_mem_nhdsNE _))⟩)⟩, rfl⟩
    refine ((Topology.IsInducing.subtypeVal.isCompact_preimage_iff h2).2 h1).of_isClosed_subset
      (isClosed_le hτs.continuous continuous_const) fun x (hx : τ x ≤ a) => ⟨?_, fun h => ?_⟩
    · rcases le_or_gt (σ x) 0 with h | h
      · exact ((hτ0 h).symm.trans_le hx).trans (le_max_left _ _)
      · by_contra! h3
        exact (hWσ ((le_max_right a 0).trans_lt (not_le.1 h3))).not_gt h
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      obtain h3 | ⟨p, hp, hpx⟩ := interior_subset hk
      · exact x.2 ⟨k, h3.symm⟩
      · have hp' : max a 0 + 1 < p.1 := hp
        have h4 := le_max_left a 0
        have h5 := le_max_right a 0
        have h6 : j k p = x := Subtype.ext ((hjc k (by linarith)).trans hpx)
        have h7 := hσ1 k p (by linarith)
        rw [h6] at h7
        linarith [hτ1 (x := x) (by linarith)]
  · refine Subset.antisymm (iUnion_subset ?_) fun x (hx : 0 < τ x) => ?_
    · rintro (k | k) x hx
      · have h1 := (e k).map_target hx
        have h2 := hτe k _ h1
        rw [(e k).right_inv hx] at h2
        exact ((he k _).1 h1).trans_eq h2.symm
      · have h1 := (e' k).map_target hx
        have h2 := hτe' k _ h1
        rw [(e' k).right_inv hx] at h2
        exact ((he' k _).1 h1).trans_eq h2.symm
    · rcases le_or_gt (σ x) 0 with h | h
      · rw [hτ0 h] at hx
        obtain ⟨k, p, hp, hpx⟩ := W.isEndSystem.exists_map_eq hx
        have h1 : p ∈ (e k).source := (he k p).2 (((W.endAt k).mem_source_map p).1 hp)
        exact mem_iUnion.2 ⟨.inl k, (Subtype.ext ((hec k h1).trans hpx) : e k p = x) ▸
          (e k).map_source h1⟩
      · have h1 : 1 < σ x := by
          by_contra! h1
          exact (hτ2 h.le h1).not_gt hx
        obtain ⟨k, p, hp, rfl⟩ := hσ2 x h.le
        rw [hσ1 k p hp] at h1
        have h2 : e' k (p.1 - 1, p.2) = j k p := congrArg (j k) (Prod.ext (sub_add_cancel _ _) rfl)
        exact mem_iUnion.2 ⟨.inr k, h2 ▸ (e' k).map_source ((he' k _).2
          (show 0 < 1 * (p.1 - 1) by linarith))⟩
  · rintro (k | k) (l | l) hkl
    · exact disjoint_left.2 fun x hx hx' => disjoint_left.1
        (W.isEndSystem.disjoint (ne_of_apply_ne _ hkl)) (hec' k hx).2 (hec' l hx').2
    · exact disjoint_left.2 fun x hx hx' => (hτ l _ (.inr (hjc' l hx'))).not_gt (hec' k hx).1
    · exact disjoint_left.2 fun x hx hx' => (hτ k _ (.inr (hjc' k hx))).not_gt (hec' l hx').1
    · exact disjoint_left.2 fun x hx hx' => disjoint_left.1 (hd (ne_of_apply_ne _ hkl))
        (.inr (hjc' k hx)) (.inr (hjc' l hx'))

end FurtherProofs.Orbifold
