/-
Scaled limits from radius one.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.Extension

/-!
# Scaled limits from radius one

As the scaled maps are compatible with the scaling of the cone, a scaled limit only has to be
checked at the points of radius one.  A map with one is continuous at the cone-locus, and if it
is conically smooth off the cone-locus it is conically smooth.

## Main results

* `Topology.Conical.tendsto_scaled_of_unit`: convergence at radius one gives convergence.
* `Topology.Conical.continuousAt_of_unit`: continuity at the cone-locus.
* `Topology.Conical.smoothOn_of_hasScaledLimit`.
-/

open Set Filter
open scoped NNReal Topology

noncomputable section

namespace Topology.Conical

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {P F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : P →L[ℝ] F} {g D : P × OpenCone Y → F × OpenCone Z}

/-- The scaling of a scaled value. -/
def scaleValue (r : ℝ≥0) (v : F × OpenCone Z) : F × OpenCone Z :=
  ((r : ℝ) • v.1, OpenCone.scale r v.2)

theorem continuous_scaleValue [CompactSpace Z] :
    Continuous fun q : ℝ≥0 × (F × OpenCone Z) => scaleValue q.1 q.2 :=
  ((NNReal.continuous_coe.comp continuous_fst).smul continuous_snd.fst).prodMk
    (continuous_scale₂.comp (continuous_fst.prodMk continuous_snd.snd))

omit [TopologicalSpace Y] [TopologicalSpace Z] in
/-- The scaled map at a point of radius `r` from the one at radius one. -/
theorem scaled_mk {s r : ℝ≥0} (hr : 0 < r) (p : P) (l : Y) :
    scaled A g (s, (p, OpenCone.mk r l)) =
      scaleValue r (scaled A g (s * r, (p, OpenCone.mk 1 l))) := by
  have hr' : (r : ℝ) ≠ 0 := (NNReal.coe_pos.2 hr).ne'
  simp only [scaled, scaleValue, OpenCone.scale_mk, mul_one, OpenCone.scale_scale, NNReal.coe_mul]
  refine Prod.ext ?_ ?_
  · show _ = (r : ℝ) • _
    rw [smul_smul, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hr', one_mul]
  · show _ = OpenCone.scale _ _
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

variable [CompactSpace Y] [CompactSpace Z]
  [WeaklyLocallyCompactSpace (F × OpenCone Z)] {V : Set P} {p : P}

/-- Convergence at radius one gives convergence of the scaled maps at every point. -/
theorem tendsto_scaled_of_unit (hV : V ∈ 𝓝 p) (hap : ∀ p' ∈ V, g (p', OpenCone.apex) =
      (A p', OpenCone.apex))
    (hunit : ∀ l, Tendsto (fun q : ℝ≥0 × (P × Y) => scaled A g (q.1, (q.2.1, OpenCone.mk 1 q.2.2)))
      (𝓝[{q | 0 < q.1}] ((0 : ℝ≥0), (p, l))) (𝓝 (D (p, OpenCone.mk 1 l))))
    (hD0 : D (p, OpenCone.apex) = (0, OpenCone.apex))
    (hD : ∀ (r : ℝ≥0) l, D (p, OpenCone.mk r l) = scaleValue r (D (p, OpenCone.mk 1 l)))
    (c : OpenCone Y) :
    Tendsto (scaled A g) (𝓝[{q | 0 < q.1}] ((0 : ℝ≥0), (p, c))) (𝓝 (D (p, c))) := by
  rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨r, l, hr, rfl⟩
  · rw [hD0]
    choose K hK hKD using fun l => exists_compact_mem_nhds (D (p, OpenCone.mk 1 l))
    have hloc : ∀ l : Y, ∃ N : Set Y, N ∈ 𝓝 l ∧ ∀ᶠ q : ℝ≥0 × P in 𝓝 ((0 : ℝ≥0), p),
        0 < q.1 → ∀ y ∈ N, scaled A g (q.1, (q.2, OpenCone.mk 1 y)) ∈ K l := fun l => by
      obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1
        (eventually_nhdsWithin_iff.1 ((hunit l).eventually (hKD l)))
      obtain ⟨W₁, hW₁, N, hN, hWN⟩ := mem_nhds_prod_iff.1 hW
      exact ⟨N, hN, mem_of_superset (prod_mem_nhds hU hW₁) fun q hq h0 y hy =>
        hUW (a := (q.1, (q.2, y))) ⟨hq.1, hWN ⟨hq.2, hy⟩⟩ h0⟩
    choose N hN hNK using hloc
    obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover N fun l _ => hN l
    have hsc : ∀ᶠ q : ℝ≥0 × P in 𝓝 ((0 : ℝ≥0), p), 0 < q.1 → ∀ y : Y,
        scaled A g (q.1, (q.2, OpenCone.mk 1 y)) ∈ ⋃ l ∈ t, K l := by
      filter_upwards [(eventually_all_finset t).2 fun l _ => hNK l] with q hq h0 y
      obtain ⟨l, hl, hy⟩ := mem_iUnion₂.1 (ht.2 (mem_univ y))
      exact mem_iUnion₂.2 ⟨l, hl, hq l hl h0 y hy⟩
    intro O hO
    have hKO : ∀ᶠ r : ℝ≥0 in 𝓝 0, ∀ v ∈ ⋃ l ∈ t, K l, scaleValue r v ∈ O := by
      refine (t.isCompact_biUnion fun l _ => hK l).eventually_forall_of_forall_eventually
        fun v _ => ?_
      refine (continuous_scaleValue.tendsto' _ _ ?_).eventually hO
      simp [scaleValue]
    have hr0 : Tendsto (fun q : ℝ≥0 × (P × OpenCone Y) => OpenCone.radius q.2.2)
        (𝓝[{q | 0 < q.1}] ((0 : ℝ≥0), (p, OpenCone.apex))) (𝓝 0) :=
      ((OpenCone.continuous_radius.comp continuous_snd.snd).tendsto' _ _
        (by simp)).mono_left inf_le_left
    have hs : Tendsto (fun q : ℝ≥0 × (P × OpenCone Y) => (q.1 * OpenCone.radius q.2.2, q.2.1))
        (𝓝[{q | 0 < q.1}] ((0 : ℝ≥0), (p, OpenCone.apex))) (𝓝 ((0 : ℝ≥0), p)) :=
      (((continuous_fst.mul (OpenCone.continuous_radius.comp continuous_snd.snd)).prodMk
        continuous_snd.fst).tendsto' _ _ (by simp)).mono_left inf_le_left
    have hp : Tendsto (fun q : ℝ≥0 × (P × OpenCone Y) => q.2.1)
        (𝓝[{q | 0 < q.1}] ((0 : ℝ≥0), (p, OpenCone.apex))) (𝓝 p) :=
      (continuous_snd.fst.tendsto' _ _ rfl).mono_left inf_le_left
    show ∀ᶠ q in 𝓝[{q | 0 < q.1}] ((0 : ℝ≥0), (p, OpenCone.apex)), scaled A g q ∈ O
    filter_upwards [hr0.eventually hKO, hs.eventually hsc, hp.eventually hV, self_mem_nhdsWithin]
      with q hq hq' hqV hq0
    obtain ⟨s, p', c⟩ := q
    rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨r, l, hr, rfl⟩
    · convert mem_of_mem_nhds hO using 1
      simp [scaled, hap p' hqV]
    · rw [scaled_mk hr]
      exact hq _ (hq' (mul_pos hq0 hr) l)
  · rw [hD r l]
    have hf : IsOpenEmbedding fun w : ℝ≥0 × P × (Ioi (0 : ℝ≥0) × Y) =>
        (w.1, (w.2.1, OpenCone.mk (w.2.2.1 : ℝ≥0) w.2.2.2)) :=
      IsOpenEmbedding.id.prodMap (IsOpenEmbedding.id.prodMap OpenCone.isOpenEmbedding_mk)
    rw [nhdsWithin, ← hf.map_nhds_eq (((0 : ℝ≥0), p, (⟨r, hr⟩, l))),
      ← map_inf_principal_preimage, tendsto_map'_iff]
    have hw : Tendsto (fun w : ℝ≥0 × P × (Ioi (0 : ℝ≥0) × Y) =>
        (w.1 * (w.2.2.1 : ℝ≥0), (w.2.1, w.2.2.2)))
        (𝓝[{w | 0 < w.1}] ((0 : ℝ≥0), p, (⟨r, hr⟩, l)))
        (𝓝[{q | 0 < q.1}] ((0 : ℝ≥0), (p, l))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous _).tendsto' _ _
        (by simp)).mono_left inf_le_left, eventually_nhdsWithin_of_forall fun w hw => ?_⟩
      exact mul_pos hw (show (0 : ℝ≥0) < _ from w.2.2.1.2)
    have hr' : Tendsto (fun w : ℝ≥0 × P × (Ioi (0 : ℝ≥0) × Y) => (w.2.2.1 : ℝ≥0))
        (𝓝[{w | 0 < w.1}] ((0 : ℝ≥0), p, (⟨r, hr⟩, l))) (𝓝 r) :=
      ((continuous_subtype_val.comp continuous_snd.snd.fst).tendsto' _ _ rfl).mono_left inf_le_left
    refine ((continuous_scaleValue.tendsto _).comp
      (hr'.prodMk_nhds ((hunit l).comp hw))).congr fun w => ?_
    exact (scaled_mk w.2.2.1.2 w.2.1 w.2.2.2).symm

/-- Convergence at radius one gives continuity at the cone-locus. -/
theorem continuousAt_of_unit (hV : V ∈ 𝓝 p) (hap : ∀ p' ∈ V, g (p', OpenCone.apex) =
      (A p', OpenCone.apex))
    (hunit : ∀ l, Tendsto (fun q : ℝ≥0 × (P × Y) => scaled A g (q.1, (q.2.1, OpenCone.mk 1 q.2.2)))
      (𝓝[{q | 0 < q.1}] ((0 : ℝ≥0), (p, l))) (𝓝 (D (p, OpenCone.mk 1 l)))) :
    ContinuousAt g (p, OpenCone.apex) := by
  choose K hK hKD using fun l => exists_compact_mem_nhds (D (p, OpenCone.mk 1 l))
  have hloc : ∀ l : Y, ∃ N : Set Y, N ∈ 𝓝 l ∧ ∀ᶠ q : ℝ≥0 × P in 𝓝 ((0 : ℝ≥0), p),
      0 < q.1 → ∀ y ∈ N, scaled A g (q.1, (q.2, OpenCone.mk 1 y)) ∈ K l := fun l => by
    obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.1
      (eventually_nhdsWithin_iff.1 ((hunit l).eventually (hKD l)))
    obtain ⟨W₁, hW₁, N, hN, hWN⟩ := mem_nhds_prod_iff.1 hW
    exact ⟨N, hN, mem_of_superset (prod_mem_nhds hU hW₁) fun q hq h0 y hy =>
      hUW (a := (q.1, (q.2, y))) ⟨hq.1, hWN ⟨hq.2, hy⟩⟩ h0⟩
  choose N hN hNK using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover N fun l _ => hN l
  rw [ContinuousAt, hap p (mem_of_mem_nhds hV)]
  intro O hO
  have hKO : ∀ᶠ q : ℝ≥0 × P in 𝓝 ((0 : ℝ≥0), p), ∀ v ∈ ⋃ l ∈ t, K l,
      (A q.2 + (scaleValue q.1 v).1, (scaleValue q.1 v).2) ∈ O := by
    refine (t.isCompact_biUnion fun l _ => hK l).eventually_forall_of_forall_eventually
      fun v _ => ?_
    have hc : Continuous fun q : (ℝ≥0 × P) × (F × OpenCone Z) =>
        (A q.1.2 + (scaleValue q.1.1 q.2).1, (scaleValue q.1.1 q.2).2) := by
      have h := (continuous_scaleValue (F := F) (Z := Z)).comp
        (continuous_fst.fst.prodMk continuous_snd :
          Continuous fun q : (ℝ≥0 × P) × (F × OpenCone Z) => (q.1.1, q.2))
      exact ((A.continuous.comp continuous_fst.snd).add h.fst).prodMk h.snd
    refine (hc.tendsto' _ _ ?_).eventually hO
    simp [scaleValue]
  have hq : Tendsto (fun x : P × OpenCone Y => (OpenCone.radius x.2, x.1))
      (𝓝 (p, OpenCone.apex)) (𝓝 ((0 : ℝ≥0), p)) :=
    ((OpenCone.continuous_radius.comp continuous_snd).prodMk continuous_fst).tendsto' _ _ (by simp)
  show ∀ᶠ x in 𝓝 (p, OpenCone.apex), g x ∈ O
  filter_upwards [hq.eventually hKO, hq.eventually ((eventually_all_finset t).2 fun l _ => hNK l),
    (continuous_fst.tendsto (p, (OpenCone.apex : OpenCone Y))).eventually hV,
    (continuous_fst.tendsto' (p, (OpenCone.apex : OpenCone Y)) p rfl).eventually
      ((A.continuous.prodMk continuous_const).tendsto' p (A p, (OpenCone.apex : OpenCone Z))
        rfl |>.eventually hO)] with x hx hx' hxV hxO
  obtain ⟨p', c⟩ := x
  rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨r, l, hr, rfl⟩
  · rw [hap p' hxV]
    exact hxO
  · obtain ⟨l₀, hl₀, hl⟩ := mem_iUnion₂.1 (ht.2 (mem_univ l))
    convert hx _ (mem_iUnion₂.2 ⟨l₀, hl₀, hx' l₀ hl₀ hr l hl⟩) using 1
    simp [scaled, scaleValue, smul_inv_smul₀ (NNReal.coe_pos.2 hr).ne', OpenCone.scale_scale,
      mul_inv_cancel₀ hr.ne']

/-- A map with a scaled limit which is conically smooth off the cone-locus is conically smooth. -/
theorem smoothOn_of_hasScaledLimit {S S' : StratifiedSpace.{0}}
    {a : ConicallySmoothStructure S} {b : ConicallySmoothStructure S'} [CompactSpace S.carrier]
    {U : Set (P × OpenCone S.carrier)} {g D : P × OpenCone S.carrier → F × OpenCone S'.carrier}
    (hU : IsOpen U) (hg : ContinuousOn g U) (hD : HasScaledLimit A U g D)
    (hoff : conicallySmoothLevel.SmoothOn a b P F {x ∈ U | x.2 ≠ OpenCone.apex} g) :
    conicallySmoothLevel.SmoothOn a b P F U g := by
  rw [ConicalLevel.SmoothOn.eq_1] at hoff ⊢
  refine ⟨hg, fun p _ _ => ⟨univ, isOpen_univ, mem_univ _, fun k => ?_⟩, fun ψ hψ => ?_,
    fun χ hχ h hh => ?_⟩
  · rw [inter_univ]
    exact hD.along hU hg k
  · have hset : ψ.coneChart P ⁻¹' {x ∈ U | x.2 ≠ OpenCone.apex} = ψ.coneChart P ⁻¹' U :=
      Set.ext fun x => and_iff_left (ψ.snd_coneChart_ne_apex x)
    exact hset ▸ hoff.2.2.1 ψ hψ
  · have hset : {x ∈ U | x.2 ≠ OpenCone.apex} ∩ g ⁻¹' range (χ.coneChart F) =
        U ∩ g ⁻¹' range (χ.coneChart F) := by
      refine Set.ext fun x => ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, fun h0 => ?_⟩, hx.2⟩⟩
      obtain ⟨p, c⟩ := x
      obtain rfl : c = OpenCone.apex := h0
      refine χ.apex_notMem_range_coneChart (A p) ?_
      rw [← hD.apex p hx.1]
      exact hx.2
    exact hset ▸ hoff.2.2.2 χ hχ h (hset.symm ▸ hh)

end Topology.Conical
