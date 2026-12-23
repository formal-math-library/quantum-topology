/-
The disc of a meridian chart as a surface with a known rim.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCutGlue
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CutHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.HandleWall
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible

/-!
# The meridian disc of a cut with its rim

The disc of a handle cut, read in the side as a manifold with boundary, is a smooth two-sided disc
whose rim is the circle of the chart, and cutting along it gives the cut side.

## Main results

* `NormalSurfaces.Haken.Hierarchy.exists_discFrame`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace NormalSurfaces.Haken.Hierarchy

open Canon Canon.Chartwise

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h h₁ : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}

omit [T2Space N] in
/-- The height of the band has no critical point on the disc, along the boundary neither: the
curves along the height stay in the side. -/
private theorem exists_vector_height (he : IsMeridianChart h e) (hτ : 0 < τ)
    [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}] [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}]
    (hinv : ∀ r : N → {x // 0 ≤ h x}, (∀ x : {x // 0 ≤ h x}, r x = x) →
      ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ h x})
    (hP : closedBall (0 : ℂ) 1 ×ˢ Ioo (-τ) τ ⊆ e.source) {U : Set {x // 0 ≤ h x}} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun x : {x // 0 ≤ h x} => (e.symm x.1).2) U)
    {x : {x // 0 ≤ h x}} (hxU : x ∈ U) {v : ℂ} (hv1 : v ∈ closedBall (0 : ℂ) 1)
    (hv : e (v, (0 : ℝ)) = x.1) :
    ∃ w : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary {x // 0 ≤ h x} → w 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun x : {x // 0 ≤ h x} => (e.symm x.1).2) x w ≠ (0 : ℝ) := by
  classical
  let r : N → {x // 0 ≤ h x} := fun y => if hy : 0 ≤ h y then ⟨y, hy⟩ else x
  have hr : ∀ x : {x // 0 ≤ h x}, r x = x := fun x => dif_pos x.2
  let J : Set ℝ := Ioo (-τ) τ
  have hJ : ∀ t ∈ J, (v, t) ∈ closedBall (0 : ℂ) 1 ×ˢ Ioo (-τ) τ := fun t ht => ⟨hv1, ht⟩
  let u : ℝ → {x // 0 ≤ h x} := fun t => r (e (v, t))
  have hu0 : u 0 = x := (congrArg r hv).trans (hr x)
  have hJ0 : J ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_neg_of_pos hτ) hτ
  have hu : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ u 0 :=
    ((hinv r hr).comp (he.contMDiffOn.comp
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun t ht => hP (hJ t ht))
        fun t ht => (he.nonneg_iff (hP (hJ t ht))).2
          (mem_closedBall_zero_iff.1 hv1)).contMDiffAt hJ0
  refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) u 0 (1 : ℝ), fun hb => ?_, ?_⟩
  · have hmd := hu.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hd : HasDerivAt (fun t => extChartAt (𝓡∂ 3) (u 0) (u t))
        (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ) (𝓡∂ 3) u 0 (1 : ℝ)) 0 := by
      have h1 := hmd.hasMFDerivAt.2
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id] at h1
      exact HasFDerivAt.hasDerivAt (f' := (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ) (𝓡∂ 3) u 0)) (h1.hasFDerivAt univ_mem)
    have h0 : (extChartAt (𝓡∂ 3) (u 0) (u 0)) 0 = 0 := by
      have hb' : (𝓡∂ 3).IsBoundaryPoint (u 0) := hu0.symm ▸ hb
      rw [ModelWithCorners.isBoundaryPoint_iff,
        frontier_range_modelWithCornersEuclideanHalfSpace] at hb'
      exact hb'.symm
    -- the curve stays over the closed half-space, so it leaves along the boundary
    refine (IsMinOn.isLocalMin (s := univ) (fun t _ => ?_) univ_mem).hasDerivAt_eq_zero
      ((EuclideanSpace.proj (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hd)
    show extChartAt (𝓡∂ 3) (u 0) (u 0) 0 ≤ _
    rw [h0]
    exact (chartAt (EuclideanHalfSpace 3) (u 0) (u t)).2
  · set f : {x // 0 ≤ h x} → ℝ := fun x => (e.symm x.1).2
    have hfu : f ∘ u =ᶠ[𝓝 0] id := eventually_of_mem hJ0 fun t ht => by
      show (e.symm (r (e (v, t))).1).2 = t
      rw [show r (e (v, t)) = ⟨e (v, t), (he.nonneg_iff (hP (hJ t ht))).2
        (mem_closedBall_zero_iff.1 hv1)⟩ from hr ⟨_, _⟩, e.left_inv (hP (hJ t ht))]
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ u) 0
        ((mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (u 0)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) u 0)) :=
      (((hf.contMDiffAt (hU.mem_nhds (hu0.symm ▸ hxU))).mdifferentiableAt
        (by simp)).hasMFDerivAt).comp 0 ((hu.mdifferentiableAt (by simp)).hasMFDerivAt)
    have h2 := DFunLike.congr_fun
      (hasMFDerivAt_unique h1 ((hasMFDerivAt_id 0).congr_of_eventuallyEq hfu)) (1 : ℝ)
    rw [hu0] at h2
    exact fun h0 => one_ne_zero (α := ℝ) (h2.symm.trans h0)

omit [T2Space N] in
/-- The rim of the disc is the circle of the chart. -/
private theorem image_rim (he : IsMeridianChart h e) {S : Set {x // 0 ≤ h x}}
    (hP : ∀ v : closedBall (0 : ℂ) 1, ((v : ℂ), (0 : ℝ)) ∈ e.source)
    (d : closedBall (0 : ℂ) 1 ≃ₜ S) (hd : ∀ v, (d v).1.1 = e ((v : ℂ), (0 : ℝ))) :
    Subtype.val '' (S ∩ {x : {x // 0 ≤ h x} | h x = 0}) =
      (fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1 := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxb⟩, rfl⟩
    obtain ⟨v, hv⟩ := d.surjective ⟨x, hx⟩
    replace hv : e ((v : ℂ), (0 : ℝ)) = x.1 := (hd v).symm.trans (congrArg (fun y : S => y.1.1) hv)
    refine ⟨v, mem_sphere_zero_iff_norm.2 ?_, hv⟩
    rw [mem_ofPred_eq, ← hv] at hxb
    exact (he.eq_zero_iff _ (hP v)).1 hxb
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(d ⟨z, sphere_subset_closedBall hz⟩).1, ⟨(d _).2, ?_⟩, hd _⟩
    rw [mem_ofPred_eq, hd]
    exact (he.eq_zero_iff _ (hP ⟨z, sphere_subset_closedBall hz⟩)).2
      (mem_sphere_zero_iff_norm.1 hz)

omit [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The core of a frame whose slab follows the band is the side less the band. -/
private theorem nonempty_homeomorph_cutCore [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}]
    [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}] [CompactSpace {x // 0 ≤ h x}] {S : Set {x // 0 ≤ h x}}
    (d : closedBall (0 : ℂ) 1 ≃ₜ S) (D : CutFrame S) {δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ)
    (hD : ∀ s (t : Ioo (-3 : ℝ) 3), (D.slab (s, t)).1 = e (((d.symm s) : ℂ), τ * (δ * (t : ℝ)))) :
    Nonempty (D.cutCore ≃ₜ
      ↥({x | 0 ≤ h x} \ e '' (closedBall 0 1 ×ˢ Ioo (-(τ * δ)) (τ * δ)))) := by
  have hcore : ∀ x : {x // 0 ≤ h x}, x ∈ D.cutCore ↔
      x.1 ∉ e '' (closedBall 0 1 ×ˢ Ioo (-(τ * δ)) (τ * δ)) := fun x => by
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨⟨s, t⟩, ht, rfl⟩
      rw [hD s t]
      refine ⟨(((d.symm s) : ℂ), τ * (δ * (t : ℝ))), ⟨(d.symm s).2, abs_lt.1 ?_⟩, rfl⟩
      show |τ * (δ * (t : ℝ))| < τ * δ
      rw [← mul_assoc, abs_mul, abs_of_pos (mul_pos hτ hδ)]
      exact mul_lt_of_lt_one_right (mul_pos hτ hδ) ht
    · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, hzt⟩
      have ht' : |t / (τ * δ)| < 1 := by
        rw [abs_div, abs_of_pos (mul_pos hτ hδ), div_lt_one (mul_pos hτ hδ)]
        exact abs_lt.2 ht
      let t' : Ioo (-3 : ℝ) 3 := ⟨t / (τ * δ), abs_lt.1 (ht'.trans (by norm_num))⟩
      refine ⟨(d ⟨z, hz⟩, t'), ht', ?_⟩
      refine Subtype.ext ((hD _ t').trans ?_)
      show e (((d.symm (d ⟨z, hz⟩)) : ℂ), τ * (δ * (t / (τ * δ)))) = x.1
      rw [d.symm_apply_apply, ← mul_assoc, mul_div_cancel₀ _ (mul_pos hτ hδ).ne']
      exact hzt
  let c : D.cutCore ≃ₜ
      ↥({x | 0 ≤ h x} \ e '' (closedBall 0 1 ×ˢ Ioo (-(τ * δ)) (τ * δ))) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, (hcore x.1).1 x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, (hcore _).2 x.2.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      continuous_toFun := ((continuous_subtype_val (p := fun y : N => 0 ≤ h y)).comp
        (continuous_subtype_val (p := (· ∈ D.cutCore)))).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact ⟨c⟩

/-- A product chart of the band about the disc gives a frame of the disc that follows it. -/
private theorem exists_frame_of_chart (he : IsMeridianChart h e) (hτ : 0 < τ)
    [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}] [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}]
    [CompactSpace {x // 0 ≤ h x}]
    (hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x : {x // 0 ≤ h x} | h x = 0})
    (hP : closedBall (0 : ℂ) 1 ×ˢ Ioo (-τ) τ ⊆ e.source) {U : Set {x // 0 ≤ h x}} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun x : {x // 0 ≤ h x} => (e.symm x.1).2) U)
    {S : Set {x // 0 ≤ h x}} (hScl : IsClosed S)
    (hSdef : S = {x | x ∈ U ∧ (e.symm x.1).2 = 0})
    (hreg : ∀ x ∈ S, ∃ v : EuclideanSpace ℝ (Fin 3),
      (x ∈ (𝓡∂ 3).boundary {x // 0 ≤ h x} → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun x : {x // 0 ≤ h x} => (e.symm x.1).2) x v ≠ (0 : ℝ))
    (Φ : (closedBall (0 : ℂ) 1 ×ˢ Ioo (-τ) τ : Set (ℂ × ℝ)) ≃ₜ U)
    (hΦ : ∀ p, (Φ p).1.1 = e p.1) (d : closedBall (0 : ℂ) 1 ≃ₜ S)
    (hd : ∀ v, (d v).1 = (Φ ⟨((v : ℂ), 0), v.2, neg_neg_of_pos hτ, hτ⟩).1) :
    ∃ (D : CutFrame S) (δ : ℝ), 0 < δ ∧ δ ≤ 1 / 3 ∧ ∀ s (t : Ioo (-3 : ℝ) 3),
      δ * (t : ℝ) ∈ Ioo (-1 : ℝ) 1 →
        (D.slab (s, t)).1 = e (((d.symm s) : ℂ), τ * (δ * (t : ℝ))) := by
  classical
  let M := {x // 0 ≤ h x}
  let P : Set (ℂ × ℝ) := closedBall 0 1 ×ˢ Ioo (-τ) τ
  let dpt : closedBall (0 : ℂ) 1 → P := fun v =>
    ⟨((v : ℂ), 0), v.2, neg_neg_of_pos hτ, hτ⟩
  have hΦsymm : ∀ x : U, (Φ.symm x : ℂ × ℝ) = e.symm x.1.1 := fun x => by
    obtain ⟨p, rfl⟩ := Φ.surjective x
    rw [Φ.symm_apply_apply, hΦ, e.left_inv (hP p.2)]
  have hcoord : ∀ x ∈ U, e.symm x.1 ∈ P := fun x hx => hΦsymm ⟨x, hx⟩ ▸ (Φ.symm ⟨x, hx⟩).2
  let k : S × Ioo (-1 : ℝ) 1 → M := fun q => (Φ ⟨(((d.symm q.1) : ℂ), τ * q.2), (d.symm q.1).2,
    by nlinarith [q.2.2.1], by nlinarith [q.2.2.2]⟩).1
  have hksymm : ∀ q, e.symm (k q).1 = (((d.symm q.1) : ℂ), τ * (q.2 : ℝ)) := fun q =>
    (hΦsymm _).symm.trans (congrArg Subtype.val (Φ.symm_apply_apply _))
  have hk0 : ∀ s : S, k (s, ⟨0, by norm_num⟩) = s := fun s => by
    refine Eq.trans ?_ ((hd _).symm.trans (congrArg Subtype.val (d.apply_symm_apply s)))
    exact congrArg (fun p : P => (Φ p).1) (Subtype.ext (Prod.ext rfl (mul_zero τ)))
  let κ : S × Ioo (-1 : ℝ) 1 ≃ₜ P :=
    { toFun := fun q => ⟨(((d.symm q.1) : ℂ), τ * q.2), (d.symm q.1).2,
        by nlinarith [q.2.2.1], by nlinarith [q.2.2.2]⟩
      invFun := fun p => (d ⟨p.1.1, p.2.1⟩, ⟨p.1.2 / τ, by
        rw [lt_div_iff₀ hτ]; linarith [p.2.2.1], by rw [div_lt_one hτ]; exact p.2.2.2⟩)
      left_inv := fun q => Prod.ext (d.apply_symm_apply _)
        (Subtype.ext (mul_div_cancel_left₀ _ hτ.ne'))
      right_inv := fun p => Subtype.ext (Prod.ext
        (congrArg Subtype.val (d.symm_apply_apply ⟨p.1.1, p.2.1⟩))
        (mul_div_cancel₀ _ hτ.ne'))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hk : IsOpenEmbedding k :=
    hU.isOpenEmbedding_subtypeVal.comp (κ.trans Φ).isOpenEmbedding
  let ρ : M → M := fun x =>
    if hx : x ∈ U then (d ⟨(e.symm x.1).1, (hcoord x hx).1⟩).1 else x
  have hρ : ∀ x : U, ρ x.1 = (d ⟨(e.symm x.1.1).1, (hcoord x.1 x.2).1⟩).1 := fun x => dif_pos x.2
  have hrc : ContinuousOn ρ U := continuousOn_iff_continuous_domRestrict.2 <|
    Continuous.congr (continuous_subtype_val.comp (d.continuous.comp
      (((continuous_fst.comp (continuous_subtype_val.comp Φ.symm.continuous)).subtype_mk
        fun x => (Φ.symm x).2.1)))) fun x => ((hρ x).trans (congrArg (fun v => (d v).1)
          (Subtype.ext (congrArg Prod.fst (hΦsymm x).symm)))).symm
  obtain ⟨D, δ, hδ, hδ3, hD⟩ := exists_cutFrame_of_product hScl hU hf hSdef hreg hτ hk
    (range_subset_iff.2 fun q => (Φ _).2)
    (r := ρ)
    (hrc.mono (range_subset_iff.2 fun q => (Φ _).2))
    (fun s t => by
      refine ⟨?_, congrArg Prod.snd (hksymm (s, t))⟩
      refine (hρ ⟨k (s, t), (Φ _).2⟩).trans ?_
      refine Eq.trans ?_ (congrArg Subtype.val (d.apply_symm_apply s))
      have hv : (⟨(e.symm (k (s, t)).1).1, (hcoord _ (Φ _).2).1⟩ : closedBall (0 : ℂ) 1) =
          d.symm s := Subtype.ext ((congrArg Prod.fst (hksymm (s, t))).trans rfl :)
      exact congrArg (fun v => (d v).1) hv)
    hk0 fun s t => by
      have hs := d.apply_symm_apply s
      rw [← manifoldBoundary_eq_boundary, hbd]
      show h (k (s, t)).1 = 0 ↔ h s.1.1 = 0
      rw [show s.1.1 = e (((d.symm s) : ℂ), (0 : ℝ)) from
          (congrArg (fun y : S => y.1.1) hs.symm).trans
          ((congrArg Subtype.val (hd _)).trans (hΦ _)),
        show (k (s, t)).1 = e (κ (s, t)).1 from hΦ _]
      exact ((he.eq_zero_iff _ (hP (κ (s, t)).2)).trans
        (he.eq_zero_iff _ (hP (dpt (d.symm s)).2)).symm)
  exact ⟨D, δ, hδ, hδ3, fun s t ht => by rw [hD s t ht]; exact hΦ _⟩

/-- The disc of a handle cut is a connected injective surface, the disc of the chart with rim the
circle of the chart, and its core is homeomorphic to the cut side. -/
theorem exists_discFrame (hc : IsHandleCut h e τ h₁) (he : IsMeridianChart h e)
    (hh : IsCompactSide h) [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}]
    [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}]
    (hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ h x} → N))
    (hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x : {x // 0 ≤ h x} | h x = 0})
    (hinv : ∀ r : N → {x // 0 ≤ h x}, (∀ x : {x // 0 ≤ h x}, r x = x) →
      ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ h x}) :
    ∃ (S : Set {x // 0 ≤ h x}) (D : CutFrame S), IsSmoothTwoSidedSurface S ∧ IsPi1Injective S ∧
      IsConnected S ∧ (S ∩ manifoldBoundary 3 {x // 0 ≤ h x}).Nonempty ∧
      Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) ∧
      Subtype.val '' (S ∩ manifoldBoundary 3 {x // 0 ≤ h x}) =
        (fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1 ∧
      Subtype.val '' S = (fun z : ℂ => e (z, (0 : ℝ))) '' closedBall 0 1 ∧
      Nonempty (D.cutCore ≃ₜ {x // 0 ≤ h₁ x}) := by
  classical
  let M := {x // 0 ≤ h x}
  have hτ := hc.pos
  have : CompactSpace M := isCompact_iff_compactSpace.1 hh.isCompact
  have hX : IsClosed {x | 0 ≤ h x} := isClosed_le continuous_const hh.contMDiff.continuous
  have hsrc : closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ ⊆ e.source := fun p hp => hc.slab_subset
    ⟨mem_closedBall_zero_iff.2 ((mem_closedBall_zero_iff.1 hp.1).trans (by linarith)), hp.2⟩
  have hc0 : (0 : ℝ) ≤ h (e ((0 : ℂ), (0 : ℝ))) :=
    (he.nonneg_iff (he.disc_subset ⟨mem_closedBall_self zero_le_one, mem_singleton _⟩)).2 (by simp)
  obtain ⟨σ, hτσ, hσ, -⟩ := hc.exists_band he hX ⟨univ, isOpen_univ, univ_inter _⟩ hc0
  let P : Set (ℂ × ℝ) := closedBall 0 1 ×ˢ Ioo (-τ) τ
  have hP : P ⊆ e.source := fun p hp => hsrc ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
  let U : Set M := Subtype.val ⁻¹' (e '' P)
  have hU : IsOpen U := he.isOpen_preimage_band hσ subset_rfl hτσ.le
  let f : M → ℝ := fun x => (e.symm x.1).2
  have hcoord : ∀ x ∈ U, e.symm x.1 ∈ P ∧ e (e.symm x.1) = x.1 := fun x ⟨p, hp, hpx⟩ => by
    rw [← hpx, e.left_inv (hP hp)]
    exact ⟨hp, rfl⟩
  -- the product chart of the band
  let Φ : P ≃ₜ U :=
    { toFun := fun p => ⟨⟨e p.1, (he.nonneg_iff (hP p.2)).2 (mem_closedBall_zero_iff.1 p.2.1)⟩,
        p.1, p.2, rfl⟩
      invFun := fun x => ⟨e.symm x.1.1, (hcoord x.1 x.2).1⟩
      left_inv := fun p => Subtype.ext (e.left_inv (hP p.2))
      right_inv := fun x => Subtype.ext (Subtype.ext (hcoord x.1 x.2).2)
      continuous_toFun := ((e.continuousOn.comp_continuous continuous_subtype_val
        fun p => hP p.2).subtype_mk _).subtype_mk _
      continuous_invFun := (e.continuousOn_symm.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun x => by
          obtain ⟨p, hp, hpx⟩ := x.2
          show x.1.1 ∈ e.target
          rw [← hpx]
          exact e.map_source (hP hp)).subtype_mk _ }
  have hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f U :=
    (contDiff_snd.contMDiff.comp_contMDiffOn he.contMDiffOn_symm).comp hval.contMDiffOn
      fun x ⟨p, hp, hpx⟩ => show x.1 ∈ e.target from hpx ▸ e.map_source (hP hp)
  set S : Set M := {x ∈ U | f x = 0} with hSdef
  let dpt : closedBall (0 : ℂ) 1 → P := fun v =>
    ⟨((v : ℂ), 0), v.2, neg_neg_of_pos hτ, hτ⟩
  let d : closedBall (0 : ℂ) 1 ≃ₜ S :=
    { toFun := fun v => ⟨Φ (dpt v), (Φ (dpt v)).2,
        congrArg Prod.snd (congrArg Subtype.val (Φ.symm_apply_apply (dpt v)))⟩
      invFun := fun x => ⟨(e.symm x.1.1).1, (hcoord x.1 x.2.1).1.1⟩
      left_inv := fun v => Subtype.ext
        (congrArg Prod.fst (congrArg Subtype.val (Φ.symm_apply_apply (dpt v))))
      right_inv := fun x => Subtype.ext (Subtype.ext (by
        show e ((e.symm x.1.1).1, (0 : ℝ)) = x.1.1
        exact (congrArg e (Prod.ext (x := ((e.symm x.1.1).1, (0 : ℝ))) (y := e.symm x.1.1) rfl
          x.2.2.symm)).trans (hcoord x.1 x.2.1).2))
      continuous_toFun := (continuous_subtype_val.comp (Φ.continuous.comp
        (Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _))).subtype_mk _
      continuous_invFun := (continuous_fst.comp (e.continuousOn_symm.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun x => by
          obtain ⟨p, hp, hpx⟩ := x.2.1
          show x.1.1 ∈ e.target
          rw [← hpx]
          exact e.map_source (hP hp))).subtype_mk _ }
  have : CompactSpace S := d.compactSpace
  have hScl : IsClosed S := (isCompact_iff_compactSpace.2 this).isClosed
  -- the height has no critical point on the disc
  have hreg : ∀ x ∈ S, ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ) := fun x hx => by
    obtain ⟨v, hv⟩ := d.surjective ⟨x, hx⟩
    exact exists_vector_height he hτ hinv hP hU hf hx.1 v.2 (congrArg (fun y : S => y.1.1) hv)
  have hS : IsSmoothTwoSidedSurface S := ⟨hScl, U, f, hU, hf, rfl, hreg⟩
  obtain ⟨D, δ, hδ, hδ3, hD⟩ := exists_frame_of_chart he hτ hbd hP hU hf hScl hSdef hreg Φ
    (fun p => rfl) d fun v => rfl
  have hrim : Subtype.val '' (S ∩ manifoldBoundary 3 M) =
      (fun z : ℂ => e (z, (0 : ℝ))) '' sphere 0 1 := by
    rw [hbd]
    exact image_rim he (fun v => hP (dpt v).2) d fun v => rfl
  have himage : Subtype.val '' S = (fun z : ℂ => e (z, (0 : ℝ))) '' closedBall 0 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨v, hv⟩ := d.surjective ⟨x, hx⟩
      exact ⟨v, v.2, congrArg (fun y : S => y.1.1) hv⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(d ⟨z, hz⟩).1, (d _).2, rfl⟩
  have : ConnectedSpace (closedBall (0 : ℂ) 1) := isConnected_iff_connectedSpace.1
    ⟨nonempty_closedBall.2 zero_le_one, (convex_closedBall (0 : ℂ) 1).isPreconnected⟩
  refine ⟨S, D, hS, fun x => ?_, isConnected_iff_connectedSpace.2
    (d.surjective.connectedSpace d.continuous), ?_, ⟨d.symm⟩, hrim, himage, ?_⟩
  · have := (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    have := d.symm.toHomotopyEquiv.simplyConnectedSpace
    exact injective_of_subsingleton _
  · refine (image_nonempty (f := (Subtype.val : M → N))).1 ?_
    rw [hrim]
    exact (NormedSpace.sphere_nonempty.2 zero_le_one).image _
  · obtain ⟨g⟩ := hc.nonempty_homeomorph_diff he hX subset_rfl
      ⟨univ, isOpen_univ, univ_inter _⟩ hc0 (mul_pos hτ hδ)
      (mul_le_of_le_one_right hτ.le (by linarith))
    have hin : ∀ t : Ioo (-3 : ℝ) 3, δ * (t : ℝ) ∈ Ioo (-1 : ℝ) 1 := fun t => by
      constructor <;> nlinarith [t.2.1, t.2.2]
    obtain ⟨c⟩ := nonempty_homeomorph_cutCore d D hτ hδ fun s t => hD s t (hin t)
    exact ⟨(c.trans g).trans (Homeomorph.setCongr
      (inter_eq_left.2 fun x hx => hc.nonneg_of_nonneg he hx))⟩

end NormalSurfaces.Haken.Hierarchy

end
