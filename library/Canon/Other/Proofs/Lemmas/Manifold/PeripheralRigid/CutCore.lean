import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SurfaceStep
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.Base

/-!
# The core of a cut

The core of a side manifold cut along a surface is what is left off the open unit slab. It is
closed; as a subset of the ambient manifold its interior is what lies off the edge of the side and
off the two copies of the surface, so a homeomorphism of the core onto a compact side carries
exactly these onto the edge. When the surface is π₁-injective and each component meets the edge
or has an infinite fundamental group, paths in the core that are homotopic in the manifold are
homotopic in the core.

## Main results

* `Canon.CutFrame.apply_eq_zero_iff_of_homeomorph_cutCore`
* `Canon.CutFrame.injective_map_cutCore`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)

namespace Canon.CutFrame

section

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}
  (D : CutFrame S)

/-- The open slabs about the surface are open. -/
theorem isOpen_slab_image_lt (b : ℝ) : IsOpen (D.slab '' {p | |(p.2 : ℝ)| < b}) :=
  D.isOpenEmbedding.isOpenMap _
    (isOpen_lt (continuous_subtype_val.comp continuous_snd).abs continuous_const)

/-- The closed slabs about a compact surface are closed. -/
theorem isClosed_slab_image_le [T2Space M] [CompactSpace M] (hS : IsClosed S) {b : ℝ}
    (hb : b < 3) : IsClosed (D.slab '' {p | |(p.2 : ℝ)| ≤ b}) := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  let j : S × Icc (-b) b → S × Ioo (-3 : ℝ) 3 := fun z =>
    (z.1, ⟨z.2, by constructor <;> linarith [z.2.2.1, z.2.2.2]⟩)
  have hj : Continuous j := continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have : {p : S × Ioo (-3 : ℝ) 3 | |(p.2 : ℝ)| ≤ b} = range j := by
    ext p
    exact ⟨fun hp => ⟨(p.1, ⟨p.2, abs_le.1 hp⟩), rfl⟩,
      fun ⟨z, hz⟩ => hz ▸ abs_le.2 z.2.2⟩
  rw [this]
  exact ((isCompact_range hj).image D.isOpenEmbedding.continuous).isClosed

/-- The core is closed. -/
theorem isClosed_cutCore : IsClosed D.cutCore :=
  (D.isOpen_slab_image_lt 1).isClosed_compl

/-- Inside the core lies what is off the closed unit slab. -/
theorem interior_cutCore [T2Space M] [CompactSpace M] (hS : IsClosed S) :
    interior D.cutCore = D.cutCore \ D.slab '' {p | |(p.2 : ℝ)| = 1} := by
  refine Subset.antisymm (fun x hx => ⟨interior_subset hx, ?_⟩) fun x hx => ?_
  · rintro ⟨p, hp : |(p.2 : ℝ)| = 1, rfl⟩
    -- the points a little below lie in the open slab
    let r : unitInterval → S × Ioo (-3 : ℝ) 3 := fun t =>
      (p.1, ⟨(1 - (t : ℝ)) * p.2, by
        have h : |(1 - (t : ℝ)) * p.2| ≤ 1 := by
          rw [abs_mul, hp, mul_one, abs_of_nonneg (by linarith [t.2.2])]
          linarith [t.2.1]
        constructor <;> linarith [(abs_le.1 h).1, (abs_le.1 h).2]⟩)
    have hr : Continuous r := continuous_const.prodMk ((by fun_prop :
      Continuous fun t : unitInterval => (1 - (t : ℝ)) * p.2).subtype_mk _)
    have h0 : r 0 = p := Prod.ext rfl (Subtype.ext (by simp [r]))
    have ht := (D.isOpenEmbedding.continuous.comp hr).tendsto 0
    rw [comp_apply, h0] at ht
    have hev := (ht.eventually (isOpen_interior.mem_nhds hx)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))
    have : (𝓝[>] (0 : unitInterval)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
    obtain ⟨t, htx, htpos : 0 < t⟩ := (hev.and self_mem_nhdsWithin).exists
    refine interior_subset htx ⟨r t, ?_, rfl⟩
    show |(1 - (t : ℝ)) * p.2| < 1
    rw [abs_mul, hp, mul_one, abs_of_nonneg (by linarith [t.2.2])]
    linarith [show (0 : ℝ) < t from htpos]
  · refine mem_interior.2 ⟨(D.slab '' {p | |(p.2 : ℝ)| ≤ 1})ᶜ,
      compl_subset_compl.2 (image_mono fun p hp => (show |(p.2 : ℝ)| < 1 from hp).le),
      (D.isClosed_slab_image_le hS (by norm_num)).isOpen_compl, ?_⟩
    rintro ⟨p, hp : |(p.2 : ℝ)| ≤ 1, rfl⟩
    rcases hp.lt_or_eq with h | h
    · exact hx.1 ⟨p, h, rfl⟩
    · exact hx.2 ⟨p, h, rfl⟩

variable [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Classes of paths in the core inject into those of the manifold when the surface is
π₁-injective and each of its components meets the edge or has an infinite fundamental group. -/
theorem injective_map_cutCore (hS : IsSmoothTwoSidedSurface S) (hinj : IsPi1Injective S)
    (hbd : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 M).Nonempty ∨
      ∀ y : connectedComponentIn S x, Infinite (FundamentalGroup (connectedComponentIn S x) y))
    (x y : D.cutCore) :
    Injective fun p : Quotient x y =>
      p.map (⟨Subtype.val, continuous_subtype_val⟩ : C(D.cutCore, M)) := by
  intro p q hpq
  induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
  -- the loop `p q⁻¹` is null in the manifold, hence pushed into the cut side
  let δ : Path x x := p.trans q.symm
  have hδ : (δ.map continuous_subtype_val).Homotopic (Path.refl (x : M)) := by
    rw [Path.map_trans, ← Path.map_symm, ← Path.Homotopic.Quotient.eq,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      show Path.Homotopic.Quotient.mk (p.map continuous_subtype_val) =
          Path.Homotopic.Quotient.mk (q.map continuous_subtype_val) from hpq,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.mk_refl]
  obtain ⟨Φ, hΦ⟩ := D.exists_homeomorph_core hS.1
  let Q := {z | 1 / 2 ≤ D.cutFunction z}
  let C := connectedComponentIn Q (Φ x : M)
  have hmem : ∀ t, (Φ (δ t) : M) ∈ C := fun t =>
    (isPreconnected_range (continuous_subtype_val.comp
      (Φ.continuous.comp δ.continuous))).subset_connectedComponentIn
      ⟨0, congrArg (fun z => (Φ z : M)) δ.source⟩ (range_subset_iff.2 fun s => (Φ _).2)
      (mem_range_self t)
  let a : C := ⟨Φ x, mem_connectedComponentIn (Φ x).2⟩
  let γ : Path a a :=
    { toFun := fun t => ⟨Φ (δ t), hmem t⟩
      source' := Subtype.ext (show (Φ (δ 0) : M) = Φ x by rw [δ.source])
      target' := Subtype.ext (show (Φ (δ 1) : M) = Φ x by rw [δ.target]) }
  have hγ : (γ.map continuous_subtype_val).Homotopic (Path.refl (a : M)) := by
    convert (hδ.map ⟨D.cutPush, D.continuous_cutPush hS.1⟩).pathCast (hΦ x) (hΦ x) using 1
    · exact Path.ext (funext fun t => hΦ (δ t))
    · exact Path.ext (funext fun t => hΦ x)
  have hd := D.homotopic_refl_of_component hS hinj hbd a γ hγ
  -- and back
  let back : C(C, D.cutCore) :=
    ⟨fun z => Φ.symm ⟨z, connectedComponentIn_subset _ _ z.2⟩, by fun_prop⟩
  have ha : back a = x := Φ.symm_apply_apply x
  have h := (hd.map back).pathCast ha.symm ha.symm
  have hxx : Path.Homotopic.Quotient.mk δ = Path.Homotopic.Quotient.refl x := by
    rw [← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq]
    convert h using 1
    · exact Path.ext (funext fun t => (Φ.symm_apply_apply (δ t)).symm)
    · exact Path.ext (funext fun t => ha.symm)
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hxx
  calc Path.Homotopic.Quotient.mk p
      = ((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk q).symm).trans
          (Path.Homotopic.Quotient.mk q) := by simp
    _ = Path.Homotopic.Quotient.mk q := by rw [hxx, Path.Homotopic.Quotient.refl_trans]

end

section

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N]
  {h : N → ℝ}
  [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}] {S : Set {x // 0 ≤ h x}}
  (D : CutFrame S)

/-- As a subset of the ambient manifold, the core has as its interior what lies off the edge
and off the two copies of the surface. -/
theorem mem_interior_image_cutCore_iff (hh : Chartwise.IsCompactSide h)
    (hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x : {x // 0 ≤ h x} | h x = 0})
    (hS : IsClosed S) {x : {x // 0 ≤ h x}} (hx : x ∈ D.cutCore) :
    x.1 ∈ interior (Subtype.val '' D.cutCore) ↔
      x ∉ manifoldBoundary 3 {x // 0 ≤ h x} ∧ x ∉ D.slab '' {p | |(p.2 : ℝ)| = 1} := by
  have : CompactSpace {x // 0 ≤ h x} := isCompact_iff_compactSpace.1 hh.isCompact
  rw [hbd]
  constructor
  · intro hi
    have hpos : x.1 ∈ interior {y | 0 ≤ h y} :=
      interior_mono (image_subset_iff.2 fun y _ => y.2) hi
    rw [hh.interior_eq] at hpos
    have hin := preimage_interior_subset_interior_preimage (continuous_subtype_val) hi
    rw [preimage_image_eq _ Subtype.val_injective, D.interior_cutCore hS] at hin
    exact ⟨(ne_of_gt (show 0 < h x.1 from hpos)), hin.2⟩
  · rintro ⟨hne, hs⟩
    obtain ⟨U, hU, hUo, hxU⟩ :=
      mem_interior.1 ((D.interior_cutCore hS).ge ⟨hx, hs⟩)
    obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.1 hUo
    refine mem_interior.2 ⟨V ∩ {y | 0 < h y}, fun y hy => ⟨⟨y, le_of_lt hy.2⟩, hU hy.1, rfl⟩,
      hVo.inter hh.isOpen_pos, hxU, lt_of_le_of_ne x.2 (Ne.symm hne)⟩

/-- A homeomorphism of the core onto a compact side carries exactly the edge and the copies of
the surface onto the edge. -/
theorem apply_eq_zero_iff_of_homeomorph_cutCore (hh : Chartwise.IsCompactSide h)
    (hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x : {x // 0 ≤ h x} | h x = 0})
    (hS : IsClosed S) {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    {k : L → ℝ} (hk : Chartwise.IsCompactSide k)
    (e : D.cutCore ≃ₜ {x // 0 ≤ k x}) (x : D.cutCore) :
    k (e x).1 = 0 ↔ (x : {x // 0 ≤ h x}) ∈ manifoldBoundary 3 {x // 0 ≤ h x} ∨
      (x : {x // 0 ≤ h x}) ∈ D.slab '' {p | |(p.2 : ℝ)| = 1} := by
  let j := (IsEmbedding.subtypeVal (p := fun x => 0 ≤ h x)).homeomorphImage D.cutCore
  let f : ↥(Subtype.val '' D.cutCore) ≃ₜ {y | 0 ≤ k y} := j.symm.trans e
  have hf : f (j x) = e x := congrArg e (j.symm_apply_apply x)
  have hiff : 0 < k (e x).1 ↔ x.1.1 ∈ interior (Subtype.val '' D.cutCore) := by
    rw [show 0 < k (e x).1 ↔ (e x).1 ∈ interior {y | 0 ≤ k y} by rw [hk.interior_eq]; rfl, ← hf]
    refine ⟨fun hi => ?_, fun hi => mem_interior_of_homeomorph (EuclideanSpace ℝ (Fin 3)) f hi⟩
    have := mem_interior_of_homeomorph (EuclideanSpace ℝ (Fin 3)) f.symm hi
    rwa [f.symm_apply_apply] at this
  rw [show k (e x).1 = 0 ↔ ¬ 0 < k (e x).1 from
    ⟨fun he => he.not_gt, fun he => le_antisymm (not_lt.1 he) (e x).2⟩, hiff,
    D.mem_interior_image_cutCore_iff hh hbd hS x.2, not_and_or, not_not, not_not]

end

end Canon.CutFrame

end
