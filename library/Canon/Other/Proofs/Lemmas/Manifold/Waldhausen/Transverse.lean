import Canon.Other.Proofs.Lemmas.Manifold.Compressing.Slab
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ProductNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CollarAbsorption
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CrossingPosition
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.EdgeAdapted

/-!
# Transverse position of a surface and its image in a side

In a compact side of a manifold without boundary a surface and its image under a homeomorphism
that is a diffeomorphism inside and the identity near the edge are, after an isotopy fixing the
edge, the parts in the side of two sets that cross in an open set containing the side, the
crossing being adapted to the edge and the two sets having plane charts.

## Main results

* `Canon.Chartwise.IsCompactSide.exists_crossing`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [CompactSpace M]
  [T2Space M]

omit [CompactSpace M] [T2Space M] in
/-- The foot of a point of a surface collar has the same membership in a set that agrees with the
surface on the collar. -/
private theorem collar_mem_iff {S A : Set M}
    {c : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M} {ρ : M → M} {τ : M → ℝ}
    (hc : IsSurfaceCollar S c ρ τ) (hA : ∀ z ∈ range c, z ∈ A ↔ z ∈ S)
    (a : manifoldBoundary 3 M) (r r' : Ico (0 : ℝ) 1) : c (a, r) ∈ A ↔ c (a, r') ∈ A := by
  rw [hA _ (mem_range_self _), hA _ (mem_range_self _), hc.mem_iff, hc.mem_iff]

omit [ChartedSpace (EuclideanHalfSpace 3) M] [CompactSpace M] [T2Space M] in
/-- The part in the interior of the image of a properly embedded surface under a homeomorphism,
seen through an open embedding of the interior, has plane charts. -/
private theorem hasPlaneCharts_image {N : Type*} [TopologicalSpace N] {S : Set M}
    (hS : IsProperlyEmbeddedSurface S) (φ : M ≃ₜ M) {F : M → N}
    (hF : IsOpenEmbedding fun x : manifoldInterior 3 M => F x) :
    HasPlaneCharts ↥(F '' (φ '' S ∩ manifoldInterior 3 M) ∩ F '' manifoldInterior 3 M) := by
  have hX : HasPlaneCharts (manifoldInterior 2 S) :=
    hasPlaneCharts_of_manifoldInterior_eq_univ (manifoldInterior_manifoldInterior 2)
  have hφ : ∀ x, φ x ∈ manifoldInterior 3 M ↔ x ∈ manifoldInterior 3 M := fun x =>
    (OpenPartialHomeomorph.mem_manifoldInterior_iff φ.toOpenPartialHomeomorph (mem_univ x)).symm
  have hb : ∀ x : S, (x : M) ∈ manifoldInterior 3 M ↔ x ∈ manifoldInterior 2 S := fun x =>
    not_iff_not.1 ⟨fun h => by
      obtain ⟨y, hy, e⟩ := hS.boundary_eq.ge ⟨x.2, h⟩
      exact Subtype.ext e ▸ hy, fun h => (hS.boundary_eq.le (mem_image_of_mem _ h)).2⟩
  let j : manifoldInterior 2 S → N := fun x => F (φ x.1.1)
  have hm : ∀ x : manifoldInterior 2 S, φ x.1.1 ∈ manifoldInterior 3 M := fun x =>
    (hφ _).2 ((hb x.1).2 x.2)
  have hj : IsEmbedding j := hF.isEmbedding.comp
    ((φ.isEmbedding.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)).codRestrict _ hm)
  have hr : range j = F '' (φ '' S ∩ manifoldInterior 3 M) ∩ F '' manifoldInterior 3 M := by
    rw [inter_eq_left.2 (image_mono inter_subset_right)]
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨mem_image_of_mem φ x.1.2, hm x⟩, rfl⟩
    · rintro ⟨_, ⟨⟨x, hx, rfl⟩, hxi⟩, rfl⟩
      exact ⟨⟨⟨x, hx⟩, (hb ⟨x, hx⟩).1 ((hφ x).1 hxi)⟩, rfl⟩
  exact hX.of_isOpenEmbedding
    (hj.toHomeomorph.trans (Homeomorph.setCongr hr)).symm.isOpenEmbedding

/-- The squeeze of the manifold onto the non-negative part of a height function. -/
private theorem exists_squeeze_nonneg {S A : Set M}
    {c : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M} {ρ : M → M} {τ g : M → ℝ}
    (hc : IsSurfaceCollar S c ρ τ) (hout : ∀ z ∉ range c, 0 < g z)
    (hgc : ∀ z ∈ range c, (g z = 0 ↔ τ z = 1 / 4) ∧ (0 < g z ↔ 1 / 4 < τ z))
    (hA : ∀ z ∈ range c, z ∈ A ↔ z ∈ S) :
    ∃ e : M ≃ₜ {z | 0 ≤ g z}, (∀ x, g (e x) = 0 ↔ x ∈ manifoldBoundary 3 M) ∧
      (∀ x, (e x : M) ∈ S ↔ x ∈ S) ∧ (∀ x, (e x : M) ∈ A ↔ x ∈ A) ∧
      ∀ (q : manifoldBoundary 3 M × Ico (0 : ℝ) 1), (q.2 : ℝ) = 0 →
        ρ (e (c q)) = q.1 ∧ τ (e (c q)) = 1 / 4 := by
  obtain ⟨Λ, hΛ, hΛout, hΛc, hΛr⟩ :=
    exists_squeeze_collar isClosed_manifoldBoundary hc.isOpenEmbedding
  have hge : ∀ q, 0 ≤ g (c q) ↔ (1 / 4 : ℝ) ≤ q.2 := fun q => by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, (hgc _ (mem_range_self q)).2, eq_comm,
      (hgc _ (mem_range_self q)).1, hc.height_apply, eq_comm (a := (q.2 : ℝ))]
  have hrange : range Λ = {z | 0 ≤ g z} := by
    ext y
    rw [hΛr]
    refine ⟨fun h => ?_, fun h q hq => (hge q).1 (hq ▸ h)⟩
    by_cases hy : y ∈ range c
    · obtain ⟨q, rfl⟩ := hy
      exact (hge q).2 (h q rfl)
    · exact (hout y hy).le
  have hmem : ∀ B : Set M, (∀ z ∈ range c, z ∈ B ↔ z ∈ S) → ∀ x, Λ x ∈ B ↔ x ∈ B :=
    fun B hB x => by
      by_cases hx : x ∈ range c
      · obtain ⟨⟨a, t⟩, rfl⟩ := hx
        obtain ⟨r, hr, -⟩ := hΛc (a, t)
        rw [hr]
        exact collar_mem_iff hc hB a r t
      · rw [hΛout x hx]
  refine ⟨hΛ.toHomeomorph.trans (Homeomorph.setCongr hrange), fun x => ?_,
    hmem S fun z _ => Iff.rfl, hmem A hA, fun q hq => ?_⟩
  · show g (Λ x) = 0 ↔ _
    by_cases hx : x ∈ range c
    · obtain ⟨⟨a, t⟩, rfl⟩ := hx
      obtain ⟨r, hr, -, hr0⟩ := hΛc (a, t)
      rw [hr, (hgc _ (mem_range_self _)).1, hc.height_apply, hr0]
      refine ⟨fun ht => ?_, fun hb => ?_⟩
      · rw [show t = ⟨0, by simp⟩ from Subtype.ext ht, hc.apply_zero]
        exact a.2
      · exact congrArg (fun p => (p.2 : ℝ))
          (hc.isOpenEmbedding.injective (hc.apply_zero ⟨_, hb⟩)).symm
    · rw [hΛout x hx]
      exact iff_of_false (hout x hx).ne' fun hb => hx ⟨_, hc.apply_zero ⟨x, hb⟩⟩
  · obtain ⟨r, hr, -, hr0⟩ := hΛc q
    show ρ (Λ (c q)) = q.1 ∧ τ (Λ (c q)) = 1 / 4
    rw [hr, hc.proj_apply, hc.height_apply]
    exact ⟨rfl, hr0.2 hq⟩

namespace Chartwise

variable {N : Type*} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N] [ChartedSpace E3 N]
  [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- After an isotopy fixing the edge, a surface in a compact side and its image under a
homeomorphism that is a diffeomorphism inside and the identity near the edge are the parts in the
side of two sets that have near the side a crossing adapted to the edge, with circles as common
part. -/
theorem IsCompactSide.exists_crossing (hh : IsCompactSide h)
    [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}]
    [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}]
    (hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x | h x.1 = 0})
    {S : Set {x // 0 ≤ h x}} (hS : IsSmoothTwoSidedSurface S) {f : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}}
    (hfs : ∀ x ∈ manifoldInterior 3 {x // 0 ≤ h x},
      IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ f x)
    {V₀ : Set {x // 0 ≤ h x}} (hV₀ : IsOpen V₀) (hbV : {x | h x.1 = 0} ⊆ V₀)
    (hfV : EqOn f id V₀) :
    ∃ ψ : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}, IsIsotopicToIdRel {x | h x.1 = 0} ψ ∧
      ∃ O S' T' : Set N, IsOpen O ∧ {x | 0 ≤ h x} ⊆ O ∧ Subtype.val ⁻¹' S' = S ∧
        Subtype.val ⁻¹' T' = ψ '' (f '' S) ∧ HasPlaneCharts ↥(S' ∩ O) ∧
        HasPlaneCharts ↥(T' ∩ O) ∧
        (∀ p ∈ S' ∩ T' ∩ O, ∃ γ : C(Circle, N),
          Injective γ ∧ p ∈ range γ ∧ range γ ⊆ S' ∩ T' ∩ O) ∧
        ∃ C : Crossing S' T' O, C.IsEdgeAdapted h := by
  classical
  have : CompactSpace {x // 0 ≤ h x} := isCompact_iff_compactSpace.1 hh.isCompact
  rw [← hbd] at hbV
  have hfs' : ∀ x ∉ (𝓡∂ 3).boundary {x // 0 ≤ h x},
      IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ f x := fun x hx => hfs x <| by
    rw [← manifoldBoundary_eq_boundary] at hx
    exact by_contra hx
  obtain ⟨c, ρ, τ, g, Φ, φ, hc, hfc, hg, hout, hgc, hΦc, hΦb, hΦ0, hΦ1, hΦfix, hΦsgn, X,
      harcs, hX0, hX⟩ :=
    exists_crossing_position hS hfs' hV₀ hbV hfV
  obtain ⟨e, he0, heS, heT, hefoot⟩ := exists_squeeze_nonneg (A := f '' S) hc hout hgc fun z hz =>
    ⟨fun ⟨y, hy, hyz⟩ => by rwa [← show y = z from f.injective (hyz.trans (hfc z hz).symm)],
      fun hzS => ⟨z, hzS, hfc z hz⟩⟩
  have hgb : ∀ x ∈ manifoldBoundary 3 {x // 0 ≤ h x}, g x < 0 := fun x hx => by
    obtain ⟨h1, h2⟩ := hgc x ⟨_, hc.apply_zero ⟨x, hx⟩⟩
    have hτ := hc.height_apply (⟨x, hx⟩, ⟨0, by simp⟩)
    rw [hc.apply_zero] at hτ
    refine lt_of_le_of_ne (not_lt.1 fun hp => ?_) fun h0 => ?_
    · linarith [h2.1 hp, show τ x = 0 from hτ]
    · linarith [h1.1 h0, show τ x = 0 from hτ]
  have hint : ∀ x, 0 ≤ g x → x ∈ manifoldInterior 3 {x // 0 ≤ h x} := fun x hx =>
    by_contra fun hx' => (hgb x hx').not_ge hx
  -- the isotopy of the side
  let Ψ : I → {x // 0 ≤ h x} → {x // 0 ≤ h x} := fun t x =>
    e.symm ⟨Φ t (e x), (hΦsgn t _).2 (e x).2⟩
  have hΨc : Continuous fun p : I × {x // 0 ≤ h x} => Ψ p.1 p.2 :=
    e.symm.continuous.comp ((hΦc.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp (e.continuous.comp continuous_snd)))).subtype_mk _)
  have hΨb : ∀ t, Bijective (Ψ t) := fun t => ⟨fun x y hxy => e.injective (Subtype.ext
    ((hΦb t).1 (congrArg Subtype.val (e.symm.injective hxy)))), fun y => by
      obtain ⟨z, hz⟩ := (hΦb t).2 (e y).1
      have hz0 : 0 ≤ g z := (hΦsgn t z).1 (hz.symm ▸ (e y).2)
      refine ⟨e.symm ⟨z, hz0⟩, e.injective ?_⟩
      simp only [Ψ, e.apply_symm_apply]
      exact Subtype.ext hz⟩
  let ψ₁ : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x} := (show Continuous (Equiv.ofBijective _ (hΨb 1)) from
    hΨc.comp (Continuous.prodMk_right 1)).homeoOfEquivCompactToT2
  have hψ₁ : IsIsotopicToIdRel {x : {x // 0 ≤ h x} | h x.1 = 0} ψ₁ :=
    IsIsotopicToIdRel.of_bijective Ψ hΨc hΨb (fun x => by simp [Ψ, hΦ0]) (fun x => rfl)
      fun t x hx => by
        refine e.injective ?_
        simp only [Ψ, e.apply_symm_apply]
        exact Subtype.ext (hΦfix t _ ((he0 x).2 (hbd.symm.subset hx)))
  have heψ : ∀ x, (e (ψ₁ x) : {x // 0 ≤ h x}) = φ (e x) := fun x => by
    show ((e (e.symm ⟨Φ 1 (e x), _⟩)) : {x // 0 ≤ h x}) = _
    rw [e.apply_symm_apply]
    exact hΦ1 _
  -- the open embedding of the interior
  obtain ⟨η, slab, hη, hslab, hslabh, hslab0⟩ := hh.exists_slab
  let J : {x // 0 ≤ h x} → N := fun z =>
    if h1 : 0 ≤ g z then (e.symm ⟨z, h1⟩).1 else
      if h2 : ρ z ∈ manifoldBoundary 3 {x // 0 ≤ h x} ∧ 4 * τ z - 1 ∈ Ioo (-1 : ℝ) 1 then
        slab (⟨(ρ z).1, hbd.subset h2.1⟩, ⟨4 * τ z - 1, h2.2⟩) else z.1
  have hJ : ∀ x, J (e x).1 = x.1 := fun x => by
    show (if h1 : 0 ≤ g (e x).1 then _ else _) = _
    rw [dif_pos (show 0 ≤ g (e x).1 from (e x).2)]
    exact congrArg Subtype.val (e.symm_apply_apply x)
  set L := {z | g z ≤ 0} ∩ manifoldInterior 3 {x // 0 ≤ h x}
  have hL : ∀ z ∈ L, z ∈ range c ∧ ρ z ∈ manifoldBoundary 3 {x // 0 ≤ h x} ∧
      4 * τ z - 1 ∈ Ioo (-1 : ℝ) 1 ∧ (g z = 0 → τ z = 1 / 4) ∧ (g z < 0 → τ z < 1 / 4) := by
    rintro z ⟨hz, hzi⟩
    have hzc : z ∈ range c := by_contra fun h' => (hout z h').not_ge hz
    obtain ⟨⟨a, t⟩, rfl⟩ := hzc
    obtain ⟨h1, h2⟩ := hgc _ (mem_range_self (a, t))
    rw [hc.height_apply] at h1 h2 ⊢
    rw [hc.proj_apply]
    have ht : (t : ℝ) ≤ 1 / 4 := not_lt.1 fun hlt => (h2.2 hlt).not_ge hz
    have ht0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h0 => by
      rw [show t = ⟨0, by simp⟩ from Subtype.ext h0.symm, hc.apply_zero] at hzi
      exact a.2 hzi
    exact ⟨mem_range_self _, a.2, ⟨by linarith, by linarith⟩, h1.1,
      fun h' => ht.lt_of_ne fun e' => h'.ne (h1.2 e')⟩
  have hJL : ∀ z : L, J z = slab (⟨(ρ z.1).1, hbd.subset (hL z z.2).2.1⟩,
      ⟨4 * τ z.1 - 1, (hL z z.2).2.2.1⟩) := fun z => by
    show (if h1 : 0 ≤ g z.1 then _ else _) = _
    by_cases h1 : 0 ≤ g z.1
    · rw [dif_pos h1]
      have h0 : g z.1 = 0 := le_antisymm z.2.1 h1
      have hτ := (hL z z.2).2.2.2.1 h0
      have hez : ∀ x, (e x).1 = z.1 → x ∈ manifoldBoundary 3 {x // 0 ≤ h x} → x = ρ z.1 :=
        fun x hx hxb => by
          have := (hefoot (⟨x, hxb⟩, ⟨0, by simp⟩) rfl).1
          rw [hc.apply_zero, hx] at this
          exact this.symm
      have hx := hez (e.symm ⟨z.1, h1⟩) (by rw [e.apply_symm_apply])
        ((he0 _).1 (by rw [e.apply_symm_apply]; exact h0))
      rw [hx, show (⟨4 * τ z.1 - 1, (hL z z.2).2.2.1⟩ : Ioo (-1 : ℝ) 1) = ⟨0, by simp⟩ from
        Subtype.ext (show 4 * τ z.1 - 1 = 0 by linarith), hslab0]
    · rw [dif_neg h1, dif_pos ⟨(hL z z.2).2.1, (hL z z.2).2.2.1⟩]
  have hJneg : ∀ z ∈ manifoldInterior 3 {x // 0 ≤ h x}, g z < 0 → h (J z) < 0 := fun z hz hlt => by
    obtain ⟨-, -, hm, -, hτ⟩ := hL z ⟨hlt.le, hz⟩
    rw [hJL ⟨z, hlt.le, hz⟩, hslabh]
    exact mul_neg_of_pos_of_neg hη (by show 4 * τ z - 1 < 0; linarith [hτ hlt])
  have hJc : ContinuousOn J (manifoldInterior 3 {x // 0 ≤ h x}) := by
    have h1 : ContinuousOn J {z | 0 ≤ g z} := continuousOn_iff_continuous_domRestrict.2
      ((continuous_subtype_val.comp e.symm.continuous).congr fun z =>
        show (e.symm z).1 = J z.1 by simp only [J, dif_pos (show 0 ≤ g z.1 from z.2)])
    have h2 : ContinuousOn J L := by
      have hLc : L ⊆ range c := fun z hz => (hL z hz).1
      refine continuousOn_iff_continuous_domRestrict.2
        ((hslab.continuous.comp (Continuous.prodMk ?_ ?_)).congr fun z => (hJL z).symm)
      · exact (continuous_subtype_val.comp
          (hc.smooth_proj.continuousOn.mono hLc).domRestrict).subtype_mk _
      · exact ((continuous_const.mul
          (hc.smooth_height.continuousOn.mono hLc).domRestrict).sub continuous_const).subtype_mk _
    intro z hz
    have hcl : IsClosed {z | 0 ≤ g z} := isClosed_le continuous_const hg
    have hcl' : IsClosed {z | g z ≤ 0} := isClosed_le hg continuous_const
    have hsplit : manifoldInterior 3 {x // 0 ≤ h x} =
        ({z | 0 ≤ g z} ∩ manifoldInterior 3 {x // 0 ≤ h x}) ∪ L := by
      ext w
      exact ⟨fun hw => (le_total 0 (g w)).imp (⟨·, hw⟩) (⟨·, hw⟩), fun hw => hw.elim And.right
        And.right⟩
    rw [hsplit]
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases h0 : 0 ≤ g z
      · exact (h1 z h0).mono inter_subset_left
      · exact continuousWithinAt_of_notMem_closure fun h' =>
          h0 (closure_minimal inter_subset_left hcl h')
    · by_cases h0 : g z ≤ 0
      · exact h2 z ⟨h0, hz⟩
      · exact continuousWithinAt_of_notMem_closure fun h' =>
          h0 (closure_minimal inter_subset_left hcl' h')
  have hJi : InjOn J (manifoldInterior 3 {x // 0 ≤ h x}) := fun z hz w hw hzw => by
    rcases le_or_gt 0 (g z) with h0 | h0 <;> rcases le_or_gt 0 (g w) with h0' | h0'
    · simp only [J, dif_pos h0, dif_pos h0'] at hzw
      exact congrArg Subtype.val (e.symm.injective (Subtype.ext hzw))
    · have := hJneg w hw h0'
      rw [← hzw] at this
      simp only [J, dif_pos h0] at this
      exact absurd (e.symm ⟨z, h0⟩).2 (not_le.2 this)
    · have := hJneg z hz h0
      rw [hzw] at this
      simp only [J, dif_pos h0'] at this
      exact absurd (e.symm ⟨w, h0'⟩).2 (not_le.2 this)
    · rw [hJL ⟨z, h0.le, hz⟩, hJL ⟨w, h0'.le, hw⟩] at hzw
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hslab.injective hzw)
      have hρ : ρ z = ρ w := Subtype.ext (congrArg Subtype.val h1 :)
      have hτ : τ z = τ w := by
        linarith [show 4 * τ z - 1 = 4 * τ w - 1 from congrArg Subtype.val h2]
      obtain ⟨⟨a, t⟩, rfl⟩ := (hL z ⟨h0.le, hz⟩).1
      obtain ⟨⟨a', t'⟩, rfl⟩ := (hL w ⟨h0'.le, hw⟩).1
      rw [hc.proj_apply, hc.proj_apply] at hρ
      rw [hc.height_apply, hc.height_apply] at hτ
      rw [show a = a' from Subtype.ext hρ, show t = t' from Subtype.ext hτ]
  let F : {x // 0 ≤ h x} → N := fun z => J (φ.symm z)
  have hφi : ∀ z, φ.symm z ∈ manifoldInterior 3 {x // 0 ≤ h x} ↔
      z ∈ manifoldInterior 3 {x // 0 ≤ h x} := fun z =>
    (OpenPartialHomeomorph.mem_manifoldInterior_iff φ.symm.toOpenPartialHomeomorph
      (mem_univ z)).symm
  have hF : IsOpenEmbedding fun x : manifoldInterior 3 {x // 0 ≤ h x} => F x := by
    have hc' : Continuous fun x : manifoldInterior 3 {x // 0 ≤ h x} => F x :=
      hJc.comp_continuous (φ.symm.continuous.comp continuous_subtype_val) fun x => (hφi _).2 x.2
    have hi' : Injective fun x : manifoldInterior 3 {x // 0 ≤ h x} => F x := fun x y hxy =>
      Subtype.ext (φ.symm.injective (hJi ((hφi _).2 x.2) ((hφi _).2 y.2) hxy))
    refine .of_continuous_injective_isOpenMap hc' hi' (isOpenMap_of_injective_interior (n := 3)
      (fun x => ?_) (fun y => ?_) hc' hi')
    · have : Nonempty (manifoldInterior 3 {x // 0 ≤ h x}) := ⟨x⟩
      exact (OpenPartialHomeomorph.mem_manifoldInterior_iff
        (isOpen_manifoldInterior.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _) trivial).2
          x.2
    · rw [manifoldInterior_eq_univ_of_chartedSpace]
      exact mem_univ y
  obtain ⟨C, hC⟩ := X.exists_map isOpen_manifoldInterior hF
  have hFe : ∀ x, F (φ (e x).1) = x.1 := fun x => by
    show J (φ.symm (φ (e x).1)) = x.1
    rw [φ.symm_apply_apply, hJ]
  have hψmem : ∀ x, φ (e x).1 ∈ manifoldInterior 3 {x // 0 ≤ h x} := fun x =>
    (hφi _).1 (by rw [φ.symm_apply_apply]; exact hint _ (e x).2)
  have hFmem : ∀ (A : Set {x // 0 ≤ h x}) x,
      x.1 ∈ F '' (A ∩ manifoldInterior 3 {x // 0 ≤ h x}) ↔ φ (e x).1 ∈ A := fun A x => by
    refine ⟨fun ⟨z, hz, hzx⟩ => ?_, fun hA => ⟨_, ⟨hA, hψmem x⟩, hFe x⟩⟩
    have := hF.injective (a₁ := ⟨z, hz.2⟩) (a₂ := ⟨_, hψmem x⟩) (hzx.trans (hFe x).symm)
    have he : z = φ (e x).1 := congrArg Subtype.val this
    exact he ▸ hz.1
  refine ⟨ψ₁.symm, hψ₁.symm, F '' manifoldInterior 3 {x // 0 ≤ h x}, _, _, ?_, fun x hx =>
    ⟨_, hψmem ⟨x, hx⟩, hFe _⟩, ?_, ?_, hasPlaneCharts_image hS.isProperlyEmbeddedSurface φ hF,
      hasPlaneCharts_image hS.isProperlyEmbeddedSurface f hF, ?_, C, ?_⟩
  · rw [image_eq_range]
    exact hF.isOpen_range
  · ext x
    rw [mem_preimage, hFmem, φ.injective.mem_set_image, heS]
  · ext x
    rw [mem_preimage, hFmem, ← heψ, heT]
    exact ⟨fun hx => ⟨ψ₁ x, hx, ψ₁.symm_apply_apply x⟩, fun ⟨y, hy, hyx⟩ => by
      rwa [← hyx, ψ₁.apply_symm_apply]⟩
  · -- the common part is made of circles
    intro p hp
    obtain ⟨q, hq, -⟩ := hC ⟨p, hp⟩
    obtain ⟨γ, hγ, hqγ, hγC⟩ := harcs.exists_circle_mem X.isCompact_inter q.2
    refine ⟨⟨fun z => F (γ z), hF.continuous.comp
      (γ.continuous.subtype_mk fun z => (hγC (mem_range_self z)).2)⟩,
      fun z w h => hγ (congrArg Subtype.val (hF.injective
        (a₁ := ⟨γ z, (hγC (mem_range_self z)).2⟩) (a₂ := ⟨γ w, (hγC (mem_range_self w)).2⟩) h)),
      ?_, range_subset_iff.2 fun z => ?_⟩
    · obtain ⟨z, hz⟩ := hqγ
      exact ⟨z, (congrArg F hz).trans hq⟩
    · obtain ⟨⟨h1, h2⟩, h3⟩ := hγC (mem_range_self z)
      exact ⟨⟨⟨_, ⟨h1, h3⟩, rfl⟩, ⟨_, ⟨h2, h3⟩, rfl⟩⟩, ⟨_, h3, rfl⟩⟩
  -- the height seen through the embedding
  have hback : ∀ z, 0 ≤ g (φ.symm z) ↔ 0 ≤ g z := fun z => by
    rw [← hΦsgn 1 (φ.symm z), hΦ1, φ.apply_symm_apply]
  have hzero : ∀ z, g (φ.symm z) = 0 ↔ g z = 0 := fun z => by
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · have h2 := hΦfix 1 _ h0
      rw [hΦ1, φ.apply_symm_apply] at h2
      rwa [h2]
    · rw [show φ.symm z = z from φ.symm_apply_eq.2 ((hΦ1 z).symm.trans (hΦfix 1 z h0)).symm]
      exact h0
  have hval : ∀ z ∈ manifoldInterior 3 {x // 0 ≤ h x},
      (0 ≤ h (F z) ↔ 0 ≤ g z) ∧ (h (F z) = 0 ↔ g z = 0) := fun z hz => by
    rw [← hback, ← hzero]
    show (0 ≤ h (J (φ.symm z)) ↔ _) ∧ (h (J (φ.symm z)) = 0 ↔ _)
    by_cases h1 : 0 ≤ g (φ.symm z)
    · simp only [J, dif_pos h1]
      refine ⟨iff_of_true (e.symm _).2 h1, ?_⟩
      have h2 := he0 (e.symm ⟨φ.symm z, h1⟩)
      rw [e.apply_symm_apply, hbd] at h2
      exact h2.symm
    · have h2 := hJneg _ ((hφi z).2 hz) (not_le.1 h1)
      exact ⟨iff_of_false h2.not_ge h1, iff_of_false h2.ne fun h0 => h1 h0.ge⟩
  refine ⟨fun p => ?_, ⟨isClosed_eq (hh.contMDiff.continuous.comp continuous_subtype_val)
    continuous_const, ?_⟩, fun p h0 => ?_⟩
  · obtain ⟨q, hq, -⟩ := hC p
    rw [← hq, (hval _ q.2.2).1]
    exact (hX q).1
  · have := isCompact_iff_compactSpace.1 X.isCompact_inter
    have hK := (hX0.isClosed_compl.isCompact.image
      (hF.continuous.comp (continuous_subtype_val.subtype_mk fun q => q.2.2))).isClosed
    set K₀ : Set N := (fun q => F q.1) ''
      {q : (φ '' S ∩ f '' S ∩ manifoldInterior 3 {x // 0 ≤ h x} : Set {x // 0 ≤ h x}) |
        g q.1 = 0}ᶜ
    have e : {p : (F '' (φ '' S ∩ manifoldInterior 3 {x // 0 ≤ h x}) ∩
        F '' (f '' S ∩ manifoldInterior 3 {x // 0 ≤ h x}) ∩
        F '' manifoldInterior 3 {x // 0 ≤ h x} : Set N) | h p = 0} =
        (Subtype.val ⁻¹' K₀)ᶜ :=
      ext fun p => by
        obtain ⟨q, hq, -⟩ := hC p
        show h p.1 = 0 ↔ ¬ p.1 ∈ K₀
        rw [← hq, (hval _ q.2.2).2]
        exact ⟨fun h0 ⟨r, hr, hrq⟩ => hr (((hval _ r.2.2).2.1 (by
          rw [show F r.1 = F q.1 from hrq]; exact (hval _ q.2.2).2.2 h0))),
          fun hn => by_contra fun h0 => hn ⟨q, h0, rfl⟩⟩
    rw [e]
    exact (hK.preimage continuous_subtype_val).isOpen_compl
  · obtain ⟨q, hq, htube⟩ := hC p
    rw [← hq, (hval _ q.2.2).2] at h0
    refine ⟨1, 1, Or.inl rfl, Or.inl rfl, fun a b => ?_⟩
    rw [one_mul, one_mul, htube, (hval _ (X.tube_mem _)).1, (hval _ (X.tube_mem _)).2]
    exact (hX q).2 a b h0

end Chartwise

end Canon

end
