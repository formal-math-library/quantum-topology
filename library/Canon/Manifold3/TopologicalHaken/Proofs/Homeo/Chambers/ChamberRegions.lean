/-
The regions of the seam in a chamber whose group has a normal core.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberBoundary
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.RegionSurface
import Canon.Manifold3.TorusDecomposition.Proofs.FamilyPieces

/-!
# The regions of a chamber

When a class of infinite order spans a normal subgroup of the group of a chamber and lies in the
groups of its regions of the seam, each region is an annulus between two ends of the band or a
torus.

## Main results

* `LowDimensionalTopology.Chambers.ChamberTree.manifoldInterior_trace`: the rims are closed circles.
* `LowDimensionalTopology.Chambers.ChamberTree.exists_region_annulus_or_torus`: the regions.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open Canon (TwoSidedCut manifoldBoundary manifoldInterior IsOrientableManifold IsPi1Injective)
open NormalSurfaces.TorusUniqueness (cutSet)
open FundamentalGroup (peripheralSubgroupB fundamentalGroupMulEquivOfPath)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

namespace ChamberTree

variable {X M : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [PathConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [TopologicalSpace M] [T2Space M] {D : Doubling X M} {a₀ : D.seam} {W : Type}
  [MulAction (D.FlipGroup a₀) W] {T : SimpleGraph W} (R : ChamberTree D a₀ T)

omit [PathConnectedSpace X] [CompactSpace X] in
include R in
/-- **A point of the surface on the seam lies on a rim circle**, open and closed among them,
whose inclusion in the manifold is injective on groups. -/
theorem exists_rimCircle (y : (Subtype.val ⁻¹' R.cut.surface : Set D.seam)) :
    ∃ f : C(Circle, (Subtype.val ⁻¹' R.cut.surface : Set D.seam)), IsOpenEmbedding f ∧
      IsClosed (range f) ∧ y ∈ range f ∧ ∀ w, Injective (FundamentalGroup.map
        ((⟨fun p => ((p : D.seam) : X), by fun_prop⟩ :
          C((Subtype.val ⁻¹' R.cut.surface : Set D.seam), X)).comp f) w) := by
  have hyS : ((y : D.seam) : X) ∈ R.cut.surface := y.2
  rcases R.annulus_or_torus _ hyS with ⟨j, hj, hr, hrim⟩ | ⟨hoff, -⟩
  swap
  · exact absurd (y : D.seam).2 (disjoint_left.1 hoff (mem_connectedComponentIn hyS))
  obtain ⟨⟨w₀, b⟩, hw₀⟩ : ((y : D.seam) : X) ∈ range j := hr.ge (mem_connectedComponentIn hyS)
  have hb : b = 0 ∨ b = 1 := (hrim (w₀, b)).1 (hw₀ ▸ (y : D.seam).2)
  have hjS : ∀ p, j p ∈ R.cut.surface := fun p =>
    connectedComponentIn_subset _ _ (hr.le (mem_range_self p))
  let f : C(Circle, (Subtype.val ⁻¹' R.cut.surface : Set D.seam)) :=
    ⟨fun w => ⟨⟨j (w, b), (hrim _).2 hb⟩, hjS _⟩, by fun_prop⟩
  have hemb : IsClosedEmbedding f := f.continuous.isClosedEmbedding fun w w' e =>
    congrArg Prod.fst (hj (congrArg (fun p : (Subtype.val ⁻¹' R.cut.surface : Set D.seam) =>
      ((p : D.seam) : X)) e))
  refine ⟨f, ⟨hemb.isEmbedding, ?_⟩, hemb.isClosed_range,
    ⟨w₀, Subtype.ext (Subtype.ext hw₀)⟩, fun w => ?_⟩
  · -- the other rim and the other components are closed
    obtain ⟨-, hrest⟩ := R.isSurface.isClosed_component ((y : D.seam) : X)
    let other : Set X := j '' {p | p.2 ≠ b ∧ (p.2 = 0 ∨ p.2 = 1)}
    have hother : IsClosed other := by
      refine (IsCompact.image ?_ j.continuous).isClosed
      refine IsClosed.isCompact ?_
      have : {p : Circle × I | p.2 ≠ b ∧ (p.2 = 0 ∨ p.2 = 1)} =
          Prod.snd ⁻¹' (({0, 1} : Set I) \ {b}) := by
        ext p; simp [and_comm]
      rw [this]
      exact ((Set.toFinite _).isClosed).preimage continuous_snd
    convert ((hrest.union hother).preimage
      (continuous_subtype_val.comp continuous_subtype_val :
        Continuous fun p : (Subtype.val ⁻¹' R.cut.surface : Set D.seam) =>
          ((p : D.seam) : X))).isOpen_compl using 1
    ext p
    simp only [mem_range, mem_compl_iff, mem_preimage, mem_union, comp_apply]
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨w, rfl⟩ (h | ⟨q, ⟨hq, -⟩, e⟩)
      · exact h.2 (hr.le ⟨(w, b), rfl⟩)
      · exact hq (congrArg Prod.snd (hj e))
    · push Not at h
      obtain ⟨q, hq⟩ : ((p : D.seam) : X) ∈ range j :=
        hr.ge (by_contra fun hn => h.1 ⟨p.2, hn⟩)
      have hq' := (hrim q).1 (hq ▸ (p : D.seam).2)
      have hqb : q.2 = b := by_contra fun hn => h.2 ⟨q, ⟨hn, hq'⟩, hq⟩
      exact ⟨q.1, Subtype.ext (Subtype.ext (by show j (q.1, b) = _; rw [← hqb]; exact hq))⟩
  · -- the rim is injective in the annulus, the annulus in the manifold
    let K : Set X := connectedComponentIn R.cut.surface ((y : D.seam) : X)
    let e : Circle × I ≃ₜ K :=
      ((j.continuous.isClosedEmbedding hj).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hr)
    let i : C(Circle, K) := ⟨fun v => e (v, b), by fun_prop⟩
    have hi : Injective (FundamentalGroup.map i w) := Canon.fundamentalGroup_map_injective_of_comp
      (g := (⟨fun q => (e.symm q).1, by fun_prop⟩ : C(K, Circle))) (by
        rw [show ((⟨fun q => (e.symm q).1, by fun_prop⟩ : C(K, Circle)).comp i) =
          ContinuousMap.id _ from ContinuousMap.ext fun v => by simp [i]]
        exact Canon.fundamentalGroup_map_id_injective _)
    intro g g' hg
    refine hi ((R.isPi1Injective.connectedComponentIn ((y : D.seam) : X)) (i w) ?_)
    exact (Canon.fundamentalGroup_map_comp_apply (subVal K) i w g).symm.trans
      (hg.trans (Canon.fundamentalGroup_map_comp_apply (subVal K) i w g'))

omit [PathConnectedSpace X] [CompactSpace X] in
include R in
/-- The rims on the seam form a closed curve. -/
theorem manifoldInterior_trace :
    manifoldInterior 1 (Subtype.val ⁻¹' R.cut.surface : Set D.seam) = univ := by
  refine Canon.manifoldBoundary_eq_empty_iff.1 (eq_empty_of_forall_notMem fun y hy => ?_)
  obtain ⟨f, hf, -, ⟨w, rfl⟩, -⟩ := R.exists_rimCircle y
  have h := (Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 1) hf w).1 hy
  exact h (by rw [Canon.manifoldInterior_eq_univ_of_chartedSpace]; trivial)

omit [PathConnectedSpace X] [CompactSpace X] in
include R in
/-- The rims are injective on groups in the seam. -/
theorem isPi1Injective_trace :
    IsPi1Injective (Subtype.val ⁻¹' R.cut.surface : Set D.seam) := by
  intro y
  obtain ⟨f, hf, hcl, ⟨w, rfl⟩, hinj⟩ := R.exists_rimCircle y
  let i : C((Subtype.val ⁻¹' R.cut.surface : Set D.seam), X) :=
    ⟨fun p => ((p : D.seam) : X), by fun_prop⟩
  have hsurj : Surjective (FundamentalGroup.map f w) := by
    intro g
    obtain ⟨a, ha⟩ := (Canon.bijective_map_val_of_connectedComponent_subset (L := range f)
      (x := f w) ⟨w, rfl⟩
      (IsClopen.connectedComponent_subset ⟨hcl, hf.isOpen_range⟩ ⟨w, rfl⟩)).2 g
    obtain ⟨b, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective hf.isEmbedding.toHomeomorph w).2 a
    exact ⟨b, (Canon.fundamentalGroup_map_comp_apply _ _ w b).trans ha⟩
  intro g g' hg
  obtain ⟨b, rfl⟩ := hsurj g
  obtain ⟨b', rfl⟩ := hsurj g'
  refine congrArg _ (hinj w ?_)
  have e := fun q => Canon.fundamentalGroup_map_comp_apply
    (i.comp (ContinuousMap.id _)) f w q
  let v : C(D.seam, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have e' := fun q => Canon.fundamentalGroup_map_comp_apply v
    (⟨Subtype.val, continuous_subtype_val⟩ :
      C((Subtype.val ⁻¹' R.cut.surface : Set D.seam), D.seam)) (f w) q
  exact (e b).trans ((e' _).trans ((congrArg _ hg).trans ((e' _).symm.trans (e b').symm)))

variable (hseam : D.seam = manifoldBoundary 3 X) (hbinj : IsPi1Injective (manifoldBoundary 3 X))
  (hor : IsOrientableManifold 3 X) {x : X} (hx : x ∈ cutSet R.cut.collar)
include hseam hbinj hor hx

omit [PathConnectedSpace X] in
/-- **The regions of a chamber with a normal core** are annuli between two ends of the band and
tori. -/
theorem exists_region_annulus_or_torus
    {c : FundamentalGroup ↥(piece R.cut x) (pieceBase hx)} (hinf : ¬ IsOfFinOrder c)
    (hn : (Subgroup.zpowers c).Normal)
    (hreg : ∀ s : (Subtype.val ⁻¹' D.seam : Set ↥(piece R.cut x)),
      ∃ δ : Path (s : ↥(piece R.cut x)) (pieceBase hx),
        c ∈ peripheralSubgroupB (Subtype.val ⁻¹' D.seam) s δ)
    {z : X} (hzQ : z ∈ piece R.cut x) (hzs : z ∈ D.seam) :
    (∃ j : C(Circle × I, X), Injective j ∧
        range j = connectedComponentIn (piece R.cut x ∩ D.seam) z ∧
        ∀ p, j p ∈ R.cut.collar '' {q | q.2 = 1 ∨ q.2 = -1} ↔ p.2 = 0 ∨ p.2 = 1) ∨
      Nonempty (connectedComponentIn (piece R.cut x ∩ D.seam) z ≃ₜ Circle × Circle) := by
  classical
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X
  have hs : IsClosed D.seam := hseam ▸ Canon.isClosed_manifoldBoundary
  have : CompactSpace D.seam := isCompact_iff_compactSpace.1 hs.isCompact
  obtain ⟨hor2, hint⟩ : IsOrientableManifold 2 D.seam ∧ manifoldInterior 2 D.seam = univ := by
    rw [hseam]
    exact ⟨hor.manifoldBoundary_two.1,
      Canon.manifoldBoundary_eq_empty_iff.1 hor.manifoldBoundary_two.2⟩
  have hbi : IsPi1Injective D.seam := hseam ▸ hbinj
  set C := traceCut R.cut hs R.collar_mem_seam with hC
  let z' : D.seam := ⟨z, hzs⟩
  have hcut : cutSet C.collar = Subtype.val ⁻¹' cutSet R.cut.collar := by
    ext q
    refine ⟨fun hq ⟨p, hp, e⟩ => hq ⟨(⟨⟨p.1, ?_⟩, p.1.2⟩, p.2), hp, Subtype.ext e⟩,
      fun hq ⟨p, hp, e⟩ => hq ⟨(⟨((p.1 : D.seam) : X), p.1.2⟩, p.2), hp, congrArg Subtype.val e⟩⟩
    exact (R.collar_mem_seam p.1 p.2).1 (by rw [e]; exact q.2)
  have hzc : z ∈ cutSet R.cut.collar := connectedComponentIn_subset _ _ hzQ
  have hz' : z' ∈ cutSet C.collar := hcut.ge hzc
  have hQ : piece R.cut x = piece R.cut z := connectedComponentIn_eq hzQ
  have himg : Subtype.val '' piece C z' = connectedComponentIn (piece R.cut x ∩ D.seam) z := by
    rw [piece, hcut, NormalSurfaces.TorusUniqueness.image_connectedComponentIn_preimage
      (y := z') hzc]
    refine Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (show z ∈ cutSet R.cut.collar ∩ D.seam from ⟨hzc, hzs⟩))
      fun w hw => ⟨?_, (connectedComponentIn_subset _ _ hw).2⟩)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (show z ∈ piece R.cut x ∩ D.seam from ⟨hzQ, hzs⟩))
        fun w hw => ⟨connectedComponentIn_subset _ _ (connectedComponentIn_subset _ _ hw).1,
          (connectedComponentIn_subset _ _ hw).2⟩)
    rw [hQ]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (show z ∈ cutSet R.cut.collar ∩ D.seam from ⟨hzc, hzs⟩))
      ((connectedComponentIn_subset _ _).trans inter_subset_left) hw
  -- the core read in the region
  let zQ : ↥(piece R.cut x) := ⟨z, hzQ⟩
  let s : (Subtype.val ⁻¹' D.seam : Set ↥(piece R.cut x)) := ⟨zQ, hzs⟩
  obtain ⟨δ, hcδ⟩ := hreg s
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := Subgroup.mem_map.1 hcδ
  set q := FundamentalGroup.map
    (⟨Subtype.val, continuous_subtype_val⟩ :
      C((Subtype.val ⁻¹' D.seam : Set ↥(piece R.cut x)), ↥(piece R.cut x))) s u
  change fundamentalGroupMulEquivOfPath δ q = c at hu
  have hqinf : ¬ IsOfFinOrder q := fun h =>
    hinf (hu ▸ (fundamentalGroupMulEquivOfPath δ).toMonoidHom.isOfFinOrder h)
  have hqn : (Subgroup.zpowers q).Normal := by
    have := hn.map (fundamentalGroupMulEquivOfPath δ).symm.toMonoidHom
      (fundamentalGroupMulEquivOfPath δ).symm.surjective
    rw [MonoidHom.map_zpowers, ← hu] at this
    simpa using this
  have hGmem : ∀ p : ↥(piece C z'), ((p : D.seam) : X) ∈ piece R.cut x := fun p =>
    (connectedComponentIn_subset _ _ (himg.le ⟨p, p.2, rfl⟩)).1
  let G : C(↥(piece C z'), ↥(piece R.cut x)) :=
    ⟨fun p => ⟨((p : D.seam) : X), hGmem p⟩, by fun_prop⟩
  obtain ⟨v, hv⟩ : ∃ v, FundamentalGroup.map G (pieceBase hz') v = q := by
    induction u using Path.Homotopic.Quotient.ind with | mk l => ?_
    have hl : ∀ t, (⟨((l t : ↥(piece R.cut x)) : X), (l t).2⟩ : D.seam) ∈ piece C z' := fun t => by
      obtain ⟨w, hw, e⟩ := himg.ge
        ((isPreconnected_range (f := fun t => ((l t : ↥(piece R.cut x)) : X))
          (continuous_subtype_val.comp (continuous_subtype_val.comp l.continuous))
          ).subset_connectedComponentIn ⟨0, congrArg (fun p : (Subtype.val ⁻¹' D.seam :
            Set ↥(piece R.cut x)) => ((p : ↥(piece R.cut x)) : X)) l.source⟩
          ((range_subset_iff (s := piece R.cut x ∩ D.seam)).2 fun t =>
            ⟨((l t : _) : ↥(piece R.cut x)).2, (l t).2⟩) ⟨t, rfl⟩)
      exact (Subtype.ext e : w = ⟨_, _⟩) ▸ hw
    let l' : Path (pieceBase hz') (pieceBase hz') :=
      ⟨⟨fun t => ⟨_, hl t⟩, by fun_prop⟩,
        Subtype.ext (Subtype.ext (congrArg (fun p : (Subtype.val ⁻¹' D.seam :
          Set ↥(piece R.cut x)) => ((p : ↥(piece R.cut x)) : X)) l.source)),
        Subtype.ext (Subtype.ext (congrArg (fun p : (Subtype.val ⁻¹' D.seam :
          Set ↥(piece R.cut x)) => ((p : ↥(piece R.cut x)) : X)) l.target))⟩
    exact ⟨FundamentalGroup.fromPath (qmk l'), rfl⟩
  set f := FundamentalGroup.map (subVal (piece C z')) (pieceBase hz')
  let jX : C(D.seam, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hJ : ∀ a, FundamentalGroup.map jX z' (f a) =
      FundamentalGroup.map (subVal (piece R.cut x)) zQ
        (FundamentalGroup.map G (pieceBase hz') a) := fun a =>
    ((Canon.fundamentalGroup_map_comp_apply jX (subVal (piece C z')) (pieceBase hz') a).symm).trans
      (Canon.fundamentalGroup_map_comp_apply (subVal (piece R.cut x)) G (pieceBase hz') a)
  have hconj : ∀ g, g * q * g⁻¹ = q ∨ g * q * g⁻¹ = q⁻¹ := fun g => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hqn.conj_mem q (Subgroup.mem_zpowers q) g)
    obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 (hqn.conj_mem q (Subgroup.mem_zpowers q) g⁻¹)
    have h1 : q ^ (k * l) = q ^ (1 : ℤ) := by
      rw [mul_comm, zpow_mul, hl, conj_zpow, hk, zpow_one]
      group
    rcases Int.eq_one_or_neg_one_of_mul_eq_one
      (injective_zpow_iff_not_isOfFinOrder.2 hqinf h1) with rfl | rfl
    exacts [.inl (by rw [← hk, zpow_one]), .inr (by rw [← hk, zpow_neg_one])]
  have ht1 : f v ≠ 1 := fun h => hqinf (by
    have h' := hJ v
    rw [h, map_one, hv] at h'
    rw [(R.isPi1Injective_piece x) zQ (h'.symm.trans (map_one _).symm)]
    exact IsOfFinOrder.one)
  rcases exists_annulus_or_torus_of_normal hint R.manifoldInterior_trace hz' hor2
      R.isPi1Injective_trace ht1 ⟨v, rfl⟩ (by
        rintro _ ⟨a, rfl⟩
        refine (hconj (FundamentalGroup.map G (pieceBase hz') a)).imp (fun h => hbi z' ?_)
          fun h => hbi z' ?_
        · rw [map_mul, map_mul, map_inv, hJ, hJ, hv, ← map_inv, ← map_mul, ← map_mul, h]
        · rw [map_mul, map_mul, map_inv, map_inv, hJ, hJ, hv, ← map_inv, ← map_mul, ← map_mul, h,
            map_inv]) with ⟨j, hj, hr, hends⟩ | ⟨-, ⟨τ⟩⟩
  · refine .inl ⟨jX.comp j, Subtype.val_injective.comp hj, ?_, fun p => ?_⟩
    · rw [← himg, ← hr]
      exact range_comp Subtype.val j
    · refine Iff.trans ⟨?_, ?_⟩ (hends p)
      · rintro ⟨⟨a, t⟩, ht, e⟩
        exact ⟨(⟨⟨a, (R.collar_mem_seam a t).1 (e ▸ (j p).2)⟩, a.2⟩, t), ht, Subtype.ext e⟩
      · rintro ⟨⟨a, t⟩, ht, e⟩
        exact ⟨(⟨((a : D.seam) : X), a.2⟩, t), ht, congrArg Subtype.val e⟩
  · exact .inr ⟨((Homeomorph.setCongr himg.symm).trans
      (IsEmbedding.subtypeVal.homeomorphImage _).symm).trans τ⟩

end ChamberTree

end LowDimensionalTopology.Chambers

end
