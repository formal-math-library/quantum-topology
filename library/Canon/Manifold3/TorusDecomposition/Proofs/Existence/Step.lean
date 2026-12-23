/-
A smooth band about an inner torus of a piece that is not geometrically atoroidal.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Nesting
import Canon.Manifold3.TorusDecomposition.Proofs.Parallel
import Canon.Other.Proofs.Lemmas.Topology.Shrinking

/-!
# One step of the iteration

A piece of a family of bands that is not geometrically atoroidal has an inner torus parallel to no
component of its boundary.  After a homeomorphism supported in the interior of the piece it has a
smooth collar there, and this collar is a band that can be added to the family, the old bands
being widened slightly.

## Main definitions

* `NormalSurfaces.TorusUniqueness.BandFamily.Step`: such a new band.
* `NormalSurfaces.TorusUniqueness.BandFamily.Step.next`: the family with it.

## Main results

* `NormalSurfaces.TorusUniqueness.BandFamily.exists_step_of_not_isParallelBy`: a bad torus gives
  a step near it.
* `NormalSurfaces.TorusUniqueness.BandFamily.exists_step`: a bad piece gives a step.
* `NormalSurfaces.TorusUniqueness.isPi1Injective_image_val`: injectivity in stages.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness

set_option quotPrecheck false in
/-- An injective part of an injective subset is injective in the space. -/
theorem isPi1Injective_image_val {X : Type*} [TopologicalSpace X] {P : Set X}
    (hP : Canon.IsPi1Injective P) {F : Set P} (hF : Canon.IsPi1Injective F) :
    Canon.IsPi1Injective (Subtype.val '' F) := fun y => by
  let ι : C(P, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let φ : F ≃ₜ ↥(Subtype.val '' F) := IsEmbedding.subtypeVal.homeomorphImage F
  let a : C(↥(Subtype.val '' F), F) := φ.symm
  let b : C(F, P) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcomp : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Subtype.val '' F), X)) =
      ι.comp (b.comp a) :=
    ContinuousMap.ext fun z => (congrArg Subtype.val (φ.apply_symm_apply z)).symm
  have key : Injective (FundamentalGroup.map (ι.comp (b.comp a)) y) := by
    intro u v huv
    simp only [Canon.fundamentalGroup_map_comp_apply] at huv
    exact (Canon.fundamentalGroup_map_bijective_of_homeomorph φ.symm y).1 (hF _ (hP _ huv))
  generalize hj : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Subtype.val '' F), X)) = j
  obtain rfl := hj.symm.trans hcomp
  exact key

namespace BandFamily

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A new band inside a piece, about an inner torus that is parallel to no component of the
boundary of the piece, and a widening of the old bands that leaves room for it. -/
structure Step (S : BandFamily M) where
  /-- The widening of the old bands. -/
  h : Widening
  /-- A point of the piece. -/
  x : M
  mem_cut : x ∈ S.cut
  /-- The new band. -/
  e : (Circle × Circle) × ℝ → M
  isOpenEmbedding : IsOpenEmbedding e
  isLocalDiffeomorphAt : ∀ p, IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ e p
  range_subset_interior : range e ⊆ (𝓡∂ 3).interior M
  range_subset_piece : range e ⊆ S.piece x
  disjoint : ∀ i, Disjoint (range ((S.widen h).band i)) (range e)
  isInnerTorus : IsInnerTorus (Subtype.val ⁻¹' range (fun k => e (k, 0)) : Set ↥(S.piece x))
  not_isParallelBy : ∀ b ∈ Canon.manifoldBoundary 3 ↥(S.piece x), ∀ W,
    ¬ IsParallelBy (Subtype.val ⁻¹' range (fun k => e (k, 0)) : Set ↥(S.piece x))
      (connectedComponentIn (Canon.manifoldBoundary 3 ↥(S.piece x)) b) W

variable [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [SecondCountableTopology M] {S : BandFamily M}
  (s : S.Step)

theorem Step.isPi1Injective : Canon.IsPi1Injective (range fun k => s.e (k, 0)) := by
  have h := isPi1Injective_image_val (S.isPi1Injective_piece s.x) s.isInnerTorus.2
  have hsub : (range fun k => s.e (k, 0)) ⊆ S.piece s.x :=
    (range_comp_subset_range (fun k => (k, (0 : ℝ))) s.e).trans s.range_subset_piece
  rwa [Subtype.image_preimage_coe, inter_eq_right.2 hsub] at h

/-- The family after the step. -/
def Step.next : BandFamily M :=
  (S.widen s.h).snoc s.e s.isOpenEmbedding s.isLocalDiffeomorphAt s.range_subset_interior
    s.isPi1Injective s.disjoint

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [SecondCountableTopology M] in
theorem Step.range_subset_cut : range s.e ⊆ (S.widen s.h).cut := fun y hy =>
  (S.mem_cut_widen_iff s.h).2 fun i p hp => not_lt.1 fun hlt => by
    obtain ⟨t, -, ht⟩ := s.h.exists_apply_eq hlt
    refine disjoint_left.1 (s.disjoint i) ⟨(p.1, t), ?_⟩ hy
    show S.band i (p.1, s.h.toFun t) = y
    rw [ht, Prod.mk.eta, hp]

theorem Step.cut_next_subset : s.next.cut ⊆ S.cut \ S.ends :=
  ((S.widen s.h).cut_snoc_subset).trans (S.cut_widen_subset s.h)

theorem Step.piece_next_subset (y : M) : s.next.piece y ⊆ S.piece y :=
  connectedComponentIn_mono y fun _ hz => (s.cut_next_subset hz).1

omit s in
/-- **A torus parallel to no boundary component gives a step**, with its band inside a given
collar of the torus. -/
theorem exists_step_of_not_isParallelBy [CompactSpace M] {x : M} (hx : x ∈ S.cut) :
    ∀ {cF : (Circle × Circle) × ℝ → ↥(S.piece x)}, IsOpenEmbedding cF →
      range cF ⊆ Canon.manifoldInterior 3 ↥(S.piece x) → ∀ {F : Set ↥(S.piece x)},
      range (fun k => cF (k, 0)) = F → Canon.IsPi1Injective F →
      (∀ b ∈ Canon.manifoldBoundary 3 ↥(S.piece x), ∀ W,
        ¬ IsParallelBy F (connectedComponentIn (Canon.manifoldBoundary 3 ↥(S.piece x)) b) W) →
      ∃ s : S.Step, s.x = x ∧ range s.e ⊆ Subtype.val '' range cF := by
  set P := S.piece x
  intro cF hcF hcFi F hcFr hFi hnp
  -- the collar in the manifold
  have hoff : ∀ p, (cF p : M) ∉ S.ends ∧ (cF p : M) ∉ (𝓡∂ 3).boundary M := fun p => by
    have h : cF p ∉ Canon.manifoldBoundary 3 ↥P := fun h => h (hcFi ⟨p, rfl⟩)
    rw [S.manifoldBoundary_piece hx] at h
    exact not_or.1 h
  let d : (Circle × Circle) × ℝ → M := fun p => cF p
  have hd : IsOpenEmbedding d := by
    refine ⟨IsEmbedding.subtypeVal.comp hcF.isEmbedding, isOpen_iff_mem_nhds.2 ?_⟩
    rintro _ ⟨p, rfl⟩
    obtain ⟨O, hO, hOr⟩ := isOpen_induced_iff.1 hcF.isOpen_range
    refine Filter.mem_of_superset (Filter.inter_mem
      (hO.mem_nhds (hOr.superset (mem_range_self p) :))
      (S.mem_nhds_piece hx (cF p).2 (hoff p).1)) fun z hz => ?_
    obtain ⟨q, hq⟩ := (hOr.subset (show (⟨z, hz.2⟩ : P) ∈ Subtype.val ⁻¹' O from hz.1))
    exact ⟨q, congrArg Subtype.val hq⟩
  obtain ⟨N, _, _, _, _, κ, hκd, hκo, hκr⟩ := Canon.exists_interiorManifold_of_equiv
    (𝓡∂ 3) M (E' := EuclideanSpace ℝ (Fin 3)) (ContinuousLinearEquiv.refl ℝ _)
  have hdκ : ∀ p, ∃ z, κ z = d p := fun p => by
    have : d p ∈ (𝓡∂ 3).interior M := by
      rw [← ModelWithCorners.compl_boundary]
      exact (hoff p).2
    exact hκr.superset this
  choose dN hdN using hdκ
  have hdNo : IsOpenEmbedding dN :=
    IsOpenEmbedding.of_comp dN hκo (by rwa [show κ ∘ dN = d from funext hdN])
  obtain ⟨Ψ, eN, K, hK, hKd, hΨK, heN, heNd, heNK, heN0⟩ := exists_smooth_collar hdNo
  obtain ⟨ψ, hψ, hψK⟩ := Canon.exists_homeomorph_extend hκo Ψ hK fun z hz => hΨK hz
  have hK' : IsCompact (κ '' K) := hK.image hκo.continuous
  have hK'd : κ '' K ⊆ range d := image_subset_iff.2 fun z hz => by
    obtain ⟨p, rfl⟩ := hKd hz
    exact ⟨p, (hdN p).symm⟩
  have hK'P : κ '' K ⊆ P := hK'd.trans (range_subset_iff.2 fun p => (cF p).2)
  have hK'e : ∀ z ∈ κ '' K, z ∉ S.ends := fun z hz => by
    obtain ⟨p, rfl⟩ := hK'd hz
    exact (hoff p).1
  -- the room beside the old bands
  obtain ⟨a, ha, hroom⟩ : ∃ a, 1 < a ∧ ∀ i q, |q.2| ≤ a → S.band i q ∉ κ '' K := by
    set C : Set ℝ := ⋃ i, (fun q : (Circle × Circle) × ℝ => |q.2|) ''
      ((univ ×ˢ Icc (-2 : ℝ) 2) ∩ S.band i ⁻¹' (κ '' K))
    have hC : IsClosed C := isClosed_iUnion_of_finite fun i =>
      (((isCompact_univ.prod isCompact_Icc).inter_right
        (hK'.isClosed.preimage (S.isOpenEmbedding i).continuous)).image
          (continuous_snd.abs)).isClosed
    have h1 : ∀ i (q : (Circle × Circle) × ℝ), |q.2| ≤ 1 → S.band i q ∉ κ '' K := fun i q hq hqK =>
        by
      have h1q : 1 ≤ |q.2| := S.mem_cut_iff.1 (S.piece_subset x (hK'P hqK)) i q rfl
      refine hK'e _ hqK (mem_iUnion.2 ⟨i, q, ?_, rfl⟩)
      exact (abs_eq zero_le_one).1 (le_antisymm hq h1q)
    have hC1 : (1 : ℝ) ∉ C := fun h => by
      obtain ⟨i, q, hq, hq1⟩ := mem_iUnion.1 h
      exact h1 i q hq1.le hq.2
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hC.isOpen_compl 1 hC1
    refine ⟨min 2 (1 + δ / 2), lt_min one_lt_two (by linarith), fun i q hq hqK => ?_⟩
    have hgt : 1 < |q.2| := not_le.1 fun hle => h1 i q hle hqK
    refine hball (Metric.mem_ball.2 ?_) (mem_iUnion.2 ⟨i, q,
      ⟨⟨mem_univ _, abs_le.1 (hq.trans (min_le_left _ _))⟩, hqK⟩, rfl⟩)
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hgt)]
    linarith [hq.trans (min_le_right _ _)]
  obtain ⟨h, hh⟩ := exists_widening ha
  -- the homeomorphism of the piece
  have hψP : ∀ z, z ∈ P ↔ ψ z ∈ P := fun z => by
    by_cases hz : z ∈ κ '' K
    · refine iff_of_true (hK'P hz) (hK'P (by_contra fun hn => ?_))
      exact hn ((ψ.injective (hψK _ hn)).symm ▸ hz)
    · rw [hψK z hz]
  let Φ : P ≃ₜ P := ψ.subtype hψP
  let e : (Circle × Circle) × ℝ → M := κ ∘ eN
  have heK : range e ⊆ κ '' K := range_subset_iff.2 fun p => ⟨_, heNK ⟨p, rfl⟩, rfl⟩
  have hmid : (Subtype.val ⁻¹' range (fun k => e (k, 0)) : Set P) = Φ '' F := by
    rw [← hcFr, ← range_comp]
    ext z
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, Subtype.ext ?_⟩
      show ψ (d (k, 0)) = z
      rw [← hdN, hψ, ← heN0]
      exact hk
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      show κ (eN (k, 0)) = ψ (d (k, 0))
      rw [← hdN, hψ, heN0]
  have heo : IsOpenEmbedding e := hκo.comp heN
  have heP : range e ⊆ P := heK.trans hK'P
  refine ⟨({
    h := h
    x := x
    mem_cut := hx
    e := e
    isOpenEmbedding := heo
    isLocalDiffeomorphAt := fun p => (heNd p).comp (K := 𝓡∂ 3) (P := M) (hκd _)
    range_subset_interior := hκr ▸ range_comp_subset_range eN κ
    range_subset_piece := heP
    disjoint := fun i => disjoint_left.2 ?_
    isInnerTorus := ?_
    not_isParallelBy := fun b hb W hW => ?_ } : S.Step), rfl, ?_⟩
  · rintro _ ⟨p, rfl⟩ hp
    exact hroom i (p.1, h.toFun p.2) (hh p.2).le (heK hp)
  · refine ⟨⟨fun p => ⟨e p, heP ⟨p, rfl⟩⟩, IsOpenEmbedding.of_continuous_injective_isOpenMap
      (heo.continuous.subtype_mk _) (fun p q hpq => heo.injective (congrArg Subtype.val hpq))
      (fun W hW => ?_), ?_, ?_⟩, hmid ▸ hFi.image Φ⟩
    · refine isOpen_induced_iff.2 ⟨e '' W, heo.isOpenMap W hW, ?_⟩
      ext z
      exact ⟨fun ⟨w, hw, hwz⟩ => ⟨w, hw, Subtype.ext hwz⟩,
        fun ⟨w, hw, hwz⟩ => ⟨w, hw, congrArg Subtype.val hwz⟩⟩
    · refine range_subset_iff.2 fun p => by_contra fun hn => ?_
      have hb' : (⟨e p, heP ⟨p, rfl⟩⟩ : P) ∈ Canon.manifoldBoundary 3 ↥P := hn
      rw [S.manifoldBoundary_piece hx] at hb'
      obtain ⟨q, hq⟩ := hK'd (heK ⟨p, rfl⟩)
      exact hb'.elim (fun he => (hoff q).1 (show d q ∈ S.ends by rwa [hq]))
        fun he => (hoff q).2 (show d q ∈ (𝓡∂ 3).boundary M by rwa [hq])
    · ext z
      exact ⟨fun ⟨k, hk⟩ => ⟨k, congrArg Subtype.val hk⟩, fun ⟨k, hk⟩ => ⟨k, Subtype.ext hk⟩⟩
  · have hfix : ∀ z ∈ Canon.manifoldBoundary 3 ↥P, Φ.symm z = z := fun z hz => by
      rw [S.manifoldBoundary_piece hx] at hz
      refine Φ.symm_apply_eq.2 (Subtype.ext (hψK z fun hzK => ?_).symm)
      obtain ⟨q, hq⟩ := hK'd hzK
      exact hz.elim (fun he => (hoff q).1 (show d q ∈ S.ends by rwa [hq]))
        fun he => (hoff q).2 (show d q ∈ (𝓡∂ 3).boundary M by rwa [hq])
    refine hnp b hb (Φ.symm '' W) ?_
    have h' := (hmid ▸ hW).image Φ.symm.isEmbedding
    have hC : EqOn Φ.symm id (connectedComponentIn (Canon.manifoldBoundary 3 ↥P) b) :=
      fun z hz => hfix z (connectedComponentIn_subset _ _ hz)
    rwa [← image_comp, Φ.symm_comp_self, image_id, hC.image_eq, image_id] at h'
  · refine heK.trans fun z hz => ?_
    obtain ⟨p, rfl⟩ := hK'd hz
    exact ⟨cF p, mem_range_self p, rfl⟩

omit s in
/-- **A piece that is not geometrically atoroidal gives a step.** -/
theorem exists_step [CompactSpace M] {x : M} (hx : x ∈ S.cut)
    (hbad : ¬ IsGeomAtoroidal ↥(S.piece x)) : ∃ s : S.Step, s.x = x := by
  simp only [IsGeomAtoroidal, not_forall, not_exists, not_and] at hbad
  obtain ⟨F, ⟨⟨cF, hcF, hcFi, hcFr⟩, hFi⟩, hnp⟩ := hbad
  obtain ⟨s, hs, -⟩ := exists_step_of_not_isParallelBy hx hcF hcFi hcFr hFi hnp
  exact ⟨s, hs⟩

end BandFamily

end NormalSurfaces.TorusUniqueness

end
