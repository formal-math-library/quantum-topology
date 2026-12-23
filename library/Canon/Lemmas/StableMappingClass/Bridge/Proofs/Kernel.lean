/-
Mapping classes of a surface with one boundary circle are determined by their action on the
fundamental group.
-/
import Canon.Bridge.Proofs.Surface.StandardModelType
import Canon.Lemmas.StableMappingClass.Bridge.CollarStraightening
import Canon.Lemmas.StableMappingClass.Bridge.DiscStraightening
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.BoundaryMarking
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.BoundaryTwist
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.CentredIsotopy
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.RestrictIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Puncture

/-!
# Injectivity of the boundary action

On a surface of genus `g ≥ 2` with one boundary circle, a mapping class relative to the boundary
which acts trivially on the fundamental group at a boundary point is trivial.

Route: cap by a disc; the extended diffeomorphism is isotopic to the identity fixing the centre,
so the class is a power of the boundary twist; this acts by the power of the boundary class, which
is central only when it is trivial.

## Main results

* `StableMappingClass.injective_boundaryAction`, `StableMappingClass.injective_markedAction`.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff
open FundamentalGroup

noncomputable section

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {g : ℕ}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] [T2Space X] [CompactSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S}

omit [IsManifold (𝓡 2) ∞ X] in
/-- The extension of a diffeomorphism that is the identity near the boundary is the identity on an
open disc containing the closed capping disc. -/
theorem exists_radius_extendMap_eq (κ : QuantumRep.Capping S X 1) (f : nearFixing o) :
    ∃ R, 1 < R ∧ R ≤ 2 ∧ ∀ z, ‖z‖ < R →
      extendMap κ.map (f : S ≃ₜ S) (κ.disc 0 z) = κ.disc 0 z := by
  have hV : closedBall 0 1 ⊆
      κ.disc 0 ⁻¹' interior {y | extendMap κ.map (f : S ≃ₜ S) y = y} := by
    intro z hz
    rw [mem_preimage, mem_interior_iff_mem_nhds]
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hz | hz
    · exact extendMap_eventuallyEq_id_of_notMem κ.contMDiff_map.continuous _
        fun h => by rw [range_map_eq κ] at h; exact h ⟨z, mem_ball_zero_iff.2 hz, rfl⟩
    · obtain ⟨b, hb, hbz⟩ : κ.disc 0 z ∈ κ.map '' (𝓡∂ 2).boundary S :=
        image_boundary_eq κ ▸ mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz)
      rw [← hbz]
      exact extendMap_eventuallyEq_id_of_boundary κ.contMDiff_map.continuous κ.injective_map
        (f.2.2 b hb)
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    |>.exists_thickening_subset_open
      (isOpen_interior.preimage (κ.contMDiff_disc 0).continuous) hV
  rw [thickening_closedBall hδ zero_le_one] at hsub
  refine ⟨min (δ + 1) 2, lt_min (by linarith) one_lt_two, min_le_right _ _, fun z hz => ?_⟩
  exact interior_subset (s := {y | extendMap κ.map (f : S ≃ₜ S) y = y})
    (hsub (mem_ball_zero_iff.2 (hz.trans_le (min_le_left _ _))))

variable {o' : Manifold.Orientation (𝓡 2) X}

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡 2) ∞ X] in
/-- The extension of a diffeomorphism acting trivially at a boundary point acts trivially at the
centre of the capping disc. -/
theorem mapOfEq_centre_eq [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (κ : QuantumRep.Capping S X 1) (f : S ≃ₜ S) (F : X ≃ₜ X)
    (hFf : ∀ x, κ.map (f x) = F (κ.map x)) (hFd : ∀ z, ‖z‖ ≤ 1 → F (κ.disc 0 z) = κ.disc 0 z)
    {x : S} (hx : f x = x) (hxd : κ.disc 0 (Surface.circlePlane 1) = κ.map x)
    (h : ∀ a, mapOfEq (f : C(S, S)) hx a = a) (hp : F (κ.disc 0 0) = κ.disc 0 0)
    (a : FundamentalGroup X (κ.disc 0 0)) : mapOfEq (F : C(X, X)) hp a = a := by
  have hFx : F (κ.map x) = κ.map x := (hFf x).symm.trans (congrArg κ.map hx)
  let i : C(S, X) := ⟨κ.map, κ.contMDiff_map.continuous⟩
  have hsur : Surjective (FundamentalGroup.map i x) := fun b => by
    obtain ⟨-, hs⟩ := Canon.isPathConnected_compl_point_and_surjective (p := κ.disc 0 0)
      (by rw [Canon.manifoldInterior_eq_univ_of_chartedSpace (n := 2)]; exact mem_univ _)
    obtain ⟨c, hc⟩ := hs (toPunctured κ x) b
    obtain ⟨a, rfl⟩ := (bijective_map_toPunctured κ x).2 c
    refine ⟨a, ?_⟩
    rw [← hc, ← FundamentalGroup.map_comp_apply]
    rfl
  have hid : ∀ b, mapOfEq (F : C(X, X)) hFx b = b := fun b => by
    obtain ⟨a, rfl⟩ := hsur b
    have h2 := map_mapOfEq_of_semiconj i (f : C(S, S)) (F : C(X, X)) hFf hx hFx a
    rw [h] at h2
    exact h2.symm
  -- transport along a radius
  let w : Path (κ.disc 0 0) (κ.map x) :=
    (((Path.segment (0 : EuclideanSpace ℝ (Fin 2)) (Surface.circlePlane 1)).map
      (κ.contMDiff_disc 0).continuous).cast rfl hxd.symm)
  have hw : ∀ t, F (w t) = w t := fun t => hFd _ (by
    have h : Path.segment (0 : EuclideanSpace ℝ (Fin 2)) (Surface.circlePlane 1) t ∈
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      (convex_closedBall 0 1).segment_subset (mem_closedBall_self zero_le_one)
        (mem_closedBall_zero_iff.2 (Surface.norm_circlePlane 1).le)
        (by rw [← Path.range_segment]; exact mem_range_self t)
    exact mem_closedBall_zero_iff.1 h)
  refine (fundamentalGroupMulEquivOfPath w).injective ?_
  have hnat : ∀ {y y' : X} (δ : Path y y') (hy : F y = y) (hy' : F y' = y')
      (_ : ∀ t, F (δ t) = δ t) (c : FundamentalGroup X y),
      fundamentalGroupMulEquivOfPath δ (mapOfEq (F : C(X, X)) hy c) =
        mapOfEq (F : C(X, X)) hy' (fundamentalGroupMulEquivOfPath δ c) := by
    intro y y' δ hy hy' hδ c
    obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    simp only [fundamentalGroupMulEquivOfPath_apply, mapOfEq_apply,
      ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
      ← Path.Homotopic.Quotient.mk_trans, FundamentalGroup.toPath]
    refine congrArg _ (Path.ext (funext fun t => ?_))
    simp only [Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply, Path.symm_apply]
    split_ifs <;> first | rfl | exact (hδ _).symm
  rw [hnat w hp hFx hw a, hid]

/-- A diffeomorphism of genus at least two, the identity near the boundary and acting trivially at
a boundary point, has the trivial class. -/
theorem mk_eq_one_of_action_eq_one (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g) {x₀ : S}
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (f : nearFixing o)
    (hf : boundaryAction (o := o) hx₀ (QuotientGroup.mk ⟨f, nearFixing_le f.2⟩) = 1) :
    (QuotientGroup.mk ⟨f, nearFixing_le f.2⟩ : Surface.Mod o (∅ : Set S)) = 1 := by
  have hT := isOfType_closedModel g
  have := hT.connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2))
    (Canon.HandlebodyProfile.Surface g)
  have : PathConnectedSpace (Canon.HandlebodyProfile.Surface g) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := hT.t2Space
  obtain ⟨κ, hκ, hκx⟩ := exists_basedCapping o hS hx₀
  obtain ⟨c, hci, hcr, hc⟩ := exists_boundaryCircle κ
  have hcb : ∀ z, c z ∈ (𝓡∂ 2).boundary S := fun z => hcr ▸ mem_range_self z
  obtain rfl : c 1 = x₀ := κ.injective_map ((hc 1).trans hκx)
  set o' := QuantumRep.closedModelOrientation g
  set F := extendHom κ.contMDiff_map κ.injective_map κ.bijective_mfderiv_map hκ f with hF
  have hFf : ∀ x, κ.map ((f : S ≃ₜ S) x) =
      (F : Canon.HandlebodyProfile.Surface g ≃ₜ _) (κ.map x) :=
    fun x => (extendMap_apply κ.injective_map _ x).symm
  obtain ⟨R, hR1, hR2, hFR⟩ := exists_radius_extendMap_eq κ f
  have hp : (F : Canon.HandlebodyProfile.Surface g ≃ₜ _) (κ.disc 0 0) = κ.disc 0 0 :=
    hFR 0 (by simpa using zero_lt_one.trans hR1)
  have htriv := mapOfEq_centre_eq κ (f : S ≃ₜ S) (F : Canon.HandlebodyProfile.Surface g ≃ₜ _) hFf
    (fun z hz => hFR z (hz.trans_lt hR1)) (f.2.1.1.2 _ hx₀) hκx
    (fun a => by
      rw [← boundaryAction_mk_apply (o := o) hx₀ ⟨f, nearFixing_le f.2⟩ a, hf]
      rfl) hp
  have hiso := smoothIsotopicThrough_singleton_of_mapOfEq_eq ⟨o', hT⟩ hg F hp htriv
  obtain ⟨K, hK, hKs, hK0, hK1⟩ := hiso.symm
  have hK' := fun t => Surface.mem_diffeoGroup_singleton_iff.1 (hK t)
  obtain ⟨k, hk⟩ := exists_int_smoothIsotopicThrough_fixing (κ.contMDiff_disc 0)
    (κ.injective_disc 0) (κ.bijective_mfderiv_disc 0) K (fun t => (hK' t).1) hKs hK0
    (fun t => (hK' t).2) (zero_lt_one.trans hR1) hR2 (fun z hz => by rw [hK1]; exact hFR z hz)
  obtain ⟨L, hL, hLs, hL0, hL1⟩ := hk
  obtain ⟨fk, hfk, hfka⟩ := exists_boundaryTwist κ hκ c hc (hcb 1) k
  have hclass : (QuotientGroup.mk ⟨f, nearFixing_le f.2⟩ : Surface.Mod o (∅ : Set S)) =
      QuotientGroup.mk ⟨fk, nearFixing_le fk.2⟩ :=
    mk_eq_mk_of_isotopy_fixing_disc κ hκ L (fun t => (Subgroup.mem_inf.1 (hL t)).1) hLs
      (V := κ.disc 0 '' ball 0 R)
      ((IsOpenEmbedding.of_continuous_injective_isOpenMap (κ.contMDiff_disc 0).continuous
        (κ.injective_disc 0) (Manifold.isOpenMap_of_bijective_mfderiv
          ((κ.contMDiff_disc 0).of_le (by simp)) (κ.bijective_mfderiv_disc 0))).isOpenMap _
            isOpen_ball)
      (fun i z hz => ⟨z, mem_ball_zero_iff.2 (hz.trans_lt hR1), by rw [Subsingleton.elim i 0]⟩)
      (fun t y hy => (Subgroup.mem_inf.1 (hL t)).2 y hy) _ _
      (fun x => by rw [hL0, hK1]; exact hFf x) (fun x => by rw [hL1]; exact hfk x)
  have hz : circleClass c ^ k ∈ Subgroup.center (FundamentalGroup S (c 1)) := by
    refine Subgroup.mem_center_iff.2 fun a => ?_
    have h := hfka a
    rw [← hclass, hf, MulAut.one_apply] at h
    exact eq_mul_inv_iff_mul_eq.1 h
  rw [hS.center_fundamentalGroup_eq_bot (by omega) (c 1), Subgroup.mem_bot] at hz
  obtain ⟨μ, hμ⟩ := exists_marking_circleClass hS c hci hcb
  have hk0 : k = 0 := by
    by_contra hk
    have h2 := congrArg μ hz
    rw [map_zpow, μ.map_one, hμ] at h2
    exact Surface.surfaceRelator_ne_one (by omega) ((IsMulTorsionFree.zpow_eq_one_iff_left hk).1 h2)
  subst hk0
  rw [hclass]
  refine (congrArg QuotientGroup.mk (Subtype.ext (Homeomorph.ext fun x => κ.injective_map ?_)) :
    (QuotientGroup.mk ⟨fk, nearFixing_le fk.2⟩ : Surface.Mod o (∅ : Set S)) = QuotientGroup.mk 1)
  rw [show κ.map ((fk : S ≃ₜ S) x) = _ from hfk x, Int.cast_zero, swirl_zero (κ.injective_disc 0)]
  rfl

/-- **Injectivity of the boundary action.**  In genus at least two a mapping class relative to the
boundary circle is determined by its action on the fundamental group at a boundary point. -/
theorem injective_boundaryAction (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g) {x₀ : S}
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) : Injective (boundaryAction (o := o) hx₀) := by
  have := hS.t2Space
  refine (injective_iff_map_eq_one _).2 fun φ hφ => ?_
  obtain ⟨f, rfl⟩ := exists_mem_nearFixing_mk_eq φ
  exact mk_eq_one_of_action_eq_one hS hg hx₀ f hφ

/-- In any marking the action of mapping classes of genus at least two is injective. -/
theorem injective_markedAction (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g) {x₀ : S}
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) {G : Type*} [Group G] (μ : FundamentalGroup S x₀ ≃* G) :
    Injective (markedAction (o := o) hx₀ μ) :=
  (MulAut.congr μ).injective.comp (injective_boundaryAction hS hg hx₀)

end StableMappingClass
