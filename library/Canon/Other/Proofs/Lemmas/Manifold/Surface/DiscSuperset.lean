import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Topology.PolarDisc

/-!
# Compact sets in open simply connected surfaces lie in discs

In a simply connected surface without boundary that is not compact each compact set lies inside an
embedded disc: it has a planar neighbourhood, each boundary circle of which bounds a disc, and
filling in the holes one at a time must end with a disc around the whole, since a planar region
without holes is a sphere.

## Main results

* `Canon.HasPlaneCharts.exists_isDiscMap_superset`
-/

noncomputable section

open Complex Set Metric Function
open scoped Topology Real

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- In a simply connected space a map of the circle extends over the disc. -/
theorem exists_continuousOn_closedBall_eqOn_sphere [SimplyConnectedSpace X] {γ : ℂ → X}
    (hγ : ContinuousOn γ (sphere 0 1)) :
    ∃ F : ℂ → X, ContinuousOn F (closedBall 0 1) ∧ EqOn F γ (sphere 0 1) := by
  let e := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
  let c : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun u ↦ ⟨e u, by simp [Circle.norm_coe]⟩, by fun_prop⟩
  let R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, X) := ⟨fun v ↦ γ (e.symm v),
    hγ.comp_continuous (e.symm.continuous.comp continuous_subtype_val) fun v ↦ by
      simp⟩
  obtain ⟨F, hF⟩ := exists_disc_extension_of_nullhomotopic
    ((nullhomotopic_of_rim_homotopic_refl (R := R)
      (SimplyConnectedSpace.paths_homotopic _ _)).comp_left c)
  let G : ℂ → X := Function.extend
    (fun v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ e.symm v) F fun _ ↦ γ 1
  have hG : ∀ v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, G (e.symm v) = F v :=
    (e.symm.injective.comp Subtype.val_injective).extend_apply _ _
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, e z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun z hz ↦ by simpa using hz
  refine ⟨G, ?_, fun z hz ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (F.continuous.comp ((e.continuous.comp continuous_subtype_val).subtype_mk
      fun z : closedBall (0 : ℂ) 1 ↦ hmem z z.2)).congr fun z ↦ ?_
    exact (hG ⟨e z, hmem z z.2⟩).symm.trans (congrArg G (e.symm_apply_apply _))
  · have h := hG ⟨e z, hmem z (sphere_subset_closedBall hz)⟩
    simp only [e.symm_apply_apply] at h
    rw [h, show F ⟨e z, _⟩ = R (c ⟨z, hz⟩) from hF ⟨z, hz⟩ _]
    exact congrArg γ (e.symm_apply_apply z)

variable [T2Space X]

/-- The interior of an embedded closed disc lies in the image of the open disc. -/
theorem IsDiscMap.interior_image_subset {p : ℂ → X} (hp : IsDiscMap p) (hX : HasPlaneCharts X) :
    interior (p '' closedBall 0 1) ⊆ p '' ball 0 1 := fun x hx ↦ by
  obtain ⟨z, hz, rfl⟩ := interior_subset hx
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
  · exact mem_image_of_mem p (mem_ball_zero_iff.2 h)
  · exact absurd hx (hp.notMem_interior hX h)

/-- In a simply connected surface without boundary that is not compact, each compact set lies
inside an embedded disc. -/
theorem HasPlaneCharts.exists_isDiscMap_superset [SimplyConnectedSpace X] (hX : HasPlaneCharts X)
    (hnc : ¬ CompactSpace X) {C : Set X} (hC : IsCompact C) :
    ∃ p : ℂ → X, IsDiscMap p ∧ C ⊆ p '' ball 0 1 := by
  classical
  have := hX.locallyPathConnectedSpace
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  suffices key : ∀ n (K : Set X) (f : X → TwoSphere) (ι : Type) (_ : Finite ι)
      (g : ι → ℂ → TwoSphere), IsPlanarRegion K f g → Nat.card ι = n → K.Nonempty →
      ∃ p : ℂ → X, IsDiscMap p ∧ interior K ⊆ p '' ball 0 1 by
    choose q hq hqx using hX.exists_discMap
    obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun x ↦ interior (q x '' closedBall 0 1))
      (fun x ↦ isOpen_interior) fun x _ ↦ mem_iUnion.2 ⟨x, interior_maximal
        (image_mono ball_subset_closedBall) ((hq x).isOpen_image_ball hX)
        (image_mono (ball_subset_ball (by norm_num)) (hqx x))⟩
    let σ : ∀ x : X, Path x₀ x := fun x ↦ (PathConnectedSpace.joined x₀ x).somePath
    set C' : Set X := {x₀} ∪ ⋃ x ∈ t, (range (σ (q x 0)) ∪ q x '' closedBall 0 1)
    have hC'c : IsCompact C' := isCompact_singleton.union (t.finite_toSet.isCompact_biUnion
      fun x _ ↦ (isCompact_range (σ (q x 0)).continuous).union (hq x).isCompact_image)
    have hC'p : IsPreconnected C' := by
      refine isPreconnected_of_forall x₀ fun y hy ↦ ?_
      rcases hy with hy | hy
      · exact ⟨{x₀}, subset_union_left, rfl, hy, isPreconnected_singleton⟩
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
      exact ⟨_, (subset_biUnion_of_mem (u := fun x ↦ range (σ (q x 0)) ∪ q x '' closedBall 0 1)
          hx).trans subset_union_right, Or.inl ⟨0, (σ (q x 0)).source⟩, hyx,
        (isPreconnected_range (σ (q x 0)).continuous).union (q x 0) ⟨1, (σ (q x 0)).target⟩
          (mem_image_of_mem _ (mem_closedBall_self zero_le_one)) (hq x).isPreconnected_image⟩
    obtain ⟨K, ⟨f, ι, hι, g, hK⟩, hKC⟩ := exists_isPlanar_nhds hX .of_simplyConnected hC'c hC'p
      ⟨x₀, Or.inl rfl⟩
    obtain ⟨p, hp, hpK⟩ := key _ K f ι hι g hK rfl ⟨x₀, interior_subset (hKC (Or.inl rfl))⟩
    refine ⟨p, hp, fun y hy ↦ hpK (hKC (Or.inr ?_))⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
    exact mem_iUnion₂.2 ⟨x, hx, Or.inr (interior_subset hyx)⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K f ι _ g hK hn hne
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
  · have hclo : IsClopen K := isClopen_iff_frontier_eq_empty.2 (by rw [hK.frontier_eq hX]; simp)
    exact absurd (isCompact_univ_iff.1 (hclo.eq_univ hne ▸ hK.isCompact)) hnc
  obtain ⟨γ, hγc, hγi, hγim, -⟩ := hK.exists_circle_param i
  obtain ⟨F, hF, hFγ⟩ := exists_continuousOn_closedBall_eqOn_sphere hγc
  obtain ⟨D, hD, hDs⟩ := exists_isDiscMap_of_liftableMaps hX .of_simplyConnected hF
    (hγi.congr hFγ.symm)
  rw [hFγ.image_eq, hγim] at hDs
  rcases hK.exists_fill hX hD (hDs ▸ image_mono sphere_subset_closedBall) with
    h | ⟨T, f', ι', hι', g', hK', hlt⟩
  · exact ⟨D, hD, (interior_mono h).trans (hD.interior_image_subset hX)⟩
  · obtain ⟨p, hp, hpK⟩ := ih _ (hn ▸ hlt) _ f' ι' hι' g' hK' rfl (hne.mono subset_union_left)
    exact ⟨p, hp, (interior_mono subset_union_left).trans hpK⟩

end Canon

end
