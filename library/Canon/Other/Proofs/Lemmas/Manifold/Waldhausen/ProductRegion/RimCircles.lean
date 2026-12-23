import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CircleDiscs
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Canon.Other.Proofs.Lemmas.Topology.SphereDegree
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible

/-!
# The circles of a clopen part of the common part of a crossing

A clopen part of a common part made of circles is a finite union of them. A circle that is open and
closed in a π₁-injective set is not null-homotopic in the space.

## Main results

* `Canon.Crossing.exists_homeomorph_circles`
* `Canon.IsPi1Injective.not_nullhomotopic_circle`
-/

noncomputable section

open Set Function Topology

namespace Canon

/-- A clopen part of the common part is homeomorphic to finitely many circles. -/
theorem Crossing.exists_homeomorph_circles {X : Type*} [TopologicalSpace X] [T2Space X]
    {S T O : Set X} (C : Crossing S T O) (hS : HasPlaneCharts (S ∩ O : Set X))
    (hcirc : ∀ p ∈ S ∩ T ∩ O,
      ∃ γ : C(Circle, X), Injective γ ∧ p ∈ range γ ∧ range γ ⊆ S ∩ T ∩ O)
    {A : Set (S ∩ T ∩ O : Set X)} (hA : IsClopen A) :
    ∃ n, Nonempty (Fin n × Circle ≃ₜ A) := by
  classical
  have hcov : ∀ p ∈ S ∩ T ∩ O, ∃ c ∈ circlesIn (S ∩ T ∩ O), p ∈ c := fun p hp =>
    let ⟨γ, hγ, hpγ, hγM⟩ := hcirc p hp
    ⟨_, ⟨γ, hγ, rfl, hγM⟩, hpγ⟩
  set F : Set (Set X) := {c ∈ circlesIn (S ∩ T ∩ O) | c ⊆ Subtype.val '' A}
  have : Finite F := ((C.finite_circlesIn hS hcov).subset fun c hc => hc.1).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin F
  choose γ hγi hγr hγM using fun c : F => c.2.1
  have hmem : ∀ (c : F) (u : Circle), γ c u ∈ Subtype.val '' A := fun c u =>
    c.2.2 ((hγr c).subset (mem_range_self u))
  have hM : ∀ (c : F) (u : Circle), γ c u ∈ S ∩ T ∩ O := fun c u => by
    obtain ⟨p, -, hp⟩ := hmem c u
    exact hp ▸ p.2
  let f : Fin n × Circle → A := fun q => ⟨⟨γ (e.symm q.1) q.2, hM _ _⟩, by
    obtain ⟨p, hp, he⟩ := hmem (e.symm q.1) q.2
    rwa [show (⟨_, hM (e.symm q.1) q.2⟩ : (S ∩ T ∩ O : Set X)) = p from Subtype.ext he.symm]⟩
  have hf : Continuous f := continuous_prod_of_discrete_left.2 fun i =>
    ((γ (e.symm i)).continuous.subtype_mk _).subtype_mk _
  have hbij : Bijective f := by
    refine ⟨fun ⟨i, u⟩ ⟨j, v⟩ h => ?_, fun ⟨p, hp⟩ => ?_⟩
    · have h' : γ (e.symm i) u = γ (e.symm j) v := congrArg (fun z : A => (z.1 : X)) h
      have hc : (e.symm i).1 = (e.symm j).1 := C.eq_of_mem_circlesIn hS (e.symm i).2.1
        (e.symm j).2.1 ((hγr _).subset (mem_range_self u))
        (h' ▸ (hγr _).subset (mem_range_self v))
      obtain rfl : i = j := e.symm.injective (Subtype.ext hc)
      exact Prod.ext rfl (hγi _ h')
    · obtain ⟨c, hc, hpc⟩ := hcov p p.2
      have hsub : c ⊆ S ∩ T ∩ O := let ⟨_, _, _, h⟩ := hc; h
      have hpre : IsPreconnected (Subtype.val ⁻¹' c : Set (S ∩ T ∩ O : Set X)) :=
        IsInducing.subtypeVal.isPreconnected_image.1 <| by
          rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
          exact isPreconnected_of_mem_circlesIn hc
      have hcA : c ⊆ Subtype.val '' A := fun y hy =>
        ⟨⟨y, hsub hy⟩, hpre.subset_isClopen hA ⟨p, hpc, hp⟩ (show y ∈ c from hy), rfl⟩
      obtain ⟨u, hu⟩ := (hγr ⟨c, hc, hcA⟩).symm.subset hpc
      exact ⟨(e ⟨c, hc, hcA⟩, u), Subtype.ext (Subtype.ext (by simp [f, hu]))⟩
  exact ⟨n, ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hf⟩⟩

/-- A circle that is open and closed in a π₁-injective set is not null-homotopic in the space. -/
theorem IsPi1Injective.not_nullhomotopic_circle {M : Type*} [TopologicalSpace M] [T2Space M]
    {A : Set M} (hA : IsPi1Injective A) {γ : C(Circle, M)} (hγ : Injective γ)
    (hsub : range γ ⊆ A) (hcl : IsClopen (Subtype.val ⁻¹' range γ : Set A)) :
    ¬ γ.Nullhomotopic := fun hn => by
  classical
  let γ' : C(Circle, A) := ⟨fun u => ⟨γ u, hsub ⟨u, rfl⟩⟩, γ.continuous.subtype_mk _⟩
  obtain ⟨x, ⟨H⟩⟩ : γ'.Nullhomotopic :=
    nullhomotopic_of_injective ⟨Subtype.val, continuous_subtype_val⟩ γ' (hA _) hn
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  -- the homotopy stays on the circle
  have hmem : ∀ q, (H q : M) ∈ range γ := fun q => by
    refine (isPreconnected_range H.continuous).subset_isClopen hcl ⟨H (0, 1), ⟨_, rfl⟩, ?_⟩
      (mem_range_self q)
    show (H (0, 1) : M) ∈ range γ
    rw [H.apply_zero]
    exact ⟨1, rfl⟩
  let e : Circle ≃ₜ range γ :=
    (γ.continuous.isClosedEmbedding hγ).isEmbedding.toHomeomorph
  have hx : (x : M) ∈ range γ := by
    have h1 := hmem (1, 1)
    rwa [H.apply_one] at h1
  have hid : (ContinuousMap.id Circle).Nullhomotopic := ⟨e.symm ⟨x, hx⟩, ⟨{
      toFun := fun q => e.symm ⟨H q, hmem q⟩
      continuous_toFun := e.symm.continuous.comp
        ((continuous_subtype_val.comp H.continuous).subtype_mk _)
      map_zero_left := fun u => e.symm_apply_eq.2 (Subtype.ext (by
        show (H (0, u) : M) = _
        rw [H.apply_zero]
        rfl))
      map_one_left := fun u => congrArg e.symm (Subtype.ext (by
        show (H (1, u) : M) = _
        rw [H.apply_one]
        rfl)) }⟩⟩
  exact not_nullhomotopic_id_sphere (E := ℂ) hid

end Canon

end
