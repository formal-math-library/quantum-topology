import Canon.Lemmas.Surface.OrientationCover
import Mathlib.Topology.SeparatedMap

/-!
# Continuous tangent fields on the orientation cover

Near each point of the orientation cover a continuous field of tangent vectors of the track
represents the orientation, and each fibre of the cover has two points.

## Main results

* `Surface.TrainTrack.OrientationCover.exists_continuous_lift`
* `Surface.TrainTrack.OrientationCover.natCard_fibre`
-/

open Filter Set Topology
open scoped Manifold InnerProductSpace

universe u

noncomputable section

/-- A map whose points over a common value are exchanged by a fixed-point-free map has two points
over each value it takes. -/
theorem Nat.card_preimage_eq_two {X Y : Type*} {f : X → Y} (hf : Function.Surjective f)
    {s : X → X} (hs : ∀ a, f (s a) = f a) (hne : ∀ a, s a ≠ a)
    (h : ∀ a b, f a = f b → b = a ∨ b = s a) (y : Y) : Nat.card (f ⁻¹' {y}) = 2 := by
  obtain ⟨a, rfl⟩ := hf y
  refine Nat.card_eq_two_iff.2 ⟨⟨a, rfl⟩, ⟨s a, hs a⟩,
    fun he => hne a (congrArg Subtype.val he).symm, eq_univ_of_forall fun b => ?_⟩
  rcases h a b.1 b.2.symm with hb | hb
  · exact Or.inl (Subtype.ext hb)
  · exact Or.inr (Subtype.ext hb)

namespace Surface.TrainTrack.OrientationCover

variable {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace ModelPlane S] [IsManifold (𝓡 2) 1 S] {τ : TrainTrack S}

/-- The orientation cover has two sheets. -/
theorem natCard_fibre (x : τ.carrier) : Nat.card ((proj : τ.OrientationCover → _) ⁻¹' {x}) = 2 :=
  Nat.card_preimage_eq_two proj_surjective proj_involution involution_ne
    (fun _ _ => eq_or_eq_involution) x

/-- Near each point the orientation cover has a continuous representing field of tangent
vectors. -/
theorem exists_continuous_lift (ξ : τ.OrientationCover) :
    ∃ V ∈ 𝓝 ξ, ∃ v : C(V, τ.tangentVectors), ∀ η : V, Quot.mk _ (v η) = (η : τ.OrientationCover) := by
  obtain ⟨W, u, w, hW, hxW, hWs, hwc, hw⟩ := τ.exists_direction (proj ξ).2
  set x : S := (proj ξ : S)
  let T := trivializationAt ModelPlane (TangentSpace (𝓡 2) : S → Type _) x
  have hcomp : ∀ {y : S}, y ∈ W → ∀ a : ModelPlane,
      tangentCoordChange (𝓡 2) y x y (toFibre x y a) = a := fun {y} hy a => by
    rw [toFibre, tangentCoordChange_comp (by simp [hWs hy]), tangentCoordChange_self]
    simp [hWs hy]
  have hne : ∀ {y : S}, y ∈ τ.carrier ∩ W → toFibre x y (w y) ≠ 0 := fun {y} hy h => by
    have := hcomp hy.2 (w y)
    rw [h, map_zero] at this
    simpa [← this] using (hw y hy).1
  let A : Set τ.OrientationCover := {η | (proj η : S) ∈ W}
  have hA : IsOpen A := hW.preimage (continuous_subtype_val.comp proj.continuous)
  have hfield : ∀ b : ℝ, b ≠ 0 → ∃ v : C(A, τ.tangentVectors), ∀ η : A,
      (v η).1.proj = proj η.1 ∧ ((v η).1.2 : ModelPlane) = b • toFibre x (proj η.1) (w (proj η.1)) := by
    intro b hb
    refine ⟨⟨fun η => ⟨⟨proj η.1, toFibre x (proj η.1) (b • w (proj η.1))⟩, (proj η.1).2, ?_, ?_⟩,
      Continuous.subtype_mk ?_ _⟩, fun η => ⟨rfl, map_smul _ _ _⟩⟩
    · rw [map_smul]
      exact smul_ne_zero hb (hne ⟨(proj η.1).2, η.2⟩)
    · rw [map_smul, isTangent_iff_mem_span (proj η.1).2 (hne ⟨(proj η.1).2, η.2⟩)
        (hw _ ⟨(proj η.1).2, η.2⟩).2]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · have hp : Continuous fun η : A => (proj η.1 : S) :=
        continuous_subtype_val.comp (proj.continuous.comp continuous_subtype_val)
      have hq : Continuous fun η : A => ((proj η.1 : S), b • w (proj η.1)) := hp.prodMk
        ((hwc.comp_continuous hp fun η => ⟨(proj η.1).2, η.2⟩).const_smul b)
      refine (T.continuousOn_symm.comp_continuous hq fun η => ⟨hWs η.2, trivial⟩).congr fun η => ?_
      refine T.injOn ?_ (hWs η.2) ?_
      · exact T.map_target (x := (_, _)) ⟨hWs η.2, trivial⟩
      · show T ⟨(proj η.1 : S), T.symm (proj η.1 : S) _⟩ = _
        rw [T.apply_mk_symm (hWs η.2)]
        exact Prod.ext rfl (hcomp η.2 _).symm
  obtain ⟨b, hb, hξ⟩ : ∃ b : ℝ, b ≠ 0 ∧ ∀ v : τ.tangentVectors, v.1.proj = x →
      (v.1.2 : ModelPlane) = b • toFibre x x (w x) → Quot.mk _ v = ξ := by
    obtain ⟨p, rfl⟩ := Quot.exists_rep ξ
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ((isTangent_iff_mem_span p.2.1
      (hne (y := x) ⟨p.2.1, hxW⟩) (hw x ⟨p.2.1, hxW⟩).2).1 p.2.2.2)
    have ha' : a • toFibre x x (w x) = (p.1.2 : ModelPlane) := ha
    refine ⟨a, fun h => p.2.2.1 (ha'.symm.trans (by rw [h]; exact zero_smul ℝ _)),
      fun v h1 h2 => mk_eq_mk_iff.2 ⟨h1, ?_⟩⟩
    rw [h2, ha']
    exact SameRay.refl _
  obtain ⟨v, hv⟩ := hfield b hb
  have hopen : IsOpen {η : A | Quot.mk _ (v η) = (η : τ.OrientationCover)} :=
    (isCoveringMap_proj.isLocalHomeomorph.isLocallyInjective).isOpen_eqLocus
      (continuous_quot_mk.comp v.continuous) continuous_subtype_val
      (funext fun η => Subtype.ext (hv η).1)
  refine ⟨_, (hA.isOpenMap_subtype_val _ hopen).mem_nhds
    ⟨⟨ξ, hxW⟩, hξ _ (hv _).1 (hv _).2, rfl⟩, ⟨fun η => v ⟨η.1, ?_⟩, ?_⟩, fun η => ?_⟩
  · obtain ⟨η', -, h⟩ := η.2
    exact h ▸ η'.2
  · exact v.continuous.comp (continuous_subtype_val.subtype_mk _)
  · obtain ⟨η', h', h⟩ := η.2
    show Quot.mk _ (v ⟨η.1, _⟩) = η.1
    simp only [← h]
    exact h'

end Surface.TrainTrack.OrientationCover
