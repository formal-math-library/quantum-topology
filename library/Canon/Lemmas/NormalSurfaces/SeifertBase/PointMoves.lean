/-
Moving points inside an open surface of a larger space.
-/
import Canon.Lemmas.Topology.SurfaceHomogeneous
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Moving points inside an open surface

In a Hausdorff space an open connected set with charts to the plane is homogeneous relative to its
complement: any finite family of distinct points of it is carried to another one by a
homeomorphism of the whole space fixing all points outside the set.  The moves are supported in
compact subsets of the surface, so they extend by the identity.

## Main results

* `NormalSurfaces.SeifertBase.exists_homeomorph_comp_eq`.

This file contains auxiliary lemmas only.
-/

open Set Topology

namespace NormalSurfaces.SeifertBase

variable {X : Type*} [TopologicalSpace X] [T2Space X] {O : Set X}

/-- A homeomorphism of an open set that moves a compact part only extends by the identity. -/
theorem exists_homeomorph_extend (hO : IsOpen O) {K : Set O} (hK : IsCompact K) (h : O ≃ₜ O)
    (hfix : ∀ y ∉ K, h y = y) :
    ∃ h' : X ≃ₜ X, (∀ y : O, h' y = h y) ∧ EqOn h' id Oᶜ := by
  classical
  have hK' : IsClosed (Subtype.val '' K) := (hK.image continuous_subtype_val).isClosed
  let ext : (O ≃ₜ O) → X → X := fun g x => if hx : x ∈ O then g ⟨x, hx⟩ else x
  have hmem : ∀ (g : O ≃ₜ O) (y : O), ext g y = g y := fun g y => by simp [ext, y.2]
  have hout : ∀ (g : O ≃ₜ O), EqOn (ext g) id Oᶜ := fun g x hx => by
    simp [ext, show x ∉ O from hx]
  have hc : ∀ g : O ≃ₜ O, (∀ y ∉ K, g y = y) → Continuous (ext g) := fun g hg => by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ O
    · refine (hO.continuousOn_iff.1 ?_ hx)
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp g.continuous).congr fun y => (hmem g y).symm
    · refine (continuousAt_id (x := x)).congr ?_
      filter_upwards [hK'.isOpen_compl.mem_nhds fun ⟨y, _, hy⟩ => hx (hy ▸ y.2)] with z hz
      by_cases hzO : z ∈ O
      · exact ((hmem g ⟨z, hzO⟩).trans (congrArg Subtype.val
          (hg ⟨z, hzO⟩ fun hk => hz ⟨_, hk, rfl⟩))).symm
      · exact (hout g hzO).symm
  have hsymm : ∀ y ∉ K, h.symm y = y := fun y hy => by
    conv_lhs => rw [← hfix y hy]
    exact h.symm_apply_apply y
  have hinv : ∀ g : O ≃ₜ O, ∀ x, ext g.symm (ext g x) = x := fun g x => by
    by_cases hx : x ∈ O
    · rw [show ext g x = g ⟨x, hx⟩ from hmem g ⟨x, hx⟩, hmem, g.symm_apply_apply]
    · rw [hout g hx]
      exact hout g.symm hx
  exact ⟨⟨⟨ext h, ext h.symm, hinv h, fun x => by simpa using hinv h.symm x⟩,
    hc h hfix, hc h.symm hsymm⟩, hmem h, hout h⟩

variable [ChartedSpace ℂ O]

/-- One point of the surface is moved to another one, fixing a finite set and what is outside. -/
theorem exists_homeomorph_apply_eq (hO : IsOpen O) (hconn : IsPreconnected O) {F : Set X}
    (hF : F.Finite) {a b : X} (ha : a ∈ O) (haF : a ∉ F) (hb : b ∈ O) (hbF : b ∉ F) :
    ∃ h : X ≃ₜ X, EqOn h id (Oᶜ ∪ F) ∧ h a = b := by
  have : PreconnectedSpace O := Subtype.preconnectedSpace hconn
  have : LocallyPathConnectedSpace O := ChartedSpace.locallyPathConnectedSpace ℂ O
  have : LocallyCompactSpace O := ChartedSpace.locallyCompactSpace ℂ O
  have hF' : (Subtype.val ⁻¹' F : Set O).Finite := hF.preimage Subtype.val_injective.injOn
  set U : Set O := univ \ Subtype.val ⁻¹' F
  have hU : IsOpen U := isOpen_univ.sdiff hF'.isClosed
  have hUc : IsPreconnected U :=
    SurfaceHomogeneous.isPreconnected_diff_finite isOpen_univ isPreconnected_univ hF'
  have hUp : IsPathConnected U := (hU.isConnected_iff_isPathConnected).1
    ⟨⟨⟨a, ha⟩, mem_univ _, haF⟩, hUc⟩
  obtain ⟨γ, hγ⟩ := hUp.joinedIn ⟨a, ha⟩ ⟨mem_univ _, haF⟩ ⟨b, hb⟩ ⟨mem_univ _, hbF⟩
  obtain ⟨K, hK, hγK, hKU⟩ := exists_compact_between (isCompact_range γ.continuous) hU
    (range_subset_iff.2 hγ)
  set W := connectedComponentIn (interior K) ⟨a, ha⟩
  have hmem : range γ ⊆ W := (isPreconnected_range γ.continuous).subset_connectedComponentIn
    ⟨0, γ.source⟩ hγK
  obtain ⟨h, -, hfix, hab⟩ := SurfaceHomogeneous.exists_homeo_apply_eq (W := W)
    isOpen_interior.connectedComponentIn isPreconnected_connectedComponentIn
    (hmem ⟨0, γ.source⟩) (hmem ⟨1, γ.target⟩)
  have hsub : W ⊆ K := (connectedComponentIn_subset _ _).trans interior_subset
  obtain ⟨h', hh', hout⟩ := exists_homeomorph_extend hO hK h fun y hy =>
    hfix y fun hw => hy (hsub hw)
  refine ⟨h', ?_, (hh' ⟨a, ha⟩).trans (congrArg Subtype.val hab)⟩
  rintro x (hx | hx)
  · exact hout hx
  · by_cases hxO : x ∈ O
    · exact (hh' ⟨x, hxO⟩).trans (congrArg Subtype.val
        (hfix _ fun hw => (hKU (hsub hw)).2 hx))
    · exact hout hxO

/-- **Distinct points of an open surface are moved onto others**, fixing what is outside. -/
theorem exists_homeomorph_comp_eq (hO : IsOpen O) (hconn : IsPreconnected O) {n : ℕ}
    {a b : Fin n → X} (ha : Function.Injective a) (hb : Function.Injective b)
    (haO : ∀ i, a i ∈ O) (hbO : ∀ i, b i ∈ O) :
    ∃ h : X ≃ₜ X, EqOn h id Oᶜ ∧ ∀ i, h (a i) = b i := by
  induction n with
  | zero => exact ⟨Homeomorph.refl X, fun _ _ => rfl, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨h, hh, he⟩ := ih (a := a ∘ Fin.castSucc) (b := b ∘ Fin.castSucc)
      (ha.comp (Fin.castSucc_injective n)) (hb.comp (Fin.castSucc_injective n))
      (fun i => haO _) fun i => hbO _
    have hin : h (a (Fin.last n)) ∈ O := by
      by_contra hc
      exact hc ((h.injective (hh hc) : h (a (Fin.last n)) = a (Fin.last n)).symm ▸ haO _)
    have hne : ∀ x, x ∈ range (b ∘ Fin.castSucc) → x ≠ h (a (Fin.last n)) := by
      rintro _ ⟨i, rfl⟩ e
      rw [← he i] at e
      exact (Fin.castSucc_lt_last i).ne (ha (h.injective e))
    obtain ⟨g, hg, hga⟩ := exists_homeomorph_apply_eq hO hconn
      (finite_range (b ∘ Fin.castSucc)) hin (fun hc => hne _ hc rfl) (hbO (Fin.last n))
      (by rintro ⟨i, hi⟩; exact (Fin.castSucc_lt_last i).ne (hb hi))
    refine ⟨h.trans g, fun x hx => ?_, Fin.lastCases hga fun i => ?_⟩
    · show g (h x) = x
      rw [hh hx]
      exact hg (.inl hx)
    · show g (h (a i.castSucc)) = b i.castSucc
      rw [show h (a i.castSucc) = b i.castSucc from he i]
      exact hg (.inr ⟨i, rfl⟩)

end NormalSurfaces.SeifertBase
