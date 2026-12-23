import Canon.Bridge.Proofs.QuantumGroup.RepQ.Functor
import Canon.Lemmas.Links3.Proofs.QuantumGroup.WeightRep
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.CentralTwist
import Canon.Published3.QuantumGroup.CharacterLine

/-!
# One-dimensional representations of a quantum group, twice

A weight on which every simple coroot vanishes is the weight of a one-dimensional representation of
the quantum group. The proofs have their own form of this representation, as a weight representation
over any ring and as an integral representation over `ℤ[T, T⁻¹]`. The first is the official weight
representation. For the root datum of a connected reductive group `G` the second is the image of the
official object of `Rep_q(G)` under the functor `FreeLusztigRep.toRepQFd`.

## Main results

* `Published3.Links.CharacterLine.ofCanon_centralRepresentation`: the weight representations.
* `Published3.Links.CharacterLine.nonempty_iso_centralLine`: the integral representations.
-/

open CategoryTheory QuantumGroup
open scoped LaurentPolynomial

namespace Published3.Links.CharacterLine

/-- **The weight representations agree.** -/
theorem ofCanon_centralRepresentation {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I}
    (R : Canon.RootDatum D X) {S : Type} [CommRing S] (q : Sˣ) {χ : X}
    (hχ : ∀ i, R.coroot i χ = 0) :
    WeightRep.ofCanon (Canon.RepQFd.centralRepresentation R q χ hχ) =
      QuantumGroup.WeightRep.characterLine (RootDatum.coroot_root R) S q hχ :=
  rfl

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) {q : ℤ[T;T⁻¹]ˣ} {σ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]}
  [RingHomInvPair σ σ] {d : ℕ}
  (hq : Units.map (σ : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) q = Canon.rootVariable ^ d) {J X : Type}
  [AddCommGroup X] (eI : J ≃ I) (eX : X ≃+ Λ)

/-- **The integral representations agree.** -/
theorem nonempty_iso_centralLine {χ : X} (hχ : ∀ i, G.coroot i (eX χ) = 0) :
    Nonempty ((FreeLusztigRep.toRepQFd hq eI eX).obj
      (QuantumGroup.characterLine G ℤ[T;T⁻¹] q hχ) ≅
        Canon.RepQFd.centralLine (R := G.otherRootDatum eI eX) d fun j => hχ (eI j)) := by
  let V := (QuantumGroup.characterLine G ℤ[T;T⁻¹] q hχ).toWeightRepresentation hq eI eX
  let W := (Canon.RepQFd.centralLine (R := G.otherRootDatum eI eX) d fun j => hχ (eI j)).obj
  have hV (μ : X) (h : μ ≠ χ) : V.weightSpace μ = ⊥ :=
    (congrArg (Submodule.map (toTwisted σ ℤ[T;T⁻¹]).toLinearMap)
      (singleDegree_of_ne _ _ fun h' => h (eX.injective h'))).trans (Submodule.map_bot _)
  have hV' : V.weightSpace χ = ⊤ :=
    (congrArg (Submodule.map (toTwisted σ ℤ[T;T⁻¹]).toLinearMap)
      (singleDegree_self _ _ _)).trans (Submodule.map_top _ |>.trans (LinearEquiv.range _))
  have hW (μ : X) (h : μ ≠ χ) : W.weightSpace μ = ⊥ := singleDegree_of_ne _ _ h
  have hW' : W.weightSpace χ = ⊤ := singleDegree_self _ _ _
  have hE (i : J) : V.E i = 0 :=
    (congrArg (twistEnd σ) (LinearMap.ext (RestrictedUq.weightRep_E _ _ _ _ _ _ (eI i)
      one_ne_zero))).trans (map_zero _)
  have hF (i : J) : V.F i = 0 :=
    (congrArg (twistEnd σ) (LinearMap.ext (RestrictedUq.weightRep_F _ _ _ _ _ _ (eI i)
      one_ne_zero))).trans (map_zero _)
  let s : ℤ[T;T⁻¹] ≃ₛₗ[σ] ℤ[T;T⁻¹] :=
    { σ.toSemilinearMap with
      invFun := σ
      left_inv := fun _ => RingHomInvPair.comp_apply_eq
      right_inv := fun _ => RingHomInvPair.comp_apply_eq }
  let e : V.space ≃ₗ[ℤ[T;T⁻¹]] W.space := (toTwisted σ ℤ[T;T⁻¹]).symm.trans s
  refine ⟨ObjectProperty.isoMk _ (Canon.WeightRepresentation.isoOfLinearEquiv (V := V) (W := W) e
    (fun μ v hv => ?_) (fun μ w hw => ?_) (fun i v => ?_) fun i v => ?_)⟩
  · rcases eq_or_ne μ χ with rfl | h
    · exact hW' ▸ Submodule.mem_top
    · have h0 : v = 0 := (Submodule.mem_bot _).1 (hV μ h ▸ hv)
      rw [h0, map_zero]
      exact zero_mem _
  · rcases eq_or_ne μ χ with rfl | h
    · exact hV' ▸ Submodule.mem_top
    · have h0 : w = 0 := (Submodule.mem_bot _).1 (hW μ h ▸ hw)
      rw [h0, map_zero]
      exact zero_mem _
  · rw [hE, LinearMap.zero_apply, map_zero]
    rfl
  · rw [hF, LinearMap.zero_apply, map_zero]
    rfl

end Published3.Links.CharacterLine
