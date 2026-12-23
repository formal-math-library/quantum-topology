import Canon.Lemmas.MainEquivalence.Groups.IsogenyCoweights

/-!
# Isogenies to simply connected groups

## Main results

* `MainEquivalence.IsIsogeny.closure_positiveCoroots`: a connected reductive group with an isogeny
  to a simply connected one is simply connected.
-/

open HopfAlgebra

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [ConnectedSpace (PrimeSpectrum H)]

/-- **A group isogenous to a simply connected one is simply connected**: its positive coroots
generate the cocharacters. -/
theorem IsIsogeny.closure_positiveCoroots {H' : Type u} [CommRing H'] [HopfAlgebra k H']
    [ConnectedSpace (PrimeSpectrum H')] {Λ' : Type u} [AddCommGroup Λ'] [Module.Free ℤ Λ']
    [Module.Finite ℤ Λ'] (h : IsReductive k H) (h' : IsReductive k H') {P : Pinning k H Λ}
    {P' : Pinning k H' Λ'} {φ : H →ₐc[k] H'} {f : Λ →+ Λ'} (hφ : IsIsogeny P' P φ f)
    (hP : AddSubgroup.closure P.positiveCoroots = ⊤) :
    AddSubgroup.closure P'.positiveCoroots = ⊤ := by
  have := h.1
  have := h'.1
  let F : (Λ' →+ ℤ) →+ Λ →+ ℤ := AddMonoidHom.compHom.flip f
  refine top_unique fun l _ => ?_
  obtain ⟨m, hm, hml⟩ : F l ∈ (AddSubgroup.closure P'.positiveCoroots).map F := by
    rw [AddMonoidHom.map_closure, show F '' _ = _ from hφ.image_positiveCoroots h' h, hP]
    trivial
  exact hφ.injective_comp hml ▸ hm

end MainEquivalence
