import Canon.Other.Proofs.Lemmas.Knot.GenericProjection
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.MeridianLinking
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LinkingHomTransport

/-!
# Every vector of integers is the linking vector of a loop

A link in general position has a meridian of each component, which links that component once and
no other, and an isotopy carries linking numbers along.

## Main results

* `Canon.Link.exists_angleHom_eq`
-/

noncomputable section

open Filter Topology

namespace Canon

namespace Link

variable (L : Link)

/-- Every vector of integers is given by the linking numbers of some loop with the components. -/
theorem exists_angleHom_eq (x : ↥L.complement) (v : Fin L.numComponents → ℤ) :
    ∃ γ : FundamentalGroup ↥L.complement x,
      (L.angleHom (L.complementMap x) (FundamentalGroup.map L.complementMap x γ)).toAdd = v := by
  classical
  let lk : FundamentalGroup ↥L.complement x →* Multiplicative (Fin L.numComponents → ℤ) :=
    (L.angleHom (L.complementMap x)).comp (FundamentalGroup.map L.complementMap x)
  suffices h : ∀ j, ∃ γ, (lk γ).toAdd = Pi.single j 1 by
    choose γ hγ using h
    refine ⟨(List.ofFn fun j => γ j ^ v j).prod, ?_⟩
    show (lk _).toAdd = v
    rw [map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_prod]
    funext k
    simp [Finset.sum_apply, hγ, Pi.single_apply]
  intro j
  obtain ⟨L', hiso, hgen⟩ := L.exists_isIsotopic_isGeneric
  obtain ⟨e, ψ, g, H⟩ := hiso.symm
  obtain ⟨x', hx'⟩ := L'.isPathConnected_upperRegion.nonempty
  set h := complementHomeomorph e ψ g H
  obtain ⟨D, hD⟩ := hgen.exists_isProjectionOf
  obtain ⟨V⟩ := hD.nonempty_visits
  obtain ⟨u, hu⟩ := (V.eventually_not_isDoublePoint (e.symm j) 0).exists
  set m := L'.meridian hx' hgen (e.symm j) u
  have hm : (L'.angleHom (L'.complementMap x')
      (FundamentalGroup.map L'.complementMap x' m)).toAdd = Pi.single (e.symm j) 1 :=
    angleHom_meridian hx' hgen (e.symm j) (V.exists_onlyUnder fun hd => hu hd.isDoublePoint)
  set m₁ := FundamentalGroup.map (h : C(↥L'.complement, ↥L.complement)) x' m
  have hm₁ : (L.angleHom (L.complementMap (h x'))
      (FundamentalGroup.map L.complementMap (h x') m₁)).toAdd = Pi.single j 1 := by
    funext k
    have key := IsLinkingHom.apply_isotopy e ψ g H (L'.isLinkingHom_angleHom x')
      (L.isLinkingHom_angleHom (h x')) m (e.symm k)
    rw [Equiv.apply_symm_apply, hm] at key
    exact key.trans (by simp [Pi.single_apply, e.symm.injective.eq_iff])
  have := isPathConnected_iff_pathConnectedSpace.1 L.isPathConnected_complement
  let a : Path (L.complementMap (h x')) (L.complementMap x) :=
    (PathConnectedSpace.somePath (h x') x).map L.complementMap.continuous
  obtain ⟨γ, hγ⟩ := (L.bijective_map_complementMap x).2
    (FundamentalGroup.fundamentalGroupMulEquivOfPath a
      (FundamentalGroup.map L.complementMap (h x') m₁))
  refine ⟨γ, ?_⟩
  show (L.angleHom (L.complementMap x) _).toAdd = _
  rw [hγ, L.angleHom_conj, hm₁]

end Link

end Canon
