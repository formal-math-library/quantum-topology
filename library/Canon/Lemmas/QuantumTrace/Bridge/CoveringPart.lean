/-
Two universal covers of one space with cusps: the comparison of covers, groups and cusps.
-/
import Canon.FareySet.IdealTriangulation
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Covering.Equivariant

/-!
# Comparing two universal covers with cusps

Let `p : X → S` and `p' : X' → S` be quotient covering maps for groups `G` and `G'`, the spaces
`X` and `X'` being simply connected and locally path-connected.  Then `X` and `X'` are
homeomorphic over `S`, and a homeomorphism over `S` carries the action of `G` to that of `G'`
along an isomorphism of groups.  If in addition each of the two covers has a family of cusp
filters (proper, pairwise disjoint, each with a basis of connected sets, leaving the compact sets
of `S`, and exhausting the ends of this kind), the homeomorphism carries the cusps of `X` to
those of `X'` along a bijection, equivariantly.

## Main statements

* `IsQuotientCoveringMap.existsUnique_smul_eq_of_homeomorph`: a homeomorphism over the base
  conjugates every element of `G` to exactly one element of `G'`.
* `IsQuotientCoveringMap.exists_mulEquiv_of_homeomorph`: these elements form an isomorphism of
  groups `G ≃* G'`.
* `FareySet.exists_equiv_map_cusp_eq`: a homeomorphism over the base carries the cusp filters of
  the first cover to those of the second along a bijection of the index sets.
* `FareySet.exists_homeomorph_mulEquiv_equiv_of_cusp`: the three comparison maps together.
* `FareySet.IdealTriangulation.exists_homeomorph_mulEquiv_equiv`: the same for the covers and
  cusps of two ideal triangulations on Farey sets of one surface.
-/

open Filter Topology

namespace IsQuotientCoveringMap

variable {S X X' : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace X']
  {G G' : Type*} [Group G] [Group G'] [MulAction G X] [MulAction G' X'] {p : X → S} {p' : X' → S}

/-- The projection of a quotient covering map is invariant under the group. -/
theorem apply_smul (hp : IsQuotientCoveringMap p G) (g : G) (z : X) : p (g • z) = p z :=
  hp.apply_eq_iff_mem_orbit.mpr ⟨g, rfl⟩

/-- A homeomorphism `Ψ` over the base between the total spaces of two quotient covering maps,
the first space being connected, conjugates every element `g` of the first group to exactly one
element `g'` of the second: `Ψ (g • z) = g' • Ψ z` for all `z`. -/
theorem existsUnique_smul_eq_of_homeomorph [ConnectedSpace X] (hp : IsQuotientCoveringMap p G)
    (hp' : IsQuotientCoveringMap p' G') (Ψ : X ≃ₜ X') (hΨ : ∀ z, p' (Ψ z) = p z) (g : G) :
    ∃! g' : G', ∀ z, Ψ (g • z) = g' • Ψ z := by
  obtain ⟨z₀⟩ := (inferInstance : Nonempty X)
  have h0 : p' (Ψ (g • z₀)) = p' (Ψ z₀) := by rw [hΨ, hΨ, hp.apply_smul]
  obtain ⟨g', hg'⟩ := hp'.apply_eq_iff_mem_orbit.mp h0
  have hg'0 : Ψ (g • z₀) = g' • Ψ z₀ := hg'.symm
  refine ⟨g', fun z => ?_, fun h hh => ?_⟩
  · have key : (fun z => Ψ (g • z)) = fun z => g' • Ψ z := by
      refine hp'.isCoveringMap.eq_of_comp_eq
        (Ψ.continuous.comp (hp.toContinuousConstSMul.continuous_const_smul g))
        ((hp'.toContinuousConstSMul.continuous_const_smul g').comp Ψ.continuous) ?_ z₀ hg'0
      funext z
      simp only [Function.comp_apply]
      rw [hΨ, hp.apply_smul, hp'.apply_smul, hΨ]
    exact congrFun key z
  · have h1 : (h⁻¹ * g') • Ψ z₀ = Ψ z₀ := by
      rw [mul_smul, ← hg'0, hh z₀, inv_smul_smul]
    have h2 := hp'.eq_one_of_smul_eq h1
    exact (inv_mul_eq_one.mp h2)

/-- A homeomorphism `Ψ` over the base between the connected total spaces of two quotient
covering maps carries the action of the first group to that of the second along an isomorphism
of groups. -/
theorem exists_mulEquiv_of_homeomorph [ConnectedSpace X] (hp : IsQuotientCoveringMap p G)
    (hp' : IsQuotientCoveringMap p' G') (Ψ : X ≃ₜ X') (hΨ : ∀ z, p' (Ψ z) = p z) :
    ∃ ρ : G ≃* G', ∀ (g : G) (z : X), Ψ (g • z) = ρ g • Ψ z := by
  have : ConnectedSpace X' := Ψ.surjective.connectedSpace Ψ.continuous
  have hΨ' : ∀ z, p (Ψ.symm z) = p' z := fun z => by rw [← hΨ, Ψ.apply_symm_apply]
  choose ρ hρ hρu using hp.existsUnique_smul_eq_of_homeomorph hp' Ψ hΨ
  choose σ hσ hσu using hp'.existsUnique_smul_eq_of_homeomorph hp Ψ.symm hΨ'
  obtain ⟨z₀⟩ := (inferInstance : Nonempty X)
  have hfree : ∀ {a b : G'}, a • Ψ z₀ = b • Ψ z₀ → a = b := fun {a b} h => by
    have h1 : (b⁻¹ * a) • Ψ z₀ = Ψ z₀ := by rw [mul_smul, h, inv_smul_smul]
    exact (inv_mul_eq_one.mp (hp'.eq_one_of_smul_eq h1)).symm
  have hfree' : ∀ {a b : G}, a • z₀ = b • z₀ → a = b := fun {a b} h => by
    have h1 : (b⁻¹ * a) • z₀ = z₀ := by rw [mul_smul, h, inv_smul_smul]
    exact (inv_mul_eq_one.mp (hp.eq_one_of_smul_eq h1)).symm
  refine ⟨{ toFun := ρ
            invFun := σ
            left_inv := fun g => ?_
            right_inv := fun g' => ?_
            map_mul' := fun g h => ?_ }, hρ⟩
  · apply hfree'
    have := hσ (ρ g) (Ψ z₀)
    rw [← hρ, Ψ.symm_apply_apply, Ψ.symm_apply_apply] at this
    exact this.symm
  · apply hfree
    have := hρ (σ g') z₀
    rw [← Ψ.symm_apply_apply z₀, ← hσ, Ψ.apply_symm_apply, Ψ.symm_apply_apply] at this
    exact this.symm
  · apply hfree
    rw [← hρ, mul_smul, hρ, hρ, mul_smul]

end IsQuotientCoveringMap

namespace FareySet

variable {S X X' : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace X']
  {C C' : Type*} {p : X → S} {p' : X' → S} {cusp : C → Filter X} {cusp' : C' → Filter X'}

omit [TopologicalSpace X] in
/-- A proper filter is finer than at most one of a family of pairwise disjoint filters. -/
theorem eq_of_le_cusp (hdisj : ∀ c d : C, c ≠ d → Disjoint (cusp c) (cusp d)) {l : Filter X}
    [l.NeBot] {c d : C} (hc : l ≤ cusp c) (hd : l ≤ cusp d) : c = d := by
  by_contra hcd
  exact NeBot.ne ‹l.NeBot› (le_bot_iff.mp ((hdisj c d hcd) hc hd))

/-- The image under a homeomorphism `Ψ` over `S` of a filter that leaves every compact set of
`S` and has a basis of connected sets is again such a filter. -/
theorem tendsto_and_isPreconnected_map (Ψ : X ≃ₜ X') (hΨ : ∀ z, p' (Ψ z) = p z) {l : Filter X}
    (hl : Tendsto p l (cocompact S)) (hc : ∀ A ∈ l, ∃ B ∈ l, B ⊆ A ∧ IsPreconnected B) :
    Tendsto p' (map Ψ l) (cocompact S) ∧
      ∀ s ∈ map Ψ l, ∃ t ∈ map Ψ l, t ⊆ s ∧ IsPreconnected t := by
  refine ⟨?_, fun s hs => ?_⟩
  · rw [tendsto_map'_iff]
    exact hl.congr fun z => (hΨ z).symm
  · obtain ⟨B, hB, hBs, hBc⟩ := hc _ (mem_map.mp hs)
    exact ⟨Ψ '' B, image_mem_map hB, Set.image_subset_iff.mpr hBs,
      hBc.image Ψ Ψ.continuous.continuousOn⟩

/-- **Cusps correspond under a homeomorphism of covers.**  Let `p : X → S` and `p' : X' → S` each
have a family of cusp filters: proper, pairwise disjoint, each with a basis of connected sets,
leaving every compact set of `S`, and such that every proper filter with a basis of connected
sets that leaves every compact set of `S` is finer than one of them.  Then a homeomorphism
`Ψ : X ≃ₜ X'` over `S` carries the cusp filters of `X` to those of `X'`, along a bijection of
their index sets. -/
theorem exists_equiv_map_cusp_eq (Ψ : X ≃ₜ X') (hΨ : ∀ z, p' (Ψ z) = p z)
    (hne : ∀ c : C, (cusp c).NeBot) (hdisj : ∀ c d : C, c ≠ d → Disjoint (cusp c) (cusp d))
    (htend : ∀ c : C, Tendsto p (cusp c) (cocompact S))
    (hle : ∀ l : Filter X, l.NeBot → (∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) →
      Tendsto p l (cocompact S) → ∃ c : C, l ≤ cusp c)
    (hconn : ∀ c : C, ∀ A ∈ cusp c, ∃ B ∈ cusp c, B ⊆ A ∧ IsPreconnected B)
    (hne' : ∀ c : C', (cusp' c).NeBot)
    (hdisj' : ∀ c d : C', c ≠ d → Disjoint (cusp' c) (cusp' d))
    (htend' : ∀ c : C', Tendsto p' (cusp' c) (cocompact S))
    (hle' : ∀ l : Filter X', l.NeBot → (∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) →
      Tendsto p' l (cocompact S) → ∃ c : C', l ≤ cusp' c)
    (hconn' : ∀ c : C', ∀ A ∈ cusp' c, ∃ B ∈ cusp' c, B ⊆ A ∧ IsPreconnected B) :
    ∃ φ : C ≃ C', ∀ c : C, map Ψ (cusp c) = cusp' (φ c) := by
  have hΨ' : ∀ z, p (Ψ.symm z) = p' z := fun z => by rw [← hΨ, Ψ.apply_symm_apply]
  have h1 : ∀ c : C, ∃ c' : C', map Ψ (cusp c) ≤ cusp' c' := fun c => by
    have := hne c
    obtain ⟨ht, hc⟩ := tendsto_and_isPreconnected_map Ψ hΨ (htend c) (hconn c)
    exact hle' _ map_neBot hc ht
  have h2 : ∀ c' : C', ∃ c : C, map Ψ.symm (cusp' c') ≤ cusp c := fun c' => by
    have := hne' c'
    obtain ⟨ht, hc⟩ := tendsto_and_isPreconnected_map Ψ.symm hΨ' (htend' c') (hconn' c')
    exact hle _ map_neBot hc ht
  choose φ hφ using h1
  choose φ' hφ' using h2
  have hleft : ∀ c, φ' (φ c) = c := fun c => by
    have := hne c
    have h3 : cusp c ≤ cusp (φ' (φ c)) := by
      calc cusp c = map Ψ.symm (map Ψ (cusp c)) := by
            rw [map_map, Ψ.symm_comp_self, map_id]
        _ ≤ map Ψ.symm (cusp' (φ c)) := map_mono (hφ c)
        _ ≤ cusp (φ' (φ c)) := hφ' (φ c)
    exact (eq_of_le_cusp hdisj le_rfl h3).symm
  have hright : ∀ c', φ (φ' c') = c' := fun c' => by
    have := hne' c'
    have h3 : cusp' c' ≤ cusp' (φ (φ' c')) := by
      calc cusp' c' = map Ψ (map Ψ.symm (cusp' c')) := by
            rw [map_map, Ψ.self_comp_symm, map_id]
        _ ≤ map Ψ (cusp (φ' c')) := map_mono (hφ' c')
        _ ≤ cusp' (φ (φ' c')) := hφ (φ' c')
    exact (eq_of_le_cusp hdisj' le_rfl h3).symm
  refine ⟨⟨φ, φ', hleft, hright⟩, fun c => le_antisymm (hφ c) ?_⟩
  change cusp' (φ c) ≤ map Ψ (cusp c)
  calc cusp' (φ c) = map Ψ (map Ψ.symm (cusp' (φ c))) := by
        rw [map_map, Ψ.self_comp_symm, map_id]
    _ ≤ map Ψ (cusp (φ' (φ c))) := map_mono (hφ' (φ c))
    _ = map Ψ (cusp c) := by rw [hleft]

variable {G G' : Type*} [Group G] [Group G'] [MulAction G X] [MulAction G' X'] [MulAction G C]
  [MulAction G' C']

/-- **Two universal covers with cusps of one space.**  Let `p : X → S` and `p' : X' → S` be
quotient covering maps for groups `G` and `G'`, with `X` and `X'` simply connected and locally
path-connected, each with a family of cusp filters: proper, pairwise disjoint, permuted by the
group as their indices are, each with a basis of connected sets, leaving every compact set of
`S`, and exhausting the proper filters with a basis of connected sets that leave every compact
set of `S`.  Then there are a homeomorphism `Ψ : X ≃ₜ X'` over `S`, an isomorphism
`ρ : G ≃* G'` and a bijection `φ : C ≃ C'` of the cusps such that `Ψ` is `ρ`-equivariant,
carries the filter of the cusp `c` to that of `φ c`, and `φ` is `ρ`-equivariant. -/
theorem exists_homeomorph_mulEquiv_equiv_of_cusp [SimplyConnectedSpace X]
    [SimplyConnectedSpace X'] [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace X']
    (hp : IsQuotientCoveringMap p G) (hp' : IsQuotientCoveringMap p' G')
    (hne : ∀ c : C, (cusp c).NeBot) (hdisj : ∀ c d : C, c ≠ d → Disjoint (cusp c) (cusp d))
    (hsmul : ∀ (g : G) (c : C), map (fun e : X => g • e) (cusp c) = cusp (g • c))
    (htend : ∀ c : C, Tendsto p (cusp c) (cocompact S))
    (hle : ∀ l : Filter X, l.NeBot → (∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) →
      Tendsto p l (cocompact S) → ∃ c : C, l ≤ cusp c)
    (hconn : ∀ c : C, ∀ A ∈ cusp c, ∃ B ∈ cusp c, B ⊆ A ∧ IsPreconnected B)
    (hne' : ∀ c : C', (cusp' c).NeBot)
    (hdisj' : ∀ c d : C', c ≠ d → Disjoint (cusp' c) (cusp' d))
    (hsmul' : ∀ (g : G') (c : C'), map (fun e : X' => g • e) (cusp' c) = cusp' (g • c))
    (htend' : ∀ c : C', Tendsto p' (cusp' c) (cocompact S))
    (hle' : ∀ l : Filter X', l.NeBot → (∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) →
      Tendsto p' l (cocompact S) → ∃ c : C', l ≤ cusp' c)
    (hconn' : ∀ c : C', ∀ A ∈ cusp' c, ∃ B ∈ cusp' c, B ⊆ A ∧ IsPreconnected B) :
    ∃ (Ψ : X ≃ₜ X') (ρ : G ≃* G') (φ : C ≃ C'), (∀ z, p' (Ψ z) = p z) ∧
      (∀ (g : G) (z : X), Ψ (g • z) = ρ g • Ψ z) ∧ (∀ c : C, map Ψ (cusp c) = cusp' (φ c)) ∧
      ∀ (g : G) (c : C), φ (g • c) = ρ g • φ c := by
  obtain ⟨z₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨z₀', hz₀'⟩ := hp'.surjective (p z₀)
  obtain ⟨Ψ, hΨc, -⟩ := hp.isCoveringMap.exists_homeomorph_of_simplyConnected hp'.isCoveringMap
    z₀ z₀' hz₀'.symm
  have hΨ : ∀ z, p' (Ψ z) = p z := fun z => congrFun hΨc z
  obtain ⟨ρ, hρ⟩ := hp.exists_mulEquiv_of_homeomorph hp' Ψ hΨ
  obtain ⟨φ, hφ⟩ := exists_equiv_map_cusp_eq Ψ hΨ hne hdisj htend hle hconn hne' hdisj' htend'
    hle' hconn'
  refine ⟨Ψ, ρ, φ, hΨ, hρ, hφ, fun g c => ?_⟩
  have := hne' (φ (g • c))
  refine eq_of_le_cusp hdisj' le_rfl ?_
  rw [← hφ, ← hsmul, ← hsmul', ← hφ, map_map, map_map]
  exact le_of_eq (congrArg (fun f => map f (cusp c)) (funext fun z => hρ g z))

namespace IdealTriangulation

variable [CircularOrder C] [CircularOrder C'] [SimplyConnectedSpace X] [SimplyConnectedSpace X']
  {ι ι' : Type*}

/-- The covers, groups and Farey sets of two ideal triangulations on Farey sets of one surface
correspond: there are a homeomorphism of the covers over the surface, an isomorphism of the
groups and a bijection of the cusps, compatible with the actions and with the neighbourhood
filters of the cusps. -/
theorem exists_homeomorph_mulEquiv_equiv [LocallyPathConnectedSpace X]
    [LocallyPathConnectedSpace X'] (T : IdealTriangulation G p cusp ι)
    (T' : IdealTriangulation G' p' cusp' ι') :
    ∃ (Ψ : X ≃ₜ X') (ρ : G ≃* G') (φ : C ≃ C'), (∀ z, p' (Ψ z) = p z) ∧
      (∀ (g : G) (z : X), Ψ (g • z) = ρ g • Ψ z) ∧ (∀ c : C, map Ψ (cusp c) = cusp' (φ c)) ∧
      ∀ (g : G) (c : C), φ (g • c) = ρ g • φ c :=
  exists_homeomorph_mulEquiv_equiv_of_cusp T.isQuotientCoveringMap T'.isQuotientCoveringMap
    T.cusp_neBot T.disjoint_cusp T.map_smul_cusp T.tendsto_cusp
    (fun l h1 h2 h3 => T.exists_le_cusp l h1 h3 h2) T.exists_isPreconnected_cusp
    T'.cusp_neBot T'.disjoint_cusp T'.map_smul_cusp T'.tendsto_cusp
    (fun l h1 h2 h3 => T'.exists_le_cusp l h1 h3 h2) T'.exists_isPreconnected_cusp

end IdealTriangulation

end FareySet
