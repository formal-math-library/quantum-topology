/-
The rank of a complex vector bundle over an orbifold.
-/
import Canon.Models.InvarianceOfDomain.Dimension
import Canon.FurtherNotions.ChernClass
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# The rank of a complex vector bundle over an orbifold

The fibre is the quotient of a vector space by a finite group.  Near almost every vector the
quotient map is a homeomorphism, so the fibre determines the dimension of the vector space.

## Main results

* `IsComplexOrbibundle.rank_unique`: the rank is unique.
-/

open Set Topology

noncomputable section

namespace IsComplexOrbibundle

universe u

variable {V B : Type u} [MulAction ℂ V] [TopologicalSpace V] [TopologicalSpace B] {p : C(V, B)}
  {r s : ℕ}

/-- The fibre is an open quotient of a vector space, and the quotient map is injective near almost
every vector. -/
theorem exists_fibre (hp : IsComplexOrbibundle p r) (b : B) :
    ∃ f : (Fin r → ℂ) → p ⁻¹' {b}, Continuous f ∧ IsOpenMap f ∧ f.Surjective ∧
      Dense {y | ∃ O ∈ 𝓝 y, InjOn f O} := by
  obtain ⟨U, _, φ, ψ, h, -⟩ := hp
  obtain ⟨_, ⟨u, hu⟩, -, hψ, hr, hpr, -, G, _, _, _, _, ρ, hU, hV⟩ := h b
  refine ⟨fun y => ⟨ψ b (u, y), (hpr u y).trans hu⟩, by fun_prop, fun O hO => ?_, fun x => ?_, ?_⟩
  · let N : Set (U b) := (range (fun g : G => g • u) \ {u})ᶜ
    have hN : IsOpen N := ((finite_range _).subset sdiff_subset).isClosed.isOpen_compl
    convert (hψ _ (hN.prod hO)).preimage continuous_subtype_val using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(u, y), ⟨fun h => h.2 rfl, hy⟩, rfl⟩
    · rintro ⟨⟨v, y⟩, ⟨hv, hy⟩, hx⟩
      have hv' : φ b u = φ b v := hu.trans (x.2.symm.trans ((congrArg p hx.symm).trans (hpr v y)))
      obtain rfl : v = u := by_contra fun h => hv ⟨(hU _ _).1 hv', h⟩
      exact ⟨y, hy, Subtype.ext hx⟩
  · obtain ⟨⟨v, y⟩, hx⟩ := hr.symm.subset ⟨u, hu.trans x.2.symm⟩
    obtain ⟨g, hg⟩ := (hU u v).1 (hu.trans (x.2.symm.trans ((congrArg p hx.symm).trans (hpr v y))))
    refine ⟨ρ g⁻¹ y, Subtype.ext (((hV _ _ _ _).2 ⟨g, hg, ?_⟩).trans hx)⟩
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  · have hc (g : G) : Continuous (ρ g) := (ρ g).continuous_of_finiteDimensional
    have h1 (g : G) : IsOpen {y | ρ g y = y → ρ g = 1} ∧ Dense {y | ρ g y = y → ρ g = 1} := by
      by_cases hg : ρ g = 1
      · simp [hg]
      · simp only [hg, imp_false]
        refine ⟨(isClosed_eq (hc g) continuous_id).isOpen_compl,
          interior_eq_empty_iff_dense_compl.1 (not_nonempty_iff_eq_empty.1 fun h => hg ?_)⟩
        have h' := (LinearMap.eqLocus (ρ g) 1).eq_top_of_nonempty_interior' h
        exact LinearMap.eqLocus_eq_top.1 h'
    refine (dense_iInter_of_isOpen (fun g => (h1 g).1) fun g => (h1 g).2).mono fun y hy => ?_
    have h2 (g : G) : ∃ O ∈ 𝓝 y, ∀ z ∈ O, ρ g z ∈ O → ρ g = 1 := by
      by_cases hg : ρ g y = y
      · exact ⟨univ, Filter.univ_mem, fun _ _ _ => mem_iInter.1 hy g hg⟩
      · obtain ⟨A, C, hA, hC, hyA, hyC, hAC⟩ := t2_separation hg
        exact ⟨C ∩ ρ g ⁻¹' A, Filter.inter_mem (hC.mem_nhds hyC)
          ((hA.preimage (hc g)).mem_nhds hyA), fun z hz hz' =>
            (hAC.notMem_of_mem_left hz.2 hz'.1).elim⟩
    choose O hO h3 using h2
    refine ⟨⋂ g, O g, Filter.iInter_mem.2 hO, fun z hz z' hz' h => ?_⟩
    obtain ⟨g, -, rfl⟩ := (hV _ _ _ _).1 (congrArg Subtype.val h)
    rw [h3 g z (mem_iInter.1 hz g) (mem_iInter.1 hz' g), Module.End.one_apply]

/-- **The rank** of a complex vector bundle over an orbifold is unique. -/
theorem rank_unique [Nonempty B] (hp : IsComplexOrbibundle p r) (hp' : IsComplexOrbibundle p s) :
    r = s := by
  obtain ⟨f, hf, hfo, -, hfd⟩ := hp.exists_fibre (Classical.arbitrary B)
  obtain ⟨g, hg, hgo, hgs, hgd⟩ := hp'.exists_fibre (Classical.arbitrary B)
  obtain ⟨y, O, hO, hfO⟩ := hfd.nonempty
  have hy := mem_interior_iff_mem_nhds.2 hO
  obtain ⟨z₀, hz₀⟩ := hgs (f y)
  obtain ⟨z, hz, P, hP, hgP⟩ := hgd.inter_open_nonempty (g ⁻¹' (f '' interior O))
    ((hfo _ isOpen_interior).preimage hg) ⟨z₀, y, hy, hz₀.symm⟩
  let e := OpenPartialHomeomorph.ofContinuousOpen
    ((hfO.mono interior_subset).toPartialEquiv f (interior O)) hf.continuousOn hfo isOpen_interior
  let e' := OpenPartialHomeomorph.ofContinuousOpen
    ((hgP.mono interior_subset).toPartialEquiv g (interior P)) hg.continuousOn hgo isOpen_interior
  have h := InvarianceOfDomain.finrank_eq_of_homeomorph (e'.trans e.symm).open_source
    (e'.trans e.symm).open_target ⟨z, mem_interior_iff_mem_nhds.2 hP, hz⟩
    (e'.trans e.symm).toHomeomorphSourceTarget
  rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype] at h
  simpa using h.symm

end IsComplexOrbibundle

end
