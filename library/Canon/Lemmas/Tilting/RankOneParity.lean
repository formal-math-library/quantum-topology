/-
The weights of an indecomposable module of type 1 of the restricted quantum group of rank one
lie in one class modulo the root lattice; a maximal weight is the greatest weight.
-/
import Canon.Lemmas.Tilting.WeightSeparation
import Canon.Lemmas.Tilting.RankOneTilting
import Canon.Lemmas.QuantumGroup.RestrictedAntipode
import Canon.Lemmas.QuantumGroup.RestrictedWeightShift
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.CompactlyGenerated.Basic

/-!
# Weights of indecomposable modules, in rank one

Let `U` be the restricted quantum group of a Cartan datum of rank one at a unit `ζ` of a field.
A representation of type 1 is the direct sum of the sum of its weight spaces of even weight and
the sum of those of odd weight, and both are subrepresentations, because the divided powers
`E^(r)` and `F^(r)` move a weight by `± 2 r`.

* `Tilting.map_biSup_weightSpace_le`: the sum of the weight spaces over a set of weights closed
  under adding even integers is stable under the generators of `U`.
* `Tilting.exists_eq_add_two_mul_of_indecomposable`: two weights of a representation of type 1
  whose only idempotent endomorphisms are `0` and `1` differ by an even integer.
* `Tilting.sub_mem_closure_simpleRoot_of_maximal`: in such a representation a weight `x` with
  no weight above it is the greatest weight: every weight is `x` minus a sum of simple roots.
-/

namespace Tilting

open QuantumGroup

variable {I : Type*} [Unique I] {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V]
  (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)

/-- In rank one, let `T` be a set of weights closed under adding even integers.  The sum of the
weight spaces of the weights in `T` is stable under the divided powers `E^(r)`, `F^(r)` and
under `K_α`, `K_α⁻¹`, which generate the restricted quantum group. -/
theorem map_biSup_weightSpace_le (T : Set (I → ℤ))
    (hT : ∀ z z' : I → ℤ, z ∈ T → (∃ m : ℤ, z' default = z default + 2 * m) → z' ∈ T)
    {a : RestrictedUq (RootDatum.rootLattice C) k ζ}
    (ha : a ∈ Set.range (fun p : I × ℕ => RestrictedUq.E (RootDatum.rootLattice C) k ζ p.1 p.2) ∪
      Set.range (fun p : I × ℕ => RestrictedUq.F (RootDatum.rootLattice C) k ζ p.1 p.2) ∪
      {RestrictedUq.K (RootDatum.rootLattice C) k ζ ((RootDatum.rootLattice C).root default),
        RestrictedUq.K (RootDatum.rootLattice C) k ζ
          (-(RootDatum.rootLattice C).root default)}) :
    (⨆ z ∈ T, RestrictedUq.weightSpace ρ z).map (ρ a) ≤ ⨆ z ∈ T, RestrictedUq.weightSpace ρ z := by
  rw [Submodule.map_iSup]
  refine iSup_le fun z => ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun hz => ?_
  rintro _ ⟨v, hv, rfl⟩
  rcases ha with (⟨⟨i, r⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) | ha
  · obtain rfl := Unique.eq_default i
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem
      (hT z (fun _ => z default + 2 * (r : ℤ)) hz ⟨r, rfl⟩)
      (RestrictedUq.E_apply_mem_weightSpace hv r))
  · obtain rfl := Unique.eq_default i
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem
      (hT z (fun _ => z default - 2 * (r : ℤ)) hz ⟨-(r : ℤ), by ring⟩)
      (RestrictedUq.F_apply_mem_weightSpace hv r))
  · rcases ha with rfl | ha
    · rw [(hv default).1]
      exact Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz
        (Submodule.smul_mem _ _ hv))
    · rw [Set.mem_singleton_iff] at ha
      rw [ha, RestrictedUq.K_neg_root_apply_of_mem_weightSpace hv]
      exact Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz
        (Submodule.smul_mem _ _ hv))

variable {ρ}

/-- In rank one, two weights of a representation of type 1 whose only idempotent endomorphisms
are `0` and the identity differ by an even integer: the projection onto the sum of the weight
spaces of the weights that differ from a given weight by an even integer, along the sum of the
others, is an idempotent endomorphism. -/
theorem exists_eq_add_two_mul_of_indecomposable (hρ : RestrictedUq.IsTypeOne ρ)
    (hind : ∀ e : V →ₗ[k] V, Hopf.IsRepHom ρ ρ e → e ∘ₗ e = e → e = 0 ∨ e = LinearMap.id)
    {x y : I → ℤ} (hx : RestrictedUq.weightSpace ρ x ≠ ⊥)
    (hy : RestrictedUq.weightSpace ρ y ≠ ⊥) : ∃ m : ℤ, y default = x default + 2 * m := by
  classical
  set T : Set (I → ℤ) := {z | ∃ m : ℤ, z default = x default + 2 * m} with hTdef
  have hT : ∀ z z' : I → ℤ, z ∈ T → (∃ m : ℤ, z' default = z default + 2 * m) → z' ∈ T := by
    rintro z z' ⟨m, hm⟩ ⟨m', hm'⟩
    exact ⟨m + m', by rw [hm', hm]; ring⟩
  have hT' : ∀ z z' : I → ℤ, z ∈ Tᶜ → (∃ m : ℤ, z' default = z default + 2 * m) → z' ∈ Tᶜ := by
    rintro z z' hz ⟨m', hm'⟩ ⟨m, hm⟩
    exact hz ⟨m - m', by omega⟩
  have hc : IsCompl (⨆ z ∈ T, RestrictedUq.weightSpace ρ z)
      (⨆ z ∈ Tᶜ, RestrictedUq.weightSpace ρ z) := by
    refine ⟨(RestrictedUq.iSupIndep_weightSpace ρ).disjoint_biSup_biSup disjoint_compl_right,
      codisjoint_iff.2 (top_unique ?_)⟩
    unfold RestrictedUq.IsTypeOne at hρ
    rw [← hρ]
    refine iSup_le fun z => ?_
    by_cases hz : z ∈ T
    · exact le_sup_of_le_left (le_biSup _ hz)
    · exact le_sup_of_le_right (le_biSup (RestrictedUq.weightSpace ρ) (Set.mem_compl hz))
  set e : V →ₗ[k] V := (⨆ z ∈ T, RestrictedUq.weightSpace ρ z).projection _ hc with he
  have hrep : Hopf.IsRepHom ρ ρ e := by
    refine Hopf.isRepHom_of_adjoin_eq_top (RestrictedUq.adjoin_generators_of_unique C k ζ)
      fun a ha => LinearMap.ext fun v => ?_
    have hv : v ∈ (⨆ z ∈ T, RestrictedUq.weightSpace ρ z) ⊔
        ⨆ z ∈ Tᶜ, RestrictedUq.weightSpace ρ z := by
      rw [hc.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨v₀, hv₀, v₁, hv₁, rfl⟩ := Submodule.mem_sup.1 hv
    have h0 := map_biSup_weightSpace_le ρ T hT ha ⟨v₀, hv₀, rfl⟩
    have h1 := map_biSup_weightSpace_le ρ Tᶜ hT' ha ⟨v₁, hv₁, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, map_add, map_add, map_add, he,
      Submodule.projection_apply_of_mem_left hc h0, Submodule.projection_apply_of_mem_right hc h1,
      Submodule.projection_apply_of_mem_left hc hv₀,
      Submodule.projection_apply_of_mem_right hc hv₁, add_zero, add_zero]
  have hee : e ∘ₗ e = e := LinearMap.ext fun v => by
    rw [LinearMap.comp_apply, he]
    exact Submodule.projection_apply_of_mem_left hc (Submodule.projection_apply_mem hc v)
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hx
  have hxT : x ∈ T := ⟨0, by ring⟩
  have hev : e v = v := by
    rw [he]
    exact Submodule.projection_apply_of_mem_left hc
      (Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem hxT hv))
  rcases hind e hrep hee with h0 | h1
  · rw [h0, LinearMap.zero_apply] at hev
    exact absurd hev.symm hv0
  · by_contra hyT
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hy
    have hew : e w = 0 := by
      rw [he]
      exact Submodule.projection_apply_of_mem_right hc
        (Submodule.mem_iSup_of_mem y (Submodule.mem_iSup_of_mem (Set.mem_compl hyT) hw))
    rw [h1, LinearMap.id_apply] at hew
    exact hw0 hew

/-- In rank one, let `x` be a weight of a representation of type 1 whose only idempotent
endomorphisms are `0` and the identity, such that no weight of the representation is `x` plus a
nonzero sum of simple roots.  Then `x` is the greatest weight: every weight is `x` minus a sum
of simple roots. -/
theorem sub_mem_closure_simpleRoot_of_maximal (hρ : RestrictedUq.IsTypeOne ρ)
    (hind : ∀ e : V →ₗ[k] V, Hopf.IsRepHom ρ ρ e → e ∘ₗ e = e → e = 0 ∨ e = LinearMap.id)
    {x y : I → ℤ} (hx : RestrictedUq.weightSpace ρ x ≠ ⊥)
    (hmax : ∀ z : I → ℤ, RestrictedUq.weightSpace ρ z ≠ ⊥ →
      z - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = x)
    (hy : RestrictedUq.weightSpace ρ y ≠ ⊥) :
    x - y ∈ AddSubmonoid.closure (Set.range C.simpleRoot) := by
  obtain ⟨m, hm⟩ := exists_eq_add_two_mul_of_indecomposable hρ hind hx hy
  have key : ∀ (n : ℕ) (u : I → ℤ), u default = 2 * (n : ℤ) →
      u ∈ AddSubmonoid.closure (Set.range C.simpleRoot) := by
    intro n u hu
    have h1 : u = n • C.simpleRoot default := by
      funext i
      rw [Unique.eq_default i, hu, simpleRoot_of_unique]
      simp [mul_comm]
    rw [h1]
    exact AddSubmonoid.nsmul_mem _
      (AddSubmonoid.subset_closure (Set.mem_range_self default)) n
  rcases le_or_gt m 0 with hm0 | hm0
  · refine key (-m).toNat _ ?_
    rw [Pi.sub_apply, hm, Int.toNat_of_nonneg (by omega)]
    ring
  · have h1 : y = x := hmax y hy (key m.toNat _ (by
      rw [Pi.sub_apply, hm, Int.toNat_of_nonneg (by omega)]
      ring))
    rw [h1] at hm
    omega

end Tilting
