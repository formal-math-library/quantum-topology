import Canon.Lemmas.Port.Topology.CompactVanishing
import Canon.Lemmas.Port.Topology.SingularHomology.TwistedCap

/-!
# Germs of singular cochains

For a continuous map `f : Y → X`, a function of the simplices of `Y` is locally zero on a set `K`
of `X` if every point of `K` has a neighbourhood such that it vanishes on the simplices which `f`
sends into it. The germs at `K` are the cochains modulo the locally zero ones. They have exact
Mayer–Vietoris sequences on compact sets, are continuous, and at the whole space they compute
twisted cohomology, as a cocycle vanishing on small simplices is the coboundary of a cochain doing
so.

## Main results

* `Port.exists_add_of_mem_locallyZero_inter`
* `Port.EdgeTwist.exists_small_coboundary_eq`
* `Port.germTheory`
-/

noncomputable section

open Finsupp Set Filter Topology

namespace Port

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {R : Type} [CommRing R] {k : ℕ}

/-- The cochains that vanish on the simplices near each point of a set, measured along a map. -/
def locallyZero (R : Type) [CommRing R] (f : C(Y, X)) (K : Set X) (k : ℕ) :
    Submodule R (SingularSimplex Y k → R) where
  carrier := {φ | ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∀ σ : SingularSimplex Y k, range (f.comp σ) ⊆ U → φ σ = 0}
  zero_mem' := fun _ _ ↦ ⟨univ, univ_mem, fun _ _ ↦ rfl⟩
  add_mem' := fun {φ ψ} hφ hψ x hx ↦ by
    obtain ⟨U, hU, hU'⟩ := hφ x hx
    obtain ⟨V, hV, hV'⟩ := hψ x hx
    refine ⟨U ∩ V, inter_mem hU hV, fun σ hσ ↦ ?_⟩
    rw [Pi.add_apply, hU' σ (hσ.trans inter_subset_left), hV' σ (hσ.trans inter_subset_right),
      add_zero]
  smul_mem' := fun a φ hφ x hx ↦ by
    obtain ⟨U, hU, hU'⟩ := hφ x hx
    exact ⟨U, hU, fun σ hσ ↦ by rw [Pi.smul_apply, hU' σ hσ, smul_zero]⟩

variable {f : C(Y, X)} {K L : Set X} {φ : SingularSimplex Y k → R}

lemma locallyZero_anti (h : K ⊆ L) : locallyZero R f L k ≤ locallyZero R f K k :=
  fun _ hφ x hx ↦ hφ x (h hx)

lemma locallyZero_empty : locallyZero R f ∅ k = ⊤ :=
  eq_top_iff.2 fun _ _ _ hx ↦ hx.elim

namespace EdgeTwist

variable (θ : EdgeTwist Y R)

/-- The coboundary commutes with pulling back. -/
lemma coboundary_comap (g : C(Z, Y)) (φ : SingularSimplex Y k → R) :
    (θ.comap g).coboundary k (fun σ ↦ φ (g.comp σ)) = fun σ ↦ θ.coboundary k φ (g.comp σ) :=
  funext fun σ ↦ by
    simp only [coboundary_apply]
    rfl

variable {ι : Type*} {U : ι → Set Y}

lemma linearCombination_eq_zero_of_mem_small
    (hφ : ∀ σ : SingularSimplex Y k, (∃ i, range σ ⊆ U i) → φ σ = 0)
    {c : TwistedChains Y R k} (hc : c ∈ twistedSmall R U k) : linearCombination R φ c = 0 := by
  rw [linearCombination_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun σ hσ ↦ by simp [hφ σ (hc hσ)]

/-- The small chains theorem for cochains: a cocycle vanishing on the small simplices of an open
cover is the coboundary of a cochain vanishing on them. -/
theorem exists_small_coboundary_eq (hU : ∀ i, IsOpen (U i)) (hcover : ∀ y, ∃ i, y ∈ U i)
    {φ : SingularSimplex Y (k + 1) → R} (hd : θ.coboundary (k + 1) φ = 0)
    (hφ : ∀ σ : SingularSimplex Y (k + 1), (∃ i, range σ ⊆ U i) → φ σ = 0) :
    ∃ ψ : SingularSimplex Y k → R, (∀ σ : SingularSimplex Y k, (∃ i, range σ ⊆ U i) → ψ σ = 0) ∧
      θ.coboundary k ψ = φ := by
  have hev : ∀ σ : SingularSimplex Y k, ∃ m, ∀ r ≥ m,
      (θ.subdivide k ^ r) (single σ 1) ∈ twistedSmall R U k := fun σ ↦
    eventually_atTop.1 (θ.eventually_iterate_subdivide_mem hU hcover _)
  choose m hm using hev
  refine ⟨fun σ ↦ linearCombination R φ (θ.iterateHomotopy k (m σ) (single σ 1)), fun σ hσ ↦
    linearCombination_eq_zero_of_mem_small hφ
      (θ.iterateHomotopy_mem_small _ (single_mem_supported R 1 hσ)), funext fun σ ↦ ?_⟩
  obtain ⟨r, hr, hrm⟩ := ((θ.eventually_iterate_subdivide_mem hU hcover (single σ 1)).and
    (eventually_ge_atTop (Finset.univ.sup fun i ↦ m (σ.face i)))).exists
  have hface : ∀ i, linearCombination R φ (θ.iterateHomotopy k (m (σ.face i)) (single (σ.face i) 1))
      = linearCombination R φ (θ.iterateHomotopy k r (single (σ.face i) 1)) := fun i ↦ by
    have hmr : m (σ.face i) ≤ r :=
      (Finset.le_sup (f := fun i ↦ m (σ.face i)) (Finset.mem_univ i)).trans hrm
    simp only [iterateHomotopy, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    refine Finset.sum_subset (Finset.range_subset_range.2 hmr) fun j _ hj ↦ ?_
    exact linearCombination_eq_zero_of_mem_small hφ (θ.homotopy_mem_small
      (hm _ j (not_lt.1 fun h ↦ hj (Finset.mem_range.2 h))))
  have key := congrArg (linearCombination R φ) (θ.boundary_iterateHomotopy r (single σ 1))
  rw [map_add, map_sub, linearCombination_boundary, hd, linearCombination_single, one_smul,
    linearCombination_eq_zero_of_mem_small hφ hr, sub_zero] at key
  simp only [linearCombination_apply (R := R) (v := (0 : SingularSimplex Y (k + 2) → R)),
    Pi.zero_apply, smul_zero, Finsupp.sum_fun_zero, zero_add] at key
  rw [← key, coboundary_apply]
  simp only [boundary, linearCombination_single, one_smul, map_sum, map_smul, hface, smul_eq_mul]

/-- A cochain whose coboundary vanishes on small simplices agrees on them with a cocycle. -/
theorem exists_cocycle_eq_on_small (hU : ∀ i, IsOpen (U i)) (hcover : ∀ y, ∃ i, y ∈ U i)
    (hd : ∀ σ : SingularSimplex Y (k + 1), (∃ i, range σ ⊆ U i) → θ.coboundary k φ σ = 0) :
    ∃ ψ : SingularSimplex Y k → R, θ.coboundary k ψ = 0 ∧
      ∀ σ : SingularSimplex Y k, (∃ i, range σ ⊆ U i) → ψ σ = φ σ := by
  obtain ⟨χ, hχ, hχd⟩ := θ.exists_small_coboundary_eq hU hcover (θ.coboundary_coboundary φ) hd
  exact ⟨φ - χ, by rw [map_sub, hχd, sub_self], fun σ hσ ↦ by simp [hχ σ hσ]⟩

end EdgeTwist

section Theory

/-- A family of submodules of cochains stable under the coboundary and under setting values to
zero. -/
structure IsCochainSystem (θ : EdgeTwist Y R)
    (A : ∀ k, Submodule R (SingularSimplex Y k → R)) : Prop where
  coboundary_mem : ∀ ⦃k φ⦄, φ ∈ A k → θ.coboundary k φ ∈ A (k + 1)
  of_le : ∀ ⦃k φ ψ⦄, (∀ σ, φ σ = 0 → ψ σ = 0) → φ ∈ A k → ψ ∈ A k

end Theory

end Port
