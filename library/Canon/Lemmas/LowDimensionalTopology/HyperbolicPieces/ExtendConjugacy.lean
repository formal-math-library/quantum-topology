/-
Isomorphisms of groups with a lattice of finite index are induced by isometries.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Conical
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.ModelRigidity
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Conjugating isometries of isomorphisms

An isometry that commutes with a torsion-free lattice fixes every conical boundary point, so it is
the identity.  Hence the isometry that rigidity gives for the torsion-free normal subgroups of two
groups of isometries also conjugates the groups themselves.

## Main results

* `LowDimensionalTopology.eq_one_of_dist_orbit_le`, `LowDimensionalTopology.eq_one_of_commute_lattice`.
* `LowDimensionalTopology.exists_isometry_conj`: the conjugating isometry.
-/

open Set Filter Topology Hyperbolic Hyperbolic.HalfSpaceModel

noncomputable section

namespace LowDimensionalTopology

variable {n : ℕ}

/-- An isometry that moves the orbit of a point under a torsion-free lattice a bounded amount is
the identity. -/
theorem eq_one_of_dist_orbit_le (hn : n ≠ 0)
    {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)} (hΓ : IsTorsionFreeLattice Γ)
    {T : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} (p₀ : HalfSpaceModel n) {B : ℝ}
    (hT : ∀ g ∈ Γ, dist (g p₀) (T (g p₀)) ≤ B) : T = 1 := by
  obtain ⟨k, a, R, hc⟩ := hΓ.exists_cuspSystem hn p₀
  have hfix : ∀ u : EuclideanSpace ℝ (Fin n), u ∉ cuspFeet Γ a →
      boundaryMap T (u : OnePoint (EuclideanSpace ℝ (Fin n))) = u := fun u hu => by
    choose s hs hlt g hg hd using fun m : ℕ =>
      hc.exists_dist_vertical_le hu (ε := 1 / ((m : ℝ) + 1)) (by positivity)
    have hs0 : Tendsto s atTop (𝓝 0) := squeeze_zero (fun m => (hs m).le) (fun m => (hlt m).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hx : Tendsto (fun m => mk' u (s m) (hs m)) atTop
        (boundaryNhds (u : OnePoint (EuclideanSpace ℝ (Fin n)))) :=
      tendsto_boundaryNhds_coe.2 ⟨by simp, by simpa using hs0⟩
    refine boundaryMap_eq_of_tendsto T hx
      (tendsto_boundaryNhds_of_dist_le hx (D := 2 * R + B) fun m => ?_)
    have h1 := dist_triangle4 (mk' u (s m) (hs m)) (g m p₀) (T (g m p₀)) (T (mk' u (s m) (hs m)))
    rw [T.dist_eq] at h1
    linarith [hd m, hT _ (hg m), dist_comm (g m p₀) (mk' u (s m) (hs m))]
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    infer_instance
  have hdense : DenseRange fun u : ((cuspFeet Γ a)ᶜ : Set (EuclideanSpace ℝ (Fin n))) =>
      ((u : EuclideanSpace ℝ (Fin n)) : OnePoint (EuclideanSpace ℝ (Fin n))) :=
    OnePoint.denseRange_coe.comp ((countable_cuspFeet hΓ.finite_le a).dense_compl ℝ).denseRange_val
      OnePoint.continuous_coe
  refine eq_of_boundaryMap_eq hn fun ξ => ?_
  rw [boundaryMap_one]
  exact congrFun (hdense.equalizer (continuous_boundaryMap T) continuous_id
    (funext fun u => hfix u u.2)) ξ

/-- An isometry that commutes with a torsion-free lattice is the identity. -/
theorem eq_one_of_commute_lattice (hn : n ≠ 0)
    {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)} (hΓ : IsTorsionFreeLattice Γ)
    {T : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} (hT : ∀ g ∈ Γ, ∀ x, T (g x) = g (T x)) : T = 1 :=
  eq_one_of_dist_orbit_le hn hΓ (mk' 0 1 one_pos) fun g hg => by rw [hT g hg, g.dist_eq]

/-- An isomorphism that carries a torsion-free normal lattice onto one is a conjugation by an
isometry. -/
theorem exists_isometry_conj (hn : 2 ≤ n) {G G' : Type*} [Group G] [Group G']
    {ρ : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
    {ρ' : G' →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
    (hρ : Function.Injective ρ) (hρ' : Function.Injective ρ') (K : Subgroup G) [K.Normal]
    (K' : Subgroup G') (hΓ : IsTorsionFreeLattice (K.map ρ))
    (hΓ' : IsTorsionFreeLattice (K'.map ρ')) (φ : G ≃* G') (hK : K.map φ.toMonoidHom = K') :
    ∃ Φ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, ∀ g x, Φ (ρ g x) = ρ' (φ g) (Φ x) := by
  subst hK
  have hr : (ρ.comp K.subtype).range = K.map ρ := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have hr' : ((ρ'.comp φ.toMonoidHom).comp K.subtype).range = (K.map φ.toMonoidHom).map ρ' := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype, Subgroup.map_map]
  obtain ⟨Φ, hΦ⟩ := exists_conj_isometry_of_lattice hn (ρ.comp K.subtype)
    ((ρ'.comp φ.toMonoidHom).comp K.subtype)
    (hρ.comp Subtype.val_injective) ((hρ'.comp φ.injective).comp Subtype.val_injective)
    (hr ▸ hΓ) (hr' ▸ hΓ')
  refine ⟨Φ, fun g x => ?_⟩
  set T := ρ' (φ g) * Φ * (ρ g)⁻¹ * Φ⁻¹ with hT
  have hΦ' : ∀ k ∈ K, ρ' (φ k) * Φ = Φ * ρ k := fun k hk =>
    IsometryEquiv.ext fun x => (hΦ ⟨k, hk⟩ x).symm
  have hcomm : ∀ k ∈ K, T * ρ' (φ k) = ρ' (φ k) * T := fun k hk => by
    have hk' : g⁻¹ * k * g ∈ K := by simpa using ‹K.Normal›.conj_mem k hk g⁻¹
    have e1 : ρ' (φ k) = Φ * ρ k * Φ⁻¹ := by rw [← hΦ' k hk, mul_inv_cancel_right]
    have e2 := hΦ' _ hk'
    simp only [map_mul, map_inv] at e2
    calc T * ρ' (φ k) = ρ' (φ g) * Φ * ((ρ g)⁻¹ * ρ k * ρ g) * (ρ g)⁻¹ * Φ⁻¹ := by
          rw [hT, e1]; group
      _ = ρ' (φ g) * ((ρ' (φ g))⁻¹ * ρ' (φ k) * ρ' (φ g) * Φ) * (ρ g)⁻¹ * Φ⁻¹ := by
          rw [e2]; group
      _ = ρ' (φ k) * T := by rw [hT]; group
  have h1 : T = 1 := eq_one_of_commute_lattice (by omega) hΓ' fun γ hγ y => by
    obtain ⟨_, ⟨k, hk, rfl⟩, rfl⟩ := hγ
    exact DFunLike.congr_fun (hcomm k hk) y
  have h2 : ρ' (φ g) * Φ = Φ * ρ g := by
    have := congrArg (· * (Φ * ρ g)) h1
    simpa [hT, mul_assoc] using this
  exact (DFunLike.congr_fun h2 x).symm

end LowDimensionalTopology
