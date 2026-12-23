import Canon.Lemmas.StatementNotions.GenusOne.ConjugateTorus
import Canon.Lemmas.StatementNotions.GenusOne.FamilyMap
import Canon.Lemmas.StatementNotions.GenusOne.FixedCosets
import Canon.Lemmas.StatementNotions.GenusOne.FixedQuotient
import Canon.Lemmas.StatementNotions.GenusOne.FixedSubtorus
import Canon.Lemmas.StatementNotions.GenusOne.RegularCommutant
import Canon.Lemmas.StatementNotions.GenusOne.RegularComponents
import Canon.Lemmas.StatementNotions.GenusOne.RegularTranslate

/-!
# Generic commuting pairs

A component of the commuting pairs of points of a connected reductive group whose first members are
not all singular is the closure of one family: the conjugates of the pairs `(τ s, n t)` for a
regular point `τ` of a maximal torus, a point `n` that commutes with `τ`, and `s`, `t` in the
subtorus that `n` fixes.  So its ring of functions embeds in a ring of Laurent polynomials, where
the class functions of both members are functions on cosets of the maximal torus by regular points.

## Main results

* `StatementNotions.GenusOne.exists_regular_coset`: the second member is conjugate to a regular point.
* `StatementNotions.GenusOne.exists_commutingFamily`: the family of a component.
-/

noncomputable section

open AddMonoidAlgebra AffineGroup ChainFactorization.ClassicalCharacterVariety Module
open SatakeCategory StatementNotions.CommutingPairs
open HopfAlgebra hiding Points

namespace StatementNotions.GenusOne

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ Y ι : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup Y] [Finite ι] {R : RootDatum ι Λ Y} [R.IsReduced]
  {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}

/-- **What commutes with a regular point** commutes with the subtorus that it fixes, and its coset
by this subtorus is conjugate to a coset of the maximal torus by a regular point. -/
theorem exists_regular_coset (F : RootDecomposition φ₀ R) (hH : IsReductive ℂ H)
    {τ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ} (hτ : ∀ i, characterValue (R.root i) τ ≠ 1)
    {n : Points ℂ H ℂ} (hn : Commute (torusPoints φ₀ τ) n) {v : Λ ≃ₗ[ℤ] Λ}
    (hv : ∀ l : Λ →+ ℂ, PointDerivation.adjoint n.hom (torusLie φ₀ l) =
      torusLie φ₀ (l.comp (v : Λ →+ Λ))) {X : Type} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] {a : Λ →+ X} (ha : Function.Surjective a) (hav : ∀ x, a (v x) = a x)
    (hc : ∀ c : Λ →+ ℂ, (∀ x, c (v x) = c x) → ∃ s : X →+ ℂ, c = s.comp a) :
    (∀ s, Commute n (torusPoints φ₀ (torusPoints (mapDomainBialgHom ℂ a) s))) ∧
    ∃ (t : Points ℂ (AddMonoidAlgebra ℂ X) ℂ) (σ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ)
      (g : Points ℂ H ℂ) (b : Λ →+ X),
      (∀ i, characterValue (R.root i) σ ≠ 1) ∧ Function.Surjective b ∧
      ∀ s : Points ℂ (AddMonoidAlgebra ℂ X) ℂ,
        g * (n * torusPoints φ₀ (torusPoints (mapDomainBialgHom ℂ a) t) *
          torusPoints φ₀ (torusPoints (mapDomainBialgHom ℂ a) s)) * g⁻¹ =
        torusPoints φ₀ (σ * torusPoints (mapDomainBialgHom ℂ b) s) := by
  obtain ⟨_, c, hcm, hgen⟩ := exists_comatrix_adjoin_eq_top ℂ H
  have hφ := isFixedTorus_mapDomain F hτ hv ha hav hc
  have hcomm (s) : Commute n (torusPoints φ₀ (torusPoints (mapDomainBialgHom ℂ a) s)) :=
    (hφ.commute s).2.symm
  refine ⟨hcomm, ?_⟩
  obtain ⟨t, h⟩ := exists_forall_exists_regular F hH hn
    (isSemisimple_adjoint hcm hgen (isSemisimpleMatrix_of_commute hcm F hτ hn)) hφ
  obtain ⟨g, σ, hσ, hg⟩ := h 1 ⟨1, one_pos, one_pow 1⟩
  rw [map_one, mul_one] at hg
  have hg' : g⁻¹ * (n * torusPoints φ₀ (torusPoints (mapDomainBialgHom ℂ a) t)) * g⁻¹⁻¹ =
      torusPoints φ₀ σ := by
    refine (congrArg (fun y => g⁻¹ * y * g⁻¹⁻¹) hg).trans ?_
    group
  obtain ⟨b, hb, hb'⟩ := exists_conj_torusPoints_mapDomain F hφ.surjective hσ hg' fun s =>
    (hcomm s).mul_left ((commute_torus t s).map ((torusPoints φ₀).comp (torusPoints _)))
  refine ⟨t, σ, g⁻¹, b, hσ, hb, fun s => ?_⟩
  rw [map_mul, ← hg', ← hb']
  change _ = _ * (g⁻¹ * torusPoints φ₀ (torusPoints (mapDomainBialgHom ℂ a) s) * g⁻¹⁻¹)
  group

/-- **The family of a component** of the commuting pairs: the map `j` of its generic member embeds
its ring of functions in the Laurent polynomials on two copies of a torus with coefficients in the
functions on the group. -/
theorem exists_commutingFamily (F : RootDecomposition φ₀ R) (hH : IsReductive ℂ H) {Δ : H}
    (hΔ : Δ ∈ classFunctions ℂ H)
    (hΔτ : ∀ τ, (torusPoints φ₀ τ).hom Δ ≠ 0 ↔ ∀ i, characterValue (R.root i) τ ≠ 1)
    (hΔx : ∀ x : Points ℂ H ℂ, x.hom Δ ≠ 0 → ∃ g τ, x = g * torusPoints φ₀ τ * g⁻¹)
    {p : Ideal (FramedRing H 1)} (hp : p ∈ (relationIdeal H 1).minimalPrimes)
    (hpΔ : (universalPoint H 1 (.inl 0)).hom Δ ∉ p) :
    ∃ (τ σ : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ) (n : Points ℂ H ℂ) (v : Λ ≃ₗ[ℤ] Λ)
      (X : Submodule ℤ Λ) (a b : Λ →+ X) (j : FramedRing H 1 →ₐ[ℂ] AddMonoidAlgebra H (X × X)),
      (∀ i, characterValue (R.root i) τ ≠ 1) ∧ (∀ i, characterValue (R.root i) σ ≠ 1) ∧
      Commute (torusPoints φ₀ τ) n ∧ v ∈ Subgroup.closure (Set.range R.reflection) ∧
      (∀ x, characterValue (v x) τ = characterValue x τ) ∧
      (∀ l : Λ →+ ℂ, PointDerivation.adjoint n.hom (torusLie φ₀ l) =
        torusLie φ₀ (l.comp (v : Λ →+ Λ))) ∧
      finrank ℤ X = finrank ℤ (LinearMap.ker ((v : Λ →ₗ[ℤ] Λ) - .id)) ∧
      Function.Surjective a ∧ Function.Surjective b ∧ (∀ f, j f = 0 ↔ f ∈ p) ∧
      (∀ f ∈ p, framedLift (Sum.elim (fun _ => torusPoints φ₀ τ) fun _ => n) f = 0) ∧
      ∀ f ∈ classFunctions ℂ H,
        j ((universalPoint H 1 (.inl 0)).hom f) =
          torusFamily H τ ((AddMonoidHom.inl X X).comp a) (φ₀ f) ∧
        j ((universalPoint H 1 (.inr 0)).hom f) =
          torusFamily H σ ((AddMonoidHom.inr X X).comp b) (φ₀ f) := by
  have := isDomain_of_connectedSpace ℂ H
  apply of_mem_minimalPrimes F hΔ hΔτ hΔx ?_ hp hpΔ
  intro m hm
  obtain ⟨v, hv, hvm⟩ := exists_weylGroup_adjoint F (adjoint_map_mem_range F.surjective hm)
  have hN : orderOf v ≠ 0 := (isOfFinOrder_of_mem_closure hv).orderOf_pos.ne'
  obtain ⟨X, a, ha, hX, hav, hfix, hdec⟩ := exists_fixedQuotient hN (pow_orderOf_eq_one v)
  have : UniqueSums (X × X) :=
    (Module.Free.chooseBasis ℤ (X × X)).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
  have : IsDomain (AddMonoidAlgebra H (X × X)) := NoZeroDivisors.to_isDomain _
  have := finite_torsion Λ hN
  let α : Points ℂ (AddMonoidAlgebra ℂ X) ℂ →* Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ :=
    torusPoints (mapDomainBialgHom ℂ a)
  -- the cosets with regular points
  let κ := {c : {c : Points ℂ (AddMonoidAlgebra ℂ Λ) ℂ // c ^ orderOf v = 1} //
    ∃ s, (∀ i, characterValue (R.root i) (c.1 * α s) ≠ 1) ∧
      Commute (torusPoints φ₀ (c.1 * α s)) m}
  choose s hs hsm using fun c : κ => c.2
  choose hm' t σ g b hσ hb hg using fun c : κ =>
    exists_regular_coset F hH (hs c) (hsm c) hvm ha hav hfix
  choose j hj hj' using fun c : κ =>
    exists_familyMap (τ := c.1.1 * α (s c)) (n := m * torusPoints φ₀ (α (t c))) (hg c)
  have hcomm (c : κ) (u w) : Commute (torusPoints φ₀ (c.1.1 * α (s c) * α u))
      (m * torusPoints φ₀ (α (t c)) * torusPoints φ₀ (α w)) := by
    refine .mul_right (.mul_right ?_ ((commute_torus _ _).map _)) ((commute_torus _ _).map _)
    rw [map_mul]
    exact (hsm c).mul_left (hm' c u).symm
  refine ⟨κ, inferInstance, fun c => RingHom.ker (j c), fun c => ⟨RingHom.ker_isPrime _,
    fun f hf => (hj c f).2 fun y u w =>
      framedLift_eq_zero_of_commute ((Commute.conj_iff y).2 (hcomm c u w)) hf,
    c.1.1 * α (s c), σ c, m * torusPoints φ₀ (α (t c)), v, X, a, b c, j c, hs c, hσ c, ?_, hv,
      characterValue_eq_of_commute hvm F.surjective (hsm c), fun l => ?_, hX, ha, hb c,
        fun f => .rfl, fun f hf => ?_, hj' c⟩, fun τ w hτ hτm => ?_⟩
  · simpa only [map_one, mul_one] using hcomm c 1 1
  · have h1 : PointDerivation.adjoint (torusPoints φ₀ (α (t c))).hom (torusLie φ₀ l) =
        torusLie φ₀ l := map_torusVector φ₀ l ▸ adjoint_comp_map_eq_self (α (t c)).hom _
    exact (LinearMap.congr_fun (map_mul (lieAdjointRepresentation ℂ H) m _) _).trans
      ((congrArg (PointDerivation.adjoint m.hom) h1).trans (hvm l))
  · simpa only [map_one, mul_one, one_mul, inv_one] using (hj c f).1 hf 1 1 1
  · obtain ⟨hτm, c, u, z, t', hc, rfl, hz⟩ :=
      exists_conj_coset hdec hvm F.surjective (pow_orderOf_eq_one v) hav hτm
    let c : κ := ⟨⟨c, hc⟩, u, hτ, hτm⟩
    refine ⟨c, fun f hf g => ?_⟩
    have h1 := (hj c f).1 hf (g * (torusPoints φ₀ z)⁻¹) ((s c)⁻¹ * u) ((t c)⁻¹ * t')
    have h2 : (torusPoints φ₀ z)⁻¹ * torusPoints φ₀ (c.1.1 * α u) * torusPoints φ₀ z =
        torusPoints φ₀ (c.1.1 * α u) := by
      rw [mul_assoc, ((commute_torus _ z).map (torusPoints φ₀)).eq, inv_mul_cancel_left]
    have h3 : (torusPoints φ₀ z)⁻¹ * (m * torusPoints φ₀ (α t')) * torusPoints φ₀ z =
        m * torusPoints φ₀ w := by
      rw [← hz]
      group
    rw [mul_assoc m, ← map_mul, ← map_mul, mul_inv_cancel_left, mul_assoc c.1.1, ← map_mul,
      mul_inv_cancel_left] at h1
    change framedLift (Sum.elim (fun _ => g * torusPoints φ₀ (c.1.1 * α u) * g⁻¹) _) f = 0
    rw [← h2, ← h3]
    simpa only [mul_assoc, mul_inv_rev, inv_inv] using h1

end StatementNotions.GenusOne

end
