import Canon.AlgebraicTopology.SingularCohomology.Kronecker
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.Surface.AntipodalQuotient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Torsion in integral cohomology: the Bockstein of a class modulo `m`

Integral cohomology is not the dual of integral homology.  Let `X` be a path-connected space
whose fundamental group has an element `g` with `g ^ m = 1` on which some homomorphism to `ℤ/m`
does not vanish; real projective spaces (`m = 2`) and lens spaces are examples, as is every
space whose fundamental group is cyclic of order `m ≥ 2`.  Then `H^2(X; ℤ)` has a non-zero class
`c` with `m c = 0`.  The Kronecker pairing of `c` with every homology class vanishes, since its
values are integers, so the map `H^2(X; ℤ) → Hom(H_2(X; ℤ), ℤ)` is not injective.

The class `c` is the Bockstein of the class of `H^1(X; ℤ/m)` attached to the homomorphism: lift
a cocycle `ψ` modulo `m` to an integral cochain `ψ̃`; the coboundary of `ψ̃` takes values
divisible by `m`, and `c` is the class of the quotient `θ`.  If `θ` were the coboundary of `η`,
then `ψ̃ - m η` would be an integral cocycle whose value on a loop representing `g` is not
divisible by `m`, whereas the homomorphism from the fundamental group to `ℤ` attached to an
integral cocycle kills `g`.

## Main results

* `AlgebraicTopology.singularCoboundary_comp_addMonoidHom`: the coboundary commutes with a
  change of coefficients.
* `AlgebraicTopology.exists_singularCohomology_two_ne_zero_of_pow_eq_one`: the non-zero class
  of `H^2(X; ℤ)` killed by `m`.
* `AlgebraicTopology.singularCohomologyB.kronecker_int_eq_zero_of_zsmul_eq_zero`: the Kronecker
  pairing vanishes on torsion classes of integral cohomology.
* `AlgebraicTopology.singularCohomologyB.not_injective_kronecker_two_of_pow_eq_one`: the
  Kronecker map of `X` is not injective in degree `2`.
* `AlgebraicTopology.subsingleton_singularCohomology_one_int_of_finite`: `H^1(X; ℤ) = 0` when the
  fundamental group is finite.
* `AlgebraicTopology.exists_singularCohomology_two_ne_zero_of_mulEquiv_zmod`,
  `AlgebraicTopology.singularCohomologyB.not_injective_kronecker_two_of_mulEquiv_zmod`,
  `AlgebraicTopology.nontrivial_singularCohomology_one_zmod_of_mulEquiv_zmod`: the case of a
  cyclic fundamental group of order `m ≥ 2`.
* `AlgebraicTopology.exists_singularCohomology_two_ne_zero_of_card_eq_two`,
  `AlgebraicTopology.singularCohomologyB.not_injective_kronecker_two_of_card_eq_two`,
  `AlgebraicTopology.subsingleton_singularCohomology_one_int_of_card_eq_two`,
  `AlgebraicTopology.card_singularCohomology_one_zmod_two_of_card_eq_two`: the case of a
  fundamental group with two elements, where moreover `H^1(X; ℤ/2)` has two elements.
* `AlgebraicTopology.exists_antipodal_quotient`,
  `AlgebraicTopology.pathConnectedSpace_of_antipodal`,
  `AlgebraicTopology.card_fundamentalGroup_of_antipodal`: real projective spaces, the quotients
  of a unit sphere by the antipodal map, exist, are path-connected and, when the sphere is simply
  connected, have a fundamental group with two elements at every point; so the results above
  apply to the real projective plane.
-/

universe u v v' w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- The coboundary of singular cochains commutes with a change of coefficients: for an additive
map `f : A → B`, the coboundary of `f ∘ φ` is `f ∘ δ φ`. -/
theorem singularCoboundary_comp_addMonoidHom (R : Type w) [CommRing R] {A : Type v}
    [AddCommGroup A] [Module R A] {B : Type v'} [AddCommGroup B] [Module R B] (f : A →+ B)
    (n : ℕ) (φ : singularCochain X A n) :
    singularCoboundary R X B n (fun σ => f (φ σ)) =
      fun σ => f (singularCoboundary R X A n φ σ) := by
  funext σ
  simp only [singularCoboundary_apply_eq_sum, map_sum, map_zsmul]

/-- Every element of the fundamental group is the class of a loop. -/
theorem exists_fromPath_eq (x : X) (g : FundamentalGroup X x) :
    ∃ γ : Path x x, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g := by
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
  refine ⟨γ, ?_⟩
  change FundamentalGroup.fromPath (Quotient.mk _ γ) = g
  rw [hγ]

/-- An integral `1`-cocycle vanishes on every loop whose class in the fundamental group has
finite order: its value on a loop only depends on the class, additively, and `ℤ` has no
torsion. -/
theorem singularCocycles_one_int_ofPath_eq_zero [PathConnectedSpace X] {x : X}
    (φ : singularCocyclesB ℤ X ℤ 1) (γ : Path x x) {m : ℕ} (hm : m ≠ 0)
    (hγ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ^ m = 1) :
    (φ : singularCochain X ℤ 1) (SingularSimplex.ofPath γ) = 0 := by
  rw [← singularCohomologyOneEquivHom_mk x φ γ]
  have h := map_nsmul (singularCohomologyOneEquivHom ℤ X ℤ x (Submodule.Quotient.mk φ)) m
    (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
  rw [← ofMul_pow, hγ, ofMul_one, map_zero] at h
  exact (smul_eq_zero.1 h.symm).resolve_left hm

/-- **The Bockstein class.**  Let `X` be a path-connected space and `g` an element of its
fundamental group with `g ^ m = 1` on which a homomorphism `χ` to `ℤ/m` does not vanish.  Then
`H^2(X; ℤ)` contains a non-zero class `c` with `m c = 0`. -/
theorem exists_singularCohomology_two_ne_zero_of_pow_eq_one [PathConnectedSpace X] (x : X)
    (m : ℕ) [NeZero m] (χ : Additive (FundamentalGroup X x) →+ ZMod m)
    (g : FundamentalGroup X x) (hg : g ^ m = 1) (hχ : χ (Additive.ofMul g) ≠ 0) :
    ∃ c : singularCohomologyB ℤ X ℤ 2, c ≠ 0 ∧ (m : ℤ) • c = 0 := by
  have hm : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (NeZero.ne m)
  -- a cocycle modulo `m` with homomorphism `χ`, and a loop with class `g`
  obtain ⟨ψ, hψ⟩ := singularCohomologyB.exists_mk_eq
    ((singularCohomologyOneEquivHom ℤ X (ZMod m) x).symm χ)
  obtain ⟨γ, rfl⟩ := exists_fromPath_eq x g
  have hψγ : (ψ : singularCochain X (ZMod m) 1) (SingularSimplex.ofPath γ) ≠ 0 := by
    rw [← singularCohomologyOneEquivHom_mk x ψ γ, hψ, LinearEquiv.apply_symm_apply]
    exact hχ
  -- the integral lift of `ψ` and the quotient of its coboundary by `m`
  let ψt : singularCochain X ℤ 1 := fun σ => ((ψ : singularCochain X (ZMod m) 1) σ).val
  have hred : ∀ σ, ((ψt σ : ℤ) : ZMod m) = (ψ : singularCochain X (ZMod m) 1) σ := fun σ => by
    simp [ψt]
  have hdvd : ∀ σ, (m : ℤ) ∣ singularCoboundary ℤ X ℤ 1 ψt σ := fun σ => by
    have h := congrFun
      (singularCoboundary_comp_addMonoidHom ℤ (Int.castAddHom (ZMod m)) 1 ψt) σ
    have h0 : (fun σ => Int.castAddHom (ZMod m) (ψt σ)) = (ψ : singularCochain X (ZMod m) 1) :=
      funext hred
    rw [h0, mem_singularCocycles_iff.1 ψ.2] at h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).1 h.symm
  let θ : singularCochain X ℤ 2 := fun σ => singularCoboundary ℤ X ℤ 1 ψt σ / (m : ℤ)
  have hθ : (m : ℤ) • θ = singularCoboundary ℤ X ℤ 1 ψt := by
    funext σ
    exact Int.mul_ediv_cancel' (hdvd σ)
  have hθc : θ ∈ singularCocyclesB ℤ X ℤ 2 := by
    rw [mem_singularCocycles_iff]
    have h2 : (m : ℤ) • singularCoboundary ℤ X ℤ 2 θ = 0 := by
      rw [← map_smul, hθ, singularCoboundary_sq_apply]
    funext σ
    exact (smul_eq_zero.1 (congrFun h2 σ)).resolve_left hm
  refine ⟨Submodule.Quotient.mk ⟨θ, hθc⟩, ?_, ?_⟩
  · -- `θ` is not a coboundary
    intro h0
    obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1 h0)
    have hc : ψt - (m : ℤ) • η ∈ singularCocyclesB ℤ X ℤ 1 := by
      rw [mem_singularCocycles_iff, map_sub, map_smul, hη, ← hθ, sub_self]
    have hzero := singularCocycles_one_int_ofPath_eq_zero ⟨_, hc⟩ γ (NeZero.ne m) hg
    apply hψγ
    rw [← hred]
    have hval : ψt (SingularSimplex.ofPath γ) = (m : ℤ) * η (SingularSimplex.ofPath γ) :=
      sub_eq_zero.1 hzero
    rw [hval, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  · -- `m` times the class of `θ` is the class of a coboundary
    rw [← singularCohomologyB.mk_zsmul, singularCohomologyB.mk_eq_zero_iff]
    exact mem_singularCoboundaries_succ_iff.2 ⟨ψt, hθ.symm⟩

/-- The Kronecker pairing of a torsion class of integral cohomology with every integral homology
class vanishes, the values of the pairing being integers. -/
theorem singularCohomologyB.kronecker_int_eq_zero_of_zsmul_eq_zero {n : ℕ} {k : ℤ} (hk : k ≠ 0)
    {c : singularCohomologyB ℤ X ℤ n} (hc : k • c = 0) :
    singularCohomologyB.kronecker ℤ X ℤ n c = 0 := by
  refine LinearMap.ext fun h => ?_
  have h1 : k • singularCohomologyB.kronecker ℤ X ℤ n c h = 0 := by
    rw [← LinearMap.smul_apply, ← map_zsmul, hc, map_zero, LinearMap.zero_apply]
  rw [LinearMap.zero_apply]
  exact (smul_eq_zero.1 h1).resolve_left hk

/-- Let `X` be a path-connected space and `g` an element of its fundamental group with
`g ^ m = 1` on which a homomorphism to `ℤ/m` does not vanish.  Then some non-zero class of
`H^2(X; ℤ)` pairs to zero with every class of `H_2(X; ℤ)`. -/
theorem singularCohomologyB.exists_ne_zero_kronecker_two_eq_zero_of_pow_eq_one
    [PathConnectedSpace X] (x : X) (m : ℕ) [NeZero m]
    (χ : Additive (FundamentalGroup X x) →+ ZMod m) (g : FundamentalGroup X x) (hg : g ^ m = 1)
    (hχ : χ (Additive.ofMul g) ≠ 0) :
    ∃ c : singularCohomologyB ℤ X ℤ 2, c ≠ 0 ∧ singularCohomologyB.kronecker ℤ X ℤ 2 c = 0 := by
  obtain ⟨c, hc, h2⟩ := exists_singularCohomology_two_ne_zero_of_pow_eq_one x m χ g hg hχ
  exact ⟨c, hc, singularCohomologyB.kronecker_int_eq_zero_of_zsmul_eq_zero
    (Int.natCast_ne_zero.2 (NeZero.ne m)) h2⟩

/-- Let `X` be a path-connected space and `g` an element of its fundamental group with
`g ^ m = 1` on which a homomorphism to `ℤ/m` does not vanish.  Then the Kronecker map
`H^2(X; ℤ) → Hom(H_2(X; ℤ), ℤ)` is not injective. -/
theorem singularCohomologyB.not_injective_kronecker_two_of_pow_eq_one
    [PathConnectedSpace X] (x : X) (m : ℕ) [NeZero m]
    (χ : Additive (FundamentalGroup X x) →+ ZMod m) (g : FundamentalGroup X x) (hg : g ^ m = 1)
    (hχ : χ (Additive.ofMul g) ≠ 0) :
    ¬ Function.Injective (singularCohomologyB.kronecker ℤ X ℤ 2) := by
  obtain ⟨c, hc, h0⟩ :=
    singularCohomologyB.exists_ne_zero_kronecker_two_eq_zero_of_pow_eq_one x m χ g hg hχ
  exact fun hinj => hc (hinj (h0.trans (map_zero _).symm))

/-- The first integral cohomology of a path-connected space with finite fundamental group
vanishes: a homomorphism from a finite group to `ℤ` is zero. -/
theorem subsingleton_singularCohomology_one_int_of_finite [PathConnectedSpace X] (x : X)
    [Finite (FundamentalGroup X x)] : Subsingleton (singularCohomologyB ℤ X ℤ 1) := by
  have : Subsingleton (Additive (FundamentalGroup X x) →+ ℤ) := by
    refine ⟨fun f g => ?_⟩
    have key : ∀ f : Additive (FundamentalGroup X x) →+ ℤ, f = 0 := fun f => by
      refine AddMonoidHom.ext fun a => ?_
      have h1 : Nat.card (Additive (FundamentalGroup X x)) • f a = 0 := by
        rw [← map_nsmul, card_nsmul_eq_zero', map_zero]
      rw [AddMonoidHom.zero_apply]
      exact (smul_eq_zero.1 h1).resolve_left Nat.card_pos.ne'
    rw [key f, key g]
  exact (singularCohomologyOneEquivHom ℤ X ℤ x).toEquiv.subsingleton

section Cyclic

/-- A group isomorphic to the cyclic group of order `m ≥ 2` has an element `g` with `g ^ m = 1`
and a homomorphism to `ℤ/m` that does not vanish on `g`. -/
theorem exists_addMonoidHom_zmod_of_mulEquiv {G : Type*} [Group G] {m : ℕ} (hm : 2 ≤ m)
    (e : G ≃* Multiplicative (ZMod m)) :
    ∃ (χ : Additive G →+ ZMod m) (g : G), g ^ m = 1 ∧ χ (Additive.ofMul g) ≠ 0 := by
  have : Fact (1 < m) := ⟨hm⟩
  refine ⟨MonoidHom.toAdditiveLeft e.toMonoidHom, e.symm (Multiplicative.ofAdd 1), ?_, ?_⟩
  · rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero, map_one]
  · change Multiplicative.toAdd (e (e.symm (Multiplicative.ofAdd 1))) ≠ 0
    rw [MulEquiv.apply_symm_apply, toAdd_ofAdd]
    exact one_ne_zero

variable [PathConnectedSpace X] (x : X)

/-- A path-connected space whose fundamental group is cyclic of order `m ≥ 2`, such as a lens
space, has a non-zero class `c` in `H^2(X; ℤ)` with `m c = 0`. -/
theorem exists_singularCohomology_two_ne_zero_of_mulEquiv_zmod {m : ℕ} (hm : 2 ≤ m)
    (e : FundamentalGroup X x ≃* Multiplicative (ZMod m)) :
    ∃ c : singularCohomologyB ℤ X ℤ 2, c ≠ 0 ∧ (m : ℤ) • c = 0 := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨χ, g, hg, hχ⟩ := exists_addMonoidHom_zmod_of_mulEquiv hm e
  exact exists_singularCohomology_two_ne_zero_of_pow_eq_one x m χ g hg hχ

/-- For a path-connected space whose fundamental group is cyclic of order `m ≥ 2`, the Kronecker
map `H^2(X; ℤ) → Hom(H_2(X; ℤ), ℤ)` is not injective. -/
theorem singularCohomologyB.not_injective_kronecker_two_of_mulEquiv_zmod {m : ℕ} (hm : 2 ≤ m)
    (e : FundamentalGroup X x ≃* Multiplicative (ZMod m)) :
    ¬ Function.Injective (singularCohomologyB.kronecker ℤ X ℤ 2) := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨χ, g, hg, hχ⟩ := exists_addMonoidHom_zmod_of_mulEquiv hm e
  exact singularCohomologyB.not_injective_kronecker_two_of_pow_eq_one x m χ g hg hχ

/-- For a path-connected space whose fundamental group is cyclic of order `m ≥ 2`, the first
cohomology with coefficients in `ℤ/m` is not zero. -/
theorem nontrivial_singularCohomology_one_zmod_of_mulEquiv_zmod {m : ℕ} (hm : 2 ≤ m)
    (e : FundamentalGroup X x ≃* Multiplicative (ZMod m)) :
    Nontrivial (singularCohomologyB ℤ X (ZMod m) 1) := by
  obtain ⟨χ, g, -, hχ⟩ := exists_addMonoidHom_zmod_of_mulEquiv hm e
  have : Nontrivial (Additive (FundamentalGroup X x) →+ ZMod m) :=
    ⟨⟨χ, 0, fun h => hχ (by rw [h, AddMonoidHom.zero_apply])⟩⟩
  exact (singularCohomologyOneEquivHom ℤ X (ZMod m) x).toEquiv.nontrivial

end Cyclic

section CardTwo

/-- A group with two elements is isomorphic to the cyclic group of order two. -/
theorem nonempty_mulEquiv_zmod_two_of_card_eq_two {G : Type*} [Group G] (hG : Nat.card G = 2) :
    Nonempty (G ≃* Multiplicative (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hZ : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card]
    rfl
  exact ⟨mulEquivOfPrimeCardEq hG hZ⟩

variable [PathConnectedSpace X] (x : X)

/-- A path-connected space whose fundamental group has two elements, such as a real projective
space of dimension at least two, has a non-zero class `c` in `H^2(X; ℤ)` with `2 c = 0`. -/
theorem exists_singularCohomology_two_ne_zero_of_card_eq_two
    (hX : Nat.card (FundamentalGroup X x) = 2) :
    ∃ c : singularCohomologyB ℤ X ℤ 2, c ≠ 0 ∧ (2 : ℤ) • c = 0 := by
  obtain ⟨e⟩ := nonempty_mulEquiv_zmod_two_of_card_eq_two hX
  exact exists_singularCohomology_two_ne_zero_of_mulEquiv_zmod x le_rfl e

/-- For a path-connected space whose fundamental group has two elements, the Kronecker map
`H^2(X; ℤ) → Hom(H_2(X; ℤ), ℤ)` is not injective. -/
theorem singularCohomologyB.not_injective_kronecker_two_of_card_eq_two
    (hX : Nat.card (FundamentalGroup X x) = 2) :
    ¬ Function.Injective (singularCohomologyB.kronecker ℤ X ℤ 2) := by
  obtain ⟨e⟩ := nonempty_mulEquiv_zmod_two_of_card_eq_two hX
  exact singularCohomologyB.not_injective_kronecker_two_of_mulEquiv_zmod x le_rfl e

/-- The first integral cohomology of a path-connected space whose fundamental group has two
elements vanishes. -/
theorem subsingleton_singularCohomology_one_int_of_card_eq_two
    (hX : Nat.card (FundamentalGroup X x) = 2) : Subsingleton (singularCohomologyB ℤ X ℤ 1) := by
  have : Finite (FundamentalGroup X x) := Nat.finite_of_card_ne_zero (by omega)
  exact subsingleton_singularCohomology_one_int_of_finite x

/-- The first cohomology with coefficients in `ℤ/2` of a path-connected space whose fundamental
group has two elements has two elements: a homomorphism from the fundamental group to `ℤ/2` is
determined by its value on the non-trivial element, which may be either element of `ℤ/2`. -/
theorem card_singularCohomology_one_zmod_two_of_card_eq_two
    (hX : Nat.card (FundamentalGroup X x) = 2) :
    Nat.card (singularCohomologyB ℤ X (ZMod 2) 1) = 2 := by
  obtain ⟨e⟩ := nonempty_mulEquiv_zmod_two_of_card_eq_two hX
  obtain ⟨χ, g, -, hχ⟩ := exists_addMonoidHom_zmod_of_mulEquiv le_rfl e
  have hg1 : g ≠ 1 := fun h => hχ (by rw [h, ofMul_one, map_zero])
  have hall : ∀ a : FundamentalGroup X x, a = 1 ∨ a = g := fun a => by
    obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : FundamentalGroup X x)).1 hX
    by_cases ha : a = 1
    · exact Or.inl ha
    · exact Or.inr ((hy a ha).trans (hy g hg1).symm)
  have hbij : Function.Bijective
      fun f : Additive (FundamentalGroup X x) →+ ZMod 2 => f (Additive.ofMul g) := by
    refine ⟨fun f₁ f₂ h => AddMonoidHom.ext fun a => ?_, fun b => ?_⟩
    · rcases hall a.toMul with ha | ha
      · have h0 : a = 0 := ha
        rw [h0, map_zero, map_zero]
      · have h0 : a = Additive.ofMul g := ha
        rw [h0]
        exact h
    · by_cases hb : b = 0
      · exact ⟨0, by rw [hb]; rfl⟩
      · refine ⟨χ, ?_⟩
        have key : ∀ c d : ZMod 2, c ≠ 0 → d ≠ 0 → c = d := by decide
        exact key _ _ hχ hb
  rw [Nat.card_congr (singularCohomologyOneEquivHom ℤ X (ZMod 2) x).toEquiv,
    Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card]
  rfl

end CardTwo

section ProjectiveSpace

/-- The unit sphere of `ℝ`, the group `{1, -1}`, has two elements. -/
theorem card_unitSphere_real : Nat.card (Metric.sphere (0 : ℝ) 1) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨1, ⟨-1, by simp⟩, fun h => ?_, ?_⟩
  · have h1 : (1 : ℝ) = -1 := congrArg Subtype.val h
    norm_num at h1
  · refine Set.eq_univ_of_forall fun c => ?_
    rcases Surface.coe_unitSphere_real c with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Real projective spaces exist: the unit sphere of a real normed space has a quotient map
whose fibres are the pairs of antipodal points, the projection to the quotient by the relation
that identifies `v` with `-v`. -/
theorem exists_antipodal_quotient (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ (Y : Type v) (_ : TopologicalSpace Y) (q : Metric.sphere (0 : E) 1 → Y),
      Topology.IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w := by
  let s : Setoid (Metric.sphere (0 : E) 1) :=
    { r := fun v w => v = w ∨ v = -w
      iseqv :=
        { refl := fun v => Or.inl rfl
          symm := fun {v w} h => h.elim (fun h => Or.inl h.symm)
            fun h => Or.inr (by rw [h, neg_neg])
          trans := fun {u v w} h1 h2 => by
            rcases h1 with rfl | rfl
            · exact h2
            · rcases h2 with rfl | rfl
              · exact Or.inr rfl
              · exact Or.inl (neg_neg w) } }
  exact ⟨Quotient s, inferInstance, Quotient.mk s, isQuotientMap_quotient_mk',
    fun v w => Quotient.eq (r := s)⟩

variable {Y : Type u} [TopologicalSpace Y] {q : Metric.sphere (0 : E) 1 → Y}

omit [NormedSpace ℝ E] in
/-- A quotient of a path-connected unit sphere is path-connected. -/
theorem pathConnectedSpace_of_antipodal [PathConnectedSpace (Metric.sphere (0 : E) 1)]
    (hq : Topology.IsQuotientMap q) : PathConnectedSpace Y :=
  hq.surjective.pathConnectedSpace hq.continuous

/-- The fundamental group of a real projective space, the quotient of a simply connected unit
sphere by the antipodal map, has two elements at every point. -/
theorem card_fundamentalGroup_of_antipodal [SimplyConnectedSpace (Metric.sphere (0 : E) 1)]
    (hq : Topology.IsQuotientMap q) (hfib : ∀ v w, q v = q w ↔ v = w ∨ v = -w) (y : Y) :
    Nat.card (FundamentalGroup Y y) = 2 := by
  obtain ⟨x, rfl⟩ := hq.surjective y
  have hcov := Surface.isQuotientCoveringMap_of_antipodal hq
    (fun x y => by rw [hfib, eq_comm, eq_comm (a := x) (b := -y), neg_eq_iff_eq_neg])
  rw [Nat.card_congr (hcov.fundamentalGroupEquiv (x := q x) ⟨x, rfl⟩).toEquiv,
    Nat.card_congr MulOpposite.opEquiv.symm, card_unitSphere_real]

end ProjectiveSpace

end AlgebraicTopology
