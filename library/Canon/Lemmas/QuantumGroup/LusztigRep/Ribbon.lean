/-
The ribbon condition for the twist of `Rep_q^fd(G)`.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.Braided
import Canon.Lemmas.QuantumGroup.LusztigRep.LowestWeight
import Canon.Lemmas.QuantumGroup.LusztigRep.Twist
import Canon.Lemmas.QuantumGroup.RepFd.WeylInvariance

/-!
# The twist of `Rep_q^fd(G)` is a ribbon structure

Let `G` be a connected reductive group with weight lattice `Λ`, `k` a commutative ring, `q` a
unit of `k`, and let `Rep_q^fd(G)` carry a braiding that exchanges `v ⊗ w` into `χ x y • w ⊗ v`
whenever `v` has degree `x`, `w` has degree `y`, and either `v` is killed by all the divided
powers `E_i^(n)` or `w` is killed by all the divided powers `F_i^(n)`, `n ≠ 0`: the two
normalisations of the R-matrix braiding `flip ∘ Π Θ⁻¹` with diagonal part `χ = q ^ B`.  Let
`θ = FreeLusztigRep.twist φ hφ` be the twist of a homomorphism `φ : Λ → ℤ/2` vanishing on the
roots.

* `QuantumGroup.FreeLusztigRep.comp_twist_hom_app_of_forall_F_eq_zero`: the transpose of `θ_X`
  multiplies a linear form of degree `y` on `X` killed by all `F_i^(n)` by
  `(-1) ^ φ y * q ^ (-⟨y, 2ρ⟩) * χ (y, y)`.
* `QuantumGroup.FreeLusztigRep.isRibbon_twist`: if `2 ≠ 0` and `q` is not a root of unity in
  `k`, `χ` is a braiding form, and `k` is contained in an algebraically closed field that is
  flat over `k`, then `θ` is a ribbon structure: `(θ_X)^* = θ_{X^*}`.  Both sides are
  endomorphisms of `X^*`, so it suffices to compare them on the lowest weight vectors of `X^*`;
  there `θ_{X^*}` is computed by carrying the lowest weight vectors to highest weight vectors
  with the braid elements of a longest word, and the two scalars agree because `χ`, the sign
  and `⟨·, 2ρ⟩` are compatible with the longest element of the Weyl group.
* `QuantumGroup.FreeLusztigRep.isRibbon_twist_of_isDomain`: for an integral domain `k` no field is
  needed (an algebraic closure of the field of fractions serves).
* `QuantumGroup.FreeLusztigRep.isRibbon_twist_braidedCategory`,
  `QuantumGroup.FreeLusztigRep.twist_braidedCategory_hom_app_apply`: for the R-matrix braiding
  `FreeLusztigRep.braidedCategory hq hχ` over an integral domain, the twist is a ribbon structure
  and multiplies the highest weight vectors of weight `x` by
  `(-1) ^ φ x * q ^ ⟨x, 2ρ⟩ * χ (x, x)`.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

namespace FreeLusztigRep

section general

variable [BraidedCategory (FreeLusztigRep G k q)] (φ : Λ →+ ZMod 2)
  (hφ : ∀ i, φ (G.root i) = 0)

/-- The transpose of the twist on a lowest weight form: if the braiding of `Rep_q^fd(G)`
exchanges `v ⊗ w` into `χ x y • w ⊗ v` whenever `v` has degree `x` and `w` is a vector of degree
`y` killed by all the divided powers `F_i^(n)`, `n ≠ 0`, then for a linear form `f` of degree
`y` on `X` that is killed by all `F_i^(n)`, `n ≠ 0`, in the dual of `X`, the composite of `f`
with the twist of `X` is `(-1) ^ φ y * q ^ (-⟨y, 2ρ⟩) * (χ (-y) y)⁻¹` times `f`. -/
theorem comp_twist_hom_app_of_forall_F_eq_zero (χ : Λ → Λ → kˣ)
    (hβ : ∀ (X Y : FreeLusztigRep G k q) (x y : Λ) (v : X.obj.V) (w : Y.obj.V),
      v ∈ X.obj.weight x → w ∈ Y.obj.weight y →
      (∀ i n, n ≠ 0 → Y.obj.ρ (RestrictedUq.F G.latticeDatum k q i n) w = 0) →
      (β_ X Y).hom.hom.1 (v ⊗ₜ[k] w) = ((χ x y : kˣ) : k) • (w ⊗ₜ[k] v))
    (X : FreeLusztigRep G k q) {y : Λ} {f : Module.Dual k X.obj.V}
    (hf : f ∈ X.obj.dualWeight y)
    (hF : ∀ i n, n ≠ 0 →
      (Xᘁ : FreeLusztigRep G k q).obj.ρ (RestrictedUq.F G.latticeDatum k q i n) f = 0) :
    f ∘ₗ ((twist φ hφ).hom.app X).hom.1 =
      ((G.pivotUnit q φ (-y) * (χ (-y) y)⁻¹ : kˣ) : k) • f := by
  obtain ⟨t, ht⟩ : ∃ t : X.obj ⟶ X.obj, t = ((twist φ hφ).hom.app X).hom := ⟨_, rfl⟩
  rw [← ht]
  refine X.obj.linearMap_ext fun x v hv => ?_
  have hv' : t.1 v ∈ X.obj.weight x := t.2.2 x v hv
  rw [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
  by_cases hx : x = -y
  · have hu : (TensorCat.drinfeldMorphism X).hom.1 (t.1 v) =
        (pivotalIso φ hφ X).hom.hom.1 v := by
      rw [ht]
      exact congrArg
        (fun u : X ⟶ ((Xᘁ : FreeLusztigRep G k q)ᘁ : FreeLusztigRep G k q) => u.hom.1 v)
        (twist_hom_app_comp_drinfeldMorphism φ hφ X)
    have h1 := drinfeldMorphism_apply X (t.1 v) f
    rw [hβ X (Xᘁ : FreeLusztigRep G k q) x y (t.1 v) f hv' hf hF, hu] at h1
    have h2 : f (X.obj.pivot φ v) = ((χ x y : kˣ) : k) * f (t.1 v) :=
      (pivotalIso_hom_apply φ hφ X v f).symm.trans (h1.trans
        ((LinearMap.map_smul (ε_ X (Xᘁ : FreeLusztigRep G k q)).hom.1 _ _).trans rfl))
    rw [X.obj.pivot_apply_of_mem φ hv, map_smul, smul_eq_mul, hx] at h2
    rw [Units.val_mul, mul_assoc, mul_comm _ (f v), ← mul_assoc, h2, mul_comm, ← mul_assoc,
      Units.inv_mul, one_mul]
  · rw [hf x hx _ hv', hf x hx _ hv, mul_zero]

variable {χ : Λ → Λ → kˣ} (hχ : Uq.IsBraidingForm G q χ)
  (hβ : ∀ (X Y : FreeLusztigRep G k q) (x y : Λ) (v : X.obj.V) (w : Y.obj.V),
    v ∈ X.obj.weight x → w ∈ Y.obj.weight y →
    (∀ i n, n ≠ 0 → X.obj.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0) →
    (β_ X Y).hom.hom.1 (v ⊗ₜ[k] w) = ((χ x y : kˣ) : k) • (w ⊗ₜ[k] v))
  (hβ' : ∀ (X Y : FreeLusztigRep G k q) (x y : Λ) (v : X.obj.V) (w : Y.obj.V),
    v ∈ X.obj.weight x → w ∈ Y.obj.weight y →
    (∀ i n, n ≠ 0 → Y.obj.ρ (RestrictedUq.F G.latticeDatum k q i n) w = 0) →
    (β_ X Y).hom.hom.1 (v ⊗ₜ[k] w) = ((χ x y : kˣ) : k) • (w ⊗ₜ[k] v))

include hχ hβ hβ'

/-- **The twist of `Rep_q^fd(G)` is a ribbon structure.**  Let `k` be a ring in which `2 ≠ 0`
and `q` is not a root of unity, contained in an algebraically closed field `L` that is flat over
`k`, and let `χ` be a braiding form with values in the units of `k`.  Let `Rep_q^fd(G)` carry a
braiding that exchanges `v ⊗ w` into `χ x y • w ⊗ v` whenever `v` has degree `x`, `w` has degree
`y`, and either `v` is killed by all `E_i^(n)`, `n ≠ 0`, or `w` is killed by all `F_i^(n)`,
`n ≠ 0`.  Then the twist of a homomorphism `φ : Λ → ℤ/2` that vanishes on the simple roots
satisfies `(θ_X)^* = θ_{X^*}` for every object `X`, and the balancing axiom: it is a ribbon
structure. -/
theorem isRibbon_twist (L : Type*) [Field L] [IsAlgClosed L] [Algebra k L] [FaithfulSMul k L]
    [Module.Flat k L] (h2 : (2 : k) ≠ 0) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    TensorCat.IsRibbon (twist (k := k) (q := q) φ hφ) := by
  classical
  have hinj := FaithfulSMul.algebraMap_injective k L
  have hqL : ((Units.map (algebraMap k L : k →* L) q : Lˣ) : L) = algebraMap k L q := rfl
  have hqL' : ∀ n : ℕ, n ≠ 0 → Units.map (algebraMap k L : k →* L) q ^ n ≠ 1 :=
    fun n hn h => hq n hn (Units.map_injective (f := (algebraMap k L : k →* L)) hinj
      (by rw [map_pow, h, map_one]))
  have h2L : (2 : L) ≠ 0 := fun h => h2 (hinj (by rw [map_ofNat, h, map_zero]))
  refine ⟨isTwist_twist φ hφ, fun X => ?_⟩
  obtain ⟨u, hu⟩ := G.isFiniteType.exists_isLongestWord
  have hc : ∀ y, G.pivotUnit q φ (G.weightWord u y) *
      (χ (G.weightWord u y) (-G.weightWord u y))⁻¹ =
      G.pivotUnit q φ (-y) * (χ (-y) y)⁻¹ := fun y => by
    rw [G.pivotUnit_weightWord q hφ hu, hχ.neg_right, hχ.weightWord, hχ.neg_left]
  change rightAdjointMate ((twist φ hφ).hom.app X) =
    (twist φ hφ).hom.app (Xᘁ : FreeLusztigRep G k q)
  refine ObjectProperty.hom_ext _
    (LusztigRep.hom_ext_of_forall_F_apply_eq_zero hqL hqL' h2L fun y g hg hF => ?_)
  have hF' : ∀ i n, n ≠ 0 →
      (Xᘁ : FreeLusztigRep G k q).obj.ρ (RestrictedUq.F G.latticeDatum k q i n) g = 0 :=
    fun i n hn =>
      (Xᘁ : FreeLusztigRep G k q).obj.rho_F_apply_eq_zero_of_one hqL hqL' (hF i) hn
  have hR := LusztigRep.apply_eq_smul_of_forall_F_apply_eq_zero hqL hqL'
    (Xᘁ : FreeLusztigRep G k q).obj hu ((twist φ hφ).hom.app (Xᘁ : FreeLusztigRep G k q)).hom
    (fun x => ((G.pivotUnit q φ x * (χ x (-x))⁻¹ : kˣ) : k))
    (fun x v hv hE => twist_hom_app_apply_of_forall_E_eq_zero φ hφ χ hβ
      (Xᘁ : FreeLusztigRep G k q) hv fun i n hn =>
        (Xᘁ : FreeLusztigRep G k q).obj.rho_E_apply_eq_zero_of_one hqL hqL' (hE i) hn) hg hF
  have hL := comp_twist_hom_app_of_forall_F_eq_zero φ hφ χ hβ' X hg hF'
  rw [hR, hc]
  refine LinearMap.ext fun x => ?_
  exact (rightAdjointMate_apply ((twist φ hφ).hom.app X) g x).trans
    (LinearMap.congr_fun hL x)

/-- **The twist of `Rep_q^fd(G)` over an integral domain is a ribbon structure.**  Let `k` be
an integral domain in which `2 ≠ 0` and `q` is not a root of unity, and let `χ` be a braiding
form with values in the units of `k`.  Let `Rep_q^fd(G)` carry a braiding that exchanges `v ⊗ w`
into `χ x y • w ⊗ v` whenever `v` has degree `x`, `w` has degree `y`, and either `v` is killed
by all `E_i^(n)`, `n ≠ 0`, or `w` is killed by all `F_i^(n)`, `n ≠ 0`.  Then the twist of a
homomorphism `φ : Λ → ℤ/2` that vanishes on the simple roots is a ribbon structure. -/
theorem isRibbon_twist_of_isDomain [IsDomain k] (h2 : (2 : k) ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) : TensorCat.IsRibbon (twist (k := k) (q := q) φ hφ) :=
  have : FaithfulSMul k (AlgebraicClosure (FractionRing k)) :=
    FaithfulSMul.trans k (FractionRing k) (AlgebraicClosure (FractionRing k))
  have : Module.Flat k (AlgebraicClosure (FractionRing k)) :=
    Module.Flat.trans k (FractionRing k) (AlgebraicClosure (FractionRing k))
  isRibbon_twist φ hφ hχ hβ hβ' (AlgebraicClosure (FractionRing k)) h2 hq

end general

section rMatrix

variable [IsDomain k] (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {χ : Λ → Λ → kˣ}
  (hχ : Uq.IsBraidingForm G q χ) (φ : Λ →+ ZMod 2) (hφ : ∀ i, φ (G.root i) = 0)

/-- **`Rep_q^fd(G)` is a ribbon category**: over an integral domain `k` in which `2 ≠ 0` and `q`
is not a root of unity, for the R-matrix braiding `FreeLusztigRep.braidedCategory hq hχ` of a
braiding form `χ`, the twist of a homomorphism `φ : Λ → ℤ/2` that vanishes on the simple roots
is a ribbon structure. -/
theorem isRibbon_twist_braidedCategory (h2 : (2 : k) ≠ 0) :
    letI := braidedCategory hq hχ
    TensorCat.IsRibbon (twist (k := k) (q := q) φ hφ) :=
  letI := braidedCategory hq hχ
  isRibbon_twist_of_isDomain φ hφ hχ
    (fun X Y _ _ _ _ hv hw hE =>
      braiding_hom_tmul_of_forall_E_eq_zero hq hχ X Y hv (fun i => hE i 1 one_ne_zero) hw)
    (fun X Y _ _ _ _ hv hw hF =>
      braiding_hom_tmul_of_forall_F_eq_zero hq hχ X Y hv hw fun i => hF i 1 one_ne_zero)
    h2 hq

/-- **The twist on highest weight vectors**: for the R-matrix braiding
`FreeLusztigRep.braidedCategory hq hχ` of a braiding form `χ`, the twist of `φ` multiplies every
vector `v` of degree `x` killed by all `E_i^(1)` by `(-1) ^ φ x * q ^ ⟨x, 2ρ⟩ * χ (x, x)`: for
`χ = q ^ B` this is `(-1) ^ φ x * q ^ B(x, x + 2ρ)`. -/
theorem twist_braidedCategory_hom_app_apply (X : FreeLusztigRep G k q) {x : Λ} {v : X.obj.V}
    (hv : v ∈ X.obj.weight x)
    (hE : ∀ i, X.obj.ρ (RestrictedUq.E G.latticeDatum k q i 1) v = 0) :
    letI := braidedCategory hq hχ
    ((twist φ hφ).hom.app X).hom.1 v = ((G.pivotUnit q φ x * χ x x : kˣ) : k) • v := by
  let _ := braidedCategory hq hχ
  have h := twist_hom_app_apply_of_forall_E_eq_zero φ hφ χ
    (fun X Y _ _ _ _ hv hw hE =>
      braiding_hom_tmul_of_forall_E_eq_zero hq hχ X Y hv (fun i => hE i 1 one_ne_zero) hw)
    X hv fun i n hn => X.obj.rho_E_apply_eq_zero_of_one
      (L := FractionRing k) (qL := Units.map (algebraMap k (FractionRing k) : k →* _) q) rfl
      (fractionRing_pow_ne_one hq) (hE i) hn
  rwa [hχ.neg_right, inv_inv] at h

end rMatrix

end FreeLusztigRep

end QuantumGroup
