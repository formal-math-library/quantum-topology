/-
The braiding and the twist of `Rep_q^fd(G)` are determined by their values on highest weight
vectors.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.HighestWeight
import Canon.Lemmas.QuantumGroup.LusztigRep.Ribbon

/-!
# Uniqueness of the braiding and of the twist of `Rep_q^fd(G)`

Let `G` be a connected reductive group with weight lattice `Λ`, `k` a commutative ring contained
in an algebraically closed field `L` that is flat over `k`, in which `2 ≠ 0` and the unit `q` of
`k` is not a root of unity; for instance an integral domain in which `2 ≠ 0` and `q` is not a
root of unity.  The morphisms of the category `Rep_q^fd(G)` of the objects that are free of
finite rank are determined by their values on highest weight vectors:

* `FreeLusztigRep.hom_ext_tensor_of_forall_E_apply_eq_zero`: two morphisms `X ⊗ Y ⟶ Z` that agree
  on the tensors `v ⊗ w` of a homogeneous vector `v` killed by all `E_i^(1)` and a homogeneous
  vector `w` are equal;
* `FreeLusztigRep.braidedCategory_eq_of_forall_E_eq_zero`: two braidings that both send such
  `v ⊗ w` to `χ (x, y) • w ⊗ v`, for `v` of degree `x` and `w` of degree `y`, are equal;
* `FreeLusztigRep.natIso_eq_of_forall_E_eq_zero`: two natural automorphisms of the identity
  functor that both multiply such `v` by `c x` are equal.

The forms `FreeLusztigRep.hom_ext_tensor_of_isDomain`,
`FreeLusztigRep.braidedCategory_eq_of_isDomain` and `FreeLusztigRep.natIso_eq_of_isDomain` are
those for an integral domain.  With the
constructions of the braiding and of the twist they give, over an integral domain in which
`2 ≠ 0` and `q` is not a root of unity and for a braiding form `χ`:

* `FreeLusztigRep.existsUnique_braidedCategory`: there is exactly one braiding of `Rep_q^fd(G)`
  that exchanges `v ⊗ w` into `χ (x, y) • w ⊗ v` for highest weight vectors `v`;
* `FreeLusztigRep.existsUnique_isRibbon_twist`: for this braiding and a homomorphism
  `φ : Λ → ℤ/2` that vanishes on the simple roots there is exactly one ribbon structure that
  multiplies the highest weight vectors of weight `x` by `(-1) ^ φ x * q ^ ⟨x, 2ρ⟩ * χ (x, x)`.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

/-- Two linear maps on `M ⊗ N` that agree on the tensors `m ⊗ n` for a given `m` have tensor
products with the identity of `Q` that agree on the tensors `(m ⊗ n) ⊗ x`, hence on the image
of `m ⊗ t` for every `t` in `N ⊗ Q`. -/
theorem TensorProduct.map_id_assoc_symm_tmul_congr {k M N P Q : Type*} [CommRing k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P]
    [AddCommGroup Q] [Module k Q] {f g : M ⊗[k] N →ₗ[k] P} {m : M}
    (h : ∀ n, f (m ⊗ₜ[k] n) = g (m ⊗ₜ[k] n)) (t : N ⊗[k] Q) :
    TensorProduct.map f (LinearMap.id : Q →ₗ[k] Q)
        ((TensorProduct.assoc k M N Q).symm (m ⊗ₜ[k] t)) =
      TensorProduct.map g (LinearMap.id : Q →ₗ[k] Q)
        ((TensorProduct.assoc k M N Q).symm (m ⊗ₜ[k] t)) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
  | tmul n x =>
    rw [TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, h n]
  | add s t hs ht => rw [TensorProduct.tmul_add, map_add, map_add, map_add, hs, ht]

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

namespace FreeLusztigRep

section field

variable {L : Type*} [Field L] [IsAlgClosed L] [Algebra k L] [FaithfulSMul k L]
  [Module.Flat k L] {qL : Lˣ} (hqL : (qL : L) = algebraMap k L q)
  (hq : ∀ n : ℕ, n ≠ 0 → qL ^ n ≠ 1) (h2 : (2 : L) ≠ 0)

include hqL hq h2

/-- **Morphisms out of a tensor product are determined by the highest weight vectors of the
first factor.**  Let `k` be a ring contained in an algebraically closed field `L` that is flat
over `k`, in which `2 ≠ 0` and `q` is not a root of unity.  Two morphisms `X ⊗ Y ⟶ Z` of
`Rep_q^fd(G)` that agree on `v ⊗ w` for every homogeneous vector `v` of `X` killed by all
`E_i^(1)` and every homogeneous vector `w` of `Y` are equal. -/
theorem hom_ext_tensor_of_forall_E_apply_eq_zero {X Y Z : FreeLusztigRep G k q}
    {f g : X ⊗ Y ⟶ Z}
    (h : ∀ x, ∀ v ∈ X.obj.weight x,
      (∀ i, X.obj.ρ (RestrictedUq.E G.latticeDatum k q i 1) v = 0) →
        ∀ y, ∀ w ∈ Y.obj.weight y, f.hom.1 (v ⊗ₜ[k] w) = g.hom.1 (v ⊗ₜ[k] w)) : f = g := by
  refine (tensorRightHomEquiv X Y (Yᘁ : FreeLusztigRep G k q) Z).injective ?_
  refine ObjectProperty.hom_ext _
    (LusztigRep.hom_ext_of_forall_E_apply_eq_zero hqL hq h2 fun x v hv hE => ?_)
  have h' : ∀ w : Y.obj.V, f.hom.1 (v ⊗ₜ[k] w) = g.hom.1 (v ⊗ₜ[k] w) := fun w =>
    LinearMap.congr_fun (Y.obj.linearMap_ext
      (f := f.hom.1 ∘ₗ TensorProduct.mk k X.obj.V Y.obj.V v)
      (g := g.hom.1 ∘ₗ TensorProduct.mk k X.obj.V Y.obj.V v) (h x v hv hE)) w
  exact TensorProduct.map_id_assoc_symm_tmul_congr (f := f.hom.1) (g := g.hom.1) h'
    ((η_ Y (Yᘁ : FreeLusztigRep G k q)).hom.1 (1 : k))

/-- **The braiding of `Rep_q^fd(G)` is determined by its values on highest weight vectors.**
Let `k` be a ring contained in an algebraically closed field `L` that is flat over `k`, in which
`2 ≠ 0` and `q` is not a root of unity, and let `χ` be a function on pairs of weights.  Two
braidings of `Rep_q^fd(G)` that both exchange `v ⊗ w` into `χ (x, y) • w ⊗ v` whenever `v` has
degree `x` and is killed by all `E_i^(n)`, `n ≠ 0`, and `w` has degree `y`, are equal. -/
theorem braidedCategory_eq_of_forall_E_eq_zero (B₁ B₂ : BraidedCategory (FreeLusztigRep G k q))
    (χ : Λ → Λ → kˣ)
    (h₁ : ∀ (X Y : FreeLusztigRep G k q) (x y : Λ) (v : X.obj.V) (w : Y.obj.V),
      v ∈ X.obj.weight x → w ∈ Y.obj.weight y →
      (∀ i n, n ≠ 0 → X.obj.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0) →
      (B₁.braiding X Y).hom.hom.1 (v ⊗ₜ[k] w) = ((χ x y : kˣ) : k) • (w ⊗ₜ[k] v))
    (h₂ : ∀ (X Y : FreeLusztigRep G k q) (x y : Λ) (v : X.obj.V) (w : Y.obj.V),
      v ∈ X.obj.weight x → w ∈ Y.obj.weight y →
      (∀ i n, n ≠ 0 → X.obj.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0) →
      (B₂.braiding X Y).hom.hom.1 (v ⊗ₜ[k] w) = ((χ x y : kˣ) : k) • (w ⊗ₜ[k] v)) :
    B₁ = B₂ := by
  have h : ∀ X Y : FreeLusztigRep G k q, B₁.braiding X Y = B₂.braiding X Y := fun X Y =>
    Iso.ext (hom_ext_tensor_of_forall_E_apply_eq_zero hqL hq h2 fun x v hv hE y w hw => by
      have hE' : ∀ i n, n ≠ 0 → X.obj.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0 :=
        fun i n hn => X.obj.rho_E_apply_eq_zero_of_one hqL hq (hE i) hn
      rw [h₁ X Y x y v w hv hw hE', h₂ X Y x y v w hv hw hE'])
  cases B₁
  cases B₂
  congr
  funext X Y
  exact h X Y

/-- **A natural automorphism of the identity functor of `Rep_q^fd(G)` is determined by its
values on highest weight vectors.**  Let `k` be a ring contained in an algebraically closed
field `L` that is flat over `k`, in which `2 ≠ 0` and `q` is not a root of unity, and let `c` be
a function on the weights.  Two natural automorphisms of the identity functor that both
multiply by `c x` the vectors of degree `x` killed by all `E_i^(n)`, `n ≠ 0`, are equal. -/
theorem natIso_eq_of_forall_E_eq_zero
    (θ₁ θ₂ : 𝟭 (FreeLusztigRep G k q) ≅ 𝟭 (FreeLusztigRep G k q)) (c : Λ → k)
    (h₁ : ∀ (X : FreeLusztigRep G k q) (x : Λ) (v : X.obj.V), v ∈ X.obj.weight x →
      (∀ i n, n ≠ 0 → X.obj.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0) →
      (θ₁.hom.app X).hom.1 v = c x • v)
    (h₂ : ∀ (X : FreeLusztigRep G k q) (x : Λ) (v : X.obj.V), v ∈ X.obj.weight x →
      (∀ i n, n ≠ 0 → X.obj.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0) →
      (θ₂.hom.app X).hom.1 v = c x • v) : θ₁ = θ₂ := by
  refine Iso.ext (NatTrans.ext (funext fun X => ObjectProperty.hom_ext _
    (LusztigRep.hom_ext_of_forall_E_apply_eq_zero hqL hq h2 fun x v hv hE => ?_)))
  have hE' : ∀ i n, n ≠ 0 → X.obj.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0 :=
    fun i n hn => X.obj.rho_E_apply_eq_zero_of_one hqL hq (hE i) hn
  exact (h₁ X x v hv hE').trans (h₂ X x v hv hE').symm

end field

section domain

variable [IsDomain k] (h2 : (2 : k) ≠ 0) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- An integral domain acts faithfully on an algebraic closure of its field of fractions. -/
theorem algebraMap_algebraicClosure_injective :
    Function.Injective (algebraMap k (AlgebraicClosure (FractionRing k))) :=
  have : FaithfulSMul k (AlgebraicClosure (FractionRing k)) :=
    FaithfulSMul.trans k (FractionRing k) (AlgebraicClosure (FractionRing k))
  FaithfulSMul.algebraMap_injective k (AlgebraicClosure (FractionRing k))

include hq in
/-- If `q` is not a root of unity in an integral domain `k`, then its image in an algebraic
closure of the field of fractions of `k` is not a root of unity. -/
theorem algebraicClosure_pow_ne_one (n : ℕ) (hn : n ≠ 0) :
    Units.map (algebraMap k (AlgebraicClosure (FractionRing k)) :
      k →* AlgebraicClosure (FractionRing k)) q ^ n ≠ 1 := by
  intro h
  refine hq n hn (Units.map_injective
    (f := (algebraMap k (AlgebraicClosure (FractionRing k)) :
      k →* AlgebraicClosure (FractionRing k)))
    algebraMap_algebraicClosure_injective ?_)
  rw [map_pow, h, map_one]

include h2 in
/-- If `2 ≠ 0` in an integral domain `k`, then `2 ≠ 0` in an algebraic closure of the field of
fractions of `k`. -/
theorem algebraicClosure_two_ne_zero : (2 : AlgebraicClosure (FractionRing k)) ≠ 0 := fun h =>
  h2 (algebraMap_algebraicClosure_injective (by rw [map_ofNat, h, map_zero]))

include h2 hq

/-- **Morphisms out of a tensor product are determined by the highest weight vectors of the
first factor**, over an integral domain `k` in which `2 ≠ 0` and `q` is not a root of unity: two
morphisms `X ⊗ Y ⟶ Z` of `Rep_q^fd(G)` that agree on `v ⊗ w` for every homogeneous vector `v`
of `X` killed by all `E_i^(1)` and every homogeneous vector `w` of `Y` are equal. -/
theorem hom_ext_tensor_of_isDomain {X Y Z : FreeLusztigRep G k q} {f g : X ⊗ Y ⟶ Z}
    (h : ∀ x, ∀ v ∈ X.obj.weight x,
      (∀ i, X.obj.ρ (RestrictedUq.E G.latticeDatum k q i 1) v = 0) →
        ∀ y, ∀ w ∈ Y.obj.weight y, f.hom.1 (v ⊗ₜ[k] w) = g.hom.1 (v ⊗ₜ[k] w)) : f = g :=
  have : FaithfulSMul k (AlgebraicClosure (FractionRing k)) :=
    FaithfulSMul.trans k (FractionRing k) (AlgebraicClosure (FractionRing k))
  have : Module.Flat k (AlgebraicClosure (FractionRing k)) :=
    Module.Flat.trans k (FractionRing k) (AlgebraicClosure (FractionRing k))
  hom_ext_tensor_of_forall_E_apply_eq_zero (L := AlgebraicClosure (FractionRing k)) rfl
    (algebraicClosure_pow_ne_one hq) (algebraicClosure_two_ne_zero h2) h

/-- **The braiding of `Rep_q^fd(G)` is determined by its values on highest weight vectors**,
over an integral domain `k` in which `2 ≠ 0` and `q` is not a root of unity: two braidings that
both exchange `v ⊗ w` into `χ (x, y) • w ⊗ v` whenever `v` has degree `x` and is killed by all
`E_i^(n)`, `n ≠ 0`, and `w` has degree `y`, are equal. -/
theorem braidedCategory_eq_of_isDomain (B₁ B₂ : BraidedCategory (FreeLusztigRep G k q))
    (χ : Λ → Λ → kˣ)
    (h₁ : ∀ (X Y : FreeLusztigRep G k q) (x y : Λ) (v : X.obj.V) (w : Y.obj.V),
      v ∈ X.obj.weight x → w ∈ Y.obj.weight y →
      (∀ i n, n ≠ 0 → X.obj.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0) →
      (B₁.braiding X Y).hom.hom.1 (v ⊗ₜ[k] w) = ((χ x y : kˣ) : k) • (w ⊗ₜ[k] v))
    (h₂ : ∀ (X Y : FreeLusztigRep G k q) (x y : Λ) (v : X.obj.V) (w : Y.obj.V),
      v ∈ X.obj.weight x → w ∈ Y.obj.weight y →
      (∀ i n, n ≠ 0 → X.obj.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0) →
      (B₂.braiding X Y).hom.hom.1 (v ⊗ₜ[k] w) = ((χ x y : kˣ) : k) • (w ⊗ₜ[k] v)) :
    B₁ = B₂ :=
  have : FaithfulSMul k (AlgebraicClosure (FractionRing k)) :=
    FaithfulSMul.trans k (FractionRing k) (AlgebraicClosure (FractionRing k))
  have : Module.Flat k (AlgebraicClosure (FractionRing k)) :=
    Module.Flat.trans k (FractionRing k) (AlgebraicClosure (FractionRing k))
  braidedCategory_eq_of_forall_E_eq_zero (L := AlgebraicClosure (FractionRing k)) rfl
    (algebraicClosure_pow_ne_one hq) (algebraicClosure_two_ne_zero h2) B₁ B₂ χ h₁ h₂

/-- **A natural automorphism of the identity functor of `Rep_q^fd(G)` is determined by its
values on highest weight vectors**, over an integral domain `k` in which `2 ≠ 0` and `q` is not
a root of unity: two natural automorphisms of the identity functor that both multiply by `c x`
the vectors of degree `x` killed by all `E_i^(n)`, `n ≠ 0`, are equal. -/
theorem natIso_eq_of_isDomain (θ₁ θ₂ : 𝟭 (FreeLusztigRep G k q) ≅ 𝟭 (FreeLusztigRep G k q))
    (c : Λ → k)
    (h₁ : ∀ (X : FreeLusztigRep G k q) (x : Λ) (v : X.obj.V), v ∈ X.obj.weight x →
      (∀ i n, n ≠ 0 → X.obj.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0) →
      (θ₁.hom.app X).hom.1 v = c x • v)
    (h₂ : ∀ (X : FreeLusztigRep G k q) (x : Λ) (v : X.obj.V), v ∈ X.obj.weight x →
      (∀ i n, n ≠ 0 → X.obj.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0) →
      (θ₂.hom.app X).hom.1 v = c x • v) : θ₁ = θ₂ :=
  have : FaithfulSMul k (AlgebraicClosure (FractionRing k)) :=
    FaithfulSMul.trans k (FractionRing k) (AlgebraicClosure (FractionRing k))
  have : Module.Flat k (AlgebraicClosure (FractionRing k)) :=
    Module.Flat.trans k (FractionRing k) (AlgebraicClosure (FractionRing k))
  natIso_eq_of_forall_E_eq_zero (L := AlgebraicClosure (FractionRing k)) rfl
    (algebraicClosure_pow_ne_one hq) (algebraicClosure_two_ne_zero h2) θ₁ θ₂ c h₁ h₂

end domain

section existsUnique

variable [IsDomain k] (h2 : (2 : k) ≠ 0) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {χ : Λ → Λ → kˣ}
  (hχ : Uq.IsBraidingForm G q χ)

include h2 hq hχ

/-- **Existence and uniqueness of the R-matrix braiding of `Rep_q^fd(G)`.**  Let `k` be an
integral domain in which `2 ≠ 0` and `q` is not a root of unity, and `χ` a braiding form.  There
is exactly one braiding of `Rep_q^fd(G)` that exchanges `v ⊗ w` into `χ (x, y) • w ⊗ v`
whenever `v` has degree `x` and is killed by all `E_i^(n)`, `n ≠ 0`, and `w` has degree `y`: it
is `FreeLusztigRep.braidedCategory hq hχ`. -/
theorem existsUnique_braidedCategory :
    ∃! B : BraidedCategory (FreeLusztigRep G k q),
      ∀ (X Y : FreeLusztigRep G k q) (x y : Λ) (v : X.obj.V) (w : Y.obj.V),
        v ∈ X.obj.weight x → w ∈ Y.obj.weight y →
        (∀ i n, n ≠ 0 → X.obj.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0) →
        (B.braiding X Y).hom.hom.1 (v ⊗ₜ[k] w) = ((χ x y : kˣ) : k) • (w ⊗ₜ[k] v) :=
  ⟨braidedCategory hq hχ,
    fun X Y _ _ _ _ hv hw hE =>
      braiding_hom_tmul_of_forall_E_eq_zero hq hχ X Y hv (fun i => hE i 1 one_ne_zero) hw,
    fun B hB => braidedCategory_eq_of_isDomain h2 hq B (braidedCategory hq hχ) χ hB
      fun X Y _ _ _ _ hv hw hE =>
        braiding_hom_tmul_of_forall_E_eq_zero hq hχ X Y hv (fun i => hE i 1 one_ne_zero) hw⟩

/-- **Existence and uniqueness of the ribbon structure of `Rep_q^fd(G)`.**  Let `k` be an
integral domain in which `2 ≠ 0` and `q` is not a root of unity, `χ` a braiding form and `φ` a
homomorphism from the weight lattice to `ℤ/2` that vanishes on the simple roots.  For the
R-matrix braiding of `χ`, there is exactly one ribbon structure that multiplies by
`(-1) ^ φ x * q ^ ⟨x, 2ρ⟩ * χ (x, x)` every vector of degree `x` killed by all `E_i^(n)`,
`n ≠ 0`: it is `FreeLusztigRep.twist φ hφ`. -/
theorem existsUnique_isRibbon_twist (φ : Λ →+ ZMod 2) (hφ : ∀ i, φ (G.root i) = 0) :
    letI := braidedCategory hq hχ
    ∃! θ : 𝟭 (FreeLusztigRep G k q) ≅ 𝟭 (FreeLusztigRep G k q), TensorCat.IsRibbon θ ∧
      ∀ (X : FreeLusztigRep G k q) (x : Λ) (v : X.obj.V), v ∈ X.obj.weight x →
        (∀ i n, n ≠ 0 → X.obj.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0) →
        (θ.hom.app X).hom.1 v = ((G.pivotUnit q φ x * χ x x : kˣ) : k) • v :=
  letI := braidedCategory hq hχ
  ⟨twist φ hφ,
    ⟨isRibbon_twist_braidedCategory hq hχ φ hφ h2, fun X _ _ hv hE =>
      twist_braidedCategory_hom_app_apply hq hχ φ hφ X hv fun i => hE i 1 one_ne_zero⟩,
    fun θ hθ => natIso_eq_of_isDomain h2 hq θ (twist φ hφ) _ hθ.2 fun X _ _ hv hE =>
      twist_braidedCategory_hom_app_apply hq hχ φ hφ X hv fun i => hE i 1 one_ne_zero⟩

end existsUnique

end FreeLusztigRep

end QuantumGroup

end
