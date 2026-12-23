/-
The braided structure of `Rep_q^fd(G)` when `q` is not a root of unity.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.BraidHexagon

/-!
# The braiding of `Rep_q^fd(G)`

Let `G` be a connected reductive group with weight lattice `Λ`, `k` a commutative ring and `q` a
unit of `k`.  Let `χ` be a braiding form (`Uq.IsBraidingForm G q χ`): a function on pairs of
weights with values in the units of `k`, multiplicative in each variable, with
`χ (α_i, y) = q ^ (d_i ⟨y, α_i^∨⟩) = χ (y, α_i)`; for instance `χ (x, y) = s ^ (d B (x, y))` for
a root `s` of `q` of order `d` and a suitable symmetric form `B`.

If `k` is contained in a field `L` in which `q` is not a root of unity, then `χ` makes the
monoidal category `Rep_q^fd(G)` of the objects that are free of finite rank braided: the
braiding of `X` and `Y` is the restriction to `X ⊗ Y` of the braiding of the generic fibres
`L ⊗ X` and `L ⊗ Y`, the R-matrix `Π Θ⁻¹` followed by the exchange of the factors
(`LusztigRep.braidMap`).

* `FreeLusztigRep.braidedCategoryOfField hqL hq hχ hχL`: the braided structure, for a field `L`
  containing `k`;
* `FreeLusztigRep.braidedCategory hq hχ`: the braided structure for a domain `k` in which `q` is
  not a root of unity, with `L` the field of fractions;
* `FreeLusztigRep.braiding_hom_tmul_of_forall_E_eq_zero`,
  `FreeLusztigRep.braiding_hom_tmul_of_forall_F_eq_zero`: the braiding sends `v ⊗ w` to
  `χ (x, y) • w ⊗ v` when `v` has degree `x`, `w` has degree `y`, and `v` is killed by every
  `E_i` or `w` is killed by every `F_i`.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  {χ : Λ → Λ → kˣ}

namespace FreeLusztigRep

section field

variable {L : Type*} [Field L] [Algebra k L] [FaithfulSMul k L] {qL : Lˣ}
  (hqL : (qL : L) = algebraMap k L q) (hq : ∀ n : ℕ, n ≠ 0 → qL ^ n ≠ 1) {χL : Λ → Λ → Lˣ}
  (hχ : ∀ x y, ((χL x y : Lˣ) : L) = algebraMap k L (χ x y)) (hχL : Uq.IsBraidingForm G qL χL)

/-- The braiding of two objects of `Rep_q^fd(G)`, when `k` is contained in a field `L` in which
`q` is not a root of unity: the restriction of the braiding of the generic fibres. -/
def braidingOfField (X Y : FreeLusztigRep G k q) : X ⊗ Y ≅ Y ⊗ X :=
  ObjectProperty.isoMk _ (LusztigRep.braidIso hqL hq hχ X.obj Y.obj hχL)

/-- The linear map of the braiding of two objects of `Rep_q^fd(G)` is `LusztigRep.braidMap`. -/
theorem braidingOfField_hom_val (X Y : FreeLusztigRep G k q) :
    (braidingOfField hqL hq hχ hχL X Y).hom.hom.1 = LusztigRep.braidMap hqL hq hχ X.obj Y.obj :=
  rfl

/-- The linear map of the inverse of the braiding of two objects of `Rep_q^fd(G)` is
`LusztigRep.braidMapInv`. -/
theorem braidingOfField_inv_val (X Y : FreeLusztigRep G k q) :
    (braidingOfField hqL hq hχ hχL X Y).inv.hom.1 =
      LusztigRep.braidMapInv hqL hq hχ X.obj Y.obj :=
  rfl

/-- **The category `Rep_q^fd(G)` is braided** when `k` is contained in a field `L` in which `q`
is not a root of unity, for every braiding form `χ` with values in `k`: the braiding of `X` and
`Y` is the restriction of the braiding of the generic fibres over `L`. -/
@[instance_reducible]
def braidedCategoryOfField : BraidedCategory (FreeLusztigRep G k q) where
  braiding X Y := braidingOfField hqL hq hχ hχL X Y
  braiding_naturality_right X Y Z f :=
    ObjectProperty.hom_ext _ (LusztigRep.hom_ext
      (LusztigRep.map_comp_braidMap hqL hq hχ X.obj Y.obj (𝟙 X.obj) f.hom).symm)
  braiding_naturality_left {X Y} f Z :=
    ObjectProperty.hom_ext _ (LusztigRep.hom_ext
      (LusztigRep.map_comp_braidMap hqL hq hχ X.obj Z.obj f.hom (𝟙 Z.obj)).symm)
  hexagon_forward X Y Z :=
    ObjectProperty.hom_ext _ (LusztigRep.hom_ext (LinearMap.ext fun t =>
      LusztigRep.braidMap_tensorObj_right hqL hq hχ X.obj Y.obj Z.obj hχL t))
  hexagon_reverse X Y Z :=
    ObjectProperty.hom_ext _ (LusztigRep.hom_ext (LinearMap.ext fun
        (t : X.obj.V ⊗[k] (Y.obj.V ⊗[k] Z.obj.V)) => by
      have h := LusztigRep.braidMap_tensorObj_left hqL hq hχ X.obj Y.obj Z.obj hχL
        ((TensorProduct.assoc k X.obj.V Y.obj.V Z.obj.V).symm t)
      rw [LinearEquiv.apply_symm_apply] at h
      exact h))

end field

section domain

variable (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hχ : Uq.IsBraidingForm G q χ)

include hq in
/-- If `q` is not a root of unity in `k`, then its image in the ring of fractions of `k` is not
a root of unity. -/
theorem fractionRing_pow_ne_one (n : ℕ) (hn : n ≠ 0) :
    Units.map (algebraMap k (FractionRing k) : k →* FractionRing k) q ^ n ≠ 1 := by
  intro h
  refine hq n hn (Units.map_injective
    (f := (algebraMap k (FractionRing k) : k →* FractionRing k))
    (IsFractionRing.injective k (FractionRing k)) ?_)
  rw [map_pow, h, map_one]

variable [IsDomain k]

/-- **The category `Rep_q^fd(G)` over a domain `k` in which `q` is not a root of unity is
braided**, for every braiding form `χ`: the braiding of `X` and `Y` is the restriction of the
braiding of the generic fibres over the field of fractions of `k`, the R-matrix followed by the
exchange of the factors. -/
@[instance_reducible]
def braidedCategory : BraidedCategory (FreeLusztigRep G k q) :=
  braidedCategoryOfField (L := FractionRing k)
    (qL := Units.map (algebraMap k (FractionRing k) : k →* FractionRing k) q) rfl
    (fractionRing_pow_ne_one hq)
    (χL := fun x y => Units.map (algebraMap k (FractionRing k) : k →* FractionRing k) (χ x y))
    (fun _ _ => rfl) (hχ.map _)

/-- **The braiding on a highest weight vector in the first factor**: if the vector `v` of
degree `x` of `X` is killed by every `E_i`, and `w` has degree `y` in `Y`, then the braiding of
`X` and `Y` sends `v ⊗ w` to `χ (x, y) • w ⊗ v`. -/
theorem braiding_hom_tmul_of_forall_E_eq_zero (X Y : FreeLusztigRep G k q) {x y : Λ}
    {v : X.obj.V} (hv : v ∈ X.obj.weight x)
    (hE : ∀ i, X.obj.ρ (RestrictedUq.E G.latticeDatum k q i 1) v = 0) {w : Y.obj.V}
    (hw : w ∈ Y.obj.weight y) :
    letI := braidedCategory hq hχ
    (β_ X Y).hom.hom.1 (v ⊗ₜ[k] w) = ((χ x y : kˣ) : k) • (w ⊗ₜ[k] v) :=
  LusztigRep.braidMap_tmul_of_forall_E_eq_zero rfl (fractionRing_pow_ne_one hq) (fun _ _ => rfl)
    X.obj Y.obj hv hE hw

/-- **The braiding on a lowest weight vector in the second factor**: if the vector `w` of
degree `y` of `Y` is killed by every `F_i`, and `v` has degree `x` in `X`, then the braiding of
`X` and `Y` sends `v ⊗ w` to `χ (x, y) • w ⊗ v`. -/
theorem braiding_hom_tmul_of_forall_F_eq_zero (X Y : FreeLusztigRep G k q) {x y : Λ}
    {v : X.obj.V} (hv : v ∈ X.obj.weight x) {w : Y.obj.V} (hw : w ∈ Y.obj.weight y)
    (hF : ∀ i, Y.obj.ρ (RestrictedUq.F G.latticeDatum k q i 1) w = 0) :
    letI := braidedCategory hq hχ
    (β_ X Y).hom.hom.1 (v ⊗ₜ[k] w) = ((χ x y : kˣ) : k) • (w ⊗ₜ[k] v) :=
  LusztigRep.braidMap_tmul_of_forall_F_eq_zero rfl (fractionRing_pow_ne_one hq) (fun _ _ => rfl)
    X.obj Y.obj hv hw hF

end domain

end FreeLusztigRep

end QuantumGroup

end
