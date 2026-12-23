import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.FieldTheory.Perfect

noncomputable section

open scoped TensorProduct

universe u v

namespace RingHom

variable {A : Type u} [CommRing A] (φ : A →+* A) (E : A)

/-- The product `E_r = E · φ(E) ⋯ φ^{r-1}(E)`, with `E_0 = 1`.
See more: Bhatt–Morrow–Scholze, *Integral p-adic Hodge theory*, Example 4.2, p. 31.
Catalogue: nt-con-tate-twist. -/
def frobeniusProd (r : ℕ) : A := ∏ j : Fin r, (⇑φ)^[j] E

/-- The Breuil–Kisin twist `A{1}`: the sequences `(x_r)`, `x_r ∈ E_{r+1}A/E_{r+1}²A`, whose image
under the natural map `E_{r+2}A/E_{r+2}²A → E_{r+1}A/E_{r+1}²A` is `p · x_r`. For `A = 𝔖` this is
`𝔖{1} = lim_r (𝔖/E_r){1}`.
See more: Bhatt–Morrow–Scholze, *Integral p-adic Hodge theory*, Example 4.2, p. 31.
Catalogue: nt-con-tate-twist. -/
def breuilKisinTwist (p : ℕ) :
    Submodule A (∀ r : ℕ, (Ideal.span {φ.frobeniusProd E (r + 1)}).Cotangent) where
  carrier := {x | ∀ r, Ideal.mapCotangent _ _ (AlgHom.id A A) (fun a ha => by
      rw [Ideal.mem_comap, AlgHom.id_apply]
      exact Ideal.span_singleton_le_span_singleton.2 (by
        rw [frobeniusProd, frobeniusProd, Fin.prod_univ_castSucc (n := r + 1)]
        exact dvd_mul_right _ _) ha)
      (x (r + 1)) = (p : A) • x r}
  add_mem' {x y} hx hy r := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add, hx r, hy r, smul_add] at *
  zero_mem' r := by simp only [Pi.zero_apply, map_zero, smul_zero]
  smul_mem' c x hx r := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, map_smul] at *
    rw [hx r, smul_comm]

/-- The Frobenius `φ_{A{1}}` of the Breuil–Kisin twist, recorded as `Eφ_{A{1}}`: a
`φ`-semilinear endomorphism of `A{1}` with `(Eφ x)_{r+1} ≡ E·φ(x_r)` modulo `E_{r+2}φ(E_{r+1})`,
i.e. `(a_1E_1, a_2E_2, …) ↦ (0, φ(a_1)E_2, φ(a_2)E_3, …)` on the source's second description. The
component `(Eφ x)_0` is not constrained by a law of its own: the twist condition ties it to
`(Eφ x)_1` (it is that component divided by `p` when `E_1A/E_1²A` has no `p`-torsion).
See more: Bhatt–Morrow–Scholze, *Integral p-adic Hodge theory*, Example 4.2, p. 31.
Catalogue: nt-con-tate-twist. -/
structure BreuilKisinTwistFrobenius (p : ℕ) where
  /-- The map `Eφ_{A{1}}`. -/
  toLinearMap : φ.breuilKisinTwist E p →ₛₗ[φ] φ.breuilKisinTwist E p
  /-- `(Eφ x)_{r+1} ≡ E·φ(x_r)` modulo `E_{r+2}φ(E_{r+1})`, for every representative `a` of `x_r`
  and `b` of `(Eφ x)_{r+1}`. -/
  apply_succ : ∀ x r (a : Ideal.span {φ.frobeniusProd E (r + 1)})
    (b : Ideal.span {φ.frobeniusProd E (r + 1 + 1)}),
    Ideal.toCotangent _ a = x.1 r → Ideal.toCotangent _ b = (toLinearMap x).1 (r + 1) →
    (b : A) - E * φ a ∈
      Ideal.span {φ.frobeniusProd E (r + 1 + 1) * φ (φ.frobeniusProd E (r + 1))}

/-- The `n`-th Breuil–Kisin twist `M{n} = M ⊗_A A{1}^{⊗n}` of an `A`-module `M`; for `n < 0`,
`A{1}^{⊗n} = (A{1}^∨)^{⊗(-n)}`.
See more: Bhatt–Morrow–Scholze, *Integral p-adic Hodge theory*, Example 4.2, p. 31.
Catalogue: nt-con-tate-twist. -/
abbrev breuilKisinTwistTensor (p : ℕ) (M : Type v) [AddCommGroup M] [Module A M] (n : ℤ) :
    Type (max u v) :=
  M ⊗[A] (⨂[A]^n.toNat (φ.breuilKisinTwist E p) ⊗[A]
    ⨂[A]^(-n).toNat (Module.Dual A (φ.breuilKisinTwist E p)))

end RingHom

namespace PiTensorProduct

variable {A : Type u} [CommRing A] {φ : A →+* A}
variable {ι : Type*} {s : ι → Type*} [∀ i, AddCommMonoid (s i)] [∀ i, Module A (s i)]

/-- The tensor product `⨂ g_i : ⊗ x_i ↦ ⊗ g_i x_i` of a family of `φ`-semilinear endomorphisms, a
`φ`-semilinear endomorphism of `⨂_A s_i`; on the empty tensor product `A` it is `φ`.
See more: Bhatt–Morrow–Scholze, *Integral p-adic Hodge theory*, Example 4.2, p. 31.
Catalogue: nt-con-tate-twist. -/
def mapₛₗ (g : ∀ i, s i →ₛₗ[φ] s i) :
    (⨂[A] i, s i) →ₛₗ[φ] ⨂[A] i, s i :=
  let h : (⨂[A] i, s i) →+ ⨂[A] i, s i := PiTensorProduct.liftAddHom
    (fun rf => PiTensorProduct.tprodCoeff A (φ rf.1) (fun i => g i (rf.2 i)))
    (fun r f i hf => PiTensorProduct.zero_tprodCoeff' _ _ i (by dsimp only; rw [hf, map_zero]))
    (fun f => by rw [map_zero, PiTensorProduct.zero_tprodCoeff])
    (fun r f i m₁ m₂ => by
      have e (m : s i) : (fun j => g j (Function.update f i m j)) =
          Function.update (fun j => g j (f j)) i (g i m) := by
        ext j
        rcases eq_or_ne j i with rfl | hj
        · rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      dsimp only
      rw [e, e, e, map_add, PiTensorProduct.add_tprodCoeff])
    (fun r r' f => by dsimp only; rw [map_add, PiTensorProduct.add_tprodCoeff'])
    (fun r f i r' => by
      have e : (fun j => g j (Function.update f i (r' • f i) j)) =
          Function.update (fun j => g j (f j)) i (φ r' • (fun j => g j (f j)) i) := by
        ext j
        rcases eq_or_ne j i with rfl | hj
        · rw [Function.update_self, Function.update_self, LinearMap.map_smulₛₗ]
        · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      dsimp only
      rw [e, PiTensorProduct.smul_tprodCoeff, smul_eq_mul, map_mul])
  { toFun := h
    map_add' := map_add h
    map_smul' := fun a x => by
      induction x using PiTensorProduct.induction_on' with
      | tprodCoeff r f =>
        rw [PiTensorProduct.smul_tprodCoeff', smul_eq_mul]
        change PiTensorProduct.tprodCoeff A (φ (a * r)) _ =
          φ a • PiTensorProduct.tprodCoeff A (φ r) _
        rw [PiTensorProduct.smul_tprodCoeff', smul_eq_mul, map_mul]
      | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add] }

end PiTensorProduct

namespace RingHom

variable {A : Type u} [CommRing A] (φ : A →+* A) (E : A)

/-- The Frobenius of the twist `M{n}`, `n ≥ 0`, recorded like that of `A{1}` (as `E^n` times it):
`φ_M ⊗ (Eφ_{A{1}})^{⊗n}`, from a `φ`-semilinear Frobenius `φ_M` of `M` and a Frobenius of `A{1}`.
It is `φ`-semilinear, the form of its linearisation `φ^*M{n} → M{n}` used here; on the empty
tensor power of `A{1}^∨` it is `φ`.
See more: Bhatt–Morrow–Scholze, *Integral p-adic Hodge theory*, Example 4.2, p. 31.
Catalogue: nt-con-tate-twist. -/
def BreuilKisinTwistFrobenius.tensorFrobenius {φ E} {p : ℕ}
    (F : BreuilKisinTwistFrobenius (A := A) φ E p) {M : Type v} [AddCommGroup M] [Module A M]
    (f : M →ₛₗ[φ] M) (n : ℕ) :
    φ.breuilKisinTwistTensor E p M n →ₛₗ[φ] φ.breuilKisinTwistTensor E p M n :=
  letI : IsEmpty (Fin (-(n : ℤ)).toNat) := ⟨fun i => by have := i.2; omega⟩
  TensorProduct.map f
    (TensorProduct.map (PiTensorProduct.mapₛₗ (A := A) fun _ => F.toLinearMap)
      (PiTensorProduct.mapₛₗ (A := A) (ι := Fin (-(n : ℤ)).toNat) isEmptyElim))

end RingHom

namespace WittVector

/-- A Dieudonné module over a perfect field `k` of characteristic `p`: a finitely generated
`W(k)`-module `M` with a `σ`-semilinear Frobenius `φ` (`σ` the Witt vector Frobenius) that is
invertible up to a power of `p`: for some `n`, `pⁿM ⊆ φ(M)` and `pⁿ` kills `ker φ`.
See more: Bhatt–Morrow–Scholze, *Integral p-adic Hodge theory*, p. 2, prose.
Catalogue: nt-def-dieudonn-module. -/
structure FGDieudonneModule (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    [PerfectRing k p] (M : Type*) [AddCommGroup M] [Module (WittVector p k) M] where
  /-- `M` is finitely generated over `W(k)`. -/
  finite : Module.Finite (WittVector p k) M
  /-- The `σ`-semilinear Frobenius `φ`. -/
  frobenius : M →ₛₗ[(WittVector.frobenius : WittVector p k →+* WittVector p k)] M
  /-- `φ` is invertible up to a power of `p`: for some `n`, `pⁿM ⊆ φ(M)` and `pⁿ` kills
  `ker φ`. -/
  exists_pow : ∃ n : ℕ, (∀ m, ∃ x, frobenius x = (p : WittVector p k) ^ n • m) ∧
    ∀ m, frobenius m = 0 → (p : WittVector p k) ^ n • m = 0

end WittVector
