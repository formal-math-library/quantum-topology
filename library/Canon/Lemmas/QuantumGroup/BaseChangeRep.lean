import Canon.Lemmas.QuantumGroup.WeylModule
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.Lie.CartanWeightSpace
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Representations of a quantum group on an extension of scalars

Tools for actions of the quantum group `U_q(𝔤)` over a field `K` on a space `K ⊗ V`, where `V`
is a complex vector space.

* `QuantumGroup.forall_mem_baseChange_iff`: an endomorphism of `A ⊗ M` acts as a scalar on the
  extension of a submodule `p` of `M` exactly when it does so on the vectors `1 ⊗ v`, `v ∈ p`.
* `QuantumGroup.eq_of_le_of_iSupIndep_of_iSup_eq_top`: submodules `A i` of independent submodules
  `W i` that span the module are the `W i`.
* `QuantumGroup.transportRep e σ`: the representation carried over along a linear equivalence,
  and the isomorphism of modules `QuantumGroup.transportRepEquiv e σ`.
* `QuantumGroup.shear`: the shear of `k²` that sends `e_1` to `e_0 + e_1`.
* `QuantumGroup.irrepBaseChange n`: the identification of `K ⊗ V(n)` with `K ^ (n + 1)`.
* `QuantumGroup.irrepWeylRep d hd n q hq`: the Weyl module of dimension `n + 1` of quantum `sl₂`
  at `q ^ d`, as an action on `K ⊗ V(n)`, where `V(n)` is the module of dimension `n + 1` of the
  Lie algebra `sl₂`; `QuantumGroup.irrepWeylRep_K_root_tmul_of_mem_weightSpace`: on the weight
  space of weight `x` of `V(n)` the generator `K` acts by `(q ^ d) ^ x`.
* `QuantumGroup.irrepShearedWeylRep d hd q hq`: the Weyl module of dimension two carried to
  `K ⊗ V(1)` along a skew identification.
* `QuantumGroup.complexTwo`: the complex number `2`, a unit that is not a root of unity.
-/

namespace QuantumGroup

open TensorProduct

section BaseChange

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid M]
  [Module R M]

/-- An endomorphism of `A ⊗ M` acts as the scalar `c` on the extension of scalars of a submodule
`p` of `M` exactly when it acts as `c` on the vectors `1 ⊗ v` with `v` in `p`. -/
theorem forall_mem_baseChange_iff (p : Submodule R M) (f : Module.End A (A ⊗[R] M)) (c : A) :
    (∀ w ∈ p.baseChange A, f w = c • w) ↔ ∀ v ∈ p, f ((1 : A) ⊗ₜ[R] v) = c • ((1 : A) ⊗ₜ[R] v) := by
  constructor
  · intro h v hv
    exact h _ (Submodule.tmul_mem_baseChange_of_mem 1 hv)
  · intro h w hw
    rw [Submodule.baseChange_eq_span] at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, hv, rfl⟩ := hw
      exact h v hv
    | zero => rw [map_zero, smul_zero]
    | add w₁ w₂ _ _ h₁ h₂ => rw [map_add, h₁, h₂, smul_add]
    | smul a w _ h₁ => rw [map_smul, h₁, smul_comm]

end BaseChange

section Independent

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- If the submodules `W i` are independent, `A i ≤ W i` for all `i`, and the `A i` together
span the module, then `A i = W i` for all `i`. -/
theorem eq_of_le_of_iSupIndep_of_iSup_eq_top {A W : ι → Submodule R M} (hle : ∀ i, A i ≤ W i)
    (hind : iSupIndep W) (htop : ⨆ i, A i = ⊤) (i : ι) : A i = W i := by
  have hB : (⨆ (j) (_ : j ≠ i), A j) ⊓ W i = ⊥ := by
    refine le_bot_iff.1 (le_trans (inf_le_inf_right _ (iSup₂_mono fun j _ => hle j)) ?_)
    rw [inf_comm]
    exact (hind i).eq_bot.le
  have h1 : W i = (A i ⊔ ⨆ (j) (_ : j ≠ i), A j) ⊓ W i := by
    rw [← iSup_split_single A i, htop, top_inf_eq]
  rw [sup_inf_assoc_of_le _ (hle i), hB, sup_bot_eq] at h1
  exact h1.symm

end Independent

section Transport

variable {k A M W : Type*} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]
  [AddCommGroup W] [Module k W]

/-- The representation on `M` carried over from a representation `σ` on `W` along a linear
equivalence `e : M ≃ W`: the element `a` acts as `e⁻¹ ∘ σ a ∘ e`. -/
noncomputable def transportRep (e : M ≃ₗ[k] W) (σ : A →ₐ[k] Module.End k W) :
    A →ₐ[k] Module.End k M :=
  (LinearEquiv.conjAlgEquiv k e.symm).toAlgHom.comp σ

/-- In the representation carried over along `e`, the element `a` acts as `e⁻¹ ∘ σ a ∘ e`. -/
theorem transportRep_apply (e : M ≃ₗ[k] W) (σ : A →ₐ[k] Module.End k W) (a : A) (m : M) :
    transportRep e σ a m = e.symm (σ a (e m)) :=
  rfl

/-- The module of the representation carried over along `e` is isomorphic, through `e`, to the
module of the representation `σ`. -/
noncomputable def transportRepEquiv (e : M ≃ₗ[k] W) (σ : A →ₐ[k] Module.End k W) :
    RepModule (transportRep e σ) ≃ₗ[A] RepModule σ where
  toFun m := RepModule.of σ (e ((RepModule.of (transportRep e σ)).symm m))
  invFun w := RepModule.of (transportRep e σ) (e.symm ((RepModule.of σ).symm w))
  map_add' m₁ m₂ := by rw [map_add, map_add, map_add]
  map_smul' a m := by
    obtain ⟨m, rfl⟩ := (RepModule.of (transportRep e σ)).surjective m
    rw [RepModule.smul_of, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      transportRep_apply, LinearEquiv.apply_symm_apply, RingHom.id_apply, RepModule.smul_of]
  left_inv m := by simp
  right_inv w := by simp

end Transport

section WeylCoordinates

variable {I : Type*} [Unique I] {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {R : LatticeDatum C Λ} {wt : Λ →+ ℤ} {n : ℕ}
  {hv : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0}
  {hwt : wt (R.root default) = (C.d default : ℤ) * (n : ℤ)}
  {M : Type*} [AddCommGroup M] [Module k M]

/-- The action of `K ν` in a Weyl module of rank one carried over along an identification `e`
with `k ^ (n + 1)`, in coordinates: the coordinate `j` is multiplied by
`q ^ (wt ν - j * pairing ν)`. -/
theorem transportRep_columnRep_K_apply (e : M ≃ₗ[k] (Fin (n + 1) → k)) (ν : Λ) (w : M)
    (j : Fin (n + 1)) :
    e (transportRep e (columnRep (Sl2Weyl.rep q R wt n hv hwt)) (Uq.K k q R ν) w) j =
      ((q ^ (wt ν - ((j : ℕ) : ℤ) * R.pairing default ν) : kˣ) : k) * e w j := by
  rw [transportRep_apply, LinearEquiv.apply_symm_apply, columnRep_apply, Sl2Weyl.rep_K,
    Sl2Weyl.torus, Matrix.mulVec_diagonal]

/-- The shear of `k²` that fixes `e_0` and sends `e_1` to `e_0 + e_1`. -/
def shear : (Fin 2 → k) ≃ₗ[k] (Fin 2 → k) where
  toFun v := ![v 0 + v 1, v 1]
  invFun v := ![v 0 - v 1, v 1]
  map_add' v w := by
    funext j
    fin_cases j
    · simp only [Pi.add_apply, Fin.zero_eta, Matrix.cons_val_zero]
      ring
    · simp
  map_smul' c v := by
    funext j
    fin_cases j
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Matrix.cons_val_zero, RingHom.id_apply]
      ring
    · simp
  left_inv v := by
    funext j
    fin_cases j <;> simp
  right_inv v := by
    funext j
    fin_cases j <;> simp

/-- The first coordinate of the shear of `v` is `v 0 + v 1`. -/
theorem shear_apply_zero (v : Fin 2 → k) : shear v 0 = v 0 + v 1 :=
  rfl

/-- The second coordinate of the shear of `v` is `v 1`. -/
theorem shear_apply_one (v : Fin 2 → k) : shear v 1 = v 1 :=
  rfl

end WeylCoordinates

section Field

variable {K : Type*} [Field K] [Algebra ℂ K] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- For a field `K` containing the complex numbers and a nonzero vector `v` of a complex vector
space, the vector `1 ⊗ v` of `K ⊗ V` is not zero. -/
theorem one_tmul_ne_zero {v : V} (hv : v ≠ 0) : (1 : K) ⊗ₜ[ℂ] v ≠ 0 :=
  fun h => hv ((Module.FaithfullyFlat.one_tmul_eq_zero_iff ℂ V v).1 h)

end Field

section Sl2

open LieAlgebra LieAlgebra.Sl2Chevalley

variable {K : Type*} [Field K] [Algebra ℂ K] (d : ℕ) (hd : 0 < d) (n : ℕ) (q : Kˣ)
  (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)

/-- The identification of `K ⊗ V(n)` with `K ^ (n + 1)`: it sends `c ⊗ v` to the vector with the
coordinates `v j • c`, so `1 ⊗ e_j` to `e_j`. -/
noncomputable def irrepBaseChange : K ⊗[ℂ] Irrep ℂ n ≃ₗ[K] (Fin (n + 1) → K) :=
  TensorProduct.piScalarRight ℂ K K (Fin (n + 1))

/-- The identification of `K ⊗ V(n)` with `K ^ (n + 1)` sends `c ⊗ v` to the vector with the
coordinates `v j • c`. -/
theorem irrepBaseChange_tmul (c : K) (v : Irrep ℂ n) (j : Fin (n + 1)) :
    irrepBaseChange n (c ⊗ₜ[ℂ] v) j = c * algebraMap ℂ K (v j) := by
  have h : irrepBaseChange n (c ⊗ₜ[ℂ] v) j = v j • c :=
    congrFun ((TensorProduct.piScalarRight_apply ℂ K K (Fin (n + 1)) _).trans
      (TensorProduct.piScalarRightHom_tmul ℂ K K (Fin (n + 1)) c v)) j
  rw [h, Algebra.smul_def, mul_comm]

/-- The Weyl module of dimension `n + 1` of quantum `sl₂` with the symmetrizer `d`, as an action
on `K ⊗ V(n)`: the module with basis `e_0, …, e_n`, on which `K` acts by
`K e_j = (q ^ d) ^ (n - 2 j) e_j`, carried over along the identification of `K ⊗ V(n)` with
`K ^ (n + 1)` that sends `1 ⊗ e_j` to `e_j`. -/
noncomputable def irrepWeylRep :
    Uq K q (RootDatum.rootLattice (CartanDatum.rankOne d hd)) →ₐ[K]
      Module.End K (K ⊗[ℂ] Irrep ℂ n) :=
  transportRep (irrepBaseChange n)
    (columnRep (Sl2Weyl.rep q (RootDatum.rootLattice (CartanDatum.rankOne d hd))
      ((CartanDatum.rankOne d hd).weight fun _ => (n : ℤ)) n (val_pow_sub_inv_ne_zero hq hd)
      (LatticeDatum.weight_rootLattice_root _ _ _)))

/-- The Weyl module of dimension two of quantum `sl₂` with the symmetrizer `d`, carried to
`K ⊗ V(1)` along the skew identification that sends `1 ⊗ e_0` to `e_0` and `1 ⊗ e_1` to
`e_0 + e_1`. -/
noncomputable def irrepShearedWeylRep :
    Uq K q (RootDatum.rootLattice (CartanDatum.rankOne d hd)) →ₐ[K]
      Module.End K (K ⊗[ℂ] Irrep ℂ 1) :=
  transportRep ((irrepBaseChange 1).trans shear)
    (columnRep (Sl2Weyl.rep q (RootDatum.rootLattice (CartanDatum.rankOne d hd))
      ((CartanDatum.rankOne d hd).weight fun _ => ((1 : ℕ) : ℤ)) 1 (val_pow_sub_inv_ne_zero hq hd)
      (LatticeDatum.weight_rootLattice_root _ _ _)))

/-- The action of `K ν` in the Weyl module on `K ⊗ V(n)`, in coordinates: the coordinate `j` is
multiplied by `q ^ (d n ν - 2 d j ν)`. -/
theorem irrepBaseChange_irrepWeylRep_K (ν : Unit →₀ ℤ) (w : K ⊗[ℂ] Irrep ℂ n)
    (j : Fin (n + 1)) :
    irrepBaseChange n (irrepWeylRep d hd n q hq (Uq.K K q _ ν) w) j =
      ((q ^ ((CartanDatum.rankOne d hd).weight (fun _ => (n : ℤ)) ν -
        ((j : ℕ) : ℤ) * (RootDatum.rootLattice (CartanDatum.rankOne d hd)).pairing default ν) :
          Kˣ) : K) * irrepBaseChange n w j := by
  unfold irrepWeylRep
  exact transportRep_columnRep_K_apply (I := Unit) (irrepBaseChange n) ν w j

/-- On a vector `1 ⊗ v`, with `v` in the weight space of `V(n)` of a weight with the integer
value `x` on `h`, the generator `K = K (root)` of the Weyl module on `K ⊗ V(n)` acts as
multiplication by `(q ^ d) ^ x`. -/
theorem irrepWeylRep_K_root_tmul_of_mem_weightSpace {μ : Module.Dual ℂ (cartan ℂ)} {x : ℤ}
    (hμ : μ ((basis ℂ).h' ()) = x) {v : Irrep ℂ n}
    (hv : v ∈ LieModule.weightSpace (Irrep ℂ n) μ) :
    irrepWeylRep d hd n q hq
        (Uq.K K q _ ((RootDatum.rootLattice (CartanDatum.rankOne d hd)).root ()))
        ((1 : K) ⊗ₜ[ℂ] v) =
      (((q ^ d) ^ x : Kˣ) : K) • ((1 : K) ⊗ₜ[ℂ] v) := by
  apply (irrepBaseChange (K := K) n).injective
  funext j
  rw [irrepBaseChange_irrepWeylRep_K, map_smul, Pi.smul_apply, smul_eq_mul, irrepBaseChange_tmul,
    one_mul]
  by_cases hj : v j = 0
  · rw [hj, map_zero, mul_zero, mul_zero]
  · have h1 := (mem_weightSpace_irrep_iff ℂ n μ v).1 hv j hj
    rw [hμ] at h1
    have h2 : x = (n : ℤ) - 2 * ((j : ℕ) : ℤ) := by exact_mod_cast h1
    congr 2
    rw [LatticeDatum.weight_rootLattice_root, LatticeDatum.rootLattice_rankOne_pairing, h2,
      ← zpow_natCast, ← zpow_mul]
    congr 1
    simp [RootDatum.rootLattice, CartanDatum.rankOne]
    ring

/-- In the Weyl module on `K ⊗ V(n)` the generator `K = K (root)` multiplies `1 ⊗ e_0` by
`(q ^ d) ^ n`. -/
theorem irrepWeylRep_K_root_tmul_top :
    irrepWeylRep d hd n q hq
        (Uq.K K q _ ((RootDatum.rootLattice (CartanDatum.rankOne d hd)).root ()))
        ((1 : K) ⊗ₜ[ℂ] (Irrep.top : Irrep ℂ n)) =
      (((q ^ d) ^ (n : ℤ) : Kˣ) : K) • ((1 : K) ⊗ₜ[ℂ] (Irrep.top : Irrep ℂ n)) := by
  obtain ⟨μ, hμ⟩ := (basis ℂ).exists_dual fun _ => (n : ℂ)
  exact irrepWeylRep_K_root_tmul_of_mem_weightSpace d hd n q hq
    (by rw [hμ ()]; norm_cast) (irrep_top_mem_weightSpace ℂ n (hμ ()))

/-- The vector `1 ⊗ e_0` of `K ⊗ V(n)` is not zero. -/
theorem one_tmul_irrep_top_ne_zero : (1 : K) ⊗ₜ[ℂ] (Irrep.top : Irrep ℂ n) ≠ 0 :=
  one_tmul_ne_zero (irrep_top_ne_zero ℂ n)

end Sl2

section Two

/-- The complex number `2`, as a unit. -/
noncomputable def complexTwo : ℂˣ :=
  Units.mk0 2 two_ne_zero

/-- The complex number `2` is not a root of unity. -/
theorem complexTwo_pow_ne_one (m : ℕ) (hm : m ≠ 0) : complexTwo ^ m ≠ 1 := by
  intro h
  have h1 : ((2 : ℂ)) ^ m = 1 := by
    have := congrArg Units.val h
    simpa [complexTwo] using this
  have h2 : ((2 ^ m : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
    rw [Nat.cast_pow, Nat.cast_one]
    exact_mod_cast h1
  have h3 : 2 ^ m = 1 := Nat.cast_injective h2
  exact hm (by simpa using h3)

/-- The integer powers of the complex number `2`, as complex numbers. -/
theorem val_complexTwo_zpow (a : ℤ) : ((complexTwo ^ a : ℂˣ) : ℂ) = (2 : ℂ) ^ a := by
  rw [Units.val_zpow_eq_zpow_val]
  rfl

end Two

end QuantumGroup
