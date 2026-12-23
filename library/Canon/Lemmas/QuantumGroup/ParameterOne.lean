/-
Algebra maps out of a quantum group at the parameter `q = 1`.
-/
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.RootVectorValues

/-!
# The quantum group at `q = 1`

At `q = 1` the relations of `U_q(𝔤)` say that the `K μ` commute with the `E i` and the `F i`,
that every `E i` commutes with every `F j`, and the Serre relations have binomial coefficients.
This gives two kinds of algebra maps out of `U_1(𝔤)`, used to separate subalgebras in tests:

* `Uq.liftOne R fE fF hEF hSE hSF`: the map to an algebra `B` with `E i ↦ fE i`, `F i ↦ fF i`,
  `K μ ↦ 1`, for families that commute with each other and satisfy the Serre relations;
* `Uq.cartanProjOne R`: the endomorphism with `E i ↦ 0`, `F i ↦ 0`, `K μ ↦ K μ`.

The file also records that the root vectors of a word with one letter are the generators.
-/

namespace QuantumGroup

namespace Uq

section One

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] {C : CartanDatum I} (R : LatticeDatum C Λ)
variable {B : Type*} [Ring B] [Algebra k B]

/-- The algebra map out of `U_1(𝔤)` with `E i ↦ fE i`, `F i ↦ fF i` and `K μ ↦ 1`, for families
`fE`, `fF` of elements of an algebra such that every `fE i` commutes with every `fF j` and the
Serre relations at the parameter `1` hold. -/
noncomputable def liftOne (fE fF : I → B) (hEF : ∀ i j, fE i * fF j = fF j * fE i)
    (hSE : ∀ i j, i ≠ j → qSerre k 1 (C.serreExp i j) (fE i) (fE j) = 0)
    (hSF : ∀ i j, i ≠ j → qSerre k 1 (C.serreExp i j) (fF i) (fF j) = 0) :
    Uq k 1 R →ₐ[k] B :=
  Uq.lift fE fF (fun _ => 1) rfl (fun _ _ => one_mul 1) (fun μ i => by simp)
    (fun μ i => by simp) (fun i => by simp [hEF i i]) (fun i j _ => hEF i j)
    (fun i j hij => by rw [one_pow]; exact hSE i j hij)
    (fun i j hij => by rw [one_pow]; exact hSF i j hij)

variable (fE fF : I → B) (hEF : ∀ i j, fE i * fF j = fF j * fE i)
  (hSE : ∀ i j, i ≠ j → qSerre k 1 (C.serreExp i j) (fE i) (fE j) = 0)
  (hSF : ∀ i j, i ≠ j → qSerre k 1 (C.serreExp i j) (fF i) (fF j) = 0)

/-- `liftOne` sends `E i` to `fE i`. -/
@[simp]
theorem liftOne_E (i : I) : liftOne R fE fF hEF hSE hSF (E k 1 R i) = fE i :=
  lift_E _ _ _ _ _ _ _ _ _ _ _ i

/-- `liftOne` sends `F i` to `fF i`. -/
@[simp]
theorem liftOne_F (i : I) : liftOne R fE fF hEF hSE hSF (F k 1 R i) = fF i :=
  lift_F _ _ _ _ _ _ _ _ _ _ _ i

/-- `liftOne` sends `K μ` to `1`. -/
@[simp]
theorem liftOne_K (μ : Λ) : liftOne R fE fF hEF hSE hSF (K k 1 R μ) = 1 :=
  lift_K _ _ _ _ _ _ _ _ _ _ _ μ

/-- The endomorphism of `U_1(𝔤)` that kills every `E i` and `F i` and fixes every `K μ`. -/
noncomputable def cartanProjOne : Uq k 1 R →ₐ[k] Uq k 1 R :=
  Uq.lift (fun _ => 0) (fun _ => 0) (K k 1 R) K_zero K_mul_K (by simp) (by simp) (by simp)
    (by simp) (fun _ _ _ => by simp [qSerre]) (fun _ _ _ => by simp [qSerre])

/-- `cartanProjOne` kills `E i`. -/
@[simp]
theorem cartanProjOne_E (i : I) : cartanProjOne R (E k 1 R i) = 0 :=
  lift_E _ _ _ _ _ _ _ _ _ _ _ i

/-- `cartanProjOne` kills `F i`. -/
@[simp]
theorem cartanProjOne_F (i : I) : cartanProjOne R (F k 1 R i) = 0 :=
  lift_F _ _ _ _ _ _ _ _ _ _ _ i

/-- `cartanProjOne` fixes `K μ`. -/
@[simp]
theorem cartanProjOne_K (μ : Λ) : cartanProjOne R (K k 1 R μ) = K k 1 R μ :=
  lift_K _ _ _ _ _ _ _ _ _ _ _ μ

end One

section Singleton

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)

/-- The only root vector `E_β` of a word with one letter is the generator `E`. -/
theorem posRootVector_singleton (i : I) (r : Fin [i].length) :
    posRootVector k q C [i] r = E k q (RootDatum.rootLattice C) i := by
  obtain ⟨r, hr⟩ := r
  obtain rfl : r = 0 := by simpa using hr
  exact rootVectorE_cons_zero _ _ _ _ _ _ i []

/-- The only root vector `F_β` of a word with one letter is the generator `F`. -/
theorem negRootVector_singleton (i : I) (r : Fin [i].length) :
    negRootVector k q C [i] r = F k q (RootDatum.rootLattice C) i := by
  obtain ⟨r, hr⟩ := r
  obtain rfl : r = 0 := by simpa using hr
  exact rootVectorF_cons_zero _ _ _ _ _ _ i []

end Singleton

end Uq

end QuantumGroup
