import Canon.Lemmas.RingTheory.UnitCocycle.Gluing
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Nilpotent

/-!
# The loop test for cocycles of units

The loop algebra of a ring `R` consists of the polynomials with the same value at `0` and `1`.
For a unit `u` the polynomials whose value at `1` is `u` times their value at `0` form an
invertible module over it which generates the polynomial ring.  Over a reduced ring the units of
the polynomial ring are constants, so a cocycle of units is trivial on an endomorphism that is
the monodromy of a loop.

## Main definitions

* `UnitCocycle.loopAlgebra R`, `UnitCocycle.loopModule u`.

## Main results

* `UnitCocycle.invertible_loopModule`, `UnitCocycle.span_loopModule`.
* `UnitCocycle.IsCocycle.eq_one_of_loop`.
-/

universe w v u

open CategoryTheory Polynomial
open scoped TensorProduct

noncomputable section

namespace UnitCocycle

section Loop

variable (R : Type u) [CommRing R]

/-- The polynomials with the same value at `0` and `1`. -/
def loopAlgebra : Subalgebra R R[X] :=
  AlgHom.equalizer (aeval (0 : R)) (aeval (1 : R))

variable {R}

theorem mem_loopAlgebra {f : R[X]} : f ∈ loopAlgebra R ↔ f.eval 0 = f.eval 1 := by
  simp [loopAlgebra, AlgHom.mem_equalizer]

/-- The polynomials whose value at `1` is `u` times their value at `0`. -/
def loopModule (u : R) : Submodule (loopAlgebra R) R[X] where
  carrier := {f | f.eval 1 = u * f.eval 0}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, eval_add] at hf hg ⊢
    rw [hf, hg, mul_add]
  smul_mem' a f hf := by
    simp only [Set.mem_ofPred_eq, Subalgebra.smul_def, smul_eq_mul, eval_mul] at hf ⊢
    rw [hf, mem_loopAlgebra.1 a.2]
    ring

theorem mem_loopModule {u : R} {f : R[X]} : f ∈ loopModule u ↔ f.eval 1 = u * f.eval 0 :=
  Iff.rfl

/-- The path from `1` to `u`. -/
def loopPath (u : R) : R[X] := 1 - X + C u * X

theorem loopPath_mem (u : R) : loopPath u ∈ loopModule u := by
  simp [mem_loopModule, loopPath]

/-- The element vanishing at both ends. -/
def loopDefect (u : Rˣ) : R[X] := 1 - loopPath (u : R) * loopPath ((u⁻¹ : Rˣ) : R)

theorem loopDefect_mem (u : Rˣ) (w : R) : loopDefect u ∈ loopModule w := by
  simp [mem_loopModule, loopDefect, loopPath]

/-- Elements of opposite twist multiply into the loop algebra. -/
theorem mul_mem_loopAlgebra {u : Rˣ} {f g : R[X]} (hf : f ∈ loopModule (u : R))
    (hg : g ∈ loopModule ((u⁻¹ : Rˣ) : R)) : f * g ∈ loopAlgebra R := by
  rw [mem_loopAlgebra, eval_mul, eval_mul, mem_loopModule.1 hf, mem_loopModule.1 hg,
    mul_mul_mul_comm, Units.mul_inv, one_mul]

/-- A partition of one by products of elements of opposite twist. -/
theorem exists_loop_partition (u : Rˣ) :
    ∃ (f₁ f₂ : loopModule (u : R)) (g₁ g₂ : loopModule ((u⁻¹ : Rˣ) : R)),
      (f₁ : R[X]) * g₁ + f₂ * g₂ = 1 := by
  refine ⟨⟨_, loopPath_mem _⟩, ⟨_, loopDefect_mem u _⟩,
    ⟨loopPath ((u⁻¹ : Rˣ) : R) * (1 + loopDefect u), ?_⟩, ⟨_, loopDefect_mem u _⟩, ?_⟩
  · simp [mem_loopModule, loopDefect, loopPath]
  · simp only [loopDefect]
    ring

/-- **The twisted polynomials form an invertible module over the loop algebra.** -/
theorem invertible_loopModule (u : Rˣ) : Module.Invertible (loopAlgebra R) (loopModule (u : R)) := by
  let A := loopAlgebra R
  let M := loopModule (u : R)
  let N := loopModule ((u⁻¹ : Rˣ) : R)
  let p : M →ₗ[A] N →ₗ[A] A := LinearMap.mk₂ A
    (fun f g => (⟨(f : R[X]) * g, mul_mem_loopAlgebra f.2 g.2⟩ : A))
    (fun f f' g => Subtype.ext (add_mul _ _ _))
    (fun a f g => Subtype.ext (mul_assoc _ _ _))
    (fun f g g' => Subtype.ext (mul_add _ _ _))
    (fun a f g => Subtype.ext (mul_left_comm _ _ _))
  obtain ⟨f₁, f₂, g₁, g₂, h⟩ := exists_loop_partition u
  let e : M ⊗[A] N := f₁ ⊗ₜ g₁ + f₂ ⊗ₜ g₂
  have he : TensorProduct.lift p e = 1 := by
    simp only [e, map_add, TensorProduct.lift.tmul]
    exact Subtype.ext h
  have key : ∀ z, z = TensorProduct.lift p z • e := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, zero_smul]
    | add z z' hz hz' => rw [map_add, add_smul, ← hz, ← hz']
    | tmul m n =>
      have move : ∀ (f : M) (g : N),
          (p m n) • (f ⊗ₜ[A] g) = (p m g) • (f ⊗ₜ[A] n) := by
        intro f g
        rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul]
        congr 1
        refine Subtype.ext ?_
        change ((m : R[X]) * n) * g = ((m : R[X]) * g) * n
        ring
      have swap : ∀ (f : M) (g : N), (p m g) • f = (p f g) • m := by
        intro f g
        refine Subtype.ext ?_
        change ((m : R[X]) * g) * f = ((f : R[X]) * g) * m
        ring
      rw [TensorProduct.lift.tmul, smul_add, move, move, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul', swap, swap, ← TensorProduct.add_tmul, ← add_smul]
      have h' : p f₁ g₁ + p f₂ g₂ = 1 := Subtype.ext h
      rw [h', one_smul]
  exact Module.Invertible.left (LinearEquiv.ofBijective (TensorProduct.lift p)
    ⟨fun z z' hz => (key z).trans ((congrArg (· • e) hz).trans (key z').symm),
      fun a => ⟨a • e, by rw [map_smul, he, smul_eq_mul, mul_one]⟩⟩)

/-- The twisted polynomials generate the polynomial ring. -/
theorem span_loopModule (u : Rˣ) :
    Submodule.span R[X] (loopModule (u : R) : Set R[X]) = ⊤ := by
  obtain ⟨f₁, f₂, g₁, g₂, h⟩ := exists_loop_partition u
  refine (Ideal.eq_top_iff_one _).2 ?_
  rw [← h, mul_comm (f₁ : R[X]), mul_comm (f₂ : R[X])]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Submodule.subset_span f₁.2))
    (Ideal.mul_mem_left _ _ (Submodule.subset_span f₂.2))

/-- Over a reduced ring the units of the polynomial ring are constants. -/
theorem exists_C_eq_of_isUnit [IsReduced R] {f : R[X]} (hf : IsUnit f) : ∃ a : Rˣ, C (a : R) = f := by
  obtain ⟨h₀, hi⟩ := isUnit_iff_coeff_isUnit_isNilpotent.1 hf
  refine ⟨h₀.unit, Polynomial.ext fun n => ?_⟩
  rcases n with _ | n
  · simp
  · rw [coeff_C, if_neg n.succ_ne_zero, (hi _ n.succ_ne_zero).eq_zero]

end Loop

variable {k : Type u} [CommRing k] {C : Type w} [Category.{v} C] {B : C ⥤ CommAlgCat.{u} k}
  {c : ∀ ⦃p q : C⦄, (p ⟶ q) → (B.obj q)ˣ}

theorem push_id {p : C} {f : p ⟶ p} (hf : B.map f = 𝟙 (B.obj p)) (a : (B.obj p)ˣ) :
    push B f a = a :=
  Units.ext (ConcreteCategory.congr_hom hf (a : B.obj p))

/-- A cocycle is trivial on identities. -/
theorem IsCocycle.apply_id (hc : IsCocycle B c) (p : C) : c (𝟙 p) = 1 := by
  have h := hc (𝟙 p) (𝟙 p)
  rw [push_id (B.map_id p), Category.id_comp] at h
  exact left_eq_mul.1 h

/-- **A cocycle is trivial on the monodromy of a loop**: two retractions of `i : p ⟶ p₁` along
which a morphism into `p₁` has composites differing by `a`, the units of the algebra of `p₁`
coming from that of `p`. -/
theorem IsCocycle.eq_one_of_loop (hc : IsCocycle B c) {p p₁ p' : C} {a : p ⟶ p}
    (ha : B.map a = 𝟙 (B.obj p)) {i : p ⟶ p₁} {e₀ e₁ : p₁ ⟶ p} (h₀ : i ≫ e₀ = 𝟙 p)
    (h₁ : i ≫ e₁ = 𝟙 p) (hunit : ∀ U : (B.obj p₁)ˣ, ∃ V, push B i V = U) {h : p' ⟶ p₁}
    (hh : h ≫ e₁ = (h ≫ e₀) ≫ a) : c a = 1 := by
  obtain ⟨V, hV⟩ := hunit (c h * (c i)⁻¹)
  have key : ∀ e : p₁ ⟶ p, i ≫ e = 𝟙 p → c (h ≫ e) = V := by
    intro e he
    have hce : c e = (push B e (c i))⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, mul_comm, ← hc i e, he, hc.apply_id]
    rw [hc h e, hce, ← map_inv, ← map_mul, ← hV, push_push, he]
    exact push_id (B.map_id p) V
  have e := congrArg (fun g => c g) hh
  simp only [key _ h₁, hc (h ≫ e₀) a, key _ h₀, push_id ha] at e
  exact left_eq_mul.1 e

end UnitCocycle

end
