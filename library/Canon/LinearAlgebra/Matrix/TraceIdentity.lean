import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.List.Cycle
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

open Equiv MvPolynomial

noncomputable section

abbrev TraceAlgebra (R I : Type*) [CommRing R] : Type _ := MvPolynomial (Cycle I) R

namespace TraceAlgebra

variable {R I : Type*} [CommRing R]

def tr (w : List I) : TraceAlgebra R I := X (w : Cycle I)

def cyclicLift {M : Type*} (f : List I → M) (hf : ∀ u v, f (u ++ v) = f (v ++ u)) :
    Cycle I → M :=
  Quot.lift f <| by
    rintro l _ ⟨k, rfl⟩
    rw [List.rotate_eq_drop_append_take_mod, ← hf, List.take_append_drop]

variable (R I) in
def trace : FreeAlgebra (TraceAlgebra R I) I →ₗ[TraceAlgebra R I] TraceAlgebra R I :=
  (FreeAlgebra.basisFreeMonoid (TraceAlgebra R I) I).constr (TraceAlgebra R I)
    fun w => tr (FreeMonoid.toList w)

abbrev algebraOfCenter {B : Type*} [Ring B] [Algebra R B] (t : Cycle I → Subalgebra.center R B) :
    Algebra (TraceAlgebra R I) B :=
  RingHom.toAlgebra' ((Subalgebra.center R B).val.toRingHom.comp (aeval t).toRingHom)
    fun p x => (Subalgebra.mem_center_iff.mp (aeval t p).2 x).symm

def lift {B : Type*} [Ring B] [Algebra R B] (b : I → B) (t : Cycle I → Subalgebra.center R B) :
    FreeAlgebra (TraceAlgebra R I) I →ₐ[R] B :=
  letI := algebraOfCenter t
  haveI : IsScalarTower R (TraceAlgebra R I) B := IsScalarTower.of_algebraMap_eq fun r => by
    change _ = ((aeval t (algebraMap R (TraceAlgebra R I) r) : Subalgebra.center R B) : B)
    rw [AlgHom.commutes]; rfl
  (FreeAlgebra.lift (TraceAlgebra R I) b).restrictScalars R

variable (R I) in
def genericMatrix (n : ℕ) (i : I) : Matrix (Fin n) (Fin n) (MvPolynomial (I × Fin n × Fin n) R) :=
  Matrix.of fun j k => X (i, j, k)

variable (R) in
def genericTrace (n : ℕ) : Cycle I → MvPolynomial (I × Fin n × Fin n) R :=
  cyclicLift (fun w => ((w.map (genericMatrix R I n)).prod).trace) fun u v => by
    rw [List.map_append, List.map_append, List.prod_append, List.prod_append,
      Matrix.trace_mul_comm]

variable (R I) in
def matrixRep (n : ℕ) : FreeAlgebra (TraceAlgebra R I) I →ₐ[R]
    Matrix (Fin n) (Fin n) (MvPolynomial (I × Fin n × Fin n) R) :=
  lift (genericMatrix R I n) fun c =>
    ⟨Matrix.scalar (Fin n) (genericTrace R n c), Subalgebra.mem_center_iff.mpr fun b =>
      (Matrix.scalar_commute _ (fun _ => Commute.all _ _) b).symm⟩

structure LoopData (R I G B : Type*) [CommRing R] [Group G] [Ring B] [Algebra R B] where
  gen : I → G
  loop : G →* B
  close : B →ₗ[R] B
  close_mem_center : ∀ b, close b ∈ Subalgebra.center R B
  close_mul_comm : ∀ a b, close (a * b) = close (b * a)
  close_close_mul : ∀ a b, close (close a * b) = close a * close b

namespace LoopData

variable {G B : Type*} [Group G] [Ring B] [Algebra R B]

def loopTrace (D : LoopData R I G B) (γ : G) : B := D.close (D.loop γ)

def psiTrace (D : LoopData R I G B) : TraceAlgebra R I →ₐ[R] Subalgebra.center R B :=
  aeval <| cyclicLift (fun w => ⟨D.loopTrace (w.map D.gen).prod, D.close_mem_center _⟩)
    fun u v => Subtype.ext <| by
      simp only [loopTrace, List.map_append, List.prod_append, map_mul]
      exact D.close_mul_comm _ _

def psi (D : LoopData R I G B) : FreeAlgebra (TraceAlgebra R I) I →ₐ[R] B :=
  lift (D.loop ∘ D.gen) fun c => D.psiTrace (X c)

end LoopData

def cycleWord {m : ℕ} (σ : Perm (Fin m)) (a : Fin m) : List (Fin m) :=
  if σ a = a then [a] else σ.toList a

def cycleMins {m : ℕ} (σ : Perm (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun a => ∀ b, σ.SameCycle a b → a ≤ b

def permPhi {m : ℕ} (σ : Perm (Fin m)) (Y : Fin m → FreeAlgebra (TraceAlgebra R I) I) :
    TraceAlgebra R I :=
  ∏ a ∈ cycleMins σ, trace R I ((cycleWord σ a).map Y).prod

def cyclePhi {m : ℕ} (σ : Perm (Fin m)) (i₀ : Fin m)
    (Y : Fin m → FreeAlgebra (TraceAlgebra R I) I) : FreeAlgebra (TraceAlgebra R I) I :=
  ((cycleWord σ i₀).map Y).prod * algebraMap (TraceAlgebra R I) _
    (∏ a ∈ (cycleMins σ).filter (fun a => ¬ σ.SameCycle i₀ a),
      trace R I ((cycleWord σ a).map Y).prod)

def traceIdentity (m : ℕ) (Y : Fin m → FreeAlgebra (TraceAlgebra R I) I) : TraceAlgebra R I :=
  ∑ σ : Perm (Fin m), (Perm.sign σ : ℤ) • permPhi σ Y

def fundamentalTraceIdentity (n : ℕ) (Y : Fin (n + 1) → FreeAlgebra (TraceAlgebra R I) I) :
    TraceAlgebra R I :=
  traceIdentity (n + 1) Y

def traceIdentityG (n : ℕ) (Y : Fin n → FreeAlgebra (TraceAlgebra R I) I) :
    FreeAlgebra (TraceAlgebra R I) I :=
  ∑ σ : Perm (Fin (n + 1)), (Perm.sign σ : ℤ) •
    cyclePhi σ (Fin.last n) (Fin.snoc (α := fun _ => FreeAlgebra (TraceAlgebra R I) I) Y 1)

end TraceAlgebra

def Matrix.detPolarization {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (X : n → Matrix n n R) : R :=
  ∑ σ : Perm n, (Matrix.of fun i j => X (σ i) i j).det

end
