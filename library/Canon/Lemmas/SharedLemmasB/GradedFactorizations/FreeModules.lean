/-
Free modules over an algebra of functions, seen at the points.
-/
import Canon.MatrixFactorization.Equivariant.Forms
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Free modules over an algebra of functions

Let `A` be an algebra of complex functions on a set `Z`. The elements of a free `A`-module with
basis `b` are the regular maps from `Z` to the vector space on the index set of `b`, and the linear
maps between two such modules are the families of matrices with regular columns.

## Main definitions

* `coords`: the coordinates of an element of the module at a point.
* `matrixAt`: the matrix of a linear map at a point.

## Main results

* `exists_coords_eq`: every regular map is an element of the module.
* `exists_matrixAt_eq`: every family of matrices with regular columns is a linear map.
-/

namespace SharedLemmasB.GradedFactorizations

open MatrixFactorization

noncomputable section

variable {Z : Type*} {A : Subalgebra ℂ (Z → ℂ)} {X Y V : Type*} [AddCommGroup X] [Module A X]
  [AddCommGroup Y] [Module A Y] [AddCommGroup V] [Module A V] {I J K : Type*}

/-- The value of a function at a point. -/
def evalHom (A : Subalgebra ℂ (Z → ℂ)) (z : Z) : A →+* ℂ :=
  (Pi.evalRingHom (fun _ => ℂ) z).comp A.val.toRingHom

/-- The coordinates of an element of a free module at a point. -/
def coords (b : Module.Basis I A X) (z : Z) (x : X) : I →₀ ℂ :=
  (b.repr x).mapRange (evalHom A z) (map_zero _)

variable (b : Module.Basis I A X) (c : Module.Basis J A Y) (d : Module.Basis K A V)

/-- The coordinates at a point are the values of those of the element. -/
@[simp] theorem coords_apply (z : Z) (x : X) (i : I) : coords b z x i = (b.repr x i : Z → ℂ) z :=
  rfl

/-- The coordinates of zero. -/
@[simp] theorem coords_zero (z : Z) : coords b z 0 = 0 := by
  ext i
  simp

/-- The coordinates of a sum. -/
theorem coords_add (z : Z) (x y : X) : coords b z (x + y) = coords b z x + coords b z y := by
  ext i
  simp

/-- The coordinates of a difference. -/
theorem coords_sub (z : Z) (x y : X) : coords b z (x - y) = coords b z x - coords b z y := by
  ext i
  simp

/-- The coordinates of a multiple. -/
theorem coords_smul (z : Z) (a : A) (x : X) :
    coords b z (a • x) = (a : Z → ℂ) z • coords b z x := by
  ext i
  simp

/-- The coordinates of a basis vector. -/
theorem coords_basis (z : Z) (i : I) : coords b z (b i) = Finsupp.single i 1 := by
  rw [coords, b.repr_self, Finsupp.mapRange_single, map_one]

/-- An element of a free module is determined by its coordinates at all points. -/
theorem eq_of_coords_eq {x y : X} (h : ∀ z, coords b z x = coords b z y) : x = y :=
  b.repr.injective (Finsupp.ext fun i => Subtype.ext (funext fun z => DFunLike.congr_fun (h z) i))

include b in
/-- Induction on the elements of a free module: sums, and multiples of the basis vectors. -/
theorem free_induction {P : X → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (a : A) i, P (a • b i)) (x : X) : P x := by
  obtain ⟨v, rfl⟩ := b.repr.symm.surjective x
  induction v using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add v w hv hw => rw [map_add]; exact hadd _ _ hv hw
  | single i a => rw [b.repr_symm_single]; exact hsmul a i

/-- The coordinates of an element of a free module are a regular map. -/
theorem coords_mem_regularMaps (x : X) : (fun z => coords b z x) ∈ regularMaps A (I →₀ ℂ) := by
  induction x using free_induction b with
  | h0 => simp only [coords_zero]; exact (regularMaps A (I →₀ ℂ)).zero_mem
  | hadd x y hx hy => simp only [coords_add]; exact add_mem hx hy
  | hsmul a i => simp only [coords_smul, coords_basis]; exact smul_vec_mem_regularMaps a.2 _

/-- Every regular map to the space on the index set is given by an element of the free module. -/
theorem exists_coords_eq {f : Z → I →₀ ℂ} (hf : f ∈ regularMaps A (I →₀ ℂ)) :
    ∃ x : X, ∀ z, coords b z x = f z := by
  refine regularMaps_induction (P := fun f => ∃ x : X, ∀ z, coords b z x = f z) hf
    (fun a ha v => ⟨b.repr.symm (v.mapRange (fun t : ℂ => t • (⟨a, ha⟩ : A)) (zero_smul _ _)),
      fun z => ?_⟩) ?_
  · ext i
    rw [coords_apply, LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply]
    exact mul_comm _ _
  · rintro f g ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, fun z => by rw [coords_add, hx, hy, Pi.add_apply]⟩

/-- The matrix of a linear map at a point. -/
def matrixAt (φ : X →ₗ[A] Y) (z : Z) : (I →₀ ℂ) →ₗ[ℂ] J →₀ ℂ :=
  Finsupp.linearCombination ℂ fun i => coords c z (φ (b i))

/-- The columns of the matrix are the coordinates of the images of the basis. -/
theorem matrixAt_single (φ : X →ₗ[A] Y) (z : Z) (i : I) (t : ℂ) :
    matrixAt b c φ z (Finsupp.single i t) = t • coords c z (φ (b i)) :=
  Finsupp.linearCombination_single ..

/-- The matrix of a linear map sends the coordinates of an element to those of its image. -/
theorem matrixAt_coords (φ : X →ₗ[A] Y) (z : Z) (x : X) :
    matrixAt b c φ z (coords b z x) = coords c z (φ x) := by
  induction x using free_induction b with
  | h0 => rw [coords_zero, map_zero, map_zero, coords_zero]
  | hadd x y hx hy => rw [coords_add, map_add, map_add, coords_add, hx, hy]
  | hsmul a i =>
    rw [coords_smul, map_smul, map_smul, coords_smul, coords_basis, matrixAt_single, one_smul]

/-- The matrix of a composite is the product of the matrices. -/
theorem matrixAt_comp (ψ : Y →ₗ[A] V) (φ : X →ₗ[A] Y) (z : Z) :
    matrixAt b d (ψ ∘ₗ φ) z = matrixAt c d ψ z ∘ₗ matrixAt b c φ z := by
  refine Finsupp.lhom_ext fun i t => ?_
  rw [LinearMap.comp_apply, matrixAt_single, matrixAt_single, map_smul, matrixAt_coords]
  rfl

/-- The matrix of a sum. -/
theorem matrixAt_add (φ ψ : X →ₗ[A] Y) (z : Z) :
    matrixAt b c (φ + ψ) z = matrixAt b c φ z + matrixAt b c ψ z := by
  refine Finsupp.lhom_ext fun i t => ?_
  rw [LinearMap.add_apply, matrixAt_single, matrixAt_single, matrixAt_single, LinearMap.add_apply,
    coords_add, smul_add]

/-- The matrix of a difference. -/
theorem matrixAt_sub (φ ψ : X →ₗ[A] Y) (z : Z) :
    matrixAt b c (φ - ψ) z = matrixAt b c φ z - matrixAt b c ψ z := by
  refine Finsupp.lhom_ext fun i t => ?_
  rw [LinearMap.sub_apply, matrixAt_single, matrixAt_single, matrixAt_single, LinearMap.sub_apply,
    coords_sub, smul_sub]

/-- The matrix of the identity. -/
theorem matrixAt_id (z : Z) : matrixAt b b LinearMap.id z = LinearMap.id := by
  refine Finsupp.lhom_ext fun i t => ?_
  rw [matrixAt_single, LinearMap.id_apply, coords_basis, LinearMap.id_apply, Finsupp.smul_single,
    smul_eq_mul, mul_one]

/-- A linear map is determined by its matrices at all points. -/
theorem eq_of_matrixAt_eq {φ ψ : X →ₗ[A] Y} (h : ∀ z, matrixAt b c φ z = matrixAt b c ψ z) :
    φ = ψ :=
  b.ext fun i => eq_of_coords_eq c fun z => by
    have := LinearMap.congr_fun (h z) (Finsupp.single i 1)
    rwa [matrixAt_single, matrixAt_single, one_smul, one_smul] at this

/-- The columns of the matrices of a linear map are regular. -/
theorem matrixAt_mem_regularMaps (φ : X →ₗ[A] Y) (v : I →₀ ℂ) :
    (fun z => matrixAt b c φ z v) ∈ regularMaps A (J →₀ ℂ) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]; exact (regularMaps A (J →₀ ℂ)).zero_mem
  | add v w hv hw => simp only [map_add]; exact add_mem hv hw
  | single i t =>
    simp only [matrixAt_single]
    exact Submodule.smul_mem _ t (coords_mem_regularMaps c _)

/-- Every family of matrices with regular columns comes from a linear map. -/
theorem exists_matrixAt_eq {L : Z → (I →₀ ℂ) →ₗ[ℂ] J →₀ ℂ}
    (hL : ∀ v, (fun z => L z v) ∈ regularMaps A (J →₀ ℂ)) :
    ∃ φ : X →ₗ[A] Y, ∀ z, matrixAt b c φ z = L z := by
  choose y hy using fun i => exists_coords_eq c (hL (Finsupp.single i 1))
  refine ⟨b.constr A y, fun z => Finsupp.lhom_ext fun i t => ?_⟩
  rw [matrixAt_single, b.constr_basis, hy, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

end

end SharedLemmasB.GradedFactorizations
