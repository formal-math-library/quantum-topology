import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The tensor algebra of a graded module

For a module `M` over a commutative ring `R` that is graded by submodules `ℳ d`, the tensor
algebra `T(M)` is a graded algebra: a tensor `m₁ ⊗ ⋯ ⊗ m_k` of homogeneous elements has the sum
of their degrees, and the scalars have degree `0`.

## Main definitions

* `TensorAlgebra.ofGradedModule ℳ`: the tensor algebra of the graded module, as a graded
  algebra: the algebra `T(M)`, its homogeneous pieces, and the structure of graded algebra.
* `TensorAlgebra.ofGradedModule.piece ℳ n`: the piece of degree `n`.
* `TensorAlgebra.ofGradedModule.gradedAlgebra ℳ`: the structure of graded algebra on the pieces.
-/

universe u v

namespace TensorAlgebra

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

namespace ofGradedModule

/-- The piece of degree `n` of the tensor algebra of `M` for the submodules `ℳ d` of `M`: the
span of the products `ι m₁ * ⋯ * ι m_k`, for `k ≥ 0`, of elements `m_i ∈ ℳ d_i` with
`d₁ + ⋯ + d_k = n`. The empty product `1` has degree `0`. -/
def piece (ℳ : ℕ → Submodule R M) (n : ℕ) : Submodule R (TensorAlgebra R M) :=
  Submodule.span R {x | ∃ l : List (Σ d : ℕ, ℳ d),
    (l.map Sigma.fst).sum = n ∧ (l.map fun p => ι R (p.2 : M)).prod = x}

variable (ℳ : ℕ → Submodule R M)

theorem one_mem_piece : (1 : TensorAlgebra R M) ∈ piece ℳ 0 :=
  Submodule.subset_span ⟨[], rfl, rfl⟩

theorem ι_mem_piece {d : ℕ} {m : M} (hm : m ∈ ℳ d) : ι R m ∈ piece ℳ d :=
  Submodule.subset_span ⟨[⟨d, m, hm⟩], by simp, by simp⟩

theorem piece_mul_le (i j : ℕ) : piece ℳ i * piece ℳ j ≤ piece ℳ (i + j) := by
  rw [piece, piece, Submodule.span_mul_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨l₁, h₁, rfl⟩, _, ⟨l₂, h₂, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨l₁ ++ l₂, by simp [h₁, h₂], by simp⟩

theorem mul_mem_piece {i j : ℕ} {x y : TensorAlgebra R M} (hx : x ∈ piece ℳ i)
    (hy : y ∈ piece ℳ j) : x * y ∈ piece ℳ (i + j) :=
  piece_mul_le ℳ i j (Submodule.mul_mem_mul hx hy)

/-- The pieces form a graded monoid: `1` has degree `0` and products add degrees. -/
instance gradedMonoid : SetLike.GradedMonoid (piece ℳ) where
  one_mem := one_mem_piece ℳ
  mul_mem _ _ _ _ hx hy := mul_mem_piece ℳ hx hy

variable [DirectSum.Decomposition ℳ]

/-- The linear map from `M` to the direct sum of the pieces that sends `m` to the sum of the
`ι m_d`, each placed in degree `d`, where `m_d` is the component of `m` of degree `d`. -/
noncomputable def ιPiece : M →ₗ[R] DirectSum ℕ fun i => piece ℳ i :=
  (DirectSum.toModule R ℕ (DirectSum ℕ fun i => piece ℳ i) fun i =>
    (DirectSum.lof R ℕ (fun i => piece ℳ i) i) ∘ₗ
      ((ι R).restrict fun m (hm : m ∈ ℳ i) => ι_mem_piece ℳ hm)) ∘ₗ
    (DirectSum.decomposeLinearEquiv ℳ).toLinearMap

theorem ιPiece_of_mem {i : ℕ} {m : M} (hm : m ∈ ℳ i) :
    ιPiece ℳ m = DirectSum.of (fun i => piece ℳ i) i ⟨ι R m, ι_mem_piece ℳ hm⟩ := by
  have h : DirectSum.decompose ℳ m = DirectSum.lof R ℕ (fun i => ℳ i) i ⟨m, hm⟩ :=
    DirectSum.decompose_of_mem ℳ hm
  simp only [ιPiece, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, h, DirectSum.toModule_lof]
  rfl

theorem coeAlgHom_comp_lift_ιPiece :
    (DirectSum.coeAlgHom (piece ℳ)).comp (lift R (ιPiece ℳ)) =
      AlgHom.id R (TensorAlgebra R M) := by
  ext m
  simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    lift_ι_apply, AlgHom.id_apply]
  induction m using DirectSum.Decomposition.inductionOn ℳ with
  | zero => simp
  | homogeneous m => rw [ιPiece_of_mem ℳ m.2, DirectSum.coeAlgHom_of]
  | add m m' hm hm' => rw [map_add, map_add, hm, hm', map_add]

theorem lift_ιPiece_prod (l : List (Σ d : ℕ, ℳ d)) :
    ∀ (n : ℕ) (_ : (l.map Sigma.fst).sum = n)
      (hmem : (l.map fun p => ι R (p.2 : M)).prod ∈ piece ℳ n),
      lift R (ιPiece ℳ) (l.map fun p => ι R (p.2 : M)).prod =
        DirectSum.of (fun i => piece ℳ i) n ⟨_, hmem⟩ := by
  induction l with
  | nil =>
    rintro n rfl hmem
    simp only [List.map_nil, List.prod_nil, map_one]
    rfl
  | cons p l ih =>
    rintro n rfl hmem
    have hl : (l.map fun p => ι R (p.2 : M)).prod ∈ piece ℳ (l.map Sigma.fst).sum :=
      Submodule.subset_span ⟨l, rfl, rfl⟩
    simp only [List.map_cons, List.prod_cons, map_mul, lift_ι_apply, ih _ rfl hl,
      ιPiece_of_mem ℳ p.2.2, DirectSum.of_mul_of]
    rfl

theorem lift_ιPiece_of_mem {n : ℕ} {x : TensorAlgebra R M} (hx : x ∈ piece ℳ n) :
    lift R (ιPiece ℳ) x = DirectSum.of (fun i => piece ℳ i) n ⟨x, hx⟩ := by
  refine Submodule.span_induction (p := fun x hx => lift R (ιPiece ℳ) x =
    DirectSum.of (fun i => piece ℳ i) n ⟨x, hx⟩) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨l, hl, rfl⟩
    exact lift_ιPiece_prod ℳ l n hl _
  · rw [map_zero]
    exact (map_zero (DirectSum.of (fun i => piece ℳ i) n)).symm
  · intro x y hx hy ihx ihy
    rw [map_add, ihx, ihy, ← map_add]
    rfl
  · intro r x hx ih
    rw [map_smul, ih, ← DirectSum.lof_eq_of R, ← map_smul]
    rfl

/-- The structure of graded algebra on the pieces of the tensor algebra of a graded module: the
pieces multiply with addition of degrees, and the algebra map from `T(M)` to the direct sum of
the pieces that extends `ιPiece` decomposes every element into its homogeneous components. -/
noncomputable instance gradedAlgebra : GradedAlgebra (piece ℳ) :=
  GradedAlgebra.ofAlgHom (piece ℳ) (lift R (ιPiece ℳ)) (coeAlgHom_comp_lift_ιPiece ℳ)
    fun _ x => lift_ιPiece_of_mem ℳ x.2

end ofGradedModule

/-- The tensor algebra `T(M)` of a graded `R`-module `M`, as a graded algebra. The module `M` is
graded by the submodules `ℳ d`, which decompose it. The value has three parts: the `R`-algebra
`T(M)`, which is `TensorAlgebra R M`, the sum of `R` and of the tensor powers of `M`, multiplied
by juxtaposition of tensors, with `R` acting by scalars; its pieces, the piece of degree `n`
being spanned by the tensors `m₁ ⊗ ⋯ ⊗ m_k` of homogeneous elements whose degrees add up to `n`,
so that `R` sits in degree `0`; and the structure of graded algebra on the pieces.

See more: standard textbooks
Convention: `T(M)` is Mathlib's `TensorAlgebra R M`; a graded module is a module with submodules `ℳ d`, `d : ℕ`, that decompose it; the degree of a tensor of homogeneous elements is the sum of their degrees; `M_0 = 0` is not assumed, and under it the piece of degree `0` is `R`. -/
noncomputable def ofGradedModule (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] :
    (A : AlgCat.{max u v} R) × (𝒜 : ℕ → Submodule R A) × GradedAlgebra 𝒜 :=
  ⟨AlgCat.of R (TensorAlgebra R M), ofGradedModule.piece ℳ, ofGradedModule.gradedAlgebra ℳ⟩

end TensorAlgebra
