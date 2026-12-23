import Canon.Lemmas.Subfactor.TensorPowerRank

/-!
# Maschke's theorem on the left for the tensor powers over a subalgebra

Let `N` be a subalgebra of a complex algebra `M` with a map `E : M → N` and a finite dual basis
`b`, `bs` of `M` over `N`, `∑ j, b j * E (bs j * x) = x = ∑ j, E (x * b j) * bs j`, whose index
`∑ j, b j * bs j` is an invertible scalar `r`.
`Subfactor.TensorPowerSucc.isSemisimpleModule_of_isSemisimpleModule_sub`
passes semisimplicity of a tensor power `M ⊗_N ⋯ ⊗_N M` from its structure of an `N`-`N` bimodule
to that of an `N`-`M` bimodule, by averaging a projection over the basis on the right. This file
does the same on the left: for every subalgebra `Q` acting on the right, a tensor power that is
semisimple as an `N`-`Q` bimodule is semisimple as an `M`-`Q` bimodule.

## Main definitions and results

* `Subfactor.TensorPowerSucc.restrictLeft`: an `M`-`Q` sub-bimodule of a tensor power, seen as an
  `N`-`Q` sub-bimodule.
* `Subfactor.TensorPowerSucc.leftAverage`: the average `x ↦ r⁻¹ ∑ j, b j (π (bs j x))` of a map
  `π` of `N`-`Q` bimodules.
* `Subfactor.TensorPowerSucc.isSemisimpleModule_top_left`: Maschke's theorem on the left.
-/

namespace Subfactor

open scoped TensorProduct
open MulOpposite

universe u

variable {M : Type u} [Ring M] [Algebra ℂ M]

namespace TensorPowerSucc

variable (N : Subalgebra ℂ M)

/-- Left multiplication by a product. -/
theorem lmul_mul (k : ℕ) (a a' : M) (y : TensorPowerSucc N k) :
    lmul N k (a * a') y = lmul N k a (lmul N k a' y) := by
  rw [lmul_apply, lmul_apply, lmul_apply, smul_smul, Algebra.TensorProduct.tmul_mul_tmul,
    ← op_mul, mul_one]

section LeftMaschke

variable {N} (Q : Subalgebra ℂ M)

/-- An `M`-`Q` sub-bimodule of a tensor power, seen as an `N`-`Q` sub-bimodule: the same subset,
with the left action restricted from `M` to `N`. -/
noncomputable def restrictLeft {k : ℕ}
    (U : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc N k)) :
    Submodule (↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc N k) :=
  subBimodule N N Q U.toAddSubgroup (fun _ _ _ hx => lmul_mem N ⊤ Q U Algebra.mem_top hx)
    (fun _ hb _ hx => rmul_mem N ⊤ Q U hb hx)

/-- The submodule `restrictLeft Q U` has the same elements as `U`. -/
theorem mem_restrictLeft {k : ℕ}
    {U : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc N k)}
    {x : TensorPowerSucc N k} : x ∈ restrictLeft Q U ↔ x ∈ U :=
  Iff.rfl

variable {Q}

variable {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x) {r : ℂ} (hr : r ≠ 0)
  (hbr : ∑ j, b j * bs j = r • (1 : M))

/-- The left average `x ↦ r⁻¹ ∑ j, b_j (π (bs_j x))` of a map `π` over a dual basis. -/
noncomputable def leftAverage (r : ℂ) {k : ℕ}
    {U : Submodule (↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc N k)}
    (π : TensorPowerSucc N k →ₗ[↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ] ↥U) (x : TensorPowerSucc N k) :
    TensorPowerSucc N k :=
  r⁻¹ • ∑ j, lmul N k (b j) (π (lmul N k (bs j) x) : TensorPowerSucc N k)

include hEN hb hbs in
/-- The left average commutes with left multiplication by `M`. -/
theorem leftAverage_lmul {k : ℕ} {U : Submodule (↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc N k)}
    (π : TensorPowerSucc N k →ₗ[↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ] ↥U) (m : M) (x : TensorPowerSucc N k) :
    leftAverage b bs r π (lmul N k m x) = lmul N k m (leftAverage b bs r π x) := by
  unfold leftAverage
  rw [map_smul, map_sum]
  congr 1
  have h1 : ∀ j, lmul N k (b j) (π (lmul N k (bs j) (lmul N k m x)) : TensorPowerSucc N k) =
      ∑ i, lmul N k (b j * E (bs j * m * b i))
        (π (lmul N k (bs i) x) : TensorPowerSucc N k) := fun j => by
    have h2 : lmul N k (bs j) (lmul N k m x) =
        ∑ i, lmul N k (E (bs j * m * b i)) (lmul N k (bs i) x) := by
      rw [← lmul_mul]
      conv_lhs => rw [← hbs (bs j * m)]
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lmul_mul]
    rw [h2, map_sum, Submodule.coe_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coe_map_lmul' π (hEN _), ← lmul_mul]
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← LinearMap.sum_apply, ← map_sum]
  have h3 : ∑ j, b j * E (bs j * m * b i) = m * b i := by
    have h4 := hb (m * b i)
    rw [← h4]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc (bs j) m (b i)]
  rw [h3, lmul_mul]

omit [Fintype ι] in
/-- The left average commutes with right multiplication by `Q`. -/
theorem leftAverage_rmul [Fintype ι] {k : ℕ}
    {U : Submodule (↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc N k)}
    (π : TensorPowerSucc N k →ₗ[↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ] ↥U) {a : M} (ha : a ∈ Q)
    (x : TensorPowerSucc N k) :
    leftAverage b bs r π (rmul N k a x) = rmul N k a (leftAverage b bs r π x) := by
  unfold leftAverage
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lmul_rmul_comm, coe_map_rmul' π ha, lmul_rmul_comm]

/-- The left average is additive. -/
theorem leftAverage_add {k : ℕ} {U : Submodule (↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc N k)}
    (π : TensorPowerSucc N k →ₗ[↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ] ↥U) (x y : TensorPowerSucc N k) :
    leftAverage b bs r π (x + y) = leftAverage b bs r π x + leftAverage b bs r π y := by
  unfold leftAverage
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, map_add, Submodule.coe_add, map_add]

include hbr hr in
/-- The left average of a projection onto `U` fixes `U`, when the index is the invertible
scalar `r`. -/
theorem leftAverage_of_mem {k : ℕ}
    {U : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc N k)}
    (π : TensorPowerSucc N k →ₗ[↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ] ↥(restrictLeft Q U))
    (hπ : ∀ x : ↥(restrictLeft Q U), π x = x) {x : TensorPowerSucc N k} (hx : x ∈ U) :
    leftAverage b bs r π x = x := by
  unfold leftAverage
  have h1 : ∀ j, lmul N k (b j) (π (lmul N k (bs j) x) : TensorPowerSucc N k) =
      lmul N k (b j * bs j) x := fun j => by
    have h2 := hπ ⟨lmul N k (bs j) x, lmul_mem N ⊤ Q U Algebra.mem_top hx⟩
    rw [h2, lmul_mul]
  rw [Finset.sum_congr rfl fun j _ => h1 j, ← LinearMap.sum_apply, ← map_sum, hbr, map_smul,
    LinearMap.smul_apply, lmul_one, smul_smul, inv_mul_cancel₀ hr, one_smul]

/-- The left average of a map into `U` has values in `U`. -/
theorem leftAverage_mem {k : ℕ}
    {U : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc N k)}
    (π : TensorPowerSucc N k →ₗ[↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ] ↥(restrictLeft Q U)) (x : TensorPowerSucc N k) :
    leftAverage b bs r π x ∈ U := by
  unfold leftAverage
  refine Submodule.smul_of_tower_mem U r⁻¹ (Submodule.sum_mem U fun j _ => ?_)
  exact lmul_mem N ⊤ Q U Algebra.mem_top (π (lmul N k (bs j) x)).2

include hEN hb hbs hbr hr in
/-- **Maschke's theorem on the left** for a subalgebra `N` of `M` with a dual basis `b`, `bs`
whose index `∑ j, b j * bs j` is an invertible scalar: a tensor power that is semisimple as an
`N`-`Q` bimodule is semisimple as an `M`-`Q` bimodule. -/
theorem isSemisimpleModule_top_left (k : ℕ)
    [IsSemisimpleModule (↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc N k)] :
    IsSemisimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc N k) := by
  suffices h : ComplementedLattice
      (Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc N k)) from { __ := h }
  refine ⟨fun U => ?_⟩
  obtain ⟨V, hV⟩ := exists_isCompl (restrictLeft Q U)
  let π := Submodule.projectionOnto (restrictLeft Q U) V hV
  have hπ : ∀ x : ↥(restrictLeft Q U), π x = x := fun x =>
    Submodule.projectionOnto_apply_left hV x
  let P : TensorPowerSucc N k →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ] ↥U :=
    linearMapOfTmul (A := ↥(⊤ : Subalgebra ℂ M)) (B := (↥Q)ᵐᵒᵖ)
      (AddMonoidHom.mk' (fun x => (⟨leftAverage b bs r π x, leftAverage_mem b bs π x⟩ : ↥U))
        (fun x y => Subtype.ext (leftAverage_add b bs π x y)))
      (fun a q x => by
        refine Subtype.ext ?_
        show leftAverage b bs r π ((a ⊗ₜ[ℂ] q : ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) • x) =
          (a ⊗ₜ[ℂ] q : ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) • leftAverage b bs r π x
        have h1 : ∀ y : TensorPowerSucc N k,
            (a ⊗ₜ[ℂ] q : ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥Q)ᵐᵒᵖ) • y =
              lmul N k (a : M) (rmul N k ((unop q : ↥Q) : M) y) := fun y =>
          sub_tmul_smul N ⊤ Q k a (unop q) y
        rw [h1, h1, leftAverage_lmul hEN b bs hb hbs, leftAverage_rmul b bs π (unop q).2])
  have hP : ∀ x : ↥U, P x = x := fun x =>
    Subtype.ext (leftAverage_of_mem b bs hr hbr π hπ x.2)
  exact ⟨LinearMap.ker P, LinearMap.isCompl_of_proj hP⟩

end LeftMaschke

end TensorPowerSucc

end Subfactor
