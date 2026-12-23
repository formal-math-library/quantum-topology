import Canon.Lemmas.Algebra.SimpleDecomposition
import Canon.Lemmas.Matrix.FinsuppOpNorm
import Canon.Lemmas.Subfactor.RightDualBasis
import Canon.Lemmas.Subfactor.TensorPowerFrobenius
import Canon.PrincipalGraph.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Ranks of sub-bimodules of the tensor powers over a subalgebra

Let `N` be a subalgebra of a complex algebra `M` with a map `E : M → N` of `N`-`N` bimodules, a
finite dual basis `b`, `bs` of `M` over `N` whose index `∑ j, b j * bs j` is the scalar `r`, and a
trace `tr` on `M` with `tr ∘ E = tr`. This file computes right ranks over `N`
(`Subfactor.HasRightRank`) of sub-bimodules of the tensor powers `M ⊗_N ⋯ ⊗_N M`.

## Main results

* `Subfactor.HasRightRank.of_addEquiv`: the rank passes along additive equivalences that commute
  with right multiplication by `N`.
* `Subfactor.TensorPowerSucc.hasRightRank_restrictRight_iff`: an `N`-`M` sub-bimodule and its
  restriction to an `N`-`N` sub-bimodule have the same right rank over `N`.
* `Subfactor.TensorPowerSucc.hasRightRank_induce`: the rank of `T M` is `r` times the rank of
  `T`.
* `Subfactor.IsRankedSemisimple`: a bimodule is semisimple and finitely generated, and its simple
  sub-bimodules have scalar endomorphisms and positive ranks;
  `Subfactor.TensorPowerSucc.isRankedSemisimple_top` passes this from the `N`-`N` to the `N`-`M`
  bimodule structure of a tensor power.
* `Subfactor.TensorPowerSucc.graphNorm_le_sqrt_of_isPrincipalGraph`: if all tensor powers are
  semisimple `N`-`N` bimodules with ranks, the norm of the principal graph is at most `√r`, with
  equality for a finite graph.
-/

namespace Subfactor

open scoped TensorProduct
open MulOpposite

universe u v

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

/-- The rank passes along an additive equivalence that commutes with right multiplication by
`N`, even when the two bimodules have different algebras acting on the right. -/
theorem HasRightRank.of_addEquiv {A : Type v} [Ring A] [Algebra ℂ A] {Q Q' : Subalgebra ℂ M}
    {hNQ : N ≤ Q} {hNQ' : N ≤ Q'} {Y Y' : Type*} [AddCommGroup Y]
    [Module (A ⊗[ℂ] (↥Q)ᵐᵒᵖ) Y] [AddCommGroup Y'] [Module (A ⊗[ℂ] (↥Q')ᵐᵒᵖ) Y'] (g : Y ≃+ Y')
    (hg : ∀ (n : N) (x : Y),
      g (((1 : A) ⊗ₜ[ℂ] op (Subalgebra.inclusion hNQ n) : A ⊗[ℂ] (↥Q)ᵐᵒᵖ) • x) =
        ((1 : A) ⊗ₜ[ℂ] op (Subalgebra.inclusion hNQ' n) : A ⊗[ℂ] (↥Q')ᵐᵒᵖ) • g x)
    {τ : N →+ ℂ} {ρ : ℂ} (h : HasRightRank (A := A) N hNQ τ Y ρ) :
    HasRightRank (A := A) N hNQ' τ Y' ρ := by
  obtain ⟨n, y, φ, ⟨h1, h2⟩, hρ⟩ := h
  refine ⟨n, fun i => g (y i), fun i => (φ i).comp g.symm.toAddMonoidHom, ⟨fun i m x => ?_,
    fun x => ?_⟩, ?_⟩
  · show φ i (g.symm (((1 : A) ⊗ₜ[ℂ] op (Subalgebra.inclusion hNQ' m) : A ⊗[ℂ] (↥Q')ᵐᵒᵖ) • x)) =
      φ i (g.symm x) * m
    rw [← h1 i m (g.symm x)]
    congr 1
    rw [AddEquiv.symm_apply_eq, hg, AddEquiv.apply_symm_apply]
  · show ∑ i, ((1 : A) ⊗ₜ[ℂ] op (Subalgebra.inclusion hNQ' (φ i (g.symm x))) :
      A ⊗[ℂ] (↥Q')ᵐᵒᵖ) • g (y i) = x
    rw [Finset.sum_congr rfl fun i _ => (hg (φ i (g.symm x)) (y i)).symm, ← map_sum, h2,
      AddEquiv.apply_symm_apply]
  · show ∑ i, τ (φ i (g.symm (g (y i)))) = ρ
    simp only [AddEquiv.symm_apply_apply]
    exact hρ

namespace TensorPowerSucc

/-- The right rank over `N` of an `N`-`M` sub-bimodule of a tensor power is the rank of its
restriction to an `N`-`N` sub-bimodule. -/
theorem hasRightRank_restrictRight_iff {τ : N →+ ℂ} {l : ℕ+}
    (S : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPower N l)) (ρ : ℂ) :
    HasRightRank (A := ↥N) N le_rfl τ ↥(restrictRight N N S) ρ ↔
      HasRightRank (A := ↥N) N le_top τ ↥S ρ := by
  let g : ↥(restrictRight N N S) ≃+ ↥S :=
    { toFun := fun s => ⟨s.1, s.2⟩
      invFun := fun s => ⟨s.1, s.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have hg : ∀ (n : N) (x : ↥(restrictRight N N S)),
      g (((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion (le_refl N) n) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • x) =
        ((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion le_top n) :
          ↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) • g x := fun n x => rfl
  refine ⟨fun h => h.of_addEquiv g hg, fun h => h.of_addEquiv g.symm fun n x => ?_⟩
  rw [AddEquiv.symm_apply_eq, hg, AddEquiv.apply_symm_apply]

/-! ### The rank of the induced sub-bimodule -/

section Induce

variable {E : M →ₗ[ℂ] M} (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n) (hEN : ∀ x, E x ∈ N)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  {r : ℂ} (hbr : ∑ j, b j * bs j = r • (1 : M))
  (tr : M →ₗ[ℂ] ℂ) (htr : ∀ x y, tr (x * y) = tr (y * x)) (htrE : ∀ x, tr (E x) = tr x)

variable (N) in
/-- The restriction to the subalgebra `N` of a linear functional on `M`, as an additive map. -/
def traceRestrict (tr : M →ₗ[ℂ] ℂ) : ↥N →+ ℂ :=
  tr.toAddMonoidHom.comp N.subtype.toAddMonoidHom

omit [Fintype ι] in
/-- The restricted functional on an element of `N`. -/
theorem traceRestrict_apply (n : ↥N) : traceRestrict N tr n = tr (n : M) :=
  rfl

variable {k : ℕ} {T : Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k)}

/-- A right `N`-linear additive map from an `N`-`N` sub-bimodule to `N` is `ℂ`-linear. -/
theorem map_smul_of_right_linear (φ : ↥T →+ ↥N)
    (hφ : ∀ (n : N) (x : ↥T),
      φ (((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion (le_refl N) n) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • x) = φ x * n)
    (c : ℂ) (x : ↥T) : φ (c • x) = c • φ x := by
  have h : c • x = ((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion (le_refl N) (c • (1 : ↥N))) :
      ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • x := by
    have h1 : ((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion (le_refl N) (c • (1 : ↥N))) :
        ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) = c • (1 : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) := by
      rw [Algebra.TensorProduct.one_def, map_smul, map_one, op_smul, op_one,
        TensorProduct.tmul_smul]
    rw [h1, smul_assoc, one_smul]
  rw [h, hφ, mul_smul_comm, mul_one]

/-- The coordinate `y ↦ φ (π y)` of a tensor power, for a projection `π` onto a sub-bimodule `T`
and a right `N`-linear map `φ : T → N`, as a `ℂ`-linear map to `M`. -/
noncomputable def rankCoord (π : TensorPowerSucc N k →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T) (φ : ↥T →+ ↥N)
    (hφ : ∀ (n : N) (x : ↥T),
      φ (((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion (le_refl N) n) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • x) =
        φ x * n) :
    TensorPowerSucc N k →ₗ[ℂ] M where
  toFun y := (φ (π y) : M)
  map_add' y y' := by rw [map_add, map_add, Subalgebra.coe_add]
  map_smul' c y := by
    rw [LinearMap.map_smul_of_tower, map_smul_of_right_linear φ hφ, Subalgebra.coe_smul,
      RingHom.id_apply]

/-- The coordinate of `y n` is the coordinate of `y` times `n`. -/
theorem rankCoord_rmul (π : TensorPowerSucc N k →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T) (φ : ↥T →+ ↥N)
    (hφ : ∀ (n : N) (x : ↥T),
      φ (((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion (le_refl N) n) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • x) =
        φ x * n) (n : N) (y : TensorPowerSucc N k) :
    rankCoord π φ hφ (rmul N k n y) = rankCoord π φ hφ y * n := by
  have h : rmul N k n y = ((1 : ↥N) ⊗ₜ[ℂ] op n : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • y := by
    rw [sub_tmul_smul, OneMemClass.coe_one, lmul_one]
  show (φ (π (rmul N k n y)) : M) = (φ (π y) : M) * n
  rw [h, π.map_smul, ← Subalgebra.coe_mul, ← hφ n (π y)]
  rfl

/-- The coordinate of `y ⊗ x` in the tensor power with one more factor: `φ (π y) x`. -/
noncomputable def coordLift (π : TensorPowerSucc N k →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T) (φ : ↥T →+ ↥N)
    (hφ : ∀ (n : N) (x : ↥T),
      φ (((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion (le_refl N) n) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • x) =
        φ x * n) :
    TensorPowerSucc N (k + 1) →ₗ[ℂ] M :=
  snocLift N k ((LinearMap.mul ℂ M).comp (rankCoord π φ hφ)) (fun n y x => by
    show rankCoord π φ hφ (rmul N k n y) * x = rankCoord π φ hφ y * (n * x)
    rw [rankCoord_rmul, mul_assoc])

/-- The coordinate of `y ⊗ x`. -/
theorem coordLift_snoc (π : TensorPowerSucc N k →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T) (φ : ↥T →+ ↥N)
    (hφ : ∀ (n : N) (x : ↥T),
      φ (((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion (le_refl N) n) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • x) =
        φ x * n) (y : TensorPowerSucc N k) (x : M) :
    coordLift π φ hφ (snoc N k y x) = (φ (π y) : M) * x := by
  unfold coordLift
  rw [snocLift_snoc]
  rfl

/-- The coordinate of `t c` is the coordinate of `t` times `c`, for every `c` in `M`. -/
theorem coordLift_rmul (π : TensorPowerSucc N k →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T) (φ : ↥T →+ ↥N)
    (hφ : ∀ (n : N) (x : ↥T),
      φ (((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion (le_refl N) n) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • x) =
        φ x * n) (c : M) (t : TensorPowerSucc N (k + 1)) :
    coordLift π φ hφ (rmul N (k + 1) c t) = coordLift π φ hφ t * c := by
  induction t using snoc_induction with
  | snoc y x => rw [← snoc_mul_right, coordLift_snoc, coordLift_snoc, mul_assoc]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, add_mul]

include hEr hEN hb hbr htr htrE in
/-- The right rank over `N` of the induced sub-bimodule `T M` is the index times the rank of
`T`, when `T` is the range of a projection of `N`-`N` bimodules: a right dual basis `y i`, `φ i`
of `T` gives the right dual basis `y i ⊗ b j`, `y ⊗ x ↦ E (bs j * φ i y * x)` of `T M`. -/
theorem hasRightRank_induce (π : TensorPowerSucc N k →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T)
    (hπ : ∀ t : ↥T, π t = t) {ρ : ℂ}
    (h : HasRightRank (A := ↥N) N le_rfl (traceRestrict N tr) ↥T ρ) :
    HasRightRank (A := ↥N) N le_top (traceRestrict N tr) ↥(induce N T) (r * ρ) := by
  obtain ⟨n, y, φ, ⟨h1, h2⟩, hρ⟩ := h
  let y' : Fin n × ι → ↥(induce N T) := fun p =>
    ⟨snoc N k (y p.1 : TensorPowerSucc N k) (b p.2), snoc_mem_induce (y p.1).2 _⟩
  let φ' : Fin n × ι → ↥(induce N T) →+ ↥N := fun p =>
    AddMonoidHom.mk' (fun t => (⟨E (bs p.2 * coordLift π (φ p.1) (h1 p.1)
        (t : TensorPowerSucc N (k + 1))), hEN _⟩ : ↥N))
      (fun t t' => Subtype.ext (by
        show E (bs p.2 * coordLift π (φ p.1) (h1 p.1) ((t + t' : ↥(induce N T)) :
            TensorPowerSucc N (k + 1))) =
          E (bs p.2 * coordLift π (φ p.1) (h1 p.1) (t : TensorPowerSucc N (k + 1))) +
            E (bs p.2 * coordLift π (φ p.1) (h1 p.1) (t' : TensorPowerSucc N (k + 1)))
        rw [Submodule.coe_add, map_add, mul_add, map_add]))
  have hφ' : ∀ p t, ((φ' p t : ↥N) : M) =
      E (bs p.2 * coordLift π (φ p.1) (h1 p.1) (t : TensorPowerSucc N (k + 1))) := fun _ _ => rfl
  have hsmul : ∀ (m : N) (t : ↥(induce N T)),
      ((((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion le_top m) :
        ↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) • t : ↥(induce N T)) : TensorPowerSucc N (k + 1)) =
        rmul N (k + 1) m (t : TensorPowerSucc N (k + 1)) := fun m t => by
    rw [Submodule.coe_smul, sub_tmul_smul, OneMemClass.coe_one, lmul_one]
    rfl
  have key : IsRightDualBasis (A := ↥N) N le_top y' φ' := by
    refine ⟨fun p m t => Subtype.ext ?_, fun t => Subtype.ext ?_⟩
    · rw [hφ', hsmul, coordLift_rmul, ← mul_assoc, hEr m m.2, Subalgebra.coe_mul, hφ']
    · rw [Submodule.coe_sum]
      have h3 : ∀ p : Fin n × ι, ((((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion le_top (φ' p t)) :
          ↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) • y' p : ↥(induce N T)) :
            TensorPowerSucc N (k + 1)) =
          snoc N k (y p.1 : TensorPowerSucc N k) (b p.2 * E (bs p.2 *
            coordLift π (φ p.1) (h1 p.1) (t : TensorPowerSucc N (k + 1)))) := fun p => by
        rw [hsmul, hφ', snoc_mul_right]
      rw [Finset.sum_congr rfl fun p _ => h3 p, Fintype.sum_prod_type]
      have h4 : ∀ i : Fin n, ∑ j, snoc N k (y i : TensorPowerSucc N k) (b j * E (bs j *
          coordLift π (φ i) (h1 i) (t : TensorPowerSucc N (k + 1)))) =
          snoc N k (y i : TensorPowerSucc N k)
            (coordLift π (φ i) (h1 i) (t : TensorPowerSucc N (k + 1))) := fun i => by
        rw [← map_sum, hb]
      rw [Finset.sum_congr rfl fun i _ => h4 i]
      refine induce_induction (C := fun t => ∑ i, snoc N k (y i : TensorPowerSucc N k)
        (coordLift π (φ i) (h1 i) t) = t) t.2 (fun z hz x => ?_) ?_ (fun s t hs ht => ?_)
        (fun t ht => ?_)
      · have h5 : ∀ i : Fin n, snoc N k (y i : TensorPowerSucc N k)
            (coordLift π (φ i) (h1 i) (snoc N k z x)) =
            snoc N k (rmul N k (φ i ⟨z, hz⟩ : M) (y i : TensorPowerSucc N k)) x := fun i => by
          rw [coordLift_snoc, snoc_rmul N k (φ i ⟨z, hz⟩).2, hπ ⟨z, hz⟩]
        rw [Finset.sum_congr rfl fun i _ => h5 i, ← LinearMap.sum_apply, ← map_sum]
        have h6 := congrArg (fun w : ↥T => (w : TensorPowerSucc N k)) (h2 ⟨z, hz⟩)
        simp only [Submodule.coe_sum] at h6
        have h7 : ∀ i : Fin n, ((((1 : ↥N) ⊗ₜ[ℂ] op (Subalgebra.inclusion (le_refl N)
            (φ i ⟨z, hz⟩)) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • y i : ↥T) : TensorPowerSucc N k) =
            rmul N k (φ i ⟨z, hz⟩ : M) (y i : TensorPowerSucc N k) := fun i => by
          rw [Submodule.coe_smul, sub_tmul_smul, OneMemClass.coe_one, lmul_one]
          rfl
        rw [Finset.sum_congr rfl fun i _ => h7 i] at h6
        rw [h6]
      · simp only [map_zero, Finset.sum_const_zero]
      · simp only [map_add, Finset.sum_add_distrib]
        rw [hs, ht]
      · simp only [map_neg, Finset.sum_neg_distrib]
        rw [ht]
  have hrank := key.hasRightRank (traceRestrict N tr)
  have hsum : ∑ p, traceRestrict N tr (φ' p (y' p)) = r * ρ := by
    rw [Fintype.sum_prod_type, ← hρ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h8 : ∀ j, traceRestrict N tr (φ' (i, j) (y' (i, j))) =
        tr ((φ i (y i) : M) * (b j * bs j)) := fun j => by
      rw [traceRestrict_apply, hφ']
      show tr (E (bs j * coordLift π (φ i) (h1 i) (snoc N k (y i : TensorPowerSucc N k) (b j)))) = _
      rw [htrE, coordLift_snoc, hπ, htr, mul_assoc]
    rw [Finset.sum_congr rfl fun j _ => h8 j, ← map_sum, ← Finset.mul_sum, hbr, mul_smul_comm,
      mul_one, map_smul, smul_eq_mul, traceRestrict_apply]
  rw [hsum] at hrank
  exact hrank

end Induce

end TensorPowerSucc

/-! ### Semisimple modules -/

section Semisimple

variable {R : Type*} [Ring R] {X : Type*} [AddCommGroup X] [Module R X]

/-- A module that is the sum of finitely many simple submodules is semisimple and finitely
generated, and each of its simple submodules is isomorphic to one of the given ones. -/
theorem isSemisimpleModule_of_iSup_simple {ι : Type*} [Finite ι] (P : ι → Submodule R X)
    (hP : ⨆ s, P s = ⊤) (hs : ∀ s, IsSimpleModule R (P s)) :
    IsSemisimpleModule R X ∧ Module.Finite R X ∧
      ∀ S : Submodule R X, IsSimpleModule R S → ∃ s, Nonempty (P s ≃ₗ[R] S) := by
  have hss : IsSemisimpleModule R X :=
    isSemisimpleModule_of_isSemisimpleModule_submodule' (fun s => inferInstance) hP
  refine ⟨hss, ?_, fun S hS => ?_⟩
  · rw [Module.finite_def, ← hP]
    exact Submodule.fg_iSup P fun s =>
      (Submodule.fg_top (P s)).1 (Module.finite_def.1 inferInstance)
  · obtain ⟨C, hC⟩ := exists_isCompl S
    let p := Submodule.projectionOnto S C hC
    have hp : ∀ x : ↥S, p x = x := fun x => Submodule.projectionOnto_apply_left hC x
    have hex : ∃ s, p ∘ₗ (P s).subtype ≠ 0 := by
      by_contra hcon
      have hcon : ∀ s, p ∘ₗ (P s).subtype = 0 := fun s => by
        by_contra h0
        exact hcon ⟨s, h0⟩
      have hker : LinearMap.ker p = ⊤ := by
        rw [eq_top_iff, ← hP]
        refine iSup_le fun s x hx => ?_
        exact congrArg (fun g : ↥(P s) →ₗ[R] ↥S => g ⟨x, hx⟩) (hcon s)
      have := IsSimpleModule.nontrivial R ↥S
      obtain ⟨x, hx⟩ := exists_ne (0 : ↥S)
      apply hx
      rw [← hp x]
      exact LinearMap.mem_ker.1 (hker ▸ Submodule.mem_top)
    obtain ⟨s, hs0⟩ := hex
    exact ⟨s, ⟨LinearEquiv.ofBijective _
      ((LinearMap.bijective_or_eq_zero (p ∘ₗ (P s).subtype)).resolve_right hs0)⟩⟩

/-- A submodule of a finitely generated semisimple module is a finite direct sum of simple
submodules. -/
theorem exists_simple_decomposition_submodule [IsSemisimpleModule R X] [Module.Finite R X]
    (W : Submodule R X) :
    ∃ (m : ℕ) (S : Fin m → Submodule R X) (_ : ↥W ≃ₗ[R] Π₀ i, S i),
      ∀ i, IsSimpleModule R (S i) := by
  obtain ⟨C, hC⟩ := exists_isCompl W
  have hfin : Module.Finite R ↥W :=
    Module.Finite.of_surjective (Submodule.projectionOnto W C hC) fun x =>
      ⟨x, Submodule.projectionOnto_apply_left hC x⟩
  obtain ⟨m, S, e, hS⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp R ↥W
  let g : ∀ i, ↥(S i) ≃ₗ[R] ↥((S i).map W.subtype) := fun i =>
    Submodule.equivMapOfInjective W.subtype W.injective_subtype (S i)
  exact ⟨m, fun i => (S i).map W.subtype, e.trans (DFinsupp.mapRange.linearEquiv g),
    fun i => IsSimpleModule.congr (g i).symm⟩

/-- Scalar endomorphisms pass along an isomorphism. -/
theorem exists_eq_smul_id_of_linearEquiv [Algebra ℂ R] [Module ℂ X] [IsScalarTower ℂ R X]
    {Z : Type*} [AddCommGroup Z] [Module R Z] [Module ℂ Z] [IsScalarTower ℂ R Z] (e : X ≃ₗ[R] Z)
    (h : ∀ f : X →ₗ[R] X, ∃ z : ℂ, f = z • LinearMap.id) (f : Z →ₗ[R] Z) :
    ∃ z : ℂ, f = z • LinearMap.id := by
  obtain ⟨z, hz⟩ := h (e.symm.toLinearMap ∘ₗ f ∘ₗ e.toLinearMap)
  refine ⟨z, LinearMap.ext fun x => ?_⟩
  have h1 := congrArg (fun g : X →ₗ[R] X => e (g (e.symm x))) hz
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq] at h1
  rw [h1, LinearMap.smul_apply, LinearMap.id_apply]
  have h2 : z • e.symm x = (z • (1 : R)) • e.symm x := by rw [smul_assoc, one_smul]
  have h3 : z • x = (z • (1 : R)) • x := by rw [smul_assoc, one_smul]
  rw [h2, h3, map_smul, LinearEquiv.apply_symm_apply]

/-- An endomorphism `g` of a simple module `S` is a scalar as soon as `S` is, as a complex
vector space, a module `W` over a second ring whose endomorphisms form a finite-dimensional
space and `g` is also an endomorphism of `W`. -/
theorem exists_eq_smul_id_of_finite_end {R₂ : Type*} [Ring R₂] [Algebra ℂ R] [Algebra ℂ R₂]
    [Module ℂ X] [IsScalarTower ℂ R X] [IsSimpleModule R X] {W : Type*} [AddCommGroup W]
    [Module R₂ W] [Module ℂ W] [IsScalarTower ℂ R₂ W] [Module.Finite ℂ (W →ₗ[R₂] W)]
    (i : X ≃+ W) (hi : ∀ (z : ℂ) (x : X), i (z • x) = z • i x) (g : X →ₗ[R] X)
    (g' : W →ₗ[R₂] W) (h : ∀ x, g' (i x) = i (g x)) : ∃ z : ℂ, g = z • LinearMap.id := by
  have hnt := IsSimpleModule.nontrivial R X
  have hntW : Nontrivial W := i.injective.nontrivial
  obtain ⟨z, hz⟩ := Canon.exists_not_bijective_sub_smul (K := ℂ) g'
  refine ⟨z, sub_eq_zero.1 ((LinearMap.bijective_or_eq_zero
    (g - z • (LinearMap.id : X →ₗ[R] X))).resolve_left fun hbij => hz ?_)⟩
  have hval : ∀ x, (g' - z • (LinearMap.id : W →ₗ[R₂] W)) (i x) =
      i ((g - z • (LinearMap.id : X →ₗ[R] X)) x) := fun x => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, h, hi]
  have hfun : ⇑(g' - z • (LinearMap.id : W →ₗ[R₂] W)) =
      i ∘ ⇑(g - z • (LinearMap.id : X →ₗ[R] X)) ∘ i.symm := by
    funext w
    rw [Function.comp_apply, Function.comp_apply, ← hval, AddEquiv.apply_symm_apply]
  rw [hfun]
  exact i.bijective.comp (hbij.comp i.symm.bijective)

end Semisimple

/-! ### Semisimple bimodules with ranks -/

section Ranked

variable {Q : Subalgebra ℂ M} (hNQ : N ≤ Q) (τ : ↥N →+ ℂ)

variable (N) in
/-- The `N`-`Q` bimodule `X` is semisimple and finitely generated, and each of its simple
sub-bimodules has only scalar endomorphisms and a right rank over `N` that is a positive real
number. -/
def IsRankedSemisimple (X : Type*) [AddCommGroup X] [Module (↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) X] [Module ℂ X]
    [IsScalarTower ℂ (↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) X] : Prop :=
  IsSemisimpleModule (↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) X ∧ Module.Finite (↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) X ∧
    ∀ S : Submodule (↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) X, IsSimpleModule (↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) S →
      (∀ f : S →ₗ[↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ] S, ∃ z : ℂ, f = z • LinearMap.id) ∧
        ∃ ρ : ℝ, 0 < ρ ∧ HasRightRank (A := ↥N) N hNQ τ S (ρ : ℂ)

variable {X : Type*} [AddCommGroup X] [Module (↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) X] [Module ℂ X]
  [IsScalarTower ℂ (↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) X]

variable {hNQ τ}

/-- A bimodule that is the sum of finitely many simple sub-bimodules with scalar endomorphisms
and positive right ranks is semisimple with ranks. -/
theorem isRankedSemisimple_of_iSup {n : ℕ} (P : Fin n → Submodule (↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) X)
    (hP : ⨆ s, P s = ⊤)
    (h : ∀ s, IsSimpleModule (↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) (P s) ∧
      (∀ f : P s →ₗ[↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ] P s, ∃ z : ℂ, f = z • LinearMap.id) ∧
        ∃ ρ : ℝ, 0 < ρ ∧ HasRightRank (A := ↥N) N hNQ τ (P s) (ρ : ℂ)) :
    IsRankedSemisimple N hNQ τ X := by
  obtain ⟨h1, h2, h3⟩ := isSemisimpleModule_of_iSup_simple (R := ↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) P hP
    fun s => (h s).1
  refine ⟨h1, h2, fun S hS => ?_⟩
  obtain ⟨s, ⟨e⟩⟩ : ∃ s, Nonempty (↥(P s) ≃ₗ[↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ] ↥S) := h3 S hS
  obtain ⟨-, hsch, ρ, hρ, hrk⟩ := h s
  exact ⟨exists_eq_smul_id_of_linearEquiv (R := ↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) (X := ↥(P s)) (Z := ↥S) e hsch,
    ρ, hρ, hrk.congr e⟩

/-- In a semisimple bimodule with ranks every sub-bimodule is a finite direct sum of simple
sub-bimodules, which have positive ranks, and its rank is the sum of their ranks. -/
theorem IsRankedSemisimple.exists_decomposition (h : IsRankedSemisimple N hNQ τ X)
    (W : Submodule (↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) X) :
    ∃ (m : ℕ) (S : Fin m → Submodule (↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) X)
      (_ : ↥W ≃ₗ[↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ] Π₀ i, S i) (ρ : Fin m → ℝ),
      (∀ i, IsSimpleModule (↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) (S i)) ∧ (∀ i, 0 < ρ i) ∧
      (∀ i, HasRightRank (A := ↥N) N hNQ τ (S i) (ρ i : ℂ)) ∧
      HasRightRank (A := ↥N) N hNQ τ ↥W ((∑ i, ρ i : ℝ) : ℂ) := by
  obtain ⟨hss, hfin, hsimple⟩ := h
  obtain ⟨m, S, e, hS⟩ : ∃ (m : ℕ) (S : Fin m → Submodule (↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) X)
      (_ : ↥W ≃ₗ[↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ] Π₀ i, S i), ∀ i, IsSimpleModule (↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) (S i) :=
    exists_simple_decomposition_submodule (R := ↥N ⊗[ℂ] (↥Q)ᵐᵒᵖ) W
  choose ρ hρ hrk using fun i => (hsimple (S i) (hS i)).2
  refine ⟨m, S, e, ρ, hS, hρ, hrk, ?_⟩
  have h1 := (HasRightRank.dfinsupp (fun i => (ρ i : ℂ)) hrk).congr (Y' := ↥W) e.symm
  rwa [← Complex.ofReal_sum] at h1

end Ranked

namespace TensorPowerSucc

/-! ### From `N`-`N` bimodules to `N`-`M` bimodules -/

section Top

variable {E : M →ₗ[ℂ] M} (hEN : ∀ x, E x ∈ N)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x) {r : ℂ} (hr : r ≠ 0)
  (hbr : ∑ j, b j * bs j = r • (1 : M)) {τ : ↥N →+ ℂ}

/-- A map of `N`-`M` bimodules of an `N`-`M` sub-bimodule, as a map of `N`-`N` bimodules of its
restriction. -/
noncomputable def restrictEnd {l : ℕ+}
    {S : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPower N l)}
    (g : ↥S →ₗ[↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] ↥S) :
    ↥(restrictRight N N S) →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(restrictRight N N S) :=
  linearMapOfTmul (A := ↥N) (B := (↥N)ᵐᵒᵖ)
    (AddMonoidHom.mk' (fun w => (⟨(g (ofRestrict w) : TensorPower N l), (g (ofRestrict w)).2⟩ :
        ↥(restrictRight N N S)))
      (fun w w' => Subtype.ext (by
        show (g (ofRestrict (w + w')) : TensorPower N l) =
          (g (ofRestrict w) : TensorPower N l) + (g (ofRestrict w') : TensorPower N l)
        have h : ofRestrict (w + w') = ofRestrict w + ofRestrict w' := rfl
        rw [h, map_add, Submodule.coe_add])))
    (fun a q w => Subtype.ext (by
      show (g (ofRestrict ((a ⊗ₜ[ℂ] q : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • w)) : TensorPower N l) =
        (a ⊗ₜ[ℂ] q : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • (g (ofRestrict w) : TensorPower N l)
      have h : ofRestrict ((a ⊗ₜ[ℂ] q : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • w) =
          (a ⊗ₜ[ℂ] op (⟨((unop q : N) : M), Algebra.mem_top⟩ : (⊤ : Subalgebra ℂ M)) :
            ↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) • ofRestrict w := rfl
      rw [h, g.map_smul, Submodule.coe_smul]
      rfl))

set_option maxSynthPendingDepth 2 in
include hEN hb hbs hr hbr in
/-- A tensor power that is semisimple with ranks as an `N`-`N` bimodule is semisimple with ranks
as an `N`-`M` bimodule. -/
theorem isRankedSemisimple_top {l : ℕ+} (h : IsRankedSemisimple N le_rfl τ (TensorPower N l)) :
    IsRankedSemisimple N le_top τ (TensorPower N l) := by
  have h' := h
  obtain ⟨hss, hfin, hsimple⟩ := h'
  refine ⟨isSemisimpleModule_of_isSemisimpleModule_sub hEN b bs hb hbs hr hbr l.natPred, ?_,
    fun S hS => ?_⟩
  · obtain ⟨s, hs⟩ := Module.finite_def.1 hfin
    refine Module.finite_def.2 ⟨s, eq_top_iff.2 fun x _ => ?_⟩
    have h1 : Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (s : Set (TensorPower N l)) ≤
        restrictRight N N (Submodule.span (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
          (s : Set (TensorPower N l))) :=
      Submodule.span_le.2 fun y hy => Submodule.subset_span hy
    exact h1 (hs ▸ Submodule.mem_top)
  · obtain ⟨m, S', e, ρ, hS', hρ, hrk, hW⟩ := h.exists_decomposition (restrictRight N N S)
    have hnt := IsSimpleModule.nontrivial (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) ↥S
    have hntW : Nontrivial ↥(restrictRight N N S) := by
      obtain ⟨x, hx⟩ := exists_ne (0 : ↥S)
      exact ⟨⟨⟨x.1, x.2⟩, 0, fun h0 => hx (Subtype.ext (congrArg Subtype.val h0))⟩⟩
    refine ⟨fun g => ?_, ∑ i, ρ i, ?_, (hasRightRank_restrictRight_iff S _).1 hW⟩
    · have hfinEnd : Module.Finite ℂ
          (↥(restrictRight N N S) →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥(restrictRight N N S)) :=
        Canon.finite_end_of_simple_decomposition (K := ℂ) (R := ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)
          (W := ↥(restrictRight N N S)) (S := fun i => ↥(S' i)) e hS'
          fun i => (hsimple (S' i) (hS' i)).1
      exact exists_eq_smul_id_of_finite_end (R := ↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
        (R₂ := ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (X := ↥S) (W := ↥(restrictRight N N S))
        { toFun := fun s => ⟨s.1, s.2⟩
          invFun := fun s => ⟨s.1, s.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl } (fun _ _ => rfl) g (restrictEnd g) fun _ => rfl
    · obtain ⟨x, hx⟩ := exists_ne (0 : ↥(restrictRight N N S))
      have hex : ∃ i, e x i ≠ 0 := by
        by_contra hcon
        have hcon : ∀ i, e x i = 0 := fun i => by
          by_contra h0
          exact hcon ⟨i, h0⟩
        have h0 : e x = 0 := DFinsupp.ext hcon
        exact hx (by simpa using h0)
      obtain ⟨i, -⟩ := hex
      exact Finset.sum_pos (fun i _ => hρ i) ⟨i, Finset.mem_univ i⟩

end Top

end TensorPowerSucc

/-! ### The norm of the principal graph -/

/-- Counting with multiplicities: if every index `i` is related to at most one `w`, and related
indices carry the same weight, then the weighted count over any finite set of `w` is at most the
total weight of the indices, with equality when every index is related to a `w` of the set. -/
theorem sum_card_mul_le {κ : Type*} {m : ℕ} (Rel : Fin m → κ → Prop) (ρ : Fin m → ℝ) (ρ' : κ → ℝ)
    (hρ : ∀ i, 0 ≤ ρ i) (hfun : ∀ i w w', Rel i w → Rel i w' → w = w')
    (hrel : ∀ i w, Rel i w → ρ' w = ρ i) (u : Finset κ) :
    ∑ w ∈ u, (Nat.card {i // Rel i w} : ℝ) * ρ' w ≤ ∑ i, ρ i ∧
      ((∀ i, ∃ w ∈ u, Rel i w) →
        ∑ w ∈ u, (Nat.card {i // Rel i w} : ℝ) * ρ' w = ∑ i, ρ i) := by
  classical
  have h1 : ∀ w, (Nat.card {i // Rel i w} : ℝ) * ρ' w = ∑ i, if Rel i w then ρ i else 0 :=
    fun w => by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter,
        Finset.sum_congr rfl fun i hi => (hrel i w (Finset.mem_filter.1 hi).2).symm,
        Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ w ∈ u, (Nat.card {i // Rel i w} : ℝ) * ρ' w =
      ∑ i, ((u.filter (Rel i)).card : ℝ) * ρ i := by
    rw [Finset.sum_congr rfl fun w _ => h1 w, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h3 : ∀ i, (u.filter (Rel i)).card ≤ 1 := fun i =>
    Finset.card_le_one.2 fun a ha b hb =>
      hfun i a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
  rw [h2]
  refine ⟨Finset.sum_le_sum fun i _ => ?_, fun hall => Finset.sum_congr rfl fun i _ => ?_⟩
  · calc ((u.filter (Rel i)).card : ℝ) * ρ i ≤ 1 * ρ i :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h3 i) (hρ i)
      _ = ρ i := one_mul _
  · obtain ⟨w, hw, hr⟩ := hall i
    have h4 : (u.filter (Rel i)).card = 1 :=
      le_antisymm (h3 i) (Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨hw, hr⟩⟩)
    rw [h4, Nat.cast_one, one_mul]

namespace TensorPowerSucc

section Graph

variable {E : M →ₗ[ℂ] M} (hEl : ∀ n ∈ N, ∀ x, E (n * x) = n * E x)
  (hEr : ∀ n ∈ N, ∀ x, E (x * n) = E x * n) (hEN : ∀ x, E x ∈ N)
  {ι : Type*} [Fintype ι] (b bs : ι → M) (hb : ∀ x, ∑ j, b j * E (bs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * b j) * bs j = x) {r : ℝ} (hr : 0 < r)
  (hbr : ∑ j, b j * bs j = (r : ℂ) • (1 : M))
  (tr : M →ₗ[ℂ] ℂ) (htr : ∀ x y, tr (x * y) = tr (y * x)) (htrE : ∀ x, tr (E x) = tr x)
  (hX : ∀ k : ℕ, IsRankedSemisimple N le_rfl (traceRestrict N tr) (TensorPowerSucc N k))
  {V : Type*} (X : V → Label N N) (hirr : ∀ v, (X v).IsIrreducible)
  (hinj : ∀ v w, (X v).Iso (X w) → v = w)
  (hsurj : ∀ L : Label N N, L.IsIrreducible → ∃ v, L.Iso (X v)) (d : V → ℝ)
  (hdl : ∀ w T, X w = Sum.inl T →
    HasRightRank (A := ↥N) N le_rfl (traceRestrict N tr) T.2 (d w : ℂ))
  (hdr : ∀ w S, X w = Sum.inr S →
    HasRightRank (A := ↥N) N le_top (traceRestrict N tr) S.2 ((Real.sqrt r * d w : ℝ) : ℂ))

include htr hX hirr hinj hsurj hdl in
/-- The row of an `N`-`M` bimodule `S` in the adjacency matrix: the ranks of the irreducible
`N`-`N` bimodules, counted with the number of edges to `S`, add up to at most the rank of `S`,
and to exactly the rank of `S` when all vertices are counted. -/
theorem sum_edges_inr_mul_le (S : SubBimodule N N ⊤) {σ : ℝ}
    (hσ : HasRightRank (A := ↥N) N le_top (traceRestrict N tr) S.2 (σ : ℂ)) (u : Finset V) :
    ∑ w ∈ u, ((Label.edges (Sum.inr S) (X w) : ℕ) : ℝ) * d w ≤ σ ∧
      ((∀ w, w ∈ u) → ∑ w ∈ u, ((Label.edges (Sum.inr S) (X w) : ℕ) : ℝ) * d w = σ) := by
  obtain ⟨k, S⟩ := S
  obtain ⟨m, S', e, ρ, hS', hρ, hrk, hW⟩ :=
    (hX k.natPred).exists_decomposition (restrictRight N N S)
  have hτ : ∀ a c : ↥N, traceRestrict N tr (a * c) = traceRestrict N tr (c * a) :=
    fun a c => htr a c
  have hσρ : σ = ∑ i, ρ i :=
    Complex.ofReal_injective (((hasRightRank_restrictRight_iff S _).2 hσ).unique hτ hW)
  let Rel : Fin m → V → Prop := fun i w =>
    ∃ T : SubBimodule N N N, X w = Sum.inl T ∧ Nonempty (↥(S' i) ≃ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T.2)
  have hedges : ∀ w, (Label.edges (Sum.inr ⟨k, S⟩) (X w) : ℕ) = Nat.card {i // Rel i w} := by
    intro w
    rcases hw : X w with T | S''
    · have hT : IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) ↥T.2 := by
        have h1 := hirr w
        rw [hw] at h1
        exact h1
      have hsch := ((hX T.1.natPred).2.2 T.2 hT).1
      have h1 : Label.edges (Sum.inr ⟨k, S⟩) (Sum.inl T) =
          Module.finrank ℂ (↥(restrictRight N N S) →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T.2) := rfl
      rw [h1, Canon.finrank_linearMap_of_simple_decomposition (K := ℂ)
        (R := ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (W := ↥(restrictRight N N S)) (S := fun i => ↥(S' i))
        (T := ↥T.2) e hS' hsch]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ⟨fun h => ⟨T, hw, h⟩, ?_⟩)
      rintro ⟨T', hT', h⟩
      cases Sum.inl.inj (hw.symm.trans hT')
      exact h
    · have h1 : Label.edges (Sum.inr ⟨k, S⟩) (Sum.inr S'' : Label N N) = 0 := rfl
      have h2 : IsEmpty {i // Rel i w} := ⟨fun ⟨i, T, hT, _⟩ => by
        rw [hw] at hT
        cases hT⟩
      rw [h1, Nat.card_of_isEmpty]
  have hcount := sum_card_mul_le Rel ρ d (fun i => (hρ i).le)
    (fun i w w' ⟨T, hT, ⟨e1⟩⟩ ⟨T', hT', ⟨e2⟩⟩ => hinj w w' (by
      rw [hT, hT']
      exact ⟨e1.symm.trans e2⟩))
    (fun i w ⟨T, hT, ⟨e1⟩⟩ => Complex.ofReal_injective
      ((hdl w T hT).unique hτ ((hrk i).congr (Y' := ↥T.2) e1))) u
  simp_rw [hedges]
  rw [hσρ]
  refine ⟨hcount.1, fun hall => hcount.2 fun i => ?_⟩
  obtain ⟨w, hw⟩ := hsurj (Sum.inl ⟨k, S' i⟩) (hS' i)
  rcases hXw : X w with T | S''
  · rw [hXw] at hw
    exact ⟨w, hall w, T, hXw, hw⟩
  · rw [hXw] at hw
    exact hw.elim

include hEl hEr hEN hb hbs hr hbr htr htrE hX hirr hinj hsurj hdr in
/-- The row of an `N`-`N` bimodule `T` in the adjacency matrix: the ranks of the irreducible
`N`-`M` bimodules, counted with the number of edges to `T`, add up to at most the index times
the rank of `T`, and to exactly that when all vertices are counted. -/
theorem sum_edges_inl_mul_le (T : SubBimodule N N N) {ρT : ℝ}
    (hρT : HasRightRank (A := ↥N) N le_rfl (traceRestrict N tr) T.2 (ρT : ℂ)) (u : Finset V) :
    ∑ w ∈ u, ((Label.edges (Sum.inl T) (X w) : ℕ) : ℝ) * (Real.sqrt r * d w) ≤ r * ρT ∧
      ((∀ w, w ∈ u) →
        ∑ w ∈ u, ((Label.edges (Sum.inl T) (X w) : ℕ) : ℝ) * (Real.sqrt r * d w) = r * ρT) := by
  obtain ⟨k, T⟩ := T
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hτ : ∀ a c : ↥N, traceRestrict N tr (a * c) = traceRestrict N tr (c * a) :=
    fun a c => htr a c
  have hss := (hX k.natPred).1
  obtain ⟨C, hC⟩ := exists_isCompl T
  have hind := hasRightRank_induce hEr hEN b bs hb hbr tr htr htrE
    (Submodule.projectionOnto T C hC) (fun t => Submodule.projectionOnto_apply_left hC t) hρT
  have hXM : ∀ l : ℕ+, IsRankedSemisimple N le_top (traceRestrict N tr) (TensorPower N l) :=
    fun l => isRankedSemisimple_top hEN b bs hb hbs hr0 hbr (hX l.natPred)
  obtain ⟨m, S', e, σ, hS', hσ, hrk, hW⟩ := (hXM (k.natPred + 1).succPNat).exists_decomposition
    (induce N T : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPower N (k.natPred + 1).succPNat))
  have hσρ : r * ρT = ∑ i, σ i := Complex.ofReal_injective (by
    rw [Complex.ofReal_mul]
    exact hind.unique hτ hW)
  let Rel : Fin m → V → Prop := fun i w =>
    ∃ S : SubBimodule N N ⊤, X w = Sum.inr S ∧
      Nonempty (↥(S' i) ≃ₗ[↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] ↥S.2)
  have hedges : ∀ w, (Label.edges (Sum.inl ⟨k, T⟩) (X w) : ℕ) = Nat.card {i // Rel i w} := by
    intro w
    rcases hw : X w with T' | S
    · have h1 : Label.edges (Sum.inl ⟨k, T⟩) (Sum.inl T' : Label N N) = 0 := rfl
      have h2 : IsEmpty {i // Rel i w} := ⟨fun ⟨i, S, hS, _⟩ => by
        rw [hw] at hS
        cases hS⟩
      rw [h1, Nat.card_of_isEmpty]
    · have hS : IsSimpleModule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) ↥S.2 := by
        have h1 := hirr w
        rw [hw] at h1
        exact h1
      have hsch := ((hXM S.1).2.2 S.2 hS).1
      have h1 : Label.edges (Sum.inl ⟨k, T⟩) (Sum.inr S) =
          Module.finrank ℂ (↥(restrictRight N N S.2) →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] ↥T) := rfl
      have h2 := Canon.finrank_linearMap_of_simple_decomposition' (K := ℂ)
        (R := ↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (W := ↥(induce N T))
        (S := fun i => ↥(S' i)) (T := ↥S.2) e hS' hsch
      rw [h1, finrank_restrictRight_eq_finrank_induce hEl hEr hEN b bs hb hbs, h2]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ⟨fun h => ⟨S, hw, h⟩, ?_⟩)
      rintro ⟨S'', hS'', h⟩
      cases Sum.inr.inj (hw.symm.trans hS'')
      exact h
  have hcount := sum_card_mul_le Rel σ (fun w => Real.sqrt r * d w) (fun i => (hσ i).le)
    (fun i w w' ⟨S, hS, ⟨e1⟩⟩ ⟨S'', hS'', ⟨e2⟩⟩ => hinj w w' (by
      rw [hS, hS'']
      exact ⟨e1.symm.trans e2⟩))
    (fun i w ⟨S, hS, ⟨e1⟩⟩ => Complex.ofReal_injective
      ((hdr w S hS).unique hτ ((hrk i).congr (Y' := ↥S.2) e1))) u
  simp_rw [hedges]
  rw [hσρ]
  refine ⟨hcount.1, fun hall => hcount.2 fun i => ?_⟩
  obtain ⟨w, hw⟩ := hsurj (Sum.inr ⟨(k.natPred + 1).succPNat, S' i⟩) (hS' i)
  rcases hXw : X w with T' | S
  · rw [hXw] at hw
    exact hw.elim
  · rw [hXw] at hw
    exact ⟨w, hall w, S, hXw, hw⟩

include hEl hEr hEN hb hbs hr hbr htr htrE hX in
/-- **The norm of the principal graph** of a subalgebra `N` of `M` with a bimodule map
`E : M → N`, a finite dual basis of index `r > 0` and a trace preserved by `E`, all of whose
tensor powers are semisimple `N`-`N` bimodules with positive ranks: the norm is at most `√r`,
and it is `√r` when the graph is finite. The weights `rank T` on the `N`-`N` bimodules and
`rank S / √r` on the `N`-`M` bimodules satisfy `A d ≤ √r d`, by Frobenius reciprocity and the
multiplicativity of the rank under induction. -/
theorem graphNorm_le_sqrt_of_isPrincipalGraph (Γ : PointedGraph V)
    (hΓ : IsPrincipalGraph N Γ) :
    Γ.graphNorm ≤ ENNReal.ofReal (Real.sqrt r) ∧
      (Finite V → Γ.graphNorm = ENNReal.ofReal (Real.sqrt r)) := by
  obtain ⟨-, X, ⟨hirr, hinj, hsurj, hadj⟩, -⟩ := hΓ
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hsq : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hXM : ∀ l : ℕ+, IsRankedSemisimple N le_top (traceRestrict N tr) (TensorPower N l) :=
    fun l => isRankedSemisimple_top hEN b bs hb hbs hr0 hbr (hX l.natPred)
  have hex : ∀ w, ∃ x : ℝ, 0 < x ∧
      (∀ T, X w = Sum.inl T →
        HasRightRank (A := ↥N) N le_rfl (traceRestrict N tr) T.2 (x : ℂ)) ∧
      ∀ S, X w = Sum.inr S →
        HasRightRank (A := ↥N) N le_top (traceRestrict N tr) S.2
          ((Real.sqrt r * x : ℝ) : ℂ) := by
    intro w
    have hw' := hirr w
    rcases hw : X w with T | S
    · rw [hw] at hw'
      obtain ⟨ρ, hρ, hrk⟩ := ((hX T.1.natPred).2.2 T.2 hw').2
      refine ⟨ρ, hρ, fun T' hT' => ?_, fun S hS => by cases hS⟩
      cases Sum.inl.inj hT'
      exact hrk
    · rw [hw] at hw'
      obtain ⟨σ, hσ, hrk⟩ := ((hXM S.1).2.2 S.2 hw').2
      refine ⟨σ / Real.sqrt r, div_pos hσ hsq, fun T hT => (by cases hT), fun S' hS' => ?_⟩
      cases Sum.inr.inj hS'
      rw [mul_div_cancel₀ _ hsq.ne']
      exact hrk
  choose d hd hdl hdr using hex
  have hrow : ∀ (v : V) (u : Finset V),
      ∑ w ∈ u, (Γ.adj v w : ℝ) * d w ≤ Real.sqrt r * d v ∧
        ((∀ w, w ∈ u) → ∑ w ∈ u, (Γ.adj v w : ℝ) * d w = Real.sqrt r * d v) := by
    intro v u
    simp_rw [hadj]
    have hdlv := hdl v
    have hdrv := hdr v
    rcases hv : X v with T | S
    · have h := sum_edges_inl_mul_le hEl hEr hEN b bs hb hbs hr hbr tr htr htrE hX X hirr hinj
        hsurj d hdr T (hdlv T hv) u
      have e1 : ∑ w ∈ u, ((Label.edges (Sum.inl T) (X w) : ℕ) : ℝ) * (Real.sqrt r * d w) =
          Real.sqrt r * ∑ w ∈ u, ((Label.edges (Sum.inl T) (X w) : ℕ) : ℝ) * d w := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
      have hrr : r * d v = Real.sqrt r * (Real.sqrt r * d v) := by
        rw [← mul_assoc, Real.mul_self_sqrt hr.le]
      rw [e1, hrr] at h
      exact ⟨le_of_mul_le_mul_left h.1 hsq, fun hall => mul_left_cancel₀ hsq.ne' (h.2 hall)⟩
    · exact sum_edges_inr_mul_le tr htr hX X hirr hinj hsurj d hdl S (hdrv S hv) u
  have hA : ∀ v w, (0 : ℝ) ≤ (Γ.adj v w : ℝ) := fun _ _ => Nat.cast_nonneg _
  refine ⟨FinsuppOpNorm.le_ofReal_of_pos (fun w v => (Γ.adj w v : ℝ)) Γ.graphNorm rfl hA
    (fun v w => by rw [Γ.adj_comm]) d hd (Real.sqrt_nonneg r) fun v u => (hrow v u).1,
    fun hfin => ?_⟩
  have := Fintype.ofFinite V
  have : Nonempty V := ⟨Γ.base⟩
  exact FinsuppOpNorm.eq_ofReal_of_pos_eigenvector (fun w v => (Γ.adj w v : ℝ)) Γ.graphNorm rfl
    hA (fun v w => by rw [Γ.adj_comm]) d hd fun v =>
      (hrow v Finset.univ).2 fun w => Finset.mem_univ w

end Graph

end TensorPowerSucc

end Subfactor
