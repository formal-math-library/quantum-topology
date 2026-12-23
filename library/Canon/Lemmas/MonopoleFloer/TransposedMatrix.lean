/-
The homology of a transposed matrix over a field.
-/
import Canon.Lemmas.MonopoleFloer.Complex.Cancel
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The homology of a transposed matrix

A matrix over a field whose generators have degrees, finitely many in each degree, and which moves
the degree by a bijection has the same homology as its transpose: both are the sums of their parts
of one degree, and these have the same dimension.

## Main results

* `MonopoleFloer.exists_matrixHomology_equiv_dfinsupp`: the homology is the sum of its parts of one
  degree, whose dimensions follow from the ranks of the blocks.
* `MonopoleFloer.nonempty_matrixHomology_transpose_equiv`: **the transpose**.
-/

open Finsupp Module LinearMap

noncomputable section

namespace MonopoleFloer

variable {F : Type*} [Field F]

/-- The homology at the middle of two composable maps, which need not be a complex: its dimension,
and the projection of the cycles, continued to the whole middle. -/
theorem exists_projection_homology {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module F A] [Module F B] [Module F C] [FiniteDimensional F B]
    (f : A →ₗ[F] B) (g : B →ₗ[F] C) :
    ∃ h : ℕ, h + finrank F (range g) + finrank F (range f) =
        finrank F B + finrank F (range (g ∘ₗ f)) ∧
      ∃ q : B →ₗ[F] (Fin h → F), (∀ w ∈ ker g, q w = 0 ↔ w ∈ range f) ∧
        ∀ c, ∃ w ∈ ker g, q w = c := by
  refine ⟨finrank F (ker g ⧸ (range f).submoduleOf (ker g)), ?_, ?_⟩
  · have h1 := Submodule.finrank_quotient_add_finrank ((range f).submoduleOf (ker g))
    have h2 := finrank_range_add_finrank_ker g
    have h3 := finrank_range_add_finrank_ker (g.domRestrict (range f))
    have h4 : finrank F ((range f).submoduleOf (ker g)) =
        finrank F (ker (g.domRestrict (range f))) := by
      rw [← Submodule.finrank_map_subtype_eq, ← Submodule.finrank_map_subtype_eq (range f),
        Submodule.submoduleOf, Submodule.map_comap_subtype, ker_domRestrict,
        Submodule.map_comap_subtype, inf_comm]
    rw [range_domRestrict, ← range_comp] at h3
    omega
  · obtain ⟨q, hq⟩ := ((finBasis F (ker g ⧸ (range f).submoduleOf (ker g))).equivFun.toLinearMap ∘ₗ
      Submodule.mkQ _).exists_extend
    have h w (hw : w ∈ ker g) := LinearMap.congr_fun hq ⟨w, hw⟩
    simp only [coe_comp, Function.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe] at h
    refine ⟨q, fun w hw => ?_, fun c => ?_⟩
    · rw [h w hw, LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rfl
    · obtain ⟨w, hw⟩ := Submodule.mkQ_surjective _ ((finBasis F _).equivFun.symm c)
      exact ⟨w, w.2, by rw [h w w.2, hw, LinearEquiv.apply_symm_apply]⟩

variable {G A : Type*} {deg : G → A}

/-- The chains are the direct sum of the chains of one degree. -/
theorem exists_equiv_dfinsupp (deg : G → A) [∀ n, Fintype {x // deg x = n}] :
    ∃ e : (G →₀ F) ≃ₗ[F] Π₀ n, ({x // deg x = n} → F), ∀ v n x, e v n x = v x := by
  classical
  refine ⟨(Finsupp.domLCongr (Equiv.sigmaFiberEquiv deg).symm).trans
    ((sigmaFinsuppLequivDFinsupp F).trans
      (DFinsupp.mapRange.linearEquiv fun n => Finsupp.linearEquivFunOnFinite F F _)), ?_⟩
  intro v n x
  simp [Finsupp.split_apply]

/-- The block of a matrix from the degree `m` to the degree `n`. -/
def degreeBlock (k : G → G → F) (deg : G → A) (m n : A) :
    Matrix {y // deg y = n} {x // deg x = m} F :=
  .of fun y x => k x y

/-- The image of a chain in a degree depends on its part in one degree. -/
theorem matrixEndomorphism_apply_eq_mulVec [∀ n, Fintype {x // deg x = n}] {σ : A → A}
    (hσ : Function.Injective σ) {k : G → G → F} (hk : ∀ x y, k x y ≠ 0 → deg y = σ (deg x))
    (v : G →₀ F) (m : A) (y : {y // deg y = σ m}) :
    matrixEndomorphism k v y = (degreeBlock k deg m (σ m)).mulVec (fun x => v x) y := by
  classical
  have hf (x : G) : (Function.support (k x)).Finite :=
    (Set.finite_coe_iff.1 (Finite.of_fintype {y // deg y = σ (deg x)})).subset fun y hy => hk x y hy
  induction v using Finsupp.induction_linear with
  | zero => simp [Matrix.mulVec, dotProduct]
  | add v w hv hw => simp [hv, hw, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  | single z c =>
    rw [← mul_one c, ← smul_eq_mul, ← smul_single, map_smul, Finsupp.smul_apply,
      matrixEndomorphism_single_apply (hf z)]
    simp only [Matrix.mulVec, dotProduct, degreeBlock, Matrix.of_apply, Finsupp.smul_apply]
    by_cases hz : deg z = m
    · rw [Finset.sum_eq_single ⟨z, hz⟩]
      · simp [mul_comm]
      · intro x _ hx
        rw [single_eq_of_ne fun h => hx (Subtype.ext h), smul_zero, mul_zero]
      · simp
    · rw [Finset.sum_eq_zero]
      · by_contra h
        exact hz (hσ (by rw [← hk z y (right_ne_zero_of_mul h), y.2]))
      · intro x _
        rw [single_eq_of_ne fun h : (x : G) = z => hz (h ▸ x.2), smul_zero, mul_zero]

/-- The homology is the direct sum of its parts of one degree, whose dimensions follow from the
ranks of the blocks. -/
theorem exists_matrixHomology_equiv_dfinsupp [∀ n, Fintype {x // deg x = n}] (σ : Equiv.Perm A)
    {k : G → G → F} (hk : ∀ x y, k x y ≠ 0 → deg y = σ (deg x)) :
    ∃ h : A → ℕ, (∀ n, h n + (degreeBlock k deg n (σ n)).rank +
        (degreeBlock k deg (σ.symm n) n).rank = Fintype.card {x // deg x = n} +
          (degreeBlock k deg n (σ n) * degreeBlock k deg (σ.symm n) n).rank) ∧
      Nonempty (matrixHomology k ≃ₗ[F] Π₀ n, (Fin (h n) → F)) := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_dfinsupp (F := F) deg
  choose h hh q hq hq' using fun n =>
    exists_projection_homology (degreeBlock k deg (σ.symm n) n).mulVecLin
      (degreeBlock k deg n (σ n)).mulVecLin
  refine ⟨h, fun n => ?_, ?_⟩
  · rw [← finrank_fintype_fun_eq_card F, Matrix.rank, Matrix.rank, Matrix.rank,
      Matrix.mulVecLin_mul]
    exact hh n
  have hD v m n (h : σ m = n) :
      e (matrixEndomorphism k v) n = (degreeBlock k deg m n).mulVecLin (e v m) := by
    subst h
    ext y
    rw [he, matrixEndomorphism_apply_eq_mulVec σ.injective hk, Matrix.mulVecLin_apply,
      funext (he v m)]
  have hs m n w (h : σ m = n) : matrixEndomorphism k (e.symm (DFinsupp.single m w)) =
      e.symm (DFinsupp.single n ((degreeBlock k deg m n).mulVecLin w)) := by
    subst h
    refine e.eq_symm_apply.2 (DFinsupp.ext fun l => ?_)
    obtain ⟨l, rfl⟩ := σ.surjective l
    rw [hD _ l _ rfl, e.apply_symm_apply]
    by_cases h : l = m
    · subst h
      rw [DFinsupp.single_eq_same, DFinsupp.single_eq_same]
    · rw [DFinsupp.single_eq_of_ne h, DFinsupp.single_eq_of_ne (σ.injective.ne h), map_zero]
  have hc v (hv : v ∈ ker (matrixEndomorphism k)) n :
      e v n ∈ ker (degreeBlock k deg n (σ n)).mulVecLin := by
    rw [mem_ker, ← hD v n _ rfl, mem_ker.1 hv, map_zero, DFinsupp.zero_apply]
  let Φ := (DFinsupp.mapRange.linearMap q ∘ₗ e.toLinearMap).domRestrict (ker (matrixEndomorphism k))
  have hΦ v n : Φ v n = q n (e v n) := rfl
  have h1 : ker Φ = (range (matrixEndomorphism k)).submoduleOf (ker (matrixEndomorphism k)) := by
    ext v
    rw [mem_ker, DFinsupp.ext_iff, Submodule.submoduleOf, Submodule.mem_comap]
    simp only [hΦ, DFinsupp.zero_apply, hq _ _ (hc v v.2 _)]
    constructor
    · intro hv
      rw [← e.symm_apply_apply (Submodule.subtype _ v), ← DFinsupp.sum_single (f := e _),
        map_dfinsuppSum]
      refine Submodule.dfinsuppSum_mem _ _ _ fun n _ => ?_
      obtain ⟨w, hw⟩ := hv n
      exact ⟨_, (hs _ n w (σ.apply_symm_apply n)).trans (by rw [hw]; rfl)⟩
    · rintro ⟨w, hw⟩ n
      exact ⟨e w (σ.symm n), by rw [← hD w _ n (σ.apply_symm_apply n), hw]; rfl⟩
  have h2 : Function.Surjective Φ := by
    rw [← range_eq_top, ← top_le_iff, ← DFinsupp.iSup_range_lsingle, iSup_le_iff]
    rintro n _ ⟨c, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hq' n c
    refine ⟨⟨e.symm (DFinsupp.single n w), ?_⟩, ?_⟩
    · rw [mem_ker, hs n _ w rfl, mem_ker.1 hw, DFinsupp.single_zero, map_zero]
    · change DFinsupp.mapRange.linearMap q (e (e.symm _)) = _
      rw [e.apply_symm_apply]
      exact DFinsupp.mapRange_single (hf := fun i => map_zero (q i))
  exact ⟨(Submodule.quotEquivOfEq _ _ h1.symm).trans (Φ.quotKerEquivOfSurjective h2)⟩

/-- **The transpose of a matrix has the same homology**, if finitely many generators have a given
degree and the matrix moves the degree by a bijection. -/
theorem nonempty_matrixHomology_transpose_equiv (hf : ∀ n, {x | deg x = n}.Finite)
    (σ : Equiv.Perm A) {k : G → G → F} (hk : ∀ x y, k x y ≠ 0 → deg y = σ (deg x)) :
    Nonempty (matrixHomology (fun x y => k y x) ≃ₗ[F] matrixHomology k) := by
  have (n : A) : Fintype {x // deg x = n} := (hf n).fintype
  obtain ⟨h, hh, ⟨a⟩⟩ := exists_matrixHomology_equiv_dfinsupp σ hk
  obtain ⟨h', hh', ⟨b⟩⟩ := exists_matrixHomology_equiv_dfinsupp (deg := deg)
    (k := fun x y => k y x) σ.symm
    fun x y h => by rw [hk y x h, σ.symm_apply_apply]
  have ht m n : degreeBlock (fun x y => k y x) deg m n = (degreeBlock k deg n m).transpose := rfl
  have : h' = h := funext fun n => by
    have h1 := hh' n
    rw [ht, ht, σ.symm_symm, ← Matrix.transpose_mul, Matrix.rank_transpose, Matrix.rank_transpose,
      Matrix.rank_transpose] at h1
    have h2 := hh n
    omega
  subst this
  exact ⟨b.trans a.symm⟩

end MonopoleFloer
