/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Markov.RankMap
import Canon.OblomkovRozansky.Closure
import Canon.OblomkovRozansky.FreeHilbertBundle
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# The exterior powers along the first coordinate

The forms on `ℂⁿ⁺¹` that kill the first basis vector are those on `ℂⁿ`, and the Borel subgroup
keeps them.  So an exterior power of the dual tautological bundle of rank `n + 1` is an extension:
of the power one lower of rank `n`, times the character of the first coordinate, by the same power
of rank `n`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.exteriorSplit`: the two pieces.
* `OblomkovRozansky.Markov.cornerCharacter`: the character.

## Main results

* `OblomkovRozansky.Markov.exteriorSplit_rep`: the action on the two pieces.
* `OblomkovRozansky.Markov.exteriorSplit_rep_strongIncl`: that of the torus is diagonal.
* `OblomkovRozansky.Markov.exteriorSplitZero_rep`: the power `0`.
-/

noncomputable section

open Matrix MatrixFactorization exteriorPower

namespace OblomkovRozansky.Markov

open FreeTriple (matrixPart)

variable {n k : ℕ}

/-- The forms on `ℂⁿ`. -/
abbrev RowForms (n : ℕ) : Type :=
  Module.Dual ℂ (Fin n → ℂ)

variable (n) in
/-- The forms of rank `n` as those of rank `n + 1` that kill the first basis vector. -/
def dropDual : RowForms n →ₗ[ℂ] RowForms (n + 1) :=
  (LinearMap.funLeft ℂ ℂ (Fin.succ : Fin n → Fin (n + 1))).dualMap

variable (n) in
/-- The first coordinate. -/
def cornerForm : RowForms (n + 1) :=
  LinearMap.proj 0

variable (n) in
/-- Vectors of rank `n` behind a zero. -/
def consZero : (Fin n → ℂ) →ₗ[ℂ] Fin (n + 1) → ℂ :=
  LinearMap.pi (Fin.cons 0 fun i => LinearMap.proj i)

theorem consZero_apply (w : Fin n → ℂ) : consZero n w = Fin.cons 0 w :=
  funext fun i => by cases i using Fin.cases <;> simp [consZero]

/-- A form is a multiple of the first coordinate and a form that kills the first basis vector. -/
theorem eq_smul_cornerForm_add (φ : RowForms (n + 1)) :
    φ = φ (Pi.single 0 1) • cornerForm n + dropDual n ((consZero n).dualMap φ) := by
  refine LinearMap.ext fun v => ?_
  have h : v = v 0 • (Pi.single 0 1 : Fin (n + 1) → ℂ) + Fin.cons 0 (v ∘ Fin.succ) :=
    funext fun i => by cases i using Fin.cases <;> simp
  show φ v = φ (Pi.single 0 1) * v 0 + φ (consZero n (v ∘ Fin.succ))
  conv_lhs => rw [h, map_add, map_smul, smul_eq_mul, mul_comm]
  rw [consZero_apply]

/-- A form put in front. -/
def frontForm {m : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W] (ι : W →ₗ[ℂ] RowForms m) (k : ℕ) :
    RowForms m →ₗ[ℂ] ⋀[ℂ]^k W →ₗ[ℂ] ⋀[ℂ]^(k + 1) (RowForms m) where
  toFun φ := alternatingMapLinearEquiv (((ιMulti ℂ (k + 1)).curryLeft φ).compLinearMap ι)
  map_add' φ ψ := exteriorPower.linearMap_ext (AlternatingMap.ext fun v => by simp)
  map_smul' c φ := exteriorPower.linearMap_ext (AlternatingMap.ext fun v => by simp)

theorem frontForm_ιMulti {m : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W] (ι : W →ₗ[ℂ] RowForms m)
    (φ : RowForms m) (v : Fin k → W) :
    frontForm ι k φ (ιMulti ℂ k v) = ιMulti ℂ (k + 1) (Matrix.vecCons φ (ι ∘ v)) := by
  simp [frontForm, AlternatingMap.curryLeft_apply_apply, Function.comp_def]

variable (n k) in
/-- The two pieces, without and with the first coordinate. -/
def exteriorJoin : (⋀[ℂ]^(k + 1) (RowForms n)) × (⋀[ℂ]^k (RowForms n)) →ₗ[ℂ] ⋀[ℂ]^(k + 1) (RowForms (n + 1)) :=
  LinearMap.coprod (exteriorPower.map (k + 1) (dropDual n))
    (frontForm (dropDual n) k (cornerForm n))

theorem exteriorJoin_surjective : Function.Surjective (exteriorJoin n k) := by
  let b : Fin (n + 1) → RowForms (n + 1) :=
    Fin.cons (cornerForm n) fun i => dropDual n (LinearMap.proj i)
  have hb : Submodule.span ℂ (Set.range b) = ⊤ := by
    refine eq_top_iff.2 fun φ _ => ?_
    have h : φ = ∑ i, φ (Pi.single i 1) • b i := by
      refine LinearMap.ext fun v => ?_
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      congr 1
      cases i using Fin.cases <;> simp [b, cornerForm, dropDual]
    rw [h]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [← LinearMap.range_eq_top, eq_top_iff, ← ιMulti_family_span_of_span ℂ hb,
    Submodule.span_le]
  rintro x ⟨s, rfl⟩
  set e := Set.powersetCard.ofFinEmbEquiv.symm s
  have hmap : ∀ {l : ℕ} (f : Fin l → Fin (n + 1)) (_ : ∀ j, f j ≠ 0),
      ∃ g : Fin l → RowForms n, b ∘ f = dropDual n ∘ g := fun f hf => by
    choose i hi using fun j => Fin.exists_succ_eq.2 (hf j)
    exact ⟨fun j => LinearMap.proj (i j), funext fun j => by simp [b, ← hi j]⟩
  by_cases h0 : e 0 = 0
  · obtain ⟨g, hg⟩ := hmap (fun j => e j.succ) fun j h =>
      (Fin.succ_ne_zero j) (e.injective (h.trans h0.symm))
    refine ⟨(0, ιMulti ℂ k g), ?_⟩
    rw [exteriorJoin, LinearMap.coprod_apply, map_zero, zero_add, frontForm_ιMulti,
      ιMulti_family]
    refine congrArg (ιMulti ℂ (k + 1)) (funext fun j => ?_)
    cases j using Fin.cases with
    | zero => simp [b, show Set.powersetCard.ofFinEmbEquiv.symm s 0 = 0 from h0]
    | succ j => simpa using (congrFun hg j).symm
  · obtain ⟨g, hg⟩ := hmap (fun j => e j) fun j h => h0
      (le_antisymm ((e.monotone (Fin.zero_le j)).trans h.le) (Fin.zero_le _))
    refine ⟨(ιMulti ℂ (k + 1) g, 0), ?_⟩
    rw [exteriorJoin, LinearMap.coprod_apply, map_zero, add_zero, map_apply_ιMulti, ← hg]
    rfl

variable (n k) in
/-- **The two pieces.** -/
def exteriorSplit : ((⋀[ℂ]^(k + 1) (RowForms n)) × (⋀[ℂ]^k (RowForms n))) ≃ₗ[ℂ] ⋀[ℂ]^(k + 1) (RowForms (n + 1)) :=
  LinearEquiv.ofBijective (exteriorJoin n k) <| by
    have h : Module.finrank ℂ ((⋀[ℂ]^(k + 1) (RowForms n)) × (⋀[ℂ]^k (RowForms n))) =
        Module.finrank ℂ (⋀[ℂ]^(k + 1) (RowForms (n + 1))) := by
      rw [Module.finrank_prod, exteriorPower.finrank_eq, exteriorPower.finrank_eq,
        exteriorPower.finrank_eq, Subspace.dual_finrank_eq, Subspace.dual_finrank_eq,
        Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin,
        Nat.choose_succ_succ, add_comm]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).2 exteriorJoin_surjective,
      exteriorJoin_surjective⟩

theorem exteriorSplit_apply (u : ⋀[ℂ]^(k + 1) (RowForms n)) (w : ⋀[ℂ]^k (RowForms n)) :
    exteriorSplit n k (u, w) =
      exteriorPower.map (k + 1) (dropDual n) u + frontForm (dropDual n) k (cornerForm n) w :=
  rfl

variable (n) in
/-- The power `0` of both ranks. -/
def exteriorSplitZero : ⋀[ℂ]^0 (RowForms n) ≃ₗ[ℂ] ⋀[ℂ]^0 (RowForms (n + 1)) :=
  zeroEquiv ℂ (RowForms n) ≪≫ₗ (zeroEquiv ℂ (RowForms (n + 1))).symm

theorem exteriorSplitZero_apply (w : ⋀[ℂ]^0 (RowForms n)) :
    exteriorSplitZero n w = exteriorPower.map 0 (dropDual n) w :=
  (zeroEquiv ℂ (RowForms (n + 1))).injective (by
    rw [exteriorSplitZero, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    exact (LinearMap.congr_fun (zeroEquiv_naturality (dropDual n)) w).symm)

variable (n) in
/-- The character of the group on the first coordinate of the dual. -/
def cornerCharacter : EquivGroup Unit (n + 1) 1 →* ℂˣ where
  toFun h := (h.2.2.1 * borelEntry 0 (h.2.1 0))⁻¹
  map_one' := by simp
  map_mul' g h := by
    simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, map_mul, mul_inv]
    ac_rfl

theorem cornerCharacter_strongIncl (s : StrongGroup Unit (n + 1) 1) :
    cornerCharacter n (strongIncl Unit (n + 1) 1 s) = (s.2.2.1 * s.2.1 0 0)⁻¹ := by
  show (_ * borelEntry 0 (borelDiag (s.2.1 0)))⁻¹ = _
  rw [show borelEntry 0 (borelDiag (s.2.1 0)) = s.2.1 0 0 from
    Units.ext (Matrix.diagonal_apply_eq _ _)]
  rfl

/-- Forgetting the first coordinate carries the action to that of rank `n`. -/
theorem funLeft_tautologicalRep (h : EquivGroup Unit (n + 1) 1) :
    LinearMap.funLeft ℂ ℂ (Fin.succ : Fin n → Fin (n + 1)) ∘ₗ tautologicalRep (n + 1) h =
      tautologicalRep n (dropHom Unit n 1 h) ∘ₗ LinearMap.funLeft ℂ ℂ Fin.succ := by
  refine LinearMap.ext fun v => funext fun i => ?_
  have h0 : ((h.2.1 0 : borelSubgroup (n + 1)) : GL (Fin (n + 1)) ℂ).val i.succ 0 = 0 :=
    (h.2.1 0).2 (Fin.succ_pos i)
  simp [tautologicalRep, matrixPart, dropHom, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    borelDropFirst_apply, h0, LinearMap.funLeft]

theorem dual_dropDual (h : EquivGroup Unit (n + 1) 1) :
    (tautologicalRep (n + 1)).dual h ∘ₗ dropDual n =
      dropDual n ∘ₗ (tautologicalRep n).dual (dropHom Unit n 1 h) := by
  refine LinearMap.ext fun φ => LinearMap.ext fun v => ?_
  have := LinearMap.congr_fun (funLeft_tautologicalRep h⁻¹) v
  simp only [LinearMap.comp_apply, Representation.dual_apply, Module.Dual.transpose_apply,
    dropDual, LinearMap.dualMap_apply, map_inv] at this ⊢
  rw [this]

/-- The forms that kill the first basis vector are kept. -/
theorem exteriorDualRep_dropDual (h : EquivGroup Unit (n + 1) 1) (u : ⋀[ℂ]^k (RowForms n)) :
    exteriorDualRep (n + 1) k h (exteriorPower.map k (dropDual n) u) =
      exteriorPower.map k (dropDual n) (exteriorDualRep n k (dropHom Unit n 1 h) u) := by
  show exteriorPower.map k _ (exteriorPower.map k _ u) = exteriorPower.map k _ (exteriorPower.map k _ u)
  rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, dual_dropDual, exteriorPower.map_comp,
    LinearMap.comp_apply]

/-- The part of the moved first coordinate that kills the first basis vector. -/
def cornerShift (h : EquivGroup Unit (n + 1) 1) : RowForms n :=
  (consZero n).dualMap ((tautologicalRep (n + 1)).dual h (cornerForm n))

theorem dual_cornerForm (h : EquivGroup Unit (n + 1) 1) :
    (tautologicalRep (n + 1)).dual h (cornerForm n) =
      ((cornerCharacter n h : ℂˣ) : ℂ) • cornerForm n + dropDual n (cornerShift h) := by
  refine (eq_smul_cornerForm_add _).trans (congrArg (· • cornerForm n + _) ?_)
  rw [show (cornerCharacter n h : ℂˣ) = ((h⁻¹).2.2.1 * borelEntry 0 ((h⁻¹).2.1 0)) by
    show (_ * _)⁻¹ = _
    simp [mul_comm]]
  simp [Representation.dual_apply, Module.Dual.transpose_apply, cornerForm, tautologicalRep,
    matrixPart, borelEntry, Matrix.mulVec_single]

theorem frontForm_map (f : RowForms (n + 1) →ₗ[ℂ] RowForms (n + 1)) (g : RowForms n →ₗ[ℂ] RowForms n)
    (hfg : f ∘ₗ dropDual n = dropDual n ∘ₗ g) (φ : RowForms (n + 1)) (w : ⋀[ℂ]^k (RowForms n)) :
    exteriorPower.map (k + 1) f (frontForm (dropDual n) k φ w) =
      frontForm (dropDual n) k (f φ) (exteriorPower.map k g w) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (frontForm (dropDual n) k (f φ))]
  refine LinearMap.congr_fun (exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)) w
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, map_apply_ιMulti,
    frontForm_ιMulti]
  refine congrArg (ιMulti ℂ (k + 1)) (funext fun j => ?_)
  cases j using Fin.cases with
  | zero => simp
  | succ j => simpa using LinearMap.congr_fun hfg (v j)

theorem frontForm_dropDual (ψ : RowForms n) (w : ⋀[ℂ]^k (RowForms n)) :
    frontForm (dropDual n) k (dropDual n ψ) w =
      exteriorPower.map (k + 1) (dropDual n) (frontForm LinearMap.id k ψ w) := by
  rw [← LinearMap.comp_apply (exteriorPower.map (k + 1) (dropDual n))]
  refine LinearMap.congr_fun (exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)) w
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, map_apply_ιMulti,
    frontForm_ιMulti]
  refine congrArg (ιMulti ℂ (k + 1)) (funext fun j => ?_)
  cases j using Fin.cases <;> simp

/-- **The action on the two pieces**: the one without the first coordinate is kept, the other
moves into it. -/
theorem exteriorSplit_rep (h : EquivGroup Unit (n + 1) 1) (u : ⋀[ℂ]^(k + 1) (RowForms n))
    (w : ⋀[ℂ]^k (RowForms n)) :
    exteriorDualRep (n + 1) (k + 1) h (exteriorSplit n k (u, w)) = exteriorSplit n k
      (exteriorDualRep n (k + 1) (dropHom Unit n 1 h) u +
          frontForm LinearMap.id k (cornerShift h) (exteriorDualRep n k (dropHom Unit n 1 h) w),
        ((cornerCharacter n h : ℂˣ) : ℂ) • exteriorDualRep n k (dropHom Unit n 1 h) w) := by
  have hw : exteriorDualRep (n + 1) (k + 1) h (frontForm (dropDual n) k (cornerForm n) w) =
      ((cornerCharacter n h : ℂˣ) : ℂ) •
          frontForm (dropDual n) k (cornerForm n) (exteriorDualRep n k (dropHom Unit n 1 h) w) +
        exteriorPower.map (k + 1) (dropDual n)
          (frontForm LinearMap.id k (cornerShift h)
            (exteriorDualRep n k (dropHom Unit n 1 h) w)) := by
    refine (frontForm_map _ _ (dual_dropDual h) (cornerForm n) w).trans ?_
    rw [dual_cornerForm h, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      ← frontForm_dropDual]
    rfl
  rw [exteriorSplit_apply, exteriorSplit_apply, map_add, exteriorDualRep_dropDual, hw, map_add,
    map_smul]
  abel

theorem cornerShift_strongIncl (s : StrongGroup Unit (n + 1) 1) :
    cornerShift (strongIncl Unit (n + 1) 1 s) = 0 := by
  refine LinearMap.ext fun v => ?_
  rw [cornerShift, LinearMap.dualMap_apply, Representation.dual_apply,
    Module.Dual.transpose_apply, LinearMap.comp_apply, ← map_inv]
  simp [cornerForm, tautologicalRep, matrixPart, strongIncl, borelDiag, consZero_apply,
    Matrix.mulVec_diagonal]

/-- **The torus keeps both pieces.** -/
theorem exteriorSplit_rep_strongIncl (s : StrongGroup Unit (n + 1) 1)
    (u : ⋀[ℂ]^(k + 1) (RowForms n)) (w : ⋀[ℂ]^k (RowForms n)) :
    exteriorDualRep (n + 1) (k + 1) (strongIncl Unit (n + 1) 1 s) (exteriorSplit n k (u, w)) =
      exteriorSplit n k
        (exteriorDualRep n (k + 1) (dropHom Unit n 1 (strongIncl Unit (n + 1) 1 s)) u,
          (((s.2.2.1 * s.2.1 0 0)⁻¹ : ℂˣ) : ℂ) •
            exteriorDualRep n k (dropHom Unit n 1 (strongIncl Unit (n + 1) 1 s)) w) := by
  rw [exteriorSplit_rep, cornerShift_strongIncl, map_zero, LinearMap.zero_apply, add_zero,
    cornerCharacter_strongIncl]

/-- The power `0` intertwines the actions. -/
theorem exteriorSplitZero_rep (h : EquivGroup Unit (n + 1) 1) (w : ⋀[ℂ]^0 (RowForms n)) :
    exteriorDualRep (n + 1) 0 h (exteriorSplitZero n w) =
      exteriorSplitZero n (exteriorDualRep n 0 (dropHom Unit n 1 h) w) := by
  rw [exteriorSplitZero_apply, exteriorSplitZero_apply, exteriorDualRep_dropDual]

end OblomkovRozansky.Markov

end
