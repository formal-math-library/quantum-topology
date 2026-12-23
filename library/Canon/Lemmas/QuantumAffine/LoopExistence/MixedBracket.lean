import Canon.Lemmas.QuantumAffine.AdjointAction
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Brackets of the two adjoint modules of degree one

In an algebra with the relations of the Chevalley generators let `Z` be killed by the lowering
adjoint operators and `B` by those of the mirrored generators.  If `Z * B - B * Z` lies in a
subalgebra containing the generators, then so does the commutator of any two vectors raised from
`Z` and from `B`.

## Main statements

* `QuantumAffine.ChevalleyTriples.lie_foldr_mem`.
-/

open Module QuantumGroup

namespace QuantumAffine.ChevalleyTriples

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {v : I → ℂˣ} {A : Type*}
  [Ring A] [Algebra ℂ A] {k : I → Aˣ} {e f : I → A} (H : ChevalleyTriples C v k e f)
include H

/-- Raising from a weight vector gives weight vectors. -/
theorem exists_foldr_mem_adWeight {μ : I → ℤ} {Z : A} (hZ : Z ∈ adWeight C v k μ) :
    ∀ w : List I, ∃ ν, w.foldr (fun i => adRaise (e i) (k i)) Z ∈ adWeight C v k ν
  | [] => ⟨μ, hZ⟩
  | i :: w => by
    obtain ⟨ν, hν⟩ := exists_foldr_mem_adWeight hZ w
    exact ⟨_, H.adRaise_mem i hν⟩

variable [FiniteDimensional ℂ A] (hC : C.IsFiniteType) (hv : ∀ i, ¬ IsOfFinOrder (v i))
include hC hv

/-- The vectors raised from a lowest vector span a space stable under lowering. -/
theorem adLower_foldr_mem {μ : I → ℤ} {Z : A} (hZ : Z ∈ adWeight C v k μ)
    (hlow : ∀ i, adLower (f i) (k i) Z = 0) (i : I) : ∀ w : List I,
      adLower (f i) (k i) (w.foldr (fun i => adRaise (e i) (k i)) Z) ∈
        Submodule.span ℂ (Set.range fun w : List I => w.foldr (fun i => adRaise (e i) (k i)) Z)
  | [] => by simp [hlow]
  | l :: w => by
    set a := w.foldr (fun i => adRaise (e i) (k i)) Z
    set S := Submodule.span ℂ
      (Set.range fun w : List I => w.foldr (fun i => adRaise (e i) (k i)) Z)
    have hup : ∀ y ∈ S, adRaise (e l) (k l) y ∈ S := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem _ hy =>
        obtain ⟨w', rfl⟩ := hy
        exact Submodule.subset_span ⟨l :: w', rfl⟩
      | zero => simp
      | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c _ _ hx => rw [map_smul]; exact S.smul_mem c hx
    have hmain := hup _ (adLower_foldr_mem hZ hlow i w)
    rw [List.foldr_cons]
    rcases eq_or_ne i l with rfl | hil
    · obtain ⟨ν, hν⟩ := H.exists_foldr_mem_adWeight hZ w
      rw [show adLower (f i) (k i) (adRaise (e i) (k i) a) =
        adRaise (e i) (k i) (adLower (f i) (k i) a) - qInt (v i) (corootHom C i ν) • a by
          rw [← (H.string_adjoint hC hv i).comm ν a hν, sub_sub_cancel]]
      exact sub_mem hmain (S.smul_mem _ (Submodule.subset_span ⟨w, rfl⟩))
    · have h := H.adRaise_adLower l i a
      rw [H.comm l i, if_neg (Ne.symm hil), ← neg_sub (e l * f i), H.comm l i,
        if_neg (Ne.symm hil)] at h
      simp only [zero_mul, neg_zero, mul_zero, add_zero, sub_eq_zero] at h
      exact h ▸ hmain

/-- **The commutator of a vector raised from `Z` and one raised from `B`.** -/
theorem lie_foldr_mem {R : Subalgebra ℂ A} (he : ∀ i, e i ∈ R) (hf : ∀ i, f i ∈ R)
    (hk : ∀ i, (k i : A) ∈ R) (hk' : ∀ i, ((k i)⁻¹ : Aˣ).val ∈ R) {μ ν : I → ℤ} {Z B : A}
    (hZ : Z ∈ adWeight C v k μ) (hB : B ∈ adWeight C v k ν)
    (hlow : ∀ i, adLower (f i) (k i) Z = 0) (hhigh : ∀ i, adLower (e i) (k i)⁻¹ B = 0)
    (hg : ⁅Z, B⁆ ∈ R) (w w' : List I) :
    ⁅w.foldr (fun i => adRaise (e i) (k i)) Z,
      w'.foldr (fun i => adRaise (f i) (k i)⁻¹) B⁆ ∈ R := by
  induction w' generalizing w with
  | nil =>
    induction w with
    | nil => exact hg
    | cons i w ih =>
      simp only [List.foldr_nil, List.foldr_cons] at ih ⊢
      set a := w.foldr (fun i => adRaise (e i) (k i)) Z
      set u := v i ^ C.toWeight ν i with hu
      have hkB : (k i : A) * B = (u : ℂ) • (B * k i) := mem_adWeight.1 hB i
      have hk'B := inv_mul_smul hkB
      have heB : e i * B = (u : ℂ) • (B * e i) := by
        have h := hhigh i
        rwa [adLower_apply, inv_inv, hkB, smul_mul_assoc, mul_assoc, Units.mul_inv_cancel_left,
          sub_eq_zero] at h
      have key : ⁅adRaise (e i) (k i) a, B⁆ =
          (((u⁻¹ : ℂˣ) : ℂ) • (e i * ⁅a, B⁆) - ⁅a, B⁆ * e i) * ((k i)⁻¹ : Aˣ) := by
        have h1 : a * e i * B = (u : ℂ) • ((B * a + ⁅a, B⁆) * e i) := by
          rw [mul_assoc, heB, mul_smul_comm, ← mul_assoc, Ring.lie_def, add_sub_cancel]
        have h2 : e i * a * B = (u : ℂ) • (B * e i * a) + e i * ⁅a, B⁆ := by
          rw [← smul_mul_assoc, ← heB, Ring.lie_def]; noncomm_ring
        rw [Ring.lie_def (adRaise (e i) (k i) a), adRaise_apply, mul_assoc _ _ B, hk'B,
          mul_smul_comm, ← mul_assoc, sub_mul (e i * a) (a * e i), h1, h2]
        have h0 : ((u⁻¹ : ℂˣ) : ℂ) * (u : ℂ) = 1 := by rw [← Units.val_mul]; simp
        simp only [smul_sub, smul_add, smul_smul, h0, one_smul, sub_mul, add_mul, mul_sub,
          smul_mul_assoc, mul_assoc]
        abel
      rw [key]
      exact mul_mem (sub_mem (R.smul_mem (mul_mem (he i) ih) _) (mul_mem ih (he i))) (hk' i)
  | cons i w' ih =>
    rw [List.foldr_cons]
    set a := w.foldr (fun i => adRaise (e i) (k i)) Z
    set b := w'.foldr (fun i => adRaise (f i) (k i)⁻¹) B
    obtain ⟨ρ, hρ⟩ := H.exists_foldr_mem_adWeight hZ w
    set u := v i ^ C.toWeight ρ i with hu
    have hka : (k i : A) * a = (u : ℂ) • (a * k i) := mem_adWeight.1 hρ i
    have hfa : f i * a = ((u⁻¹ : ℂˣ) : ℂ) • (a * f i) + adLower (f i) (k i) a := by
      rw [adLower_apply, inv_mul_smul hka, smul_mul_assoc, mul_assoc, Units.inv_mul_cancel_left,
        add_sub_cancel]
    have hag : ⁅adLower (f i) (k i) a, b⁆ ∈ R := by
      refine Submodule.span_induction (p := fun y _ => ⁅y, b⁆ ∈ R) ?_ (by simp)
        (fun _ _ _ _ h1 h2 => by rw [add_lie]; exact add_mem h1 h2)
        (fun c _ _ h1 => by rw [smul_lie]; exact R.smul_mem h1 c)
        (H.adLower_foldr_mem hC hv hZ hlow i w)
      rintro _ ⟨w'', rfl⟩
      exact ih w''
    have h0 : (u : ℂ) * ((u⁻¹ : ℂˣ) : ℂ) = 1 := by rw [← Units.val_mul]; simp
    have key : ⁅a, adRaise (f i) (k i)⁻¹ b⁆ = ((u : ℂ) • (f i * ⁅a, b⁆) - ⁅a, b⁆ * f i -
        (u : ℂ) • ⁅adLower (f i) (k i) a, b⁆) * (k i : A) := by
      rw [Ring.lie_def, adRaise_apply, inv_inv, mul_assoc _ (k i : A) a, hka, mul_smul_comm,
        ← mul_assoc, ← mul_assoc, ← smul_mul_assoc, ← sub_mul]
      congr 1
      have e1 := congrArg (· * b) hfa
      have e2 := congrArg (b * ·) hfa
      simp only [add_mul, smul_mul_assoc, mul_add, mul_smul_comm, ← mul_assoc] at e1 e2
      simp only [Ring.lie_def, mul_sub, sub_mul, ← mul_assoc, e1, e2, smul_sub, smul_add,
        smul_smul, h0, one_smul]
      abel
    rw [key]
    exact mul_mem (sub_mem (sub_mem (R.smul_mem (mul_mem (hf i) (ih w)) _)
      (mul_mem (ih w) (hf i))) (R.smul_mem hag _)) (hk i)

end QuantumAffine.ChevalleyTriples
