import Canon.Lemmas.Soergel.HochschildOperators
import Canon.Lemmas.Soergel.PolynomialExtension
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The y-ified Hochschild complex and its operators

The differential `d + ∑ i, y [i] ξ i` on `k[y_c] ⊗ HH`, one variable `y_c` for every cycle `c`,
squares to zero; the tautological operators, corrected along every cycle, commute with it; and modulo
the base variable the corrected operators commute with the differential.
-/

open TensorProduct

noncomputable section

namespace Soergel

/-- A sum against differences along a permutation that preserves the weights vanishes. -/
theorem sum_mul_sub_comp_eq_zero {ι A : Type*} [Fintype ι] [Ring A] (σ : Equiv.Perm ι)
    (a x : ι → A) (ha : ∀ i, a (σ i) = a i) : ∑ i, a i * (x i - x (σ i)) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← Equiv.sum_comp σ (fun i => a i * x i), sub_eq_zero]
  simp only [ha]

theorem natCast_mul_pow_aux {A : Type*} [Ring A] (x s : A) {l : ℕ} (hl : 2 ≤ l) :
    x * ((l : A) * x ^ (l - 2) * s) = (l : A) * x ^ (l - 1) * s := by
  rw [← mul_assoc, ← mul_assoc, ← (Nat.cast_commute l x).eq, mul_assoc (l : A), ← pow_succ',
    show l - 2 + 1 = l - 1 by omega]

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
  {N : ℕ∞} (T : TwistedAction M σ N)

/-- The differential `d + ∑ i, y [i] ξ i` of the y-ified Hochschild complex. -/
def yifiedD : Module.End k (MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid σ)) k ⊗[k]
    M.HochschildTotal Finset.univ) :=
  extensionDifferential (fun i => Quotient.mk _ i) (M.hochschildDifferential Finset.univ)
    (T.hochschildXi Finset.univ)

theorem yifiedD_mul_self : T.yifiedD * T.yifiedD = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [yifiedD, extensionDifferential, Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty,
      add_zero, ← map_mul, BimoduleComplex.hochschildDifferential, ← map_mul]
    rw [show (⟨M.d, d_mem_biCentralizer M⟩ * ⟨M.d, d_mem_biCentralizer M⟩ : M.biCentralizer) = 0
      from Subtype.ext M.d_comp_d, map_zero, map_zero]
  have h := T.isTwistedAction_hochschild Finset.univ (r := ⟨0, hn⟩) (Finset.erase_subset _ _)
  rw [yifiedD, extensionDifferential_mul_self h]
  simp only [map_sub]
  exact sum_mul_sub_comp_eq_zero σ (fun i => coeffMulX _ (Quotient.mk _ i))
    (fun i => scalarEnd _ (hochschildX M Finset.univ i)) fun i => congrArg (coeffMulX _)
    (Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl σ i)))

/-- The tautological operator `k x_r ^ (k - 1) ∂/∂y + u k` on the y-ified Hochschild complex, with
`u k` corrected for the cycle through the base point `r`. -/
def yifiedClass (r : Fin n) (l : ℕ) :
    Module.End k (MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid σ)) k ⊗[k]
      M.HochschildTotal Finset.univ) :=
  coeffDeriv _ (Quotient.mk _ r) *
      scalarEnd _ ((l : Module.End k (M.HochschildTotal Finset.univ)) *
        hochschildX M Finset.univ r ^ (l - 1)) +
    scalarEnd _ (T.hochschildClass Finset.univ r l)

theorem commute_yifiedClass_yifiedD (T : TwistedAction M σ) {r : Fin n} (hσ : ∀ i, σ.SameCycle r i)
    (l : ℕ) :
    Commute (T.yifiedClass r l) T.yifiedD := by
  classical
  have hS : Finset.univ.erase r ⊆ Finset.univ := Finset.erase_subset _ _
  have h := T.isTwistedAction_hochschild Finset.univ hS
  set g : Fin n → Module.End k (M.HochschildTotal Finset.univ) := fun i =>
    if i = r then (l : Module.End k (M.HochschildTotal Finset.univ)) *
      hochschildX M Finset.univ r ^ (l - 1) else 0 with hg
  have he : T.yifiedClass r l =
      extensionClass (fun i => Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i) g
        (T.hochschildClass Finset.univ r l) := by
    rw [yifiedClass, extensionClass, Finset.sum_eq_single r]
    · simp [hg]
    · intro i _ hi
      simp [hg, hi]
    · exact fun h => absurd (Finset.mem_univ r) h
  have hgc : ∀ (i : Fin n) (f : Module.End k (M.HochschildTotal Finset.univ)),
      Commute (hochschildX M Finset.univ r) f → Commute (g i) f := by
    intro i f hf
    simp only [hg]
    split_ifs
    · exact (Nat.cast_commute _ _).mul_left (hf.pow_left _)
    · exact Commute.zero_left _
  rw [he]
  refine commute_extensionClass_extensionDifferential _ (fun i => hgc i _ (h.x_d r))
    (fun i j => hgc i _ (h.x_ξ r j))
    (fun j => (T.commute_hochschildXi_hochschildClass _ hS j l).symm) ?_
  rw [hochschildClass, h.d_add_cycleCorrection hσ]
  have hc : ∀ i j : Fin n, (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i) = Quotient.mk _ j :=
    fun i j => Quotient.sound ((hσ i).symm.trans (hσ j))
  simp only [hc _ r, if_true, ← Finset.mul_sum, ← Finset.sum_mul]
  simp [hg]

section Link

variable (T : TwistedAction M σ) (R : Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n)
    (hR : ∀ c, Quotient.mk _ (R c) = c)

open scoped Classical in
/-- The tautological operator `∑ c, k x_(R c) ^ (k - 1) ∂/∂y_c + u k` on the y-ified Hochschild
complex of any permutation, with `u k` corrected along each cycle `c` from the point `R c` of it. -/
def linkClass (l : ℕ) :
    Module.End k (MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid σ)) k ⊗[k]
      M.HochschildTotal Finset.univ) :=
  ∑ c, coeffDeriv _ c *
      scalarEnd _ ((l : Module.End k (M.HochschildTotal Finset.univ)) *
        hochschildX M Finset.univ (R c) ^ (l - 1)) +
    scalarEnd _ (T.hochschildU Finset.univ l +
      linkCorrection σ (hochschildX M Finset.univ) (T.hochschildXi Finset.univ) R hR l)

theorem commute_linkClass_yifiedD (l : ℕ) : Commute (T.linkClass R hR l) T.yifiedD := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Quotient (Equiv.Perm.SameCycle.setoid σ)) := ⟨fun c => (R c).elim0⟩
    rw [yifiedD, extensionDifferential, Fintype.sum_empty, add_zero, linkClass, Fintype.sum_empty,
      zero_add, linkCorrection, Fintype.sum_empty, add_zero]
    refine (show Commute (T.hochschildU Finset.univ l) (M.hochschildDifferential Finset.univ) from
      ?_).map _
    refine (show Commute (⟨T.u l, T.u_mem_biCentralizer l⟩ : M.biCentralizer)
      ⟨M.d, d_mem_biCentralizer M⟩ from Subtype.ext (sub_eq_zero.mp ?_).symm).map _
    exact (T.isTwistedAction.d_u l le_top).trans (Fintype.sum_empty _)
  have h := T.isTwistedAction_hochschild Finset.univ (r := ⟨0, hn⟩) (Finset.erase_subset _ _)
  set g : Fin n → Module.End k (M.HochschildTotal Finset.univ) := fun i =>
    if R (Quotient.mk _ i) = i then (l : Module.End k (M.HochschildTotal Finset.univ)) *
      hochschildX M Finset.univ i ^ (l - 1) else 0 with hg
  set u := T.hochschildU Finset.univ l +
      linkCorrection σ (hochschildX M Finset.univ) (T.hochschildXi Finset.univ) R hR l with hu
  have he : T.linkClass R hR l =
      extensionClass (fun i => Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i) g u := by
    rw [linkClass, extensionClass,
      ← Fintype.sum_fiberwise (fun i => Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i)
        (fun i => coeffDeriv _ (Quotient.mk _ i) * scalarEnd _ (g i))]
    refine congrArg (· + _) (Finset.sum_congr rfl fun c _ => ?_)
    rw [Fintype.sum_eq_single ⟨R c, hR c⟩ fun i hi => ?_]
    · simp [hg, hR c]
    · have hne : R (Quotient.mk _ i.1) ≠ i.1 := fun e => hi (Subtype.ext (by rw [← e, i.2]))
      simp [hg, hne]
  have hgc : ∀ (i : Fin n) (f : Module.End k (M.HochschildTotal Finset.univ)),
      (∀ j, Commute (hochschildX M Finset.univ j) f) → Commute (g i) f := by
    intro i f hf
    simp only [hg]
    split_ifs
    · exact (Nat.cast_commute _ _).mul_left ((hf i).pow_left _)
    · exact Commute.zero_left _
  rw [he]
  refine commute_extensionClass_extensionDifferential _ (fun i => hgc i _ h.x_d)
    (fun i j => hgc i _ fun p => h.x_ξ p j) (fun j => (h.u_ξ l j).add_left
      (commute_linkCorrection hR (fun i => (h.x_ξ i j).symm)
        (fun i p => h.commute_ξ_mul_ξ j i p) l).symm) ?_
  rw [hu, mul_add, add_mul, add_sub_add_comm, h.d_u l le_top,
    mul_linkCorrection_sub hR h.x_x h.x_d h.x_ξ h.d_ξ, add_sub_cancel, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (R (Quotient.mk _ j))]
  · simp [hg, hR]
  · intro i _ hi
    split_ifs with hij
    · simp only [hg, hij]
      rw [if_neg fun e => hi e.symm, zero_mul]
    · rfl
  · exact fun h => absurd (Finset.mem_univ _) h

/-- For a single cycle the operator is the one of the base point. -/
theorem linkClass_eq_yifiedClass {r : Fin n} (l : ℕ)
    (hR : ∀ c : Quotient (Equiv.Perm.SameCycle.setoid σ), Quotient.mk _ r = c) :
    T.linkClass (fun _ => r) hR l = T.yifiedClass r l := by
  classical
  have : Subsingleton (Quotient (Equiv.Perm.SameCycle.setoid σ)) :=
    ⟨fun c d => (hR c).symm.trans (hR d)⟩
  rw [linkClass, yifiedClass, Fintype.sum_subsingleton _ (Quotient.mk _ r),
    linkCorrection_eq_cycleCorrection l hR, hochschildClass]

end Link

/-- For a single cycle the base point meets every cycle. -/
theorem mk_eq_of_forall_sameCycle {r : Fin n} (hσ : ∀ i, σ.SameCycle r i)
    (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) : Quotient.mk _ r = c :=
  Quotient.inductionOn c fun i => Quotient.sound (hσ i)

theorem commute_X_hochschildD (M : BimoduleComplex k n) (S : Finset (Fin n)) (i : Fin n) :
    Commute (hochschildX M S i) (M.hochschildDifferential S) :=
  (show Commute (⟨M.xl i, xl_mem_biCentralizer M i⟩ : M.biCentralizer)
      ⟨M.d, d_mem_biCentralizer M⟩ from Subtype.ext (M.d_xl i).symm).map (M.hochschildEnd S)

/-- The differential on the Hochschild cohomology modulo the variable of `r`. -/
def basepointD (M : BimoduleComplex k n) (S : Finset (Fin n)) (r : Fin n) :
    Module.End k (M.HochschildTotal S ⧸ LinearMap.range (hochschildX M S r)) :=
  centralizerQuotientEnd (hochschildX M S r) ⟨M.hochschildDifferential S,
    (Subalgebra.mem_centralizer_iff k).mpr fun g hg => by
      rw [Set.mem_singleton_iff.mp hg]
      exact (commute_X_hochschildD M S r).eq⟩

/-- The corrected homotopy modulo the variable of `r`. -/
def basepointU {r : Fin n} {S : Finset (Fin n)} (hS : Finset.univ.erase r ⊆ S) (l : ℕ) :
    Module.End k (M.HochschildTotal S ⧸ LinearMap.range (hochschildX M S r)) :=
  centralizerQuotientEnd (hochschildX M S r) ⟨T.hochschildClass S r l,
    (Subalgebra.mem_centralizer_iff k).mpr fun g hg => by
      rw [Set.mem_singleton_iff.mp hg]
      exact (T.commute_hochschildX_hochschildClass S hS r l).eq⟩

theorem commute_basepointU_basepointD (T : TwistedAction M σ) {r : Fin n} {S : Finset (Fin n)}
    (hS : Finset.univ.erase r ⊆ S) (hσ : ∀ i, σ.SameCycle r i) {l : ℕ} (hl : 2 ≤ l) :
    Commute (T.basepointU hS l) (basepointD M S r) := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
  change centralizerQuotientEnd _ _ (centralizerQuotientEnd _ _ (Submodule.Quotient.mk v)) =
    centralizerQuotientEnd _ _ (centralizerQuotientEnd _ _ (Submodule.Quotient.mk v))
  rw [centralizerQuotientEnd_mk, centralizerQuotientEnd_mk, centralizerQuotientEnd_mk,
    centralizerQuotientEnd_mk, eq_comm, Submodule.Quotient.eq]
  have h := (T.isTwistedAction_hochschild S hS).d_add_cycleCorrection hσ l
  have hv := LinearMap.congr_fun h v
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply] at hv
  refine ⟨((l : Module.End k (M.HochschildTotal S)) * hochschildX M S r ^ (l - 2) *
    ∑ i, T.hochschildXi S i) v, Eq.trans ?_ hv.symm⟩
  exact congrArg (fun f : Module.End k (M.HochschildTotal S) => f v)
    (natCast_mul_pow_aux (hochschildX M S r) (∑ i, T.hochschildXi S i) hl)

end TwistedAction

end Soergel
