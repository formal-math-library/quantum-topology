import Canon.Lemmas.QuantumSchurWeyl.Transport
import Canon.Lemmas.Hecke.Seminormal.SchurTrace
import Mathlib.Analysis.Complex.Basic

/-!
# Weights in invariant subspaces of a tensor power

A vector of the tensor power on which the Cartan generators act as on a word has that weight.  In
a subspace invariant under the quantum group, a weight of greatest level is killed by all raising
generators, the level of a word being the sum of `N - a` over its letters `a`.

* `QuantumSchurWeyl.exists_highest_weight`: such a weight lies at or above any given one.
-/

open scoped TensorProduct

namespace QuantumSchurWeyl

open QuantumGroup HeckeAlgebraB.TensorRep

variable {N n : ℕ} (q : ℂˣ) (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1)

/-- The level of a word: the sum of `N - a` over its letters `a`. -/
def level (f : Fin n → Fin N) : ℕ := ∑ m, (N - (f m : ℕ))

/-- The level in terms of the numbers of the letters. -/
theorem level_eq_sum_letterCount (f : Fin n → Fin N) :
    (level f : ℤ) = ∑ a : Fin N, ((N : ℤ) - (a : ℕ)) * letterCount f a := by
  classical
  rw [level, Nat.cast_sum, ← Finset.sum_fiberwise (g := f)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun m hm => ?_, Finset.sum_const, nsmul_eq_mul, mul_comm, letterCount]
  rw [(Finset.mem_filter.1 hm).2, Nat.cast_sub a.isLt.le]

/-- The action of a Cartan generator on the tensor of a word. -/
theorem tensorPowerRep_K_word (a : Fin N) (f : Fin n → Fin N) :
    Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n
        (Uq.K ℂ q (glLattice N) (Pi.single a 1)) ((wordEquiv ℂ N n).symm (bas f)) =
      (q : ℂ) ^ letterCount f a • (wordEquiv ℂ N n).symm (bas f) := by
  apply (wordEquiv ℂ N n).injective
  rw [map_smul, LinearEquiv.apply_symm_apply, wordEquiv_symm_bas, ← toWords_bas,
    conj_tensorPowerRep_K, cartan, diagonal_bas]

/-- Different integral powers of `q` are different. -/
theorem zpow_injective_of_root {a b : ℤ} (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1)
    (h : (q : ℂ) ^ a = (q : ℂ) ^ b) : a = b := by
  by_contra hne
  have h1 : q ^ (a - b) = 1 := Units.ext (by
    rw [Units.val_zpow_eq_zpow_val, zpow_sub₀ q.ne_zero, h, div_self (zpow_ne_zero b q.ne_zero),
      Units.val_one])
  rcases Int.natAbs_eq (a - b) with he | he
  · exact hq (a - b).natAbs (by omega) (by rwa [he, zpow_natCast] at h1)
  · exact hq (a - b).natAbs (by omega) (by rwa [he, zpow_neg, inv_eq_one, zpow_natCast] at h1)

/-- The weight vectors of weight `f` in a subspace. -/
def IsWeightVector (W : Submodule ℂ (⨂[ℂ]^n (Fin N → ℂ))) (f : Fin n → Fin N)
    (l : ⨂[ℂ]^n (Fin N → ℂ)) : Prop :=
  l ∈ W ∧ l ≠ 0 ∧ ∀ a, Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n
    (Uq.K ℂ q (glLattice N) (Pi.single a 1)) l = (q : ℂ) ^ letterCount f a • l

/-- A simultaneous eigenvector of the Cartan generators has the weight of a word. -/
theorem exists_word_of_eigenvector {l : ⨂[ℂ]^n (Fin N → ℂ)} (hl : l ≠ 0) (z : Fin N → ℤ)
    (h : ∀ a, Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n
      (Uq.K ℂ q (glLattice N) (Pi.single a 1)) l = (q : ℂ) ^ z a • l) :
    ∃ g : Fin n → Fin N, ∀ a, (letterCount g a : ℤ) = z a := by
  classical
  have hw : wordEquiv ℂ N n l ≠ 0 := fun h0 => hl ((wordEquiv ℂ N n).map_eq_zero_iff.1 h0)
  obtain ⟨g, hg⟩ := Finsupp.support_nonempty_iff.2 hw
  refine ⟨g, fun a => zpow_injective_of_root q hq ?_⟩
  have hc : ∀ y : (Fin n → Fin N) →₀ ℂ,
      cartan (q : ℂ) a y g = (q : ℂ) ^ letterCount g a * y g := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply, mul_add]
    | single f c =>
      have hs : (Finsupp.single f c : (Fin n → Fin N) →₀ ℂ) = c • bas f := by simp [bas]
      rw [hs, map_smul, cartan, diagonal_bas, Finsupp.smul_apply, Finsupp.smul_apply,
        Finsupp.smul_apply, bas_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      split_ifs with hfg
      · subst hfg; ring
      · simp
  have e : cartan (q : ℂ) a (wordEquiv ℂ N n l) = (q : ℂ) ^ z a • wordEquiv ℂ N n l := by
    rw [← conj_tensorPowerRep_K q (hq 2 two_pos) a]
    simp [toWords, LinearEquiv.conjAlgEquiv_apply, h a]
  have e' := congrArg (fun y : (Fin n → Fin N) →₀ ℂ => y g) e
  simp only [hc, Finsupp.smul_apply, smul_eq_mul] at e'
  rw [zpow_natCast]
  exact mul_right_cancel₀ (Finsupp.mem_support_iff.1 hg) e'

/-- In an invariant subspace there is, at or above the level of any weight, a weight with a
vector killed by the raising generators; a weight whose level is not exceeded has one itself. -/
theorem exists_highest_weight {W : Submodule ℂ (⨂[ℂ]^n (Fin N → ℂ))}
    (hW : ∀ (x : Uq ℂ q (glLattice N)), ∀ w ∈ W,
      Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n x w ∈ W)
    {r : Fin n → Fin N} (hr : ∃ l, IsWeightVector q hq W r l) :
    ∃ f : Fin n → Fin N, level r ≤ level f ∧
      (∃ l, IsWeightVector q hq W f l ∧ ∀ i, Hopf.tensorPowerRep
        (glVectorRep q N (hq 2 two_pos)) n (Uq.E ℂ q (glLattice N) i) l = 0) ∧
      (level f ≤ level r → ∃ l, IsWeightVector q hq W r l ∧ ∀ i, Hopf.tensorPowerRep
        (glVectorRep q N (hq 2 two_pos)) n (Uq.E ℂ q (glLattice N) i) l = 0) := by
  classical
  set π := Hopf.tensorPowerRep (glVectorRep q N (hq 2 two_pos)) n
  have kill : ∀ (f : Fin n → Fin N) (l : ⨂[ℂ]^n (Fin N → ℂ)), IsWeightVector q hq W f l →
      (∀ g l', IsWeightVector q hq W g l' → level g ≤ level f) →
      ∀ i, π (Uq.E ℂ q (glLattice N) i) l = 0 := by
    intro f l hl hmax i
    by_contra hne
    have hpair : ∀ a : Fin N, (glLattice N).pairing i (Pi.single a 1) =
        (if a = rootLeft i then 1 else 0) - if a = rootRight i then 1 else 0 := by
      intro a
      change (Pi.single a 1 : Fin N → ℤ) (rootLeft i) - (Pi.single a 1 : Fin N → ℤ) (rootRight i) = _
      rw [Pi.single_apply, Pi.single_apply]
      simp only [eq_comm]
    have heig : ∀ a, π (Uq.K ℂ q (glLattice N) (Pi.single a 1))
        (π (Uq.E ℂ q (glLattice N) i) l) =
          (q : ℂ) ^ ((glLattice N).pairing i (Pi.single a 1) + letterCount f a) •
            π (Uq.E ℂ q (glLattice N) i) l := by
      intro a
      rw [← Module.End.mul_apply, ← map_mul, Uq.K_mul_E, map_smul, LinearMap.smul_apply, map_mul,
        Module.End.mul_apply, hl.2.2 a, map_smul, smul_smul, Units.val_zpow_eq_zpow_val,
        zpow_add₀ q.ne_zero, zpow_natCast]
    obtain ⟨g, hg⟩ := exists_word_of_eigenvector q hq hne _ heig
    have hle := hmax g _ ⟨hW _ _ hl.1, hne, fun a => by
      rw [heig a, ← zpow_natCast (q : ℂ) (letterCount g a), hg a]⟩
    have h1 : (level g : ℤ) = level f + 1 := by
      rw [level_eq_sum_letterCount, level_eq_sum_letterCount]
      simp only [hg, hpair, mul_add, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp only [rootLeft, rootRight]
      push_cast
      ring
    omega
  obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun g => ∃ l, IsWeightVector q hq W g l) level
    ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩⟩
  have hmax' : ∀ g l, IsWeightVector q hq W g l → level g ≤ level f := fun g l hl =>
    hmax g (Finset.mem_filter.2 ⟨Finset.mem_univ _, l, hl⟩)
  obtain ⟨l, hl⟩ := (Finset.mem_filter.1 hf).2
  refine ⟨f, hmax r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩), ⟨l, hl, kill f l hl hmax'⟩,
    fun hle => ?_⟩
  obtain ⟨l', hl'⟩ := hr
  exact ⟨l', hl', kill r l' hl' fun g k hk => (hmax' g k hk).trans hle⟩

end QuantumSchurWeyl
