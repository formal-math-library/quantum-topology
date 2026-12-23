import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamExt
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Ext out of the quotient of a ring by commuting elements on the right

For pairwise commuting elements `a` of a ring `D` whose right multiplications form a regular
sequence on `D` and whose left multiplications form one on a module `M`, the groups
`Ext^q(D / ∑ D aᵢ, M)` vanish for `q ≠ d`, and `Ext^d` is `M / ∑ aᵢ M`, naturally in `M`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian

namespace SatakeTheory.RankOne.ClassicalLanglands.SixOperations.RightQuotient

variable {D : Type u} [Ring D] {d : ℕ} (a : Fin d → D)

/-- The left ideal spanned by the first `j` of the elements. -/
def leftIdeal (j : ℕ) : Submodule D D :=
  Submodule.span D {x | ∃ i : Fin d, i.1 < j ∧ a i = x}

/-- The first `j` right multiplications, then the next: each is injective on the quotient. -/
def IsRightRegular : Prop :=
  ∀ (i : Fin d) (x : D), x * a i ∈ leftIdeal a i → x ∈ leftIdeal a i

theorem leftIdeal_mono {j j' : ℕ} (h : j ≤ j') : leftIdeal a j ≤ leftIdeal a j' :=
  Submodule.span_mono fun _ ⟨i, hi, hx⟩ => ⟨i, hi.trans_le h, hx⟩

theorem leftIdeal_zero : leftIdeal a 0 = ⊥ :=
  Submodule.span_eq_bot.2 fun _ ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _)

theorem leftIdeal_succ (i : Fin d) :
    leftIdeal a (i + 1) = leftIdeal a i ⊔ Submodule.span D {a i} := by
  rw [leftIdeal, leftIdeal, ← Submodule.span_union]
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | h
    · exact Or.inl ⟨l, h, rfl⟩
    · exact Or.inr (congrArg a (Fin.ext h))
  · rintro (⟨l, hl, rfl⟩ | rfl)
    · exact ⟨l, hl.trans (Nat.lt_succ_self _), rfl⟩
    · exact ⟨i, Nat.lt_succ_self _, rfl⟩

variable (hc : ∀ i i', Commute (a i) (a i'))

include hc in
theorem leftIdeal_mul_mem (i : Fin d) (j : ℕ) :
    leftIdeal a j ≤ (leftIdeal a j).comap (LinearMap.toSpanSingleton D D (a i)) := by
  refine Submodule.span_le.2 fun x ⟨l, hl, hx⟩ => ?_
  subst hx
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul,
    (hc l i).eq]
  exact Submodule.smul_mem _ (a i) (Submodule.subset_span ⟨l, hl, rfl⟩)

/-- Right multiplication by one of the elements on a quotient. -/
def mulRight (i : Fin d) (j : ℕ) : (D ⧸ leftIdeal a j) →ₗ[D] (D ⧸ leftIdeal a j) :=
  Submodule.mapQ _ _ (LinearMap.toSpanSingleton D D (a i)) (leftIdeal_mul_mem a hc i j)

theorem mulRight_mk (i : Fin d) (j : ℕ) (x : D) :
    mulRight a hc i j (Submodule.Quotient.mk x) = Submodule.Quotient.mk (x * a i) :=
  rfl

theorem mulRight_comm (i i' : Fin d) (j : ℕ) (x : D ⧸ leftIdeal a j) :
    mulRight a hc i j (mulRight a hc i' j x) = mulRight a hc i' j (mulRight a hc i j x) :=
  Submodule.Quotient.induction_on _ x fun y => by
    change Submodule.Quotient.mk (y * a i' * a i) = Submodule.Quotient.mk (y * a i * a i')
    rw [mul_assoc, mul_assoc, (hc i i').eq]

theorem factor_leftIdeal_mk (j : ℕ) (x : D) :
    Submodule.factor (leftIdeal_mono a j.le_succ) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk x :=
  rfl

theorem mulRight_factor (i : Fin d) (j : ℕ) (x : D ⧸ leftIdeal a j) :
    Submodule.factor (leftIdeal_mono a j.le_succ) (mulRight a hc i j x) =
      mulRight a hc i (j + 1) (Submodule.factor (leftIdeal_mono a j.le_succ) x) :=
  Submodule.Quotient.induction_on _ x fun x => by
    rw [mulRight_mk, factor_leftIdeal_mk, factor_leftIdeal_mk, mulRight_mk]

theorem exact_mulRight_factor (i : Fin d) :
    Function.Exact (mulRight a hc i i) (Submodule.factor (leftIdeal_mono a i.1.le_succ)) := by
  refine fun x => ⟨fun hx => ?_, ?_⟩
  · induction x using Submodule.Quotient.induction_on with | _ x => ?_
    have hx' : x ∈ leftIdeal a (i + 1) := (Submodule.Quotient.mk_eq_zero _).1 hx
    rw [leftIdeal_succ, Submodule.mem_sup] at hx'
    obtain ⟨y, hy, z, hz, rfl⟩ := hx'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨Submodule.Quotient.mk c, (Submodule.Quotient.eq _).2 (by simpa using hy)⟩
  · rintro ⟨y, rfl⟩
    induction y using Submodule.Quotient.induction_on with | _ y => ?_
    exact (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.smul_mem _ y (Submodule.subset_span ⟨i, Nat.lt_succ_self _, rfl⟩))

theorem surjective_factor (j : ℕ) :
    Function.Surjective (Submodule.factor (leftIdeal_mono a j.le_succ)) := fun x =>
  Submodule.Quotient.induction_on _ x fun y => ⟨Submodule.Quotient.mk y, rfl⟩

end SatakeTheory.RankOne.ClassicalLanglands.SixOperations.RightQuotient

end
