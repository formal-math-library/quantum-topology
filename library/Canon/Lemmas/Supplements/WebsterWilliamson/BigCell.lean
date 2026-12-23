import Mathlib.LinearAlgebra.Basis.Flag
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The big Bruhat cell and a minor

Let `V i` be the span of the first `i` coordinate vectors. An invertible matrix `g` of size `i + j`
lies in the big Bruhat cell, if `V i` and `g (V j)` are complementary. This is a condition on one
minor of `g`.

## Main results

* `Supplements.WebsterWilliamson.isCompl_flag_map_iff`: over a commutative ring, `V i` and
  `g (V j)` are complementary if and only if the minor of the last `j` rows and the first `j`
  columns is a unit.
* `Supplements.WebsterWilliamson.disjoint_flag_map_iff`: over a field, `V i` and `g (V j)` meet in
  zero if and only if this minor is not zero.
-/

open Matrix Module

namespace Supplements.WebsterWilliamson

section Complement

variable {R M N P : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M]
  [Module R N] [Module R P] {f : M →ₗ[R] N} {g : P →ₗ[R] M}

/-- Let `f` be surjective and `g` injective. The kernel of `f` and the range of `g` are
complementary if and only if the composite `f ∘ g` is bijective. -/
theorem isCompl_ker_range_iff (hf : Function.Surjective f) (hg : Function.Injective g) :
    IsCompl (LinearMap.ker f) (LinearMap.range g) ↔ Function.Bijective (f ∘ₗ g) := by
  refine ⟨fun h ↦ ⟨?_, fun y ↦ ?_⟩, fun h ↦ ⟨?_, ?_⟩⟩
  · refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun x hx ↦ hg ?_)
    rw [map_zero]
    exact Submodule.disjoint_def.1 h.disjoint _ hx ⟨x, rfl⟩
  · obtain ⟨x, rfl⟩ := hf y
    obtain ⟨a, ha, _, ⟨b, rfl⟩, rfl⟩ :=
      Submodule.mem_sup.1 (h.sup_eq_top ▸ Submodule.mem_top (x := x))
    exact ⟨b, by rw [map_add, LinearMap.mem_ker.1 ha, zero_add, LinearMap.comp_apply]⟩
  · refine Submodule.disjoint_def.2 ?_
    rintro _ hx ⟨x, rfl⟩
    rw [h.1 (a₁ := x) (a₂ := 0) (by rw [map_zero]; exact hx), map_zero]
  · refine codisjoint_iff.2 (eq_top_iff.2 fun x _ ↦ ?_)
    obtain ⟨y, hy⟩ := h.2 (f x)
    refine Submodule.mem_sup.2 ⟨x - g y, ?_, g y, ⟨y, rfl⟩, sub_add_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, ← hy, LinearMap.comp_apply, sub_self]

end Complement

variable {A : Type*} [CommRing A] {n i j : ℕ}

/-- The span of the first `k` coordinate vectors consists of the vectors whose other coordinates
vanish. -/
theorem mem_flag_basisFun {k : Fin (n + 1)} {v : Fin n → A} :
    v ∈ (Pi.basisFun A (Fin n)).flag k ↔ ∀ a : Fin n, k ≤ a.castSucc → v a = 0 := by
  rw [Basis.flag, Basis.mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Pi.basisFun_repr,
    Set.mem_ofPred_eq, ← not_lt]
  exact forall_congr' fun _ ↦ not_imp_comm

/-- The first `i` coordinate vectors and the image of the first `j` ones under an invertible matrix
of size `i + j` span complementary submodules if and only if the minor of the last `j` rows and the
first `j` columns is a unit. -/
theorem isCompl_flag_map_iff (g : GL (Fin (i + j)) A) :
    IsCompl ((Pi.basisFun A (Fin (i + j))).flag ⟨i, by lia⟩)
        (((Pi.basisFun A (Fin (i + j))).flag ⟨j, by lia⟩).map (toLin' g.1)) ↔
      IsUnit (g.1.submatrix (Fin.natAdd i) (Fin.castLE (Nat.le_add_left j i))).det := by
  let f : (Fin (i + j) → A) →ₗ[A] Fin j → A := LinearMap.funLeft A A (Fin.natAdd i)
  let h : (Fin j → A) →ₗ[A] Fin (i + j) → A :=
    Function.ExtendByZero.linearMap A (Fin.castLE (Nat.le_add_left j i))
  have hc := Fin.castLE_injective (Nat.le_add_left j i)
  have hh (v : Fin j → A) (a : Fin j) : h v (Fin.castLE (Nat.le_add_left j i) a) = v a :=
    hc.extend_apply ..
  have hh₀ (v : Fin j → A) (a : Fin (i + j)) (ha : j ≤ a) : h v a = 0 :=
    Function.extend_apply' _ _ _ fun ⟨b, hb⟩ ↦ by
      have := congrArg Fin.val hb
      simp only [Fin.val_castLE] at this
      lia
  have h₁ : (Pi.basisFun A (Fin (i + j))).flag ⟨i, by lia⟩ = LinearMap.ker f := by
    ext v
    rw [mem_flag_basisFun, LinearMap.mem_ker]
    refine ⟨fun hv ↦ funext fun a ↦ hv _ (Fin.le_def.2 (by simp)), fun hv a ha ↦ ?_⟩
    replace ha : i ≤ a := Fin.le_def.1 ha
    obtain ⟨b, rfl⟩ : ∃ b, Fin.natAdd i b = a :=
      ⟨⟨a - i, by lia⟩, Fin.ext (by simp only [Fin.natAdd_mk]; lia)⟩
    exact congrFun hv b
  have h₂ : (Pi.basisFun A (Fin (i + j))).flag ⟨j, by lia⟩ = LinearMap.range h := by
    ext v
    rw [mem_flag_basisFun, LinearMap.mem_range]
    refine ⟨fun hv ↦ ⟨fun a ↦ v (Fin.castLE (Nat.le_add_left j i) a), funext fun a ↦ ?_⟩, ?_⟩
    · obtain ha | ha := lt_or_ge a.1 j
      · exact hh _ ⟨a, ha⟩
      · rw [hh₀ _ _ ha, hv a (Fin.le_def.2 ha)]
    · rintro ⟨w, rfl⟩ a ha
      exact hh₀ _ _ (Fin.le_def.1 ha)
  have h₃ : f ∘ₗ toLin' g.1 ∘ₗ h =
      toLin' (g.1.submatrix (Fin.natAdd i) (Fin.castLE (Nat.le_add_left j i))) := by
    refine LinearMap.ext fun v ↦ funext fun b ↦
      (Fintype.sum_of_injective _ hc _ _ (fun a ha ↦ ?_) fun a ↦ ?_).symm
    · rw [hh₀ v a (not_lt.1 fun h ↦ ha ⟨⟨a, h⟩, rfl⟩), mul_zero]
    · rw [hh]
      rfl
  rw [h₁, h₂, ← LinearMap.range_comp, isCompl_ker_range_iff
    (LinearMap.funLeft_surjective_of_injective _ _ _ (Fin.natAdd_injective ..))
    (g := toLin' g.1 ∘ₗ h), h₃, ← isUnit_iff_isUnit_det]
  · rw [← Module.End.isUnit_iff, isUnit_toLin'_iff]
  · refine Function.Injective.comp (g := toLin' g.1) ?_ fun v w hvw ↦ funext fun a ↦ ?_
    · exact ((Module.End.isUnit_iff _).1 (isUnit_toLin'_iff.2 g.isUnit)).1
    · rw [← hh v, hvw, hh]

/-- The span of the first `k` coordinate vectors has the dimension `k`. -/
theorem finrank_flag_basisFun (K : Type*) [Field K] (k : Fin (n + 1)) :
    finrank K ((Pi.basisFun K (Fin n)).flag k) = k := by
  have e : {a : Fin n // a.castSucc < k} ≃ Fin k :=
    ⟨fun a ↦ ⟨a.1, a.2⟩, fun a ↦ ⟨⟨a, a.2.trans_le (Nat.le_of_lt_succ k.2)⟩, a.2⟩, fun _ ↦ rfl,
      fun _ ↦ rfl⟩
  rw [Basis.flag, Set.image_eq_range]
  exact (finrank_span_eq_card ((Pi.basisFun K (Fin n)).linearIndependent.comp _
    Subtype.val_injective)).trans ((Fintype.card_congr e).trans (Fintype.card_fin _))

/-- Over a field, the first `i` coordinate vectors and the image of the first `j` ones under an
invertible matrix of size `i + j` span subspaces that meet in zero if and only if the minor of the
last `j` rows and the first `j` columns is not zero. -/
theorem disjoint_flag_map_iff {K : Type*} [Field K] (g : GL (Fin (i + j)) K) :
    Disjoint ((Pi.basisFun K (Fin (i + j))).flag ⟨i, by lia⟩)
        (((Pi.basisFun K (Fin (i + j))).flag ⟨j, by lia⟩).map (toLin' g.1)) ↔
      (g.1.submatrix (Fin.natAdd i) (Fin.castLE (Nat.le_add_left j i))).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← isCompl_flag_map_iff]
  refine (Submodule.isCompl_iff_disjoint _ _ ?_).symm
  rw [← (Submodule.equivMapOfInjective _
    ((Module.End.isUnit_iff _).1 (isUnit_toLin'_iff.2 g.isUnit)).1 _).finrank_eq,
    finrank_flag_basisFun, finrank_flag_basisFun, finrank_fin_fun]

end Supplements.WebsterWilliamson
