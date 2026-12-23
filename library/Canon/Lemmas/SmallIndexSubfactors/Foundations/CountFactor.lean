/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SmallIndexSubfactors.Foundations.ConnectionTranspose

/-!
# The counts of a connection whose identity factors through others

Over a pair of vertices a flat field is a matrix between the vertical edges with these ends, and
composition of morphisms is multiplication of these matrices. So a connection whose identity is
a sum of composites through a family of connections has at most as many vertical edges between
two vertices as the family has together.

## Main result

* `SmallIndexSubfactors.count_le_sum_of_id_eq_sum`
-/

open Matrix CategoryTheory Subfactor Subfactor.Connection

namespace SmallIndexSubfactors

variable {K : StringGraph}

/-- The morphism of a product of two flat fields is the composite of the morphisms. -/
private theorem flatMat_flatHom_comp {γ γ' : Connection K K} (c : Flat γ γ') (c' : Flat γ' γ) :
    (flatHom γ γ' c ≫ flatHom γ' γ c').mat = flatMat γ γ (c'.1 * c.1) := by
  rw [Sect.comp_mat, flatMat_mul c.2]
  rfl

/-- **Counts are subadditive along a factorisation of the identity.** -/
theorem count_le_sum_of_id_eq_sum (hK : K.IsConnected) {γ : ConnCat K} {ι : Type*} [Fintype ι]
    {δ : ι → ConnCat K} (f : ∀ j, γ ⟶ δ j) (g : ∀ j, δ j ⟶ γ)
    (h : ∑ j, f j ≫ g j = 𝟙 γ) (a b : K.V) :
    Connection.count (K := K) (L := K) γ a b ≤
      ∑ j, Connection.count (K := K) (L := K) (δ j) a b := by
  classical
  let D : ι → Connection K K := δ
  let C : Connection K K := γ
  have hf : ∀ j, ∃ c : Flat C (D j), flatHom C (D j) c = (ConnCat.toSect K).map (f j) := fun j =>
    ⟨(flatEquivHom hK C (D j)).symm ((ConnCat.toSect K).map (f j)),
      (flatEquivHom hK C (D j)).apply_symm_apply _⟩
  have hg : ∀ j, ∃ c : Flat (D j) C, flatHom (D j) C c = (ConnCat.toSect K).map (g j) := fun j =>
    ⟨(flatEquivHom hK (D j) C).symm ((ConnCat.toSect K).map (g j)),
      (flatEquivHom hK (D j) C).apply_symm_apply _⟩
  choose c hc using hf
  choose c' hc' using hg
  have hone : (1 : Matrix C.E C.E ℂ) ∈ Flat C C := flat_one_mem C
  have hprod : ∑ j, (c' j).1 * (c j).1 = 1 := by
    have hmem : ∀ j, (c' j).1 * (c j).1 ∈ Flat C C := fun j => flat_mul_mem (c j).2 (c' j).2
    have key : ∑ j, (⟨_, hmem j⟩ : Flat C C) = ⟨1, hone⟩ := by
      refine flatHom_injective hK C C ?_
      rw [map_sum]
      have h1 : flatHom C C ⟨1, hone⟩ = (ConnCat.toSect K).map (𝟙 γ) := by
        refine Sect.hom_ext ?_
        rw [CategoryTheory.Functor.map_id, Sect.id_mat]
        exact flatMat_one C
      rw [h1, ← h, Functor.map_sum]
      refine Finset.sum_congr rfl fun j _ => Sect.hom_ext ?_
      rw [Functor.map_comp, ← hc j, ← hc' j]
      exact (flatMat_flatHom_comp (c j) (c' j)).symm
    simpa using congrArg Subtype.val key
  -- the vectors on the edges from `a` to `b` embed into those of the family
  let E₀ := {e : C.E // C.s e = a ∧ C.t e = b}
  let E₁ := Σ j, {x : (D j).E // (D j).s x = a ∧ (D j).t x = b}
  let T : (E₀ → ℂ) →ₗ[ℂ] (E₁ → ℂ) :=
    { toFun := fun v p => ∑ e : E₀, (c p.1).1 p.2.1 e.1 * v e
      map_add' := fun v w => by ext p; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun z v => by ext p; simp [Finset.mul_sum, mul_left_comm] }
  have hT : Function.Injective T := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun v hv => funext fun e₀ => ?_)
    have h1 : ∀ e : E₀, (1 : Matrix C.E C.E ℂ) e₀.1 e.1 =
        ∑ p : E₁, (c' p.1).1 e₀.1 p.2.1 * (c p.1).1 p.2.1 e.1 := fun e => by
      rw [← hprod, Matrix.sum_apply, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_apply]
      rw [← Finset.sum_subtype (Finset.univ.filter fun x => (D j).s x = a ∧ (D j).t x = b)
        (fun x => by simp) (fun x => (c' j).1 e₀.1 x * (c j).1 x e.1)]
      refine (Finset.sum_filter_of_ne fun x _ hx => ?_).symm
      by_contra hxab
      exact hx (by rw [(c j).2.1 x e.1 (fun h' => hxab ⟨h'.1.trans e.2.1, h'.2.trans e.2.2⟩),
        mul_zero])
    have h2 : v e₀ = ∑ e : E₀, (1 : Matrix C.E C.E ℂ) e₀.1 e.1 * v e := by
      rw [Finset.sum_eq_single e₀ (fun e _ he => by
        rw [Matrix.one_apply_ne fun h => he (Subtype.ext h.symm), zero_mul])
        (fun hn => absurd (Finset.mem_univ _) hn), Matrix.one_apply_eq, one_mul]
    rw [h2]
    simp only [h1, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← Finset.mul_sum, show ∑ e : E₀, (c p.1).1 p.2.1 e.1 * v e = 0 from congrFun hv p,
      mul_zero]
  have := LinearMap.finrank_le_finrank_of_injective hT
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_sigma] at this
  exact this

end SmallIndexSubfactors
