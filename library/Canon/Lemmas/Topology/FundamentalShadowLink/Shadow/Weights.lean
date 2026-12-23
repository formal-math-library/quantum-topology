/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Topology.ThreeManifold.Shadow.Basic

/-!
# Symmetries of the local weights

The weight of a vertex of a shadow does not depend on the order of the four edges at the vertex, and
that of an edge not on the order of the three regions along the edge.

## Main results

* `LinkShadow.vertexWeight_comp`: permutations of the edges at a vertex.
* `QuantumGroup.trihedralCoefficient_comp`: permutations of the regions along an edge.
-/

noncomputable section

open Finset QuantumGroup TuraevViro

namespace QuantumGroup

/-- The tetrahedral coefficient depends on the sums over faces and quadrilaterals and on the colours
only up to their order. -/
theorem tetrahedralCoefficient_congr (q : ℂˣ) {i j k l m n i' j' k' l' m' n' : ℕ}
    (σ : Equiv.Perm (Fin 4)) (τ : Equiv.Perm (Fin 3))
    (hσ : racahFaceSum i' j' k' l' m' n' = racahFaceSum i j k l m n ∘ σ)
    (hτ : racahQuadSum i' j' k' l' m' n' = racahQuadSum i j k l m n ∘ τ)
    (h : ∀ f : ℕ → ℂ, f i' * f j' * f k' * f l' * f m' * f n' =
      f i * f j * f k * f l * f m * f n) :
    tetrahedralCoefficient q i' j' k' l' m' n' = tetrahedralCoefficient q i j k l m n := by
  have hz : ∀ (T : Fin 4 → ℕ) (Q : Fin 3 → ℕ) (z : ℕ),
      z ∈ Icc (max (max (T 0) (T 1)) (max (T 2) (T 3))) (min (Q 0) (min (Q 1) (Q 2))) ↔
        (∀ a, T a ≤ z) ∧ ∀ b, z ≤ Q b := fun T Q z => by
    simp [Fin.forall_fin_succ, and_assoc]
  have hS : sixJSymbol q i' j' k' l' m' n' = sixJSymbol q i j k l m n := by
    unfold sixJSymbol racahSum
    rw [hσ, hτ]
    refine sum_congr (ext fun z => ?_) fun z _ => ?_
    · rw [hz, hz]
      exact ⟨fun h => ⟨fun a => by simpa using h.1 (σ.symm a), fun b => by
        simpa using h.2 (τ.symm b)⟩, fun h => ⟨fun a => h.1 _, fun b => h.2 _⟩⟩
    · exact congrArg _ (congrArg₂ _
        (Equiv.prod_comp σ fun a => balancedFactorial q (z - racahFaceSum i j k l m n a))
        (Equiv.prod_comp τ fun b => balancedFactorial q (racahQuadSum i j k l m n b - z)))
  unfold tetrahedralCoefficient
  rw [h, hS, hσ, hτ]
  refine congrArg (· / _ * _) ?_
  exact (Equiv.prod_comp σ fun a => ∏ b, balancedFactorial q
    ((racahQuadSum i j k l m n ∘ τ) b - racahFaceSum i j k l m n a)).trans
      (prod_congr rfl fun a _ => Equiv.prod_comp τ fun b => balancedFactorial q
        (racahQuadSum i j k l m n b - racahFaceSum i j k l m n a))

/-- The tetrahedral coefficient for two edges at a vertex of the tetrahedron in the other order. -/
theorem tetrahedralCoefficient_swap (q : ℂˣ) (i j k l m n : ℕ) :
    tetrahedralCoefficient q i k j l n m = tetrahedralCoefficient q i j k l m n ∧
      tetrahedralCoefficient q j i k m l n = tetrahedralCoefficient q i j k l m n ∧
      tetrahedralCoefficient q i n m l k j = tetrahedralCoefficient q i j k l m n := by
  refine ⟨tetrahedralCoefficient_congr q (Equiv.swap 2 3) (Equiv.swap 0 1) ?_ ?_ fun f => by ring,
    tetrahedralCoefficient_congr q (Equiv.swap 1 2) (Equiv.swap 1 2) ?_ ?_ fun f => by ring,
    tetrahedralCoefficient_congr q (Equiv.swap 0 1) (Equiv.swap 0 1) ?_ ?_ fun f => by ring⟩ <;>
  refine funext fun a => ?_ <;> fin_cases a <;>
  simp [racahFaceSum, racahQuadSum, Equiv.swap_apply_def] <;> omega

/-- The trihedral coefficient of three colours, as a product over them. -/
theorem trihedralCoefficient_eq (q : ℂˣ) (f : Fin 3 → ℕ) :
    trihedralCoefficient q (f 0) (f 1) (f 2) = (-1) ^ ((∑ a, f a) / 2) *
      (balancedFactorial q ((∑ a, f a) / 2 + 1) *
        ∏ a, balancedFactorial q ((∑ b, f b - 2 * f a) / 2)) / ∏ a, balancedFactorial q (f a) := by
  have h₀ : f 0 + f 1 + f 2 - 2 * f 0 = f 1 + f 2 - f 0 := by omega
  have h₁ : f 0 + f 1 + f 2 - 2 * f 1 = f 2 + f 0 - f 1 := by omega
  have h₂ : f 0 + f 1 + f 2 - 2 * f 2 = f 0 + f 1 - f 2 := by omega
  rw [trihedralCoefficient, Fin.prod_univ_three, Fin.prod_univ_three, Fin.sum_univ_three, h₀, h₁,
    h₂]
  ring

/-- The trihedral coefficient does not depend on the order of the colours. -/
theorem trihedralCoefficient_comp (q : ℂˣ) (f : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) :
    trihedralCoefficient q (f (σ 0)) (f (σ 1)) (f (σ 2)) =
      trihedralCoefficient q (f 0) (f 1) (f 2) := by
  refine (trihedralCoefficient_eq q (f ∘ σ)).trans (Eq.trans ?_ (trihedralCoefficient_eq q f).symm)
  rw [show ∑ a, (f ∘ σ) a = ∑ a, f a from Equiv.sum_comp σ f]
  exact congrArg₂ _ (congrArg _ (congrArg _ (Equiv.prod_comp σ fun a =>
    balancedFactorial q ((∑ b, f b - 2 * f a) / 2))))
      (Equiv.prod_comp σ fun a => balancedFactorial q (f a))

end QuantumGroup

namespace LinkShadow

/-- **Symmetry of the weight of a vertex.** -/
theorem vertexWeight_comp (q : ℂˣ) (f : TetrahedronEdge → ℕ) (σ : Equiv.Perm (Fin 4))
    {p : TetrahedronEdge → TetrahedronEdge} (hp : ∀ e, (p e : Sym2 (Fin 4)) = e.1.map σ) :
    vertexWeight q (f ∘ p) = vertexWeight q f := by
  -- the weight for colours of all pairs
  obtain ⟨W, hW⟩ : ∃ W : (Sym2 (Fin 4) → ℕ) → ℂ, ∀ F, W F = tetrahedralCoefficient q (F s(2, 3))
    (F s(1, 3)) (F s(0, 3)) (F s(0, 1)) (F s(0, 2)) (F s(1, 2)) := ⟨_, fun _ => rfl⟩
  have key : ∀ (σ : Equiv.Perm (Fin 4)) F, W (F ∘ Sym2.map σ) = W F := fun σ => by
    have h : σ ∈ Submonoid.closure (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) :=
      Equiv.Perm.mclosure_swap_castSucc_succ 3 ▸ Submonoid.mem_top σ
    induction h using Submonoid.closure_induction with
    | mem σ h =>
      obtain ⟨i, rfl⟩ := h
      intro F
      have h := tetrahedralCoefficient_swap q (F s(2, 3)) (F s(1, 3)) (F s(0, 3)) (F s(0, 1))
        (F s(0, 2)) (F s(1, 2))
      have e : ∀ a b : Sym2 (Fin 4), a.map (Equiv.swap i.castSucc i.succ) = b →
        (F ∘ Sym2.map (Equiv.swap i.castSucc i.succ)) a = F b := fun _ _ h => congrArg F h
      rw [hW, hW]
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      · rw [e s(2, 3) s(2, 3) (by decide), e s(1, 3) s(0, 3) (by decide),
          e s(0, 3) s(1, 3) (by decide), e s(0, 1) s(0, 1) (by decide),
          e s(0, 2) s(1, 2) (by decide), e s(1, 2) s(0, 2) (by decide), h.1]
      · rw [e s(2, 3) s(1, 3) (by decide), e s(1, 3) s(2, 3) (by decide),
          e s(0, 3) s(0, 3) (by decide), e s(0, 1) s(0, 2) (by decide),
          e s(0, 2) s(0, 1) (by decide), e s(1, 2) s(1, 2) (by decide), h.2.1]
      · rw [e s(2, 3) s(2, 3) (by decide), e s(1, 3) s(1, 2) (by decide),
          e s(0, 3) s(0, 2) (by decide), e s(0, 1) s(0, 1) (by decide),
          e s(0, 2) s(0, 3) (by decide), e s(1, 2) s(1, 3) (by decide), h.2.2]
    | one => exact fun F => by rw [Equiv.Perm.coe_one, Sym2.map_id]; rfl
    | mul σ τ _ _ hσ hτ =>
      exact fun F => by rw [Equiv.Perm.coe_mul, Sym2.map_comp, ← Function.comp_assoc, hτ, hσ]
  obtain ⟨F, rfl⟩ : ∃ F : Sym2 (Fin 4) → ℕ, f = fun e => F e.1 :=
    ⟨fun e => if h : e.IsDiag then 0 else f ⟨e, h⟩, funext fun e => by simp [e.2]⟩
  have h : (fun e : TetrahedronEdge => F e.1) ∘ p = fun e => (F ∘ Sym2.map σ) e.1 :=
    funext fun e => congrArg F (hp e)
  rw [h]
  exact (hW _).symm.trans ((key σ F).trans (hW F))

end LinkShadow
