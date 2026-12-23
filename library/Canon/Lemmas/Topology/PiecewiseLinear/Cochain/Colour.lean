/-
The products of cochains of a complex whose vertices are coloured by five colours.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.CupForm

/-!
# Coloured complexes

If the colours are bijective on each 4-simplex, as the dimensions of the faces are in a derived
complex, the products of a cocycle with a cocycle of the pair need only be added up over the
listings in the order of the colours: the other orders give the same amount each.

## Main results

* `SimplicialCochain.colourSum`: the sum over the listings of one order of colours.
* `SimplicialCochain.cupSum_eq_colourSum`: the products are 120 times those of the increasing
  order.
-/

noncomputable section

open Finset Geometry Geometry.SimplicialComplex Equiv

namespace SimplicialCochain

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E}

/-- The products on the front and back triangles of the listings whose colours are in the order
`π`, weighted by the signs of `c`. -/
def colourSum (hK : K.faces.Finite) (c : (Fin 5 → E) → ℤ) (col : E → Fin 5) (π : Perm (Fin 5))
    (χ φ : (Fin 3 → E) → ℝ) : ℝ :=
  ∑ v ∈ listings 4 hK with col ∘ v = ⇑π, (c v : ℝ) * (χ ![v 0, v 1, v 2] * φ ![v 2, v 3, v 4])

variable {hK : K.faces.Finite} {col : E → Fin 5}
  (hcol : ∀ v : Fin 5 → E, K.IsOrderedFace v → Function.Injective (col ∘ v))
include hcol

/-- A function of a facet, cut down to the simplices of one order of colours, adds up to zero. -/
theorem sum_omit_of_colour (ω : K.Orientation 4) (π : Perm (Fin 5)) (j : Fin 5)
    (f : (Fin 4 → E) → ℝ) (hf : ∀ g, (K.boundary 4).IsOrderedFace g → f g = 0) :
    ∑ v ∈ listings 4 hK with col ∘ v = ⇑π, (ω.toFun v : ℝ) * f (v ∘ j.succAbove) = 0 := by
  classical
  have key := sum_omit hK ω j (fun g => if col ∘ g = ⇑π ∘ j.succAbove then f g else 0)
    fun g hg => by rw [hf g hg, ite_self]
  refine Eq.trans ?_ key
  rw [sum_filter]
  refine sum_congr rfl fun v hv => ?_
  have hiff : col ∘ (v ∘ j.succAbove) = ⇑π ∘ j.succAbove ↔ col ∘ v = ⇑π := by
    refine ⟨fun h => funext fun i => ?_, fun h => by rw [← h]; rfl⟩
    rcases Fin.eq_self_or_eq_succAbove j i with e | ⟨k, rfl⟩
    · rw [e]
      obtain ⟨l, hl⟩ :=
        Finite.injective_iff_surjective.1 (hcol v (mem_listings.1 hv)) (π j)
      rcases Fin.eq_self_or_eq_succAbove j l with e' | ⟨k, rfl⟩
      · rw [← hl, e']
      · exact absurd (π.injective ((congrFun h k).symm.trans hl)) (Fin.succAbove_ne j k)
    · exact congrFun h k
  simp only [hiff]
  split_ifs <;> simp

variable {ω : K.Orientation 4} {χ φ : (Fin 3 → E) → ℝ} (hχ : IsAlternating χ)
  (hχc : ∀ u, K.IsOrderedFace u → coboundary E 2 χ u = 0)
  (hφ : φ ∈ cocycles K (K.boundary 4) 2)
include hχ hχc hφ

/-- Exchanging two neighbouring colours keeps the sum. -/
theorem colourSum_mul_swap (π : Perm (Fin 5)) (i : Fin 4) :
    colourSum hK ω.toFun col (π * swap i.castSucc i.succ) χ φ =
      colourSum hK ω.toFun col π χ φ := by
  classical
  set s := swap i.castSucc i.succ with hs
  set P : (Fin 5 → E) → ℝ := fun v => χ ![v 0, v 1, v 2] * φ ![v 2, v 3, v 4] with hP
  have hre : colourSum hK ω.toFun col (π * s) χ φ =
      -∑ v ∈ listings 4 hK with col ∘ v = ⇑π, (ω.toFun v : ℝ) * P (v ∘ s) := by
    rw [colourSum, ← sum_neg_distrib]
    refine sum_nbij' (· ∘ ⇑s) (· ∘ ⇑s) (fun v hv => ?_) (fun v hv => ?_) (fun v _ => ?_)
      (fun v _ => ?_) fun v _ => ?_
    · simp only [mem_filter, mem_listings, isOrderedFace_comp_perm] at hv ⊢
      exact ⟨hv.1, by rw [← Function.comp_assoc, hv.2]; ext k; simp [s]⟩
    · simp only [mem_filter, mem_listings, isOrderedFace_comp_perm] at hv ⊢
      exact ⟨hv.1, by rw [← Function.comp_assoc, hv.2]; ext k; simp [s]⟩
    · ext k; simp [s]
    · ext k; simp [s]
    · rw [ω.toFun_comp_perm, Perm.sign_swap Fin.castSucc_lt_succ.ne]
      simp [hP, s, Function.comp_assoc, Function.comp_apply]
  rw [hre, neg_eq_iff_add_eq_zero, colourSum, ← sum_add_distrib]
  let f : (Fin 4 → E) → ℝ := fun g => χ ![g 0, g 1, g 2] * φ ![g 1, g 2, g 3]
  have hom : ∀ j : Fin 5, ∑ v ∈ listings 4 hK with col ∘ v = ⇑π,
      (ω.toFun v : ℝ) * f (v ∘ Fin.succAbove j) = 0 := fun j =>
    sum_omit_of_colour hcol ω π j f fun g hg => by
      refine mul_eq_zero_of_right _ (hφ.1.2.2 _ ?_)
      convert isOrderedFace_comp hg (Fin.succ_injective 3) using 1
      funext k; fin_cases k <;> rfl
  have hswap : ∀ {ψ : (Fin 3 → E) → ℝ}, IsAlternating ψ → ∀ x y z : E,
      ψ ![y, x, z] = -ψ ![x, y, z] ∧ ψ ![x, z, y] = -ψ ![x, y, z] := fun {ψ} hψ x y z =>
    ⟨by rw [show (![y, x, z] : Fin 3 → E) = ![x, y, z] ∘ swap (0 : Fin 3) 1 by
          funext k; fin_cases k <;> rfl, hψ, Perm.sign_swap (by decide)]
        simp,
      by
        rw [show (![x, z, y] : Fin 3 → E) = ![x, y, z] ∘ swap (1 : Fin 3) 2 by
          funext k; fin_cases k <;> rfl, hψ, Perm.sign_swap (by decide)]
        simp⟩
  have hcoc : ∀ {ψ : (Fin 3 → E) → ℝ}, (∀ u, K.IsOrderedFace u → coboundary E 2 ψ u = 0) →
      ∀ v : Fin 5 → E, K.IsOrderedFace v → ∀ e : Fin 4 → Fin 5, Function.Injective e →
        ψ ![v (e 1), v (e 2), v (e 3)] - ψ ![v (e 0), v (e 2), v (e 3)] +
          ψ ![v (e 0), v (e 1), v (e 3)] - ψ ![v (e 0), v (e 1), v (e 2)] = 0 := by
    intro ψ hψ v hv e he
    have h := hψ _ (isOrderedFace_comp hv he)
    rw [coboundary_apply, Fin.sum_univ_four,
      show (v ∘ e) ∘ (0 : Fin 4).succAbove = ![v (e 1), v (e 2), v (e 3)] by
        funext k; fin_cases k <;> rfl,
      show (v ∘ e) ∘ (1 : Fin 4).succAbove = ![v (e 0), v (e 2), v (e 3)] by
        funext k; fin_cases k <;> rfl,
      show (v ∘ e) ∘ (2 : Fin 4).succAbove = ![v (e 0), v (e 1), v (e 3)] by
        funext k; fin_cases k <;> rfl,
      show (v ∘ e) ∘ (3 : Fin 4).succAbove = ![v (e 0), v (e 1), v (e 2)] by
        funext k; fin_cases k <;> rfl] at h
    norm_num at h
    linarith
  have h0 := hom 0
  have h1 := hom 1
  have h3 := hom 3
  have h4 := hom 4
  simp only [f, Function.comp_apply, show (0 : Fin 5).succAbove = ![1, 2, 3, 4] by decide,
    show (1 : Fin 5).succAbove = ![0, 2, 3, 4] by decide,
    show (3 : Fin 5).succAbove = ![0, 1, 2, 4] by decide,
    show (4 : Fin 5).succAbove = ![0, 1, 2, 3] by decide, Matrix.cons_val] at h0 h1 h3 h4
  fin_cases i <;> simp only [hs, hP, Function.comp_apply, Fin.reduceFinMk, Fin.reduceCastSucc,
    Fin.reduceSucc, swap_apply_left, swap_apply_right]
  · refine sum_eq_zero fun v _ => ?_
    simp only [swap_apply_of_ne_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
    rw [(hswap hχ _ _ _).1]
    ring
  · rw [sum_congr rfl (g := fun v => (ω.toFun v : ℝ) * (χ ![v 0, v 1, v 2] * φ ![v 1, v 2, v 3]) -
      (ω.toFun v : ℝ) * (χ ![v 0, v 1, v 2] * φ ![v 1, v 2, v 4])) fun v hv => ?_,
      sum_sub_distrib, h4, h3, sub_zero]
    simp only [swap_apply_of_ne_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
    have h := hcoc hφ.2 v (mem_listings.1 (mem_filter.1 hv).1) ![1, 2, 3, 4] (by decide)
    simp only [Matrix.cons_val] at h
    rw [(hswap hχ _ _ _).2]
    linear_combination (ω.toFun v : ℝ) * χ ![v 0, v 1, v 2] * h
  · rw [sum_congr rfl (g := fun v => (ω.toFun v : ℝ) * (χ ![v 1, v 2, v 3] * φ ![v 2, v 3, v 4]) -
      (ω.toFun v : ℝ) * (χ ![v 0, v 2, v 3] * φ ![v 2, v 3, v 4])) fun v hv => ?_,
      sum_sub_distrib, h0, h1, sub_zero]
    simp only [swap_apply_of_ne_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
    have h := hcoc hχc v (mem_listings.1 (mem_filter.1 hv).1) ![0, 1, 2, 3] (by decide)
    simp only [Matrix.cons_val] at h
    rw [(hswap hφ.1.1 _ _ _).1]
    linear_combination -(ω.toFun v : ℝ) * φ ![v 2, v 3, v 4] * h
  · refine sum_eq_zero fun v _ => ?_
    simp only [swap_apply_of_ne_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
    rw [(hswap hφ.1.1 _ _ _).2]
    ring

/-- **Colours in order.** The products are 120 times those over the listings with the colours in
increasing order. -/
theorem cupSum_eq_colourSum :
    cupSum hK ω.toFun χ φ = 120 * colourSum hK ω.toFun col 1 χ φ := by
  classical
  have hconst : ∀ π : Perm (Fin 5), colourSum hK ω.toFun col π χ φ =
      colourSum hK ω.toFun col 1 χ φ := fun π => by
    have hmem : π ∈ Submonoid.closure
        (Set.range fun i : Fin 4 => swap i.castSucc i.succ) := by
      rw [Perm.mclosure_swap_castSucc_succ]; trivial
    suffices h : ∀ σ : Perm (Fin 5),
        colourSum hK ω.toFun col (σ * π) χ φ = colourSum hK ω.toFun col σ χ φ by
      simpa using h 1
    induction hmem using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact fun σ => colourSum_mul_swap hcol hχ hχc hφ σ i
    | one => simp
    | mul x y _ _ hx hy => exact fun σ => by rw [← mul_assoc, hy, hx]
  have e : cupSum hK ω.toFun χ φ = ∑ π : Perm (Fin 5), colourSum hK ω.toFun col π χ φ := by
    simp only [cupSum, colourSum, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v hv => ?_
    have hb : Function.Bijective (col ∘ v) :=
      Finite.injective_iff_bijective.1 (hcol v (mem_listings.1 hv))
    rw [sum_eq_single (Equiv.ofBijective _ hb) (fun π _ hπ => if_neg fun h => hπ ?_)
      (fun h => absurd (mem_univ _) h), if_pos (Equiv.coe_ofBijective _ hb).symm]
    exact Equiv.ext fun k => (congrFun h k).symm
  rw [e, sum_congr rfl fun π _ => hconst π, sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num [Nat.factorial]

end SimplicialCochain
