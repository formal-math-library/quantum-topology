/-
Integrals over the fixed maps of degree one to the resolved conifold, for any torus.
-/
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.ToricInvariant.FixedIntegral
import Canon.Lemmas.StatementNotions.GromovWitten.ConifoldValues

/-!
# Maps of degree one for any torus

In degree one the integral over the maps to the resolved conifold that a torus fixes is a sum over
the genera of the two contracted curves.  In genus zero and one it is the same number for all tori.

## Main results

* `StatementNotions.GromovWitten.fixedIntegral_degree_one`: this sum.
* `StatementNotions.GromovWitten.fixedIntegral_isomorphism`: its value in genus zero.
* `StatementNotions.GromovWitten.fixedIntegral_elliptic`: its value in genus one.
-/

noncomputable section

open Finset GromovWitten

namespace StatementNotions.GromovWitten

variable {u u' : Fin 3 → ℂ}

/-- The integral over the isomorphisms from a line with curves of genus `h 0` and `h 1` at the two
fixed points. -/
theorem fixedIntegral_coverGraph (hu : u 1 ≠ 0) (hu' : u' 1 ≠ 0) (h : Fin 2 → ℕ) (v : Fin 2)
    (c : Bool) :
    (coverGraph 1 one_pos h v c).fixedIntegral (fun σ => if (σ : ℕ) = 0 then u else u')
        (fun _ => []) =
      -(if c then (u' 1 ^ 2)⁻¹ else (u 1 ^ 2)⁻¹) *
        (markedVertexContribution (h 0) u (fun _ : Fin 1 => u 1) 0 *
          markedVertexContribution (h 1) u' (fun _ : Fin 1 => u' 1) 0) / 4 := by
  have hn : ∀ e : resolvedConifold.InteriorSide, e.normalDegree = (-1, -1) := fun e => by
    rcases GopakumarVafa.interiorSide_eq_or e with rfl | rfl <;> decide
  have he (t a b : ℂ) : edgeContribution t a b (-1) (-1) 1 = -(t ^ 2)⁻¹ := by
    simp [edgeContribution, lineBundleFactor, neg_div]
  have hone (h : ℕ) (u : Fin 3 → ℂ) (z : ℂ) : ∀ n, n = 1 →
      markedVertexContribution h u (fun _ : Fin n => z) 0 =
        markedVertexContribution h u (fun _ : Fin 1 => z) 0 := by
    rintro _ rfl
    rfl
  have hp (i : Fin 2) :
      (if (((coverGraph 1 one_pos h v c).place i : Fin 2) : ℕ) = 0 then u else u') =
        if i = v then u else u' :=
    if_congr ((show ∀ i v : Fin 2, ((i - v : Fin 2) : ℕ) = 0 ↔ i = v by decide) i v) rfl rfl
  have hv (i : Fin 2) : markedVertexContribution (h (i - v))
      (if (((coverGraph 1 one_pos h v c).place i : Fin 2) : ℕ) = 0 then u else u')
      (fun _ : Fin ((coverGraph 1 one_pos h v c).flags i).length =>
        (if (((coverGraph 1 one_pos h v c).place i : Fin 2) : ℕ) = 0 then u else u') 1 /
          ((1 : ℕ) : ℂ)) 0 =
      if i = v then markedVertexContribution (h 0) u (fun _ : Fin 1 => u 1) 0
      else markedVertexContribution (h 1) u' (fun _ : Fin 1 => u' 1) 0 := by
    rw [hone _ _ _ _ (by rw [flags_coverGraph one_pos h v c i, List.length_singleton]), hp,
      Nat.cast_one, div_one]
    by_cases hi : i = v
    · simp [hi]
    · simp [hi, (show ∀ i v : Fin 2, i ≠ v → i - v = 1 by decide) i v hi]
  have hprod (x y : ℂ) : ∏ i : Fin 2, (if i = v then x else y) = x * y := by
    fin_cases v <;> simp [mul_comm]
  rw [ToricTriangulation.LocalizationGraph.fixedIntegral_eq_graphTerm _ (fun e b => ?_)
    fun e i hi k hk => ?_]
  · refine (congrArg₂ (fun x y => x * y / _) (x' := -(if c then (u' 1 ^ 2)⁻¹ else (u 1 ^ 2)⁻¹))
      ((Fin.prod_univ_one _).trans ?_)
      ((prod_congr rfl fun i _ => hv i).trans (hprod _ _))).trans ?_
    · rw [hn]
      refine (he _ _ _).trans ?_
      cases c <;>
        simp [ToricTriangulation.LocalizationGraph.side, ToricTriangulation.InteriorSide.source]
    · change _ / ((Nat.factorial 2 * Nat.factorial 1 * 2 ^ 1 : ℕ) : ℂ) = _
      norm_num [Nat.factorial]
  · simp only
    split_ifs <;> assumption
  · simp only [hn, mem_Icc] at hk
    fin_cases i
    · exact (hi rfl).elim
    all_goals
      simp at hk
      omega

variable {t : ℂ} (ht : t ≠ 0) (a b : ℂ)
include ht

/-- **The integral over the fixed maps of degree one**, for any torus. -/
theorem fixedIntegral_degree_one (g : ℕ) :
    resolvedConifold.fixedIntegral ![a, b, a + b + t] g (conifoldClass 1) ![] ![] =
      -(t ^ 2)⁻¹ * ∑ q ∈ antidiagonal g,
        markedVertexContribution q.1 ![b, t, a] (fun _ : Fin 1 => t) 0 *
          markedVertexContribution q.2 ![a + t, -t, b + t] (fun _ : Fin 1 => -t) 0 := by
  have hβ : conifoldClass 1 ≠ 0 := fun h =>
    one_ne_zero (GopakumarVafa.conifoldClass_injective (h.trans (zero_nsmul _).symm))
  rw [ToricTriangulation.fixedIntegral, torusWeight_resolvedConifold, if_neg hβ]
  refine (finsum_congr fun Γ => ?_).trans ((finsum_coverGraph one_pos g (fun Γ => Γ.fixedIntegral
    (fun σ => if (σ : ℕ) = 0 then ![b, t, a] else ![a + t, -t, b + t]) fun _ => []) fun _ _ h h' =>
      (h' (numEdges_eq_one h)).elim).trans ?_)
  · simp
  · rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_congr rfl fun x _ => fixedIntegral_coverGraph (u := ![b, t, a])
      (u' := ![a + t, -t, b + t]) ht (neg_ne_zero.2 ht) ![q.1, q.2] x.1 x.2]
    simp
    ring

/-- In genus zero there are no contracted curves. -/
theorem fixedIntegral_isomorphism :
    resolvedConifold.fixedIntegral ![a, b, a + b + t] 0 (conifoldClass 1) ![] ![] = 1 := by
  rw [fixedIntegral_degree_one ht, Finset.Nat.antidiagonal_zero, sum_singleton, vertex_zero_one,
    vertex_zero_one]
  field_simp

/-- In genus one an elliptic curve is at one of the two fixed points. -/
theorem fixedIntegral_elliptic :
    resolvedConifold.fixedIntegral ![a, b, a + b + t] 1 (conifoldClass 1) ![] ![] = 1 / 12 := by
  rw [fixedIntegral_degree_one ht, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    sum_singleton, vertex_elliptic (w := ![b, t, a]) 1 ht rfl,
    vertex_elliptic (w := ![a + t, -t, b + t]) 1 (neg_ne_zero.2 ht) rfl, vertex_zero_one,
    vertex_zero_one, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl]
  simp
  field_simp
  ring

end StatementNotions.GromovWitten
