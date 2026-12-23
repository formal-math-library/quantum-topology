/-
Tori that fix the zero section of the resolved conifold.
-/
import Canon.Lemmas.StatementNotions.GromovWitten.ConifoldSum

/-!
# Tori that fix the zero section of the resolved conifold

If the torus acts with the weight `0` on the tangent line of the zero section at its fixed points,
the formula of virtual localisation divides by zero, and its value is the default `0`.

## Main results

* `StatementNotions.GromovWitten.fixedIntegral_eq_zero`: this value.
-/

noncomputable section

open Finset FurtherTheory GromovWitten FurtherNotions FurtherNotions.FixedLocus

namespace StatementNotions.GromovWitten

/-- A vertex without marked points all of whose flags have the weight zero makes the integral over
the fixed locus zero. -/
theorem integral_eq_zero {V E : ℕ} (g : Fin V → ℕ) {w : Fin V → Fin 3 → ℂ}
    {ends : Fin E → Bool → Fin V × Fin 3} (l : Fin E → Fin 3 → ℤ) {d : Fin E → ℕ}
    {a : Fin V → List ℕ} {x : Fin V → List ℂ} {v : Fin V} (hv : branches w ends d x v ≠ [])
    (hz : ∀ y ∈ branches w ends d x v, y = 0) (ha : a v = []) : integral g w ends l d a x = 0 := by
  rw [integral_eq_prod_integral, prod_eq_zero (mem_univ v), mul_zero, zero_div]
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hv
  by_cases h : 2 < 2 * g v + (branches w ends d x v).length + (a v).length
  · rw [vertexClass_eq_zero _ (hz y hy ▸ hy) h, ZeroMemClass.coe_zero, map_zero]
  · obtain h0 : g v = 0 := by have := List.length_pos_of_mem hy; omega
    have hs : (branches w ends d x v).sum = 0 := List.sum_eq_zero hz
    rw [h0] at h ⊢
    rw [integral_vertexClass_point _ hv h, hs, inv_zero, ha]
    simp only [List.length_nil, add_zero]
    split_ifs <;> simp

/-- **A torus that fixes the zero section** gives the default value. -/
theorem fixedIntegral_eq_zero {u : Fin 3 → ℂ} (hu : u 2 = u 0 + u 1) (g : ℕ) {d : ℕ} (hd : 0 < d) :
    resolvedConifold.fixedIntegral u g (conifoldClass d) ![] ![] = 0 := by
  have hβ : conifoldClass d ≠ 0 := fun h =>
    hd.ne' (GopakumarVafa.conifoldClass_injective (h.trans (zero_nsmul _).symm))
  have hw (σ) : resolvedConifold.torusWeight u σ 1 = 0 := by
    have h : u = ![u 0, u 1, u 0 + u 1 + 0] := by
      funext i
      fin_cases i <;> simp [hu]
    rw [h, torusWeight_resolvedConifold]
    beta_reduce
    split_ifs <;> simp
  rw [ToricTriangulation.fixedIntegral, if_neg hβ]
  refine (finsum_congr fun Γ => sum_eq_zero fun p _ => mul_eq_zero_of_right _ ?_).trans finsum_zero
  rw [ToricTriangulation.LocalizationGraph.fixedIntegral]
  refine div_eq_zero_iff.2 (Or.inl (integral_eq_zero _ _
    (v := Γ.1.endVertex ⟨0, Γ.1.numEdges_pos⟩ false) ?_ ?_ rfl))
  · exact List.ne_nil_of_length_pos ((length_flags_pos Γ.1 _).trans_eq (List.length_map _).symm)
  · rintro y hy
    obtain ⟨h, -, rfl⟩ := List.mem_map.1 hy
    simp [endAxis_resolvedConifold, hw]

end StatementNotions.GromovWitten
