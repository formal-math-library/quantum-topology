/-
Fields on the punctured strip that are uniformly totally real on the edges.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.TriangleRegularity
import Canon.Lemmas.Links5.Proofs.PuncturedStrip.Ends

/-!
# Uniformly totally real fields

A continuous field on the punctured strip that carries no non-zero real vector to a real one at any
point of the edges, nor in the limit at any end, does so with one constant.

## Main result

* `Links5.exists_edge_bound`: the uniform estimate on the edges.
-/

open Set Filter HeegaardFloer FloerAnalysis.Orientation
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured (puncturedStrip)
open FloerAnalysis.TorusChart (coordIm)
open FarFloer.ContactIndependence FarFloer.Signs

noncomputable section

namespace Links5

variable {C : Finset ℝ} {d : ℕ} {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- Far out at an end on whose edges the limit is totally real the field is so uniformly. -/
theorem eventually_edge_bound {a : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℤˣ}
    (hA : EndLimit A a σ) (ha : ∀ s, s = 0 ∨ s = 1 → ∀ v, coordIm d v = 0 →
      coordIm d (a s v) = 0 → v = 0) :
    ∀ᶠ k : ℝ in atTop, ∀ x ∈ strip, x.1 = 0 ∨ x.1 = 1 → k ≤ ((σ : ℤ) : ℝ) * x.2 → ∀ v,
      ‖v‖ ≤ k * (‖coordIm d v‖ + ‖coordIm d (A x v)‖) := by
  obtain ⟨δ₀, hδ₀, k₀, -, h₀⟩ := exists_injective_bound_near (coordIm d) (ha 0 (Or.inl rfl))
  obtain ⟨δ₁, hδ₁, k₁, -, h₁⟩ := exists_injective_bound_near (coordIm d) (ha 1 (Or.inr rfl))
  obtain ⟨R, hR⟩ := exists_norm_sub_le_of_convergesAtEnd hA.convergesAtEnd
    (half_pos (lt_min hδ₀ hδ₁))
  filter_upwards [eventually_ge_atTop k₀, eventually_ge_atTop k₁, eventually_ge_atTop R]
    with k hk₀ hk₁ hkR x hx he hxk v
  have h := (hR x hx (hkR.trans hxk)).trans_lt (half_lt_self (lt_min hδ₀ hδ₁))
  rcases he with e | e <;> rw [e] at h
  · exact (h₀ _ (h.trans_le (min_le_left _ _)) v).trans (by gcongr)
  · exact (h₁ _ (h.trans_le (min_le_right _ _)) v).trans (by gcongr)

/-- **A continuous field that is totally real on the edges and in the limits there is so
uniformly.** -/
theorem exists_edge_bound (hA : ContinuousOn A (puncturedStrip C))
    (hedge : ∀ x ∈ puncturedStrip C, x.1 = 0 ∨ x.1 = 1 → ∀ v, coordIm d v = 0 →
      coordIm d (A x v) = 0 → v = 0)
    (hends : ∀ σ : ℤˣ, ∃ a, EndLimit A a σ ∧ ∀ s, s = 0 ∨ s = 1 → ∀ v, coordIm d v = 0 →
      coordIm d (a s v) = 0 → v = 0)
    (hpunct : ∀ c ∈ C, ∃ a, EndLimit (A ∘ puncturePoint c) a (-1) ∧ ∀ s, s = 0 ∨ s = 1 → ∀ v,
      coordIm d v = 0 → coordIm d (a s v) = 0 → v = 0) :
    ∃ k : ℝ, ∀ x ∈ puncturedStrip C, x.1 = 0 ∨ x.1 = 1 → ∀ v,
      ‖v‖ ≤ k * (‖coordIm d v‖ + ‖coordIm d (A x v)‖) := by
  obtain ⟨a, ha, ha'⟩ := hends 1
  obtain ⟨b, hb, hb'⟩ := hends (-1)
  obtain ⟨s, h₁, h₂, h₃⟩ := ((eventually_edge_bound ha ha').and ((eventually_edge_bound hb hb').and
    ((Finset.eventually_all C).2 fun c hc => (hpunct c hc).elim fun a ha =>
      eventually_edge_bound ha.1 ha.2))).exists
  obtain ⟨K, hK, hKs, hcases⟩ := punctured_cases C s
  have hE : IsClosed {x : ℝ × ℝ | x.1 = 0 ∨ x.1 = 1} :=
    (isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq continuous_fst continuous_const)
  obtain ⟨U, -, hKU, k, -, hk⟩ := exists_isOpen_injective_bound (coordIm d) hA (hK.inter_right hE)
    (inter_subset_left.trans hKs) fun x hx => hedge x (hKs hx.1) hx.2
  refine ⟨max k s, fun x hx he v => ?_⟩
  rcases hcases x hx with h | h | ⟨c, hc, q, hq, hq0, hqs, rfl⟩
  · exact (hk x ⟨hKU ⟨h, he⟩, hx⟩ v).trans (by gcongr; exact le_max_left _ _)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right k s) (by positivity))
    rcases le_abs.1 h with h | h
    · exact h₁ x (Punctured.puncturedStrip_subset hx) he (by simpa using h) v
    · exact h₂ x (Punctured.puncturedStrip_subset hx) he (by simpa using h) v
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right k s) (by positivity))
    refine h₃ c hc q hq ?_ (by simp; linarith) v
    by_contra hcon
    have h := (cornerPoint_mem_openStrip (q := q) ⟨⟨hq.1.1.lt_of_ne fun e => hcon (Or.inl e.symm),
      hq.1.2.lt_of_ne fun e => hcon (Or.inr e)⟩, mem_univ _⟩ hq0).1
    exact he.elim h.1.ne' h.2.ne

end Links5

end
