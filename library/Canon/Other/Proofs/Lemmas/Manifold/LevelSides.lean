import Canon.Other.Proofs.Lemmas.Manifold.SubmersionBoxes

/-!
# The sides of a line or a corner in a level

Near a point of a level where a further function vanishes independently, the two sides of its zero
line in the level are connected; where two further functions do, so are an open quadrant and the
outside of the closed one.

## Main results

* `Canon.exists_line_sides`
* `Canon.exists_quadrant_sides`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {h a b : M → ℝ} {y : M} {A rim : Set M}

private theorem convex_mul_pos (c : ℝ) : Convex ℝ {r : ℝ | 0 < c * r} :=
  (convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ c)

private theorem zero_mem_closure_mul_pos {c : ℝ} (hc : c ≠ 0) :
    (0 : ℝ) ∈ closure {r : ℝ | 0 < c * r} := by
  refine mem_closure_of_tendsto (f := fun t => t * c) (b := 𝓝[>] (0 : ℝ))
    (((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul c)).mono_left
      nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  show 0 < c * (t * c)
  nlinarith [mul_pos ht (mul_self_pos.2 hc)]

/-- The two sides of a regular zero line in a level are connected near each of its points. -/
theorem exists_line_sides (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h)
    (ha : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ a)
    (hs : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) (fun v => (h v, a v)) y)) {c : ℝ} (hc : c ≠ 0)
    (hloc : ∀ᶠ v in 𝓝 y, h v = 0 → (v ∈ A ↔ 0 < c * a v) ∧ (v ∈ rim ↔ a v = 0)) :
    ∃ V ∈ 𝓝 y, IsPreconnected ((V ∩ {v | h v = 0} ∩ A) \ rim) ∧
      IsPreconnected ((V ∩ {v | h v = 0} ∩ Aᶜ) \ rim) := by
  obtain ⟨W, hW, hyW, hWU, -, -, hbox⟩ := exists_submersion_box (hh.prodMk_space ha) hs hloc
  refine ⟨W, hW.mem_nhds hyW, ?_, ?_⟩
  · convert (hbox ({0} ×ˢ {r | 0 < c * r}) ((convex_singleton 0).prod (convex_mul_pos c))).1 using 1
    ext v
    refine ⟨fun ⟨⟨⟨hv, hv0⟩, hvA⟩, _⟩ => ⟨hv, hv0, (hWU hv hv0).1.1 hvA⟩,
      fun ⟨hv, hv0, hlt⟩ => ⟨⟨⟨hv, hv0⟩, (hWU hv hv0).1.2 hlt⟩, fun hr => ?_⟩⟩
    replace hlt : 0 < c * a v := hlt
    rw [(hWU hv hv0).2.1 hr, mul_zero] at hlt
    exact lt_irrefl _ hlt
  · convert (hbox ({0} ×ˢ {r | 0 < -c * r}) ((convex_singleton 0).prod (convex_mul_pos _))).1
      using 1
    ext v
    constructor
    · rintro ⟨⟨⟨hv, hv0⟩, hvA⟩, hvr⟩
      refine ⟨hv, hv0, show 0 < -c * a v from ?_⟩
      have h1 := not_lt.1 fun h' => hvA ((hWU hv hv0).1.2 h')
      have h2 : c * a v ≠ 0 := mul_ne_zero hc fun h' => hvr ((hWU hv hv0).2.2 h')
      linarith [lt_of_le_of_ne h1 h2]
    · rintro ⟨hv, hv0, hlt⟩
      have hlt' : c * a v < 0 := by linarith [show 0 < -c * a v from hlt]
      refine ⟨⟨⟨hv, hv0⟩, fun hvA => lt_asymm hlt' ((hWU hv hv0).1.1 hvA)⟩, fun hr => ?_⟩
      exact hlt'.ne (by rw [(hWU hv hv0).2.1 hr, mul_zero])

/-- An open quadrant of a level and the outside of the closed one are connected near its corner. -/
theorem exists_quadrant_sides (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h)
    (ha : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ a) (hb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ b)
    (hs : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun v => (h v, a v, b v)) y))
    (hy : h y = 0) (hya : a y = 0) (hyb : b y = 0) {σ τ : ℝ} (hσ : σ ≠ 0) (hτ : τ ≠ 0)
    (hloc : ∀ᶠ v in 𝓝 y, h v = 0 → (v ∈ A ↔ 0 < σ * a v ∧ 0 < τ * b v) ∧
      (v ∈ rim ↔ a v = 0 ∧ 0 ≤ τ * b v ∨ b v = 0 ∧ 0 ≤ σ * a v)) :
    ∃ V ∈ 𝓝 y, IsPreconnected ((V ∩ {v | h v = 0} ∩ A) \ rim) ∧
      IsPreconnected ((V ∩ {v | h v = 0} ∩ Aᶜ) \ rim) := by
  obtain ⟨W, hW, hyW, hWU, -, -, hbox⟩ :=
    exists_submersion_box (hh.prodMk_space (ha.prodMk_space hb)) hs hloc
  refine ⟨W, hW.mem_nhds hyW, ?_, ?_⟩
  · convert (hbox ({0} ×ˢ {r | 0 < σ * r} ×ˢ {r | 0 < τ * r})
      ((convex_singleton 0).prod ((convex_mul_pos σ).prod (convex_mul_pos τ)))).1 using 1
    ext v
    refine ⟨fun ⟨⟨⟨hv, hv0⟩, hvA⟩, _⟩ => ⟨hv, hv0, (hWU hv hv0).1.1 hvA⟩,
      fun ⟨hv, hv0, hvA⟩ => ⟨⟨⟨hv, hv0⟩, (hWU hv hv0).1.2 hvA⟩, fun hr => ?_⟩⟩
    rcases (hWU hv hv0).2.1 hr with h' | h'
    · exact (show 0 < σ * a v from hvA.1).ne' (by rw [h'.1, mul_zero])
    · exact (show 0 < τ * b v from hvA.2).ne' (by rw [h'.1, mul_zero])
  · obtain ⟨h₁, -⟩ := hbox ({0} ×ˢ {r | 0 < -σ * r} ×ˢ (univ : Set ℝ))
      ((convex_singleton 0).prod ((convex_mul_pos (-σ)).prod convex_univ))
    obtain ⟨h₂, -⟩ := hbox ({0} ×ˢ (univ : Set ℝ) ×ˢ {r | 0 < -τ * r})
      ((convex_singleton 0).prod (convex_univ.prod (convex_mul_pos (-τ))))
    obtain ⟨w, hwW, hw0, hwσ, hwτ⟩ := closure_nonempty_iff.1 ⟨y,
      (hbox ({0} ×ˢ {r | 0 < -σ * r} ×ˢ {r | 0 < -τ * r})
        ((convex_singleton 0).prod ((convex_mul_pos _).prod (convex_mul_pos _)))).2 y hyW (by
      rw [closure_prod_eq, closure_prod_eq, hy, hya, hyb]
      exact ⟨subset_closure rfl, zero_mem_closure_mul_pos (neg_ne_zero.2 hσ),
        zero_mem_closure_mul_pos (neg_ne_zero.2 hτ)⟩)⟩
    convert h₁.union w
      (show w ∈ W ∩ (fun v => (h v, a v, b v)) ⁻¹'
        ({0} ×ˢ {r : ℝ | 0 < -σ * r} ×ˢ (univ : Set ℝ)) from ⟨hwW, hw0, hwσ, mem_univ _⟩)
      (show w ∈ W ∩ (fun v => (h v, a v, b v)) ⁻¹'
        ({0} ×ˢ (univ : Set ℝ) ×ˢ {r : ℝ | 0 < -τ * r}) from ⟨hwW, hw0, mem_univ _, hwτ⟩) h₂
      using 1
    ext v
    constructor
    · rintro ⟨⟨⟨hv, hv0⟩, hvA⟩, hvr⟩
      by_contra hno
      simp only [mem_union, not_or] at hno
      have hv1 : 0 ≤ σ * a v := by
        by_contra! hlt
        exact hno.1 ⟨hv, hv0, show 0 < -σ * a v by linarith, mem_univ _⟩
      have hv2 : 0 ≤ τ * b v := by
        by_contra! hlt
        exact hno.2 ⟨hv, hv0, mem_univ _, show 0 < -τ * b v by linarith⟩
      rcases hv1.lt_or_eq with h1 | h1
      · rcases hv2.lt_or_eq with h2 | h2
        · exact hvA ((hWU hv hv0).1.2 ⟨h1, h2⟩)
        · exact hvr ((hWU hv hv0).2.2 (.inr ⟨(mul_eq_zero.1 h2.symm).resolve_left hτ, hv1⟩))
      · exact hvr ((hWU hv hv0).2.2 (.inl ⟨(mul_eq_zero.1 h1.symm).resolve_left hσ, hv2⟩))
    · rintro (⟨hv, hv0, hlt, -⟩ | ⟨hv, hv0, -, hlt⟩)
      · have hlt' : σ * a v < 0 := by linarith [show 0 < -σ * a v from hlt]
        refine ⟨⟨⟨hv, hv0⟩, fun hvA => lt_asymm hlt' ((hWU hv hv0).1.1 hvA).1⟩, fun hr => ?_⟩
        rcases (hWU hv hv0).2.1 hr with h' | h'
        exacts [hlt'.ne (by rw [h'.1, mul_zero]), hlt'.not_ge h'.2]
      · have hlt' : τ * b v < 0 := by linarith [show 0 < -τ * b v from hlt]
        refine ⟨⟨⟨hv, hv0⟩, fun hvA => lt_asymm hlt' ((hWU hv hv0).1.1 hvA).2⟩, fun hr => ?_⟩
        rcases (hWU hv hv0).2.1 hr with h' | h'
        exacts [hlt'.not_ge h'.2, hlt'.ne (by rw [h'.1, mul_zero])]

end Canon
