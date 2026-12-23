import Canon.Lemmas.StatementNotions.PLProducts.Intervals

/-!
# Stretching the fibres of products

The fibres of a product with an interval can be stretched piecewise linearly to the lengths given by
any piecewise-linear function that is positive outside the set where the product is pinched and zero
on this set.

## Main results

* `PLBlob.Manifold.exists_forall_le_mul`: a nonnegative piecewise-linear function on a manifold
  bounds, up to a factor, those that vanish with it.
* `PLBlob.IsIntervalProduct.exists_plHomeo`: the fibres are stretched.
-/

open Set Function PLTopology FurtherNotions.PinchedProducts
open scoped Manifold Topology

noncomputable section

namespace PLBlob

variable {k : ℕ}

/-- A nonnegative piecewise-linear function bounds, up to a factor, those that vanish with it. -/
theorem Manifold.exists_forall_le_mul (Y : Manifold k) {f g : (Fin Y.ambientDim → ℝ) → ℝ}
    (hf : IsPLOn f Y.carrier) (hg : IsPLOn g Y.carrier) (h0 : ∀ y ∈ Y.carrier, 0 ≤ f y)
    (h : ∀ y ∈ Y.carrier, f y = 0 → g y ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ Y.carrier, g y ≤ C * f y := by
  have key : ∃ C : ℝ, 0 < C ∧ ∀ y ∈ Y.carrier, y ∈ Y.carrier → g y ≤ C * f y := by
    refine Y.isCompact.induction_on (p := fun s => ∃ C : ℝ, 0 < C ∧ ∀ y ∈ s, y ∈ Y.carrier →
      g y ≤ C * f y) ⟨1, one_pos, fun _ h => h.elim⟩
      (fun s t hst ⟨C, hC, h⟩ => ⟨C, hC, fun y hy => h y (hst hy)⟩)
      (fun s t ⟨C, hC, hs⟩ ⟨D, hD, ht⟩ => ⟨max C D, lt_max_of_lt_left hC, fun y hy hyY => ?_⟩)
      fun y hy => ?_
    · rcases hy with hy | hy
      · exact (hs y hy hyY).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h0 y hyY))
      · exact (ht y hy hyY).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (h0 y hyY))
    obtain ⟨B, hBY, hB, ⟨e⟩⟩ := Y.isLocallyCube y hy
    obtain ⟨u, hu⟩ := exists_extension e.symm
    have hu' : IsPLOn u (cube k) := isPLOn_of_isCompact isCompact_Icc
      ((isPL_iff_isPLOn hu).1 e.symm.isPL)
    have huY : MapsTo u (cube k) Y.carrier := fun z hz => hu ⟨z, hz⟩ ▸ hBY (e.symm ⟨z, hz⟩).2
    obtain ⟨C, hC⟩ := (isPolytope_cube k).exists_forall_le_mul (hf.comp hu' huY) (hg.comp hu' huY)
      (fun z hz => h0 _ (huY hz)) fun z hz => h _ (huY hz)
    refine ⟨B, hB, max C 1, lt_max_of_lt_right one_pos, fun z hz hzY => ?_⟩
    have hz' := hC (e ⟨z, hz⟩) (e ⟨z, hz⟩).2
    simp only [comp_apply, hu, PLHomeo.symm_apply_apply] at hz'
    exact hz'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h0 z hzY))
  exact key.imp fun C hC => ⟨hC.1, fun y hy => hC.2 y hy hy⟩

/-- **The fibres of a product can be stretched** to the lengths given by any function that is
positive outside the set where the product is pinched and zero on this set. -/
theorem IsIntervalProduct.exists_plHomeo {Y : Manifold k} {E : Manifold (k + 1)} {P : Set Y}
    {π : E → Y} (h : IsIntervalProduct P π) {ψ : Y → ℝ} (hψ : PL.IsPLMap 𝓘(ℝ, ℝ) ψ)
    (hP : ∀ y ∈ P, ψ y = 0) (hP' : ∀ y ∉ P, 0 < ψ y) :
    ∃ e : PLHomeo E.carrier (regionBelow ψ), ∀ x, (e x).1.1 = π x := by
  obtain ⟨φ, hφ, hφP, hφP', e, he⟩ := h
  obtain ⟨f, hf⟩ := exists_extension fun y : Y => (⟨φ y, trivial⟩ : (univ : Set ℝ))
  obtain ⟨g, hg⟩ := exists_extension fun y : Y => (⟨ψ y, trivial⟩ : (univ : Set ℝ))
  have hfY := isPLOn_of_isCompact Y.isCompact ((isPL_iff_isPLOn hf).1 hφ)
  have hgY := isPLOn_of_isCompact Y.isCompact ((isPL_iff_isPLOn hg).1 hψ)
  have h0 (y : Y) : 0 ≤ f y ∧ 0 ≤ g y ∧ (f y = 0 ↔ g y = 0) := by
    rw [hf, hg]
    by_cases h : y ∈ P
    · simp [hφP y h, hP y h]
    · exact ⟨(hφP' y h).le, (hP' y h).le, by simp [(hφP' y h).ne', (hP' y h).ne']⟩
  obtain ⟨M, hM, hgf⟩ := Y.exists_forall_le_mul hfY hgY (fun y hy => (h0 ⟨y, hy⟩).1)
    fun y hy h => ((h0 ⟨y, hy⟩).2.2.1 h).le
  obtain ⟨D, hD, hfg⟩ := Y.exists_forall_le_mul hgY hfY (fun y hy => (h0 ⟨y, hy⟩).2.1)
    fun y hy h => ((h0 ⟨y, hy⟩).2.2.2 h).le
  have hfg (y) (hy : y ∈ Y.carrier) : D⁻¹ * f y ≤ g y := (inv_mul_le_iff₀ hD).2 (hfg y hy)
  have hmono (c d : ℝ) : StrictMono (stretch D⁻¹ M c d) := strictMono_stretch (inv_pos.2 hD) hM
  have hR {χ : Y → ℝ} {c : (Fin Y.ambientDim → ℝ) → ℝ} (hc : ∀ y : Y, c y = χ y) {y} {t : ℝ} :
      (y, t) ∈ regionBelow χ ↔ y ∈ Y.carrier ∧ t ∈ Icc 0 (c y) :=
    ⟨fun ⟨h, ht⟩ => ⟨h, hc ⟨y, h⟩ ▸ ht⟩, fun ⟨h, ht⟩ => ⟨h, hc ⟨y, h⟩ ▸ ht⟩⟩
  let s (p : regionBelow φ) : regionBelow ψ := ⟨(p.1.1, stretch D⁻¹ M (f p.1.1) (g p.1.1) p.1.2), by
    obtain ⟨hy, ht⟩ := (hR hf).1 p.2
    exact (hR hg).2 ⟨hy, (stretch_zero (hgf _ hy)).ge.trans ((hmono _ _).monotone ht.1),
      ((hmono _ _).monotone ht.2).trans (stretch_self (hfg _ hy)).le⟩⟩
  have h₁ : IsPLOn (AffineMap.fst : _ →ᵃ[ℝ] _) (regionBelow φ) := isPLOn_affine _ _
  have h₂ : IsPLOn (AffineMap.snd : _ →ᵃ[ℝ] _) (regionBelow φ) := isPLOn_affine _ _
  have hs : IsPL s :=
    (isPL_iff_isPLOn (f' := fun p => (p.1, stretch D⁻¹ M (f p.1) (g p.1) p.2)) fun _ => rfl).2
      fun _ _ => ⟨regionBelow φ, self_mem_nhdsWithin, h₁.prodMk (isPLOn_stretch
        (hfY.comp h₁ fun p hp => hp.fst) (hgY.comp h₁ fun p hp => hp.fst) h₂)⟩
  have hsi : Injective s := by
    rintro ⟨⟨y, t⟩, ht⟩ ⟨⟨z, u⟩, hu⟩ h
    obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
    exact Subtype.ext (Prod.ext rfl ((hmono _ _).injective h'))
  have hss : Surjective s := by
    rintro ⟨⟨y, u⟩, hu⟩
    obtain ⟨hy, hu'⟩ := (hR hg).1 hu
    obtain ⟨t, ht, hut⟩ := intermediate_value_Icc (h0 ⟨y, hy⟩).1
      (f := stretch D⁻¹ M (f y) (g y)) (by unfold stretch; fun_prop)
      (by rwa [stretch_zero (hgf y hy), stretch_self (hfg y hy)])
    exact ⟨⟨(y, t), (hR hf).2 ⟨hy, ht⟩⟩, Subtype.ext (Prod.ext rfl hut)⟩
  obtain ⟨e', he'⟩ := exists_plHomeo_range (hs.comp e.isPL) (hsi.comp (EquivLike.injective e))
  refine ⟨e'.trans (.ofEq ?_), fun x => (congrArg Prod.fst (he' x)).trans (he x)⟩
  rw [(hss.comp (EquivLike.surjective e)).range_eq, image_univ, Subtype.range_coe]

end PLBlob

end
