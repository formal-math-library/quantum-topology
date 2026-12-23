/-
Isotopies of ribbon tangles from diffeomorphisms of the slab.
-/
import Canon.Lemmas.RibbonTangleFunctor.Sheets
import Canon.Lemmas.Manifold.SupportedFamily

/-!
# Isotopies of ribbon tangles from motions of the slab

A family of diffeomorphisms supported in the open slab that carries the components of a ribbon
tangle to those of another one, up to changes of the parameters along the cores, is an isotopy of
ribbon tangles.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.isotopic_of_supportedFamily`
-/

open Set Function Filter Topology
open scoped ContDiff unitInterval

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

open ComparisonTheorems.RibbonTangleFunctor

universe w

/-- Two embeddings with the same range differ by a homeomorphism. -/
theorem exists_homeomorph_of_range_eq {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Z} {g : Y → Z} (hf : IsEmbedding f) (hg : IsEmbedding g)
    (h : range f = range g) : ∃ e : X ≃ₜ Y, ∀ x, g (e x) = f x := by
  refine ⟨hf.toHomeomorph.trans ((Homeomorph.setCongr h).trans hg.toHomeomorph.symm), fun x => ?_⟩
  have h1 := hg.toHomeomorph.apply_symm_apply (Homeomorph.setCongr h (hf.toHomeomorph x))
  exact congrArg Subtype.val h1

/-- The open slab between the two levels. -/
def slab : Set (ℝ × ℝ × ℝ) := {p | p.2.2 ∈ Ioo 0 1}

/-- A family of diffeomorphisms supported in the open slab is the identity near the two levels. -/
theorem exists_eq_near_levels {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : Manifold.IsSupportedFamily slab Θ) :
    ∃ ε > 0, ∀ (t : ℝ) (p : ℝ × ℝ × ℝ), p.2.2 < ε ∨ 1 - ε < p.2.2 → Θ t p = p := by
  obtain ⟨-, -, -, C, hC, hCO, hid⟩ := hΘ
  obtain ⟨ε, hε, hCε⟩ := hC.exists_forall_le' (f := fun p : ℝ × ℝ × ℝ => min p.2.2 (1 - p.2.2))
    (by fun_prop) (a := 0) fun p hp => lt_min (hCO hp).1 (sub_pos.2 (hCO hp).2)
  refine ⟨ε, hε, fun t p hp => hid t p fun hpC => ?_⟩
  have := hCε p hpC
  rcases hp with hp | hp
  exacts [(this.trans (min_le_left _ _)).not_gt hp,
    (this.trans (min_le_right _ _)).not_gt (by linarith)]

/-- **Isotopies from motions of the slab.**  Let the colours of the components of `T` and `T'` agree
under the bijections `eb` and `ea`, and let a family of diffeomorphisms supported in the open slab
carry the components of `T` to those of `T'`, where the parameter along the core of the component
`c` is changed by `r c`.  Then `T` and `T'` are isotopic. -/
theorem isotopic_of_supportedFamily {Lab : Type w} {T T' : RibbonTangle Lab}
    (hs : T.source = T'.source) (ht : T.target = T'.target)
    {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΘ : Manifold.IsSupportedFamily slab Θ)
    (eb : Fin T.bands ≃ Fin T'.bands) (ea : Fin T.annuli ≃ Fin T'.annuli)
    (hl : ∀ c, T'.label (Sum.map eb ea c) = T.label c)
    {r : Fin T.bands ⊕ Fin T.annuli → ℝ → ℝ} (hr : ∀ c, Continuous (r c))
    (hrb : ∀ b, r (.inl b) 0 = 0 ∧ r (.inl b) 1 = 1)
    (hra : ∀ j t, r (.inr j) (t + 1) = r (.inr j) t + 1)
    (h : ∀ c, ∀ x ∈ square,
      Θ 1 (T.sheet c x) = T'.sheet (Sum.map eb ea c) (r c x.1, x.2)) :
    T.Isotopic T' := by
  have hΘe : IsEmbedding (Θ 1) := by
    obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
    exact IsEmbedding.of_leftInverse (fun x => (hinv 1 x).1) (hΘ'.contDiff 1).continuous
      (hΘ.contDiff 1).continuous
  have hb : ∀ b (p : I × I), Θ 1 (T.toFun (.inl (b, p))) =
      T'.toFun (.inl (eb b, projIcc 0 1 zero_le_one (r (.inl b) p.1), p.2)) := fun b p => by
    have h1 := h (.inl b) (p.1, p.2) ⟨p.1.2, p.2.2⟩
    simpa only [RibbonTangle.sheet, Sum.map_inl, projIcc_val] using h1
  have hra' : ∀ j t (k : ℤ), r (.inr j) (t + k) = r (.inr j) t + k := fun j t k => by
    have h1 : Periodic (fun t => r (.inr j) t - t) 1 := fun t => by
      simp only [hra]
      ring
    have h2 := h1.int_mul k t
    simp only [mul_one] at h2
    linarith
  have ha : ∀ j t (s : I), Θ 1 (T.toFun (.inr (j, Circle.exp (2 * Real.pi * t), s))) =
      T'.toFun (.inr (ea j, Circle.exp (2 * Real.pi * r (.inr j) t), s)) := fun j t s => by
    have h1 := h (.inr j) (Int.fract t, s) ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, s.2⟩
    simp only [RibbonTangle.sheet, Sum.map_inr, projIcc_val] at h1
    rwa [← exp_add_int _ ⌊t⌋, ← exp_add_int (r _ _) ⌊t⌋, ← hra', Int.fract_add_floor] at h1
  have hsurj : ∀ z : Circle, ∃ t, Circle.exp (2 * Real.pi * t) = z := fun z =>
    ⟨Complex.arg z / (2 * Real.pi), by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
  have hρb : ∀ b, ∃ ρ : I × I ≃ₜ I × I, ∀ p,
      T'.toFun (.inl (eb b, ρ p)) = Θ 1 (T.toFun (.inl (b, p))) := fun b => by
    refine exists_homeomorph_of_range_eq (f := fun p : I × I => Θ 1 (T.toFun (.inl (b, p))))
      (g := fun p : I × I => T'.toFun (.inl (eb b, p)))
      (hΘe.comp (T.isEmbedding.comp (IsEmbedding.inl.comp (isEmbedding_prodMkRight b))))
      (T'.isEmbedding.comp (IsEmbedding.inl.comp (isEmbedding_prodMkRight (eb b))))
      (Subset.antisymm ?_ ?_)
    · rintro _ ⟨p, rfl⟩
      exact ⟨_, (hb b p).symm⟩
    · rintro _ ⟨⟨u, s⟩, rfl⟩
      obtain ⟨t, ht, hu⟩ := intermediate_value_Icc zero_le_one (hr (.inl b)).continuousOn
        (show (u : ℝ) ∈ Icc (r (.inl b) 0) (r (.inl b) 1) by rw [(hrb b).1, (hrb b).2]; exact u.2)
      refine ⟨(⟨t, ht⟩, s), (hb b _).trans ?_⟩
      simp only [hu, projIcc_val]
  have hρa : ∀ j, ∃ ρ : Circle × I ≃ₜ Circle × I, ∀ p,
      T'.toFun (.inr (ea j, ρ p)) = Θ 1 (T.toFun (.inr (j, p))) := fun j => by
    refine exists_homeomorph_of_range_eq (f := fun p : Circle × I => Θ 1 (T.toFun (.inr (j, p))))
      (g := fun p : Circle × I => T'.toFun (.inr (ea j, p)))
      (hΘe.comp (T.isEmbedding.comp (IsEmbedding.inr.comp (isEmbedding_prodMkRight j))))
      (T'.isEmbedding.comp (IsEmbedding.inr.comp (isEmbedding_prodMkRight (ea j))))
      (Subset.antisymm ?_ ?_)
    · rintro _ ⟨⟨z, s⟩, rfl⟩
      obtain ⟨t, rfl⟩ := hsurj z
      exact ⟨_, (ha j t s).symm⟩
    · rintro _ ⟨⟨z, s⟩, rfl⟩
      obtain ⟨u, rfl⟩ := hsurj z
      have h1 : r (.inr j) 1 = r (.inr j) 0 + 1 := by rw [← hra, zero_add]
      obtain ⟨t, -, hu⟩ := intermediate_value_Icc zero_le_one (hr (.inr j)).continuousOn
        (show u + (-⌊u - r (.inr j) 0⌋ : ℤ) ∈ Icc (r (.inr j) 0) (r (.inr j) 1) by
          push_cast
          constructor <;> linarith [Int.floor_le (u - r (.inr j) 0),
            Int.lt_floor_add_one (u - r (.inr j) 0)])
      refine ⟨(Circle.exp (2 * Real.pi * t), s), (ha j t s).trans ?_⟩
      simp only [hu, exp_add_int]
  choose ρb hρb using hρb
  choose ρa hρa using hρa
  have hρa' : ∀ j t (s : I), ρa j (Circle.exp (2 * Real.pi * t), s) =
      (Circle.exp (2 * Real.pi * r (.inr j) t), s) := fun j t s => by
    have h1 := T'.isEmbedding.injective ((hρa j _).trans (ha j t s))
    simpa using h1
  obtain ⟨ε, hε, hid⟩ := exists_eq_near_levels hΘ
  obtain ⟨h1, h2, ⟨Θ', h3, h4⟩, -⟩ := hΘ
  refine ⟨hs, ht, uncurry Θ, eb, ea, ρb, ρa, h1, fun t => ⟨Θ' t,
    h3.comp (contDiff_const.prodMk contDiff_id), fun p => (h4 t p).1, fun p => (h4 t p).2⟩, h2,
    ⟨ε, hε, hid⟩, hl, fun b p => (hρb b p).symm, fun j p => (hρa j p).symm, fun j => ⟨fun z => ?_,
      ⟨fun x => 2 * Real.pi * r (.inr j) (x.1 / (2 * Real.pi)), ?_⟩, fun θ s => ?_, fun s => ?_⟩⟩
  · obtain ⟨t, rfl⟩ := hsurj z
    rw [hρa']
  · have := hr (.inr j)
    fun_prop
  · have := hρa' j (θ / (2 * Real.pi)) s
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne'] at this
    exact congrArg Prod.fst this
  · simp only [ContinuousMap.coe_mk, zero_div, div_self Real.two_pi_pos.ne']
    rw [← zero_add (1 : ℝ), hra, mul_add, mul_one]

end ComparisonTheorems.RibbonTangleFunctor

end
