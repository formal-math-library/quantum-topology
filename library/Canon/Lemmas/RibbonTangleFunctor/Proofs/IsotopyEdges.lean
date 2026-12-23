/-
Isotopies of ribbon tangles carry edges to edges.
-/
import Canon.Lemmas.RibbonTangleFunctor.EdgeMap
import Canon.Models.TangleStacking.JuxtapositionTangle
import Canon.Models.TangleStacking.SideMonotone

/-!
# Isotopies carry edges to edges

An isotopy of ribbon tangles may change the parameters of the components, but it keeps the edges
`s = 0`, their directions and their sides.  So the edge figure of the second tangle is the image of
that of the first one.

## Main results

* `RibbonTangle.edgeFigure_of_isotopy`
-/

open Set Topology RibbonGraphB TangleStacking
open scoped ContDiff unitInterval

noncomputable section

universe u

namespace ComparisonTheorems.RibbonTangleFunctor.RibbonTangle

open ComparisonTheorems.RibbonTangleFunctor

variable {V : Type u} {T T' : RibbonTangle V} {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- A map of space that carries a band to a band, with a change of parameters that fixes the two end
edges, carries the edge to the edge. -/
theorem carriesEdge_band {b : Fin T.bands} {b' : Fin T'.bands}
    (hl : T'.label (.inl b') = T.label (.inl b)) (hF : Differentiable ℝ F)
    (hF' : ∀ p, Function.Injective (fderiv ℝ F p)) (ρ : I × I ≃ₜ I × I)
    (h0 : ∀ s, ρ (0, s) = (0, s)) (h1 : ∀ s, ρ (1, s) = (1, s))
    (hρ : ∀ p, F (T.toFun (.inl (b, p))) = T'.toFun (.inl (b', ρ p))) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    CarriesEdge F T T' (.inl b) t (.inl b') (ρ (projIcc 0 1 zero_le_one t, 0)).1 := by
  have hside := fun t => (band_side_of_ends ρ h0 h1 t).1
  have hc : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  have hsurf : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, F (T.surf (.inl b) (t, s)) =
      T'.surf (.inl b') ((ρ (projIcc 0 1 zero_le_one t, projIcc 0 1 zero_le_one s)).1,
        (ρ (projIcc 0 1 zero_le_one t, projIcc 0 1 zero_le_one s)).2) := fun t ht s hs => by
    rw [T.surf_eq (T.mem_strip_of_mem ht hs), sheet, hρ,
      T'.surf_eq (T'.mem_strip_of_mem (Subtype.coe_prop _) (Subtype.coe_prop _)), sheet]
    simp
  have h00 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left zero_le_one
  refine carriesEdge_of_comp hl ht (T'.mem_strip_of_mem (Subtype.coe_prop _) ⟨le_rfl, zero_le_one⟩)
    (hF _) (hF' _) (q₁ := fun s => (ρ (projIcc 0 1 zero_le_one s, 0)).1)
    (q₂ := fun s => ((ρ (projIcc 0 1 zero_le_one t, projIcc 0 1 zero_le_one s)).1,
      (ρ (projIcc 0 1 zero_le_one t, projIcc 0 1 zero_le_one s)).2)) ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_
  · exact (continuous_subtype_val.comp (continuous_fst.comp (ρ.continuous.comp
      (hc.prodMk continuous_const)))).continuousWithinAt
  · exact ((side_strictMono ρ h0 h1 (Or.inl rfl)).monotone.comp
      (monotone_projIcc zero_le_one)).monotoneOn _
  · intro s hs
    have h2 := hsurf s hs 0 ⟨le_rfl, zero_le_one⟩
    rw [h00, hside] at h2
    exact h2
  · have h2 := ρ.continuous.comp (continuous_const.prodMk hc :
      Continuous fun s => (projIcc (0 : ℝ) 1 zero_le_one t, projIcc (0 : ℝ) 1 zero_le_one s))
    exact ((continuous_subtype_val.comp (continuous_fst.comp h2)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp h2))).continuousWithinAt
  · exact fun s _ => (Subtype.coe_prop (ρ (_, _)).2).1
  · simp only [h00]
    rw [hside]
    rfl
  · exact fun s hs => hsurf t ht s hs

/-- The angle of a change of parameters of an annulus increases along the edge. -/
theorem strictMono_angle (ρ : Circle × I ≃ₜ Circle × I) (h0 : ∀ z, (ρ (z, 0)).2 = 0)
    (Θ : C(ℝ × I, ℝ)) (hΘ : ∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s)))
    (hΘ' : ∀ s, Θ (2 * Real.pi, s) = Θ (0, s) + 2 * Real.pi) :
    StrictMono fun s : I => Θ (2 * Real.pi * s, 0) := by
  have hpi := Real.two_pi_pos
  have hc : Continuous fun s : I => Θ (2 * Real.pi * s, 0) := by fun_prop
  refine hc.strictMono_of_inj_boundedOrder ?_ ?_
  · show Θ (2 * Real.pi * ((0 : I) : ℝ), 0) ≤ Θ (2 * Real.pi * ((1 : I) : ℝ), 0)
    rw [Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one, hΘ']
    linarith
  · intro s s' h
    replace h : Θ (2 * Real.pi * s, 0) = Θ (2 * Real.pi * s', 0) := h
    have h1 : ρ (Circle.exp (2 * Real.pi * s), 0) = ρ (Circle.exp (2 * Real.pi * s'), 0) :=
      Prod.ext (by rw [hΘ, hΘ, h]) (by rw [h0, h0])
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst (ρ.injective h1))
    have h2 : (s : ℝ) = s' + m := by
      field_simp at hm
      linarith
    have hs := s.2
    have hs' := s'.2
    have h3 : |(m : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩
    have h4 : |m| ≤ 1 := by exact_mod_cast h3
    have h5 := abs_le.1 h4
    obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    · have e : (s : ℝ) = 0 ∧ (s' : ℝ) = 1 := by
        push_cast at h2
        constructor <;> linarith [hs.1, hs'.2]
      rw [e.1, e.2, mul_zero, mul_one, hΘ'] at h
      linarith
    · exact Subtype.ext (by simpa using h2)
    · have e : (s : ℝ) = 1 ∧ (s' : ℝ) = 0 := by
        push_cast at h2
        constructor <;> linarith [hs.2, hs'.1]
      rw [e.1, e.2, mul_zero, mul_one, hΘ'] at h
      linarith

/-- A map of space that carries an annulus to an annulus, with a change of parameters that keeps the
edge `s = 0` and turns once, carries the edge to the edge. -/
theorem carriesEdge_annulus {j : Fin T.annuli} {j' : Fin T'.annuli}
    (hl : T'.label (.inr j') = T.label (.inr j)) (hF : Differentiable ℝ F)
    (hF' : ∀ p, Function.Injective (fderiv ℝ F p)) (ρ : Circle × I ≃ₜ Circle × I)
    (h0 : ∀ z, (ρ (z, 0)).2 = 0) (Θ : C(ℝ × I, ℝ))
    (hΘ : ∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s)))
    (hΘ' : ∀ s, Θ (2 * Real.pi, s) = Θ (0, s) + 2 * Real.pi)
    (hρ : ∀ p, F (T.toFun (.inr (j, p))) = T'.toFun (.inr (j', ρ p))) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    CarriesEdge F T T' (.inr j) t (.inr j') (Θ (2 * Real.pi * t, 0) / (2 * Real.pi)) := by
  have hpi := Real.two_pi_pos
  have hc : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  have hsurf : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, F (T.surf (.inr j) (t, s)) =
      T'.surf (.inr j') (Θ (2 * Real.pi * t, projIcc 0 1 zero_le_one s) / (2 * Real.pi),
        (ρ (Circle.exp (2 * Real.pi * t), projIcc 0 1 zero_le_one s)).2) := fun t s hs => by
    rw [T.surf_eq (c := .inr j) (p := (t, s)) ⟨mem_univ _, hs⟩, sheet, hρ,
      T'.surf_eq (c := .inr j') ⟨mem_univ _, Subtype.coe_prop _⟩, sheet]
    simp only [mul_div_cancel₀ _ hpi.ne', ← hΘ, projIcc_val]
  have h00 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left zero_le_one
  refine carriesEdge_of_comp hl ht (T'.mem_strip_inr j' _)
    (hF _) (hF' _) (q₁ := fun s => Θ (2 * Real.pi * s, 0) / (2 * Real.pi))
    (q₂ := fun s => (Θ (2 * Real.pi * t, projIcc 0 1 zero_le_one s) / (2 * Real.pi),
      (ρ (Circle.exp (2 * Real.pi * t), projIcc 0 1 zero_le_one s)).2)) ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_
  · exact (by fun_prop : Continuous fun s : ℝ => Θ (2 * Real.pi * s, 0) / (2 * Real.pi)
      ).continuousWithinAt
  · intro s hs s' hs' hss
    exact div_le_div_of_nonneg_right ((strictMono_angle ρ h0 Θ hΘ hΘ').monotone
      (show (⟨s, hs⟩ : I) ≤ ⟨s', hs'⟩ from hss)) hpi.le
  · intro s hs
    have h2 := hsurf s 0 ⟨le_rfl, zero_le_one⟩
    rw [h00, h0] at h2
    exact h2
  · refine Continuous.continuousWithinAt ?_
    have h2 := ρ.continuous.comp (continuous_const.prodMk hc :
      Continuous fun s => (Circle.exp (2 * Real.pi * t), projIcc (0 : ℝ) 1 zero_le_one s))
    exact ((Θ.continuous.comp (continuous_const.prodMk hc)).div_const _).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp h2))
  · exact fun s _ => (Subtype.coe_prop (ρ (_, _)).2).1
  · simp only [h00]
    rw [h0]
    rfl
  · exact fun s hs => hsurf t s hs

/-- **Isotopies carry edges to edges.** -/
theorem edgeFigure_of_isotopy (hs : T.source = T'.source) (ht : T.target = T'.target)
    (hF : Differentiable ℝ F) (hF' : ∀ p, Function.Injective (fderiv ℝ F p)) {ε : ℝ} (hε : 0 < ε)
    (hfix : ∀ p : ℝ × ℝ × ℝ, p.2.2 < ε ∨ 1 - ε < p.2.2 → F p = p)
    (eb : Fin T.bands ≃ Fin T'.bands) (ea : Fin T.annuli ≃ Fin T'.annuli)
    (hl : ∀ c, T'.label (Sum.map eb ea c) = T.label c)
    {ρb : Fin T.bands → (I × I ≃ₜ I × I)} {ρa : Fin T.annuli → (Circle × I ≃ₜ Circle × I)}
    (hb : ∀ b p, F (T.toFun (.inl (b, p))) = T'.toFun (.inl (eb b, ρb b p)))
    (ha : ∀ j p, F (T.toFun (.inr (j, p))) = T'.toFun (.inr (ea j, ρa j p)))
    (hρ : ∀ j, (∀ z, (ρa j (z, 0)).2 = 0) ∧ ∃ Θ : C(ℝ × I, ℝ),
      (∀ θ s, (ρa j (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) ∧
        ∀ s, Θ (2 * Real.pi, s) = Θ (0, s) + 2 * Real.pi) :
    T'.edgeFigure = mapPoint F '' T.edgeFigure := by
  have hpi := Real.two_pi_pos
  have hband := reparam_band_sides hs ht hε hfix eb (fun b => hl (.inl b)) ρb hb
  have h := edgeFigure_eq (T' := T') (ι := Unit) (S := fun _ => T) (G := fun _ => F) ?_ ?_
  · exact h.trans (iUnion_const _)
  · rintro (b' | j') t' ht'
    · obtain ⟨b, rfl⟩ := eb.surjective b'
      obtain ⟨h0, h1, -⟩ := hband b
      let q : ℝ → ℝ := fun s => (ρb b (projIcc 0 1 zero_le_one s, 0)).1
      have hq : Continuous q := continuous_subtype_val.comp (continuous_fst.comp
        ((ρb b).continuous.comp (continuous_projIcc.prodMk continuous_const)))
      obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hq.continuousOn
        (show t' ∈ Icc (q 0) (q 1) by simpa [q, h0, h1] using ht')
      have h2 := carriesEdge_band (F := F) (hl (.inl b)) hF hF' (ρb b) h0 h1 (hb b) ht
      refine ⟨(), .inl b, t, ht, ?_⟩
      rw [← he]
      exact h2
    · obtain ⟨j, rfl⟩ := ea.surjective j'
      obtain ⟨h0, Θ, hΘ, hΘ'⟩ := hρ j
      let q : ℝ → ℝ := fun s => Θ (2 * Real.pi * s, 0) / (2 * Real.pi)
      have hq : Continuous q := by
        show Continuous fun s : ℝ => Θ (2 * Real.pi * s, 0) / (2 * Real.pi)
        fun_prop
      have hq1 : q 1 = q 0 + 1 := by
        simp only [q, mul_one, mul_zero, hΘ']
        field_simp
      obtain ⟨n, hn⟩ : ∃ n : ℤ, t' + n ∈ Icc (q 0) (q 1) := by
        refine ⟨⌈q 0 - t'⌉, ?_, ?_⟩
        · linarith [Int.le_ceil (q 0 - t')]
        · linarith [Int.ceil_lt_add_one (q 0 - t')]
      obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hq.continuousOn hn
      have h2 := (carriesEdge_annulus (F := F) (hl (.inr j)) hF hF' (ρa j) h0 Θ hΘ hΘ' (ha j) ht
        ).add_int (-n)
      refine ⟨(), .inr j, t, ht, ?_⟩
      have h3 : q t + ((-n : ℤ) : ℝ) = t' := by
        rw [he]
        push_cast
        ring
      rw [← h3]
      exact h2
  · rintro - (b | j) t ht
    · obtain ⟨h0, h1, -⟩ := hband b
      exact ⟨_, _, Subtype.coe_prop _,
        carriesEdge_band (F := F) (hl (.inl b)) hF hF' (ρb b) h0 h1 (hb b) ht⟩
    · obtain ⟨h0, Θ, hΘ, hΘ'⟩ := hρ j
      have h2 := (carriesEdge_annulus (F := F) (hl (.inr j)) hF hF' (ρa j) h0 Θ hΘ hΘ' (ha j) ht
        ).add_int (-⌊Θ (2 * Real.pi * t, 0) / (2 * Real.pi)⌋)
      refine ⟨_, _, ?_, h2⟩
      push_cast
      constructor
      · linarith [Int.floor_le (Θ (2 * Real.pi * t, 0) / (2 * Real.pi))]
      · linarith [Int.lt_floor_add_one (Θ (2 * Real.pi * t, 0) / (2 * Real.pi))]

end ComparisonTheorems.RibbonTangleFunctor.RibbonTangle
