/-
The closed annulus: a gauge of the ends and the gauged end weights of the stated tangles whose
states are all `+` and of the radial arc.
-/
import Canon.Lemmas.Skein.AnnulusArc
import Canon.Lemmas.Skein.GaugedEndWeight
import Canon.Lemmas.Skein.PuncturedEndWeight

/-!
# A gauge of the ends of the closed annulus

The boundary of the annulus `[0, 1] × Circle` has two components, the circles over `0` and `1`.
The gauge `Skein.AnnulusArc.gauge` places all ends over the second circle above all ends over the
first.  Its gauged end weight is `0` or `1` on every stated tangle whose states are all `+`, and
`-2 ρ(1)² c₀` on the radial arc with the states `-`, `+`.

## Main definitions and statements

* `Skein.AnnulusArc.gauge`: the gauge.
* `Skein.AnnulusArc.gaugedEndWeight_eq_zero_or_one`: the weight of an all-plus tangle.
* `Skein.AnnulusArc.gaugedEndWeight_radialTangle`: the weight of the radial arc.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.AnnulusArc

/-- A gauge of the ends of the closed annulus: all ends over the circle `{1} × Circle` lie above
all ends over the circle `{0} × Circle`, and both signs are `1`. -/
def gauge :
    EndGauge (((𝓡∂ 1).prod (𝓡 1)).boundary (Icc (0 : ℝ) 1 × Circle)) where
  height p := 4 * (p.1.1 : ℝ) + Real.arctan p.2
  sign _ := 1
  continuousOn_height := by fun_prop
  height_lt_iff := by
    intro x hx y hy hcc t u
    have hxy : (x.1 : ℝ) = y.1 := by
      have hmem : y ∈ connectedComponentIn
          (((𝓡∂ 1).prod (𝓡 1)).boundary (Icc (0 : ℝ) 1 × Circle)) x := by
        rw [hcc]
        exact mem_connectedComponentIn hy
      have himg := isPreconnected_connectedComponentIn.image
        (fun z : Icc (0 : ℝ) 1 × Circle => (z.1 : ℝ))
        (continuous_subtype_val.comp continuous_fst).continuousOn
        (s := connectedComponentIn
          (((𝓡∂ 1).prod (𝓡 1)).boundary (Icc (0 : ℝ) 1 × Circle)) x)
      rcases (mem_boundary_iff x).1 hx with e | e <;> rcases (mem_boundary_iff y).1 hy with e' | e'
      · rw [e, e']
      · exfalso
        obtain ⟨z, hz, hz2⟩ := himg.Icc_subset ⟨x, mem_connectedComponentIn hx, e⟩ ⟨y, hmem, e'⟩
          (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)
        have := (mem_boundary_iff z).1 (connectedComponentIn_subset _ _ hz)
        simp only at hz2
        rw [hz2] at this
        norm_num at this
      · exfalso
        obtain ⟨z, hz, hz2⟩ := himg.Icc_subset ⟨y, hmem, e'⟩ ⟨x, mem_connectedComponentIn hx, e⟩
          (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)
        have := (mem_boundary_iff z).1 (connectedComponentIn_subset _ _ hz)
        simp only at hz2
        rw [hz2] at this
        norm_num at this
      · rw [e, e']
    simp only
    rw [hxy, add_lt_add_iff_left, Real.arctan_lt_arctan_iff]
  height_ne := by
    intro x hx y hy hcc t u h
    have hne : (x.1 : ℝ) ≠ y.1 := by
      intro e
      refine hcc (connectedComponentIn_eq ?_)
      have hc : IsPreconnected ({x.1} ×ˢ (univ : Set Circle)) :=
        isPreconnected_singleton.prod isPreconnected_univ
      have hsub : {x.1} ×ˢ (univ : Set Circle) ⊆
          ((𝓡∂ 1).prod (𝓡 1)).boundary (Icc (0 : ℝ) 1 × Circle) := by
        rintro z ⟨hz, -⟩
        rw [mem_singleton_iff] at hz
        rw [mem_boundary_iff, hz]
        exact (mem_boundary_iff x).1 hx
      exact hc.subset_connectedComponentIn ⟨rfl, mem_univ _⟩ hsub
        ⟨(Subtype.ext e).symm, mem_univ _⟩
    simp only at h
    have := Real.neg_pi_div_two_lt_arctan t
    have := Real.arctan_lt_pi_div_two t
    have := Real.neg_pi_div_two_lt_arctan u
    have := Real.arctan_lt_pi_div_two u
    have := Real.pi_le_four
    rcases (mem_boundary_iff x).1 hx with e | e <;> rcases (mem_boundary_iff y).1 hy with e' | e'
    · exact hne (e.trans e'.symm)
    · rw [e, e'] at h; linarith
    · rw [e, e'] at h; linarith
    · exact hne (e.trans e'.symm)
  sign_eq := fun _ _ _ _ _ => rfl

/-- The gauged end weight of a stated tangle of the annulus whose states are all `+` is `1` if it
has no ends and `0` otherwise: both ends of an arc then have the gauged label `1`. -/
theorem gaugedEndWeight_eq_zero_or_one {R : Type*} [CommRing R] (ρ : ℤˣ → R) (c₀ : R)
    (T : StatedTangle ((𝓡∂ 1).prod (𝓡 1))
      (((𝓡∂ 1).prod (𝓡 1)).boundary (Icc (0 : ℝ) 1 × Circle)) ℤˣ)
    (hT : ∀ l p, p ∈ T.1.2 l → l = 1) :
    T.gaugedEndWeight gauge ρ c₀ = 0 ∨ T.gaugedEndWeight gauge ρ c₀ = 1 := by
  obtain ⟨n, m, c, a, σ, hpar, hB, he⟩ := T.2
  rw [T.gaugedEndWeight_eq _ _ _ hpar hB he]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine Or.inr ?_
    rw [EndGauge.paramWeight, EndWeight.weight_zero, mul_one, EndGauge.endFactor]
    exact Finset.prod_eq_one fun e _ => e.1.elim0
  · refine Or.inl ?_
    have hσ : ∀ e : Fin m × Bool, σ e.1 e.2 = 1 := fun e => hT _ _ (by
      rw [he]
      exact mem_bandEnds_iff.2 ⟨e, rfl, 0, ⟨by norm_num, by norm_num⟩, rfl⟩ :
        a e.1 (endParam e.2, 0) ∈ T.1.2 (σ e.1 e.2))
    rw [EndGauge.paramWeight, EndWeight.weight, Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩)]
    · simp
    · simp [EndGauge.endLabel, gauge, hσ ⟨⟨0, hm⟩, false⟩, hσ ⟨⟨0, hm⟩, true⟩]

/-- The gauged end weight of the radial arc with the state `-` over the first circle and `+` over
the second is `-2 ρ(1)² c₀`. -/
theorem gaugedEndWeight_radialTangle {R : Type*} [CommRing R] (ρ : ℤˣ → R) (c₀ : R) :
    (radialTangle 0 0 1 one_pos (-1 : ℤˣ) 1).gaugedEndWeight gauge ρ c₀ =
      -2 * ρ 1 ^ 2 * c₀ := by
  rw [(radialTangle 0 0 1 one_pos (-1 : ℤˣ) 1).gaugedEndWeight_eq gauge _ _
      (isTangleParam_radialPath one_pos Fin.elim0) rfl
      (σ := fun _ b => bif b then 1 else -1) rfl,
    EndGauge.paramWeight, EndGauge.endFactor, Fintype.prod_prod_type, Fin.prod_univ_one,
    Fintype.prod_bool, EndWeight.weight_succ _ _ _ (fun e => e.1.elim0), EndWeight.weight_zero]
  simp [EndGauge.endHeight, EndGauge.endLabel, gauge, verticalBand, endParam, radialPath_fst_coe]
  ring

end Skein.AnnulusArc
