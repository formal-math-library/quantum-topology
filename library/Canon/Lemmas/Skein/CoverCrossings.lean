/-
Finiteness of the crossings of bands in general position modulo a discrete horizontal lattice.
-/
import Canon.Lemmas.Diagram.DoublePoints
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Skein.CoverRegular

/-!
# The crossings of curves in general position modulo a lattice

For curves of `ℝ³` in general position modulo a subgroup `Γ` of horizontal vectors
(`Skein.IsRegularMod`), a crossing is a pair of parameter points whose points on the curves are
distinct modulo `Γ` and have the same vertical projection modulo `Γ`.  If `Γ` is discrete and the
curves are closed modulo `Γ` and embedded modulo `Γ`, the crossings with parameters in a period
are finite in number: a crossing is isolated among the crossings, by transversality, and no
crossings accumulate at a pair of parameters of one point, the shadows being immersed.

## Main definitions and results

* `Skein.crossingParamsMod Γ c i j`: the pairs of parameters of the crossings modulo `Γ` of the
  `i`-th and the `j`-th curve.
* `Skein.IsRegularMod.finite_crossingParamsMod`: finitely many of them have parameters in
  `[0, 1]`.
* `Skein.IsBandFamilyMod.finite_crossingParamsMod`: the same for the cores of a family of bands
  modulo `Γ`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

open Diagram

variable {Γ : AddSubgroup (EuclideanSpace ℝ (Fin 3))} {n : ℕ}
  {c : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The pairs of parameters `(s, t)` at which the `i`-th and the `j`-th curve of the family `c`
cross modulo the subgroup `Γ`: the points `c i s` and `c j t` have the same vertical projection
modulo `Γ` and are distinct modulo `Γ`. -/
def crossingParamsMod (Γ : AddSubgroup (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (c : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (i j : Fin n) : Set (ℝ × ℝ) :=
  {z | ∃ g ∈ Γ, vertProj (c i z.1) = vertProj (c j z.2 + g) ∧ c i z.1 ≠ c j z.2 + g}

/-- The norm of a horizontal vector is at most twice the norm of its vertical projection. -/
theorem norm_le_of_horizontal {g : EuclideanSpace ℝ (Fin 3)} (hg : g 2 = 0) :
    ‖g‖ ≤ 2 * ‖vertProj g‖ := by
  have h0 : |g 0| ≤ ‖vertProj g‖ := by
    have := PiLp.norm_apply_le (p := 2) (vertProj g) 0
    simpa [vertProj, Real.norm_eq_abs] using this
  have h1 : |g 1| ≤ ‖vertProj g‖ := by
    have := PiLp.norm_apply_le (p := 2) (vertProj g) 1
    simpa [vertProj, Real.norm_eq_abs] using this
  have h2 := Knot.RegularProjection.norm_le_sum_abs g
  rw [hg, abs_zero, add_zero] at h2
  linarith

/-- A curve which is closed modulo a subgroup: shifting the parameter by an integer changes the
point by an element of the subgroup. -/
theorem sub_mem_of_add_one_sub_mem {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hper : ∀ s, f (s + 1) - f s ∈ Γ) (k : ℤ) (s : ℝ) : f (s + k) - f s ∈ Γ := by
  have hnat : ∀ (m : ℕ) (x : ℝ), f (x + m) - f x ∈ Γ := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      have h1 : f (x + ((m + 1 : ℕ) : ℝ)) - f x =
          (f (x + m + 1) - f (x + m)) + (f (x + m) - f x) := by
        push_cast
        rw [← add_assoc]
        abel
      rw [h1]
      exact Γ.add_mem (hper _) (ih x)
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact_mod_cast hnat m s
  · have h1 := Γ.neg_mem (hnat m (s + ((-(m : ℤ) : ℤ) : ℝ)))
    have h2 : s + ((-(m : ℤ) : ℤ) : ℝ) + m = s := by
      push_cast
      ring
    rw [h2, neg_sub] at h1
    exact h1

/-- Near any pair of parameters there is at most one crossing modulo `Γ` of the `i`-th and the
`j`-th curve of a family in general position modulo a discrete subgroup `Γ` of horizontal
vectors, the curves being closed and embedded modulo `Γ`. -/
theorem IsRegularMod.exists_nhds_subsingleton_crossingParamsMod (hc : IsRegularMod Γ c)
    (hsm : ∀ i, ContDiff ℝ 1 (c i)) (hper : ∀ i s, c i (s + 1) - c i s ∈ Γ)
    (hΓ : ∀ g ∈ Γ, g 2 = 0) {ε : ℝ} (hε : 0 < ε) (hdisc : ∀ g ∈ Γ, g ≠ 0 → ε ≤ ‖g‖)
    (hinj : ∀ i j s t, c i s - c j t ∈ Γ → i = j ∧ ∃ k : ℤ, t = s + k) (i j : Fin n)
    (z₀ : ℝ × ℝ) : ∃ U ∈ 𝓝 z₀, (U ∩ crossingParamsMod Γ c i j).Subsingleton := by
  obtain ⟨himm, htrans, -⟩ := hc
  obtain ⟨s₀, t₀⟩ := z₀
  have hcont : ∀ i, Continuous (c i) := fun i => (hsm i).continuous
  have hsd : ∀ i t, HasStrictDerivAt (fun x => vertProj (c i x)) (vertProj (deriv (c i) t)) t := by
    intro i t
    exact vertProjL.hasStrictFDerivAt.comp_hasStrictDerivAt t
      ((hsm i).hasStrictDerivAt one_ne_zero)
  -- the lattice vector is locally constant
  have hD : Continuous fun z : ℝ × ℝ => vertProj (c i z.1 - c j z.2) :=
    vertProjL.continuous.comp
      (((hcont i).comp continuous_fst).sub ((hcont j).comp continuous_snd))
  set U₀ : Set (ℝ × ℝ) := (fun z : ℝ × ℝ => vertProj (c i z.1 - c j z.2)) ⁻¹'
    Metric.ball (vertProj (c i s₀ - c j t₀)) (ε / 4) with hU₀
  have hU₀mem : U₀ ∈ 𝓝 (s₀, t₀) :=
    hD.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
  have hvp : ∀ (z : ℝ × ℝ) (g : EuclideanSpace ℝ (Fin 3)),
      vertProj (c i z.1) = vertProj (c j z.2 + g) → vertProj (c i z.1 - c j z.2) = vertProj g := by
    intro z g h
    have h1 : vertProj (c i z.1 - c j z.2) = vertProjL (c i z.1) - vertProjL (c j z.2) :=
      map_sub vertProjL _ _
    have h2 : vertProj (c j z.2 + g) = vertProjL (c j z.2) + vertProjL g := map_add vertProjL _ _
    rw [h1, vertProjL_apply, h, h2]
    simp [vertProjL_apply]
  have huniq : ∀ z ∈ U₀, ∀ w ∈ U₀, ∀ g ∈ Γ, ∀ g' ∈ Γ,
      vertProj (c i z.1) = vertProj (c j z.2 + g) →
      vertProj (c i w.1) = vertProj (c j w.2 + g') → g = g' := by
    intro z hz w hw g hg g' hg' h h'
    by_contra hne
    have h1 : ε ≤ ‖g - g'‖ := hdisc _ (Γ.sub_mem hg hg') (sub_ne_zero.2 hne)
    have h2 : (g - g') 2 = 0 := hΓ _ (Γ.sub_mem hg hg')
    have h3 := norm_le_of_horizontal h2
    have h4 : vertProj (g - g') = vertProj g - vertProj g' := map_sub vertProjL _ _
    have hz' : dist (vertProj g) (vertProj (c i s₀ - c j t₀)) < ε / 4 := by
      rw [← hvp z g h]
      exact hz
    have hw' : dist (vertProj g') (vertProj (c i s₀ - c j t₀)) < ε / 4 := by
      rw [← hvp w g' h']
      exact hw
    have h5 : ‖vertProj g - vertProj g'‖ < ε / 2 := by
      rw [← dist_eq_norm]
      calc dist (vertProj g) (vertProj g')
          ≤ dist (vertProj g) (vertProj (c i s₀ - c j t₀)) +
            dist (vertProj g') (vertProj (c i s₀ - c j t₀)) := dist_triangle_right _ _ _
        _ < ε / 4 + ε / 4 := add_lt_add hz' hw'
        _ = ε / 2 := by ring
    rw [h4] at h3
    linarith
  by_cases hex : ∃ g ∈ Γ, vertProj (c i s₀) = vertProj (c j t₀ + g)
  · obtain ⟨g₀, hg₀, heq⟩ := hex
    have hz₀ : ((s₀, t₀) : ℝ × ℝ) ∈ U₀ := mem_of_mem_nhds hU₀mem
    by_cases hsame : c i s₀ = c j t₀ + g₀
    · -- the two parameters give the same point modulo the subgroup
      have h1 : c i s₀ - c j t₀ ∈ Γ := by
        rw [hsame, add_sub_cancel_left]
        exact hg₀
      obtain ⟨rfl, k, hk⟩ := hinj i j s₀ t₀ h1
      obtain ⟨V, hV, hVinj⟩ := exists_nhds_injOn_of_deriv_ne_zero (hsd i s₀) (himm i s₀)
      -- the difference of the points at `t` and `t - k` is locally constant
      have hh : Continuous fun t : ℝ => c i t - c i (t - k) :=
        (hcont i).sub ((hcont i).comp (continuous_id.sub continuous_const))
      have hW : (fun t : ℝ => c i t - c i (t - k)) ⁻¹'
          Metric.ball (c i t₀ - c i (t₀ - k)) ε ∈ 𝓝 t₀ :=
        hh.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
      have hmemΓ : ∀ t : ℝ, c i t - c i (t - k) ∈ Γ := by
        intro t
        have := sub_mem_of_add_one_sub_mem (hper i) k (t - k)
        rwa [sub_add_cancel] at this
      have hconst : ∀ t ∈ (fun t : ℝ => c i t - c i (t - k)) ⁻¹'
          Metric.ball (c i t₀ - c i (t₀ - k)) ε, c i t - c i (t - k) = c i t₀ - c i (t₀ - k) := by
        intro t ht
        by_contra hne
        have h2 := hdisc _ (Γ.sub_mem (hmemΓ t) (hmemΓ t₀)) (sub_ne_zero.2 hne)
        have h3 : dist (c i t - c i (t - k)) (c i t₀ - c i (t₀ - k)) < ε := ht
        rw [dist_eq_norm] at h3
        linarith
      have ht₀ : t₀ - k = s₀ := by linarith
      have hcontk : Continuous fun z : ℝ × ℝ => (z.1, z.2 - k) := by fun_prop
      have hU1 : (fun z : ℝ × ℝ => (z.1, z.2 - (k : ℝ))) ⁻¹' (V ×ˢ V) ∈ 𝓝 (s₀, t₀) := by
        refine hcontk.continuousAt.preimage_mem_nhds ?_
        simp only [ht₀]
        exact prod_mem_nhds hV hV
      have hU2 : (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' ((fun t : ℝ => c i t - c i (t - k)) ⁻¹'
          Metric.ball (c i t₀ - c i (t₀ - k)) ε) ∈ 𝓝 (s₀, t₀) :=
        continuous_snd.continuousAt.preimage_mem_nhds hW
      refine ⟨_, inter_mem (inter_mem hU₀mem hU1) hU2, ?_⟩
      rintro z ⟨⟨⟨hzU, hzV⟩, hzW⟩, g, hg, hz1, hz2⟩
      exfalso
      have hgg : g = g₀ := huniq z hzU _ hz₀ g hg g₀ hg₀ hz1 heq
      subst hgg
      have h5 : c i z.2 - c i (z.2 - k) = c i t₀ - c i (t₀ - k) := hconst z.2 hzW
      rw [ht₀, hsame, sub_add_cancel_left] at h5
      have h6 : c i z.2 + g = c i (z.2 - k) := by
        rw [← sub_eq_zero]
        have : c i z.2 + g - c i (z.2 - k) = (c i z.2 - c i (z.2 - k)) + g := by abel
        rw [this, h5, neg_add_cancel]
      rw [h6] at hz1 hz2
      exact hz2 (congrArg (c i) (hVinj hzV.1 hzV.2 hz1))
    · -- a crossing: transversality
      have hli := htrans i j s₀ t₀ g₀ hg₀ heq hsame
      have hsd' : HasStrictDerivAt (fun x => vertProj (c j x + g₀)) (vertProj (deriv (c j) t₀))
          t₀ := by
        have h1 : (fun x => vertProj (c j x + g₀)) = fun x => vertProj (c j x) + vertProj g₀ := by
          funext x
          exact map_add vertProjL _ _
        rw [h1]
        exact (hsd j t₀).add_const _
      obtain ⟨U, hU, hUs⟩ := exists_nhds_subsingleton_of_linearIndependent (hsd i s₀) hsd' hli
      refine ⟨_, inter_mem hU₀mem hU, ?_⟩
      rintro z ⟨⟨hzU₀, hzU⟩, g, hg, hz1, -⟩ w ⟨⟨hwU₀, hwU⟩, g', hg', hw1, -⟩
      have hgg : g = g₀ := huniq z hzU₀ _ hz₀ g hg g₀ hg₀ hz1 heq
      have hgg' : g' = g₀ := huniq w hwU₀ _ hz₀ g' hg' g₀ hg₀ hw1 heq
      subst hgg
      subst hgg'
      exact hUs z hzU w hwU hz1 hw1
  · -- no lattice vector at the base point: at most one nearby, and then transversality or
    -- nothing
    by_cases hex' : ∃ z ∈ U₀, ∃ g ∈ Γ, vertProj (c i z.1) = vertProj (c j z.2 + g)
    · obtain ⟨z₁, hz₁, g₁, hg₁, heq₁⟩ := hex'
      have hne : vertProj (c i s₀) ≠ vertProj (c j t₀ + g₁) := fun h => hex ⟨g₁, hg₁, h⟩
      have hcont2 : Continuous fun z : ℝ × ℝ => (vertProj (c i z.1), vertProj (c j z.2 + g₁)) :=
        (vertProjL.continuous.comp ((hcont i).comp continuous_fst)).prodMk
          (vertProjL.continuous.comp (((hcont j).comp continuous_snd).add continuous_const))
      have hopen : IsOpen {z : ℝ × ℝ | vertProj (c i z.1) ≠ vertProj (c j z.2 + g₁)} :=
        isOpen_ne_fun hcont2.fst hcont2.snd
      refine ⟨_, inter_mem hU₀mem (hopen.mem_nhds hne), ?_⟩
      rintro z ⟨⟨hzU₀, hz⟩, g, hg, hz1, -⟩
      exfalso
      have hgg : g = g₁ := huniq z hzU₀ z₁ hz₁ g hg g₁ hg₁ hz1 heq₁
      subst hgg
      exact hz hz1
    · refine ⟨U₀, hU₀mem, ?_⟩
      rintro z ⟨hzU₀, g, hg, hz1, -⟩
      exact absurd ⟨z, hzU₀, g, hg, hz1⟩ hex'

/-- **Finiteness of the crossings modulo a lattice.**  Curves of `ℝ³` in general position modulo
a discrete subgroup `Γ` of horizontal vectors, closed and embedded modulo `Γ`, have only
finitely many crossings modulo `Γ` with parameters in `[0, 1]`. -/
theorem IsRegularMod.finite_crossingParamsMod (hc : IsRegularMod Γ c)
    (hsm : ∀ i, ContDiff ℝ 1 (c i)) (hper : ∀ i s, c i (s + 1) - c i s ∈ Γ)
    (hΓ : ∀ g ∈ Γ, g 2 = 0) {ε : ℝ} (hε : 0 < ε) (hdisc : ∀ g ∈ Γ, g ≠ 0 → ε ≤ ‖g‖)
    (hinj : ∀ i j s t, c i s - c j t ∈ Γ → i = j ∧ ∃ k : ℤ, t = s + k) (i j : Fin n) :
    ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ crossingParamsMod Γ c i j).Finite := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  choose U hU hUs using
    hc.exists_nhds_subsingleton_crossingParamsMod hsm hper hΓ hε hdisc hinj i j
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover U (fun z _ => hU z)
  refine ((t.finite_toSet).biUnion fun z _ => (hUs z).finite).subset ?_
  rintro z ⟨hzK, hzA⟩
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (ht hzK)
  exact mem_iUnion₂.2 ⟨w, hw, hzw, hzA⟩

/-- **The crossings of a family of bands in general position.**  A family of bands modulo a
discrete subgroup `Γ` of horizontal vectors whose cores are in general position modulo `Γ` has
only finitely many crossings modulo `Γ` with parameters in `[0, 1]`. -/
theorem IsBandFamilyMod.finite_crossingParamsMod {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamilyMod Γ b) (hreg : IsRegularMod Γ fun i s => b i (s, 0))
    (hΓ : ∀ g ∈ Γ, g 2 = 0) {ε : ℝ} (hε : 0 < ε) (hdisc : ∀ g ∈ Γ, g ≠ 0 → ε ≤ ‖g‖)
    (i j : Fin n) :
    ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
      crossingParamsMod Γ (fun i s => b i (s, 0)) i j).Finite := by
  obtain ⟨hb1, hb2, -, hb4⟩ := hb
  refine hreg.finite_crossingParamsMod (fun i => ?_) (fun i s => hb2 i s 0) hΓ hε hdisc
    (fun i j s t h => ?_) i j
  · exact ((hb1 i).comp (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.2 le_top)
  · obtain ⟨hij, -, hk⟩ := hb4 i j s 0 t 0 (by simp) (by simp) h
    exact ⟨hij, hk⟩

end Skein
