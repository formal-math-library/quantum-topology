/-
Surfaces in a symplectisation of a given class whose ends are given braids.
-/
import Canon.Lemmas.RefinedNotions.BraidIntersection.GivenEnds
import Canon.Lemmas.RefinedNotions.BraidIntersection.StandardBraids

/-!
# Surfaces with braid ends

Near its punctures a surface can be made the graph of any small braids over the covers of the orbits
at its ends.

## Main results

* `RefinedNotions.exists_isBraidEnd`: a braid that tends to a given end.
* `RefinedNotions.exists_forall_isBraidEnd`: surfaces with given braid ends.
* `RefinedNotions.exists_hasTotalLinking`: two surfaces whose ends are disjoint braids.
-/

open Complex EmbeddedContact Filter Manifold3 Set Topology
open scoped ContDiff Manifold Uniformity

noncomputable section

namespace RefinedNotions

/-- Far out a half-plane covers a punctured neighbourhood. -/
theorem nhdsNE_le_map_of_isEndCover {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] {p : D}
    {a : ℕ} {x₀ : ℝ} {R : ℂ → D} (hR : IsEndCover p a x₀ R) :
    𝓝[≠] p ≤ map R (comap re atTop) := by
  intro S hS
  obtain ⟨x, hx, h⟩ := ((eventually_ge_atTop x₀).and (eventually_forall_ge_atTop.2
    (eventually_comap.1 (mem_map.1 hS)))).exists
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨_, hR.mem_nhds hx, ?_⟩
  rintro z ⟨hz, hzp⟩
  obtain ⟨b, hb, rfl⟩ := hz.resolve_left hzp
  exact h _ (le_of_lt hb) b rfl

/-- Standard braids are smooth and small far out. -/
theorem contDiff_periodic_tendsto_exp {c : ℝ} {m : ℕ} {k : ℤ} (hc : 0 < c) (h : c * m = k) :
    ContDiff ℝ ∞ (fun b : ℂ => exp (-(2 * Real.pi * b * c))) ∧
      Function.Periodic (fun b : ℂ => exp (-(2 * Real.pi * b * c))) (m * I) ∧
        Tendsto (fun b : ℂ => exp (-(2 * Real.pi * b * c))) (comap re atTop) (𝓝 0) := by
  refine ⟨by fun_prop, fun b => exp_eq_exp_iff_exists_int.2 ⟨-k, ?_⟩, ?_⟩
  · have h1 : (c * m : ℂ) = k := by exact_mod_cast h
    push_cast
    linear_combination -(2 * Real.pi * I) * h1
  · refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have h1 (b : ℂ) : ‖exp (-(2 * Real.pi * b * c))‖ = Real.exp (-(2 * Real.pi * b.re * c)) := by
      simp [norm_exp]
    simp only [h1]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_comap.const_mul_atTop
      Real.two_pi_pos).atTop_mul_const hc)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {o : Manifold.Orientation (𝓡 3) M}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {u : Parametrisation M} {p : u.Domain} {σ : ℤˣ} {m : ℕ}
  {γ : ℝ → M} {T : ℝ} {Ψ : ℝ × ℂ → M}

/-- **A braid that tends to a given end.** -/
theorem exists_isBraidEnd [IsManifold 𝓘(ℂ) ω u.Domain] (hα : IsContactForm o α)
    (hγ : IsReebOrbit α γ T) (hΨ : IsOrbitTube α γ T Ψ) (h : u.IsEnd α p σ (range γ) m) {g : ℂ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hgp : Function.Periodic g (m * I))
    (hg0 : Tendsto g (comap re atTop) (𝓝 0)) :
    ∃ n : u.Domain → ℝ × M, (∃ x₀ R, IsBraidEnd T Ψ σ n p m x₀ R g) ∧
      (∀ᶠ z in 𝓝[≠] p, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ n z) ∧
      Tendsto (fun z => ((σ : ℤ) : ℝ) * (n z).1) (𝓝[≠] p) atTop ∧
      Tendsto (fun z => ((u.map z).2, (n z).2)) (𝓝[≠] p) (𝓝ˢ (diagonal M)) := by
  obtain ⟨hm, γ', T', c, hγ', hC, -, h1⟩ := h
  obtain ⟨rfl, d, hd⟩ := exists_shift hα hγ hγ' hC
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  obtain ⟨s₀, hE⟩ := exists_isEndCover_disc p
  set t₀ := -(((σ : ℤ) : ℝ) * (c + d) / (m * T'))
  have h2 : Ends.HasDecay 1 fun z : ℝ × ℝ => id z - (z + (0, 0)) := by
    simp only [id, Prod.mk_zero_zero, add_zero, sub_self]
    exact ⟨⟨0, contDiffOn_const⟩, fun n => by
      rw [iteratedFDeriv_fun_zero]
      exact Asymptotics.isBigO_zero _ _⟩
  obtain ⟨x₀, χ, hχ, hR⟩ := hE.exists_of_hasDecay one_pos h2 (s₁ := 0) (fun s t _ => by simp) hm t₀
  set R := fun b : ℂ => (chartAt ℂ p).symm (chartAt ℂ p p +
    exp (-(2 * Real.pi * ((χ b).1 + ((χ b).2 + t₀) * I))))
  have hper : Function.Periodic (fun b => tubePoint T' Ψ σ (b, g b)) (m * I) := fun b => by
    have h2 := tubePoint_sub_mul_I (T := T') (σ := σ) hΨ.map_add_one (b + m * I) (g b) m
    beta_reduce
    rw [hgp, ← h2, add_sub_cancel_right]
  have hn (z : u.Domain) : ∃ y, ∀ b : ℂ, x₀ < b.re → R b = z → y = tubePoint T' Ψ σ (b, g b) := by
    by_cases hz : ∃ b : ℂ, x₀ < b.re ∧ R b = z
    · obtain ⟨b, hb, rfl⟩ := hz
      refine ⟨tubePoint T' Ψ σ (b, g b), fun b' hb' h => ?_⟩
      obtain ⟨k, rfl⟩ := (hR.eq_iff hb hb').1 h.symm
      exact (hper.int_mul k b).symm
    · exact ⟨u.map z, fun b hb h => absurd ⟨b, hb, h⟩ hz⟩
  choose n hn using hn
  have hG : IsBraidEnd T' Ψ σ n p m x₀ R g :=
    ⟨hR, fun {b} hb => hn _ b hb rfl, fun _ => hg.contDiffAt, hgp, hg0⟩
  have hσ : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by exact_mod_cast Int.units_coe_mul_self σ
  have hσ' : ((σ : ℤ) : ℂ) * ((σ : ℤ) : ℂ) = 1 := by exact_mod_cast Int.units_coe_mul_self σ
  have hfar (x : ℝ) : ∀ᶠ b : ℂ in comap re atTop, x < b.re :=
    tendsto_comap.eventually (eventually_gt_atTop x)
  refine ⟨n, ⟨x₀, R, hG⟩, ?_, ?_, ?_⟩
  · refine nhdsNE_le_map_of_isEndCover hR ((hfar x₀).mono fun b hb => ?_)
    exact (hR.eventually_contMDiffAt hΨ.contMDiff hΨ.map_add_one (fun _ => hG.map_eq)
      (fun _ => hG.contDiffAt) hb).self_of_nhds
  · refine Tendsto.mono_left (tendsto_map'_iff.2 ?_) (nhdsNE_le_map_of_isEndCover hR)
    refine (tendsto_comap.const_mul_atTop hγ.1).congr' ((hfar x₀).mono fun b hb => ?_)
    simp only [Function.comp_apply, hn _ b hb rfl, tubePoint]
    rw [← mul_assoc, hσ, one_mul]
  · refine Tendsto.mono_left (tendsto_map'_iff.2 ?_) (nhdsNE_le_map_of_isEndCover hR)
    let := uniformSpaceOfCompactR1 (γ := M)
    have h3 : Tendsto (fun b : ℂ => ((u.map (R b)).2, Ψ ((σ : ℤ) * b.im, 0))) (comap re atTop)
        (𝓤 M) := fun V hV => mem_map.2 <| by
      have h4 : Tendsto (fun b : ℂ => Real.exp (-(2 * Real.pi * (b.re / m)))) (comap re atTop)
          (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_neg_atTop_nhds_zero.comp
            ((tendsto_comap.atTop_div_const hm0).const_mul_atTop Real.two_pi_pos),
              .of_forall fun b => Real.exp_pos _⟩
      filter_upwards [h4.eventually (h1 V (nhdsSet_diagonal_eq_uniformity (α := M) ▸ hV)),
        hfar x₀] with b hb hb0
      have h5 : (χ b).1 = b.re / m ∧ (χ b).2 = b.im / m := Prod.ext_iff.1 (hχ b hb0).2
      have h6 : u.endPoint p σ (Real.exp (-(2 * Real.pi * (b.re / m))),
          (σ : ℤ) * (b.im / m + t₀)) = R b := by
        have h7 : -((σ : ℤ) : ℂ) * (2 * Real.pi * ((σ : ℤ) * (b.im / m + t₀)) : ℝ) * I =
            -(2 * Real.pi * (b.im / m + t₀) * I) := by
          push_cast
          linear_combination -(2 * Real.pi * (b.im / m + t₀) * I) * hσ'
        simp only [Parametrisation.endPoint, R, h5]
        rw [h7, ofReal_exp, ← exp_add]
        congr 3
        push_cast
        ring
      have h7 := hb ((σ : ℤ) * (b.im / m + t₀))
      rw [h6, hd] at h7
      rw [mem_preimage, hΨ.map_zero]
      have h8 : m * T' * t₀ = -((σ : ℤ) * (c + d)) := by
        have := hγ.1.ne'
        simp only [t₀]
        field_simp
      have h9 : m * (b.im / m) = b.im := mul_div_cancel₀ _ hm0.ne'
      convert h7 using 3
      linear_combination -((σ : ℤ) * T') * h9 - (σ : ℤ) * h8 + (c + d) * hσ
    have h4 : Tendsto (fun b : ℂ => (Ψ ((σ : ℤ) * b.im, 0), Ψ ((σ : ℤ) * b.im, g b)))
        (comap re atTop) (𝓤 M) := fun V hV => mem_map.2 <| by
      have h5 : ∀ᶠ w : ℂ in 𝓝 0, ∀ θ ∈ Icc (0 : ℝ) 1, (Ψ (θ, 0), Ψ (θ, w)) ∈ V := by
        refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ => ?_
        have h6 : Continuous fun q : ℂ × ℝ => (Ψ (q.2, 0), Ψ (q.2, q.1)) :=
          (hΨ.contMDiff.continuous.comp (by fun_prop)).prodMk
            (hΨ.contMDiff.continuous.comp (by fun_prop))
        exact h6.continuousAt.eventually (nhds_le_uniformity _ hV)
      filter_upwards [hg0.eventually h5] with b hb
      have h6 (w : ℂ) : Ψ (Int.fract ((σ : ℤ) * b.im), w) = Ψ ((σ : ℤ) * b.im, w) := by
        have h7 : Function.Periodic (fun θ => Ψ (θ, w)) 1 := fun θ => hΨ.map_add_one θ w
        have h8 := h7.sub_int_mul_eq (x := (σ : ℤ) * b.im) ⌊(σ : ℤ) * b.im⌋
        rwa [mul_one] at h8
      have h7 := hb (Int.fract ((σ : ℤ) * b.im)) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      rwa [h6, h6] at h7
    rw [nhdsSet_diagonal_eq_uniformity]
    refine (h3.uniformity_trans h4).congr' ((hfar x₀).mono fun b hb => ?_)
    simp only [Function.comp_apply, hn _ b hb rfl, tubePoint]

/-- **Surfaces with given braid ends**: the class of a framed surface contains one whose ends are
given braids. -/
theorem exists_forall_isBraidEnd (hα : IsContactForm o α) (hu : IsFramedSurface α ψ u)
    {γ : Set M → ℝ → M} {T : Set M → ℝ} {Ψ : Set M → ℝ × ℂ → M}
    (hΨ : ∀ C ∈ reebOrbits α, IsFrameOn α ψ C →
      range (γ C) = C ∧ RefinedNotions.IsFramedTube α ψ (γ C) (T C) (Ψ C)) {g : ℕ → ℂ → ℂ}
    (hg : ∀ m, 0 < m → ContDiff ℝ ∞ (g m) ∧ Function.Periodic (g m) (m * I) ∧
      Tendsto (g m) (comap re atTop) (𝓝 0)) :
    ∃ f : u.Domain → ℝ × M, IsFramedSurface α ψ (u.withMap f) ∧ HaveSameClass α u (u.withMap f) ∧
      ∀ p ∈ u.punctures, ∀ σ C m, (u.withMap f).IsEnd α p σ C m →
        IsFrameOn α ψ C ∧ ∃ x₀ R, IsBraidEnd (T C) (Ψ C) σ f p m x₀ R (g m) := by
  obtain ⟨hu1, -, -, -, hue⟩ := id hu
  choose! σ C m hue using hue
  have h1 (p) (hp : p ∈ u.punctures) : ∃ n : u.Domain → ℝ × M,
      (∃ x₀ R, IsBraidEnd (T (C p)) (Ψ (C p)) (σ p) n p (m p) x₀ R (g (m p))) ∧
      (∀ᶠ z in 𝓝[≠] p, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ n z) ∧
      Tendsto (fun z => ((σ p : ℤ) : ℝ) * (n z).1) (𝓝[≠] p) atTop ∧
      Tendsto (fun z => ((u.map z).2, (n z).2)) (𝓝[≠] p) (𝓝ˢ (diagonal M)) := by
    obtain ⟨h1, h2, -⟩ := hue p hp
    obtain ⟨h3, h4, h5⟩ := hg _ h1.1
    obtain ⟨h6, h7⟩ := hΨ _ h1.mem_reebOrbits h2
    exact exists_isBraidEnd hα h7.isReebOrbit h7.isOrbitTube (h6.symm ▸ h1) h3 h4 h5
  have : Nonempty (u.Domain → ℝ × M) := ⟨u.map⟩
  choose! n hn hs hh hW using h1
  obtain ⟨f, hf, hc, hfn⟩ := exists_haveSameClass hα hu hs (fun p hp σ' C' m' h => by
    obtain ⟨rfl, -⟩ := (hue p hp).1.unique h
    exact hh p hp) hW
  refine ⟨f, hf, hc, fun p hp σ' C' m' h => ?_⟩
  obtain ⟨h1, h2⟩ := hfn p hp
  obtain ⟨rfl, rfl, rfl⟩ := (h2 _ _ _ (hue p hp).1).unique h
  obtain ⟨x₀, R, h3⟩ := hn p hp
  obtain ⟨x₁, h4⟩ := exists_isBraidEnd_of_eventually_eq h3 h1
  exact ⟨(hue p hp).2.1, x₁, R, h4⟩

/-- **Surfaces whose ends are disjoint braids**: the classes of two framed surfaces contain such
surfaces. -/
theorem exists_hasTotalLinking {v : Parametrisation M} (hα : IsContactForm o α)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hu : IsFramedSurface α ψ u) (hv : IsFramedSurface α ψ v) :
    ∃ (f : u.Domain → ℝ × M) (g : v.Domain → ℝ × M) (l : ℤ), IsFramedSurface α ψ (u.withMap f) ∧
      HaveSameClass α u (u.withMap f) ∧ IsFramedSurface α ψ (v.withMap g) ∧
      HaveSameClass α v (v.withMap g) ∧ HasTotalLinking α ψ (u.withMap f) (v.withMap g) l := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨u.map, v.map, 0, hu, .refl hu, hv, .refl hv, 0, fun p => isEmptyElim (u.map p).2,
      by simp⟩
  have h1 (C) (hC : C ∈ reebOrbits α) (h : IsFrameOn α ψ C) :
      ∃ (γ : ℝ → M) (T : ℝ) (Ψ : ℝ × ℂ → M), range γ = C ∧ RefinedNotions.IsFramedTube α ψ γ T Ψ := by
    obtain ⟨γ, T, hγ, rfl⟩ := hC
    obtain ⟨Ψ, hΨ⟩ := exists_isFramedTube hα hψ hγ h
    exact ⟨γ, T, Ψ, rfl, hΨ⟩
  choose! γ T Ψ hΨ using h1
  obtain ⟨f, hf, hfc, hfe⟩ := exists_forall_isBraidEnd hα hu hΨ
    (g := fun a b => exp (-(2 * Real.pi * b * (1 + 1 / a)))) fun a ha => by
      have h1 := contDiff_periodic_tendsto_exp (c := 1 + 1 / a) (k := a + 1) (by positivity) (by
        push_cast
        field_simp)
      push_cast at h1
      exact h1
  obtain ⟨g, hg, hgc, hge⟩ := exists_forall_isBraidEnd hα hv hΨ
    (g := fun a b => exp (-(2 * Real.pi * b / a))) fun a ha => by
      have h1 := contDiff_periodic_tendsto_exp (c := 1 / a) (k := 1) (by positivity) (by
        push_cast
        field_simp)
      push_cast at h1
      simpa [div_eq_mul_inv] using h1
  choose! σ C a hue using hf.2.2.2.2
  choose! σ' C' b hve using hg.2.2.2.2
  classical
  refine ⟨f, g, _, hf, hfc, hg, hgc, fun p p' => if σ p = σ' p' ∧ C p = C' p' then -a p else 0,
    fun p hp p' hp' σ₁ C₁ a₁ σ₂ C₂ a₂ h1 h2 => ?_, rfl⟩
  obtain ⟨rfl, rfl, rfl⟩ := (hue p hp).1.unique h1
  obtain ⟨rfl, rfl, rfl⟩ := (hve p' hp').1.unique h2
  refine ⟨fun h => ?_, fun h => if_neg h⟩
  beta_reduce
  rw [if_pos h, mul_neg]
  obtain ⟨h3, x₀, R, h4⟩ := hfe p hp _ _ _ h1
  obtain ⟨-, x₁, R', h5⟩ := hge p' hp' _ _ _ h2
  rw [← h.1, ← h.2] at h5
  obtain ⟨h6, h7⟩ := hΨ _ h1.mem_reebOrbits h3
  exact ⟨γ (C p), T (C p), Ψ (C p), max x₀ x₁, R, R', _, _, h6, h7, h4.mono (le_max_left _ _),
    h5.mono (le_max_right _ _), eventually_hasLinkingNumber_exp (σ p) h1.1 h2.1⟩

end RefinedNotions
