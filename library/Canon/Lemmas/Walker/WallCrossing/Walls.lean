/-
Wall-crossing for families of maps of representation spaces, from the irreducible meetings near the
reducible meetings that are not clean.
-/
import Canon.Lemmas.Walker.Stability.Pairs
import Canon.Lemmas.Walker.WallCrossing.ShellSum

/-!
# Wall-crossing as a sum over the walls

Let `f t` be a smooth family of injective maps from `Hom(G₁, SU(2))` to `Hom(Γ, SU(2))`, and `h`
such a map from `Hom(G₂, SU(2))`, which commute with conjugation.  A reducible meeting of `f t` and
`h` that is not clean is a *wall*: irreducible meetings can leave it or vanish in it.  If there are
no walls at the times `t₀` and `t₁`, the intersection numbers of the maps of irreducible classes at
these times differ by a sum over the walls in between.

## Main results

* `ComparisonTheorems.Walker.exists_cutoff`: a function that freezes the family.
* `ComparisonTheorems.Walker.exists_meeting_of_classes`: classes with the same image contain
  representations with the same image.
* `ComparisonTheorems.Walker.compactIntersectionNumber_eq_add_sum_of_walls`
-/

open Matrix SU2Rep Topology Filter Set Function Module
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

/-- There is a smooth function `ζ` with the value `t₁` up to `1` and the value `t₀` from `2` on,
which is strictly monotone in between, with a derivative that does not vanish. -/
theorem exists_cutoff (t₀ t₁ : ℝ) : ∃ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ ∧ (∀ r ≤ 1, ζ r = t₁) ∧
    (∀ r, 2 ≤ r → ζ r = t₀) ∧ (∀ r, ζ r ∈ uIcc t₀ t₁) ∧
      ∀ r ∈ Ioo (1 : ℝ) 2, ∃ d > 0, HasDerivAt ζ (d * (t₀ - t₁)) r := by
  refine ⟨fun r => t₁ + Real.smoothTransition (r - 1) * (t₀ - t₁), ?_, fun r hr => ?_,
    fun r hr => ?_, fun r => ?_, fun r hr => ?_⟩
  · exact contDiff_const.add ((Real.smoothTransition.contDiff.comp
      (contDiff_id.sub contDiff_const)).mul contDiff_const)
  · simp [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hr)]
  · simp [Real.smoothTransition.one_of_one_le (show 1 ≤ r - 1 by linarith)]
  · rw [uIcc_comm, ← segment_eq_uIcc]
    exact ⟨1 - Real.smoothTransition (r - 1), Real.smoothTransition (r - 1),
      sub_nonneg.2 (Real.smoothTransition.le_one _), Real.smoothTransition.nonneg _, by ring,
      by simp only [smul_eq_mul]; ring⟩
  · have h1 : ∀ x : ℝ, HasDerivAt expNegInvGlue ((x ^ 2)⁻¹ * expNegInvGlue x) x := fun x => by
      simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
    have hx : 0 < r - 1 := by linarith [hr.1]
    have hx' : 0 < 1 - (r - 1) := by linarith [hr.2]
    have h2 := ((h1 (r - 1)).div ((h1 (r - 1)).add ((h1 (1 - (r - 1))).comp (r - 1)
      ((hasDerivAt_id (r - 1)).const_sub 1))) (Real.smoothTransition.pos_denom (r - 1)).ne')
    refine ⟨_, ?_, ((h2.comp r ((hasDerivAt_id r).sub_const 1)).mul_const (t₀ - t₁)).const_add t₁⟩
    have hp := expNegInvGlue.pos_of_pos hx
    have hp' := expNegInvGlue.pos_of_pos hx'
    simp only [Function.comp_apply, Pi.add_apply, mul_one]
    refine div_pos (lt_of_lt_of_eq (b := (((r - 1) ^ 2)⁻¹ + ((1 - (r - 1)) ^ 2)⁻¹) *
      (expNegInvGlue (r - 1) * expNegInvGlue (1 - (r - 1)))) (by positivity) (by ring))
      (by positivity)

attribute [local instance] homTopology

variable {g : ℕ} {Γ G₁ G₂ κ : Type*} [Group Γ] [Group G₁] [Group G₂] [Fintype κ]
  [HasTraceCharts G₁ (3 * g - 3)] [HasTraceCharts G₂ (3 * g - 3)] [HasTraceCharts Γ (6 * g - 6)]
  {f : ℝ → (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {h : (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}

omit [Fintype κ] [HasTraceCharts G₁ (3 * g - 3)] [HasTraceCharts G₂ (3 * g - 3)]
  [HasTraceCharts Γ (6 * g - 6)] in
/-- Classes with the same image contain representations with the same image. -/
theorem exists_meeting_of_classes
    {φ : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hhc : ∀ k τ, h (conj k τ) = conj k (h τ)) {F : irreducibleLocus G₁ → irreducibleLocus Γ}
    {H : irreducibleLocus G₂ → irreducibleLocus Γ}
    (hF : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₁),
      (F ⟨RepSpace.mk σ, hσ⟩).1 = RepSpace.mk (φ σ))
    (hH : ∀ τ (hτ : RepSpace.mk τ ∈ irreducibleLocus G₂),
      (H ⟨RepSpace.mk τ, hτ⟩).1 = RepSpace.mk (h τ))
    {a : irreducibleLocus G₁} {b : irreducibleLocus G₂} (he : F a = H b) :
    ∃ σ τ, RepSpace.mk σ = a.1 ∧ RepSpace.mk τ = b.1 ∧ φ σ = h τ := by
  obtain ⟨a, σ, rfl, hσ⟩ := a
  obtain ⟨b, τ, rfl, hτ⟩ := b
  obtain ⟨k, hk⟩ := Quotient.exact
    ((hH τ _).symm.trans ((congrArg Subtype.val he.symm).trans (hF σ _)))
  exact ⟨σ, conj k τ, rfl, (Quotient.sound (s := conjSetoid G₂) ⟨k, rfl⟩).symm,
    hk.symm.trans (hhc k τ).symm⟩

/-- **Wall-crossing as a sum over the walls**: let the reducible meetings of `f t` and `h` be clean
at the times `t₀` and `t₁`, and let `σ i`, `τ i` be those that are not clean at some time between.
If the frozen family has near `σ i`, `τ i` one curve of irreducible meetings in the shell, with the
sign `s i`, then the intersection number at the time `t₁` is the sum of that at the time `t₀` and
the signs `s i`. -/
theorem compactIntersectionNumber_eq_add_sum_of_walls (x₁ : FreeGroupBasis (Fin g) G₁)
    (x₂ : FreeGroupBasis (Fin g) G₂) {y : κ → Γ} (hy : Surjective (FreeGroup.lift y))
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₁)
      (E : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ E ∧ ∀ t σ, E (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (f t σ γ).1 p q)
    (hh : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₂)
      (E : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ E ∧ ∀ t τ, E (t, fun i p q => (τ (δ i)).1 p q) = fun p q => (h τ γ).1 p q)
    (hfc : ∀ t k σ, f t (conj k σ) = conj k (f t σ)) (hhc : ∀ k τ, h (conj k τ) = conj k (h τ))
    (hfi : ∀ t, Injective (f t)) (hhi : Injective h)
    {F : ℝ × irreducibleLocus G₁ → irreducibleLocus Γ}
    {H : irreducibleLocus G₂ → irreducibleLocus Γ}
    (hF : ∀ t σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₁),
      (F (t, ⟨RepSpace.mk σ, hσ⟩)).1 = RepSpace.mk (f t σ))
    (hH : ∀ τ (hτ : RepSpace.mk τ ∈ irreducibleLocus G₂),
      (H ⟨RepSpace.mk τ, hτ⟩).1 = RepSpace.mk (h τ))
    {o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁)}
    {o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂)}
    {oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ)} {t₀ t₁ : ℝ}
    (hc : ∀ t ∈ ({t₀, t₁} : Set ℝ), ∀ σ τ, f t σ = h τ → ¬IsIrreducible σ →
      IsCleanPair (f t) h σ τ)
    {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζ₁ : ∀ r ≤ 1, ζ r = t₁) (hζ₂ : ∀ r, 2 ≤ r → ζ r = t₀)
    (hζI : ∀ r, ζ r ∈ uIcc t₀ t₁) {ι : Type*} [Fintype ι]
    {σ : ι → G₁ →* specialUnitaryGroup (Fin 2) ℂ} {τ : ι → G₂ →* specialUnitaryGroup (Fin 2) ℂ}
    (hσ : Injective fun i => RepSpace.mk (σ i))
    (hw : ∀ t ∈ uIcc t₀ t₁, ∀ ρ ψ, f t ρ = h ψ → ¬IsIrreducible ρ → ¬IsCleanPair (f t) h ρ ψ →
      ∃ i k, conj k ρ = σ i ∧ conj k ψ = τ i)
    {s : ι → ℤ} (hs : ∀ i, s i ≠ 0)
    (hloc : ∀ i, ∃ p : ℝ → irreducibleLocus G₁ × irreducibleLocus G₂,
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ 2 < commutatorDefect x₁ (p ε).1.1 ∧
        commutatorDefect x₁ (p ε).1.1 < 2 * ε ^ 2 ∧ Manifold.intersectionSign o₁ o₂ oS
          (fun a => F (ζ (commutatorDefect x₁ a.1 / ε ^ 2), a)) H (p ε).1 (p ε).2 = s i) ∧
      Tendsto (fun ε => ((p ε).1.1, (p ε).2.1)) (𝓝[>] 0)
        (𝓝 (RepSpace.mk (σ i), RepSpace.mk (τ i))) ∧
      ∀ (ε : ℕ → ℝ) (ρ : ℕ → G₁ →* specialUnitaryGroup (Fin 2) ℂ)
        (ψ : ℕ → G₂ →* specialUnitaryGroup (Fin 2) ℂ), Tendsto ε atTop (𝓝[>] 0) →
        Tendsto ρ atTop (𝓝 (σ i)) → Tendsto ψ atTop (𝓝 (τ i)) →
        (∀ n, ε n ^ 2 < commutatorDefect x₁ (RepSpace.mk (ρ n)) ∧
          commutatorDefect x₁ (RepSpace.mk (ρ n)) < 2 * ε n ^ 2 ∧
            f (ζ (commutatorDefect x₁ (RepSpace.mk (ρ n)) / ε n ^ 2)) (ρ n) = h (ψ n)) →
        ∃ n, RepSpace.mk (ρ n) = (p (ε n)).1.1 ∧ RepSpace.mk (ψ n) = (p (ε n)).2.1) :
    compactIntersectionNumber o₁ o₂ oS (fun a => F (t₁, a)) H =
      compactIntersectionNumber o₁ o₂ oS (fun a => F (t₀, a)) H + ∑ i, s i := by
  choose p hp hpc hpu using hloc
  refine compactIntersectionNumber_classes_eq_add_sum x₁ x₂ hf hh
    (fun t σ hσ => isIrreducible_of_eq (φ := id) (fun _ _ => rfl) (hfc t) injective_id rfl hσ)
    (fun τ hτ => isIrreducible_of_eq (φ := id) (fun _ _ => rfl) hhc injective_id rfl hτ) hhc hF hH
    (fun t ht ρ ψ hm hr => ?_) hζ hζ₁ hζ₂ hζI
    (c := fun i => (RepSpace.mk (σ i), RepSpace.mk (τ i)))
    (fun i j hij => hσ (congrArg Prod.fst hij)) hs hp hpc fun ε q x hε hq hx => ?_
  · have hρ : ¬IsIrreducible ρ := fun hρ => hr ⟨hρ, isIrreducible_of_eq (hfc t) hhc (hfi t) hm hρ⟩
    filter_upwards [(Continuous.prodMk_right t).tendsto (ρ, ψ) |>.eventually
      (eventually_not_isIrreducible_pair hf hh hfc (fun _ => hhc) hy x₁ x₂ hhi hm
        (hc t ht ρ ψ hm hρ) hρ)] with z hz hz0 hirr
    exact hz hz0 hirr.1
  · have : Countable G₁ := x₁.repr.injective.countable
    have : Countable G₂ := x₂.repr.injective.countable
    have := secondCountableTopology_hom (Γ := G₁)
    have := secondCountableTopology_hom (Γ := G₂)
    have := compactSpace_hom (Γ := G₁) isInducing_homTopology
    have := compactSpace_hom (Γ := G₂) isInducing_homTopology
    -- the meetings of classes come from meetings of representations
    choose ρ ψ hρ hψ hm using fun n => exists_meeting_of_classes (H := H)
      (F := fun a => F (ζ (commutatorDefect x₁ (q n).1.1 / ε n ^ 2), a)) hhc (hF _) hH (hq n).2.2
    obtain ⟨⟨t, ρ₀, ψ₀⟩, ht, φ, hφ, hlim⟩ := (isCompact_uIcc.prod isCompact_univ).tendsto_subseq
      (x := fun n => (ζ (commutatorDefect x₁ (q n).1.1 / ε n ^ 2), ρ n, ψ n))
      (s := uIcc t₀ t₁ ×ˢ univ) fun n => ⟨hζI _, trivial⟩
    have hρφ : Tendsto (fun n => ρ (φ n)) atTop (𝓝 ρ₀) :=
      ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
    have hψφ : Tendsto (fun n => ψ (φ n)) atTop (𝓝 ψ₀) :=
      ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
    -- they tend to a reducible meeting
    have hm₀ : f t ρ₀ = h ψ₀ := by
      have := t2Space_hom (Γ := Γ) isInducing_homTopology
      refine tendsto_nhds_unique (((continuous_of_smoothFamily hf).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).tendsto _ |>.comp hlim)
        ((((continuous_of_smoothFamily (f := fun _ => h) hh).comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).tendsto _ |>.comp hlim).congr
          fun n => (hm (φ n)).symm)
    have hr₀ : ¬IsIrreducible ρ₀ := fun hr => by
      refine (commutatorDefect_pos (closure_range_freeGroupBasis x₁)
        (mk_mem_irreducibleLocus_iff.2 hr)).not_ge ?_
      have h2 : Tendsto (fun n => 2 * ε (φ n) ^ 2) atTop (𝓝 (2 * 0 ^ 2)) :=
        (((tendsto_nhdsWithin_iff.1 hε).1.comp hφ.tendsto_atTop).pow 2).const_mul 2
      rw [zero_pow two_ne_zero, mul_zero] at h2
      exact le_of_tendsto_of_tendsto' ((((continuous_commutatorDefect x₁).comp
        continuous_repSpaceMk).tendsto ρ₀).comp hρφ) h2 fun n => by
          simpa [hρ] using (hq (φ n)).2.1.le
    -- which is not clean
    have hc₀ : ¬IsCleanPair (f t) h ρ₀ ψ₀ := fun hc₀ => by
      obtain ⟨n, hn⟩ := (hlim.eventually (eventually_not_isIrreducible_pair hf hh hfc (fun _ => hhc)
        hy x₁ x₂ hhi hm₀ hc₀ hr₀)).exists
      exact hn (hm (φ n)) (mk_mem_irreducibleLocus_iff.1 ((hρ (φ n)) ▸ (q (φ n)).1.2))
    obtain ⟨i, k, hi, hi'⟩ := hw t ht.1 ρ₀ ψ₀ hm₀ hr₀ hc₀
    have hk₁ : ∀ ρ : G₁ →* specialUnitaryGroup (Fin 2) ℂ,
        RepSpace.mk (conj k ρ) = RepSpace.mk ρ := fun ρ =>
      (Quotient.sound (s := conjSetoid G₁) ⟨k, rfl⟩).symm
    have hk₂ : ∀ ψ : G₂ →* specialUnitaryGroup (Fin 2) ℂ,
        RepSpace.mk (conj k ψ) = RepSpace.mk ψ := fun ψ =>
      (Quotient.sound (s := conjSetoid G₂) ⟨k, rfl⟩).symm
    have hkρ : Tendsto (fun n => conj k (ρ (φ n))) atTop (𝓝 (σ i)) := by
      rw [← hi]
      exact (((continuous_conj isInducing_homTopology).comp
        (Continuous.prodMk_right k)).tendsto ρ₀).comp hρφ
    have hkψ : Tendsto (fun n => conj k (ψ (φ n))) atTop (𝓝 (τ i)) := by
      rw [← hi']
      exact (((continuous_conj isInducing_homTopology).comp
        (Continuous.prodMk_right k)).tendsto ψ₀).comp hψφ
    obtain ⟨n, hn, hn'⟩ := hpu i (fun n => ε (φ n)) (fun n => conj k (ρ (φ n)))
      (fun n => conj k (ψ (φ n))) (hε.comp hφ.tendsto_atTop) hkρ hkψ fun n => by
        rw [hk₁, hρ, hfc, hhc, hm]
        exact ⟨(hq _).1, (hq _).2.1, rfl⟩
    exact ⟨φ n, i, Prod.ext (Subtype.ext ((hρ _).symm.trans ((hk₁ _).symm.trans hn)))
      (Subtype.ext ((hψ _).symm.trans ((hk₂ _).symm.trans hn')))⟩

end ComparisonTheorems.Walker
