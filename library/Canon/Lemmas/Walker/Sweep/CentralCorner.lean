/-
Near a central representation, representations with all conditions but one are reducible.
-/
import Canon.Lemmas.SU2Rep.Invariant
import Canon.Lemmas.Walker.BaseCase.Count
import Canon.Lemmas.Walker.Perturbation.TwistNormal
import Canon.Lemmas.Walker.Sweep.CentralTwist

/-!
# The central corner

Let `f t` be a smooth family of maps from `Hom(G, SU(2))` to `Hom(Γ, SU(2))`, for a free group `G`,
that commutes with conjugation and restricts every reducible representation along `j : Γ → G`.  Let
`b k` be elements of `Γ` such that no homomorphism of `G` to the real numbers but the trivial one
kills all the elements `j (b k)`.  Then near the trivial representation the values of `f t σ` at the
elements `b k` determine `σ`.  If all these values but one are `1`, conjugation by the remaining one
changes none of them, so it fixes `σ`, and `σ` is reducible.  The same holds near every central
representation.

## Main results

* `ComparisonTheorems.Walker.Sweep.eventually_eq_of_forall_apply_eq`: the values determine the
  representation.
* `ComparisonTheorems.Walker.Sweep.eventually_not_isIrreducible_of_sq`: the central corner.
-/

open Matrix SU2Rep Topology Filter
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.Walker.Sweep

attribute [local instance] homTopology

/-- If the derivatives in `v` at `(t₀, v₀)` of functions `h w` of a parameter `t` and a vector `v`
have no common zero but `0`, the values of these functions determine the vector near `(t₀, v₀)`. -/
theorem eventually_eq_of_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {W : Type*} {h : W → ℝ × E → ℝ} {t₀ : ℝ} {v₀ : E}
    (hd : ∀ w, ContDiffAt ℝ 1 (h w) (t₀, v₀))
    (hinj : ∀ v : E, (∀ w, fderiv ℝ (h w) (t₀, v₀) (0, v) = 0) → v = 0) :
    ∀ᶠ z : ℝ × E × E in 𝓝 (t₀, v₀, v₀),
      (∀ w, h w (z.1, z.2.1) = h w (z.1, z.2.2)) → z.2.1 = z.2.2 := by
  obtain ⟨w, hw⟩ := SU2Rep.exists_fin_forall_eq_zero (fun w : W =>
    ((fderiv ℝ (h w) (t₀, v₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)).toLinearMap)
    fun v hv => hinj v hv
  let H : ℝ × E → Fin (Module.finrank ℝ E) → ℝ := fun z j => h (w j) z
  let H' : ℝ × E →L[ℝ] Fin (Module.finrank ℝ E) → ℝ :=
    ContinuousLinearMap.pi fun j => fderiv ℝ (h (w j)) (t₀, v₀)
  have hs : HasStrictFDerivAt H H' (t₀, v₀) :=
    hasStrictFDerivAt_pi.2 fun j => (hd (w j)).hasStrictFDerivAt (by simp)
  let L : E →L[ℝ] Fin (Module.finrank ℝ E) → ℝ := H'.comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hL : LinearMap.ker L.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    exact fun v hv => hw v fun j => congrFun hv j
  obtain ⟨K, hK, hanti⟩ := L.toLinearMap.exists_antilipschitzWith hL
  have htend : Tendsto (fun z : ℝ × E × E => ((z.1, z.2.1), (z.1, z.2.2))) (𝓝 (t₀, v₀, v₀))
      (𝓝 ((t₀, v₀), (t₀, v₀))) :=
    ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).tendsto' _ _ rfl
  have hK' : (0 : ℝ) < (2 * K)⁻¹ := by positivity
  filter_upwards [(hs.isLittleO.comp_tendsto htend).def hK'] with z hz heq
  have e : (z.1, z.2.1) - (z.1, z.2.2) = (0, z.2.1 - z.2.2) := by ext <;> simp
  have e1 : H (z.1, z.2.1) = H (z.1, z.2.2) := funext fun j => heq (w j)
  simp only [Function.comp_apply, e, e1, sub_self, zero_sub, norm_neg] at hz
  have h1 : ‖z.2.1 - z.2.2‖ ≤ K * ‖L (z.2.1 - z.2.2)‖ := by
    simpa [dist_eq_norm] using hanti.le_mul_dist (z.2.1 - z.2.2) 0
  have h2 : ‖L (z.2.1 - z.2.2)‖ ≤ (2 * K : ℝ)⁻¹ * ‖z.2.1 - z.2.2‖ := by
    refine hz.trans_eq ?_
    simp [Prod.norm_def]
  have h3 : ‖z.2.1 - z.2.2‖ ≤ ‖z.2.1 - z.2.2‖ / 2 := by
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 K.coe_nonneg).trans_eq ?_)
    have : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    field_simp
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))

variable {ι κ Γ G : Type*} [Fintype ι] [Group Γ] [Group G] (x : FreeGroupBasis ι G) {j : Γ →* G}
  {f : ℝ → (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
  (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G)
    (F : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
    ContDiff ℝ ∞ F ∧ ∀ t σ, F (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (f t σ γ).1 p q)
  (hred : ∀ t σ, ¬SU2Rep.IsIrreducible σ → f t σ = σ.comp j)
include x hf hred

/-- The derivative at the trivial representation of a smooth family of maps that restricts the
reducible representations is that of the restriction. -/
theorem fderiv_apply_nearTrivial (t₀ : ℝ) (γ : Γ) (p q : Fin 2) (ξ : ι × Fin 3 → ℝ) :
    fderiv ℝ (fun z : ℝ × (ι × Fin 3 → ℝ) => (f z.1 (nearTrivial x z.2) γ).1 p q) (t₀, 0) (0, ξ) =
      su2Mat (Multiplicative.toAdd (valueHom x (fun k => ξ (k, 0)) (j γ)))
        (Multiplicative.toAdd (valueHom x (fun k => ξ (k, 1)) (j γ)))
        (Multiplicative.toAdd (valueHom x (fun k => ξ (k, 2)) (j γ))) p q := by
  have hc : ContDiff ℝ ∞ fun z : ℝ × (ι × Fin 3 → ℝ) => (f z.1 (nearTrivial x z.2) γ).1 p q :=
    contDiffOn_univ.1 (contDiffOn_smoothFamily hf contDiff_fst.contDiffOn (fun δ p q =>
      ((contDiff_nearTrivial x δ p q).comp contDiff_snd).contDiffOn) γ p q)
  let A : Fin 3 → ℝ := fun i => Multiplicative.toAdd (valueHom x (fun k => ξ (k, i)) (j γ))
  have haxis : ∀ i : Fin 3, fderiv ℝ (fun z : ℝ × (ι × Fin 3 → ℝ) =>
      (f z.1 (nearTrivial x z.2) γ).1 p q) (t₀, 0) (0, onAxis i ξ) =
        su2Mat (if 0 = i then A 0 else 0) (if 1 = i then A 1 else 0) (if 2 = i then A 2 else 0)
          p q := by
    intro i
    refine fderiv_apply_eq_of_hasDerivAt_line (hc.differentiable (by simp) _) ?_
    have h1 := hasDerivAt_nearTrivial x (onAxis i ξ) (j γ) p q
    have h2 : ∀ l : Fin 3, Multiplicative.toAdd (valueHom x (fun k => onAxis i ξ (k, l)) (j γ)) =
        if l = i then A l else 0 := by
      intro l
      split_ifs with hli
      · simp only [onAxis, hli, if_true, A]
      · simp only [onAxis, hli, if_false, valueHom_zero, toAdd_one]
    rw [h2, h2, h2] at h1
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    have hs : f t₀ (nearTrivial x (s • onAxis i ξ)) = (nearTrivial x (s • onAxis i ξ)).comp j :=
      hred _ _ (not_isIrreducible_nearTrivial x i fun k l hli => by simp [onAxis, hli])
    simp [hs]
  have hsum : ((0 : ℝ), ξ) = (0, onAxis 0 ξ) + (0, onAxis 1 ξ) + (0, onAxis 2 ξ) := by
    simp only [Prod.mk_add_mk, add_zero, onAxis_add]
  rw [hsum, map_add, map_add, haxis, haxis, haxis, ← Matrix.add_apply, ← Matrix.add_apply,
    su2Mat_add, su2Mat_add]
  simp [A]

/-- **The values near the trivial representation.**  If no homomorphism of `G` to the real numbers
but the trivial one kills the elements `j (b k)`, the values of `f t σ` at the elements `b k`
determine the representation `σ` near the trivial one. -/
theorem eventually_eq_of_forall_apply_eq {b : κ → Γ}
    (hb : ∀ v : G →* Multiplicative ℝ, (∀ k, v (j (b k)) = 1) → v = 1) (t₀ : ℝ) :
    ∀ᶠ z : ℝ × (G →* specialUnitaryGroup (Fin 2) ℂ) × (G →* specialUnitaryGroup (Fin 2) ℂ) in
      𝓝 (t₀, 1, 1), (∀ k, f z.1 z.2.1 (b k) = f z.1 z.2.2 (b k)) → z.2.1 = z.2.2 := by
  let h : κ × Fin 2 × Fin 2 × (ℂ →L[ℝ] ℝ) → ℝ × (ι × Fin 3 → ℝ) → ℝ := fun w z =>
    w.2.2.2 ((f z.1 (nearTrivial x z.2) (b w.1)).1 w.2.1 w.2.2.1)
  have hc : ∀ γ p q, ContDiff ℝ ∞ fun z : ℝ × (ι × Fin 3 → ℝ) =>
      (f z.1 (nearTrivial x z.2) γ).1 p q := fun γ p q => contDiffOn_univ.1
    (contDiffOn_smoothFamily hf contDiff_fst.contDiffOn (fun δ p q =>
      ((contDiff_nearTrivial x δ p q).comp contDiff_snd).contDiffOn) γ p q)
  have hh : ∀ w, ContDiff ℝ ∞ (h w) := fun w => w.2.2.2.contDiff.comp (hc _ _ _)
  have key := eventually_eq_of_fderiv (h := h) (t₀ := t₀) (v₀ := 0)
    (fun w => (hh w).contDiffAt.of_le (by simp)) fun ξ hξ => ?_
  · obtain ⟨hx, he⟩ := tendsto_trivialChart x
    have ht : Tendsto (fun z : ℝ × (G →* specialUnitaryGroup (Fin 2) ℂ) ×
        (G →* specialUnitaryGroup (Fin 2) ℂ) => (z.1, trivialChart x z.2.1, trivialChart x z.2.2))
        (𝓝 (t₀, 1, 1)) (𝓝 (t₀, 0, 0)) := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact tendsto_fst.prodMk_nhds ((hx.comp (tendsto_fst.comp tendsto_snd)).prodMk_nhds
        (hx.comp (tendsto_snd.comp tendsto_snd)))
    have he' : ∀ᶠ z : ℝ × (G →* specialUnitaryGroup (Fin 2) ℂ) ×
        (G →* specialUnitaryGroup (Fin 2) ℂ) in 𝓝 (t₀, 1, 1),
          nearTrivial x (trivialChart x z.2.1) = z.2.1 ∧
            nearTrivial x (trivialChart x z.2.2) = z.2.2 := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact ((tendsto_fst.comp tendsto_snd).eventually he).and
        ((tendsto_snd.comp tendsto_snd).eventually he)
    filter_upwards [ht.eventually key, he'] with z hz ⟨e₁, e₂⟩ hval
    have h0 := hz fun w => by simp only [h, e₁, e₂, hval]
    rw [← e₁, h0, e₂]
  · have hA : ∀ k (i : Fin 3),
        Multiplicative.toAdd (valueHom x (fun l => ξ (l, i)) (j (b k))) = 0 := by
      intro k
      have hmat : su2Mat (Multiplicative.toAdd (valueHom x (fun l => ξ (l, 0)) (j (b k))))
          (Multiplicative.toAdd (valueHom x (fun l => ξ (l, 1)) (j (b k))))
          (Multiplicative.toAdd (valueHom x (fun l => ξ (l, 2)) (j (b k)))) = su2Mat 0 0 0 := by
        ext p q
        rw [← fderiv_apply_nearTrivial x hf hred t₀ (b k) p q ξ]
        have hφ : ∀ φ : ℂ →L[ℝ] ℝ, φ (fderiv ℝ (fun z : ℝ × (ι × Fin 3 → ℝ) =>
            (f z.1 (nearTrivial x z.2) (b k)).1 p q) (t₀, 0) (0, ξ)) = 0 := by
          intro φ
          have h1 := hξ (k, p, q, φ)
          have h2 := φ.hasFDerivAt.comp (t₀, (0 : ι × Fin 3 → ℝ))
            ((hc (b k) p q).differentiable (by simp) (t₀, 0)).hasFDerivAt
          have h3 := h2.fderiv
          simp only [h] at h1
          rw [show (fun z : ℝ × (ι × Fin 3 → ℝ) => φ ((f z.1 (nearTrivial x z.2) (b k)).1 p q)) =
            φ ∘ fun z => (f z.1 (nearTrivial x z.2) (b k)).1 p q from rfl, h3] at h1
          exact h1
        have h0 : su2Mat 0 0 0 p q = 0 := by
          fin_cases p <;> fin_cases q <;> simp [su2Mat]
        rw [h0]
        exact Complex.ext (hφ Complex.reCLM) (hφ Complex.imCLM)
      have h1 := congrArg su2Coord hmat
      rw [su2Coord_su2Mat, su2Coord_su2Mat] at h1
      intro i
      have h2 := congrFun h1 i
      fin_cases i <;> simpa using h2
    have hv : ∀ i : Fin 3, valueHom x (fun l => ξ (l, i)) = 1 := fun i => hb _ fun k => hA k i
    funext k
    have h1 := DFunLike.congr_fun (hv k.2) (x k.1)
    rw [valueHom_basis] at h1
    exact h1

/-- **The central corner.**  Near the trivial representation, if all the values of `f t σ` at the
elements `b k` but one are `1`, the representation `σ` is reducible. -/
theorem eventually_not_isIrreducible
    (hconj : ∀ t g σ, f t (SU2Rep.conj g σ) = SU2Rep.conj g (f t σ)) {b : κ → Γ}
    (hb : ∀ v : G →* Multiplicative ℝ, (∀ k, v (j (b k)) = 1) → v = 1) (i : κ) (t₀ : ℝ) :
    ∀ᶠ z : ℝ × (G →* specialUnitaryGroup (Fin 2) ℂ) in 𝓝 (t₀, 1),
      (∀ k, k ≠ i → f z.1 z.2 (b k) = 1) → ¬SU2Rep.IsIrreducible z.2 := by
  have hone : ∀ t, f t 1 = 1 := fun t => by
    refine (hred t 1 fun h => ?_).trans rfl
    obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute _).1 h
    exact hne rfl
  have hc : Continuous fun z : ℝ × (G →* specialUnitaryGroup (Fin 2) ℂ) => f z.1 z.2 (b i) :=
    (continuous_hom_apply (b i)).comp (continuous_of_smoothFamily hf)
  have hc' : Continuous fun z : ℝ × (G →* specialUnitaryGroup (Fin 2) ℂ) =>
      SU2Rep.conj (f z.1 z.2 (b i)) z.2 := by
    have h := (continuous_conj (Γ := G) isInducing_homTopology).comp (hc.prodMk continuous_snd)
    exact h
  have ht : Tendsto (fun z : ℝ × (G →* specialUnitaryGroup (Fin 2) ℂ) =>
      (z.1, SU2Rep.conj (f z.1 z.2 (b i)) z.2, z.2)) (𝓝 (t₀, 1)) (𝓝 (t₀, 1, 1)) :=
    (continuous_fst.prodMk (hc'.prodMk continuous_snd)).tendsto' _ _ (by
      simp only [Prod.mk.injEq, and_true, true_and]
      ext1 γ
      simp [SU2Rep.conj])
  have ht' : Tendsto (fun z : ℝ × (G →* specialUnitaryGroup (Fin 2) ℂ) => (z.1, z.2,
      (1 : G →* specialUnitaryGroup (Fin 2) ℂ))) (𝓝 (t₀, 1)) (𝓝 (t₀, 1, 1)) :=
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).tendsto' _ _ rfl
  have hkey := eventually_eq_of_forall_apply_eq x hf hred hb t₀
  have hne : ∀ᶠ z : ℝ × (G →* specialUnitaryGroup (Fin 2) ℂ) in 𝓝 (t₀, 1),
      (f z.1 z.2 (b i)).1 ≠ -1 := by
    refine (continuous_subtype_val.comp hc).continuousAt.eventually_ne ?_
    simp only [Function.comp_apply, hone, MonoidHom.one_apply, OneMemClass.coe_one]
    intro h
    have h1 := congrFun (congrFun h 0) 0
    norm_num at h1
  filter_upwards [ht.eventually hkey, ht'.eventually hkey, hne] with z h₁ h₂ h₃ hval hirr
  have h₄ : ∀ k, f z.1 (SU2Rep.conj (f z.1 z.2 (b i)) z.2) (b k) = f z.1 z.2 (b k) := by
    intro k
    rw [hconj]
    by_cases hk : k = i
    · subst hk
      simp [SU2Rep.conj]
    · simp [SU2Rep.conj, hval k hk]
  have h₅ : ∀ γ, f z.1 z.2 (b i) * z.2 γ * (f z.1 z.2 (b i))⁻¹ = z.2 γ :=
    fun γ => DFunLike.congr_fun (h₁ h₄) γ
  have hnc := (forall_invariant_iff_exists_not_commute _).1 hirr
  rcases (forall_conj_eq_iff_exists_not_commute z.2).2 hnc _ h₅ with h | h
  · have h₆ : z.2 = 1 := h₂ fun k => by
      rw [hone, MonoidHom.one_apply]
      by_cases hk : k = i
      · subst hk
        exact Subtype.ext h
      · exact hval k hk
    obtain ⟨γ, δ, hγδ⟩ := hnc
    exact hγδ (by simp [h₆])
  · exact h₃ h

/-- **The central corner at a central representation.**  Near the abelian representation of a
character `η` with values `1` and `-1`, if all the values of `f t σ` at the elements `b k` but one
are `1`, the representation `σ` is reducible. -/
theorem eventually_not_isIrreducible_of_sq {η : G →* Circle} (hη : η ^ 2 = 1)
    (hconj : ∀ t g σ, f t (SU2Rep.conj g σ) = SU2Rep.conj g (f t σ)) {b : κ → Γ}
    (hb : ∀ v : G →* Multiplicative ℝ, (∀ k, v (j (b k)) = 1) → v = 1) (i : κ) (t₀ : ℝ) :
    ∀ᶠ z : ℝ × (G →* specialUnitaryGroup (Fin 2) ℂ) in 𝓝 (t₀, abelianRep η),
      (∀ k, k ≠ i → f z.1 z.2 (b k) = 1) → ¬SU2Rep.IsIrreducible z.2 := by
  have hε : η.comp j ^ 2 = 1 := MonoidHom.ext fun γ => DFunLike.congr_fun hη (j γ)
  by_cases hηb : ∀ k, k ≠ i → abelianRep η (j (b k)) = 1
  swap
  · push Not at hηb
    obtain ⟨k, hk, hne⟩ := hηb
    have hc : Continuous fun z : ℝ × (G →* specialUnitaryGroup (Fin 2) ℂ) => f z.1 z.2 (b k) :=
      (continuous_hom_apply (b k)).comp (continuous_of_smoothFamily hf)
    have h0 : f t₀ (abelianRep η) (b k) ≠ 1 := by
      rwa [hred _ _ (not_isIrreducible_abelianRep η)]
    filter_upwards [hc.continuousAt.eventually_ne h0] with z hz hval
    exact absurd (hval k hk) hz
  have hsm : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G)
      (F : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ F ∧
        ∀ t σ, F (t, fun i p q => (σ (δ i)).1 p q) = fun p q =>
          (centralMul hε (f t (centralMul hη σ)) γ).1 p q := by
    intro γ
    obtain ⟨k, δ, F, hF, h⟩ := hf γ
    refine ⟨k, δ, fun z => (η (j γ) : ℂ) • F (z.1, fun l => (η (δ l) : ℂ) • z.2 l),
      (hF.comp (contDiff_fst.prodMk (contDiff_pi.2 fun l =>
        ((contDiff_apply ℝ (Fin 2 → Fin 2 → ℂ) l).comp contDiff_snd).const_smul _))).const_smul _,
      fun t σ => ?_⟩
    have h1 := h t (centralMul hη σ)
    simp only [coe_centralMul_apply] at h1 ⊢
    funext p q
    exact congrArg ((η (j γ) : ℂ) * ·) (congrFun (congrFun h1 p) q)
  have hkey := eventually_not_isIrreducible x
    (f := fun t σ => centralMul hε (f t (centralMul hη σ))) (j := j) hsm (fun t σ hσ => ?_)
    (fun t A σ => ?_) hb i t₀
  · have hc : Continuous (centralMul hη : (G →* specialUnitaryGroup (Fin 2) ℂ) → _) :=
      (continuous_of_smoothFamily (isSmoothFamily_centralMul hη)).comp
        (continuous_const (y := (0 : ℝ)).prodMk continuous_id)
    have ht : Tendsto (fun z : ℝ × (G →* specialUnitaryGroup (Fin 2) ℂ) =>
        (z.1, centralMul hη z.2)) (𝓝 (t₀, abelianRep η)) (𝓝 (t₀, 1)) :=
      (continuous_fst.prodMk (hc.comp continuous_snd)).tendsto' _ _ (by
        have h1 : centralMul hη 1 = abelianRep η := MonoidHom.ext fun γ => by
          rw [centralMul_apply, MonoidHom.one_apply, mul_one]
        rw [← h1]
        exact congrArg (Prod.mk t₀) (centralMul_centralMul hη 1))
    filter_upwards [ht.eventually hkey] with z hz hval hirr
    refine hz (fun k hk => ?_) ((isIrreducible_centralMul_iff hη).2 hirr)
    rw [centralMul_centralMul, centralMul_apply, hval k hk, mul_one]
    exact hηb k hk
  · rw [hred _ _ (mt (isIrreducible_centralMul_iff hη).1 hσ), centralMul_comp j hη hε,
      centralMul_centralMul]
  · rw [centralMul_conj, hconj, centralMul_conj]

end ComparisonTheorems.Walker.Sweep

end
