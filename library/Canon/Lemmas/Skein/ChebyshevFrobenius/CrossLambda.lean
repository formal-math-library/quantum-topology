/-
The linear map of a crossing: from the skein algebra of the once-punctured torus to the skein
module of a manifold, at a crossing of two bands.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossModelRibbons
import Canon.Lemmas.Skein.ChebyshevFrobenius.FlatRibbon
import Canon.Lemmas.Skein.ChebyshevFrobenius.ThreadSpectators
import Canon.Lemmas.Skein.Punctured.ThreadImages

/-!
# The linear map of a crossing

At a crossing of two different bands of a family in an oriented manifold of dimension three, the
model of the crossing (`Skein.KCF.exists_crossModel`) embeds the thickened once-punctured torus
in the manifold, off the other bands.  Together with the other bands, threaded by fixed
polynomials, the embedding induces a linear map from the skein algebra of the once-punctured
torus to the skein module of the manifold (`Skein.KCF.exists_linearMap_thread_update`).  This map
carries the products of polynomials in the classes of the curves of slopes `(1, 0)` and `(0, 1)`,
in the two orders, to the threadings along the family and along the family with the crossing
changed, and polynomials in the classes of the curves of slopes `(1, 1)` and `(1, -1)` to the
threadings along the two smoothings of the crossing.

## Main results

* `Skein.KCF.exists_crossLambda`: the linear map of a crossing of two different bands.
-/

open Set Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The linear map of a crossing.**  At a crossing of two different bands `i₁` (upper) and `i₂`
(lower) of a family `b`, for polynomials `T` on the bands, there is ONE linear map `Λ` from the
skein algebra of the once-punctured torus to the skein module of the manifold which carries
`P(x₁₀) Q(x₀₁)` to the threading of `P` along `i₁`, `Q` along `i₂` and `T` along the other bands
of `b`; `Q(x₀₁) P(x₁₀)` to the same threading along every family with the crossing changed; and,
when `T` is the constant `p` off the two bands, `p(x₁₁)` and `p(x₁,₋₁)` to the threadings of `p`
along the families of bands which sweep out the `0`-smoothing and the `∞`-smoothing of the
crossing.  Here `x_w` is the class of the curve of slope `w`. -/
theorem exists_crossLambda [T2Space M] (o : Manifold.Orientation I M) (R : Type*) [CommRing R]
    (A : Rˣ) {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n}
    {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (h : IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) (hne : i₁ ≠ i₂)
    (T : Fin n → R[X]) :
    ∃ Λ : SkeinAlgebra torusOr R A →ₗ[R] SkeinModule o R A,
      (∀ P Q : R[X],
        Λ (aeval (Punctured.slopeClass torusOr R A (1, 0)) P *
            aeval (Punctured.slopeClass torusOr R A (0, 1)) Q) =
          threadFamily o A (Function.update (Function.update T i₁ P) i₂ Q) b) ∧
      (∀ b' : Fin n → ℝ × ℝ → M, IsCrossingChange (I := I) φ b b' i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ →
        ∀ P Q : R[X],
          Λ (aeval (Punctured.slopeClass torusOr R A (0, 1)) Q *
              aeval (Punctured.slopeClass torusOr R A (1, 0)) P) =
            threadFamily o A (Function.update (Function.update T i₁ P) i₂ Q) b') ∧
      (∀ p : R[X], (∀ i, i ≠ i₁ → i ≠ i₂ → T i = p) →
        ∀ (n₀ : ℕ) (b₀ : Fin n₀ → ℝ × ℝ → M), IsBandFamily I b₀ →
          bandSet b₀ = smoothingSet φ b zeroSmoothing →
          Λ (aeval (Punctured.slopeClass torusOr R A (1, 1)) p) = threadFamily o A (fun _ => p) b₀) ∧
      ∀ p : R[X], (∀ i, i ≠ i₁ → i ≠ i₂ → T i = p) →
        ∀ (n₁ : ℕ) (b₁ : Fin n₁ → ℝ × ℝ → M), IsBandFamily I b₁ →
          bandSet b₁ = smoothingSet φ b inftySmoothing →
          Λ (aeval (Punctured.slopeClass torusOr R A (1, -1)) p) = threadFamily o A (fun _ => p) b₁ := by
  classical
  obtain ⟨j, ρ, τa, τb, ga, gb, ga', gb', hj, hinj, hor, hdisj, hρ0, hρ1, hτa, hτb, hga, hgb,
    hga', hgb', hgap, hgbp, hgap', hgbp', hA, hB, habove, habove', hA'off, hB'off, hA'in, hB'in,
    ⟨n₀, b₀, m₀, τc, hb₀, hset₀, hτc, hC, hrest₀⟩,
    ⟨n₁, b₁, m₁, τd, hb₁, hset₁, hτd, hD, hrest₁⟩⟩ := exists_crossModel o h hne
  obtain ⟨Λ, hΛa, hΛb⟩ := exists_linearMap_thread_update (R := R) (A := A) hj hinj hor h.bands
    hne hdisj T
  have hb := h.bands
  -- the widths of the thinned family
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : Fin n → ℝ,
      ρ' = Function.update (Function.update (fun _ => (1 : ℝ)) i₁ ρ) i₂ ρ := ⟨_, rfl⟩
  have hρ'₁ : ρ' i₁ = ρ := by rw [hρ', Function.update_of_ne hne, Function.update_self]
  have hρ'₂ : ρ' i₂ = ρ := by rw [hρ', Function.update_self]
  have hρ'o : ∀ i, i ≠ i₁ → i ≠ i₂ → ρ' i = 1 := fun i h1 h2 => by
    rw [hρ', Function.update_of_ne h2, Function.update_of_ne h1]
  have hρ'pos : ∀ i, 0 < ρ' i := fun i => by
    by_cases h2 : i = i₂
    · rw [h2, hρ'₂]; exact hρ0
    · by_cases h1 : i = i₁
      · rw [h1, hρ'₁]; exact hρ0
      · rw [hρ'o i h1 h2]; exact one_pos
  have hρ'le : ∀ i, ρ' i ≤ 1 := fun i => by
    by_cases h2 : i = i₂
    · rw [h2, hρ'₂]; exact hρ1
    · by_cases h1 : i = i₁
      · rw [h1, hρ'₁]; exact hρ1
      · rw [hρ'o i h1 h2]
  have hρu : ∀ {u : ℝ}, |u| ≤ 1 → |ρ * u| ≤ 1 := fun {u} hu => by
    rw [abs_mul, abs_of_pos hρ0]
    exact mul_le_one₀ hρ1 (abs_nonneg u) hu
  -- the two smoothings
  have key : ∀ (w : ℤ × ℤ), IsCoprime w.1 w.2 → ∀ (S : Set (EuclideanSpace ℝ (Fin 3))) (n₀ : ℕ)
      (b₀ : Fin n₀ → ℝ × ℝ → M) (m₀ : Fin n₀) (τc : ℝ × ℝ → Surface.puncturedTorus),
      IsBandFamily I b₀ → (∀ L L' : FramedLink I M, (L : Set M) = bandSet b₀ →
        (L' : Set M) = smoothingSet φ b S → L.IsotopicB L') → IsFlatRibbon τc w →
      (∀ s u, |u| ≤ 1 → j (τc (s, u), 0) = b₀ m₀ (s, ρ * u)) →
      ⋃ i ∈ ({m₀}ᶜ : Set (Fin n₀)), band b₀ i = ⋃ i ∈ ({i₁, i₂}ᶜ : Set (Fin n)), band b i →
      ∀ p : R[X], (∀ i, i ≠ i₁ → i ≠ i₂ → T i = p) →
        ∀ (n₀' : ℕ) (b₀' : Fin n₀' → ℝ × ℝ → M), IsBandFamily I b₀' →
          bandSet b₀' = smoothingSet φ b S →
          Λ (aeval (Punctured.slopeClass torusOr R A w) p) = threadFamily o A (fun _ => p) b₀' := by
    intro w hw S n₀ b₀ m₀ τc hb₀ hset₀ hτc hC hrest₀ p hp n₀' b₀' hb₀' hset₀'
    have hband := hτc.isBandFamily_graph
      (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ × ℝ => (0 : ℝ)) (fun _ _ => rfl)
    obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀ : Fin n₀ → ℝ, ρ₀ = Function.update (fun _ => (1 : ℝ)) m₀ ρ :=
      ⟨_, rfl⟩
    have hρ₀m : ρ₀ m₀ = ρ := by rw [hρ₀, Function.update_self]
    have hρ₀o : ∀ i, i ≠ m₀ → ρ₀ i = 1 := fun i hi => by rw [hρ₀, Function.update_of_ne hi]
    have hρ₀pos : ∀ i, 0 < ρ₀ i := fun i => by
      by_cases hi : i = m₀
      · rw [hi, hρ₀m]; exact hρ0
      · rw [hρ₀o i hi]; exact one_pos
    have hρ₀le : ∀ i, ρ₀ i ≤ 1 := fun i => by
      by_cases hi : i = m₀
      · rw [hi, hρ₀m]; exact hρ1
      · rw [hρ₀o i hi]
    have hthin := isBandFamily_comp_mul_snd hb₀ hρ₀pos hρ₀le
    have hidx : ({i₁, i₂}ᶜ : Set (Fin n)) = {i | i ≠ i₁ ∧ i ≠ i₂} := by
      ext i
      simp
    have hsetthin : bandSet (fun i p => b₀ i (p.1, ρ₀ i * p.2)) =
        j '' bandSet (fun _ : Fin 1 => fun q : ℝ × ℝ => (τc q, (0 : ℝ))) ∪
          ⋃ i ∈ {i | i ≠ i₁ ∧ i ≠ i₂}, band b i := by
      rw [← hidx, ← hrest₀]
      ext x
      constructor
      · rintro ⟨i, s, u, hu, rfl⟩
        by_cases hi : i = m₀
        · left
          refine ⟨(τc (s, u), 0), ⟨0, s, u, hu, rfl⟩, ?_⟩
          show j (τc (s, u), 0) = b₀ i (s, ρ₀ i * u)
          rw [hi, hρ₀m]
          exact hC s u hu
        · right
          simp only [mem_iUnion, exists_prop]
          refine ⟨i, hi, (s, u), ⟨mem_univ _, abs_le.1 hu⟩, ?_⟩
          show b₀ i (s, u) = b₀ i (s, ρ₀ i * u)
          rw [hρ₀o i hi, one_mul]
      · rintro (⟨_, ⟨_, s, u, hu, rfl⟩, rfl⟩ | hx)
        · refine ⟨m₀, s, u, hu, ?_⟩
          show b₀ m₀ (s, ρ₀ m₀ * u) = j (τc (s, u), 0)
          rw [hρ₀m]
          exact (hC s u hu).symm
        · simp only [mem_iUnion, exists_prop] at hx
          obtain ⟨i, hi, ⟨s, u⟩, ⟨-, hu⟩, rfl⟩ := hx
          refine ⟨i, s, u, abs_le.2 hu, ?_⟩
          show b₀ i (s, ρ₀ i * u) = b₀ i (s, u)
          rw [hρ₀o i hi, one_mul]
    rw [← IsFlatRibbon.thread_graph R A hw hτc contDiff_const (fun _ _ => rfl) p,
      hΛb p hp 1 _ hband n₀ _ hthin hsetthin, thread_comp_mul_snd hb₀ hρ₀pos hρ₀le]
    have hiso := hset₀ ⟨bandSet b₀, n₀, b₀, hb₀, rfl⟩ ⟨bandSet b₀', n₀', b₀', hb₀', rfl⟩ rfl hset₀'
    rw [← threadLink_eq o A p hb₀ (L := ⟨bandSet b₀, n₀, b₀, hb₀, rfl⟩) rfl,
      ← threadLink_eq o A p hb₀' (L := ⟨bandSet b₀', n₀', b₀', hb₀', rfl⟩) rfl]
    exact threadLink_eq_of_isotopic o A p hiso
  refine ⟨Λ, fun P Q => ?_, fun b' hb' P Q => ?_, fun p hp n₀' b₀' hb₀' hset₀' => ?_,
    fun p hp n₁' b₁' hb₁' hset₁' => ?_⟩
  · -- the crossing
    have hpair := IsFlatRibbon.isBandFamily_graph_pair hτa hτb hga hgb hgap hgbp habove
    rw [← IsFlatRibbon.thread_graph_pair R A isCoprime_one_left isCoprime_one_right hτa hτb hga hgb
      hgap hgbp habove P Q, hΛa _ _ P Q hpair, ← thread_comp_mul_snd hb hρ'pos hρ'le]
    refine thread_congr_of_eqOn (fun i s u hu => ?_) _
    by_cases h2 : i = i₂
    · subst h2
      rw [Function.update_self, hρ'₂]
      exact hB s u hu
    · by_cases h1 : i = i₁
      · subst h1
        rw [Function.update_of_ne h2, Function.update_self, hρ'₁]
        exact hA s u hu
      · rw [Function.update_of_ne h2, Function.update_of_ne h1, hρ'o i h1 h2, one_mul]
  · -- the changed crossing
    have habove'' : ∀ p q : ℝ × ℝ, |p.2| ≤ 1 → |q.2| ≤ 1 → τb p = τa q → ga' q < gb' p :=
      fun p q hp hq hpq => habove' q p hq hp hpq.symm
    have hpair := IsFlatRibbon.isBandFamily_graph_pair hτb hτa hgb' hga' hgbp' hgap' habove''
    have hswap : threadFamily (thickenedOrientation torusOr) A ![Q, P]
          ![fun q => (τb q, gb' q), fun q => (τa q, ga' q)] =
        threadFamily (thickenedOrientation torusOr) A ![P, Q]
          ![fun q => (τa q, ga' q), fun q => (τb q, gb' q)] := by
      rw [← thread_comp_equiv (o := thickenedOrientation torusOr) (A := A)
        (Equiv.swap (0 : Fin 2) 1) ![P, Q] ![fun q => (τa q, ga' q), fun q => (τb q, gb' q)]]
      congr 1 <;> (funext i; fin_cases i <;> rfl)
    have hpair' : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        ![fun q => (τa q, ga' q), fun q => (τb q, gb' q)] := by
      have := hpair.reindex (σ := Equiv.swap (0 : Fin 2) 1) (Equiv.injective _)
      convert this using 1
      funext i
      fin_cases i <;> rfl
    rw [← IsFlatRibbon.thread_graph_pair R A isCoprime_one_right isCoprime_one_left hτb hτa hgb'
      hga' hgbp' hgap' habove'' Q P, hswap, hΛa _ _ P Q hpair',
      ← thread_comp_mul_snd hb'.bands hρ'pos hρ'le]
    refine thread_congr_of_eqOn (fun i s u hu => ?_) _
    by_cases h2 : i = i₂
    · subst h2
      rw [Function.update_self, hρ'₂]
      by_cases hmem : b i (s, ρ * u) ∈ φ '' standardBall
      · rcases h.exists_of_mem_ball (hρu hu) hmem with ⟨hi, -⟩ | ⟨-, y, hy, v, hv, k, hs, hw⟩
        · exact absurd hi.symm hne
        · rw [hs, hB'in y hy v hv k u hu hw, hw, hb'.bands.apply_add_int]
          exact (hb'.lower y hy v hv).symm
      · rw [hB'off s u hu hmem, hb'.off _ s _ (hρu hu) hmem]
    · by_cases h1 : i = i₁
      · subst h1
        rw [Function.update_of_ne h2, Function.update_self, hρ'₁]
        by_cases hmem : b i (s, ρ * u) ∈ φ '' standardBall
        · rcases h.exists_of_mem_ball (hρu hu) hmem with
            ⟨-, x, hx, v, hv, k, hs, hw⟩ | ⟨hi, -⟩
          · rw [hs, hA'in x hx v hv k u hu hw, hw, hb'.bands.apply_add_int]
            exact (hb'.upper x hx v hv).symm
          · exact absurd hi hne
        · rw [hA'off s u hu hmem, hb'.off _ s _ (hρu hu) hmem]
      · rw [Function.update_of_ne h2, Function.update_of_ne h1, hρ'o i h1 h2, one_mul]
        refine (hb'.off i s u hu fun hmem => ?_).symm
        rcases h.exists_of_mem_ball hu hmem with ⟨hi, -⟩ | ⟨hi, -⟩
        · exact h1 hi
        · exact h2 hi
  · exact key (1, 1) isCoprime_one_left zeroSmoothing n₀ b₀ m₀ τc hb₀ hset₀ hτc hC hrest₀ p hp
      n₀' b₀' hb₀' hset₀'
  · exact key (1, -1) isCoprime_one_left inftySmoothing n₁ b₁ m₁ τd hb₁ hset₁ hτd hD hrest₁ p hp
      n₁' b₁' hb₁' hset₁'

end Skein.KCF
