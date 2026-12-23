/-
Operators of Dirac type and systems of Dirac type in the charts.
-/
import Canon.Lemmas.Analysis.DiracSystem.Scale.FibrewiseAdjoint
import Canon.Lemmas.Links3.Proofs.Riemannian.SymbolReadings
import Canon.Published3.Riemannian.DiracType

/-!
# Operators of Dirac type and systems of Dirac type in the charts

Let the smooth sections of a vector bundle with scalar products over a closed manifold be read in
the charts. A linear map of the sections is symmetric and in every reading a system of Dirac type
exactly if it is symmetric and an operator of Dirac type for some Riemannian metric. The Gram
functions of the leading coefficients are then the coefficients of the metric on the covectors.

## Main result

* `Published3.Links.DiracReadings.exists_isDirac_iff`: the two notions agree.
-/

open Bundle MeasureTheory Module Set DiracSystem DiracSystem.SectionCharts Manifold
open Published3.Links.SymbolReadings
open scoped RealInnerProductSpace ContDiff Manifold Topology

noncomputable section

namespace Published3.Links.DiracReadings

section Coefficients

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} [Fintype ι]

/-- The products of the combinations of the coefficients of a system of Dirac type. -/
theorem inner_sum_add {A : ι → F →L[ℝ] F} {g : ι → ι → ℝ}
    (h : ∀ i j p q, ⟪A i p, A j q⟫ + ⟪A j p, A i q⟫ = 2 * g i j * ⟪p, q⟫) (r s : ι → ℝ) (p q : F) :
    ⟪∑ i, r i • A i p, ∑ j, s j • A j q⟫ + ⟪∑ j, s j • A j p, ∑ i, r i • A i q⟫ =
      2 * (∑ i, ∑ j, g i j * (r i * s j)) * ⟪p, q⟫ := by
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum,
    Finset.sum_mul]
  refine (congrArg (· + _) Finset.sum_comm).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by linear_combination r i * s j * h i j p q

/-- The products of coefficients with conformal combinations. -/
theorem inner_add_of_conformal {A : ι → F →L[ℝ] F} {N : (ι → ℝ) → ℝ}
    (h : ∀ r p q, ⟪∑ i, r i • A i p, ∑ i, r i • A i q⟫ = N r * ⟪p, q⟫) {e : F} (he : ‖e‖ = 1)
    (i j : ι) (p q : F) :
    ⟪A i p, A j q⟫ + ⟪A j p, A i q⟫ = 2 * ⟪A i e, A j e⟫ * ⟪p, q⟫ := by
  classical
  have h1 : ∀ i p q, ⟪A i p, A i q⟫ = N (Pi.single i 1) * ⟪p, q⟫ := fun i p q => by
    simpa [Pi.single_apply] using h (Pi.single i 1) p q
  have h2 : ∀ p q, ⟪A i p, A j q⟫ + ⟪A j p, A i q⟫ =
      (N (Pi.single i 1 + Pi.single j 1) - N (Pi.single i 1) - N (Pi.single j 1)) * ⟪p, q⟫ :=
    fun p q => by
      have := h (Pi.single i 1 + Pi.single j 1) p q
      simp only [Pi.add_apply, Pi.single_apply, add_smul, ite_smul, one_smul, zero_smul,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, inner_add_left,
        inner_add_right, h1] at this
      linear_combination this
  have h3 := h2 e e
  rw [real_inner_comm (A i e) (A j e), real_inner_self_eq_norm_sq, he] at h3
  rw [h2, ← mul_left_inj' (two_ne_zero (α := ℝ))]
  linear_combination -2 * ⟪p, q⟫ * h3

/-- Positivity of the products of the coefficients. -/
theorem sum_inner_mul_pos [FiniteDimensional ℝ F] {A : ι → F →L[ℝ] F} {e : F}
    (h : ∀ r : ι → ℝ, r ≠ 0 → ∑ i, r i • A i e ≠ 0) {p : ι → F} (hp : p ≠ 0) :
    0 < ∑ i, ∑ j, ⟪A i e, A j e⟫ * ⟪p i, p j⟫ := by
  set f := stdOrthonormalBasis ℝ F
  have h1 : ∑ i, ∑ j, ⟪A i e, A j e⟫ * ⟪p i, p j⟫ =
      ∑ k, ‖∑ i, ⟪f k, p i⟫ • A i e‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin _))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (s := Finset.univ (α := Fin _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← f.sum_inner_mul_inner (p i) (p j), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [real_inner_comm (f k), real_inner_comm (A i e)]
      ring
  rw [h1]
  obtain ⟨k, hk⟩ : ∃ k, (fun i => ⟪f k, p i⟫) ≠ 0 := by
    by_contra! h0
    refine hp (funext fun i => inner_self_eq_zero (𝕜 := ℝ).1 ?_)
    rw [← f.sum_inner_mul_inner]
    exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (congrFun (h0 k) i)
  refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨k, Finset.mem_univ k, ?_⟩
  exact pow_pos (norm_pos_iff.2 (h _ hk)) 2

end Coefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M]

/-- Every point lies in a chart of the partition of unity. -/
theorem exists_mem_source (x : M) :
    ∃ c : chartIndex 𝓘(ℝ, E) M, x ∈ (extChartAt 𝓘(ℝ, E) (c : M)).source := by
  by_contra! h
  have h1 := sum_chartPartition (I := 𝓘(ℝ, E)) x
  rw [Finset.sum_eq_zero fun c hc => by_contra fun h0 =>
    h ⟨c, hc⟩ (tsupport_chartPartition c (subset_tsupport _ h0))] at h1
  exact zero_ne_one h1

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {X : SectionCharts 𝓘(ℝ, E) M V F} {ι : Type*} [Fintype ι] {v : ι → E}
  {D : contMDiffSections 𝓘(ℝ, E) ℝ F V →ₗ[ℝ] contMDiffSections 𝓘(ℝ, E) ℝ F V}
  {a : chartIndex 𝓘(ℝ, E) M → ι → E → F →L[ℝ] F} {b : chartIndex 𝓘(ℝ, E) M → E → F →L[ℝ] F}

/-- The symbol of a system given in the charts. -/
theorem exists_symbol (hf : ∀ x, X.fibre x = ⊤)
    (hX : X.sections = contMDiffSections 𝓘(ℝ, E) ℝ F V)
    (hD : ∀ c : chartIndex 𝓘(ℝ, E) M, ∀ s, ∀ y ∈ (extChartAt 𝓘(ℝ, E) (c : M)).target,
      X.reading c (D s).1 y =
        (∑ i, a c i y (fderiv ℝ (X.reading c s.1) y (v i))) + b c y (X.reading c s.1 y)) :
    ∃ σ : ∀ x : M, (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) →ₗ[ℝ] V x →ₗ[ℝ] V x,
      (∀ f s x, (commutatorFun D f s).1 x = σ x (mvfderiv 𝓘(ℝ, E) f x) (s.1 x)) ∧
      ∀ (c : chartIndex 𝓘(ℝ, E) M) (x : M), x ∈ (extChartAt 𝓘(ℝ, E) (c : M)).source → ∀ ξ w,
        X.coord c x (σ x ξ w) = ∑ i, ξ
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (c : M)).symmL ℝ x (v i)) •
            a c i (extChartAt 𝓘(ℝ, E) (c : M) x) (X.coord c x w) := by
  choose d hd using exists_mem_source (E := E) (M := M)
  have h1 : ∀ f s x, (commutatorFun D f s).1 x = X.vector (d x) x (∑ i, mvfderiv 𝓘(ℝ, E) f x
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (d x : M)).symmL ℝ x (v i)) •
        a (d x) i (extChartAt 𝓘(ℝ, E) (d x : M) x) (X.coord (d x) x (s.1 x))) := fun f s x => by
    rw [← coord_commutatorFun hX.ge (hD (d x)) (hd x), X.vector_coord _ _ (hd x) _ (hf x ▸ trivial)]
  refine ⟨fun x => LinearMap.mk₂ ℝ (fun ξ w => X.vector (d x) x (∑ i, ξ
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (d x : M)).symmL ℝ x (v i)) •
        a (d x) i (extChartAt 𝓘(ℝ, E) (d x : M) x) (X.coord (d x) x w))) ?_ ?_ ?_ ?_, h1, ?_⟩
  · intro ξ η w
    simp [add_smul, Finset.sum_add_distrib]
  · intro r ξ w
    simp [mul_smul, Finset.smul_sum]
  · intro ξ w w'
    simp [Finset.sum_add_distrib]
  · intro r ξ w
    simp [smul_comm r, Finset.smul_sum]
  · intro c x hx ξ w
    obtain ⟨f, -, rfl⟩ := exists_mvfderiv_eq x ξ
    obtain ⟨s, hs, rfl⟩ := exists_apply_eq hf x w
    rw [← coord_commutatorFun hX.ge (hD c) hx f ⟨s, hX ▸ hs⟩]
    exact congrArg _ (h1 f ⟨s, hX ▸ hs⟩ x).symm

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The symbol of a symmetric operator is skew. -/
theorem inner_symbol_eq_neg [FiniteDimensional ℝ F] (hf : ∀ x, X.fibre x = ⊤)
    (hX : X.sections = contMDiffSections 𝓘(ℝ, E) ℝ F V)
    (hD : ∀ s t, X.sectionInner μ (D s).1 t.1 = X.sectionInner μ s.1 (D t).1)
    {σ : ∀ x : M, (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) →ₗ[ℝ] V x →ₗ[ℝ] V x}
    (h : ∀ f s x, (commutatorFun D f s).1 x = σ x (mvfderiv 𝓘(ℝ, E) f x) (s.1 x))
    {c x : M} (hx : x ∈ (extChartAt 𝓘(ℝ, E) c).source) (ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    (w w' : V x) :
    ⟪X.coord c x (σ x ξ w), X.coord c x w'⟫ = -⟪X.coord c x w, X.coord c x (σ x ξ w')⟫ := by
  let _ := X.normedAddCommGroup μ
  let _ := X.innerProductSpace μ
  have ht : ∀ x (w : V x), w ∈ X.fibre x := fun x w => hf x ▸ trivial
  obtain ⟨f, -, rfl⟩ := exists_mvfderiv_eq x ξ
  obtain ⟨q, hq, rfl⟩ := exists_apply_eq hf x w'
  let e : X.SmoothSection ≃ₗ[ℝ] contMDiffSections 𝓘(ℝ, E) ℝ F V := LinearEquiv.ofEq _ _ hX
  let m : End ℝ X.SmoothSection := e.symm.conj (contMDiffSections.smulFun f)
  let T : End ℝ X.SmoothSection := e.symm.conj D
  have hT : ∀ s t, ⟪T s, t⟫ = ⟪s, T t⟫ := fun s t => hD (e s) (e t)
  have hm : ∀ s t, ⟪m s, t⟫ = ⟪s, m t⟫ := fun s t => by
    refine congrArg (fun G => ∑ c ∈ chartIndex 𝓘(ℝ, E) M, chartIntegral 𝓘(ℝ, E) μ G c
      ((chartPartition 𝓘(ℝ, E) M).1 c)) (funext fun y => ?_)
    show _ * ⟪X.coord y y (f y • s.1 y), _⟫ = _ * ⟪_, X.coord y y (f y • t.1 y)⟫
    rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right]
  obtain ⟨P', hP', hadj⟩ := X.exists_adjoint_of_fibrewise μ (T ∘ₗ m - m ∘ₗ T)
    (fun x => σ x (mvfderiv 𝓘(ℝ, E) f x)) (fun y _ _ => ht y _) fun p y => h f (e p) y
  have h0 : P' ⟨q, hq⟩ = -(T ∘ₗ m - m ∘ₗ T) ⟨q, hq⟩ := ext_inner_left ℝ fun p => by
    rw [← hadj, inner_neg_right]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, inner_sub_left, inner_sub_right, hT, hm]
    ring
  have h1 : X.fibreAdjoint (fun x => σ x (mvfderiv 𝓘(ℝ, E) f x)) x (q x) =
      -σ x (mvfderiv 𝓘(ℝ, E) f x) (q x) :=
    (hP' ⟨q, hq⟩ x).symm.trans ((congrFun (congrArg Subtype.val h0) x).trans
      (congrArg Neg.neg (h f (e ⟨q, hq⟩) x)))
  rw [← inner_neg_right, ← map_neg, ← h1]
  exact X.inner_coord_fibreAdjoint (b := fun x => σ x (mvfderiv 𝓘(ℝ, E) f x))
    (fun y _ _ => ht y _) hx (ht x _) (ht x _)

variable [FiniteDimensional ℝ F] [Nontrivial F]

/-- **A symmetric system of Dirac type is of Dirac type for a metric.** -/
theorem exists_isDiracType {v : Basis ι ℝ E} (hf : ∀ x, X.fibre x = ⊤)
    (hi : ∀ c x, x ∈ (extChartAt 𝓘(ℝ, E) c).source → ∀ w w',
      ⟪X.coord c x w, X.coord c x w'⟫ = ⟪w, w'⟫)
    (hX : X.sections = contMDiffSections 𝓘(ℝ, E) ℝ F V)
    (hD : ∀ c : chartIndex 𝓘(ℝ, E) M, ∀ s, ∀ y ∈ (extChartAt 𝓘(ℝ, E) (c : M)).target,
      X.reading c (D s).1 y =
        (∑ i, a c i y (fderiv ℝ (X.reading c s.1) y (v i))) + b c y (X.reading c s.1 y))
    (hs : ∀ s t, X.sectionInner μ (D s).1 t.1 = X.sectionInner μ s.1 (D t).1)
    (hg : ∀ c : chartIndex 𝓘(ℝ, E) M, ∃ g : ι → ι → E → ℝ,
      (∀ i j, ContDiffOn ℝ ∞ (g i j) (extChartAt 𝓘(ℝ, E) (c : M)).target) ∧
      (∀ i j, ∀ y ∈ (extChartAt 𝓘(ℝ, E) (c : M)).target, ∀ p q,
        ⟪a c i y p, a c j y q⟫ + ⟪a c j y p, a c i y q⟫ = 2 * g i j y * ⟪p, q⟫) ∧
      ∀ y ∈ (extChartAt 𝓘(ℝ, E) (c : M)).target, ∀ p : ι → F, p ≠ 0 →
        0 < ∑ i, ∑ j, g i j y * ⟪p i, p j⟫) : ∃ g, Riemannian.IsDiracType g D := by
  obtain ⟨σ, h, hσ⟩ := exists_symbol hf hX hD
  obtain ⟨e, he⟩ := exists_norm_eq F zero_le_one
  choose d hd using exists_mem_source (E := E) (M := M)
  choose G hG hGa hGp using hg
  have ht : ∀ x (w : V x), w ∈ X.fibre x := fun x w => hf x ▸ trivial
  let w : ∀ x, V x := fun x => X.vector (d x) x e
  let Q : ∀ x : M, (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) →ₗ[ℝ]
      (TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) →ₗ[ℝ] ℝ := fun x =>
    LinearMap.mk₂ ℝ
      (fun ξ η => ⟪X.coord (d x) x (σ x ξ (w x)), X.coord (d x) x (σ x η (w x))⟫)
      (fun ξ ξ' η => by simp [inner_add_left]) (fun r ξ η => by simp [real_inner_smul_left])
      (fun ξ η η' => by simp [inner_add_right]) (fun r ξ η => by simp [real_inner_smul_right])
  have key : ∀ (c : chartIndex 𝓘(ℝ, E) M) (x : M), x ∈ (extChartAt 𝓘(ℝ, E) (c : M)).source →
      ∀ ξ η, Q x ξ η = ∑ i, ∑ j, G c i j (extChartAt 𝓘(ℝ, E) (c : M) x) *
        (ξ ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (c : M)).symmL ℝ x (v i)) *
          η ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (c : M)).symmL ℝ x (v j))) := by
    intro c x hx ξ η
    have h1 : ⟪X.coord c x (w x), X.coord c x (w x)⟫ = 1 := by
      rw [X.inner_coord c (d x) x hx (hd x) _ (ht x _) _ (ht x _), X.coord_vector _ _ (hd x),
        real_inner_self_eq_norm_sq, he, one_pow]
    have h2 := inner_sum_add (fun i j => hGa c i j _ ((extChartAt 𝓘(ℝ, E) (c : M)).map_source hx))
      (fun i => ξ ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (c : M)).symmL ℝ x (v i)))
      (fun i => η ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (c : M)).symmL ℝ x (v i)))
      (X.coord c x (w x)) (X.coord c x (w x))
    rw [← hσ c x hx, ← hσ c x hx, h1, real_inner_comm (X.coord c x (σ x ξ (w x)))] at h2
    have h3 : Q x ξ η = ⟪X.coord c x (σ x ξ (w x)), X.coord c x (σ x η (w x))⟫ :=
      X.inner_coord (d x) c x (hd x) hx _ (ht x _) _ (ht x _)
    rw [h3]
    linarith
  have hpos : ∀ x ξ, ξ ≠ 0 → 0 < Q x ξ ξ := fun x ξ hξ => by
    rw [key (d x) x (hd x)]
    refine (hGp (d x) _ ((extChartAt 𝓘(ℝ, E) (d x : M)).map_source (hd x)) (fun i =>
      ξ ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (d x : M)).symmL ℝ x (v i)) • e)
        fun h0 => hξ ?_).trans_eq ?_
    · refine DualMetric.eq_zero_of_apply v (c := (d x : M)) (by simpa using hd x) fun i => ?_
      exact (smul_eq_zero.1 (congrFun h0 i)).resolve_right fun h1 => by simp [h1] at he
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow,
        mul_one]
  obtain ⟨g, hgQ⟩ := DualMetric.exists_metric_of_dual v (Q := Q) (fun x ξ η => real_inner_comm _ _)
    hpos fun x₀ => ⟨d x₀, by simpa using hd x₀, fun y => Matrix.of fun i j => G (d x₀) i j y,
      fun i j => hG (d x₀) i j, fun x hx ξ η => key (d x₀) x (by simpa using hx) ξ η⟩
  obtain ⟨h1, h2⟩ := isPrincipalSymbol_of_commutator h
  have h3 : ∀ x ξ w w', ⟪σ x ξ w, w'⟫ = -⟪w, σ x ξ w'⟫ := fun x ξ w w' => by
    rw [← hi _ x (hd x), ← hi _ x (hd x)]
    exact inner_symbol_eq_neg hf hX hs h (hd x) ξ w w'
  have h4 : ∀ x u u' w w', ⟪σ x (g.inner x u) w, σ x (g.inner x u') w'⟫ +
      ⟪σ x (g.inner x u') w, σ x (g.inner x u) w'⟫ = 2 * g.inner x u u' * ⟪w, w'⟫ := by
    intro x u u' w w'
    have h5 := inner_sum_add (fun i j => hGa (d x) i j _
      ((extChartAt 𝓘(ℝ, E) (d x : M)).map_source (hd x)))
      (fun i => g.inner x u
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (d x : M)).symmL ℝ x (v i)))
      (fun i => g.inner x u'
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (d x : M)).symmL ℝ x (v i)))
      (X.coord (d x) x w) (X.coord (d x) x w')
    have h6 : Q x (g.inner x u) (g.inner x u') = g.inner x u u' :=
      (hgQ x u _).trans (g.symm x u' u)
    rw [← hσ (d x) x (hd x), ← hσ (d x) x (hd x), ← hσ (d x) x (hd x), ← hσ (d x) x (hd x),
      ← key (d x) x (hd x), h6, hi _ x (hd x), hi _ x (hd x), hi _ x (hd x)] at h5
    exact h5
  refine ⟨g, h1, _, h2, fun x ξ => -σ x ξ, fun x ξ w w' => ?_, fun x u u' =>
    ⟨LinearMap.ext fun w => ext_inner_right ℝ fun w' => ?_,
      LinearMap.ext fun w => ext_inner_right ℝ fun w' => ?_⟩⟩
  · rw [h3, LinearMap.neg_apply, inner_neg_right]
  · have h5 := h4 x u u' w w'
    change ⟪-σ x (g.inner x u) (σ x (g.inner x u') w) + -σ x (g.inner x u') (σ x (g.inner x u) w),
      w'⟫ = ⟪(2 * g.inner x u u') • w, w'⟫
    rw [inner_add_left, inner_neg_left, inner_neg_left, h3 x _ (σ x (g.inner x u') w),
      h3 x _ (σ x (g.inner x u) w), real_inner_smul_left]
    linarith
  · have h5 := h4 x u u' w w'
    change ⟪σ x (g.inner x u) (-σ x (g.inner x u') w) + σ x (g.inner x u') (-σ x (g.inner x u) w),
      w'⟫ = ⟪(2 * g.inner x u u') • w, w'⟫
    rw [inner_add_left, map_neg, map_neg, inner_neg_left, inner_neg_left,
      h3 x _ (σ x (g.inner x u') w), h3 x _ (σ x (g.inner x u) w), real_inner_smul_left]
    linarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The coefficients of an operator of Dirac type.** -/
theorem exists_gram_of_isDiracType {v : Basis ι ℝ E} (hf : ∀ x, X.fibre x = ⊤)
    (hi : ∀ c x, x ∈ (extChartAt 𝓘(ℝ, E) c).source → ∀ w w',
      ⟪X.coord c x w, X.coord c x w'⟫ = ⟪w, w'⟫)
    (hX : X.sections = contMDiffSections 𝓘(ℝ, E) ℝ F V)
    (hD : ∀ c : chartIndex 𝓘(ℝ, E) M, ∀ s, ∀ y ∈ (extChartAt 𝓘(ℝ, E) (c : M)).target,
      X.reading c (D s).1 y =
        (∑ i, a c i y (fderiv ℝ (X.reading c s.1) y (v i))) + b c y (X.reading c s.1 y))
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : M => TangentSpace 𝓘(ℝ, E) x}
    (hg : Riemannian.IsDiracType g D) (c : chartIndex 𝓘(ℝ, E) M)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a c i) (extChartAt 𝓘(ℝ, E) (c : M)).target) :
    ∃ g : ι → ι → E → ℝ,
      (∀ i j, ContDiffOn ℝ ∞ (g i j) (extChartAt 𝓘(ℝ, E) (c : M)).target) ∧
      (∀ i j, ∀ y ∈ (extChartAt 𝓘(ℝ, E) (c : M)).target, ∀ p q,
        ⟪a c i y p, a c j y q⟫ + ⟪a c j y p, a c i y q⟫ = 2 * g i j y * ⟪p, q⟫) ∧
      ∀ y ∈ (extChartAt 𝓘(ℝ, E) (c : M)).target, ∀ p : ι → F, p ≠ 0 →
        0 < ∑ i, ∑ j, g i j y * ⟪p i, p j⟫ := by
  obtain ⟨σ, h, hσ⟩ := exists_symbol hf hX hD
  obtain ⟨e, he⟩ := exists_norm_eq F zero_le_one
  obtain ⟨-, τ, hτ, τ', hadj, hcl⟩ := hg
  obtain rfl := eq_of_isPrincipalSymbol hf hX hτ (isPrincipalSymbol_of_commutator h).2
  have hN : ∀ x ∈ (extChartAt 𝓘(ℝ, E) (c : M)).source, ∀ u w w',
      ⟪X.coord c x (σ x (g.inner x u) w), X.coord c x (σ x (g.inner x u) w')⟫ =
        g.inner x u u * ⟪X.coord c x w, X.coord c x w'⟫ := fun x hx u w w' => by
    have h1 := congrArg (fun z => ⟪w, z⟫) (DFunLike.congr_fun (hcl x u u).1 w')
    have h2 : ⟪w, τ' x (g.inner x u) (σ x (g.inner x u) w') +
      τ' x (g.inner x u) (σ x (g.inner x u) w')⟫ = ⟪w, (2 * g.inner x u u) • w'⟫ := h1
    rw [inner_add_right, ← hadj, real_inner_smul_right] at h2
    rw [hi _ x hx, hi _ x hx]
    linarith
  have key : ∀ y ∈ (extChartAt 𝓘(ℝ, E) (c : M)).target, ∀ r : ι → ℝ, ∃ N : ℝ, (r ≠ 0 → 0 < N) ∧
      ∀ p q, ⟪∑ i, r i • a c i y p, ∑ i, r i • a c i y q⟫ = N * ⟪p, q⟫ := by
    intro y hy r
    have hx := (extChartAt 𝓘(ℝ, E) (c : M)).map_target hy
    obtain ⟨ξ, hξ⟩ := DualMetric.exists_apply_eq v (c := (c : M)) (by simpa using hx) r
    obtain ⟨u, hu⟩ := DualMetric.exists_inner_eq g _ ξ
    have h2 : ∀ i, g.inner _ u ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (c : M)).symmL ℝ _
        (v i)) = r i := fun i => (DFunLike.congr_fun hu _).trans (hξ i)
    refine ⟨g.inner _ u u, fun hr => g.pos _ u fun h0 => hr (funext fun i => ?_), fun p q => ?_⟩
    · rw [← h2, h0, map_zero]
      rfl
    · have h1 := hN _ hx u (X.vector c _ p) (X.vector c _ q)
      rw [hσ c _ hx, hσ c _ hx, X.coord_vector _ _ hx, X.coord_vector _ _ hx,
        (extChartAt 𝓘(ℝ, E) (c : M)).right_inv hy] at h1
      refine Eq.trans (congrArg₂ _ ?_ ?_) h1 <;>
        exact Finset.sum_congr rfl fun i _ => congrArg (· • _) (h2 i).symm
  choose! N hN hc using key
  refine ⟨fun i j y => ⟪a c i y e, a c j y e⟫, fun i j =>
    ((ha i).clm_apply contDiffOn_const).inner ℝ ((ha j).clm_apply contDiffOn_const),
    fun i j y hy p q => inner_add_of_conformal (hc y hy) he i j p q, fun y hy p hp =>
      sum_inner_mul_pos (fun r hr h0 => ?_) hp⟩
  have h1 := hc y hy r e e
  rw [h0, inner_zero_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one] at h1
  exact (hN y hy r hr).ne h1

/-- **Systems of Dirac type in the readings and operators of Dirac type.** Let the fibres of the
readings be the whole fibres of the bundle, with their inner products, and their smooth sections the
smooth sections. Then a linear map of the sections is a system of Dirac type for some coefficients
exactly if it is symmetric and of Dirac type for some Riemannian metric. -/
theorem exists_isDirac_iff (v : Basis ι ℝ E) (hf : ∀ x, X.fibre x = ⊤)
    (hi : ∀ c x, x ∈ (extChartAt 𝓘(ℝ, E) c).source → ∀ w w',
      ⟪X.coord c x w, X.coord c x w'⟫ = ⟪w, w'⟫)
    (hX : X.sections = contMDiffSections 𝓘(ℝ, E) ℝ F V) :
    letI := X.normedAddCommGroup μ
    letI := X.innerProductSpace μ
    ∀ T : End ℝ X.SmoothSection, (∃ a b, (X.readings μ).IsDirac v T a b) ↔
      T.IsSymmetric ∧ ∃ g, Riemannian.IsDiracType g ((LinearEquiv.ofEq _ _ hX).conj T) := by
  intro T
  let _ := X.normedAddCommGroup μ
  let _ := X.innerProductSpace μ
  let e := LinearEquiv.ofEq _ _ hX
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨h.isSymmetric, exists_isDiracType (μ := μ) (a := a) (b := b) hf hi hX
      (fun c s => h.read_apply c (e.symm s)) (fun s t => h.isSymmetric (e.symm s) (e.symm t))
      h.exists_gram⟩
  · rintro ⟨hT, g, hg⟩
    obtain ⟨σ, hσ⟩ := exists_linear_symbol hf hX hg.2.choose_spec.1
    choose a b ha hb hD using fun c : chartIndex 𝓘(ℝ, E) M => exists_coefficients hf hX v hσ (c : M)
    exact ⟨a, b, hT, ha, hb, fun c p => hD c (e p), fun c => exists_gram_of_isDiracType
      hf hi hX hD hg c (ha c)⟩

end Published3.Links.DiracReadings
