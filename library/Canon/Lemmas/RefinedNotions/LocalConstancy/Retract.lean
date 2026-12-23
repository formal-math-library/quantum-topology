/-
Local constancy of observables passes to retracts.
-/
import Canon.Lemmas.RefinedNotions.LocalConstancy.Criterion
import Canon.Lemmas.RefinedNotions.LocalConstancy.Fibrewise
import Canon.Lemmas.RefinedNotions.LocalConstancy.Pushforward

/-!
# Local constancy of observables on retracts

A map of the points and a matrix on the components that are compatible with the brackets push
observables of one theory forward to those of another one.  If the observables of a theory are a
retract of those of another one by such maps, and these take balls to balls, then they are locally
constant on balls if the others are.

## Main definitions

* `BVTheory.LInfinityTheory.Pulls`: compatibility with the brackets.

## Main results

* `BVTheory.isLocallyConstantOnBalls_of_retract`: local constancy on the retract.
* `BVTheory.isLocallyConstantOnBalls_of_joinPoint`: the case of a slice of `ℝⁿ⁺¹`.
-/

open PrefactorizationAlgebra Set Metric TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace BVTheory

variable {m n : ℕ} {T : LInfinityTheory m (EuclideanSpace ℝ (Fin m))}
  {T' : LInfinityTheory n (EuclideanSpace ℝ (Fin n))}

/-- The fields of `T'` are pulled back to those of `T` along `f` and `φ`, compatibly with the
brackets. -/
structure LInfinityTheory.Pulls (T : LInfinityTheory m (EuclideanSpace ℝ (Fin m)))
    (T' : LInfinityTheory n (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (φ : Matrix (Fin T.bundle.size) (Fin T'.bundle.size) ℝ) : Prop where
  /-- The map of the points is smooth. -/
  contMDiff : ContMDiff (𝓡 m) (𝓡 n) ∞ f
  /-- The matrix keeps the degree. -/
  eq_zero : ∀ a b, T.bundle.degree a ≠ T'.bundle.degree b → φ a b = 0
  /-- It keeps the fields. -/
  proj_mul : ∀ x, T.bundle.proj x * φ = φ * T'.bundle.proj (f x)
  /-- The brackets correspond. -/
  bracket_pullKernel : ∀ k s, IsSmoothKernel s → ∀ x a,
    T.bracket k (pullKernel f φ s) x a = ∑ b, φ a b * T'.bracket k s (f x) b

variable {F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin m))}
  {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle}
  {F' : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n))}
  {e' : ∀ U p, (F'.obj U).X p →ₗ[ℝ] Jet T'.bundle}
  {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
  {φ : Matrix (Fin T.bundle.size) (Fin T'.bundle.size) ℝ}

/-- The push-forward on elements of the algebras of observables. -/
theorem LInfinityTheory.Pulls.exists_eq_pushJet (hf : T.Pulls T' f φ)
    (hF : T.IsObservablesAlgebra F e) (hF' : T'.IsObservablesAlgebra F' e')
    {U : Opens (EuclideanSpace ℝ (Fin m))} {V : Opens (EuclideanSpace ℝ (Fin n))}
    (hUV : MapsTo f U V) {p : ℤ} (x : (F.obj U).X p) :
    ∃ y : (F'.obj V).X p, e' V p y = pushJet f φ (e U p x) :=
  (hF'.range_eq V p).superset (pushJet_mem hf.contMDiff hf.eq_zero hf.proj_mul hUV
    ((hF.range_eq U p).subset ⟨x, rfl⟩))

/-- **Local constancy on balls passes to retracts.** -/
theorem isLocallyConstantOnBalls_of_retract (hF : T.IsObservablesAlgebra F e)
    (hF' : T'.IsObservablesAlgebra F' e') (hf : T.Pulls T' f φ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {ψ : Matrix (Fin T'.bundle.size) (Fin T.bundle.size) ℝ} (hg : T'.Pulls T g ψ)
    (hgf : g ∘ f = id) (hφψ : φ * ψ = 1)
    (hball : ∀ c c' r r', 0 < r → ball c r ⊆ ball c' r' → ball (f c) r ⊆ ball (f c') r')
    (hfb : ∀ c r, MapsTo f (ball c r) (ball (f c) r))
    (hgb : ∀ c r, MapsTo g (ball (f c) r) (ball c r)) (h : F'.IsLocallyConstantOnBalls) :
    F.IsLocallyConstantOnBalls := by
  refine fun c c' r r' hr hr' hcc => (CochainComplex.quasiIso_iff_relativeBoundary _).2 ?_
  rintro i _ _ _ rfl rfl rfl x y hx hxy
  have hcc' : (⟨ball (f c) r, isOpen_ball⟩ : Opens _) ≤ ⟨ball (f c') r', isOpen_ball⟩ :=
    hball c c' r r' hr hcc
  obtain ⟨x₁, hx₁⟩ := hf.exists_eq_pushJet hF hF' (V := ⟨ball (f c) r, isOpen_ball⟩) (hfb c r) x
  obtain ⟨y₁, hy₁⟩ := hf.exists_eq_pushJet hF hF' (V := ⟨ball (f c') r', isOpen_ball⟩)
    (hfb c' r') y
  have hpush := pushJet_ceDifferential hf.contMDiff hf.eq_zero hf.bracket_pullKernel
  have hpush' := pushJet_ceDifferential hg.contMDiff hg.eq_zero hg.bracket_pullKernel
  have hback : ∀ U p (x : (F.obj U).X p), pushJet g ψ (pushJet f φ (e U p x)) = e U p x :=
    fun U p x => by
      rw [pushJet_pushJet hg.contMDiff, hgf, hφψ]
      exact pushJet_id ((hF.range_eq U p).subset ⟨x, rfl⟩)
  obtain ⟨x₂, y₂, h1, h2⟩ := (CochainComplex.quasiIso_iff_relativeBoundary _).1
    (h (f c) (f c') r r' hr hr' hcc') i _ _ _ rfl rfl rfl x₁ y₁
    (hF'.injective _ _ (by
      rw [hF'.map_d, hx₁, ← hpush, ← hF.map_d, hx, map_zero, map_zero, map_zero]))
    (hF'.injective _ _ (by
      rw [map_add, hF'.map_extend, hF'.map_d, hx₁, hy₁, ← hpush, ← map_add, ← hF.map_d,
        ← hF.map_extend hcc, ← map_add, hxy, map_zero, map_zero, map_zero]))
  obtain ⟨x₃, hx₃⟩ := hg.exists_eq_pushJet hF' hF (V := ⟨ball c r, isOpen_ball⟩) (hgb c r) x₂
  obtain ⟨y₃, hy₃⟩ := hg.exists_eq_pushJet hF' hF (V := ⟨ball c' r', isOpen_ball⟩) (hgb c' r') y₂
  refine ⟨x₃, y₃, hF.injective _ _ ?_, hF.injective _ _ ?_⟩
  · rw [hF.map_d, hx₃, ← hpush', ← hF'.map_d, h1, map_neg, map_neg, hx₁, hback, map_neg]
  · rw [map_add, hF.map_extend, hF.map_d, hx₃, hy₃, ← hpush', ← map_add, ← hF'.map_d,
      ← hF'.map_extend hcc', ← map_add, h2, hy₁, hback]

/-- A ball in another one of a normed space leaves room for the distance of the centres. -/
theorem add_dist_le_of_ball_subset_ball {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] {c c' : X} {r r' : ℝ} (hr : 0 < r) (h : ball c r ⊆ ball c' r') :
    r + dist c c' ≤ r' := by
  obtain ⟨u, hu, hcu⟩ : ∃ u : X, ‖u‖ = 1 ∧ c - c' = dist c c' • u := by
    rcases eq_or_ne c c' with rfl | hne
    · obtain ⟨u, hu⟩ := exists_norm_eq X zero_le_one
      exact ⟨u, hu, by simp⟩
    · have h0 : ‖c - c'‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne)
      exact ⟨‖c - c'‖⁻¹ • (c - c'), by simp [norm_smul, h0], by
        rw [dist_eq_norm, smul_smul, mul_inv_cancel₀ h0, one_smul]⟩
  by_contra! hlt
  have hs : max 0 (r' - dist c c') < r := max_lt hr (by linarith)
  have hmem := h (show c + max 0 (r' - dist c c') • u ∈ ball c r by
    rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (le_max_left _ _)])
  have e : c + max 0 (r' - dist c c') • u - c' = (dist c c' + max 0 (r' - dist c c')) • u := by
    rw [add_smul, ← hcu]
    abel
  rw [mem_ball, dist_eq_norm, e, norm_smul, hu, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hmem
  linarith [le_max_right 0 (r' - dist c c')]

/-- **Local constancy on balls passes to a slice** when the observables there are a retract. -/
theorem isLocallyConstantOnBalls_of_joinPoint {n : ℕ} (hn : 0 < n)
    {T : LInfinityTheory n (EuclideanSpace ℝ (Fin n))}
    {T' : LInfinityTheory (n + 1) (EuclideanSpace ℝ (Fin (n + 1)))}
    {F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n))}
    {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle} (hF : T.IsObservablesAlgebra F e)
    {F' : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    {e' : ∀ U p, (F'.obj U).X p →ₗ[ℝ] Jet T'.bundle} (hF' : T'.IsObservablesAlgebra F' e')
    {φ : Matrix (Fin T.bundle.size) (Fin T'.bundle.size) ℝ}
    {ψ : Matrix (Fin T'.bundle.size) (Fin T.bundle.size) ℝ}
    (hφ : T.Pulls T' (fun x => joinPoint x 0) φ) (hψ : T'.Pulls T initPoint ψ) (hφψ : φ * ψ = 1)
    (h : F'.IsLocallyConstantOnBalls) : F.IsLocallyConstantOnBalls := by
  have : NeZero n := ⟨hn.ne'⟩
  have hjoin : ∀ x y : EuclideanSpace ℝ (Fin n), dist (joinPoint x 0) (joinPoint y 0) = dist x y :=
    fun x y => by simp [EuclideanSpace.dist_eq, Fin.sum_univ_castSucc, joinPoint]
  refine isLocallyConstantOnBalls_of_retract hF hF' hφ hψ (funext fun x => initPoint_joinPoint x 0)
    hφψ (fun c c' r r' hr hc => ball_subset_ball' ?_) (fun c r x hx => ?_) (fun c r y hy => ?_) h
  · rw [hjoin]
    exact add_dist_le_of_ball_subset_ball hr hc
  · rwa [mem_ball, hjoin]
  · rw [mem_ball] at hy ⊢
    refine lt_of_le_of_lt ?_ hy
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_castSucc]
    refine Real.sqrt_le_sqrt (le_add_of_le_of_nonneg (le_of_eq ?_) (by positivity))
    simp [initPoint, joinPoint]

end BVTheory
