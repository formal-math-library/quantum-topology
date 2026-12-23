import Canon.Lemmas.MicrolocalSheaf.Assembly.Classes

/-!
# Covectors of kernels over open sets of parameters

The conormal of the diagonal over an open subset `W` of `M`, its lift by a family over an open set
of times, and the inclusion of the product of `M` with these open sets into `M × (M × ℝ)`.

## Main statements

* `MicrolocalSheaf.isAdmissible_conormalDiagonal`, `MicrolocalSheaf.kernelLift_congr`.
-/

universe u

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M]

/-- The non-zero covectors `(ξ, -ξ)` at the points `(y, y)` with `y` in `W`. -/
def conormalDiagonal (W : Opens M) :
    Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ, E)) (M × W)) :=
  {Q | ∃ q ∈ puncturedCotangent 𝓘(ℝ, E), ∃ y : W, (y : M) = q.proj ∧ Q.proj = (q.proj, y) ∧
    (Q.2 : E × E →L[ℝ] ℝ) = (covector q).coprod (-covector q)}

/-- The lift of the conormal of the diagonal over `W` by a family, at the times in `T`. -/
def kernelLift (A : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M)
    (W : Opens M) (T : Opens ℝ) :
    Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) (M × (W × T))) :=
  {Q | ∃ q ∈ puncturedCotangent 𝓘(ℝ, E), ∃ y : W, ∃ t : T, (y : M) = q.proj ∧
    Q.proj = ((A (t, q)).proj, y, t) ∧ (Q.2 : E × E × ℝ →L[ℝ] ℝ) = (covector (A (t, q))).coprod
      ((-covector q).coprod (timeCovariable A (t, q) • ContinuousLinearMap.id ℝ ℝ))}

omit [FiniteDimensional ℝ E] in
/-- The lift only depends on the family near the covectors over `W` and the times in `T`. -/
theorem kernelLift_congr
    {A B : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M}
    {W : Opens M} {T : Opens ℝ}
    (h : ∀ t ∈ T, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E), q.proj ∈ W →
      A (t, q) = B (t, q) ∧ timeCovariable A (t, q) = timeCovariable B (t, q)) :
    kernelLift A W T = kernelLift B W T := by
  ext Q
  constructor
  · rintro ⟨q, hq, y, t, hy, h₁, h₂⟩
    obtain ⟨e₁, e₂⟩ := h t t.2 q hq (hy ▸ y.2)
    rw [e₁] at h₁ h₂
    rw [e₂] at h₂
    exact ⟨q, hq, y, t, hy, h₁, h₂⟩
  · rintro ⟨q, hq, y, t, hy, h₁, h₂⟩
    obtain ⟨e₁, e₂⟩ := h t t.2 q hq (hy ▸ y.2)
    rw [← e₁] at h₁ h₂
    rw [← e₂] at h₂
    exact ⟨q, hq, y, t, hy, h₁, h₂⟩

omit [FiniteDimensional ℝ E] in
/-- The conormal of the diagonal is admissible. -/
theorem isAdmissible_conormalDiagonal (W : Opens M) :
    IsAdmissible (conormalDiagonal (E := E) W) := by
  rintro Q ⟨q, hq, y, -, h₁, h₂⟩
  refine fun hz ↦ hq ?_
  change (Q.2 : E × E →L[ℝ] ℝ).comp (.inl ℝ E E) = 0 at hz
  have h : (Q.2 : E × E →L[ℝ] ℝ).comp (.inl ℝ E E) = covector q := by
    rw [h₂]
    exact ContinuousLinearMap.coprod_comp_inl (covector q) (-covector q)
  exact (h.symm.trans hz : covector q = 0)

/-- The inclusion of `M × W`, for `W` open, into `M × M`. -/
abbrev parameterInclusion (W : Opens M) : TopCat.of (M × W) ⟶ TopCat.of (M × M) :=
  TopCat.ofHom ⟨fun z => (z.1, (z.2 : M)), by fun_prop⟩

/-- The inclusion of `M × (W × T)`, for open sets `W` of `M` and `T` of times in `J`, into
`M × (M × J)`. -/
abbrev kernelInclusion {T J : Opens ℝ} (W : Opens M) (h : T ≤ J) :
    TopCat.of (M × (W × T)) ⟶ TopCat.of (M × (M × J)) :=
  TopCat.ofHom ⟨fun z => (z.1, (z.2.1 : M), Set.inclusion h z.2.2),
    continuous_fst.prodMk ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_inclusion h).comp (continuous_snd.comp continuous_snd)))⟩

/-- The slice at time `c` of the product of `M` with `W × T`. -/
abbrev kernelSlice {T : Opens ℝ} (W : Opens M) (c : T) :
    TopCat.of (M × W) ⟶ TopCat.of (M × (W × T)) :=
  TopCat.ofHom ⟨fun z => (z.1, z.2, c), by fun_prop⟩

/-- The graph of a time function, as a map from `M × P` to `M × (P × ℝ)`. -/
abbrev timeGraph {P : Type u} [TopologicalSpace P] (σ : C(P, ℝ)) :
    TopCat.of (M × P) ⟶ TopCat.of (M × (P × ℝ)) :=
  TopCat.ofHom ⟨fun z => (z.1, z.2, σ z.2), by fun_prop⟩

end MicrolocalSheaf
