import Canon.Lemmas.MicrolocalSheaf.Assembly.Transport

/-!
# Lifts and slices along open embeddings

An open embedding `ι : M₀ → M` of the base which intertwines a family `A₀` of transformations of
covectors of `M₀` with a family `A` of `M`, together with an embedding of the parameters, pulls
lifts and slices by `A` back to lifts and slices by `A₀`.

## Main statements

* `MicrolocalSheaf.restrictCovectors_familyLift`, `MicrolocalSheaf.restrictCovectors_familySlice`.
-/

universe w u

open Set
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

section Linear

variable {V W V' W' : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
  [TopologicalSpace V'] [AddCommGroup V'] [Module ℝ V']
  [TopologicalSpace W'] [AddCommGroup W'] [Module ℝ W']

/-- A functional composed with a product of maps, on the first factor. -/
theorem comp_prodMap_inl (φ : V × W →L[ℝ] ℝ) (f : V' →L[ℝ] V) (g : W' →L[ℝ] W) :
    (φ.comp (f.prodMap g)).comp (.inl ℝ V' W') = (φ.comp (.inl ℝ V W)).comp f := by
  ext v
  simp

/-- A functional composed with a product of maps, on the second factor. -/
theorem comp_prodMap_inr (φ : V × W →L[ℝ] ℝ) (f : V' →L[ℝ] V) (g : W' →L[ℝ] W) :
    (φ.comp (f.prodMap g)).comp (.inr ℝ V' W') = (φ.comp (.inr ℝ V W)).comp g := by
  ext v
  simp

/-- A coproduct composed with a product of maps. -/
theorem coprod_comp_prodMap (a : V →L[ℝ] ℝ) (b : W →L[ℝ] ℝ) (f : V' →L[ℝ] V) (g : W' →L[ℝ] W) :
    (a.coprod b).comp (f.prodMap g) = (a.comp f).coprod (b.comp g) := by
  ext v <;> simp

/-- Composition is linear in the first argument. -/
theorem add_smul_comp (b d : V →L[ℝ] ℝ) (c : ℝ) (f : V' →L[ℝ] V) :
    (b + c • d).comp f = b.comp f + c • d.comp f := by
  ext v
  simp

end Linear

section Product

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace E₀ M₀]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {P' : Type*} [TopologicalSpace P'] [ChartedSpace H'' P']
  {ι : M₀ → M} {π : P' → P}

/-- The parts of a covector pulled back along a product of maps. -/
theorem parts_of_restrict {q : Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (M × P)}
    {r : Manifold.CotangentBundle (𝓘(ℝ, E₀).prod I'') (M₀ × P')}
    (hι : MDifferentiable 𝓘(ℝ, E₀) 𝓘(ℝ, E) ι) (hπ : MDifferentiable I'' I' π)
    (h : r ∈ restrictCovectors (𝓘(ℝ, E₀).prod I'') (𝓘(ℝ, E).prod I') (Prod.map ι π) {q}) :
    basePart r ∈ restrictCovectors 𝓘(ℝ, E₀) 𝓘(ℝ, E) ι {basePart q} ∧ q.proj.2 = π r.proj.2 ∧
      parameterPart r = (parameterPart q).comp (mfderiv I'' I' π r.proj.2 : E'' →L[ℝ] E') := by
  obtain ⟨q, rfl, h₁, h₂⟩ := h
  have hd : (mfderiv (𝓘(ℝ, E₀).prod I'') (𝓘(ℝ, E).prod I') (Prod.map ι π) r.proj :
      E₀ × E'' →L[ℝ] E × E') =
      (mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) ι r.proj.1 : E₀ →L[ℝ] E).prodMap
        (mfderiv I'' I' π r.proj.2 : E'' →L[ℝ] E') :=
    mfderiv_prodMap (hι _) (hπ _)
  rw [hd] at h₂
  exact ⟨⟨_, rfl, congrArg Prod.fst h₁, (congrArg (ContinuousLinearMap.comp ·
      (.inl ℝ E₀ E'')) h₂).trans (comp_prodMap_inl _ _ _)⟩, congrArg Prod.snd h₁,
    (congrArg (ContinuousLinearMap.comp · (.inr ℝ E₀ E'')) h₂).trans (comp_prodMap_inr _ _ _)⟩

/-- A covector given by a coproduct pulls back to a coproduct along a product of maps. -/
theorem mem_restrict_coprod {q : Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (M × P)}
    {r : Manifold.CotangentBundle (𝓘(ℝ, E₀).prod I'') (M₀ × P')} {a : E →L[ℝ] ℝ} {b : E' →L[ℝ] ℝ}
    (hι : MDifferentiable 𝓘(ℝ, E₀) 𝓘(ℝ, E) ι) (hπ : MDifferentiable I'' I' π)
    (hp : q.proj = Prod.map ι π r.proj) (hq : (q.2 : E × E' →L[ℝ] ℝ) = a.coprod b) :
    r ∈ restrictCovectors (𝓘(ℝ, E₀).prod I'') (𝓘(ℝ, E).prod I') (Prod.map ι π) {q} ↔
      (r.2 : E₀ × E'' →L[ℝ] ℝ) =
        (a.comp (mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) ι r.proj.1 : E₀ →L[ℝ] E)).coprod
          (b.comp (mfderiv I'' I' π r.proj.2 : E'' →L[ℝ] E')) := by
  have hd : (mfderiv (𝓘(ℝ, E₀).prod I'') (𝓘(ℝ, E).prod I') (Prod.map ι π) r.proj :
      E₀ × E'' →L[ℝ] E × E') =
      (mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) ι r.proj.1 : E₀ →L[ℝ] E).prodMap
        (mfderiv I'' I' π r.proj.2 : E'' →L[ℝ] E') :=
    mfderiv_prodMap (hι _) (hπ _)
  have key : (q.2 : E × E' →L[ℝ] ℝ).comp
      (mfderiv (𝓘(ℝ, E₀).prod I'') (𝓘(ℝ, E).prod I') (Prod.map ι π) r.proj :
        E₀ × E'' →L[ℝ] E × E') =
      (a.comp (mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) ι r.proj.1 : E₀ →L[ℝ] E)).coprod
        (b.comp (mfderiv I'' I' π r.proj.2 : E'' →L[ℝ] E')) := by
    rw [hd, hq]
    exact coprod_comp_prodMap a b _ _
  constructor
  · rintro ⟨_, rfl, -, h⟩
    exact h.trans key
  · exact fun h ↦ ⟨q, rfl, hp, h.trans key.symm⟩

end Product

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {E₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace E₀ M₀] [IsManifold 𝓘(ℝ, E₀) ∞ M₀]

/-- The map `ι` carries the family `A₀` of covectors of `M₀` to the family `A`, which moves
nothing from outside the image of `ι` into it. -/
structure Intertwines (ι : M₀ → M)
    (A₀ : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E₀) M₀ → Manifold.CotangentBundle 𝓘(ℝ, E₀) M₀)
    (A : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M) : Prop where
  map_mem : ∀ t, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E), ∀ q₀,
    q₀ ∈ restrictCovectors 𝓘(ℝ, E₀) 𝓘(ℝ, E) ι {q} →
      A₀ (t, q₀) ∈ restrictCovectors 𝓘(ℝ, E₀) 𝓘(ℝ, E) ι {A (t, q)}
  mem_range : ∀ t, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E),
    (A (t, q)).proj ∈ range ι → q.proj ∈ range ι
  differentiable : ∀ t, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E), ∀ q₀,
    q₀ ∈ restrictCovectors 𝓘(ℝ, E₀) 𝓘(ℝ, E) ι {q} →
      MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E₀) (fun s ↦ (A₀ (s, q₀)).proj) t

variable {ι : M₀ → M}
  {A₀ : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E₀) M₀ → Manifold.CotangentBundle 𝓘(ℝ, E₀) M₀}
  {A : ℝ × Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₀] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, E₀) ∞ M₀] in
/-- Intertwined families have the same time covariable. -/
theorem Intertwines.timeCovariable_eq (h : Intertwines ι A₀ A)
    (hι : MDifferentiable 𝓘(ℝ, E₀) 𝓘(ℝ, E) ι) {t : ℝ}
    {q : Manifold.CotangentBundle 𝓘(ℝ, E) M} (hq : q ∈ puncturedCotangent 𝓘(ℝ, E))
    {q₀ : Manifold.CotangentBundle 𝓘(ℝ, E₀) M₀}
    (hq₀ : q₀ ∈ restrictCovectors 𝓘(ℝ, E₀) 𝓘(ℝ, E) ι {q}) :
    timeCovariable A₀ (t, q₀) = timeCovariable A (t, q) := by
  obtain ⟨_, rfl, h₁, h₂⟩ := h.map_mem t q hq q₀ hq₀
  have hc : (fun s ↦ (A (s, q)).proj) = ι ∘ fun s ↦ (A₀ (s, q₀)).proj := funext fun s ↦ by
    obtain ⟨_, rfl, e, -⟩ := h.map_mem s q hq q₀ hq₀
    exact e
  simp only [timeCovariable, covector]
  rw [hc, mfderiv_comp t (hι _) (h.differentiable t q hq q₀ hq₀), h₂]
  rfl

variable
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {P' : Type*} [TopologicalSpace P'] [ChartedSpace H'' P']
  {π : P' → P}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₀] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, E₀) ∞ M₀] in
/-- A slice pulls back to the slice by the intertwined family. -/
theorem restrictCovectors_familySlice (h : Intertwines ι A₀ A)
    (hι : IsSmoothOpenEmbedding 𝓘(ℝ, E₀) 𝓘(ℝ, E) ι) (hπ : MDifferentiable I'' I' π)
    {σ : P → ℝ} (hσ : MDifferentiable I' 𝓘(ℝ, ℝ) σ)
    {B : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (M × P))} (hB : IsAdmissible B) :
    restrictCovectors (𝓘(ℝ, E₀).prod I'') (𝓘(ℝ, E).prod I') (Prod.map ι π) (familySlice A σ B) =
      familySlice A₀ (σ ∘ π)
        (restrictCovectors (𝓘(ℝ, E₀).prod I'') (𝓘(ℝ, E).prod I') (Prod.map ι π) B) := by
  have hι' : MDifferentiable 𝓘(ℝ, E₀) 𝓘(ℝ, E) ι := hι.contMDiff.mdifferentiable one_ne_zero
  have hσπ : ∀ y, timeDifferential I'' (σ ∘ π) y =
      (timeDifferential I' σ (π y)).comp (mfderiv I'' I' π y : E'' →L[ℝ] E') :=
    fun y ↦ mfderiv_comp y (hσ _) (hπ y)
  ext R
  constructor
  · rintro ⟨Q, ⟨q, hq, h₁, h₂⟩, hQ₁, hQ₂⟩
    have hp : q.proj.2 = π R.proj.2 := (congrArg Prod.snd h₁).symm.trans (congrArg Prod.snd hQ₁)
    have hx : (A (σ q.proj.2, basePart q)).proj = ι R.proj.1 :=
      (congrArg Prod.fst h₁).symm.trans (congrArg Prod.fst hQ₁)
    obtain ⟨x, hx₀⟩ := h.mem_range _ _ (hB q hq) ⟨_, hx.symm⟩
    let q₀ : Manifold.CotangentBundle (𝓘(ℝ, E₀).prod I'') (M₀ × P') :=
      ⟨(x, R.proj.2), (q.2 : E × E' →L[ℝ] ℝ).comp
        (mfderiv (𝓘(ℝ, E₀).prod I'') (𝓘(ℝ, E).prod I') (Prod.map ι π) (x, R.proj.2) :
          E₀ × E'' →L[ℝ] E × E')⟩
    have hq₀ : q₀ ∈ restrictCovectors _ _ (Prod.map ι π) {q} :=
      ⟨q, rfl, Prod.ext hx₀.symm hp, rfl⟩
    obtain ⟨hb, -, hpar⟩ := parts_of_restrict hι' hπ hq₀
    obtain ⟨_, rfl, e₁, e₂⟩ := h.map_mem (σ q.proj.2) _ (hB q hq) _ hb
    have hr : (A₀ (σ q.proj.2, basePart q₀)).proj = R.proj.1 :=
      hι.isOpenEmbedding.injective (e₁.symm.trans hx)
    refine ⟨q₀, restrictCovectors_mono (singleton_subset_iff.2 hq) hq₀, ?_, ?_⟩
    · change R.proj = ((A₀ (σ (π R.proj.2), basePart q₀)).proj, R.proj.2)
      rw [← hp, hr]
    · rw [(mem_restrict_coprod hι' hπ hQ₁ h₂).1 ⟨Q, rfl, hQ₁, hQ₂⟩]
      change _ = (covector (A₀ (σ (π R.proj.2), basePart q₀))).coprod (parameterPart q₀ +
        timeCovariable A₀ (σ (π R.proj.2), basePart q₀) •
          timeDifferential I'' (σ ∘ π) R.proj.2)
      have e₂' : covector (A₀ (σ q.proj.2, basePart q₀)) =
          (covector (A (σ q.proj.2, basePart q))).comp
            (mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) ι R.proj.1 : E₀ →L[ℝ] E) := hr ▸ e₂
      rw [← hp, h.timeCovariable_eq hι' (hB q hq) hb, hpar, hσπ, ← hp, e₂']
      exact congrArg _ (add_smul_comp _ _ _ _)
  · rintro ⟨q₀, ⟨q, hq, hq₁, hq₂⟩, h₁, h₂⟩
    obtain ⟨hb, hp, hpar⟩ := parts_of_restrict hι' hπ ⟨q, rfl, hq₁, hq₂⟩
    obtain ⟨_, rfl, e₁, e₂⟩ := h.map_mem (σ q.proj.2) _ (hB q hq) _ hb
    have hR₂ : R.proj.2 = q₀.proj.2 := by rw [h₁]
    have hR₁ : R.proj.1 = (A₀ (σ q.proj.2, basePart q₀)).proj := by
      rw [hp]; exact congrArg Prod.fst h₁
    let Q : Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (M × P) :=
      ⟨((A (σ q.proj.2, basePart q)).proj, q.proj.2),
        (covector (A (σ q.proj.2, basePart q))).coprod (parameterPart q +
          timeCovariable A (σ q.proj.2, basePart q) • timeDifferential I' σ q.proj.2)⟩
    have hQ : Q.proj = Prod.map ι π R.proj :=
      Prod.ext (e₁.trans (congrArg ι hR₁.symm)) (hp.trans (congrArg π hR₂.symm))
    have hQmem : Q ∈ familySlice A σ B := ⟨q, hq, rfl, rfl⟩
    refine restrictCovectors_mono (singleton_subset_iff.2 hQmem)
      ((mem_restrict_coprod (q := Q) hι' hπ hQ rfl).2 ?_)
    rw [h₂]
    simp only [Function.comp_apply, ← hp, ← h.timeCovariable_eq hι' (hB q hq) hb]
    rw [hσπ, ← hp, hpar, hR₁, hR₂]
    exact congrArg₂ ContinuousLinearMap.coprod e₂ (add_smul_comp _ _ _ _).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₀] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, E₀) ∞ M₀] in
/-- A lift pulls back to the lift by the intertwined family. -/
theorem restrictCovectors_familyLift (h : Intertwines ι A₀ A)
    (hι : IsSmoothOpenEmbedding 𝓘(ℝ, E₀) 𝓘(ℝ, E) ι) (hπ : MDifferentiable I'' I' π)
    {B : Set (Manifold.CotangentBundle (𝓘(ℝ, E).prod I') (M × P))} (hB : IsAdmissible B) :
    restrictCovectors (𝓘(ℝ, E₀).prod (I''.prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ)))
        (Prod.map ι (Prod.map π id)) (familyLift A B) =
      familyLift A₀
        (restrictCovectors (𝓘(ℝ, E₀).prod I'') (𝓘(ℝ, E).prod I') (Prod.map ι π) B) := by
  have hι' : MDifferentiable 𝓘(ℝ, E₀) 𝓘(ℝ, E) ι := hι.contMDiff.mdifferentiable one_ne_zero
  have hπ' : MDifferentiable (I''.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ))
      (Prod.map π (id : ℝ → ℝ)) := hπ.prodMap mdifferentiable_id
  have key : ∀ (y : P' × ℝ) (b : E' →L[ℝ] ℝ) (c : ℝ),
      (b.coprod (c • ContinuousLinearMap.id ℝ ℝ)).comp
          (mfderiv (I''.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) (Prod.map π (id : ℝ → ℝ)) y :
            E'' × ℝ →L[ℝ] E' × ℝ) =
        (b.comp (mfderiv I'' I' π y.1 : E'' →L[ℝ] E')).coprod
          (c • ContinuousLinearMap.id ℝ ℝ) := by
    intro y b c
    have hd : (mfderiv (I''.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) (Prod.map π (id : ℝ → ℝ)) y :
        E'' × ℝ →L[ℝ] E' × ℝ) = (mfderiv I'' I' π y.1 : E'' →L[ℝ] E').prodMap
          (ContinuousLinearMap.id ℝ ℝ) :=
      (mfderiv_prodMap (hπ _) mdifferentiableAt_id).trans (by rw [mfderiv_id]; rfl)
    rw [hd]
    exact coprod_comp_prodMap b _ _ _ |>.trans (congrArg _ (ContinuousLinearMap.comp_id _))
  ext R
  constructor
  · rintro ⟨Q, ⟨q, hq, t, h₁, h₂⟩, hQ₁, hQ₂⟩
    have hp : q.proj.2 = π R.proj.2.1 :=
      (congrArg (fun z ↦ z.2.1) h₁).symm.trans (congrArg (fun z ↦ z.2.1) hQ₁)
    have ht : t = R.proj.2.2 :=
      (congrArg (fun z ↦ z.2.2) h₁).symm.trans (congrArg (fun z ↦ z.2.2) hQ₁)
    have hx : (A (t, basePart q)).proj = ι R.proj.1 :=
      (congrArg Prod.fst h₁).symm.trans (congrArg Prod.fst hQ₁)
    obtain ⟨x, hx₀⟩ := h.mem_range _ _ (hB q hq) ⟨_, hx.symm⟩
    let q₀ : Manifold.CotangentBundle (𝓘(ℝ, E₀).prod I'') (M₀ × P') :=
      ⟨(x, R.proj.2.1), (q.2 : E × E' →L[ℝ] ℝ).comp
        (mfderiv (𝓘(ℝ, E₀).prod I'') (𝓘(ℝ, E).prod I') (Prod.map ι π) (x, R.proj.2.1) :
          E₀ × E'' →L[ℝ] E × E')⟩
    have hq₀ : q₀ ∈ restrictCovectors _ _ (Prod.map ι π) {q} :=
      ⟨q, rfl, Prod.ext hx₀.symm hp, rfl⟩
    obtain ⟨hb, -, hpar⟩ := parts_of_restrict hι' hπ hq₀
    obtain ⟨_, rfl, e₁, e₂⟩ := h.map_mem t _ (hB q hq) _ hb
    have hr : (A₀ (t, basePart q₀)).proj = R.proj.1 :=
      hι.isOpenEmbedding.injective (e₁.symm.trans hx)
    have e₂' : covector (A₀ (t, basePart q₀)) = (covector (A (t, basePart q))).comp
        (mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) ι R.proj.1 : E₀ →L[ℝ] E) := hr ▸ e₂
    refine ⟨q₀, restrictCovectors_mono (singleton_subset_iff.2 hq) hq₀, t, ?_, ?_⟩
    · rw [hr, ht]
    · rw [(mem_restrict_coprod hι' hπ' hQ₁ h₂).1 ⟨Q, rfl, hQ₁, hQ₂⟩, key, e₂',
        h.timeCovariable_eq hι' (hB q hq) hb, hpar]
      rfl
  · rintro ⟨q₀, ⟨q, hq, hq₁, hq₂⟩, t, h₁, h₂⟩
    obtain ⟨hb, hp, hpar⟩ := parts_of_restrict hι' hπ ⟨q, rfl, hq₁, hq₂⟩
    obtain ⟨_, rfl, e₁, e₂⟩ := h.map_mem t _ (hB q hq) _ hb
    have hR₁ : R.proj.1 = (A₀ (t, basePart q₀)).proj := congrArg Prod.fst h₁
    have hR₂ : R.proj.2.1 = q₀.proj.2 := congrArg (fun z ↦ z.2.1) h₁
    have hR₃ : R.proj.2.2 = t := congrArg (fun z ↦ z.2.2) h₁
    let Q : Manifold.CotangentBundle (𝓘(ℝ, E).prod (I'.prod 𝓘(ℝ, ℝ))) (M × (P × ℝ)) :=
      ⟨((A (t, basePart q)).proj, q.proj.2, t),
        (covector (A (t, basePart q))).coprod ((parameterPart q).coprod
          (timeCovariable A (t, basePart q) • ContinuousLinearMap.id ℝ ℝ))⟩
    have hQ : Q.proj = Prod.map ι (Prod.map π id) R.proj :=
      Prod.ext (e₁.trans (congrArg ι hR₁.symm))
        (Prod.ext (hp.trans (congrArg π hR₂.symm)) hR₃.symm)
    have hQmem : Q ∈ familyLift A B := ⟨q, hq, t, rfl, rfl⟩
    refine restrictCovectors_mono (singleton_subset_iff.2 hQmem)
      ((mem_restrict_coprod (q := Q) hι' hπ' hQ rfl).2 ?_)
    rw [h₂, key, hR₁, hR₂, h.timeCovariable_eq hι' (hB q hq) hb, hpar]
    exact congrArg₂ ContinuousLinearMap.coprod e₂ rfl

end MicrolocalSheaf
