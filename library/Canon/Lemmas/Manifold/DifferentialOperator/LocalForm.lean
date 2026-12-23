/-
The local form of a differential operator between bundles in a patch.
-/
import Canon.Geometry.Manifold.DifferentialOperator.Symbol
import Canon.Lemmas.Analysis.DifferentialOperator.JetFunctional
import Canon.Lemmas.Analysis.EllipticTorus.Symbol
import Canon.Lemmas.Manifold.DifferentialOperator.Basic
import Canon.Lemmas.Manifold.EllipticPatch.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The local form of a differential operator

A map between smooth sections whose iterated commutators with smooth functions vanish from the
step `m + 1` on is, in every patch and pair of trivialisations, a sum `∑ a α ∂ᵅ` over `|α| ≤ m`
with smooth matrices `a α`, and its principal symbol is read from the coefficients with
`|α| = m`.

The proof: such an operator kills at `x` the products of more than `m` functions vanishing at `x`
with a section, and it is local; so its value at a point of the patch is a functional of the
`m`-jet, and `DifferentialOperator.exists_smooth_coefficients` applies.

## Main results

* `Manifold.IsDifferentialOperator.apply_prod_smulFun_eq_zero`: products of vanishing functions.
* `Manifold.IsDifferentialOperator.exists_localForm`: the local form with the symbol.
-/

open Bundle Set Function Filter EllipticTorus EllipticPatch
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

section Products

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module 𝕜 (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]

/-- An operator of order at most `m` kills at `x` the product of more than `m` functions that
vanish at `x` with any section. -/
theorem IsDifferentialOperator.apply_prod_smulFun_eq_zero {m : ℕ}
    {D : contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F' W}
    (hD : IsDifferentialOperator m D) {x : M} (l : List C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hl : m < l.length) (h0 : ∀ f ∈ l, f x = 0) (s : contMDiffSections I 𝕜 F V) :
    (D (contMDiffSections.smulFun l.prod s)).1 x = 0 := by
  induction l generalizing m D with
  | nil => simp at hl
  | cons f l ih =>
    have hsplit : contMDiffSections.smulFun (f * l.prod) s =
        contMDiffSections.smulFun f (contMDiffSections.smulFun l.prod s) :=
      Subtype.ext (funext fun y => by simp [smul_smul])
    have key : (D (contMDiffSections.smulFun (f * l.prod) s)).1 x =
        (commutatorFun D f (contMDiffSections.smulFun l.prod s)).1 x := by
      rw [hsplit]
      simp [commutatorFun, h0 f List.mem_cons_self]
    rw [List.prod_cons, key]
    rcases m with _ | m
    · simp [hD f]
    · exact ih (hD f) (by simpa using hl) fun g hg => h0 g (List.mem_cons_of_mem f hg)

omit [IsScalarTower ℝ 𝕜 F] in
/-- The values of a product of smooth functions. -/
theorem coe_list_prod (l : List C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (y : M) :
    l.prod y = (l.map fun f => f y).prod := by
  induction l with
  | nil => rfl
  | cons f l ih => simp [← ih]

end Products

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, TopologicalSpace (W x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x, Module ℝ (W x)]
  [FiberBundle F' W] [VectorBundle 𝕜 F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W (𝓡 n)]

omit [IsManifold (𝓡 n) ∞ M] in
/-- A smooth function with compact support in the image of a patch is a smooth function on the
manifold. -/
theorem exists_patchFunction (P : Patch n M) {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ P.chart.target) :
    ∃ f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯, ∀ x ∈ P.chart.source, f x = φ (P.chart x) := by
  classical
  refine ⟨⟨fun x => if x ∈ P.chart.source then φ (P.chart x) else 0, fun x => ?_⟩,
    fun x hx => if_pos hx⟩
  by_cases hx : x ∈ P.chart.source
  · refine ((hφ.contMDiff.comp_contMDiffOn P.contMDiffOn_chart).contMDiffAt
      (P.chart.open_source.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [P.chart.open_source.mem_nhds hx] with y hy
    exact if_pos hy
  · have hcl : IsClosed (P.chart.symm '' tsupport φ) :=
      (hc.image_of_continuousOn (P.chart.continuousOn_symm.mono hs)).isClosed
    have hx' : x ∉ P.chart.symm '' tsupport φ := by
      rintro ⟨z, hz, rfl⟩
      exact hx (P.chart.map_target (hs hz))
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds hx'] with y hy
    split_ifs with hys
    · by_contra h
      exact hy ⟨_, subset_tsupport φ h, P.chart.left_inv hys⟩
    · rfl

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- Cut-offs in the image of a patch. -/
theorem exists_patchCutoff (P : Patch n M) {y : Fin n → ℝ} (hy : y ∈ P.chart.target) :
    ∃ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ P.chart.target ∧ ψ =ᶠ[𝓝 y] fun _ => 1 := by
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (P.chart.open_target.mem_nhds hy)
  let b : ContDiffBump y := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  exact ⟨b, b.contDiff, b.hasCompactSupport, by rwa [b.tsupport_eq], b.eventuallyEq_one⟩

/-- The section with the reading `ψ • u` in the patch, for a cut-off `ψ`. -/
def cutSection (P : Patch n M) (eV : Trivialization F (π F V)) [MemTrivializationAtlas eV]
    (he : P.chart.source ⊆ eV.baseSet) {ψ : (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ P.chart.target)
    (u : (Fin n → ℝ) → F) (hu : ContDiffOn ℝ ∞ u P.chart.target) :
    contMDiffSections (𝓡 n) 𝕜 F V :=
  ⟨P.unread eV fun z => ψ z • u z,
    P.contMDiff_unread he (hψ.contDiffOn.smul hu) hc.smul_right
      ((tsupport_smul_subset_left ψ u).trans hs)⟩

variable {P : Patch n M} {eV : Trivialization F (π F V)} [MemTrivializationAtlas eV]
  {eW : Trivialization F' (π F' W)} [MemTrivializationAtlas eW]
  {he : P.chart.source ⊆ eV.baseSet}

omit [IsManifold (𝓡 n) ∞ M] [FiniteDimensional 𝕜 F] in
/-- A cut section at a point of the patch where the cut-off is one. -/
theorem cutSection_eventually {ψ : (Fin n → ℝ) → ℝ} {hψ : ContDiff ℝ ∞ ψ}
    {hc : HasCompactSupport ψ} {hs : tsupport ψ ⊆ P.chart.target} {u : (Fin n → ℝ) → F}
    {hu : ContDiffOn ℝ ∞ u P.chart.target} {y : Fin n → ℝ} (hy : y ∈ P.chart.target)
    (h1 : ψ =ᶠ[𝓝 y] fun _ => 1) :
    ∀ᶠ x in 𝓝 (P.chart.symm y), x ∈ P.chart.source ∧
      (cutSection (𝕜 := 𝕜) P eV he hψ hc hs u hu).1 x = eV.symm x (u (P.chart x)) := by
  have hx : P.chart.symm y ∈ P.chart.source := P.chart.map_target hy
  have ht : Tendsto P.chart (𝓝 (P.chart.symm y)) (𝓝 y) := by
    simpa [P.chart.right_inv hy] using (P.chart.continuousAt hx).tendsto
  filter_upwards [P.chart.open_source.mem_nhds hx, ht.eventually h1] with x hxs h
  refine ⟨hxs, ?_⟩
  show P.unread eV (fun z => ψ z • u z) x = _
  rw [P.unread_of_mem _ hxs, h, one_smul]

namespace IsDifferentialOperator

variable {m : ℕ} {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}

omit [FiniteDimensional 𝕜 F] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)] [∀ x, Module ℝ (W x)] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W (𝓡 n)] in
/-- The values at a point of sections equal near the point agree. -/
theorem apply_congr_of_eventuallyEq (hD : IsDifferentialOperator m D)
    {s t : contMDiffSections (𝓡 n) 𝕜 F V} {x : M} (h : ∀ᶠ y in 𝓝 x, s.1 y = t.1 y) :
    (D s).1 x = (D t).1 x := by
  have h' := hD.apply_eq_zero_of_eventuallyEq (s := s - t) (x := x)
    (h.mono fun y hy => by simp [hy])
  rw [map_sub] at h'
  simpa [sub_eq_zero] using h'

/-- The local form: in a patch and trivialisations an operator of order at most `m` is
`∑ a α ∂ᵅ` over the multi-indices of degree at most `m` with smooth coefficients, and the
coefficients of degree `m` give the principal symbol. -/
theorem exists_localForm (hD : IsDifferentialOperator m D) (P : Patch n M)
    (eV : Trivialization F (π F V)) [MemTrivializationAtlas eV]
    (eW : Trivialization F' (π F' W)) [MemTrivializationAtlas eW]
    (heV : P.chart.source ⊆ eV.baseSet) (heW : P.chart.source ⊆ eW.baseSet) :
    ∃ a : (Fin n → ℕ) → (Fin n → ℝ) → F →L[𝕜] F',
      (∀ α ∈ DifferentialOperator.multiIndices (Fin n) m,
        ContDiffOn ℝ ∞ (a α) P.chart.target) ∧
      (∀ (s : contMDiffSections (𝓡 n) 𝕜 F V) (y : Fin n → ℝ), y ∈ P.chart.target →
        P.read eW (D s).1 y = ∑ α ∈ DifferentialOperator.multiIndices (Fin n) m,
          a α y (multiPartial α (P.read eV s.1) y)) ∧
      ∀ σ, IsPrincipalSymbol m D σ → ∀ y ∈ P.chart.target,
        ∀ (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) (v : F),
        (eW (TotalSpace.mk' F' (P.chart.symm y) (σ (P.chart.symm y)
            (ℓ.comp (mfderiv (𝓡 n) 𝓘(ℝ, Fin n → ℝ) P.chart (P.chart.symm y)))
            (eV.symm (P.chart.symm y) v)))).2 =
          ∑ α ∈ (DifferentialOperator.multiIndices (Fin n) m).filter (fun α => degree α = m),
            (realMonomial α (fun i => ℓ (Pi.single i 1)) : 𝕜) • a α y v := by
  classical
  have : CompleteSpace F := FiniteDimensional.complete 𝕜 F
  choose! ψ hψd hψc hψs hψ1 using fun y (hy : y ∈ P.chart.target) => exists_patchCutoff P hy
  let Λ : (Fin n → ℝ) → ((Fin n → ℝ) → F) → F' := fun y u =>
    if h : y ∈ P.chart.target ∧ ContDiff ℝ ∞ u then
      P.read eW (D (cutSection P eV heV (hψd y h.1) (hψc y h.1) (hψs y h.1) u
        h.2.contDiffOn)).1 y
    else 0
  have hΛ : ∀ y ∈ P.chart.target, ∀ (u : (Fin n → ℝ) → F) (hu : ContDiff ℝ ∞ u)
      (s : contMDiffSections (𝓡 n) 𝕜 F V),
      (∀ᶠ x in 𝓝 (P.chart.symm y), x ∈ P.chart.source →
        s.1 x = eV.symm x (u (P.chart x))) →
      Λ y u = P.read eW (D s).1 y := by
    intro y hy u hu s hs
    simp only [Λ, dif_pos (And.intro hy hu)]
    rw [P.read_of_mem _ hy, P.read_of_mem _ hy, hD.apply_congr_of_eventuallyEq (t := s) ?_]
    filter_upwards [cutSection_eventually (𝕜 := 𝕜) (he := heV) (hψ := hψd y hy)
      (hc := hψc y hy) (hs := hψs y hy) (hu := hu.contDiffOn) hy (hψ1 y hy), hs] with x h1 h2
    rw [h1.2, h2 h1.1]
  let sec : ∀ y, y ∈ P.chart.target → ∀ u : (Fin n → ℝ) → F, ContDiff ℝ ∞ u →
      contMDiffSections (𝓡 n) 𝕜 F V := fun y hy u hu =>
    cutSection P eV heV (hψd y hy) (hψc y hy) (hψs y hy) u hu.contDiffOn
  have hsec : ∀ y (hy : y ∈ P.chart.target) u (hu : ContDiff ℝ ∞ u),
      ∀ᶠ x in 𝓝 (P.chart.symm y), x ∈ P.chart.source ∧
        (sec y hy u hu).1 x = eV.symm x (u (P.chart x)) := fun y hy u hu =>
    cutSection_eventually hy (hψ1 y hy)
  have hread : ∀ (s : contMDiffSections (𝓡 n) 𝕜 F' W) y, y ∈ P.chart.target →
      ∀ (c : 𝕜), P.read eW (c • s).1 y = c • P.read eW s.1 y := fun s y hy c => by
    rw [P.read_of_mem _ hy, P.read_of_mem _ hy]
    exact (eW.linear 𝕜 (heW (P.chart.map_target hy))).map_smul c _
  have hjet : ∀ y ∈ P.chart.target, DifferentialOperator.IsJetFunctional 𝕜 m y (Λ y) := by
    intro y hy
    have hxs : P.chart.symm y ∈ P.chart.source := P.chart.map_target hy
    refine ⟨fun f g hf hg => ?_, fun c f hf => ?_, fun γ hγ g hg => ?_⟩
    · rw [hΛ y hy _ (hf.add hg) (sec y hy f hf + sec y hy g hg) ?_,
        hΛ y hy f hf (sec y hy f hf) ((hsec y hy f hf).mono fun x h _ => h.2),
        hΛ y hy g hg (sec y hy g hg) ((hsec y hy g hg).mono fun x h _ => h.2), map_add,
        P.read_of_mem _ hy, P.read_of_mem _ hy, P.read_of_mem _ hy]
      · exact (eW.linear 𝕜 (heW hxs)).map_add _ _
      · filter_upwards [hsec y hy f hf, hsec y hy g hg] with x h1 h2 _
        show (sec y hy f hf).1 x + (sec y hy g hg).1 x = _
        rw [h1.2, h2.2, ← eV.symmₗ_apply (R := 𝕜) (heV h1.1), ← eV.symmₗ_apply (R := 𝕜)
          (heV h1.1), ← eV.symmₗ_apply (R := 𝕜) (heV h1.1), map_add]
    · rw [hΛ y hy _ (hf.const_smul c) (c • sec y hy f hf) ?_,
        hΛ y hy f hf (sec y hy f hf) ((hsec y hy f hf).mono fun x h _ => h.2), map_smul,
        hread _ y hy]
      filter_upwards [hsec y hy f hf] with x h1 _
      show c • (sec y hy f hf).1 x = _
      rw [h1.2, ← eV.symmₗ_apply (R := 𝕜) (heV h1.1), ← eV.symmₗ_apply (R := 𝕜) (heV h1.1),
        map_smul]
    · have hcoord : ∀ i : Fin n, ∃ f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯, f (P.chart.symm y) = 0 ∧
          ∀ᶠ x in 𝓝 (P.chart.symm y), f x = P.chart x i - y i := by
        intro i
        obtain ⟨f, hf⟩ := exists_patchFunction P (φ := fun z => ψ y z * (z i - y i))
          ((hψd y hy).mul ((contDiff_apply ℝ ℝ i).sub contDiff_const))
          (hψc y hy).mul_right (tsupport_mul_subset_left.trans (hψs y hy))
        refine ⟨f, by simp [hf _ hxs, P.chart.right_inv hy], ?_⟩
        have ht : Tendsto P.chart (𝓝 (P.chart.symm y)) (𝓝 y) := by
          simpa [P.chart.right_inv hy] using (P.chart.continuousAt hxs).tendsto
        filter_upwards [P.chart.open_source.mem_nhds hxs, ht.eventually (hψ1 y hy)] with x hx h
        rw [hf x hx, h, one_mul]
      choose f hf0 hfe using hcoord
      have hu : ContDiff ℝ ∞ fun z => DifferentialOperator.coordMonomial γ (z - y) • g z :=
        (DifferentialOperator.contDiff_coordMonomial_sub γ y).smul hg
      rw [hΛ y hy _ hu (contMDiffSections.smulFun ((indexList γ).map f).prod (sec y hy g hg)) ?_,
        P.read_of_mem _ hy, hD.apply_prod_smulFun_eq_zero _ ?_ ?_]
      · exact (eW.linear 𝕜 (heW hxs)).map_zero
      · simp [length_indexList, degree, hγ]
      · simp only [List.mem_map]
        rintro _ ⟨i, -, rfl⟩
        exact hf0 i
      · filter_upwards [hsec y hy g hg, eventually_all.2 hfe] with x h1 h2 _
        rw [contMDiffSections.smulFun_apply, h1.2, coe_list_prod, List.map_map,
          show ((fun φ : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯ => φ x) ∘ f) =
            fun i => (P.chart x - y) i from funext fun i => h2 i,
          prod_map_indexList, ← eV.symmₗ_apply (R := 𝕜) (heV h1.1),
          ← eV.symmₗ_apply (R := 𝕜) (heV h1.1), ← map_smul,
          ← RCLike.real_smul_eq_coe_smul]
        rfl
  have hsm : ∀ γ ∈ DifferentialOperator.multiIndices (Fin n) m, ∀ v : F, ContDiffOn ℝ ∞
      (fun y => Λ y fun z => DifferentialOperator.coordMonomial γ z • v) P.chart.target := by
    intro γ _ v y₀ hy₀
    have hu : ContDiff ℝ ∞ fun z => DifferentialOperator.coordMonomial γ z • v := by
      simpa using DifferentialOperator.IsJetFunctional.contDiff_monomial_smul_const γ 0 v
    refine ((P.contDiffOn_read heW (D (sec y₀ hy₀ _ hu)).2).contDiffAt
      (P.chart.open_target.mem_nhds hy₀)).contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (eventually_eventually_nhds.2 (hψ1 y₀ hy₀))] with y hy h
      exact hΛ y hy _ hu _ ((cutSection_eventually hy h).mono fun x h' _ => h'.2)
    · exact hΛ y₀ hy₀ _ hu _ ((hsec y₀ hy₀ _ hu).mono fun x h' _ => h'.2)
  obtain ⟨a, ha, hform⟩ := DifferentialOperator.exists_smooth_coefficients hjet hsm
  refine ⟨a, ha, fun s y hy => ?_, fun σ hσ y hy ℓ v => ?_⟩
  · have hrs := P.contDiffOn_read heV s.2
    have hu : ContDiff ℝ ∞ fun z => ψ y z • P.read eV s.1 z := by
      refine contDiff_iff_contDiffAt.2 fun z => ?_
      by_cases hz : z ∈ P.chart.target
      · exact (hψd y hy).contDiffAt.smul (hrs.contDiffAt (P.chart.open_target.mem_nhds hz))
      · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hψs y hy h)] with w hw
        simp [hw]
    have hxs : P.chart.symm y ∈ P.chart.source := P.chart.map_target hy
    have ht : Tendsto P.chart (𝓝 (P.chart.symm y)) (𝓝 y) := by
      simpa [P.chart.right_inv hy] using (P.chart.continuousAt hxs).tendsto
    have h1 : Λ y (fun z => ψ y z • P.read eV s.1 z) = P.read eW (D s).1 y := by
      refine hΛ y hy _ hu s ?_
      filter_upwards [ht.eventually (hψ1 y hy)] with x h hx
      rw [h, one_smul, ← P.unread_of_mem (P.read eV s.1) hx, P.unread_read heV s.1 hx]
    rw [← h1, hform y hy _ hu]
    refine Finset.sum_congr rfl fun α _ => ?_
    congr 1
    refine DifferentialOperator.multiPartial_eq_of_eventuallyEq α ?_
    filter_upwards [hψ1 y hy] with z hz
    rw [hz, one_smul]
  · set x := P.chart.symm y
    have hxs : x ∈ P.chart.source := P.chart.map_target hy
    have ht : Tendsto P.chart (𝓝 x) (𝓝 y) := by
      simpa [x, P.chart.right_inv hy] using (P.chart.continuousAt hxs).tendsto
    obtain ⟨f, hf⟩ := exists_patchFunction P (φ := fun z => ψ y z * ℓ (z - y))
      ((hψd y hy).mul (ℓ.contDiff.comp (contDiff_id.sub contDiff_const)))
      (hψc y hy).mul_right (tsupport_mul_subset_left.trans (hψs y hy))
    have hfe : ∀ᶠ x' in 𝓝 x, f x' = ℓ (P.chart x' - y) := by
      filter_upwards [P.chart.open_source.mem_nhds hxs, ht.eventually (hψ1 y hy)] with x' hx h
      rw [hf x' hx, h, one_mul]
    have hfx : f x = 0 := by simp [hf x hxs, x, P.chart.right_inv hy]
    have hd : mvfderiv (𝓡 n) f x =
        ℓ.comp (mfderiv (𝓡 n) 𝓘(ℝ, Fin n → ℝ) P.chart x) := by
      have h2 : HasMFDerivAt (𝓡 n) 𝓘(ℝ, Fin n → ℝ) P.chart x
          (mfderiv (𝓡 n) 𝓘(ℝ, Fin n → ℝ) P.chart x) :=
        (((P.contMDiffOn_chart).contMDiffAt (P.chart.open_source.mem_nhds hxs)).mdifferentiableAt
          (by simp)).hasMFDerivAt
      have h3 : HasFDerivAt (fun z : Fin n → ℝ => ℓ (z - y)) ℓ (P.chart x) :=
        ℓ.hasFDerivAt.comp (P.chart x) ((hasFDerivAt_id _).sub_const y)
      have h4 := (h3.hasMFDerivAt.comp x h2).congr_of_eventuallyEq
        (f₁ := (f : M → ℝ)) (hfe.mono fun x' h => by simp [h])
      rw [mvfderiv, h4.mfderiv]
      rfl
    have hv : ContDiff ℝ ∞ fun _ : Fin n → ℝ => v := contDiff_const
    have hu : ContDiff ℝ ∞ fun z => ℓ (z - y) ^ m • v :=
      ((ℓ.contDiff.comp (contDiff_id.sub contDiff_const)).pow m).smul contDiff_const
    have h1 : Λ y (fun z => ℓ (z - y) ^ m • v) =
        (m.factorial : 𝕜) • (eW (TotalSpace.mk' F' x (σ x
          (ℓ.comp (mfderiv (𝓡 n) 𝓘(ℝ, Fin n → ℝ) P.chart x)) (eV.symm x v)))).2 := by
      rw [hΛ y hy _ hu (contMDiffSections.smulFun (f ^ m) (sec y hy _ hv)) ?_, P.read_of_mem _ hy,
        hσ x f hfx, hd, ((hsec y hy _ hv).self_of_nhds).2]
      · exact (eW.linear 𝕜 (heW hxs)).map_smul _ _
      · filter_upwards [hsec y hy _ hv, hfe] with x' h h' _
        rw [contMDiffSections.smulFun_apply, h.2, ← eV.symmₗ_apply (R := 𝕜) (heV h.1),
          ← eV.symmₗ_apply (R := 𝕜) (heV h.1), ← map_smul, ← RCLike.real_smul_eq_coe_smul]
        simp [h']
    rw [(hjet y hy).apply_linear_pow] at h1
    have hco : ∀ α ∈ DifferentialOperator.multiIndices (Fin n) m,
        (hjet y hy).coefficient α = (a α y : F →ₗ[𝕜] F') := fun α hα =>
      (hjet y hy).coefficient_eq (a := fun β => (a β y : F →ₗ[𝕜] F'))
        (fun u hu => hform y hy u hu) hα
    refine smul_right_injective F' (Nat.cast_ne_zero.2 m.factorial_ne_zero : (m.factorial : 𝕜) ≠ 0)
      ?_
    show (m.factorial : 𝕜) • _ = (m.factorial : 𝕜) • _
    rw [← h1, Finset.smul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [hco α hα]
    by_cases hdeg : degree α = m
    · rw [if_pos hdeg, if_pos (show ∑ i, α i = m from hdeg), RCLike.ofReal_mul,
        RCLike.ofReal_natCast, smul_smul]
      rfl
    · rw [if_neg hdeg, if_neg (show ¬∑ i, α i = m from hdeg)]

end IsDifferentialOperator

end Manifold
