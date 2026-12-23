/-
The index of an elliptic operator depends only on the homotopy class of its symbol.
-/
import Canon.Lemmas.Analysis.EllipticFredholm.Homotopy
import Canon.Lemmas.Manifold.DifferentialOperator.SymbolAtlas
import Canon.Lemmas.Manifold.SobolevSection.Fredholm

/-!
# Homotopy invariance of the index

If the extensions `Hᵏ⁺ᵐ → Hᵏ` of all elliptic operators of order `m` are Fredholm, then two such
operators whose symbols are joined by a continuous family of elliptic symbols have extensions of
the same index.  The symbols of operators are dense among the continuous ones in an atlas, and
the index is constant along segments of elliptic operators.

## Main results

* `Manifold.IsPrincipalSymbol.add`, `Manifold.IsPrincipalSymbol.const_smul`: symbols are linear.
* `Manifold.index_sobolevExtension_eq_of_symbolFamily`: homotopy invariance.
-/

open Bundle Set Metric EllipticPatch
open scoped Manifold ContDiff Topology
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace Manifold

section Linear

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
  {m : ℕ} {D D₁ : contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F' W}
  {σ σ₁ : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) → (V x →ₗ[𝕜] W x)}

/-- The symbol of a sum is the sum of the symbols. -/
theorem IsPrincipalSymbol.add (h : IsPrincipalSymbol m D σ) (h₁ : IsPrincipalSymbol m D₁ σ₁) :
    IsPrincipalSymbol m (D + D₁) (σ + σ₁) := fun x f hf s => by
  simp [h x f hf s, h₁ x f hf s, smul_add]

/-- The symbol of a multiple is the multiple of the symbol. -/
theorem IsPrincipalSymbol.const_smul (c : 𝕜) (h : IsPrincipalSymbol m D σ) :
    IsPrincipalSymbol m (c • D) (c • σ) := fun x f hf s => by
  simp [h x f hf s, smul_comm c]

end Linear

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace 𝕜 (W x)] [∀ x, Module ℝ (W x)] [∀ x, IsScalarTower ℝ 𝕜 (W x)]
  [FiberBundle F' W] [VectorBundle 𝕜 F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W (𝓡 n)]

omit [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The index is constant along segments of Fredholm operators between spaces modelled on Banach
spaces. -/
theorem index_eq_of_segment_of_models {H H' X Y : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    [CompleteSpace H] [NormedAddCommGroup H'] [NormedSpace 𝕜 H'] [CompleteSpace H']
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul 𝕜 X] [T2Space X] [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul 𝕜 Y] [T2Space Y] (e : H ≃L[𝕜] X) (f : H' ≃L[𝕜] Y)
    {a b : X →L[𝕜] Y} (h : ∀ t : unitInterval, IsFredholm (a + ((t : ℝ) : 𝕜) • (b - a))) :
    a.toLinearMap.index = b.toLinearMap.index := by
  let conj := fun v : X →L[𝕜] Y =>
    (f.symm : Y →L[𝕜] H') ∘L v ∘L (e.symm.symm : H →L[𝕜] X)
  have hu : ∀ c : 𝕜, conj a + c • (conj b - conj a) = conj (a + c • (b - a)) := fun c => by
    ext x
    simp [conj]
  have ha := (EllipticFredholm.isFredholm_conj (h 0) e.symm f.symm).2.1
  have hb := (EllipticFredholm.isFredholm_conj (h 1) e.symm f.symm).2.1
  have hs : (conj a).toLinearMap.index = (conj b).toLinearMap.index :=
    EllipticFredholm.index_eq_of_segment fun t => by
      rw [hu]
      exact (EllipticFredholm.isFredholm_conj (h t) e.symm f.symm).1
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one, RCLike.ofReal_zero, RCLike.ofReal_one, zero_smul,
    one_smul, add_zero, add_sub_cancel] at ha hb
  exact ha.symm.trans (hs.trans hb)

omit [∀ x, IsScalarTower ℝ 𝕜 (W x)] in
/-- The index of the extensions is constant along segments of operators with Fredholm
extensions, for spaces modelled on Banach spaces. -/
theorem index_sobolevExtension_eq_of_segment {k m N N' : ℕ}
    (Q : Fin N → SobolevTestOperator n 𝕜 F V (k + m))
    (hQ : ∀ P : SobolevTestOperator n 𝕜 F V (k + m), ∃ c : ℝ, ∀ s,
      ‖smoothFunToL2 g (P.1 s)‖ ≤ c * ∑ i, ‖smoothFunToL2 g ((Q i).1 s)‖)
    (Q' : Fin N' → SobolevTestOperator n 𝕜 F' W k)
    (hQ' : ∀ P : SobolevTestOperator n 𝕜 F' W k, ∃ c : ℝ, ∀ s,
      ‖smoothFunToL2 g (P.1 s)‖ ≤ c * ∑ i, ‖smoothFunToL2 g ((Q' i).1 s)‖)
    {D D₁ : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
    (hD : IsDifferentialOperator m D) (hD₁ : IsDifferentialOperator m D₁)
    (h : ∀ (t : unitInterval) (hE : IsDifferentialOperator m (D + ((t : ℝ) : 𝕜) • (D₁ - D))),
      IsFredholm (sobolevExtension g k hE)) :
    (sobolevExtension g k hD).toLinearMap.index = (sobolevExtension g k hD₁).toLinearMap.index := by
  obtain ⟨e, -⟩ := exists_finiteSobolevModel g Q hQ
  obtain ⟨f, -⟩ := exists_finiteSobolevModel g Q' hQ'
  have : CompleteSpace (finiteSobolevModel g Q) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : CompleteSpace (finiteSobolevModel g Q') :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine index_eq_of_segment_of_models e f fun t => ?_
  have he : sobolevExtension g k (hD.add ((hD₁.sub hD).const_smul ((t : ℝ) : 𝕜))) =
      sobolevExtension g k hD + ((t : ℝ) : 𝕜) •
        (sobolevExtension g k hD₁ - sobolevExtension g k hD) :=
    (eq_sobolevExtension g _ fun s => by simp).symm
  exact he ▸ h t _

variable {k m N N' : ℕ} (Q : Fin N → SobolevTestOperator n 𝕜 F V (k + m))
  (hQ : ∀ P : SobolevTestOperator n 𝕜 F V (k + m), ∃ c : ℝ, ∀ s,
    ‖smoothFunToL2 g (P.1 s)‖ ≤ c * ∑ i, ‖smoothFunToL2 g ((Q i).1 s)‖)
  (Q' : Fin N' → SobolevTestOperator n 𝕜 F' W k)
  (hQ' : ∀ P : SobolevTestOperator n 𝕜 F' W k, ∃ c : ℝ, ∀ s,
    ‖smoothFunToL2 g (P.1 s)‖ ≤ c * ∑ i, ‖smoothFunToL2 g ((Q' i).1 s)‖)
  (hfred : ∀ (E : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W)
    (hE : IsDifferentialOperator m E), IsEllipticOperator m E →
    IsFredholm (sobolevExtension g k hE))
  (A : Atlas n M) (θ : Fin A.card → C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯)
  {ι ι' : Type*} [Fintype ι] [Fintype ι'] (bF : Module.Basis ι 𝕜 F) (bF' : Module.Basis ι' 𝕜 F')

include hQ hQ' hfred in
omit [∀ x, IsScalarTower ℝ 𝕜 (W x)] in
/-- The index is the same at the ends of a segment of elliptic coefficients. -/
theorem index_sobolevExtension_eq_of_coefficient_segment
    {E E₁ : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
    (hE : IsDifferentialOperator m E) (hE₁ : IsDifferentialOperator m E₁)
    (b b' : C(M, SymbolIndex A m ι ι' → 𝕜))
    (hb : IsPrincipalSymbol m E fun x => atlasSymbol A θ bF bF' m (b x) x)
    (hb' : IsPrincipalSymbol m E₁ fun x => atlasSymbol A θ bF bF' m (b' x) x)
    (ht : ∀ t : unitInterval, IsEllipticSymbol fun x =>
      atlasSymbol (F := F) (V := V) (F' := F') (W := W) A θ bF bF' m
        ((b + ((t : ℝ) : 𝕜) • (b' - b)) x) x) :
    (sobolevExtension g k hE).toLinearMap.index = (sobolevExtension g k hE₁).toLinearMap.index := by
  refine index_sobolevExtension_eq_of_segment g Q hQ Q' hQ' hE hE₁ fun t hEt =>
    hfred _ hEt ⟨hEt, _, ?_, ht t⟩
  have h := (hb.const_smul (1 - ((t : ℝ) : 𝕜))).add (hb'.const_smul ((t : ℝ) : 𝕜))
  rw [show (1 - ((t : ℝ) : 𝕜)) • E + ((t : ℝ) : 𝕜) • E₁ =
    E + ((t : ℝ) : 𝕜) • (E₁ - E) from by module] at h
  refine (congrArg (IsPrincipalSymbol m _) (funext fun x => funext fun ξ => ?_)).mpr h
  rw [show (b + ((t : ℝ) : 𝕜) • (b' - b)) x = (1 - ((t : ℝ) : 𝕜)) • b x + ((t : ℝ) : 𝕜) • b' x from
    show b x + ((t : ℝ) : 𝕜) • (b' x - b x) = _ by module, atlasSymbol_combination]
  rfl

variable (hθ : ∀ j, tsupport (θ j) ⊆ (A.patch j).chart.source)
  (h1 : ∀ j, ∀ x ∈ tsupport (A.weight j), θ j =ᶠ[𝓝 x] fun _ => 1)
  (hV : A.Fits F V) (hW : A.Fits F' W)

include hQ hQ' hfred hθ h1 hV hW in
omit [∀ x, IsScalarTower ℝ 𝕜 (W x)] in
/-- The index is constant along a continuous path of elliptic coefficients. -/
theorem index_sobolevExtension_eq_of_coefficient_path
    {D D₁ : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
    (hD : IsDifferentialOperator m D) (hD₁ : IsDifferentialOperator m D₁)
    {γ : unitInterval → C(M, SymbolIndex A m ι ι' → 𝕜)} (hγ : Continuous γ)
    (hell : ∀ t, IsEllipticSymbol fun x =>
      atlasSymbol (F := F) (V := V) (F' := F') (W := W) A θ bF bF' m (γ t x) x)
    (hσ₀ : IsPrincipalSymbol m D fun x => atlasSymbol A θ bF bF' m (γ 0 x) x)
    (hσ₁ : IsPrincipalSymbol m D₁ fun x => atlasSymbol A θ bF bF' m (γ 1 x) x) :
    (sobolevExtension g k hD).toLinearMap.index = (sobolevExtension g k hD₁).toLinearMap.index := by
  exact EllipticFredholm.eq_of_continuous_path_of_dense
    (dense_smoothCoefficients (n := n) (M := M) (𝕜 := 𝕜) (SymbolIndex A m ι ι'))
    (isOpen_isEllipticSymbol_atlasSymbol A θ hθ hV hW bF bF' m h1)
    (fun b => (sobolevExtension g k
      (isDifferentialOperator_atlasOp A θ hθ hV hW bF bF' m b)).toLinearMap.index)
    (fun b b' h => index_sobolevExtension_eq_of_coefficient_segment g Q hQ Q' hQ' hfred A θ bF bF'
      _ _ b.1 b'.1 (isPrincipalSymbol_atlasOp A θ hθ hV hW bF bF' m b)
      (isPrincipalSymbol_atlasOp A θ hθ hV hW bF bF' m b') h)
    hγ hell
    (fun b h => index_sobolevExtension_eq_of_coefficient_segment g Q hQ Q' hQ' hfred A θ bF bF'
      hD _ (γ 0) b.1 hσ₀ (isPrincipalSymbol_atlasOp A θ hθ hV hW bF bF' m b) h)
    (fun b h => index_sobolevExtension_eq_of_coefficient_segment g Q hQ Q' hQ' hfred A θ bF bF'
      hD₁ _ (γ 1) b.1 hσ₁ (isPrincipalSymbol_atlasOp A θ hθ hV hW bF bF' m b) h)

include hQ hQ' hfred in
/-- **Homotopy invariance of the index.** If the extensions `Hᵏ⁺ᵐ → Hᵏ` of all elliptic operators
are Fredholm, operators with symbols joined by a continuous family of elliptic symbols have
extensions of the same index. -/
theorem index_sobolevExtension_eq_of_symbolFamily
    {D D₁ : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
    (hD : IsDifferentialOperator m D) (hD₁ : IsDifferentialOperator m D₁)
    {σ : unitInterval → ∀ x : M, (TangentSpace (𝓡 n) x →L[ℝ] ℝ) → (V x →ₗ[𝕜] W x)}
    (hσ : IsContinuousSymbolFamily (F := F) (F' := F') m σ) (hell : ∀ t, IsEllipticSymbol (σ t))
    (hσ₀ : IsPrincipalSymbol m D (σ 0)) (hσ₁ : IsPrincipalSymbol m D₁ (σ 1)) :
    (sobolevExtension g k hD).toLinearMap.index = (sobolevExtension g k hD₁).toLinearMap.index := by
  obtain ⟨A, θ, hθ, h1, hV, hW⟩ := exists_symbolAtlas (n := n) F V F' W
  obtain ⟨c, hc⟩ := exists_atlas_coefficients A θ hθ hV hW (Module.finBasis 𝕜 F)
    (Module.finBasis 𝕜 F') m h1 hσ
  have hγσ : ∀ t, (fun x => atlasSymbol (F := F) (V := V) (F' := F') (W := W) A θ
      (Module.finBasis 𝕜 F) (Module.finBasis 𝕜 F') m (c.curry t x) x) = σ t :=
    fun t => funext fun x => funext fun ξ => hc (t, x) ξ
  exact index_sobolevExtension_eq_of_coefficient_path g Q hQ Q' hQ' hfred A θ
    (Module.finBasis 𝕜 F) (Module.finBasis 𝕜 F') hθ h1 hV hW hD hD₁ c.curry.continuous
    (fun t => by rw [hγσ t]; exact hell t) (by rw [hγσ 0]; exact hσ₀) (by rw [hγσ 1]; exact hσ₁)

end Manifold
