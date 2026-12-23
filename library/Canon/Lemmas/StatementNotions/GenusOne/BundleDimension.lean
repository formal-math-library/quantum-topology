/-
The length of the endomorphisms of a vector bundle as a bimodule.
-/
import Canon.Lemmas.StatementNotions.GenusOne.BimoduleDimension
import Canon.Lemmas.StatementNotions.GenusOne.ChartEndomorphisms
import Canon.Lemmas.StatementNotions.GenusOne.SmoothCharts

/-!
# The endomorphisms of a vector bundle as a bimodule

## Main result

* `StatementNotions.GenusOne.IsBundle.hasProjectiveDimensionLT_diagonal`: the projective dimension of
  the ring of the endomorphisms of a vector bundle, as a bimodule over central coordinates over
  which the charts are smooth.
-/

universe u

open CategoryTheory TensorProduct

attribute [local instance] TensorProduct.Algebra.module

namespace StatementNotions.GenusOne

/-- **The length of the diagonal bimodule of the endomorphisms of a bundle**, over central
coordinates over which the charts are smooth. -/
theorem IsBundle.hasProjectiveDimensionLT_diagonal {R K : Type u} [CommRing R] [IsDomain R]
    [IsRegularRing R] [Field K] [Algebra R K] [FaithfulSMul R K] [Algebra.IsAlgebraic R K]
    {ι : Type} [Fintype ι] [LinearOrder ι] [Nonempty ι] {x : ι → K} {W : Type u} [AddCommGroup W]
    [Module R W] [Module K W] [IsScalarTower R K W] {C : ∀ i, Submodule (chartRing R x i) W}
    (hC : IsBundle x C) (hsmall : HasSmallFibres R x) (hO : ∀ i, IsRegularRing (chartRing R x i))
    (hO' : ∀ i, IsIntegrallyClosedIn (chartRing R x i) K) {k : Type u} [Field k] {σ : Type}
    [Fintype σ] [Algebra (MvPolynomial σ k) K] [∀ i, Algebra (MvPolynomial σ k) (chartRing R x i)]
    [∀ i, IsScalarTower (MvPolynomial σ k) (chartRing R x i) K]
    [∀ i, Algebra.FormallySmooth (MvPolynomial σ k) (chartRing R x i)]
    [∀ i, Module.Flat (MvPolynomial σ k) (chartRing R x i)] {B : Type u} [Ring B] [Algebra k B]
    [Algebra (MvPolynomial σ k) B] [IsScalarTower k (MvPolynomial σ k) B] [Algebra R B]
    [Module.Finite R B] [Module.Projective R B] [Module B W] [SMulCommClass K B W]
    [FaithfulSMul B W] [IsScalarTower R B W] [Module (MvPolynomial σ k) W]
    [IsScalarTower (MvPolynomial σ k) K W] [IsScalarTower (MvPolynomial σ k) B W]
    (hBC : ∀ (b : B) i, ∀ w ∈ C i, b • w ∈ C i)
    (hBW : ∀ g : Module.End K W, (∀ i, ∀ w ∈ C i, g w ∈ C i) → ∃ b : B, ∀ w, g w = b • w) {m n : ℕ}
    (hB : ∀ M : ModuleCat.{u} (B ⊗[k] Bᵐᵒᵖ), HasProjectiveDimensionLT M (m + 1))
    (hn : HasProjectiveDimensionLT (ModuleCat.of (B ⊗[k] Bᵐᵒᵖ) B) (n + Fintype.card σ + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of (B ⊗[MvPolynomial σ k] Bᵐᵒᵖ) B) (n + 1) := by
  have := SMulCommClass.symm K B W
  let H (i : ι) : Submodule R (W →ₗ[K] W) :=
    homLattice K ((C i).restrictScalars R) ((C i).restrictScalars R)
  let ρ : B →ₐ[MvPolynomial σ k] Module.End K W := Algebra.lsmul _ K W
  have hρ : Function.Injective ρ := fun a b h =>
    FaithfulSMul.eq_of_smul_eq_smul (α := W) fun w => LinearMap.congr_fun h w
  have hH (g : W →ₗ[K] W) : g ∈ ⨅ i, H i ↔ g ∈ ρ.range := by
    refine Submodule.mem_iInf H |>.trans ⟨fun h => ?_, ?_⟩
    · obtain ⟨b, hb⟩ := hBW g h
      exact ⟨b, LinearMap.ext fun w => (hb w).symm⟩
    · rintro ⟨b, rfl⟩ i w hw
      exact hBC b i w hw
  let e : B ≃ₗ[R] (⨅ i, H i : Submodule R (W →ₗ[K] W)) := .ofBijective
    ((Algebra.lsmul R K W).toLinearMap.codRestrict _ fun b => (hH _).2 ⟨b, rfl⟩)
    ⟨fun a b h => hρ (congrArg Subtype.val h), fun ⟨g, hg⟩ => by
      obtain ⟨b, rfl⟩ := (hH g).1 hg
      exact ⟨b, rfl⟩⟩
  have : Module.Finite R (⨅ i, H i : Submodule R (W →ₗ[K] W)) := .equiv e
  have : Module.Projective R (⨅ i, H i : Submodule R (W →ₗ[K] W)) := .of_equiv e
  have hex := hC.isExact_sections_homLattice hC hsmall hO hO'
  refine GenusOne.hasProjectiveDimensionLT_diagonal hρ (G := sections x H x) ?_ hex (fun g => ?_)
    (fun t ht => ?_) hB hn
  · exact ((hC.isChartFamily.homLattice hC.fg hC.isChartFamily).isChartSystem
      (fun i => Submodule.subset_span ⟨i, rfl⟩) hC.isChartFamily.ne_zero).mono
  · rw [sections_empty]
    exact hH g
  · obtain ⟨O, P, _, _, h1, h2, h3, h4, h5, h6, h7⟩ :=
      hC.exists_subalgebra hO' (MvPolynomial σ k) ht
    refine ⟨O, P, inferInstance, inferInstance, h1, h2, h3, h4, h5, h6, fun g => ?_⟩
    refine (hC.isChartFamily.mem_sections_homLattice_iff hC.fg hC.isChartFamily ht).trans ?_
    simp only [h7]

end StatementNotions.GenusOne
