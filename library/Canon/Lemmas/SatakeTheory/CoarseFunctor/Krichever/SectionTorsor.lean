import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.CurveComplement
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ClassicalPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.CurveTorsor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Gaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.Derivations

/-!
# Local systems from sections on a curve without one point

A system of sections over a smooth projective curve without one point is given by expansions at the
point, with coefficients in a ring `Z`.  If its sections for the trivial representation are the
functions, if vector fields keep it and if the sections for one faithful representation of
determinant one represent almost all classes of series, then it comes from a local system on the
curve over a small ring that maps to `Z`.

## Main results

* `SatakeTheory.CoarseFunctor.exists_fields`: vector fields on the curve without the point.
* `SatakeTheory.CoarseFunctor.SectionSystem.exists_torsor`: the torsor on the curve without the point.
* `SatakeTheory.CoarseFunctor.exists_model`: the local system, with its expansions on two charts.
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory LaurentSeries AlgebraicSet ClassicalLanglands DerivedGeometry
open HopfAlgebra MonoidalCategory TensorProduct RightComodule Matrix
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsStatement.ProjectiveLine (baseDerivation)

attribute [local instance 2000] HahnSeries.instAlgebra

namespace SatakeTheory.CoarseFunctor

/-- Fields over `k` commute with maps of the coefficients. -/
theorem map_rTensor_seriesField {k R Z H : Type*} [Field k] [CommRing R] [Algebra k R] [CommRing Z]
    [Algebra k Z] [CommRing H] [Algebra k H] (f : R →ₐ[k] Z) (θ : k⸨X⸩) (z : R⸨X⸩ ⊗[k] H) :
    Algebra.TensorProduct.map (mapSeries f) (AlgHom.id k H)
      (((seriesField (mapSeries (Algebra.ofId k R) θ)).restrictScalars k :
        R⸨X⸩ →ₗ[k] R⸨X⸩).rTensor H z) =
      ((seriesField (mapSeries (Algebra.ofId k Z) θ)).restrictScalars k :
        Z⸨X⸩ →ₗ[k] Z⸨X⸩).rTensor H (Algebra.TensorProduct.map (mapSeries f) (AlgHom.id k H) z) := by
  induction z with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul x a =>
    refine congrArg (· ⊗ₜ a) ((map_mul (mapSeries f) _ (derivative R x)).trans ?_)
    rw [mapSeries_derivative]
    refine congrArg (· * _) (HahnSeries.ext (funext fun n => ?_))
    exact f.commutes _

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [AlgebraicGeometry.IsIntegral X.left]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}

/-- The curve without the point is affine. -/
theorem exists_isAffineOpen_ne : ∃ U : X.left.Opens, IsAffineOpen U ∧ Nonempty U ∧
    ∀ y, y ∈ U ↔ y ≠ ratPointImage x := by
  obtain ⟨U, hU, hU', h⟩ := LanglandsSpectral.RankOne.exists_isAffineOpen_compl_singleton X.hom
    ⟨ratPointImage x, isClosed_singleton_ratPointImage x⟩
  exact ⟨U, hU, hU', fun y => Set.ext_iff.1 h y⟩

variable [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))]
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)

/-- The expansions of the functions on the curve without the point. -/
theorem range_laurentExpansion {U : X.left.Opens} [Nonempty U]
    (hU : ∀ y, y ∈ U ↔ y ≠ ratPointImage x) :
    (Set.range fun b => ht.laurentExpansion (X.left.germToFunctionField U b)) =
      regularExpansions ht {ratPointImage x}ᶜ := by
  refine Set.Subset.antisymm ?_ fun s hs => ?_
  · rintro _ ⟨b, rfl⟩
    exact (mem_regularExpansions ht).2
      ⟨_, fun p hp => germToFunctionField_mem_range ((hU p).2 hp) b, rfl⟩
  · obtain ⟨f, hf, rfl⟩ := (mem_regularExpansions ht).1 hs
    obtain ⟨b, rfl⟩ := CurveBridge.exists_germToFunctionField_eq (U := U) f
      fun p hp => hf p ((hU p).1 hp)
    exact ⟨b, rfl⟩

variable [CharZero k]

/-- **Vector fields on the curve without the point**, in the coordinate of the point. -/
theorem exists_fields : ∃ (m : ℕ) (θ f : Fin m → k⸨X⸩),
    (∀ i, f i ∈ regularExpansions ht {ratPointImage x}ᶜ) ∧
    (∀ i, ∀ b ∈ regularExpansions ht {ratPointImage x}ᶜ,
      θ i * derivative k b ∈ regularExpansions ht {ratPointImage x}ᶜ) ∧
    ∑ i, θ i * derivative k (f i) = 1 := by
  obtain ⟨U, hU', _, hU⟩ := exists_isAffineOpen_ne (x := x)
  have hB := range_laurentExpansion ht hU
  let _ := functionFieldAlgebra X.hom
  let _ := sectionsAlgebra X U
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  obtain ⟨m, d, f, -, h1, -⟩ := exists_sum_derivation_eq_one hU'
  let _ := (X.left.germToFunctionField U).hom.toAlgebra
  have : IsFractionRing Γ(X.left, U) X.left.functionField :=
    functionField_isFractionRing_of_isAffineOpen X.left _ hU'
  have : IsScalarTower k Γ(X.left, U) X.left.functionField :=
    .of_algebraMap_eq fun c => (CurveBridge.germToFunctionField_constants X.hom U c).symm
  choose δ hδ using fun i => exists_derivation_fractionRing (K := X.left.functionField) (d i)
  have key (i) (b : Γ(X.left, U)) : ht.laurentExpansion (δ i (algebraMap _ _ t)) *
      derivative k (ht.laurentExpansion (X.left.germToFunctionField U b)) =
        ht.laurentExpansion (X.left.germToFunctionField U (d i b)) := by
    rw [← laurentExpansion_derivation ht (δ i)]
    exact congrArg _ (hδ i b)
  refine ⟨m, fun i => ht.laurentExpansion (δ i (algebraMap _ _ t)),
    fun i => ht.laurentExpansion (X.left.germToFunctionField U (f i)), fun i => hB.le ⟨_, rfl⟩,
    fun i b hb => ?_, ?_⟩
  · obtain ⟨b, rfl⟩ := hB.ge hb
    exact hB.le ⟨_, (key i b).symm⟩
  · simp only [key]
    rw [← map_sum, ← map_sum, h1, map_one, map_one]

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)

include hμ

/-- **The torsor of a system of sections** on a curve without one point, with coefficients in a
small ring. -/
theorem SectionSystem.exists_torsor {Z : Type v} [CommRing Z] [Algebra k Z]
    (L : SectionSystem k H Z⸨X⸩)
    (hL : ∀ z : Z⸨X⸩, (1 : k) ⊗ₜ z ∈ L.sections (𝟙_ (FDComod.{u, u} k H)) ↔
      z ∈ functionsOver Z (regularExpansions ht {ratPointImage x}ᶜ))
    (hLθ : ∀ θ : k⸨X⸩, (∀ b ∈ regularExpansions ht {ratPointImage x}ᶜ,
      θ * derivative k b ∈ regularExpansions ht {ratPointImage x}ᶜ) → ∀ V : FDComod.{u, u} k H,
      ∀ v ∈ L.sections V, ((seriesField (mapSeries (Algebra.ofId k Z) θ)).restrictScalars k :
        Z⸨X⸩ →ₗ[k] Z⸨X⸩).lTensor V v ∈ L.sections V)
    {n : ℕ} {V : FDComod.{u, u} k H} (b : Module.Basis (Fin n) k V)
    (hdet : (Matrix.of (FDComod.coeff V b)).det = 1)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => FDComod.coeff V b p.1 p.2) = ⊤)
    {I : Fin n → Set ℤ} {N : ℤ} (hI : ∀ i, ∀ m ∈ I i, -N ≤ m)
    (hV : ∀ w : Fin n → Z⸨X⸩, ∃ v ∈ L.sections V, ∀ i, ∀ m ∉ I i,
      (FDComod.coordTensor b Z⸨X⸩ i v).coeff m = (w i).coeff m) {κ : Type u} (r : κ → Z⸨X⸩) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (f : R →ₐ[k] Z)
      (T : Subalgebra (functionsOver R (regularExpansions ht {ratPointImage x}ᶜ)) (R⸨X⸩ ⊗[k] H)),
      Function.Injective f ∧ (∀ i, r i ∈ (mapSeries f).range) ∧
      (∀ z, z ∈ T ↔ Algebra.TensorProduct.map (mapSeries f) (AlgHom.id k H) z ∈ L.functions) ∧
      IsTorsorOrder T ∧ ∀ θ : k⸨X⸩, (∀ b ∈ regularExpansions ht {ratPointImage x}ᶜ,
        θ * derivative k b ∈ regularExpansions ht {ratPointImage x}ᶜ) → ∀ z ∈ T,
          ((seriesField (mapSeries (Algebra.ofId k R) θ)).restrictScalars k :
            R⸨X⸩ →ₗ[k] R⸨X⸩).rTensor H z ∈ T := by
  obtain ⟨U, -, _, hU⟩ := exists_isAffineOpen_ne (x := x)
  have hB := range_laurentExpansion ht hU
  obtain ⟨J, M, h₁, h₂, h₃, h₄, -⟩ := exists_gaps ht hU fun _ => rfl
  obtain ⟨m, θ, f, hf, hθ, hθf⟩ := exists_fields ht
  obtain ⟨l, v, φ, hv, hφ, hres⟩ := L.exists_resolution hμ hL h₁ h₂
    (fun w => (h₃ w).elim fun a ha => ⟨_, hB.le ⟨a, rfl⟩, ha⟩)
    (fun s hs h0 => by
      obtain ⟨a, rfl⟩ := hB.ge hs
      beta_reduce
      rw [h₄ a h0, map_zero, map_zero]) hf hθ hθf (fun i => hLθ _ (hθ i)) b hdet hI hV
  obtain ⟨R, _, _, g, T, hg, hr, hT, hT'⟩ :=
    L.exists_isTorsorOrder hμ hL (FDComod.isComatrix_coeff V b) hgen hv hφ hres r
  refine ⟨R, _, _, g, T, hg, hr, hT, hT', fun θ hθ z hz => (hT _).2 ?_⟩
  have h := SectionSystem.rTensor_mem (hLθ θ hθ) ((hT z).1 hz)
  rwa [← map_rTensor_seriesField] at h

variable [Algebra.FinitePresentation k H]

/-- **The local system of a torsor** on a curve without one point. -/
theorem exists_model {C : TwoChartCover X.hom}
    (hx₀ : ratPointImage x ∈ C.U₀) (hx₁ : ratPointImage x ∈ C.U₁)
    {F : C.toTwoChartCurve.CoordinateFields} {φ₀ : Polynomial k →ₐ[k] C.toTwoChartCurve.A₀}
    {φ₁ : Polynomial k →ₐ[k] C.toTwoChartCurve.A₁} (hφ₀ : φ₀.toRingHom.Etale)
    (hφ₁ : φ₁.toRingHom.Etale) (hF₀ : F.D₀ (φ₀ Polynomial.X) = 1)
    (hF₁ : F.D₁ (φ₁ Polynomial.X) = 1) {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c)
    (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤) {R : Type u}
    [CommRing R] [Algebra k R]
    {T : Subalgebra (functionsOver R (regularExpansions ht {ratPointImage x}ᶜ)) (R⸨X⸩ ⊗[k] H)}
    (hT : IsTorsorOrder T)
    (hTθ : ∀ θ : k⸨X⸩, (∀ b ∈ regularExpansions ht {ratPointImage x}ᶜ,
      θ * derivative k b ∈ regularExpansions ht {ratPointImage x}ᶜ) → ∀ z ∈ T,
        ((seriesField (mapSeries (Algebra.ofId k R) θ)).restrictScalars k :
          R⸨X⸩ →ₗ[k] R⸨X⸩).rTensor H z ∈ T) :
    ∃ (P : TwoChartTorsor H C.toTwoChartCurve R) (M : Model P) (c : M.E.ConnectionAlongFst)
      (δ₀ : Derivation k P.P₀.A P.P₀.A) (δ₁ : Derivation k P.P₁.A P.P₁.A) (h₀ h₁ : k⸨X⸩)
      (ε : P.P.A →ₐ[k] R⸨X⸩ ⊗[k] H) (ε₀ : P.P₀.A →ₐ[k] R⸨X⸩ ⊗[k] H)
      (ε₁ : P.P₁.A →ₐ[k] R⸨X⸩ ⊗[k] H),
      (∀ a, ε (P.ι₀.toAlgHom a) = ε₀ a) ∧ (∀ a, ε (P.ι₁.toAlgHom a) = ε₁ a) ∧
      P.P.coaction.IsEquivariant (cofree k H R⸨X⸩) ε.toLinearMap ∧
      (∀ a, ε a ∈ (Algebra.TensorProduct.map (regularSeries k R).val (AlgHom.id k H)).range) ∧
      IsPuncturedChart (regularExpansions ht {ratPointImage x}ᶜ : Set k⸨X⸩)
        ((overlapExpansion ht C).comp C.toTwoChartCurve.i₀) F.D₀ h₀
        (regularExpansions ht (C.U₀ \ {ratPointImage x})) ∧
      IsPuncturedChart (regularExpansions ht {ratPointImage x}ᶜ : Set k⸨X⸩)
        ((overlapExpansion ht C).comp C.toTwoChartCurve.i₁) F.D₁ h₁
        (regularExpansions ht (C.U₁ \ {ratPointImage x})) ∧
      P.P₀.IsConnectionOver (baseDerivation R F.D₀) δ₀ ∧
      P.P₁.IsConnectionOver (baseDerivation R F.D₁) δ₁ ∧
      c.HasDerivation (Krichever.restriction₀ M) δ₀ ∧
      c.HasDerivation (Krichever.restriction₁ M) δ₁ ∧
      IsTorsorExpansion ((overlapExpansion ht C).comp C.toTwoChartCurve.i₀) h₀ δ₀ ε₀ ∧
      IsTorsorExpansion ((overlapExpansion ht C).comp C.toTwoChartCurve.i₁) h₁ δ₁ ε₁ ∧
      Set.range ε₀ = chartFunctions (regularExpansions ht (C.U₀ \ {ratPointImage x})) T ∧
      Set.range ε₁ = chartFunctions (regularExpansions ht (C.U₁ \ {ratPointImage x})) T := by
  obtain ⟨U, -, _, hU⟩ := exists_isAffineOpen_ne (x := x)
  obtain ⟨h₀, h, hh, hC₀, hC₁, hC⟩ := exists_isPuncturedChart ht C hx₀ hx₁ F fun y => (hU y).2
  rw [range_laurentExpansion ht hU] at hC₀ hC₁ hC
  obtain ⟨m, θ, f, hf, hθ, hθf⟩ := exists_fields ht
  obtain ⟨P, ε, ε₀, ε₁, δ₀, δ₁, δ, he₀, he₁, hε, hreg, hε₀, hε₁, hr₀, hr₁, hδ₀, hδ₁, h₀', h₁'⟩ :=
    exists_twoChartTorsor (hF₀ ▸ isUnit_one) (hF₁ ▸ isUnit_one) hC₀ hC₁ hC
      (regularExpansions_anti ht fun p hp => ⟨hp.1.1, hp.2⟩)
      (regularExpansions_anti ht fun p hp => ⟨hp.1.2, hp.2⟩) hh hμ hc hgen hT hf hθf
      fun i => hTθ _ (hθ i)
  obtain ⟨M⟩ := BunG.nonempty_model P
  obtain ⟨c, hc₀, hc₁⟩ := Krichever.exists_connection_of_model M hφ₀ hφ₁ hF₀ hF₁ hδ₀ hδ₁ h₀' h₁'
  exact ⟨P, M, c, δ₀, δ₁, h₀, h, ε, ε₀, ε₁, he₀, he₁, hε, hreg, hC₀, hC₁, hδ₀, hδ₁, hc₀, hc₁, hε₀,
    hε₁, hr₀, hr₁⟩

end SatakeTheory.CoarseFunctor
