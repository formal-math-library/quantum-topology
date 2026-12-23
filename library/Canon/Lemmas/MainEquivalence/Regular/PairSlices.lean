import Canon.Lemmas.MainEquivalence.Regular.ChartFunctions
import Canon.Lemmas.MainEquivalence.Regular.FrameDifferentials
import Canon.Lemmas.MainEquivalence.Regular.NilpotentDifferential
import Canon.Lemmas.MainEquivalence.Regular.TwistedSections
import Canon.MainEquivalence.GluedAtlas

/-!
# Nilpotent covectors that agree with a split pair in positive weights

A torus bundle and differentials for the simple roots without zeros give a bundle with a covector.
The bundle is glued from trivial ones on two charts, and the opposite of the sum of the positive
coroots is a derivation on both charts. We twist the bundle by an automorphism of positive weight
and take a covector that agrees with the given one in weights at least 2. If this covector is
nilpotent, there is a derivation with the same leading term on both charts whose brackets double
it. So the covector lies in the slice of the principal nilpotent orbit.

## Main results

* `HopfAlgebra.exists_coadjointValue_smul_eq`: linear maps to the rational differentials.
* `LanglandsStatement.TorusFrame.IsPair.divisor_apply`: the divisor of a torus bundle.
* `SatakeTheory.MainEquivalence.exists_differential_twist`: the form of the covector.
* `SatakeTheory.MainEquivalence.exists_mem_extensions_commutator`: the derivation.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicSet ClassicalLanglands
  ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor CurveField HopfAlgebra
  KaehlerDifferential LanglandsSpectral LanglandsStatement RightComodule TensorProduct
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Presentation
open HopfAlgebra.AffineTorsor (translateLeft unit verticalValue)
open Multiplicative (ofAdd)

/-- **Linear maps to the rational differentials** are multiples of a non-zero one by coadjoint
vectors. -/
theorem HopfAlgebra.exists_coadjointValue_smul_eq {k H F : Type u} [Field k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [Field F] [Algebra k F]
    [IsCurveField k F] {η : Ω[F⁄k]} (hη : η ≠ 0) (φ : tangentSpace k H F →ₗ[F] Ω[F⁄k]) :
    ∃ σ : F ⊗[k] Module.Dual k (PointDerivation k H), ∀ v, coadjointValue σ v • η =
      φ (tangentBaseChange (Algebra.ofId k F) (toTangent v)) := by
  let ε : F ≃ₗ[F] Ω[F⁄k] := .ofBijective (LinearMap.toSpanSingleton F _ η)
    ⟨fun a b h ↦ smul_left_injective _ hη h, exists_smul_eq_of_ne_zero hη⟩
  obtain ⟨σ, hσ⟩ := exists_coadjointValue_eq
    { toFun v := ε.symm (φ (tangentBaseChange (Algebra.ofId k F) (toTangent v)))
      map_add' v w := by rw [map_add, tangentBaseChange_add, map_add, map_add]
      map_smul' a v := by
        rw [map_smul, tangentBaseChange_smul, map_smul, map_smul]
        exact (Algebra.smul_def a _).symm }
  exact ⟨σ, fun v ↦ (congrArg (· • η) (LinearMap.congr_fun hσ v)).trans (ε.apply_symm_apply _)⟩

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {ι Y : Type u}
  [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {b : D.P.Base} {P : BorelTorus k H Λ}
  {F : SchemeTorsor P.torusGroup X} {w : TorusFrame F} {l : ι → Module.Dual k w.curve.A}

/-- **The divisor of the pair of a torus bundle** with a frame on two charts. -/
theorem _root_.LanglandsStatement.TorusFrame.IsPair.divisor_apply {p : RootPair X D b}
    (hp : w.IsPair l p) (y : Place k (FunctionField X)) (m : Λ) :
    p.divisor y m = ∑ᶠ _ : FunctionField.ofOverlap w.cover (w.curve.coord k) ∉ y.ring,
      -ord y (FunctionField.ofOverlap w.cover (1 ⊗ₜ w.point (ofAdd m))) := by
  classical
  rw [finsum_eq_if]
  split_ifs with hy
  · rw [hp.divisor_eq_zero hy, AddMonoidHom.zero_apply]
  · exact hp.divisor_eq hy _

variable [Algebra.Smooth k H] [Fintype ι] {T₀ : TwoChartTorsor H w.curve k}
  {τ₀ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T₀.P₀}
  {τ₁ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T₀.P₁}
  (hT : translateLeft (overlapPoint D w.point k) (T₀.ι₁.mapTrivialisation τ₁) =
    T₀.ι₀.mapTrivialisation τ₀) {e : Module.End k T₀.P}
  (he : e = (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀)
    ((Int.castAddHom (k ⊗[k] w.curve.A)).comp (-D.level b), 0)).1)
  (hl : ∀ j, l j ≠ 0 ↔ b.height j = 1) {f : Module.Dual k (Module.End k T₀.P)}
  (hf : ∀ c a, f (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀) (c, a)).1 =
    ∑ j, l j (Algebra.TensorProduct.lid k w.curve.A (a j)))
  {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)

include he hl hf in
/-- **The form of the covector in the frame of the first chart**: it is not zero on the simple root
vectors, and zero on the other positive ones. -/
theorem exists_differential_twist
    {θ : AffineTorsor.Hom (AlgHom.id k (k ⊗[k] w.curve.A)) T₀.P T₀.P}
    {τ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of k)).asOver (Spec (.of k)))} {q₀ : (T₀.twist θ).P₀.torsor.tot ⟶ τ.tot}
    {q₁ : (T₀.twist θ).P₁.torsor.tot ⟶ τ.tot} (hτ : IsRealisation τ (T₀.twist θ) q₀ q₁)
    {ξ : (T₀.twist θ).AdjointForm} {m : Module.Dual k (Module.End k T₀.P)}
    (hm : ∀ κ η, (∀ a, κ.1 a = -η a) → m η = ξ.toFun κ)
    (hmf : ∀ v ∈ verticalDerivations T₀.P, v ∈ e.raising 2 → m v = f v)
    {s : (T₀.twist θ).RationalPoint (FunctionField.ofOverlap w.cover)}
    (hs : s.eval = (FunctionField.ofOverlap w.cover).comp
      (trivialSection (T₀.ι₀.mapTrivialisation τ₀))) :
    ∃ Φ : tangentSpace k H (FunctionField X) →ₗ[FunctionField X] Ω[FunctionField X⁄k],
      (∀ κ : (T₀.twist θ).P.vertical, ξ.toFun κ = ∑ᶠ (y : Place k (FunctionField X))
        (_ : FunctionField.ofOverlap w.cover (w.curve.coord k) ∉ y.ring),
          placeResidue y (Φ (verticalValue s.eval κ))) ∧
      IsDifferential (.ofPoint (T := τ) ⟨T₀.twist θ, q₀, q₁, hτ⟩ s)
        (AdjointForm.covector (b := ⟨.of k k, τ⟩) (B := ⟨T₀.twist θ, q₀, q₁, hτ⟩) ξ hμ) Φ ∧
      (∀ i, b.height i = 1 → Φ ((D.isRootHom i).rootTangent _) ≠ 0) ∧
      ∀ i, 1 < b.height i → Φ ((D.isRootHom i).rootTangent _) = 0 := by
  classical
  have hψ := isFunctionField_ofOverlap w.cover
  have : IsDedekindDomain (k ⊗[k] w.curve.A₀) := w.cover.isDedekindDomain₀ k
  have : IsDedekindDomain (k ⊗[k] w.curve.A₁) := w.cover.isDedekindDomain₁ k
  let B : Restriction w.cover ⟨.of k k, τ⟩ := ⟨T₀.twist θ, q₀, q₁, hτ⟩
  obtain ⟨Φ, hΦ, hd⟩ := exists_differential (B := B) hμ ξ s
  -- the values on the positive root vectors are those of the linear forms
  have h (i : ι) (hi : 0 < b.height i) (a : w.curve.A) : ∑ᶠ (y : Place k (FunctionField X))
      (_ : FunctionField.ofOverlap w.cover (w.curve.coord k) ∉ y.ring), placeResidue y
        (FunctionField.ofOverlap w.cover (1 ⊗ₜ a) • Φ ((D.isRootHom i).rootTangent _)) =
          -l i a := by
    let v := cellDerivation D (T₀.ι₀.mapTrivialisation τ₀) (0, Pi.single i (1 ⊗ₜ a))
    obtain ⟨κ, hκ⟩ : ∃ κ : (T₀.twist θ).P.vertical, ∀ a : T₀.P, κ.1 a = v.1 a :=
      AffineTorsor.exists_vertical_eq (P := T₀.P) (fun _ ↦ rfl) v.2
    have h₁ : verticalValue s.eval κ =
        FunctionField.ofOverlap w.cover (1 ⊗ₜ a) • (D.isRootHom i).rootTangent _ := by
      rw [hs]
      refine (verticalValue_cellDerivation _ D (FunctionField.ofOverlap w.cover) hκ).trans ?_
      simp [D.tangent_apply, Pi.single_apply, apply_ite (FunctionField.ofOverlap w.cover), ite_smul]
    have h₂ : v.1 ∈ e.raising 2 := cellDerivation_mem_raising he fun j hj ↦
      Pi.single_eq_of_ne (ne_of_mem_of_not_mem (s := {i | b.IsPos i}) hi hj).symm _
    have h₃ := hm κ (-v.1) fun a ↦ (hκ a).trans (neg_neg _).symm
    rw [map_neg, hmf _ v.2 h₂, hf, hΦ, h₁] at h₃
    simp only [map_smul] at h₃
    rw [← h₃, Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp
  refine ⟨Φ, hΦ, hd, fun i hi h₁ ↦ ?_, fun i hi ↦ hψ.eq_zero_of_finsum_placeResidue fun a ↦ ?_⟩
  · refine (hl i).2 hi (LinearMap.ext fun a ↦ neg_eq_zero.1 ((h i (by omega) a).symm.trans ?_))
    simp [h₁]
  · obtain ⟨a, rfl⟩ : ∃ a', 1 ⊗ₜ a' = a := ⟨_, (Algebra.TensorProduct.lid k _).symm_apply_apply a⟩
    exact (h i (by omega) a).trans (by rw [not_not.1 ((hl i).not.2 hi.ne')]; simp)

variable [ConnectedSpace (PrimeSpectrum H)] [D.P.IsReduced]

include hT he hl hf in
/-- **Nilpotent covectors that agree with a split pair without zeros in weights at least 2**: a
derivation on both charts of the bundle, with the leading term of the grading, doubles the
covector. -/
theorem exists_mem_extensions_commutator (hG : IsReductive k H) (hD : Function.Surjective D.torus)
    {p : RootPair X D b} (hp : w.IsPair l p) (hz : ∀ i y, p.zeros i y = 0)
    {θ : AffineTorsor.Hom (AlgHom.id k (k ⊗[k] w.curve.A)) T₀.P T₀.P}
    (hθ : θ.toAlgHom.toLinearMap - 1 ∈ e.raising 1)
    {τ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of k)).asOver (Spec (.of k)))} {q₀ : (T₀.twist θ).P₀.torsor.tot ⟶ τ.tot}
    {q₁ : (T₀.twist θ).P₁.torsor.tot ⟶ τ.tot} (hτ : IsRealisation τ (T₀.twist θ) q₀ q₁)
    {ξ : (T₀.twist θ).AdjointForm} {m : Module.Dual k (Module.End k T₀.P)}
    (hξ : ∀ (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
      (t : X.left.presheaf.stalk (ratPointImage x)) (ht : IsUniformizerAt x t),
        IsNilpotentAt ht
          (AdjointForm.covector (b := ⟨.of k k, τ⟩) (B := ⟨T₀.twist θ, q₀, q₁, hτ⟩) ξ hμ))
    (hm : ∀ κ η, (∀ a, κ.1 a = -η a) → m η = ξ.toFun κ)
    (hmf : ∀ v ∈ verticalDerivations T₀.P, v ∈ e.raising 2 → m v = f v) :
    ∃ x ∈ extensions T₀.ι₀, x ∈ extensions (T₀.twist θ).ι₁ ∧ x - e ∈ e.raising 1 ∧
      ∀ v ∈ verticalDerivations T₀.P, m (x.commutator v) = 2 * m v := by
  classical
  have hψ := isFunctionField_ofOverlap w.cover
  have : IsDedekindDomain (k ⊗[k] w.curve.A₀) := w.cover.isDedekindDomain₀ k
  have : IsDedekindDomain (k ⊗[k] w.curve.A₁) := w.cover.isDedekindDomain₁ k
  let s : (T₀.twist θ).RationalPoint (FunctionField.ofOverlap w.cover) :=
    ⟨(FunctionField.ofOverlap w.cover).comp (trivialSection (T₀.ι₀.mapTrivialisation τ₀)),
      fun a ↦ congrArg (FunctionField.ofOverlap w.cover)
        (trivialSection_algebraMap (T₀.ι₀.mapTrivialisation τ₀) a)⟩
  obtain ⟨Φ, hΦ, hd, h₁, h₀⟩ := exists_differential_twist he hl hf hμ hτ hm hmf (s := s) rfl
  obtain ⟨η, hη⟩ := exists_form_ne_zero k (FunctionField X)
  obtain ⟨σ, hσ⟩ := exists_coadjointValue_smul_eq hη Φ
  refine exists_mem_extensions_commutator_of_form hψ hT he hθ hG hD hm (s := s) rfl
    (AdjointForm.isIntegralForm hψ hΦ) hΦ hη hσ (hd.isNilpotentCoadjoint hξ hη hσ) h₁ h₀
      fun i hi ↦ ?_
  -- the degrees at the simple roots are those of the differentials
  rw [← degree_formDivisor (p.form_ne_zero ⟨i, hi⟩), degree_eq_finsum, ← finsum_neg_distrib]
  refine (finsum_congr fun y ↦ ?_).le
  have h := hz ⟨i, hi⟩ y
  rw [SplitPair.zeros, map_neg, add_neg_eq_zero] at h
  rw [h, hp.divisor_apply, finsum_eq_if, finsum_eq_if, apply_ite (-·), neg_zero]

end SatakeTheory.MainEquivalence
