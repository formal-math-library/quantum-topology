import Canon.FiniteTypeFoundations.MoritaCore.Proofs.RationalCore
import Canon.FiniteTypeFoundations.MoritaCore.Proofs.RationalExtension
import Canon.HomologyCylinder.Surface
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.TorelliTensor

/-!
# Mapping classes as automorphisms that fix the surface word

The fundamental group of a surface with one boundary circle is free, and in a frame that sends a
loop around the boundary to the surface word a mapping class acts by an automorphism that fixes this
word.  Signature, Johnson filtration and contraction cocycle of such automorphisms are those of the
mapping classes.

## Main results

* `Published3.Links.SurfaceWord.sigma_eq_meyerSignature`: Meyer's signature.
* `Published3.Links.SurfaceWord.inJohnsonTerm_two_iff`: the second term of the Johnson filtration,
  for homeomorphisms.
* `Published3.Links.SurfaceWord.mem_johnsonFiltration_two_iff`: the same for diffeomorphisms.
* `Published3.Links.SurfaceWord.exists_contractionCocycle_eq`: the contraction cocycle, up to a
  coboundary and the sign of the intersection form in the frame.
-/

open AlgebraicTopology Function Matrix
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.SurfaceWord

open FiniteTypeFoundations FiniteTypeFoundations.MoritaCore
open Surface.Johnson (wordStabilizer)

variable {g : ℕ}

/-- An automorphism that fixes the surface word acts on the real classes by a symplectic matrix. -/
def realMatrix (α : wordStabilizer g) : symplecticGroup (Fin g) ℝ :=
  ⟨(classMatrix (α : Aut g)).map (Int.castRingHom ℝ), by
    have hJ : (J (Fin g) ℤ).map (Int.castRingHom ℝ) = J (Fin g) ℝ := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [J, one_apply]
    have h := congrArg (Int.castRingHom ℝ).mapMatrix
      (SymplecticGroup.mem_iff.1 (classMatrix_mem_symplecticGroup α))
    rw [map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      transpose_map, hJ] at h
    exact SymplecticGroup.mem_iff.2 h⟩

/-- **Meyer's signature of two automorphisms that fix the surface word** is that of their
matrices. -/
theorem sigma_eq_meyerSignature (α β : wordStabilizer g) :
    sigma α β = meyerSignature (realMatrix α) (realMatrix β) := by
  have h : ∀ α, realHom g α = symplecticToGL (Fin g) (realMatrix α) := fun α => Units.ext rfl
  rw [meyerSignature_eq_meyerFormSig, sigma, realEquiv, MonoidHom.comp_apply, MonoidHom.comp_apply,
    h, h]

/-- In a frame that carries a loop of the boundary to the surface word, a homeomorphism acts by an
automorphism that fixes this word. -/
theorem exists_wordStabilizer (S : Surface.OneBoundary g)
    (E : FundamentalGroup S.carrier S.basepoint ≃* FreeGroup (Fin g ⊕ Fin g))
    (hE : ∃ y, E (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(S.boundary, S.carrier)) ⟨S.basepoint, S.basepoint_mem⟩ y) = Surface.surfaceRelator g)
    (φ : S.homeoGroup) : ∃ α : wordStabilizer g, ∀ x, (α : Aut g) (E x) = E (S.loopMap φ x) := by
  obtain ⟨y, hy⟩ := hE
  refine ⟨⟨(E.symm.trans (S.loopAut φ).1).trans E, ?_⟩, fun x => ?_⟩
  · rw [MulAction.mem_stabilizer_iff, MulAut.smul_def, ← hy]
    exact (congrArg (fun x => E ((S.loopAut φ).1 x)) (E.symm_apply_apply _)).trans
      (congrArg E (S.loopMap_map_boundary φ y))
  · exact congrArg (fun x => E ((S.loopAut φ).1 x)) (E.symm_apply_apply x)

/-- **The second term of the Johnson filtration**: a homeomorphism acts trivially modulo the third
term of the lower central series exactly when the automorphism of the free group by which it acts in
a frame does. -/
theorem inJohnsonTerm_two_iff (S : Surface.OneBoundary g)
    (E : FundamentalGroup S.carrier S.basepoint ≃* FreeGroup (Fin g ⊕ Fin g)) {φ : S.homeoGroup}
    {α : wordStabilizer g} (hα : ∀ x, (α : Aut g) (E x) = E (S.loopMap φ x)) :
    S.InJohnsonTerm 2 φ ↔ α ∈ secondTrivial g := by
  have hmem : ∀ x, S.loopMap φ x * x⁻¹ ∈
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries 2 ↔
      (α : Aut g) (E x) * (E x)⁻¹ ∈
        (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2 := fun x => by
    rw [hα, ← map_inv, ← map_mul]
    refine ⟨fun h => Subgroup.map_mem_lowerCentralSeries E.toMonoidHom le_top h, fun h => ?_⟩
    simpa using Subgroup.map_mem_lowerCentralSeries E.symm.toMonoidHom le_top h
  have hq : S.InJohnsonTerm 2 φ ↔ ∀ x, (QuotientGroup.mk (S.loopMap φ x) :
      FundamentalGroup S.carrier S.basepoint ⧸
        (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries 2) =
      QuotientGroup.mk x :=
    ⟨fun h x => DFunLike.congr_fun h (QuotientGroup.mk x),
      fun h => QuotientGroup.monoidHom_ext _ (MonoidHom.ext h)⟩
  rw [hq, mem_secondTrivial, E.surjective.forall]
  refine forall_congr' fun x => Iff.trans ?_ (hmem x)
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one]

section Frame

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S}
  (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
  (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g)) (γ : Path x₀ x₀)
  (hγ : ∀ t, γ t ∈ (𝓡∂ 2).boundary S)
  (hE : E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = Surface.surfaceRelator g)

/-- The same for the mapping classes of diffeomorphisms. -/
theorem mem_johnsonFiltration_two_iff (φ : Surface.Mod o (∅ : Set S)) :
    φ ∈ Surface.johnsonFiltration o x₀ hx₀ 2 ↔ frameHom o hx₀ E γ hγ hE φ ∈ secondTrivial g :=
  mk_mem_johnsonFiltration_iff_frame hx₀ E γ hγ hE 2 φ

variable [PathConnectedSpace S]
  {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))} {k₀ : ℤ} (hk₀ : k₀ * k₀ = 1)
  (hQv : ∀ u v, Q (frameVec E u) (frameVec E v) = k₀ * omega u v)

include hk₀ hQv

/-- **The contraction cocycle** of a crossed homomorphism that extends Johnson's homomorphism is, up
to a coboundary, the cocycle of the word model with the sign of the intersection form. -/
theorem exists_contractionCocycle_eq (hg : 2 ≤ g) (hbij : Bijective (frameHom o hx₀ E γ hγ hE))
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q)
    (huniq : ∀ Q', Manifold.IsHomologyIntersectionForm o (k := 1) Q' → Q' = Q)
    {k : groupCohomology.cocycles₁ (rationalTripleModule o)}
    (hk : IsExtendedJohnsonHomomorphism o x₀ hx₀ k) :
    ∃ s : Surface.Mod o (∅ : Set S) → ℚ, ∀ φ ψ, contractionCocycle o Q k (φ, ψ) =
      k₀ * pairCocycle (frameHom o hx₀ E γ hγ hE φ) (frameHom o hx₀ E γ hγ hE ψ) +
        (s φ + s ψ - s (φ * ψ)) := by
  obtain ⟨-, d, hd, -, -⟩ := rational_core hx₀ E γ hγ hE hk₀ hQv hg hbij hQ huniq hk
  obtain ⟨b, hb⟩ := exists_basis_form E hk₀ hQv
  obtain ⟨dA, hdA⟩ := exists_isCoreFun g
  refine ⟨fun φ => d φ - k₀ * dA (frameHom o hx₀ E γ hγ hE φ), fun φ ψ => ?_⟩
  have hb' : Surface.IsSymplecticBasis o b := ⟨Q, hQ, hb⟩
  have h₁ : d φ + d ψ - d (φ * ψ) = contractionCocycle o Q k (φ, ψ) +
      3 * (Surface.HomeoMod.homologySignature o b
        (Surface.Mod.toHomeoMod o ∅ φ, Surface.Mod.toHomeoMod o ∅ ψ) : ℚ) := hd b hb' φ ψ
  have h₂ := hdA (frameHom o hx₀ E γ hγ hE φ) (frameHom o hx₀ E γ hγ hE ψ)
  rw [meyerSignature_frameHom hx₀ E γ hγ hE hk₀ hQv huniq hb'] at h₁
  push_cast at h₁
  simp only [map_mul]
  linear_combination k₀ * h₂ - h₁

end Frame

end Published3.Links.SurfaceWord
