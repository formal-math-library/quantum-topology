import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LocalCharts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.PairCovers

/-!
# Local points on the space of lattices

A crystal on the product of the space of lattices with an affine scheme, zero off the lattices of
the loops of a level, is carried to the affine scheme.  The local points of a covector are then
lattices of loops of this level over the field of the covector.

## Main results

* `SatakeTheory.MainEquivalence.exists_loop_of_mem_localPoints`: the loops.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  HopfAlgebra LanglandsStatement LanglandsTheory LanglandsSpectral
open MonoidalCategory CartesianMonoidalCategory
open SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (T : BorelTorus k H Λ) {ρ : MatrixRealisation k H} {N₀ : ℕ} {S : CommAlgCat.{u} k}
  [Algebra.Smooth k S] {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A]
  {E : SchemeCrystals (ρ.latticeAmbient N₀ k ⊗ testScheme S)} {ε : A →ₐ[k] End E}
  (hE : vanishesOff (ρ.latticeAmbient N₀ k ⊗ testScheme S)
    ((fst (ρ.latticeAmbient N₀ k) (testScheme S)).left ⁻¹' latticeLocus ρ N₀ N₀) E)
  {Ω : Type u} [Field Ω] [Algebra k Ω] {χ : A →ₐ[k] CommAlgCat.of k Ω} {z : S ⟶ .of k Ω}
  {θ : FunctorCovector (F := (Scheme.schemePoints (.of k)).obj (testScheme S)) (testHom z)}

include hG T hE in
/-- **The local points of a covector are lattices of loops**, if the crystal is zero off such
lattices. -/
theorem exists_loop_of_mem_localPoints
    {s : testScheme (.of k Ω) ⟶ ρ.latticeAmbient N₀ k ⊗ testScheme S} (hs : s ∈ localPoints ε χ θ) :
    ∃ (γ : LoopGroup k H Ω) (hγ : HasLevel ρ N₀ γ), loopPointOver hγ = s ≫ fst _ _ := by
  obtain ⟨C, V, i, a, G, δ, v, hC, hC', hi, rfl, hG', hm, hv⟩ := hs
  change testScheme (.of k Ω) ⟶ V ⊗ testScheme S at v
  have hCS := smooth_tensor_testScheme C S
  have hCS' := isSeparated_tensor_testScheme C S
  obtain ⟨f, hf, g, hg, e⟩ := exists_loop_of_lattice hG T le_rfl (R := .of k Ω) (v ≫ fst V _ ≫ a)
    (hm.range_subset hG' isClosed_closure hE (Field.toIsField Ω) hv) ⊥
  -- the loop is defined over `Ω`, as `f` is invertible there
  let c := (IsLocalization.atUnit Ω (Localization.Away f) f (isUnit_iff_ne_zero.2 hf)).symm
  let φ : awayAlgebra f ⟶ .of k Ω := CommAlgCat.ofHom (c.toAlgHom.restrictScalars k)
  have hφ : toAway f ≫ φ = 𝟙 _ := CommAlgCat.hom_ext (AlgHom.ext c.commutes)
  have h : testHom φ ≫ testHom (toAway f) = 𝟙 _ := ((algSpec (.of k)).map_comp _ _).symm.trans
    ((congrArg testHom hφ).trans ((algSpec (.of k)).map_id _))
  refine ⟨_, hg.push φ, (map_loopPointOver hg φ).symm.trans ((congrArg (testHom φ ≫ ·) e).trans ?_)⟩
  change testHom φ ≫ testHom (toAway f) ≫ v ≫ fst V _ ≫ a = (v ≫ a ▷ _) ≫ fst _ _
  rw [reassoc_of% h, Category.assoc, whiskerRight_fst]

end SatakeTheory.MainEquivalence
