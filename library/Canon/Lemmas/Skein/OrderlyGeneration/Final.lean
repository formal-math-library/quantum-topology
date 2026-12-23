/-
The skein algebra of a surface of finite type is a finitely generated module over the image of a
Chebyshev-Frobenius homomorphism.
-/
import Canon.Lemmas.Skein.OrderlyGeneration.NormalGenerators
import Canon.Lemmas.Skein.OrderlyGeneration.Reduction
import Canon.Lemmas.Skein.OrderlyGeneration.Triangulated
import Canon.Lemmas.Surface.EulerType
import Canon.Lemmas.Surface.IdealRealization.ModelPatternExists
import Canon.Lemmas.Surface.IdealRealization.PuncturedBordered
import Canon.Lemmas.Surface.IdealTriangulation.GlueSide
import Canon.Lemmas.Surface.NormalRealisation.CornerNumbers
import Canon.Lemmas.Surface.NormalRealisation.Exists
import Canon.Lemmas.Surface.PuncturedBorderedType
import Canon.Lemmas.Surface.PuncturedClassification
import Canon.Lemmas.Surface.PuncturedComplement

/-!
# Finiteness of the skein algebra over the Chebyshev-Frobenius image

Let `A` be a complex number such that `A ^ 4` is a primitive `N`-th root of unity.  For every
oriented surface `S` of finite type without boundary, the Kauffman bracket skein algebra of `S`
at `A` is a finitely generated module over the image of every Chebyshev-Frobenius homomorphism of
degree `N` from the skein algebra at `A ^ (N ^ 2)`.

By `Skein.KCF.finite_range_chebyshevFrobenius_of_forall_punctured` it is enough to treat the
surfaces of genus `g` with `n ≥ 1` punctures and negative Euler characteristic, charted over the
half-plane.  Such a surface is diffeomorphic to a glued space of ideal triangles:

* there is a pattern of gluing of ideal triangles without boundary edge whose glued space is
  connected, with `n` classes of corners and Euler characteristic `2 - 2 g - n`
  (`Surface.IdealRealization.exists_modelPattern`);
* the glued space is a compact surface `K` without boundary minus as many points as there are
  classes of corners (`Surface.IdealRealization.exists_isOpenEmbedding_compl`); the surface `K`
  is connected, since its components are infinite, hence of some genus
  (`Surface.exists_isOfType_connectedComponent_of_boundary_eq_empty`), and the genus is `g` by
  the Euler characteristic;
* two oriented surfaces of the same type `(g, 0, n)` are diffeomorphic
  (`Surface.exists_diffeomorph_of_isOfType_punctured`).

The glued space carries a smooth ideal triangulation, finitely many normal curves generate the
edge numbers of its normal curve systems
(`Surface.IdealTriangulation.exists_isNormalSystem_closure_of_cornerNumbers`), and the quantum
trace gives the finiteness (`Skein.finite_range_of_isChebyshevFrobenius_of_isNormalSystem`).

## Main results

* `Skein.KCF.finite_range_chebyshevFrobenius`: the finiteness.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {g p : ℕ}

/-- **The skein algebra is finite over the image of a Chebyshev-Frobenius homomorphism.**  Let
`S` be an oriented surface of type `(g, 0, p)`, charted over any model, and let `A` be a complex
number such that `A ^ 4` is a primitive `N`-th root of unity, `N > 0`.  Then the Kauffman bracket
skein algebra of `S` at `A` is a finitely generated module over the image of every
Chebyshev-Frobenius homomorphism of degree `N` from the skein algebra at `A ^ (N ^ 2)`. -/
theorem finite_range_chebyshevFrobenius [T2Space S] (o : Manifold.Orientation I S)
    (hS : Surface.IsOfType S g 0 p) (A : ℂˣ) {N : ℕ} (hN : 0 < N)
    (hξ : IsPrimitiveRoot ((A : ℂ) ^ 4) N)
    (Ch : SkeinAlgebra o ℂ (A ^ N ^ 2) →ₐ[ℂ] SkeinAlgebra o ℂ A)
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap) :
    Module.Finite Ch.range (SkeinAlgebra o ℂ A) := by
  refine finite_range_chebyshevFrobenius_of_forall_punctured A hN hξ ?_ o hS Ch hCh
  intro F₁ _ _ _ _ _ _ _ _ o₁ n hF₁ hn h2 Ch₁ hCh₁
  -- the model: a glued space of ideal triangles with `n` cusps and the Euler characteristic
  -- of the type `(g, 0, n)`
  obtain ⟨F, E, _, _, side, hle, hsurj, hnb, hconn, hcusp, hcardF, -, hχ⟩ :=
    Surface.IdealRealization.exists_modelPattern g n hn h2
  have : Fact (Surface.SideLeTwo side) := ⟨hle⟩
  have : Nonempty F := Fintype.card_pos_iff.1 (by omega)
  have hb : ∀ f k, ¬ Surface.IdealRealization.IsBoundarySide side f k := fun f k hbs => by
    obtain ⟨q, hq, hqs⟩ := hnb (f, k)
    exact hq (hbs q hqs)
  -- it is a compact surface without boundary minus `n` points
  obtain ⟨K, _, _, _, oK, P, j, hK, hT2, hbd, hP, hj, hr, hPn⟩ :=
    Surface.IdealRealization.exists_isOpenEmbedding_compl (side := side) hb
  -- the compact surface is connected, hence closed of some genus
  obtain ⟨x₀⟩ : Nonempty (Surface.IdealRealization side) := inferInstance
  obtain ⟨γ, hγ⟩ :=
    Surface.exists_isOfType_connectedComponent_of_boundary_eq_empty oK hbd (j x₀)
  have hsub : Pᶜ ⊆ connectedComponent (j x₀) := by
    rw [← hr]
    exact (isPreconnected_range hj.continuous).subset_connectedComponent (mem_range_self x₀)
  have huniv : connectedComponent (j x₀) = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_contra hy
    obtain ⟨γ', hγ'⟩ := Surface.exists_isOfType_connectedComponent_of_boundary_eq_empty oK hbd y
    have hsubP : connectedComponent y ⊆ P := fun z hz => by
      by_contra hzP
      have h1 : connectedComponent (j x₀) = connectedComponent z :=
        connectedComponent_eq (hsub hzP)
      have h2 : connectedComponent y = connectedComponent z := connectedComponent_eq hz
      exact hy (by rw [h1, ← h2]; exact mem_connectedComponent)
    have := hγ'.infinite
    exact (hP.subset hsubP).not_infinite (Set.infinite_coe_iff.1 this)
  have hKtype : Surface.IsOfType K γ 0 0 :=
    hγ.of_homeomorph ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ K))
  -- so the glued space has the type `(g, 0, n)`
  have hR : Surface.IsOfType (Surface.IdealRealization side) γ 0 n := by
    have h1 := (hKtype.compl_of_closed hP).of_homeomorph
      (hj.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)).symm
    rwa [hPn, hcusp] at h1
  obtain rfl : γ = g := by
    have h1 := hR.eulerCharacteristic_eq_of_punctured
    rw [hχ] at h1
    omega
  have hE₀ : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have := hR.boundarylessManifold (𝓡∂ 2)
  have := hR.t2Space
  -- its triangulation by its own triangles is smooth, and its skein algebra is finite
  let lam : Surface.IdealTriangulation (Surface.IdealRealization side) F E :=
    Surface.IdealTriangulation.ofSideEquiv side (Equiv.refl F) inferInstance hsurj hle
  have hlam : lam.IsSmooth (𝓡∂ 2) Surface.IdealRealization.orientation :=
    Surface.IdealTriangulation.isSmooth_ofSideEquiv _ hsurj
  obtain ⟨ChR, hChR⟩ := exists_algHom_isChebyshevFrobenius hE₀
    (Surface.IdealRealization.orientation (side := side)) A hN hξ
  obtain ⟨m, c, hc, hgen⟩ :=
    Surface.IdealTriangulation.exists_isNormalSystem_closure_of_cornerNumbers (lam := lam)
      (fun C k hC => hC.exists_cornerNumbers hlam)
      (fun k x hk => Surface.IdealTriangulation.exists_isNormalCurve_of_cornerNumbers hlam x hk)
  have hfinR : Module.Finite ChR.range
      (SkeinAlgebra (Surface.IdealRealization.orientation (side := side)) ℂ A) :=
    finite_range_of_isChebyshevFrobenius_of_isNormalSystem _ lam hlam c hc hgen hN ChR hChR
  -- the surface is diffeomorphic to the model
  obtain ⟨Φ, hΦ⟩ := Surface.exists_diffeomorph_of_isOfType_punctured
    (Surface.IdealRealization.orientation (side := side)) o₁ hR hF₁
  exact SkeinAlgebra.finite_range_of_surjective_mapAlgHom Φ.contMDiff Φ.injective hΦ
    (SkeinAlgebra.mapAlgEquiv (R := ℂ) (A := A) Φ hΦ).surjective hChR hCh₁

end Skein.KCF
