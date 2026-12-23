/-
The skein algebra of a surface of finite type at a root of unity is a finitely generated module
over its centre.
-/
import Canon.Lemmas.Skein.OrderlyGeneration.Reduction
import Canon.Lemmas.Surface.IdealRealization.SmoothExists
import Canon.Lemmas.Surface.NormalRealisation.Exists
import Canon.Lemmas.Unicity.SkeinTriangulated

/-!
# The skein algebra at a root of unity is finite over its centre

Let `ζ` be a complex root of unity.  For every oriented surface `F` of type `(g, 0, p)`, charted
over any model, the Kauffman bracket skein algebra of the thickened surface at `ζ` is a finitely
generated module over its centre.

Three points are removed from the surface.  What is left has type `(g, 0, p + 3)`, so it has a
smooth ideal triangulation (`Surface.IsOfType.exists_idealTriangulation_isSmooth`), whatever `g`
and `p` are, and its skein algebra is finite over its centre by the quantum trace
(`Skein.SkeinAlgebra.isPrimeRing_and_finite_center_and_dim_eq_piDegree`, with a square root of
`ζ⁻¹` for the parameter of the Chekhov–Fock algebra).  The homomorphism of skein algebras induced
by the inclusion is onto (`Skein.SkeinAlgebra.inclOpens_surjective_of_finite_compl`), a
surjective homomorphism of algebras carries the centre into the centre, and so the finiteness
passes to the skein algebra of the surface.

## Main results

* `Module.Finite.center_of_surjective`: the image of an algebra which is finite over its centre
  under a homomorphism of algebras is finite over its centre.
* `Skein.SkeinAlgebra.finite_center_of_isOfType`: the skein algebra of a surface of finite type
  at a root of unity is finite over its centre.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

/-- The image of an algebra which is a finitely generated module over its centre under a
surjective homomorphism of algebras is a finitely generated module over its centre: the
homomorphism carries central elements to central elements. -/
theorem Module.Finite.center_of_surjective {k A B : Type*} [CommSemiring k] [Semiring A]
    [Semiring B] [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) (hf : Surjective f)
    [h : Module.Finite (Subalgebra.center k A) A] : Module.Finite (Subalgebra.center k B) B := by
  classical
  obtain ⟨s, hs⟩ := h.1
  refine ⟨⟨s.image f, eq_top_iff.2 ?_⟩⟩
  rintro b -
  obtain ⟨a, rfl⟩ := hf b
  have ha : a ∈ Submodule.span (Subalgebra.center k A) (s : Set A) := hs ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (Finset.mem_image_of_mem f hx)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul z x _ hx =>
    have hz : f (z : A) ∈ Subalgebra.center k B := by
      rw [Subalgebra.mem_center_iff]
      intro b
      obtain ⟨a, rfl⟩ := hf b
      rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.1 z.2 a]
    have h1 : f (z • x) = (⟨f (z : A), hz⟩ : Subalgebra.center k B) • f x := by
      change f ((z : A) * x) = f (z : A) * f x
      rw [map_mul]
    rw [h1]
    exact Submodule.smul_mem _ _ hx

noncomputable section

namespace Skein.SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {g p : ℕ}

/-- **The skein algebra at a root of unity is finite over its centre.**  Let `F` be an oriented
surface of type `(g, 0, p)`, charted over any model, and `ζ` a complex root of unity.  Then the
Kauffman bracket skein algebra of the thickened surface at `ζ` is a finitely generated module
over its centre. -/
theorem finite_center_of_isOfType (o : Manifold.Orientation I F)
    (hF : Surface.IsOfType F g 0 p) (ζ : ℂˣ) (hζ : IsOfFinOrder ζ) :
    Module.Finite (Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ζ))
      (SkeinModule (thickenedOrientation o) ℂ ζ) := by
  -- a square root of `ζ⁻¹`, of finite order
  obtain ⟨ξ, hξζ, hξ⟩ : ∃ ξ : ℂˣ, ξ⁻¹ ^ 2 = ζ ∧ IsOfFinOrder ξ := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((ζ⁻¹ : ℂˣ) : ℂ) (n := 2) (by norm_num)
    have hz0 : z ≠ 0 := fun h0 => by
      rw [h0, zero_pow two_ne_zero] at hz
      exact (ζ⁻¹).ne_zero hz.symm
    have hsq : (Units.mk0 z hz0) ^ 2 = ζ⁻¹ := Units.ext (by simpa using hz)
    refine ⟨Units.mk0 z hz0, by rw [inv_pow, hsq, inv_inv], ?_⟩
    obtain ⟨n, hn, hζn⟩ := isOfFinOrder_iff_pow_eq_one.1 hζ
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * n, by omega, ?_⟩
    rw [pow_mul, hsq, inv_pow, hζn, inv_one]
  subst hξζ
  -- the surface over the half-plane on a type of the lowest universe
  obtain ⟨F₀, _, _, _, o₀, Φ, hF₀, hΦ⟩ := exists_halfSpace_model o hF
  have := hF₀.t2Space
  have := hF₀.boundarylessManifold (𝓡∂ 2)
  have hE₀ : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  -- three points are removed
  have := hF₀.infinite
  obtain ⟨V, hV⟩ := Infinite.exists_subset_card_eq F₀ 3
  let U : Opens F₀ := ⟨(V : Set F₀)ᶜ, V.finite_toSet.isClosed.isOpen_compl⟩
  have hU : Surface.IsOfType ↥U g 0 (p + 3) := hV ▸ hF₀.compl_finset_opens V
  have := hU.boundarylessManifold (𝓡∂ 2)
  -- the open part has a smooth ideal triangulation, so its skein algebra is finite over its
  -- centre
  obtain ⟨Fc, Ec, _, _, lam, hlam⟩ :=
    hU.exists_idealTriangulation_isSmooth (o₀.restrictOpens U) (by omega) (by omega)
  have hfinU : Module.Finite
      (Subalgebra.center ℂ (SkeinAlgebra (o₀.restrictOpens U) ℂ (ξ⁻¹ ^ 2)))
      (SkeinAlgebra (o₀.restrictOpens U) ℂ (ξ⁻¹ ^ 2)) :=
    (isPrimeRing_and_finite_center_and_dim_eq_piDegree (o₀.restrictOpens U) lam hlam
      (fun k x hk => Surface.IdealTriangulation.exists_isNormalCurve_of_cornerNumbers hlam x hk)
      ξ hξ).2.1
  -- from the open part to the surface
  have hfin₀ : Module.Finite (Subalgebra.center ℂ (SkeinAlgebra o₀ ℂ (ξ⁻¹ ^ 2)))
      (SkeinAlgebra o₀ ℂ (ξ⁻¹ ^ 2)) :=
    Module.Finite.center_of_surjective (inclOpens o₀ ℂ (ξ⁻¹ ^ 2) U)
      (inclOpens_surjective_of_finite_compl hE₀ o₀ ℂ (ξ⁻¹ ^ 2) (by simp [U]))
  -- back to the given surface
  exact Module.Finite.center_of_surjective
    (mapAlgEquiv (R := ℂ) (A := ξ⁻¹ ^ 2) Φ.symm hΦ.diffeomorph_symm).toAlgHom
    (mapAlgEquiv (R := ℂ) (A := ξ⁻¹ ^ 2) Φ.symm hΦ.diffeomorph_symm).surjective

end Skein.SkeinAlgebra
