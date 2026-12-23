import Canon.Lemmas.AffineGroup.Torsor.Trivial
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedPoints
import Canon.Lemmas.MainEquivalence.Iwasawa.Decomposition
import Canon.Lemmas.MainEquivalence.Iwasawa.DiscSections

/-!
# The Iwasawa decomposition on discs over a field

Let `G` be a reductive group and `P` a parabolic subgroup. On the disc around finitely many points
of a curve over a field, a loop of `G` is the product of an arc of `G` and a loop of `P`. Over an
algebraically closed field, the torsors on the disc have sections.

## Main results

* `MainEquivalence.exists_section_discRing`
* `MainEquivalence.exists_arc_mul_attractor_of_field`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open HopfAlgebra LanglandsSpectral PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {K : Type u} [Field K] [Algebra k K]
  {x : I → ((Spec (.of K)).asOver (Spec (.of k)) ⟶ X)}

/-- **Torsors on discs over an algebraically closed field have sections.** -/
theorem exists_section_discRing [IsAlgClosed K] (E : AffineTorsor k H (discRing x)) :
    ∃ s : E.A →ₐ[k] discRing x, ∀ b, s (algebraMap _ E.A b) = b := by
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  have := E.isTorsor.smooth
  have := E.isTorsor.faithfullyFlat
  have := (isBandIdeal_discKer x).finite_quotient 1
  let Γ := discRing x ⧸ discKer x 0 ^ 1
  obtain ⟨z⟩ := LanglandsTheory.exists_algHom_of_finite K (R := Γ) (T := Γ ⊗[discRing x] E.A)
  let s₀ : E.A →ₐ[discRing x] Γ :=
    (z.restrictScalars (discRing x)).comp Algebra.TensorProduct.includeRight
  have : IsAdicComplete (discKer x 0 ^ 1) (discRing x) := by
    rw [pow_one]
    exact isAdicComplete_discKer x
  obtain ⟨s, -⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete s₀
  exact ⟨s.restrictScalars k, s.commutes⟩

variable [ConnectedSpace (PrimeSpectrum H)] {Y : Type u} [AddCommGroup Y] [Module.Free ℤ Y]
  [Module.Finite ℤ Y] {l : Y →+ ℤ}

/-- **The Iwasawa decomposition on discs over a field.** -/
theorem exists_arc_mul_attractor_of_field (hH : IsReductive k H) (B : BorelTorus k H Y)
    (hl : B.IsDominant l) (γ : Points k H (puncturedRing x)) :
    ∃ (a : Points k H (discRing x))
      (p : Points k (H ⧸ attractorIdeal (innerAction B.torus) l) (puncturedRing x)),
      pointsMap k H (IsScalarTower.toAlgHom k (discRing x) (puncturedRing x)) a *
        Points.comap (Bialgebra.Quotient.mkBialgHom (R := k)
          (attractorIdeal (innerAction B.torus) l)) p = γ := by
  obtain ⟨χ, hχd, -, -, hχ⟩ := exists_isDominantWeight_of_isDominant hH B hl
  obtain ⟨ι, _, R, -, _, ⟨E⟩⟩ := hH.exists_rootDecomposition B.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero B.torus_surjective B.isMaximalTorus hH
  obtain ⟨V, hV, hVχ⟩ := BorelTorus.exists_simple_isHighestWeight E hχd
  obtain ⟨v, ξ, hv, hξv, hξ, hlt⟩ := exists_highestCoordinate hH B hl hχ hVχ
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨g₀, c, hc, hs⟩ := exists_translate_eq_mul_algebraMap hξv γ
  have hy : ∀ j, x j = algHomEquivSpec (AlgHom.id k K) ≫ x j := fun j => by
    rw [algHomEquivSpec_id, Category.id_comp]
  obtain ⟨s, hs', hsu⟩ := hs ξ
  obtain ⟨a, q, hq, haq⟩ := exists_arc_mul_attractor_of_isUnit hH B hl hχ hv hξv hξ hlt hVχ
    (e := AlgHom.id k K) Function.injective_id hy (γ := pointsMap k H (Algebra.ofId k _) g₀ * γ)
    (c := c) (fun η => by rw [puncturedHom_id]; exact hs η)
    (hs' ▸ hc.mul ((hsu rfl).map _))
  obtain ⟨p, hp⟩ := exists_subgroupPoints_eq _ hq
  refine ⟨(pointsMap k H (Algebra.ofId k _) g₀)⁻¹ * a, p, ?_⟩
  have hp' : Points.comap (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction B.torus) l)) p = q := hp
  rw [hp', map_mul, mul_assoc, haq, map_inv, pointsMap_pointsMap_apply,
    Subsingleton.elim (AlgHom.comp _ _) (Algebra.ofId k _), inv_mul_cancel_left]

end MainEquivalence
