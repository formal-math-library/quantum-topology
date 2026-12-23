import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LatticePoint

/-!
# The family of submodules of a point of the lattice ambient

A point of the lattice ambient over an algebra is the point of exactly one family of submodules
with projective quotients.

## Main results

* `SatakeTheory.OneLabel.IsLatticePoint.family_unique`: there is at most one.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement Grassmannian

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {N : ℕ} {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
  {W W' : ∀ j, Submodule R (ρ.Slots j N → R)}
  {x : Spec (.of R) ⟶ (ρ.latticeAmbient N K).left}

theorem ker_eq_of_latticeFactorι_eq {ι : Type u} [Fintype ι] {d d' : Fin (Fintype.card ι + 1)}
    (hd : d = d') {M : Matrix (Fin d) ι R} {M' : Matrix (Fin d') ι R} {J : Fin d → ι}
    {J' : Fin d' → ι} {h : IsUnit (M.submatrix id J).det} {h' : IsUnit (M'.submatrix id J').det}
    (e : chartPoint M J h ≫ latticeFactorι K ι d = chartPoint M' J' h' ≫ latticeFactorι K ι d') :
    LinearMap.ker M.mulVecLin = LinearMap.ker M'.mulVecLin := by
  subst hd
  exact ker_eq_of_chartPoint_eq ((cancel_mono _).1 e)

theorem IsFramedPoint.family_unique (h : IsFramedPoint W x) (h' : IsFramedPoint W' x) :
    W = W' := by
  funext j
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  obtain ⟨d, M, J, hJ, hM, rfl⟩ := h
  obtain ⟨d', M', J', hJ', hM', e⟩ := h'
  have e' := congrArg (· ≫ ρ.ambientFactor N K j) e
  simp only [ρ.ambientPoint_factor] at e'
  let p : PrimeSpectrum R := Classical.arbitrary _
  have hd : d j = d' j := latticeFactorι_eq K (ρ.Slots j N)
    (z := chartPoint (M j) (J j) (hJ j) p) (z' := chartPoint (M' j) (J' j) (hJ' j) p)
    (congrArg (fun f : Spec (.of R) ⟶ _ => f p) e')
  rw [hM j, hM' j]
  exact ker_eq_of_latticeFactorι_eq hd e'

/-- **A point of the ambient is that of one family.** -/
theorem IsLatticePoint.family_unique
    (hW : ∀ j, Module.Projective R ((ρ.Slots j N → R) ⧸ W j))
    (hW' : ∀ j, Module.Projective R ((ρ.Slots j N → R) ⧸ W' j)) (h : IsLatticePoint W x)
    (h' : IsLatticePoint W' x) : W = W' := by
  funext j
  refine eq_of_forall_exists fun p => ?_
  obtain ⟨g, hg, y, hy⟩ := exists_isFramedPoint K hW p
  obtain ⟨g', hg', y', hy'⟩ := exists_isFramedPoint K hW' p
  refine ⟨g * g', fun hmem => (p.2.mem_or_mem hmem).elim hg hg', ?_⟩
  let _ : Algebra (Localization.Away g) (Localization.Away (g * g')) :=
    (IsLocalization.Away.awayToAwayRight (S := Localization.Away g) g g').toAlgebra
  let _ : Algebra (Localization.Away g') (Localization.Away (g * g')) :=
    (IsLocalization.Away.awayToAwayLeft (S := Localization.Away g') g' g).toAlgebra
  have : IsScalarTower R (Localization.Away g) (Localization.Away (g * g')) :=
    IsScalarTower.of_algebraMap_eq fun a =>
      (IsLocalization.Away.awayToAwayRight_eq g g' a).symm
  have : IsScalarTower R (Localization.Away g') (Localization.Away (g * g')) :=
    IsScalarTower.of_algebraMap_eq fun a =>
      (IsLocalization.Away.awayToAwayLeft_eq g' g a).symm
  have : IsScalarTower K (Localization.Away g) (Localization.Away (g * g')) := .to₁₃₄ _ R _ _
  have : IsScalarTower K (Localization.Away g') (Localization.Away (g * g')) := .to₁₃₄ _ R _ _
  have e1 := hy.map (Localization.Away (g * g'))
  have e2 := hy'.map (Localization.Away (g * g'))
  simp only [extendSubmodule_extendSubmodule] at e1 e2
  rw [← h _ _ e1] at e1
  rw [← h' _ _ e2] at e2
  exact congrFun (e1.family_unique e2) j

end SatakeTheory.OneLabel

end
