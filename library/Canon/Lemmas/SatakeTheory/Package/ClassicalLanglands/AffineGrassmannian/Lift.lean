import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Disc
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.AffineGrassmannian.PointLattice

/-!
# Loops lift admissible lattices fppf locally

The torsor of an admissible lattice over `R⟦t⟧` is smooth and faithfully flat. Its restriction
to `t = 0` is an fppf cover `R'` of `R`, and by formal smoothness the tautological point there
lifts to `R'⟦t⟧`; so over `R'` the lattice is the translate of the standard one by a loop.

## Main results

* `HopfAlgebra.IsAdmissible.exists_smooth_trivialisation`: a smooth faithfully flat algebra over
  `S` whose points trivialise the lattice.
* `Algebra.exists_fppf_point`, `PowerSeries.exists_map_comp`: the cover and the lift.
* `HopfAlgebra.exists_fppf_pointLattice`: local surjectivity of loops on admissible lattices.
-/

noncomputable section

universe u

open TensorProduct PowerSeries

namespace SatakePackage

/-- Base change of a faithfully flat algebra of finite presentation along a map gives an fppf
algebra with a point. -/
theorem Algebra.exists_fppf_point {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra S T] [Module.FaithfullyFlat S T] [Algebra.FinitePresentation S T] (ε : S →+* R) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (p : T →+* R'),
      Module.FaithfullyFlat R R' ∧ Algebra.FinitePresentation R R' ∧
      ∀ s, p (algebraMap S T s) = algebraMap R R' (ε s) := by
  let := ε.toAlgebra
  refine ⟨R ⊗[S] T, inferInstance, inferInstance,
    (Algebra.TensorProduct.includeRight : T →ₐ[S] R ⊗[S] T).toRingHom, inferInstance,
    inferInstance, fun s ↦ ?_⟩
  exact (AlgHom.commutes (Algebra.TensorProduct.includeRight : T →ₐ[S] R ⊗[S] T) s).trans
    (Algebra.TensorProduct.algebraMap_apply s)

/-- A point modulo `t` of a formally smooth algebra over power series lifts to power series. -/
theorem PowerSeries.exists_map_comp {R R' T : Type u} [CommRing R] [CommRing R'] [Algebra R R']
    [CommRing T] [Algebra R⟦X⟧ T] [Algebra.FormallySmooth R⟦X⟧ T] (p : T →+* R')
    (hp : ∀ s, p (algebraMap R⟦X⟧ T s) = algebraMap R R' (constantCoeff s)) :
    ∃ q : T →+* R'⟦X⟧, ∀ s, q (algebraMap R⟦X⟧ T s) = PowerSeries.map (algebraMap R R') s := by
  let f : T →ₐ[R⟦X⟧] R'⟦X⟧ ⧸ Ideal.span {(X : R'⟦X⟧)} :=
    { ((Ideal.Quotient.mk _).comp (C.comp p)) with
      commutes' := fun s ↦ by
        change Ideal.Quotient.mk _ (C (p (algebraMap R⟦X⟧ T s))) =
          Ideal.Quotient.mk _ (algebraMap R⟦X⟧ R'⟦X⟧ s)
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_dvd_iff, map_sub, constantCoeff_C, hp]
        simp only [RingHom.algebraMap_toAlgebra, ← coeff_zero_eq_constantCoeff,
          coeff_map, sub_self] }
  obtain ⟨q, -⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  exact ⟨q.toRingHom, fun s ↦ q.commutes s⟩

end SatakePackage

namespace SatakePackage.HopfAlgebra

open _root_.HopfAlgebra

open SatakePackage

open RightComodule _root_.RightComodule

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {μ : H →ₗ[k] k}
  (hμ : IsNormalizedIntegral μ) [Algebra.Smooth k H] {n : ℕ} {c : Fin n → Fin n → H}
  (hc : FDComod.IsComatrix (k := k) c)
  (hgen : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)

include hμ hc hgen

/-- **The covering of an admissible lattice**: a smooth faithfully flat algebra over `S` at each
of whose points the lattice is the translate of the standard one by a point of the group. -/
theorem IsAdmissible.exists_smooth_trivialisation {S K : Type u} [CommRing S] [Algebra k S]
    [CommRing K] [Algebra k K] [Algebra S K] [IsScalarTower k S K] [FaithfulSMul S K] (f : S)
    [IsLocalization.Away f K] {Λ : Submodule S (Fin n → K)} (hadm : IsAdmissible k c Λ)
    (hΛ : IsFrameLattice Λ) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra S T), Module.FaithfullyFlat S T ∧
      Algebra.Smooth S T ∧ ∀ (S' K' : Type u) [CommRing S'] [CommRing K'] [Algebra k K']
        [Algebra S' K'] (ψ : K →ₐ[k] K') (q : T →+* S'),
        (∀ s, algebraMap S' K' (q (algebraMap S T s)) = ψ (algebraMap S K s)) →
          ∃ g : H →ₐ[k] K', mapLattice S' ψ Λ = pointLattice S' c g := by
  have hT := isTorsorOrder_coordAlgebra hc hgen hΛ hadm
  refine ⟨coordAlgebra k c Λ, inferInstance, inferInstance, hT.faithfullyFlat hμ, hT.smooth hμ,
    fun S' K' _ _ _ _ ψ q hq ↦ ?_⟩
  let q' : (coordAlgebra k c Λ).restrictScalars k →ₐ[k] K' :=
    { ((algebraMap S' K').comp q).comp (toOrder (coordAlgebra k c Λ)).toRingEquiv.toRingHom with
      commutes' := fun r ↦ by
        change algebraMap S' K' (q (toOrder (coordAlgebra k c Λ) (algebraMap k _ r))) = _
        rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply k S, hq,
          ← IsScalarTower.algebraMap_apply k S K, AlgHom.commutes] }
  rw [← latticeOf_coordAlgebra hc hΛ hadm]
  exact hT.exists_mapLattice_eq_pointLattice (hc := hc) (ψ := ψ) hμ f q' (fun t ↦ ⟨_, rfl⟩) fun s ↦
      hq s

/-- **Loops lift admissible lattices fppf locally**: an admissible lattice over `R⟦t⟧` becomes,
over a faithfully flat algebra of finite presentation, the translate of the standard lattice by
a loop. -/
theorem exists_fppf_pointLattice {R : Type u} [CommRing R] [Algebra k R]
    {Λ : Submodule R⟦X⟧ (Fin n → LaurentSeries R)} (hadm : IsAdmissible k c Λ)
    (hΛ : IsFrameLattice Λ) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra k R') (φ : R →ₐ[k] R'),
      φ.toRingHom.FaithfullyFlat ∧ φ.toRingHom.FinitePresentation ∧
      ∃ g : H →ₐ[k] LaurentSeries R',
        mapLattice R'⟦X⟧ (LaurentSeries.mapCoeffAlgHom φ) Λ = pointLattice R'⟦X⟧ c g := by
  obtain ⟨T, _, _, hflat, hsmooth, htriv⟩ :=
    hadm.exists_smooth_trivialisation hμ hc hgen (X : R⟦X⟧) hΛ
  obtain ⟨R', _, algR, p, hflat', hfp, hp⟩ :=
    Algebra.exists_fppf_point (T := T) (constantCoeff : R⟦X⟧ →+* R)
  obtain ⟨q, hq⟩ := PowerSeries.exists_map_comp p hp
  let : Algebra k R' := ((algebraMap R R').comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq fun _ ↦ rfl
  refine ⟨R', inferInstance, inferInstance, IsScalarTower.toAlgHom k R R',
    RingHom.faithfullyFlat_algebraMap_iff.mpr hflat',
    RingHom.finitePresentation_algebraMap.mpr hfp, htriv _ _ _ q fun s ↦ ?_⟩
  rw [hq]
  refine HahnSeries.ext (funext fun j ↦ ?_)
  rw [LaurentSeries.coeff_mapCoeffAlgHom]
  refine (PowerSeries.coeff_coe _ j).trans ?_
  refine Eq.trans ?_ (congrArg _ (PowerSeries.coeff_coe s j)).symm
  split_ifs <;> simp

end SatakePackage.HopfAlgebra

end
