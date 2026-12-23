import Canon.Lemmas.MainEquivalence.Frame.CharacteristicPullback
import Canon.Lemmas.MainEquivalence.ProjectiveLine.LineSymbol
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-!
# Covectors that vanish along the line

A covector of the base with values in a field gives covectors of the product with the line that
vanish along the line, one for each point of the line. If the field is algebraically closed, every
prime of the ring of symbols that lies over the covector and contains the symbol of the derivation
along the line lies in the prime of such a point.

## Main definition

* `DifferentialFrame.lineCovector`: the covector at a point of the line.

## Main results

* `DifferentialFrame.exists_le_lineCovector`: primes in terms of points.
* `DifferentialFrame.exists_lineCovector_iff`: the covectors of a module.
-/

noncomputable section

open MvPolynomial TensorProduct

universe u

/-- A prime over the kernel of a map to a field is the kernel of a map to a larger field. -/
theorem PrimeSpectrum.exists_field_of_comap_eq {A B K : Type u} [CommRing A] [CommRing B] [Field K]
    {f : A →+* K} {φ : A →+* B} {q : PrimeSpectrum B} (h : q.comap φ = PrimeSpectrum.comap f ⊥) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (g : B →+* L),
      PrimeSpectrum.comap g ⊥ = q ∧ g.comp φ = (algebraMap K L).comp f := by
  have hf : RingHom.ker f = q.asIdeal.comap φ := by
    rw [← PrimeSpectrum.comap_asIdeal, h]
    rfl
  let I := RingHom.ker f
  let _ : Algebra (A ⧸ I) K := (RingHom.kerLift f).toAlgebra
  let ψ : A ⧸ I →+* q.asIdeal.ResidueField :=
    Ideal.Quotient.lift I ((algebraMap B q.asIdeal.ResidueField).comp φ) fun a ha => by
      rw [RingHom.comp_apply, Ideal.algebraMap_residueField_eq_zero]
      exact hf.le ha
  let _ : Algebra (A ⧸ I) q.asIdeal.ResidueField := ψ.toAlgebra
  have h1 : Function.Injective (algebraMap (A ⧸ I) K) := RingHom.kerLift_injective f
  have h2 : Function.Injective (algebraMap (A ⧸ I) q.asIdeal.ResidueField) := by
    refine (RingHom.injective_iff_ker_eq_bot ψ).2 (eq_bot_iff.2 fun a ha => ?_)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hf.ge (Ideal.mem_comap.2
      (Ideal.algebraMap_residueField_eq_zero.1 (RingHom.mem_ker.1 ha))))
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain _ _ _ h1 h2
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (K ⊗[A ⧸ I] q.asIdeal.ResidueField)
  let _ : Field (K ⊗[A ⧸ I] q.asIdeal.ResidueField ⧸ m) := Ideal.Quotient.field m
  let g : q.asIdeal.ResidueField →+* K ⊗[A ⧸ I] q.asIdeal.ResidueField ⧸ m :=
    (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeRight.toRingHom
  refine ⟨K ⊗[A ⧸ I] q.asIdeal.ResidueField ⧸ m, inferInstance, inferInstance,
    g.comp (algebraMap B _), ?_, ?_⟩
  · ext b
    rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    exact (map_eq_zero_iff g g.injective).trans Ideal.algebraMap_residueField_eq_zero
  · ext a
    refine congrArg (Ideal.Quotient.mk m) ?_
    exact (Algebra.TensorProduct.includeRight.commutes (Ideal.Quotient.mk I a)).trans
      (Algebra.TensorProduct.includeLeft.commutes (Ideal.Quotient.mk I a)).symm

namespace DifferentialFrame

variable {R K : Type u} [CommRing R] [Field K] {n : ℕ}

/-- The covector of the product with the line which is given by `ζ` on the base and vanishes along
the line, at the point `u` of the line. -/
def lineCovector (q : R →+* K) (ζ : Fin n → K) (u : K) :
    PrimeSpectrum (MvPolynomial (Fin (n + 1)) (Polynomial R)) :=
  PrimeSpectrum.comap (eval₂Hom (Polynomial.eval₂RingHom q u) (Fin.snoc ζ 0 : Fin (n + 1) → K)) ⊥

/-- Such covectors belong to the characteristic variety of a module if they are characteristic. -/
theorem lineCovector_mem_characteristicPrimes {E M : Type*} [Ring E] [AddCommGroup M] [Module E M]
    (Ψ : DifferentialFrame (Polynomial R) E (n + 1)) {q : R →+* K} {ζ : Fin n → K} {u : K} :
    lineCovector q ζ u ∈ Ψ.characteristicPrimes M ↔
      Ψ.IsCharacteristic M (Polynomial.eval₂RingHom q u) (Fin.snoc ζ 0 : Fin (n + 1) → K) :=
  Iff.rfl

theorem X_last_mem_lineCovector (q : R →+* K) (ζ : Fin n → K) (u : K) :
    X (Fin.last n) ∈ (lineCovector q ζ u).asIdeal := by
  rw [lineCovector, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  simp

theorem lineCovector_comap (q : R →+* K) (ζ : Fin n → K) (u : K) :
    (lineCovector q ζ u).comap (lineSymbol R n) = PrimeSpectrum.comap (eval₂Hom q ζ) ⊥ := by
  have h : (eval₂Hom (Polynomial.eval₂RingHom q u) (Fin.snoc ζ 0 : Fin (n + 1) → K)).comp
      (lineSymbol R n) = eval₂Hom q ζ := by
    ext <;> simp [lineSymbol]
  rw [lineCovector, ← PrimeSpectrum.comap_comp_apply, h]

/-- **Points of the line**: a prime over a covector with values in an algebraically closed field
that contains the symbol of the derivation along the line lies in the prime of a point. -/
theorem exists_le_lineCovector [IsAlgClosed K] {q : R →+* K} {ζ : Fin n → K}
    {P : PrimeSpectrum (MvPolynomial (Fin (n + 1)) (Polynomial R))}
    (hX : X (Fin.last n) ∈ P.asIdeal)
    (h : P.comap (lineSymbol R n) = PrimeSpectrum.comap (eval₂Hom q ζ) ⊥) :
    ∃ u : K, P ≤ lineCovector q ζ u := by
  obtain ⟨L, _, _, g, rfl, hg⟩ := PrimeSpectrum.exists_field_of_comap_eq h
  let e : MvPolynomial (Fin (n + 1)) (Polynomial R) →+* Polynomial K :=
    eval₂Hom (Polynomial.mapRingHom q) (Fin.snoc (Polynomial.C ∘ ζ) 0 : Fin (n + 1) → Polynomial K)
  have h1 (s) : g s = Polynomial.aeval (g (C Polynomial.X)) (e s) := by
    have h2 := fun s => DFunLike.congr_fun hg s
    refine DFunLike.congr_fun (MvPolynomial.ringHom_ext (f := g)
      (g := (Polynomial.aeval (g (C Polynomial.X))).toRingHom.comp e) (fun r => ?_)
      (Fin.lastCases ?_ fun i => ?_)) s
    · refine DFunLike.congr_fun (Polynomial.ringHom_ext (f := g.comp C)
        (g := ((Polynomial.aeval (g (C Polynomial.X))).toRingHom.comp e).comp C) (fun r => ?_) ?_) r
      · simpa [lineSymbol, e] using h2 (C r)
      · simp [e]
    · simpa [e] using RingHom.mem_ker.1 hX
    · simpa [lineSymbol, e] using h2 (X i)
  have h2 (u : K) (s) : s ∈ (lineCovector q ζ u).asIdeal ↔ (e s).eval u = 0 := by
    have h3 : eval₂Hom (Polynomial.eval₂RingHom q u) (Fin.snoc ζ 0 : Fin (n + 1) → K) =
        (Polynomial.evalRingHom u).comp e := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (Fin.lastCases ?_ fun i => ?_)
      · simp [e, Polynomial.eval_map]
      · simp [e]
      · simp [e]
    rw [lineCovector, h3]
    exact RingHom.mem_ker
  by_cases h3 : IsAlgebraic K (g (C Polynomial.X))
  · obtain ⟨u, hu⟩ := minpoly.mem_range_of_degree_eq_one K _
      (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible h3.isIntegral))
    refine ⟨u, fun s hs => (h2 u s).2 ((algebraMap K L).injective ?_)⟩
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, hu, ← h1]
    exact hs
  · refine ⟨0, fun s hs => (h2 0 s).2 ?_⟩
    rw [transcendental_iff.1 h3 (e s) ((h1 s).symm.trans hs), Polynomial.eval_zero]

/-- The covectors of a module that vanish along the line and lie over a given one. -/
theorem exists_lineCovector_iff [IsAlgClosed K] {E M : Type*} [Ring E] [AddCommGroup M] [Module E M]
    {Ψ : DifferentialFrame (Polynomial R) E (n + 1)} {q : R →+* K} {ζ : Fin n → K} :
    (∃ P ∈ Ψ.characteristicPrimes M, X (Fin.last n) ∈ P.asIdeal ∧
        P.comap (lineSymbol R n) = PrimeSpectrum.comap (eval₂Hom q ζ) ⊥) ↔
      ∃ v, lineCovector q ζ v ∈ Ψ.characteristicPrimes M := by
  constructor
  · rintro ⟨P, ⟨N, G, hG, hP⟩, hX, h⟩
    obtain ⟨v, hv⟩ := exists_le_lineCovector hX h
    exact ⟨v, N, G, hG, hP.trans hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨_, hv, X_last_mem_lineCovector q ζ v, lineCovector_comap q ζ v⟩

end DifferentialFrame
