import Canon.Lemmas.LanglandsStatement.Whittaker.SimpleRootCoordinate
import Canon.Lemmas.MainEquivalence.CasselmanShalika.BorelArcs
import Canon.Lemmas.MainEquivalence.OpenCell.BasedRootData
import Canon.Lemmas.MainEquivalence.VacuumCharacter.OrbitTransitions
import Canon.MainEquivalence.OrbitResidue

/-!
# The universal loops of the Whittaker orbits as products of root points

The universal loop of a Whittaker orbit is a product of two products of root points. In the
unipotent radical of a Borel subgroup it is one such product, and the parameters of the simple roots
are the sums.

## Main results

* `LanglandsStatement.exists_prod_mul_prod`: products of two products of root points.
* `LanglandsStatement.exists_prod_eq_orbitLoop`: the values of the universal loop.
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra SatakeTheory.MainEquivalence
open LaurentSeries (mapCoeffAlgHom)

namespace LanglandsStatement

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : Pinning k H Λ} (hG : IsReductive k H) {ι : Type u} [Finite ι]
  {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b : D.P.Base}
  (R : RootDecomposition P.toBorelTorus.torus D.P) (hD : D.torus = P.torus)
  (hb : P.HasBasedRootDatum D.P b) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)

include hG R hD hb hlpos

/-- **The product of two products of root points** is one in which the parameters of the simple
roots are the sums. -/
theorem exists_prod_mul_prod {A : Type u} [CommRing A] [Algebra k A] (r r' : ι → A) :
    ∃ (n : Points k (H ⧸ P.borel) A) (x : ι → A),
      subgroupPoints P.borel n =
        (D.lpos.map fun i => D.x i (r i)).prod * (D.lpos.map fun i => D.x i (r' i)).prod ∧
      subgroupPoints P.borel n = (D.lpos.map fun i => D.x i (x i)).prod ∧
      ∀ i ∈ b.support, x i = r i + r' i := by
  have hpos := (hb.isReduced_and_positiveRoots_eq hG).2
  have hpos' : ∀ i ∈ D.lpos, D.P.root i ∈ P.positiveRoots := fun i hi =>
    hpos ▸ ⟨i, (hlpos i).1 hi, rfl⟩
  obtain ⟨n, hn⟩ := exists_subgroupPoints_map hG hD hpos' r
  obtain ⟨n', hn'⟩ := exists_subgroupPoints_map hG hD hpos' r'
  obtain ⟨x, hx⟩ := D.exists_pos_eq R hD b hlpos (g := subgroupPoints P.radical (n * n'))
    fun a ha => subgroupPoints_vanish P.radical _ (radical_eq_radicalIdeal R hpos ▸ ha)
  obtain ⟨m, hm⟩ := exists_subgroupPoints_eq P.borel (g := subgroupPoints P.radical (n * n'))
    fun a ha => subgroupPoints_vanish P.radical _ (P.isUnipotentRadical.1.1 ha)
  refine ⟨m, x, by rw [hm, map_mul, hn, hn'], hm.trans hx, fun i hi => ?_⟩
  obtain ⟨ξ, a, h, -⟩ := exists_isSimpleRootCoordinate P hG (α := D.P.root i)
    (hb.image_support ▸ ⟨i, hi, rfl⟩)
  obtain ⟨κ, hκ, hv⟩ := h.exists_hasRootValue hG hD hpos'
    ((hlpos i).2 (b.isPos_of_mem_support hi)) rfl
  have h₁ := h.pointHom_radical_mul hG n n'
  rw [hv x _ hx, hv r _ hn, hv r' _ hn', ← smul_add] at h₁
  exact smul_right_injective A hκ h₁

/-- **The values of the universal loop** of a Whittaker orbit as products of root points. -/
theorem exists_prod_eq_orbitLoop {m : ι → ℤ} {ν : Λ →+ ℤ} {S A : Type u} [CommRing S] [Algebra k S]
    [CommRing A] [Algebra k A] (f : MvPolynomial (D.OrbitIndex b m ν) S →ₐ[k] A) :
    ∃ (n : LoopGroup k (H ⧸ P.borel) A) (x : ι → LaurentSeries A),
      subgroupPoints P.borel n = pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b m ν S) ∧
      subgroupPoints P.borel n = (D.lpos.map fun i => D.x i (x i)).prod ∧
      ∑ i : b.support, (x i).coeff (-1) = f (D.residueCharacter b m ν S) := by
  classical
  let r (s : ℕ → Prop) [DecidablePred s] (i : ι) : LaurentSeries A :=
    if hi : b.IsPos i then mapCoeffAlgHom f (D.orbitParameter b m ν S s ⟨i, hi⟩) else 0
  have hr (s : ℕ → Prop) [DecidablePred s] : (D.lpos.map fun i => D.x i (r s i)).prod =
      D.rootProduct b (mapCoeffAlgHom f ∘ D.orbitParameter b m ν S s) :=
    congrArg List.prod (List.map_congr_left fun i hi => by
      rw [show r s i = _ from dif_pos ((hlpos i).1 hi), dif_pos ((hlpos i).1 hi)]
      rfl)
  obtain ⟨n, x, h, hx, hxr⟩ := exists_prod_mul_prod hG R hD hb hlpos (r (· = 0)) (r (· ≠ 0))
  refine ⟨n, x, by rw [h, hr, hr, D.map_orbitLoop], hx, ?_⟩
  rw [CellDatum.residueCharacter, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := b.isPos_of_mem_support i.2
  rw [hxr i i.2, show r (· = 0) i = _ from dif_pos hi, show r (· ≠ 0) i = _ from dif_pos hi,
    ← map_add, LaurentSeries.coeff_mapCoeffAlgHom, CellDatum.orbitParameter,
    CellDatum.orbitParameter, CellDatum.orbitParameter, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : (j : ℕ) = 0 <;> simp [hj]

end LanglandsStatement

end
