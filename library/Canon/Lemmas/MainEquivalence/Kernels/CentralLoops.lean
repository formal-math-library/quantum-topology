import Canon.Lemmas.LanglandsSatake.Semisimple.UnitExtensions
import Canon.Lemmas.MainEquivalence.DeepBundles.CentralCocharacters
import Canon.Lemmas.MainEquivalence.Hecke.SchubertLoops

/-!
# Translations by central coweights

A coweight `κ` that is orthogonal to all roots is central: the loop `t ^ κ` commutes with all loops,
and the loops in the Schubert variety of `κ` are the products of `t ^ κ` with arcs.

## Main results

* `SatakeTheory.MainEquivalence.isCentralPoint_loopPoint`: `t ^ κ` is central.
* `SatakeTheory.MainEquivalence.exists_eq_of_mem_schubertVariety`: its Schubert variety.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsSpectral
  PositiveGradedBialgebra SatakeTheory.Parabolic
open LaurentSeries (mapCoeffAlgHom)
open FurtherNotions.SchubertVariety (loopPoint_mem_schubertCell loopTranslation_eq_map)

namespace SatakeTheory.MainEquivalence

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {κ : Λ →+ ℤ}
  (hκ : ∀ α ∈ P.positiveRoots, κ α = 0)

include hκ

/-- The orbit of a central coweight has dimension zero. -/
theorem map_twoRho_eq_zero : κ P.twoRho = 0 :=
  finsum_mem_induction (fun x => κ x = 0) (map_zero κ)
    (fun x y hx hy => by rw [map_add, hx, hy, add_zero]) hκ

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

include hH

/-- **Translations by a coweight that is orthogonal to the roots** are central. -/
theorem isCentralPoint_loopPoint : IsCentralPoint (P.loopPoint κ) := by
  have := hH.1
  have : Algebra.FiniteType k H := inferInstance
  obtain ⟨ι, _, D, b, F, htor, -, -, -, hev, -, -, -, -, hpos⟩ := P.exists_cellDatum hH
  have h (i) : κ (D.P.root i) = 0 := by
    let := D.P.indexNeg
    obtain h | h := RootPairing.Base.IsPos.or_neg b i
    · exact hκ _ (hpos ▸ ⟨i, h, rfl⟩)
    · have h := hκ (D.P.root (-i)) (hpos ▸ ⟨-i, h, rfl⟩)
      rwa [show D.P.root (-i) = -D.P.root i from by simp, map_neg, neg_eq_zero] at h
  intro B _ _ ψ t
  obtain ⟨t', ht⟩ := exists_subgroupPoints_eq (fixedIdeal (innerAction D.torus) 0) (g := t)
    fun a ha => by
      have e : fixedIdeal (innerAction D.torus) 0 = ⊥ :=
        Ideal.span_eq_bot.2 fun a ⟨x, hx, _⟩ => absurd rfl hx
      rw [e, Ideal.mem_bot] at ha
      rw [ha, map_zero]
  let χ := ψ.comp (LaurentPolynomial.toLaurentSeriesAlgHom k)
  have h' := (D.isCentralPoint_torusPoint (htor ▸ F) (l := 0) (ν := κ) (fun i _ => h i) k B χ
    t').map (subgroupPoints _)
  rw [ht, pointsMap_torusPoint] at h'
  have e : subgroupPoints _ (torusPoint
      (leviTorus D.torus 0 : H ⧸ fixedIdeal (innerAction D.torus) 0 →ₐ[k] AddMonoidAlgebra k Λ)
        ((χ : LaurentPolynomial k →* B).comp (cocharacterPoint κ k))) =
      pointsMap k H ψ (P.loopPoint κ) := by
    rw [BorelTorus.loopPoint_eq_tpow hev htor]
    refine Eq.trans ?_ (pointsMap_torusPoint ψ _ _).symm
    refine congrArg (torusPoint (D.torus : H →ₐ[k] AddMonoidAlgebra k Λ)) ?_
    refine MonoidHom.ext fun x => ?_
    have e' := LaurentSeries.coe_unitT_zpow (k := k) (κ x.toAdd)
    have e₁ : LaurentPolynomial.toLaurentSeriesAlgHom k (LaurentPolynomial.T (κ x.toAdd)) =
        HahnSeries.single (κ x.toAdd) 1 := by
      refine (AddMonoidAlgebra.lift_single _ _ _).trans ?_
      rw [Algebra.smul_def, map_one, one_mul]
      rfl
    have e₂ : D.P.toLinearMap.flip κ x.toAdd = κ x.toAdd := hev _ _
    refine congrArg ψ (e₁.trans (e'.symm.trans ?_))
    change _ = (((LaurentSeries.unitT k) ^ D.P.toLinearMap.flip κ x.toAdd :
      (LaurentSeries k)ˣ) : LaurentSeries k)
    rw [e₂]
  rwa [e] at h'

/-- Translations by a central coweight commute with all loops. -/
theorem commute_constantLoop {R : CommAlgCat.{u} k} (g : LoopGroup k H R) :
    Commute g (constantLoop k H R (P.loopPoint κ)) :=
  isCentralPoint_loopPoint hκ hH (LaurentSeries R) (mapCoeffAlgHom (Algebra.ofId k R)) g

/-- Coweights that are orthogonal to the roots are minimal. -/
theorem eq_of_dominanceLE {ν : Λ →+ ℤ} (hν : P.IsDominant ν) (h : P.DominanceLE ν κ) : ν = κ := by
  obtain ⟨n, hn, hn'⟩ := P.exists_twoRho_eq_two_mul hH h
  have := LanglandsSatake.twoRho_nonneg_of_isDominant P hν
  rw [AddMonoidHom.sub_apply, map_twoRho_eq_zero hκ] at hn
  exact (sub_eq_zero.1 (hn' (by omega))).symm

/-- **The Schubert variety of a central coweight**, over a field. -/
theorem exists_eq_of_mem_schubertVariety {ρ : MatrixRealisation k H} {N : ℕ}
    (hb : ρ.IsBounded N (P.loopPoint κ)) {K : Type u} [Field K] [Algebra k K] {g : LoopGroup k H K}
    (hg : ρ.IsBounded N g)
    (h : (ρ.loopPoint N g).left (IsLocalRing.closedPoint K) ∈ ρ.schubertVariety P N κ) :
    ∃ a : ArcGroup k H K, g = constantLoop k H (.of k K) (P.loopPoint κ) *
      ArcGroup.toLoopGroup k H K a := by
  obtain ⟨ν, hν, a, a', rfl⟩ := LanglandsTheory.exists_cartan_extension P K hH g
  obtain ⟨-, hcell⟩ := loopPoint_mem_schubertCell hH P ρ hν hg rfl
  obtain ⟨s, hs, hs'⟩ := ρ.exists_finset_schubertVariety_eq hH P
    (m := κ) (fun α hα => (hκ α hα).ge) ⟨_, P.loopPoint κ, ⟨hb, 1, by simp⟩, rfl⟩
  rw [hs'] at h
  obtain ⟨ν', hν', h⟩ := Set.mem_iUnion₂.1 h
  obtain rfl : ν = ν' := by
    by_contra hne
    exact Set.disjoint_left.1 (ρ.disjoint_schubertCell hH P hν ((hs _).1 hν').1 hne) hcell h
  obtain rfl := eq_of_dominanceLE hκ hH hν ((hs _).1 hν').2
  have h' := (commute_constantLoop hκ hH (R := .of k K) (ArcGroup.toLoopGroup k H K a)).eq
  refine ⟨a * a', ?_⟩
  rw [map_mul, ← mul_assoc, ← h', loopTranslation_eq_map]
  rfl

end SatakeTheory.MainEquivalence

end
