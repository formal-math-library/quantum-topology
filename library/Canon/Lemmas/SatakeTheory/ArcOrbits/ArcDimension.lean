import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Height
import Canon.Lemmas.LanglandsTheory.LoopFamilies.Grassmannian
import Canon.Lemmas.LanglandsSatake.Pinning.OppositeBorel
import Canon.Lemmas.SatakeTheory.ArcOrbits.ImmersedOrbits

/-!
# The number of parameters of arcs

Let `l` be a dominant cocharacter.  The arcs in the unipotent radical, up to those that fix `t^l` in
the affine Grassmannian, form an affine space of dimension `⟨2ρ, l⟩`.

## Main results

* `PositiveGradedBialgebra.IsUniversalArc.natCast_eq_twoRho`: the dimension.
* `HopfAlgebra.BorelTorus.apply_twoRho_eq_of_arcOrbit_eq`: it is the same for the dual weight.
-/

noncomputable section

universe u

open AlgebraicGeometry LanglandsStatement PositiveGradedBialgebra

namespace HopfAlgebra.BorelTorus

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {l l' : X →+ ℤ} (hl : P.IsDominant l)

include hH hl

/-- **Dual weights** have the same pairing with the sum of the positive roots. -/
theorem apply_twoRho_eq_of_arcOrbit_eq [Algebra.FiniteType k H] (hl' : P.IsDominant l')
    (h : P.arcOrbit l' = P.arcOrbit (-l)) : l' P.twoRho = l P.twoRho := by
  obtain ⟨P', -, -, h2, hdom, -, -, horb⟩ := LanglandsSatake.exists_oppositeBorel hH P
  obtain ⟨d, hd, hdim⟩ := LanglandsTheory.LoopFamilies.exists_pointsDimension_arcOrbit P hH hl'
  obtain ⟨d', hd', hdim'⟩ := LanglandsTheory.LoopFamilies.exists_pointsDimension_arcOrbit P' hH
    ((hdom (-l)).2 (by rwa [neg_neg]))
  rw [horb, ← h, hdim] at hdim'
  obtain rfl : d = d' := by exact_mod_cast hdim'
  rw [← hd, hd', h2, map_neg, AddMonoidHom.neg_apply, neg_neg]

variable [P.radical.IsHopfIdeal k] [Algebra.FiniteType k H]

/-- **The number of parameters** of the arcs up to those that fix `t^l`. -/
theorem _root_.PositiveGradedBialgebra.IsUniversalArc.natCast_eq_twoRho {A : Type u} [CommRing A]
    [Algebra k A] {u : Points k (H ⧸ P.radical) (PowerSeries A)}
    (hu : IsUniversalArc P.radicalGrading l u) {n : ℕ} (e : A ≃ₐ[k] MvPolynomial (Fin n) k) :
    (n : ℤ) = l P.twoRho := by
  classical
  obtain ⟨deg, hA, -, -, -⟩ := P.exists_isPositiveGrading_radical hH
  obtain ⟨I, ⟨G⟩⟩ := exists_generators P.radicalGrading
  have : Algebra.FiniteType k (H ⧸ P.radical) :=
    .of_surjective (Ideal.Quotient.mkₐ k P.radical) (Ideal.Quotient.mkₐ_surjective k P.radical)
  have : Finite I := G.finite hA
  let _ : Fintype I := .ofFinite I
  have h := P.bijOn_degree hH hA G
  obtain ⟨φ, -⟩ := hu.exists_algEquiv hA (G.isUniversalArc (l := l) hA
    (Fintype.equivFin (Σ i, Fin (l (G.degree i)).toNat)))
  have hn := ringKrullDim_eq_of_ringEquiv (e.symm.trans φ).toRingEquiv
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, zero_add, zero_add, Nat.card_fin, Nat.card_fin] at hn
  obtain rfl : n = Fintype.card (Σ i, Fin (l (G.degree i)).toNat) := by exact_mod_cast hn
  rw [Fintype.card_sigma, Nat.cast_sum, twoRho,
    ← finsum_mem_eq_of_bijOn G.degree h fun _ _ => rfl, finsum_mem_univ, finsum_eq_sum_of_fintype,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.card_fin, Int.toNat_of_nonneg (hl _ (h.mapsTo (Set.mem_univ i)))]

end HopfAlgebra.BorelTorus

end
