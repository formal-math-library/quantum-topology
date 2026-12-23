import Canon.Lemmas.SatakeTheory.CasselmanShalika.NonDominant

/-!
# Conjugate arcs

Let `l` be a dominant cocharacter.  The conjugates by `t ^ l` of the arcs of the unipotent radical
are arcs, and their residues vanish.  So the lattices of the loops `t ^ (-l) n t ^ l` are moved by
arcs.  The arcs modulo deep ones are an affine space of dimension `l (2ρ)`.

## Main results

* `HopfAlgebra.BorelTorus.exists_movedArc_mul_eq_mul`: translations by arcs.
* `HopfAlgebra.BorelTorus.natCast_eq_of_isUniversalArc`: the dimension.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory PositiveGradedBialgebra SatakeTheory

namespace HopfAlgebra.BorelTorus

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : BorelTorus k H X} [P.radical.IsHopfIdeal k] (hH : IsReductive k H)
  {l : X →+ ℤ} (hl : P.IsDominant l) {R : CommAlgCat.{u} k}

include hH hl

/-- The conjugates of an arc by `t ^ l` are arcs without residues. -/
theorem exists_movedArc_mul_eq_mul {f : P.simpleRoots → H ⧸ P.radical}
    (hf : ∀ α, f α ∈ P.radicalGrading α.1) (v : Points k (H ⧸ P.radical) (PowerSeries R)) :
    ∃ g : Points k (H ⧸ P.radical) (PowerSeries R), arcResidue f l g = 0 ∧
      ∀ (S : CommAlgCat.{u} k) (φ : R ⟶ S) (n : Points k (H ⧸ P.radical) (PowerSeries S)),
        P.movedArc l 0 (pointsMap k _ (PowerSeries.mapAlgHom φ.hom) g * n) =
          ArcGroup.toLoopGroup k H S (subgroupPoints P.radical
            (pointsMap k _ (PowerSeries.mapAlgHom φ.hom) v)) * P.movedArc l 0 n := by
  obtain ⟨g, hg⟩ := exists_movedArc_add_eq hH hl v
  have h := hg 0
  rw [zero_add] at h
  refine ⟨g, (h.2 f).trans (arcResidue_eq_zero hf 0 fun x a _ => by simp), fun S φ n => ?_⟩
  have h₁ := congrArg (pointsMap k H (LaurentSeries.mapCoeffAlgHom φ.hom)) (h.1 0)
  rw [pointsMap_movedArc, pointsMap_movedArc] at h₁
  have h₀ : P.loopPoint 0 = 1 := by
    have := P.loopPoint_add 0 0
    rwa [add_zero, left_eq_mul] at this
  simp only [movedArc, arcLoop, add_zero, h₀, map_one, inv_one, one_mul, mul_one] at h₁ ⊢
  rw [← h₁, map_mul, map_mul]
  group

/-- The number of parameters of the arcs modulo deep ones. -/
theorem natCast_eq_of_isUniversalArc {m : ℕ}
    {u : Points k (H ⧸ P.radical) (PowerSeries (MvPolynomial (Fin m) k))}
    (hu : IsUniversalArc P.radicalGrading l u) : (m : ℤ) = l P.twoRho := by
  classical
  have := hH.1
  obtain ⟨deg, I, _, G, hA, hdeg⟩ := P.exists_generators_radical hH
  obtain ⟨E, -⟩ := hu.exists_algEquiv hA (G.isUniversalArc (l := l) hA (Fintype.equivFin _))
  have h := ringKrullDim_eq_of_ringEquiv E.toRingEquiv
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, zero_add, zero_add, Nat.card_fin, Nat.card_fin,
    Fintype.card_sigma] at h
  simp only [Fintype.card_fin] at h
  have h' : m = ∑ i, (l (G.degree i)).toNat := by exact_mod_cast h
  rw [h', Nat.cast_sum, twoRho, ← finsum_mem_eq_of_bijOn (f := G.degree) G.degree
    (P.bijOn_degree hH hA G) fun _ _ => rfl, finsum_mem_univ, finsum_eq_sum_of_fintype, map_sum]
  exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (hl _ (hdeg i))

end HopfAlgebra.BorelTorus

end
