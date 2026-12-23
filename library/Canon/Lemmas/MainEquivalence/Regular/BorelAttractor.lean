import Canon.Lemmas.MainEquivalence.Regular.BorelTangent
import Canon.Lemmas.SatakeTheory.Parabolic.Inner
import Canon.MainEquivalence.BorelForm

/-!
# Points of a Borel subgroup contract to the torus

Let `l` be a cocharacter that is positive on some roots.  The root points of these roots and the
torus lie in the attractor of `l`, and its contraction keeps the torus and kills the root points.

## Main results

* `HopfAlgebra.CellDatum.exists_attractor_eq_mul_tor`: products of root points and a torus point.
* `HopfAlgebra.CellDatum.BorelForm.exists_point_eq_subgroupPoints`: the points of a Borel form.
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic WithConv

namespace SatakeTheory.Parabolic

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]

/-- A point whose orbit extends to `t = 0` lies in the attractor, and its contraction is the value
of the orbit there. -/
theorem exists_subgroupPoints_eq_of_orbit (T : CharacterAction k H X) (l : X →+ ℤ) {R : Type u}
    [CommRing R] [Algebra k R] {g : Points k H R} {p : Points k H (Polynomial R)}
    (hp : pointsMap k H ((Polynomial.toLaurentAlg (R := R)).restrictScalars k) p = orbit T l g) :
    ∃ m : Points k (H ⧸ attractorIdeal T l) R, subgroupPoints _ m = g ∧
      subgroupPoints _ (contract T l 0 m) =
        pointsMap k H ((Polynomial.aeval (0 : R)).restrictScalars k) p := by
  have h (a : H) : Polynomial.toLaurent (pointHom p a) = pointHom (orbit T l g) a :=
    congrArg (pointHom · a) hp
  have hg := (forall_attractorIdeal_iff T l g).2 fun a => ⟨_, h a⟩
  obtain ⟨m, rfl⟩ := exists_subgroupPoints_eq _ hg
  refine ⟨m, rfl, Units.ext (WithConv.ext (AlgHom.toLinearMap_injective
    (linearMap_ext_grading T fun x a ha => ?_)))⟩
  rcases lt_or_ge (l x) 0 with hx | hx
  · have h0 : pointHom p a = 0 := Polynomial.toLaurent_injective (by
      rw [h, pointHom_orbit_of_mem T l _ ha, hg a (Ideal.subset_span ⟨x, hx, ha⟩), map_zero,
        zero_mul, map_zero])
    change pointHom (contract T l 0 m) (Ideal.Quotient.mk _ a) = Polynomial.aeval 0 (pointHom p a)
    rw [mk_eq_zero_of_neg T l ha hx, h0, map_zero, map_zero]
  · have h0 : pointHom p a = Polynomial.monomial (l x).toNat (pointHom (subgroupPoints _ m) a) :=
      Polynomial.toLaurent_injective (by
        rw [h, pointHom_orbit_of_mem T l _ ha, Polynomial.toLaurent_C_mul_T,
          Int.toNat_of_nonneg hx])
    change pointHom (contract T l 0 m) (Ideal.Quotient.mk _ a) = Polynomial.aeval 0 (pointHom p a)
    rw [pointHom_contract_of_mem T l _ _ ha hx, h0, Polynomial.aeval_monomial, mul_comm]
    rfl

end SatakeTheory.Parabolic

namespace HopfAlgebra.CellDatum

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι : Type*} {X : Type u}
  {Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y}

/-- Products of a torus point and of root points on which `l` is positive lie in the attractor of
`l`, and the contraction leaves the torus point. -/
theorem exists_attractor_eq_mul_tor {l : X →+ ℤ} {I : Set ι} (hI : ∀ i ∈ I, 0 < l (D.P.root i))
    {R : Type u} [CommRing R] [Algebra k R] {u : Points k H R} (hu : u ∈ D.rootSubgroup I)
    (t : Multiplicative X →* R) :
    ∃ m : Points k (H ⧸ attractorIdeal (innerAction D.torus) l) R,
      subgroupPoints _ m = u * D.tor t ∧
        subgroupPoints _ (contract (innerAction D.torus) l 0 m) = D.tor t := by
  let φ : Polynomial R →ₐ[k] LaurentPolynomial R :=
    (Polynomial.toLaurentAlg (R := R)).restrictScalars k
  let ε : Polynomial R →ₐ[k] R := (Polynomial.aeval (0 : R)).restrictScalars k
  have key : D.rootSubgroup I ≤ ((pointsMap k H ε).ker.map (pointsMap k H φ)).comap
      (orbitHom (innerAction D.torus) l) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, hi, r, rfl⟩
    refine ⟨D.x i (Polynomial.X ^ (l (D.P.root i)).toNat * Polynomial.C r), ?_, ?_⟩
    · change pointsMap k H ε _ = 1
      rw [D.map_x, ← D.x_zero (R := R) i]
      have := hI i hi
      simp [ε, zero_pow (M₀ := R) (n := (l (D.P.root i)).toNat) (by omega)]
    · change pointsMap k H φ _ = D.tor _ * pointsMap k H _ _ * (D.tor _)⁻¹
      rw [D.map_x, D.map_x, D.tor_x]
      refine congrArg (D.x i) ?_
      change Polynomial.toLaurent _ = LaurentPolynomial.T (l (D.P.root i)) * LaurentPolynomial.C r
      rw [map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_C,
        Int.toNat_of_nonneg (hI i hi).le]
  obtain ⟨p, hp, hp'⟩ := key hu
  obtain ⟨m, hm, hm'⟩ := exists_subgroupPoints_eq_of_orbit (innerAction D.torus) l
    (g := u * D.tor t) (p := p * D.tor ((Algebra.ofId R (Polynomial R) : R →* _).comp t)) (by
      change _ = orbitHom (innerAction D.torus) l _
      rw [map_mul, map_mul, hp', D.map_tor]
      refine congrArg _ ?_
      change _ = D.tor _ * pointsMap k H _ _ * (D.tor _)⁻¹
      rw [D.map_tor, D.tor_comm, mul_inv_cancel_right]
      exact congrArg D.tor (MonoidHom.ext fun _ => Polynomial.toLaurent_C _))
  refine ⟨m, hm, hm'.trans ?_⟩
  rw [map_mul, show pointsMap k H _ p = 1 from hp, one_mul, D.map_tor]
  exact congrArg D.tor (MonoidHom.ext fun _ => (Polynomial.aeval (0 : R)).commutes _)

variable {F : Type u} [Field F] [Algebra k F] [Fintype ι] {b : D.P.Base}

/-- **The points of a Borel form** lie in the attractor, and the contraction leaves the torus. -/
theorem BorelForm.exists_point_eq_subgroupPoints (β : D.BorelForm F b) (x : Place k F) :
    ∃ m : Points k (H ⧸ attractorIdeal (innerAction D.torus) (D.level b)) F,
      subgroupPoints _ m = β.point x ∧
        subgroupPoints _ (contract (innerAction D.torus) (D.level b) 0 m) = D.tor (β.torus x) :=
  exists_attractor_eq_mul_tor (fun i hi => by rw [D.level_root]; exact mul_pos two_pos hi)
    (β.unipotent_mem x) _

end HopfAlgebra.CellDatum
