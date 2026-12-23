import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Subgroup
import Canon.Lemmas.Hopf.GeometricPoints

/-!
# Attractors of a one-parameter group of automorphisms

Let a torus with character group `X` act on an affine group `G = Spec H` by automorphisms, and let
`l : X → ℤ` be a cocharacter.  The points `g` of `G` for which the orbit `t ↦ l(t) • g` extends to
`t = 0` form a closed subgroup, the attractor, cut out by the functions of negative degree; the
fixed points of `l` form a closed subgroup as well.  For the conjugation action of a torus of a
reductive group these are the parabolic subgroup of `l` and its Levi subgroup.

## Main results

* `SatakeTheory.Parabolic.attractorIdeal`, `SatakeTheory.Parabolic.fixedIdeal`: the two ideals.
* `SatakeTheory.Parabolic.forall_attractorIdeal_iff`: the points of the attractor.
* `SatakeTheory.Parabolic.forall_fixedIdeal_iff`: the fixed points.
* `SatakeTheory.Parabolic.isHopfIdeal_attractorIdeal`, `SatakeTheory.Parabolic.isHopfIdeal_fixedIdeal`.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra WithConv
open scoped TensorProduct

namespace SatakeTheory.Parabolic

section HopfIdeal

variable {k : Type*} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- The inverse of a point is its composite with the antipode. -/
theorem pointHom_inv {R : Type*} [CommRing R] [Algebra k R] (g : Points k A R) (a : A) :
    pointHom g⁻¹ a = pointHom g (antipode k a) := by
  conv_lhs => rw [← HopfPoint.ofAlgHom_ofConv g]
  rfl

/-- An ideal is a Hopf ideal if the points that vanish on it form a subgroup, in every algebra. -/
theorem isHopfIdeal_of_points (I : Ideal A)
    (hone : ∀ a ∈ I, Coalgebra.counit (R := k) a = 0)
    (hmul : ∀ (R : Type u) [CommRing R] [Algebra k R] (g g' : Points k A R),
      (∀ a ∈ I, pointHom g a = 0) → (∀ a ∈ I, pointHom g' a = 0) →
        ∀ a ∈ I, pointHom (g * g') a = 0)
    (hinv : ∀ (R : Type u) [CommRing R] [Algebra k R] (g : Points k A R),
      (∀ a ∈ I, pointHom g a = 0) → ∀ a ∈ I, pointHom g⁻¹ a = 0) : I.IsHopfIdeal k := by
  refine { counit_eq_zero := hone, map_mkQ_comul_eq_zero := ?_, antipode_mem := ?_ }
  · intro a ha
    let L : A →ₐ[k] (A ⧸ I) ⊗[k] (A ⧸ I) :=
      Algebra.TensorProduct.includeLeft.comp (Ideal.Quotient.mkₐ k I)
    let R : A →ₐ[k] (A ⧸ I) ⊗[k] (A ⧸ I) :=
      Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ k I)
    have h := hmul _ (Points.ofAlgHom k A L) (Points.ofAlgHom k A R)
      (fun b hb => by
        change L b = 0
        simp [L, Ideal.Quotient.eq_zero_iff_mem.2 hb])
      (fun b hb => by
        change R b = 0
        simp [R, Ideal.Quotient.eq_zero_iff_mem.2 hb]) a ha
    rw [pointHom_mul] at h
    refine Eq.trans ?_ h
    generalize Coalgebra.comul (R := k) a = z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]; rfl
    | tmul b c =>
      change _ = L b * R c
      simp only [L, R, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul]
      rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]; rfl
  · intro a ha
    have h := hinv (A ⧸ I) (Points.ofAlgHom k A (Ideal.Quotient.mkₐ k I))
      (fun b hb => Ideal.Quotient.eq_zero_iff_mem.2 hb) a ha
    rw [pointHom_inv] at h
    exact Ideal.Quotient.eq_zero_iff_mem.1 h

/-- The points with values in a subalgebra are closed under products. -/
theorem pointHom_mul_mem {R : Type*} [CommRing R] [Algebra k R] (S : Subalgebra k R)
    {g g' : Points k A R} (hg : ∀ a, pointHom g a ∈ S) (hg' : ∀ a, pointHom g' a ∈ S) (a : A) :
    pointHom (g * g') a ∈ S := by
  rw [pointHom_mul]
  induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact S.zero_mem
  | tmul b c => exact S.mul_mem (hg b) (hg' c)
  | add x y hx hy => rw [map_add]; exact S.add_mem hx hy

end HopfIdeal

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  (T : CharacterAction k H X) (l : X →+ ℤ)

/-- The ideal of the attractor of `l`: it is spanned by the functions of negative degree. -/
def attractorIdeal : Ideal H :=
  Ideal.span {a | ∃ x, l x < 0 ∧ a ∈ T.grading x}

/-- The ideal of the fixed points of `l`: it is spanned by the functions of non-zero degree. -/
def fixedIdeal : Ideal H :=
  Ideal.span {a | ∃ x, l x ≠ 0 ∧ a ∈ T.grading x}

/-- Fixed points lie in the attractor. -/
theorem attractorIdeal_le_fixedIdeal : attractorIdeal T l ≤ fixedIdeal T l :=
  Ideal.span_mono fun _ ⟨x, hx, ha⟩ => ⟨x, hx.ne, ha⟩

/-- The universal point of the one-parameter group `l`: the character `x` has the value
`t ^ l x`. -/
def cocharacterPoint (R : Type*) [CommRing R] : Multiplicative X →* LaurentPolynomial R where
  toFun x := LaurentPolynomial.T (l x.toAdd)
  map_one' := by simp
  map_mul' x y := by rw [toAdd_mul, map_add, LaurentPolynomial.T_add]

variable {R : Type u} [CommRing R] [Algebra k R]

/-- The orbit of a point under the one-parameter group `l`. -/
def orbit (g : Points k H R) : Points k H (LaurentPolynomial R) :=
  T.act (cocharacterPoint l R)
    (pointsMap k H (IsScalarTower.toAlgHom k R (LaurentPolynomial R)) g)

/-- The orbit of a point on a function, by the homogeneous components of the function. -/
theorem pointHom_orbit (g : Points k H R) (a : H) :
    pointHom (orbit T l g) a = (T.coaction a).coeff.sum
      fun x b => LaurentPolynomial.C (pointHom g b) * LaurentPolynomial.T (l x) :=
  T.pointHom_act_apply _ _ a

/-- The orbit of a point on a homogeneous function. -/
theorem pointHom_orbit_of_mem (g : Points k H R) {x : X} {a : H} (ha : a ∈ T.grading x) :
    pointHom (orbit T l g) a = LaurentPolynomial.C (pointHom g a) * LaurentPolynomial.T (l x) := by
  rw [pointHom_orbit, T.mem_grading.1 ha, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)]

/-- A point lies in the attractor exactly when its orbit extends to `t = 0`. -/
theorem forall_attractorIdeal_iff (g : Points k H R) :
    (∀ a ∈ attractorIdeal T l, pointHom g a = 0) ↔
      ∀ a, ∃ p : Polynomial R, Polynomial.toLaurent p = pointHom (orbit T l g) a := by
  refine ⟨fun h a => ?_, fun h a ha => ?_⟩
  · refine ⟨(T.coaction a).coeff.sum fun x b => Polynomial.monomial (l x).toNat (pointHom g b), ?_⟩
    rw [pointHom_orbit, Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases lt_or_ge (l x) 0 with hx | hx
    · rw [h _ (Ideal.subset_span ⟨x, hx, T.coeff_coaction_mem a x⟩)]
      simp
    · rw [Polynomial.toLaurent_C_mul_T, Int.toNat_of_nonneg hx]
  · induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨x, hx, ha⟩ := ha
      obtain ⟨p, hp⟩ := h a
      rw [pointHom_orbit_of_mem T l g ha, ← LaurentPolynomial.single_eq_C_mul_T] at hp
      have := congr(AddMonoidAlgebra.coeff $hp (l x))
      simp only [Polynomial.toLaurent_apply, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same] at this
      rw [AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_of_notMem_range] at this
      · exact this.symm
      · rintro ⟨m, hm⟩
        omega
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_eq_mul, map_mul, ha, mul_zero]

/-- A point lies in the fixed subgroup exactly when its orbit is constant. -/
theorem forall_fixedIdeal_iff (g : Points k H R) :
    (∀ a ∈ fixedIdeal T l, pointHom g a = 0) ↔
      ∀ a, pointHom (orbit T l g) a = LaurentPolynomial.C (pointHom g a) := by
  refine ⟨fun h a => ?_, fun h a ha => ?_⟩
  · rw [pointHom_orbit]
    conv_rhs => rw [← T.sum_coaction a]
    rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : l x = 0
    · rw [hx, LaurentPolynomial.T_zero, mul_one]
    · rw [h _ (Ideal.subset_span ⟨x, hx, T.coeff_coaction_mem a x⟩), map_zero, zero_mul]
  · induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨x, hx, ha⟩ := ha
      have hp := h a
      rw [pointHom_orbit_of_mem T l g ha, ← LaurentPolynomial.single_eq_C_mul_T] at hp
      have := congr(AddMonoidAlgebra.coeff $hp (l x))
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this
      rw [this]
      change (AddMonoidAlgebra.single (0 : ℤ) (pointHom g a)).coeff (l x) = 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hx]
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_eq_mul, map_mul, ha, mul_zero]

/-- The orbits, as a homomorphism of groups of points. -/
def orbitHom : Points k H R →* Points k H (LaurentPolynomial R) :=
  MonoidHom.mk' (orbit T l) fun g g' => by rw [orbit, map_mul, T.act_mul]; rfl

/-- The attractor is a closed subgroup. -/
instance isHopfIdeal_attractorIdeal : (attractorIdeal T l).IsHopfIdeal k := by
  have key : ∀ (S : Type u) [CommRing S] [Algebra k S] (g : Points k H S),
      (∀ a ∈ attractorIdeal T l, pointHom g a = 0) ↔ ∀ a, pointHom (orbitHom T l g) a ∈
        ((Polynomial.toLaurentAlg (R := S)).restrictScalars k).range :=
    fun S _ _ g => forall_attractorIdeal_iff T l g
  refine isHopfIdeal_of_points _ (fun a ha => ?_) (fun S _ _ g g' hg hg' => ?_)
    fun S _ _ g hg => ?_
  · have h := (key H 1).2 (fun b => by
      rw [map_one, pointHom_one]
      exact algebraMap_mem _ _) a ha
    rw [pointHom_one] at h
    have : Nontrivial H := (Bialgebra.counitAlgHom k H).toRingHom.domain_nontrivial
    exact (map_eq_zero_iff _ (algebraMap k H).injective).1 h
  · rw [key] at hg hg' ⊢
    rw [map_mul]
    exact pointHom_mul_mem _ hg hg'
  · rw [key] at hg ⊢
    intro a
    rw [map_inv, pointHom_inv]
    exact hg _

/-- The fixed points form a closed subgroup. -/
instance isHopfIdeal_fixedIdeal : (fixedIdeal T l).IsHopfIdeal k := by
  have key : ∀ (S : Type u) [CommRing S] [Algebra k S] (g : Points k H S),
      (∀ a ∈ fixedIdeal T l, pointHom g a = 0) ↔ orbitHom T l g =
        pointsMap k H (IsScalarTower.toAlgHom k S (LaurentPolynomial S)) g :=
    fun S _ _ g => (forall_fixedIdeal_iff T l g).trans
      ⟨fun h => Units.ext (WithConv.ext (AlgHom.ext h)), fun h a => congrArg (pointHom · a) h⟩
  refine isHopfIdeal_of_points _ (fun a ha => ?_) (fun S _ _ g g' hg hg' => ?_)
    fun S _ _ g hg => ?_
  · have h := (key H 1).2 (by rw [map_one, map_one]) a ha
    rw [pointHom_one] at h
    have : Nontrivial H := (Bialgebra.counitAlgHom k H).toRingHom.domain_nontrivial
    exact (map_eq_zero_iff _ (algebraMap k H).injective).1 h
  · rw [key] at hg hg' ⊢
    rw [map_mul, map_mul, hg, hg']
  · rw [key] at hg ⊢
    rw [map_inv, map_inv, hg]

end SatakeTheory.Parabolic
