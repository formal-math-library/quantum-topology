import Canon.LanglandsStatement.SatakeTorus.DModules
import Canon.Lemmas.StatementNotions.SatakeTorus.CocharacterPoints
import Canon.Lemmas.StatementNotions.SatakeTorus.CrystalDescent
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph

/-!
# The degree of a de Rham point of the affine Grassmannian of a torus

A point with values in the reduced quotient of an algebra `R` is given by a locally constant map
from `Spec R` to the rational points.  Where it has one value it is cut out by an idempotent of
`R`; these idempotents are orthogonal, add up to one and are natural in `R`.

## Main definitions

* `StatementNotions.SatakeTorus.constPoint`: the point with one value.
* `StatementNotions.SatakeTorus.degree`: the map of a point.
* `StatementNotions.SatakeTorus.degreeIdempotent`: the idempotent of a value.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement

namespace StatementNotions.SatakeTorus

variable (k : Type u) [Field k] (M : Type u) [AddCommGroup M]

/-- The points of the affine Grassmannian of the torus with values in the reduced quotient. -/
abbrev DRPoint (R : CommAlgCat.{u} k) := (loopQuotient k (AddMonoidAlgebra k M)).obj (Red R)

variable {k M}

/-- The map of de Rham points of a map of algebras. -/
abbrev pullPoint {R S : CommAlgCat.{u} k} (f : R ⟶ S) (z : DRPoint k M R) : DRPoint k M S :=
  (loopQuotient k (AddMonoidAlgebra k M)).map (redMap f) z

variable (R : CommAlgCat.{u} k)

instance isReduced_red : _root_.IsReduced (Red R) :=
  (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)

/-- The coset of a rational point over the reduced quotient of an algebra. -/
def constCoset (y : TorusGrassmannianPoints k M) : AffineGrassmannian k (AddMonoidAlgebra k M)
    ((CommAlgCat.nilradicalReduction k).obj R) :=
  (loopCosetFunctor k (AddMonoidAlgebra k M)).map (CommAlgCat.ofHom (Algebra.ofId k (Red R)))
    (Additive.toMul y)

/-- The de Rham point with one value. -/
def constPoint (y : TorusGrassmannianPoints k M) : DRPoint k M R :=
  cosetPoint (constCoset R y)

variable {R}

/-- The classes of cosets are the points. -/
theorem cosetPoint_bijective :
    Function.Bijective
      (cosetPoint :
        AffineGrassmannian k (AddMonoidAlgebra k M) ((CommAlgCat.nilradicalReduction k).obj R) →
          DRPoint k M R) :=
  bijective_torusCosetPoint k M (Red R)

/-- The class of a coset after a change of algebra. -/
theorem pullPoint_cosetPoint {S : CommAlgCat.{u} k} (f : R ⟶ S)
    (c : AffineGrassmannian k (AddMonoidAlgebra k M) ((CommAlgCat.nilradicalReduction k).obj R)) :
    pullPoint f (cosetPoint c) =
      cosetPoint ((loopCosetFunctor k (AddMonoidAlgebra k M)).map (redMap f) c) :=
  torusCosetPoint_map k M (redMap f) c

variable (R) in
/-- The spectrum of the reduced quotient is that of the algebra. -/
def specHomeo : PrimeSpectrum (Red R) ≃ₜ PrimeSpectrum R :=
  (PrimeSpectrum.isHomeomorph_comap (Ideal.Quotient.mk (nilradical R))
    (fun x => ⟨1, one_pos, by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨r, (pow_one _).symm⟩⟩) (by rw [Ideal.mk_ker])).homeomorph

theorem specHomeo_apply (q : PrimeSpectrum (Red R)) :
    specHomeo R q = PrimeSpectrum.comap (Ideal.Quotient.mk (nilradical R)) q :=
  rfl

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The rational points in which a de Rham point lies at the primes of its algebra. -/
def degree (z : DRPoint k M R) : LocallyConstant (PrimeSpectrum R) (TorusGrassmannianPoints k M) :=
  ((torusQuotientEquiv k M (Red R) z).comap
    ⟨(specHomeo R).symm, (specHomeo R).symm.continuous⟩).map (cocharacterEquiv k M)

theorem degree_specHomeo (z : DRPoint k M R) (q : PrimeSpectrum (Red R)) :
    degree z (specHomeo R q) = cocharacterEquiv k M (torusQuotientEquiv k M (Red R) z q) :=
  congrArg (fun q' => cocharacterEquiv k M (torusQuotientEquiv k M (Red R) z q'))
    ((specHomeo R).symm_apply_apply q)

/-- A point is determined by its degree. -/
theorem degree_injective : Function.Injective (degree : DRPoint k M R → _) := fun z z' h =>
  (torusQuotientEquiv k M (Red R)).injective <| LocallyConstant.ext fun q =>
    (cocharacterEquiv k M).injective <| by rw [← degree_specHomeo, ← degree_specHomeo, h]

/-- The degree commutes with changes of algebra. -/
theorem degree_pullPoint {S : CommAlgCat.{u} k} (f : R ⟶ S) (z : DRPoint k M R)
    (p : PrimeSpectrum S) :
    degree (pullPoint f z) p = degree z (PrimeSpectrum.comap f.hom.toRingHom p) := by
  obtain ⟨q, rfl⟩ := (specHomeo S).surjective p
  have h : PrimeSpectrum.comap f.hom.toRingHom (specHomeo S q) =
      specHomeo R (PrimeSpectrum.comap (redMap f).hom.toRingHom q) :=
    PrimeSpectrum.ext (Ideal.ext fun x => Iff.rfl)
  rw [h, degree_specHomeo, degree_specHomeo]
  exact congrArg (cocharacterEquiv k M)
    (LocallyConstant.congr_fun (torusQuotientEquiv_map k M (redMap f) z) q)

/-- The degree of a point with one value. -/
theorem degree_constPoint (y : TorusGrassmannianPoints k M) (p : PrimeSpectrum R) :
    degree (constPoint R y) p = y := by
  obtain ⟨lam, rfl⟩ := (cocharacterEquiv k M).surjective y
  obtain ⟨q, rfl⟩ := (specHomeo R).surjective p
  rw [degree_specHomeo]
  exact congrArg (cocharacterEquiv k M)
    (LocallyConstant.congr_fun (torusQuotientEquiv_tPow k (Red R) lam) q)

/-- A point whose degree has one value is the point with that value. -/
theorem eq_constPoint {z : DRPoint k M R} {y : TorusGrassmannianPoints k M}
    (h : ∀ p, degree z p = y) : z = constPoint R y :=
  degree_injective (LocallyConstant.ext fun p => (h p).trans (degree_constPoint y p).symm)

/-- Points with one value are carried to each other. -/
theorem pullPoint_constPoint {S : CommAlgCat.{u} k} (f : R ⟶ S) (y : TorusGrassmannianPoints k M) :
    pullPoint f (constPoint R y) = constPoint S y :=
  eq_constPoint fun p => (degree_pullPoint f _ p).trans (degree_constPoint y _)

/-- Over the field the points with one value are distinct. -/
theorem constPoint_injective [Nontrivial R] :
    Function.Injective (constPoint R : TorusGrassmannianPoints k M → DRPoint k M R) := fun y y' h => by
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  rw [← degree_constPoint (R := R) y p, h, degree_constPoint]

/-- The degree of a translate is the sum of the degrees. -/
theorem degree_smul
    (g : LoopGroup k (AddMonoidAlgebra k M) ((CommAlgCat.nilradicalReduction k).obj R))
    (c : AffineGrassmannian k (AddMonoidAlgebra k M) ((CommAlgCat.nilradicalReduction k).obj R))
      (p : PrimeSpectrum R) :
    degree (cosetPoint (g • c)) p =
      degree (cosetPoint (AffineGrassmannian.ofLoop k _ _ g)) p + degree (cosetPoint c) p := by
  obtain ⟨q, rfl⟩ := (specHomeo R).surjective p
  induction c using QuotientGroup.induction_on with
  | H h =>
    rw [degree_specHomeo, degree_specHomeo, degree_specHomeo, ← map_add]
    refine congrArg (cocharacterEquiv k M) ?_
    have e : ∀ x : LoopGroup k (AddMonoidAlgebra k M) (Red R),
        torusQuotientEquiv k M (Red R) (cosetPoint (AffineGrassmannian.ofLoop k _ _ x)) q =
          torusCosetEquiv k M (Red R) (AffineGrassmannian.ofLoop k _ _ x) q := fun x =>
      LocallyConstant.congr_fun (torusQuotientEquiv_point k M (Red R) x) q
    change torusQuotientEquiv k M (Red R) (cosetPoint (AffineGrassmannian.ofLoop k _ _ (g * h))) q = _
    rw [e, torusCosetEquiv_mul]
    exact congrArg₂ (· + ·) (e g).symm (e h).symm

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The coset of a loop times an arc is that of the loop. -/
theorem ofLoop_mul_toLoopGroup {S : CommAlgCat.{u} k} (g : LoopGroup k (AddMonoidAlgebra k M) S)
    (h : ArcGroup k (AddMonoidAlgebra k M) S) :
    AffineGrassmannian.ofLoop k (AddMonoidAlgebra k M) S (g * ArcGroup.toLoopGroup k _ S h) =
      AffineGrassmannian.ofLoop k (AddMonoidAlgebra k M) S g :=
  QuotientGroup.mk_mul_of_mem g ⟨h, rfl⟩

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The arcs fix every coset. -/
theorem arc_smul_coset {S : CommAlgCat.{u} k} (h : ArcGroup k (AddMonoidAlgebra k M) S)
    (c : AffineGrassmannian k (AddMonoidAlgebra k M) S) :
    ArcGroup.toLoopGroup k (AddMonoidAlgebra k M) S h • c = c := by
  induction c using QuotientGroup.induction_on with
  | H g =>
    change AffineGrassmannian.ofLoop k _ _ (ArcGroup.toLoopGroup k _ _ h * g) = _
    rw [mul_comm]
    exact ofLoop_mul_toLoopGroup g h

/-! ### The idempotents of the degree -/

/-- The idempotent cutting out the primes at which a point has a given value. -/
def degreeIdempotent (z : DRPoint k M R) (y : TorusGrassmannianPoints k M) : R :=
  (PrimeSpectrum.isIdempotentElemEquivClopens.symm
    (⟨{p | degree z p = y}, (degree z).isLocallyConstant.isClopen_fiber y⟩ :
      TopologicalSpace.Clopens (PrimeSpectrum R))).1

theorem isIdempotentElem_degreeIdempotent (z : DRPoint k M R) (y : TorusGrassmannianPoints k M) :
    IsIdempotentElem (degreeIdempotent z y) :=
  (PrimeSpectrum.isIdempotentElemEquivClopens.symm _).2

/-- The primes of the idempotent of a value are those where the point has that value. -/
theorem degreeIdempotent_notMem_iff (z : DRPoint k M R) (y : TorusGrassmannianPoints k M)
    (p : PrimeSpectrum R) : degreeIdempotent z y ∉ p.asIdeal ↔ degree z p = y := by
  have h := PrimeSpectrum.basicOpen_isIdempotentElemEquivClopens_symm
    (⟨{p | degree z p = y}, (degree z).isLocallyConstant.isClopen_fiber y⟩ :
      TopologicalSpace.Clopens (PrimeSpectrum R))
  exact SetLike.ext_iff.1 h p

/-- Idempotents with the same primes are equal. -/
theorem idempotent_ext {A : Type*} [CommRing A] {e e' : A} (he : IsIdempotentElem e)
    (he' : IsIdempotentElem e') (h : ∀ p : PrimeSpectrum A, e ∉ p.asIdeal ↔ e' ∉ p.asIdeal) :
    e = e' :=
  PrimeSpectrum.basicOpen_injOn_isIdempotentElem he he' (TopologicalSpace.Opens.ext (Set.ext h))

/-- The idempotents are natural. -/
theorem map_degreeIdempotent {S : CommAlgCat.{u} k} (f : R ⟶ S) (z : DRPoint k M R)
    (y : TorusGrassmannianPoints k M) :
    f.hom (degreeIdempotent z y) = degreeIdempotent (pullPoint f z) y :=
  idempotent_ext ((isIdempotentElem_degreeIdempotent z y).map f.hom)
    (isIdempotentElem_degreeIdempotent _ y) fun p => by
      rw [degreeIdempotent_notMem_iff, degree_pullPoint, ← degreeIdempotent_notMem_iff]
      exact Iff.rfl

/-- The idempotents of two values are orthogonal. -/
theorem degreeIdempotent_mul_of_ne (z : DRPoint k M R) {y y' : TorusGrassmannianPoints k M}
    (h : y ≠ y') : degreeIdempotent z y * degreeIdempotent z y' = 0 :=
  idempotent_ext ((isIdempotentElem_degreeIdempotent z y).mul (isIdempotentElem_degreeIdempotent z y'))
    IsIdempotentElem.zero fun p => by
      refine iff_of_false (fun hp => h ?_) fun hp => hp (zero_mem _)
      rw [← (degreeIdempotent_notMem_iff z y p).1 fun hh => hp (Ideal.mul_mem_right _ _ hh),
        (degreeIdempotent_notMem_iff z y' p).1 fun hh => hp (Ideal.mul_mem_left _ _ hh)]

/-- The idempotent of the only value is one. -/
theorem degreeIdempotent_constPoint (y : TorusGrassmannianPoints k M) :
    degreeIdempotent (constPoint R y) y = 1 :=
  idempotent_ext (isIdempotentElem_degreeIdempotent _ y) IsIdempotentElem.one fun p => by
    rw [degreeIdempotent_notMem_iff, degree_constPoint]
    exact iff_of_true rfl fun hp => p.2.ne_top ((Ideal.eq_top_iff_one _).2 hp)

open scoped Classical in
/-- The values that a point takes. -/
def degreeValues (z : DRPoint k M R) : Finset (TorusGrassmannianPoints k M) :=
  (degree z).range_finite.toFinset

theorem degree_mem_degreeValues (z : DRPoint k M R) (p : PrimeSpectrum R) :
    degree z p ∈ degreeValues z := by
  simp [degreeValues]

/-- The idempotents of the values add up to one. -/
theorem sum_degreeIdempotent (z : DRPoint k M R) :
    ∑ y ∈ degreeValues z, degreeIdempotent z y = 1 := by
  classical
  set e := ∑ y ∈ degreeValues z, degreeIdempotent z y
  have he : IsIdempotentElem e := by
    change e * e = e
    simp only [e, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem y hy
      fun y' _ hne => degreeIdempotent_mul_of_ne z (Ne.symm hne)]
    exact isIdempotentElem_degreeIdempotent z y
  refine idempotent_ext he IsIdempotentElem.one fun p => ?_
  refine iff_of_true (fun hp => ?_) fun hp => p.2.ne_top ((Ideal.eq_top_iff_one _).2 hp)
  refine (degreeIdempotent_notMem_iff z _ p).2 rfl ?_
  have hsum : ∑ y ∈ (degreeValues z).erase (degree z p), degreeIdempotent z y ∈ p.asIdeal :=
    Ideal.sum_mem _ fun y hy => not_not.1 fun hn =>
      (Finset.mem_erase.1 hy).1 ((degreeIdempotent_notMem_iff z y p).1 hn).symm
  have h' := Finset.add_sum_erase (degreeValues z) (degreeIdempotent z)
    (degree_mem_degreeValues z p)
  rwa [show e = _ from h'.symm, Ideal.add_mem_iff_left _ hsum] at hp

/-- A value that is not taken has idempotent zero. -/
theorem degreeIdempotent_eq_zero (z : DRPoint k M R) {y : TorusGrassmannianPoints k M}
    (hy : ∀ p, degree z p ≠ y) : degreeIdempotent z y = 0 :=
  idempotent_ext (isIdempotentElem_degreeIdempotent z y) IsIdempotentElem.zero fun p =>
    iff_of_false (fun h => hy p ((degreeIdempotent_notMem_iff z y p).1 h)) fun h => h (zero_mem _)

end StatementNotions.SatakeTorus

end
