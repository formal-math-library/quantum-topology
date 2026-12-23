/-
Quotients of a monoid algebra by a submodule of relators that is stable under translation.
-/
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# The algebra structure on a free module modulo translation-stable relators

Let `Q` be a monoid (in the applications: isotopy classes of links or tangles in a thickened
surface, with stacking as product), `R` a commutative ring and `N` a submodule of the free module
`Q →₀ R` (the span of the skein relators).  If `N` is stable under left and right translation by
every element of `Q`, then the convolution product descends to the quotient module
`(Q →₀ R) ⧸ N` and makes it an `R`-algebra.

Nothing here is an instance: the quotient is a Mathlib type, so the ring and algebra structures
are provided as definitions, to be installed on a named type by its owner.

## Main definitions

* `Skein.RelatorAlgebra.mul`: the bilinear product on the quotient.
* `Skein.RelatorAlgebra.ring`, `Skein.RelatorAlgebra.algebra`: the ring and algebra structures.
-/

open MonoidAlgebra

namespace Skein.RelatorAlgebra

variable {R : Type*} [CommRing R] {Q : Type*} [Monoid Q]

/-- Multiplying on the left by the monomial of `q` translates the coefficients on the left. -/
lemma coeff_single_one_mul_eq (q : Q) (x : MonoidAlgebra R Q) :
    (MonoidAlgebra.single q (1 : R) * x).coeff = Finsupp.mapDomain (q * ·) x.coeff := by
  induction x using MonoidAlgebra.induction_on with
  | of m => simp [MonoidAlgebra.of, single_mul_single, Finsupp.mapDomain_single]
  | add x y hx hy => simp [mul_add, hx, hy, Finsupp.mapDomain_add]
  | smul r x hx => rw [mul_smul_comm, coeff_smul, hx, coeff_smul, Finsupp.mapDomain_smul]

/-- Multiplying on the right by the monomial of `q` translates the coefficients on the right. -/
lemma coeff_mul_single_one_eq (q : Q) (x : MonoidAlgebra R Q) :
    (x * MonoidAlgebra.single q (1 : R)).coeff = Finsupp.mapDomain (· * q) x.coeff := by
  induction x using MonoidAlgebra.induction_on with
  | of m => simp [MonoidAlgebra.of, single_mul_single, Finsupp.mapDomain_single]
  | add x y hx hy => simp [add_mul, hx, hy, Finsupp.mapDomain_add]
  | smul r x hx => rw [smul_mul_assoc, coeff_smul, hx, coeff_smul, Finsupp.mapDomain_smul]

variable (N : Submodule R (Q →₀ R))

/-- A submodule stable under left translations is stable under left multiplication by every
element of the monoid algebra. -/
lemma coeff_mul_mem_of_left
    (hl : ∀ (q : Q) (x : Q →₀ R), x ∈ N → Finsupp.mapDomain (q * ·) x ∈ N)
    (a x : MonoidAlgebra R Q) (hx : x.coeff ∈ N) : (a * x).coeff ∈ N := by
  induction a using MonoidAlgebra.induction_on with
  | of m =>
    have := hl m x.coeff hx
    rwa [← coeff_single_one_mul_eq] at this
  | add a b ha hb => simpa [add_mul] using N.add_mem ha hb
  | smul r a ha => simpa [smul_mul_assoc] using N.smul_mem r ha

/-- A submodule stable under right translations is stable under right multiplication by every
element of the monoid algebra. -/
lemma coeff_mul_mem_of_right
    (hr : ∀ (q : Q) (x : Q →₀ R), x ∈ N → Finsupp.mapDomain (· * q) x ∈ N)
    (a x : MonoidAlgebra R Q) (hx : x.coeff ∈ N) : (x * a).coeff ∈ N := by
  induction a using MonoidAlgebra.induction_on with
  | of m =>
    have := hr m x.coeff hx
    rwa [← coeff_mul_single_one_eq] at this
  | add a b ha hb => simpa [mul_add] using N.add_mem ha hb
  | smul r a ha => simpa [mul_smul_comm] using N.smul_mem r ha

/-- The convolution product of two coefficient functions, read in the quotient by `N`. -/
noncomputable def mulAux : (Q →₀ R) →ₗ[R] (Q →₀ R) →ₗ[R] (Q →₀ R) ⧸ N :=
  ((LinearMap.mul R (MonoidAlgebra R Q)).compl₁₂ (coeffLinearEquiv R).symm.toLinearMap
    (coeffLinearEquiv R).symm.toLinearMap).compr₂ (N.mkQ ∘ₗ (coeffLinearEquiv R).toLinearMap)

lemma mulAux_apply (x y : Q →₀ R) :
    mulAux N x y = Submodule.Quotient.mk
      ((MonoidAlgebra.ofCoeff x * MonoidAlgebra.ofCoeff y : MonoidAlgebra R Q).coeff) := rfl

variable (hl : ∀ (q : Q) (x : Q →₀ R), x ∈ N → Finsupp.mapDomain (q * ·) x ∈ N)
  (hr : ∀ (q : Q) (x : Q →₀ R), x ∈ N → Finsupp.mapDomain (· * q) x ∈ N)

/-- The product on the quotient `(Q →₀ R) ⧸ N` induced by the convolution product, for a
submodule `N` stable under left and right translations. -/
noncomputable def mul : ((Q →₀ R) ⧸ N) →ₗ[R] ((Q →₀ R) ⧸ N) →ₗ[R] (Q →₀ R) ⧸ N :=
  (mulAux N).liftQ₂ N N
    (fun x hx => by
      rw [LinearMap.mem_ker]
      refine LinearMap.ext fun y => ?_
      rw [mulAux_apply, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
      exact coeff_mul_mem_of_right N hr _ _ hx)
    (fun y hy => by
      rw [LinearMap.mem_ker]
      refine LinearMap.ext fun x => ?_
      rw [LinearMap.flip_apply, mulAux_apply, LinearMap.zero_apply,
        Submodule.Quotient.mk_eq_zero]
      exact coeff_mul_mem_of_left N hl _ _ hy)

/-- The product of two classes is the class of the convolution product. -/
lemma mul_mk (x y : Q →₀ R) :
    mul N hl hr (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk
        ((MonoidAlgebra.ofCoeff x * MonoidAlgebra.ofCoeff y : MonoidAlgebra R Q).coeff) := rfl

/-- The product of the classes of two basis vectors is the class of the basis vector of the
product. -/
lemma mul_mk_single (a b : Q) (r s : R) :
    mul N hl hr (Submodule.Quotient.mk (Finsupp.single a r))
      (Submodule.Quotient.mk (Finsupp.single b s)) =
      Submodule.Quotient.mk (Finsupp.single (a * b) (r * s)) := by
  rw [mul_mk, ofCoeff_single, ofCoeff_single, single_mul_single, coeff_single]

/-- The ring structure on `(Q →₀ R) ⧸ N` for a submodule `N` stable under left and right
translations: the additive structure is that of the quotient module, the product is induced by
the convolution product, and the unit is the class of the basis vector at `1`. -/
@[reducible] noncomputable def ring : Ring ((Q →₀ R) ⧸ N) :=
  { (inferInstance : AddCommGroup ((Q →₀ R) ⧸ N)) with
    mul := fun x y => mul N hl hr x y
    one := Submodule.Quotient.mk (Finsupp.single 1 1)
    left_distrib := fun x y z => map_add _ _ _
    right_distrib := fun x y z => by
      change mul N hl hr (x + y) z = mul N hl hr x z + mul N hl hr y z
      rw [map_add, LinearMap.add_apply]
    zero_mul := fun x => by
      change mul N hl hr 0 x = 0
      rw [map_zero, LinearMap.zero_apply]
    mul_zero := fun x => map_zero _
    mul_assoc := fun x y z => by
      induction x using Submodule.Quotient.induction_on with | _ x =>
      induction y using Submodule.Quotient.induction_on with | _ y =>
      induction z using Submodule.Quotient.induction_on with | _ z =>
      change mul N hl hr (mul N hl hr _ _) _ = mul N hl hr _ (mul N hl hr _ _)
      simp only [mul_mk, ofCoeff_coeff, mul_assoc]
    one_mul := fun x => by
      induction x using Submodule.Quotient.induction_on with | _ x =>
      change mul N hl hr (Submodule.Quotient.mk (Finsupp.single 1 1)) _ = _
      rw [mul_mk, ofCoeff_single, ← MonoidAlgebra.one_def, one_mul, coeff_ofCoeff]
    mul_one := fun x => by
      induction x using Submodule.Quotient.induction_on with | _ x =>
      change mul N hl hr _ (Submodule.Quotient.mk (Finsupp.single 1 1)) = _
      rw [mul_mk, ofCoeff_single, ← MonoidAlgebra.one_def, mul_one, coeff_ofCoeff] }

/-- The algebra structure on `(Q →₀ R) ⧸ N` over `R` that goes with `Skein.RelatorAlgebra.ring`;
its scalar action is that of the quotient module. -/
@[reducible] noncomputable def algebra :
    @Algebra R ((Q →₀ R) ⧸ N) _ (ring N hl hr).toSemiring :=
  @Algebra.ofModule R ((Q →₀ R) ⧸ N) _ (ring N hl hr).toSemiring _
    (fun r x y => by
      change RelatorAlgebra.mul N hl hr (r • x) y = r • RelatorAlgebra.mul N hl hr x y
      rw [map_smul, LinearMap.smul_apply])
    (fun r x y => by
      change RelatorAlgebra.mul N hl hr x (r • y) = r • RelatorAlgebra.mul N hl hr x y
      rw [map_smul])

/-- In the ring structure `Skein.RelatorAlgebra.ring`, the product of the classes of two basis
vectors is the class of the basis vector of the product. -/
lemma mk_single_mul_mk_single (a b : Q) (r s : R) :
    letI := ring N hl hr
    (Submodule.Quotient.mk (Finsupp.single a r) : (Q →₀ R) ⧸ N) *
      Submodule.Quotient.mk (Finsupp.single b s) =
      Submodule.Quotient.mk (Finsupp.single (a * b) (r * s)) :=
  mul_mk_single N hl hr a b r s

/-- In the ring structure `Skein.RelatorAlgebra.ring`, the unit is the class of the basis vector
at the unit of the monoid. -/
lemma one_eq_mk_single :
    letI := ring N hl hr
    (1 : (Q →₀ R) ⧸ N) = Submodule.Quotient.mk (Finsupp.single 1 1) := rfl

/-- The algebra map of `Skein.RelatorAlgebra.algebra` sends `r` to the class of `r` times the
basis vector at the unit of the monoid. -/
lemma algebraMap_eq (r : R) :
    letI := ring N hl hr
    letI := algebra N hl hr
    algebraMap R ((Q →₀ R) ⧸ N) r = Submodule.Quotient.mk (Finsupp.single 1 r) := by
  let _ := ring N hl hr
  let _ := algebra N hl hr
  rw [Algebra.algebraMap_eq_smul_one, one_eq_mk_single N hl hr, ← Submodule.Quotient.mk_smul,
    Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The product `Skein.RelatorAlgebra.mul` is associative. -/
lemma mul_mul_eq (x y z : (Q →₀ R) ⧸ N) :
    mul N hl hr (mul N hl hr x y) z = mul N hl hr x (mul N hl hr y z) :=
  (ring N hl hr).mul_assoc x y z

/-- The class of the basis vector at the unit of the monoid is a left unit for the product
`Skein.RelatorAlgebra.mul`. -/
lemma mk_one_mul (x : (Q →₀ R) ⧸ N) :
    mul N hl hr (Submodule.Quotient.mk (Finsupp.single 1 1)) x = x :=
  (ring N hl hr).one_mul x

/-- The class of the basis vector at the unit of the monoid is a right unit for the product
`Skein.RelatorAlgebra.mul`. -/
lemma mul_mk_one (x : (Q →₀ R) ⧸ N) :
    mul N hl hr x (Submodule.Quotient.mk (Finsupp.single 1 1)) = x :=
  (ring N hl hr).mul_one x

omit [Monoid Q] in
/-- The classes of the basis vectors span the quotient of a free module. -/
lemma span_range_mk_single :
    Submodule.span R (Set.range fun q : Q =>
      (Submodule.Quotient.mk (Finsupp.single q (1 : R)) : (Q →₀ R) ⧸ N)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using Submodule.Quotient.induction_on with | _ x =>
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [Submodule.Quotient.mk_add]
    exact Submodule.add_mem _ hx hy
  | single q r =>
    have : (Submodule.Quotient.mk (Finsupp.single q r) : (Q →₀ R) ⧸ N) =
        r • Submodule.Quotient.mk (Finsupp.single q (1 : R)) := by
      rw [← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨q, rfl⟩)

omit [Monoid Q] in
/-- A three-term relator `a - r b - r' c` in `N` gives the relation `a = r b + r' c` between the
classes of basis vectors. -/
lemma mk_single_eq_of_triple_mem (a b c : Q) (r r' : R)
    (h : Finsupp.single a 1 - r • Finsupp.single b 1 - r' • Finsupp.single c (1 : R) ∈ N) :
    (Submodule.Quotient.mk (Finsupp.single a (1 : R)) : (Q →₀ R) ⧸ N) =
      r • Submodule.Quotient.mk (Finsupp.single b (1 : R)) +
        r' • Submodule.Quotient.mk (Finsupp.single c (1 : R)) := by
  have h0 := (Submodule.Quotient.mk_eq_zero N).2 h
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_smul, sub_sub, sub_eq_zero] at h0
  exact h0

omit [Monoid Q] in
/-- A two-term relator `a + r b` in `N` gives the relation `a = -(r b)` between the classes of
basis vectors. -/
lemma mk_single_eq_of_pair_mem (a b : Q) (r : R)
    (h : Finsupp.single a 1 + r • Finsupp.single b (1 : R) ∈ N) :
    (Submodule.Quotient.mk (Finsupp.single a (1 : R)) : (Q →₀ R) ⧸ N) =
      -(r • Submodule.Quotient.mk (Finsupp.single b (1 : R))) := by
  have h0 := (Submodule.Quotient.mk_eq_zero N).2 h
  rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul] at h0
  exact eq_neg_of_add_eq_zero_left h0

omit [Monoid Q] in
/-- To check that the span of a set of relators is stable under a change of basis vectors
`f : Q → Q`, it suffices to check it on the relators. -/
lemma mapDomain_mem_span (S : Set (Q →₀ R)) (f : Q → Q)
    (h : ∀ ρ ∈ S, Finsupp.mapDomain f ρ ∈ Submodule.span R S) (x : Q →₀ R)
    (hx : x ∈ Submodule.span R S) : Finsupp.mapDomain f x ∈ Submodule.span R S := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => rw [Finsupp.mapDomain_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [Finsupp.mapDomain_smul]; exact Submodule.smul_mem _ r hx

omit [Monoid Q] in
/-- Relabelling the basis vectors of an expression `a - r b - s c`, of the shape of a skein
relation, relabels `a`, `b` and `c`. -/
lemma mapDomain_single_sub_smul_sub_smul (f : Q → Q) (a b c : Q) (r s : R) :
    Finsupp.mapDomain f
        (Finsupp.single a (1 : R) - r • Finsupp.single b 1 - s • Finsupp.single c 1) =
      Finsupp.single (f a) 1 - r • Finsupp.single (f b) 1 - s • Finsupp.single (f c) 1 := by
  simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_smul, Finsupp.mapDomain_single]

omit [Monoid Q] in
/-- Relabelling the basis vectors of an expression `a + r b`, of the shape of the relation that
removes a trivial component, relabels `a` and `b`. -/
lemma mapDomain_single_add_smul (f : Q → Q) (a b : Q) (r : R) :
    Finsupp.mapDomain f (Finsupp.single a (1 : R) + r • Finsupp.single b 1) =
      Finsupp.single (f a) 1 + r • Finsupp.single (f b) 1 := by
  simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_single]

end Skein.RelatorAlgebra
