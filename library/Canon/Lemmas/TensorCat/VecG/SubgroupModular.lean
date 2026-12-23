/-
Modularity of the graded vector spaces supported on a subgroup.
-/
import Canon.Lemmas.TensorCat.SubcategoryGrading
import Canon.Lemmas.TensorCat.SubcategoryModular
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Lemmas.TensorCat.VecG.Modular
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.NormNum.Prime

/-!
# Graded vector spaces supported on a subgroup

For an abelian group `G`, a field `k` and an abelian 3-cocycle `(ω, c)`, the graded vector
spaces whose basis vectors have their degrees in a subgroup `H` form a fusion subcategory of
`Vec_G^(ω,c)` that contains the duals of its objects: `TensorCat.VecG.supportedOn H`.  Its
simple objects are the one-dimensional objects `δ_g` with `g ∈ H`, and the block of the
S-matrix on their classes is the matrix `(c g h * c h g)` indexed by `H`.  Hence, for a finite
group, the subcategory is a modular category for the twist `c g g` exactly when no element of
`H` other than `1` has trivial double braiding scalar with every element of `H`:
`TensorCat.VecG.isModular_restrictTwist_supportedOn_iff`.

The file does not depend on the definition of a modular subcategory.
-/

open CategoryTheory MonoidalCategory

universe u v

namespace TensorCat

namespace VecG

open groupCohomology groupCohomology.mulAbelianCocycles₃

section Support

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] {ω : mulCocycles₃ G kˣ}

/-- The graded vector spaces whose basis vectors have their degrees in the subgroup `H`. -/
def supportedOn (H : Subgroup G) : ObjectProperty (VecG k ω) :=
  fun X => ∀ i : X.ι, X.deg i ∈ H

/-- Membership in `supportedOn H`, unfolded. -/
theorem supportedOn_iff (H : Subgroup G) (X : VecG k ω) :
    supportedOn H X ↔ ∀ i : X.ι, X.deg i ∈ H :=
  Iff.rfl

/-- The objects supported on `H` are those of degree `1` for the grading by the quotient of
`G` by `H`. -/
theorem supportedOn_eq_fibre (H : Subgroup G) :
    supportedOn (k := k) (ω := ω) H = fibre (QuotientGroup.mk' H) 1 := by
  ext X
  exact forall_congr' fun i => (QuotientGroup.eq_one_iff _).symm

/-- The graded vector spaces supported on a subgroup form a fusion subcategory. -/
instance supportedOn_isThickMonoidal (H : Subgroup G) :
    IsThickMonoidal (supportedOn (k := k) (ω := ω) H) := by
  rw [supportedOn_eq_fibre]
  exact Grading.isThickMonoidal_component_one (gradingOfHom (QuotientGroup.mk' H))

/-- The one-dimensional object of degree `g` is supported on `H` exactly when `g ∈ H`. -/
theorem supportedOn_single_iff (H : Subgroup G) (g : G) :
    supportedOn H (single k ω g) ↔ g ∈ H :=
  ⟨fun h => h PUnit.unit, fun h _ => h⟩

/-- The dual of an object supported on `H` is supported on `H`. -/
theorem supportedOn_rightDual (H : Subgroup G) (X : VecG k ω) (hX : supportedOn H X) :
    supportedOn H Xᘁ :=
  fun i => H.inv_mem (hX i)

/-- The chosen simple object of the class of `g` is supported on `H` exactly when `g ∈ H`. -/
theorem supportedOn_out_iff (H : Subgroup G) (g : G) :
    supportedOn H (simpleClassEquiv k ω g).out ↔ g ∈ H := by
  obtain ⟨e⟩ := nonempty_out_simpleClassEquiv_iso k ω g
  rw [← supportedOn_single_iff (k := k) (ω := ω) H g]
  exact ⟨IsThickMonoidal.prop_of_iso _ e, IsThickMonoidal.prop_of_iso _ e.symm⟩

/-- The graded vector spaces whose degrees have order dividing `n` are those supported on the
kernel of the `n`-th power map. -/
theorem orderOf_dvd_eq_supportedOn (n : ℕ) :
    (fun X : VecG k ω => ∀ i : X.ι, orderOf (X.deg i) ∣ n) =
      supportedOn (powMonoidHom n : G →* G).ker := by
  funext X
  exact propext (forall_congr' fun i => by
    rw [MonoidHom.mem_ker, powMonoidHom_apply, orderOf_dvd_iff_pow_eq_one])

end Support

section Modular

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- For a finite abelian group `G` with an abelian 3-cocycle `(ω, c)` and a subgroup `H`, the
graded vector spaces supported on `H` are a modular category, for the braiding `c` and the
twist `c g g`, exactly when no element of `H` other than `1` has trivial double braiding
scalar `c g h * c h g` with every element `h` of `H`. -/
theorem isModular_restrictTwist_supportedOn_iff [Finite G] (H : Subgroup G)
    (h : ∀ X : VecG k (toCocycle ζ), supportedOn H X → supportedOn H Xᘁ) :
    letI := (supportedOn H).rightRigidFullSubcategory h
    IsModular k (restrictTwist (supportedOn H) (twist ζ)) ↔
      ∀ g ∈ H, (∀ h ∈ H, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1 := by
  classical
  have := Fintype.ofFinite G
  let e := simpleClassEquiv k (toCocycle ζ)
  have : Fintype (SimpleClass (VecG k (toCocycle ζ))) := Fintype.ofEquiv G e
  let K : Finset (SimpleClass (VecG k (toCocycle ζ))) :=
    Finset.univ.filter fun a => e.symm a ∈ H
  have hK : ∀ a, a ∈ K ↔ supportedOn H a.out := by
    intro a
    obtain ⟨g, rfl⟩ := e.surjective a
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    exact (supportedOn_out_iff H g).symm
  rw [isModular_restrictTwist_iff_isUnit_det k (twist ζ) (supportedOn H) h
    (isPremodular_twist ζ) K hK]
  let eK : K ≃ H :=
    { toFun := fun a => ⟨e.symm a.1, (Finset.mem_filter.1 a.2).2⟩
      invFun := fun g => ⟨e g.1, by simp [K]⟩
      left_inv := fun a => Subtype.ext (e.apply_symm_apply a.1)
      right_inv := fun g => Subtype.ext (e.symm_apply_apply g.1) }
  let b : H → H → kˣ := fun g h => ζ.1.2 g h * ζ.1.2 h g
  have hS : (Matrix.of fun a a' : K => sMatrix k (twist ζ) a a') =
      (PairingMatrix.matrix (k := k) b).submatrix eK eK := by
    ext a a'
    have ha : a.1 = e (eK a).1 := (e.apply_symm_apply a.1).symm
    have ha' : a'.1 = e (eK a').1 := (e.apply_symm_apply a'.1).symm
    rw [Matrix.of_apply, Matrix.submatrix_apply, PairingMatrix.matrix_apply, ha, ha',
      sMatrix_twist]
    rfl
  rw [hS, Matrix.det_submatrix_equiv_self, isUnit_iff_ne_zero,
    PairingMatrix.det_matrix_ne_zero_iff b (fun x y z => ζ.2.pairing_mul_left x y z)
      (fun x y z => ζ.2.pairing_mul_right x y z)]
  constructor
  · intro hb g hg hgh
    exact congrArg Subtype.val (hb ⟨g, hg⟩ fun h' => hgh h'.1 h'.2)
  · intro hb g hg
    exact Subtype.ext (hb g.1 g.2 fun h' hh' => hg ⟨h', hh'⟩)

end Modular

section Primes

/-- The number `7` is prime; used as a local instance for the field `ℤ/7` of examples. -/
theorem fact_prime_seven : Fact (Nat.Prime 7) :=
  ⟨by norm_num⟩

/-- The number `13` is prime; used as a local instance for the field `ℤ/13` of examples. -/
theorem fact_prime_thirteen : Fact (Nat.Prime 13) :=
  ⟨by norm_num⟩

/-- The number `17` is prime; used as a local instance for the field `ℤ/17` of examples. -/
theorem fact_prime_seventeen : Fact (Nat.Prime 17) :=
  ⟨by norm_num⟩

end Primes

end VecG

end TensorCat
