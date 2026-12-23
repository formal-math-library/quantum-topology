/-
The spaces of matrix coefficients of representations of a monoid.
-/
import Canon.Lemmas.PolynomialRep.Basic
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Spaces of matrix coefficients

For a representation `ρ` of a monoid `G` on a finite-dimensional space `V` the coefficient map
sends a linear form `φ` on `End V` to the function `g ↦ φ (ρ g)`; its range is the space of
matrix coefficients.

* `Representation.exists_asAlgebraHom_eq`: Burnside's theorem for several pairwise inequivalent
  irreducible representations: the group algebra maps onto the product of their endomorphism
  algebras.
* `Representation.sum_finrank_sq_le`: hence the squares of their dimensions sum to at most the
  dimension of any space of functions that contains all their coefficients.
* `Representation.coefficients_tprod_le`: the coefficients of a tensor product lie in the
  product of the two coefficient spaces.
* `Submodule.finrank_pow_le`: in a commutative algebra the powers of a space spanned by `m`
  elements have dimension at most `(i + 1) ^ m`.
-/

open Module

universe u v w

namespace Submodule

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] {m : ℕ}

/-- The power of the span of `m` elements is in the span of the monomials in them with all
exponents at most the power. -/
theorem pow_span_range_le (f : Fin m → A) (i : ℕ) :
    span k (Set.range f) ^ i ≤
      span k (Set.range fun e : Fin m → Fin (i + 1) => ∏ j, f j ^ (e j : ℕ)) := by
  induction i with
  | zero =>
    rw [Submodule.pow_zero, one_eq_span, span_singleton_le_iff_mem]
    exact subset_span ⟨fun _ => 0, by simp⟩
  | succ i ih =>
    rw [Submodule.pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [span_mul_span, span_le]
    rintro _ ⟨_, ⟨e, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    refine subset_span ⟨fun l => ⟨(e l : ℕ) + (if l = j then 1 else 0), by
      have := (e l).isLt; split <;> omega⟩, ?_⟩
    simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, if_true]

/-- In a commutative algebra the powers of a space spanned by `m` elements grow at most like
a polynomial of degree `m`. -/
theorem finrank_pow_le (f : Fin m → A) (i : ℕ) :
    FiniteDimensional k ↥(span k (Set.range f) ^ i) ∧
      finrank k ↥(span k (Set.range f) ^ i) ≤ (i + 1) ^ m := by
  have h : FiniteDimensional k
      ↥(span k (Set.range fun e : Fin m → Fin (i + 1) => ∏ j, f j ^ (e j : ℕ))) :=
    FiniteDimensional.span_of_finite k (Set.finite_range _)
  refine ⟨Submodule.finiteDimensional_of_le (pow_span_range_le f i),
    (Submodule.finrank_mono (pow_span_range_le f i)).trans ((finrank_range_le_card _).trans ?_)⟩
  simp

end Submodule

namespace Representation

variable {k : Type u} [Field k] {G : Type v} [Monoid G] {V W : Type w} [AddCommGroup V]
  [Module k V] [AddCommGroup W] [Module k W]

/-- The coefficient map of a representation: a linear form on the endomorphisms goes to its
values at the operators of the representation. -/
def coefficientMap (ρ : Representation k G V) : Dual k (Module.End k V) →ₗ[k] (G → k) :=
  LinearMap.pi fun g => Dual.eval k (Module.End k V) (ρ g)

/-- The space of matrix coefficients of a representation. -/
def coefficients (ρ : Representation k G V) : Submodule k (G → k) :=
  LinearMap.range ρ.coefficientMap

/-- A linear form of the operators of a representation is a coefficient. -/
theorem coefficient_mem (ρ : Representation k G V) (φ : Dual k (Module.End k V)) :
    (fun g => φ (ρ g)) ∈ ρ.coefficients :=
  ⟨φ, rfl⟩

/-- The coefficients of a subrepresentation are coefficients. -/
theorem coefficients_le_of_injective (ρ : Representation k G V) (σ : Representation k G W)
    (f : W →ₗ[k] V) (hf : Function.Injective f) (h : ∀ g w, f (σ g w) = ρ g (f w)) :
    σ.coefficients ≤ ρ.coefficients := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf)
  rintro _ ⟨φ, rfl⟩
  refine ⟨φ ∘ₗ LinearMap.llcomp k W V W r ∘ₗ LinearMap.lcomp k V f, ?_⟩
  funext g
  refine congrArg φ (LinearMap.ext fun w => ?_)
  change r (ρ g (f w)) = σ g w
  rw [← h]
  exact LinearMap.congr_fun hr _

/-- The coefficients of a quotient representation are coefficients. -/
theorem coefficients_le_of_surjective (ρ : Representation k G V) (σ : Representation k G W)
    (f : V →ₗ[k] W) (hf : Function.Surjective f) (h : ∀ g v, f (ρ g v) = σ g (f v)) :
    σ.coefficients ≤ ρ.coefficients := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective f (LinearMap.range_eq_top.mpr hf)
  rintro _ ⟨φ, rfl⟩
  refine ⟨φ ∘ₗ LinearMap.llcomp k W V W f ∘ₗ LinearMap.lcomp k V s, ?_⟩
  funext g
  refine congrArg φ (LinearMap.ext fun w => ?_)
  change f (ρ g (s w)) = σ g w
  rw [h]
  exact congrArg (σ g) (LinearMap.congr_fun hs w)

/-- The coefficient space of a finite-dimensional representation is spanned by the squared
dimension many functions. -/
theorem exists_coefficients_eq_span [FiniteDimensional k V] (ρ : Representation k G V) :
    ∃ f : Fin (finrank k V * finrank k V) → G → k,
      ρ.coefficients = Submodule.span k (Set.range f) := by
  have h : finrank k (Dual k (Module.End k V)) = finrank k V * finrank k V := by
    rw [Subspace.dual_finrank_eq, Module.finrank_linearMap]
  let b := Module.finBasisOfFinrankEq k _ h
  refine ⟨fun i => ρ.coefficientMap (b i), ?_⟩
  rw [coefficients, LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
  rfl

/-- The coefficients of a tensor product lie in the product of the coefficient spaces. -/
theorem coefficients_tprod_le [FiniteDimensional k V] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W) :
    (ρ.tprod σ).coefficients ≤ ρ.coefficients * σ.coefficients := by
  rintro _ ⟨φ, rfl⟩
  let b := Module.finBasis k (Module.End k V)
  let c := Module.finBasis k (Module.End k W)
  have h : ((ρ.tprod σ).coefficientMap φ : G → k) =
      ∑ i, ∑ j, φ (TensorProduct.map (b i) (c j)) •
        ((fun g => b.coord i (ρ g)) * fun g => c.coord j (σ g)) := by
    funext g
    change φ (TensorProduct.map (ρ g) (σ g)) = _
    conv_lhs => rw [← b.sum_repr (ρ g), ← c.sum_repr (σ g)]
    simp only [← TensorProduct.mapBilinear_apply, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply,
      Basis.coord_apply, smul_eq_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.mul_mem_mul (ρ.coefficient_mem _) (σ.coefficient_mem _))

section Burnside

variable [IsAlgClosed k] {T : Type*} [Finite T] {M : T → Type w} [∀ t, AddCommGroup (M t)]
  [∀ t, Module k (M t)] [∀ t, FiniteDimensional k (M t)] (ρ : ∀ t, Representation k G (M t))

/-- **Burnside's theorem** for several representations: if they are irreducible and the only
intertwining map between two different ones is zero, every family of endomorphisms comes from
one element of the group algebra. -/
theorem exists_asAlgebraHom_eq (hirr : ∀ t, (ρ t).IsIrreducible)
    (hne : ∀ s t (f : M s →ₗ[k] M t), (∀ g v, f (ρ s g v) = ρ t g (f v)) → s ≠ t → f = 0)
    (a : ∀ t, Module.End k (M t)) :
    ∃ r : MonoidAlgebra k G, ∀ t, (ρ t).asAlgebraHom r = a t := by
  classical
  have := Fintype.ofFinite T
  let R := MonoidAlgebra k G
  have hsimple : ∀ t, IsSimpleModule R (ρ t).asModule := fun t =>
    (irreducible_iff_isSimpleModule_asModule (ρ t)).mp (hirr t)
  let P := ∀ t, (ρ t).asModule
  have hdiag : ∀ (e : Module.End R P) (t : T), ∃ c : k, ∀ x : P, e x t = c • x t := by
    intro e t
    obtain ⟨c, hc⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).2
      (LinearMap.proj t ∘ₗ e ∘ₗ LinearMap.single R (fun s => (ρ s).asModule) t)
    refine ⟨c, fun x => ?_⟩
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single t ?_ (by simp)]
    · exact (LinearMap.congr_fun hc (x t)).symm
    · intro s _ hst
      let F : (ρ s).asModule →ₗ[R] (ρ t).asModule :=
        LinearMap.proj t ∘ₗ e ∘ₗ LinearMap.single R (fun s => (ρ s).asModule) s
      let f : M s →ₗ[k] M t := F.restrictScalars k
      have hf : ∀ g v, f (ρ s g v) = ρ t g (f v) := by
        intro g v
        have h := F.map_smul (MonoidAlgebra.single g 1) ((ρ s).asModuleEquiv.symm v)
        rw [single_smul, single_smul, one_smul, one_smul] at h
        exact h
      exact LinearMap.congr_fun (hne s t f hf hst) (x s)
  let f : Module.End (Module.End R P) P :=
    { toFun := fun x t => a t (x t)
      map_add' := fun x y => funext fun t => map_add (a t) (x t) (y t)
      map_smul' := fun e x => funext fun t => by
        obtain ⟨c, hc⟩ := hdiag e t
        change a t (e x t) = e (fun s => a s (x s)) t
        rw [hc]
        exact (map_smul (a t) c (x t)).trans (hc fun s => a s (x s)).symm }
  let s : Finset P := Finset.univ.image fun p : Σ t, Fin (finrank k (M t)) =>
    LinearMap.single R (fun t => (ρ t).asModule) p.1 (Module.finBasis k (M p.1) p.2)
  obtain ⟨r, hr⟩ := jacobson_density (R := R) (M := P) f s
  refine ⟨r, fun t => (Module.finBasis k (M t)).ext fun i => ?_⟩
  let y : P := LinearMap.single R (fun t => (ρ t).asModule) t (Module.finBasis k (M t) i)
  have h : a t (y t) = r • y t :=
    congrFun (hr y (Finset.mem_image.mpr ⟨⟨t, i⟩, Finset.mem_univ _, rfl⟩)) t
  have hy : y t = Module.finBasis k (M t) i := Pi.single_eq_same t _
  rw [hy] at h
  exact h.symm

/-- The squares of the dimensions of pairwise inequivalent irreducible representations sum to
at most the dimension of a space of functions that contains all their coefficients. -/
theorem sum_finrank_sq_le [Fintype T] (hirr : ∀ t, (ρ t).IsIrreducible)
    (hne : ∀ s t (f : M s →ₗ[k] M t), (∀ g v, f (ρ s g v) = ρ t g (f v)) → s ≠ t → f = 0)
    (S : Submodule k (G → k)) [FiniteDimensional k S] (hS : ∀ t, (ρ t).coefficients ≤ S) :
    ∑ t, finrank k (M t) ^ 2 ≤ finrank k S := by
  classical
  let Ψ : (∀ t, Dual k (Module.End k (M t))) →ₗ[k] (G → k) :=
    ∑ t, (ρ t).coefficientMap ∘ₗ LinearMap.proj t
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro φ hφ
    have hr : ∀ r : MonoidAlgebra k G, ∑ t, φ t ((ρ t).asAlgebraHom r) = 0 := by
      intro r
      induction r using MonoidAlgebra.induction_on with
      | of g =>
        simp only [asAlgebraHom_of]
        have h := congrFun hφ g
        simpa [Ψ, coefficientMap] using h
      | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy, add_zero]
      | smul c x hx => simp only [map_smul, ← Finset.smul_sum, hx, smul_zero]
    funext t
    refine LinearMap.ext fun a => ?_
    obtain ⟨r, hr'⟩ := exists_asAlgebraHom_eq ρ hirr hne (Pi.single t a)
    have h := hr r
    rw [Finset.sum_eq_single t (fun s _ hs => by rw [hr', Pi.single_eq_of_ne hs, map_zero])
      (by simp), hr', Pi.single_eq_same] at h
    exact h
  have hrange : LinearMap.range Ψ ≤ S := by
    rintro _ ⟨φ, rfl⟩
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun t _ => hS t ((ρ t).coefficient_mem _)
  calc ∑ t, finrank k (M t) ^ 2 = finrank k (∀ t, Dual k (Module.End k (M t))) := by
        rw [Module.finrank_pi_fintype]
        exact Finset.sum_congr rfl fun t _ => by
          rw [Subspace.dual_finrank_eq, Module.finrank_linearMap, sq]
    _ = finrank k (LinearMap.range Ψ) := (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ finrank k S := Submodule.finrank_mono hrange

end Burnside

end Representation
