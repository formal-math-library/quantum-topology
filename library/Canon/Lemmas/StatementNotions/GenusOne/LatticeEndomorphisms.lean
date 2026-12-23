/-
Endomorphisms of a vector bundle on an affine chart.
-/
import Canon.Lemmas.RingTheory.Connections
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic

/-!
# Endomorphisms of projective lattices

The endomorphisms of a vector space over `K` that keep a lattice `P` over a subalgebra `O` of `K`
with fraction field `K` are the endomorphisms of `P`. If `P` is projective and `O` is formally
smooth over a polynomial ring, they have derivations along the coordinates of the polynomial ring.

## Main definitions

* `StatementNotions.GenusOne.latticeEnd`: the endomorphisms that keep a lattice.

## Main results

* `StatementNotions.GenusOne.latticeEndHom_bijective`
* `StatementNotions.GenusOne.exists_derivation_end`
* `StatementNotions.GenusOne.flat_end`
-/

noncomputable section

open MvPolynomial

namespace StatementNotions.GenusOne

/-- An endomorphism of a lattice extends to the vector space. -/
theorem exists_end_eq_on_lattice {A K V : Type*} [CommRing A] [Field K] [Algebra A K]
    [AddCommGroup V] [Module K V] (O : Subalgebra A K) (hO : ∀ u : K, ∃ a ∈ O, a ≠ 0 ∧ a * u ∈ O)
    (P : Submodule O V) (hP : Submodule.span K (P : Set V) = ⊤) (f : P →ₗ[O] P) :
    ∃ g : Module.End K V, ∀ v : P, g v = f v := by
  classical
  let b := Module.Basis.ofSpan hP.ge
  have hb : ∀ j, b j ∈ P := fun j => Module.Basis.ofSpan_subset hP.ge ⟨j, rfl⟩
  let g : Module.End K V := b.constr K fun j => (f ⟨b j, hb j⟩ : V)
  have hden : ∀ s : Finset K, ∃ a ∈ O, a ≠ 0 ∧ ∀ u ∈ s, a * u ∈ O := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_mem O, one_ne_zero, by simp⟩
    | insert u s _ ih =>
      obtain ⟨a, ha, ha0, has⟩ := ih
      obtain ⟨c, hc, hc0, hcu⟩ := hO u
      refine ⟨a * c, mul_mem ha hc, mul_ne_zero ha0 hc0, fun u' hu' => ?_⟩
      obtain rfl | hu' := Finset.mem_insert.1 hu'
      · rw [mul_assoc]
        exact mul_mem ha hcu
      · rw [mul_comm a, mul_assoc]
        exact mul_mem hc (has u' hu')
  refine ⟨g, fun v => ?_⟩
  obtain ⟨a, ha, ha0, hav⟩ := hden ((b.repr v).support.image (b.repr v))
  have hav' : ∀ j, a * b.repr v j ∈ O := fun j => by
    by_cases hj : j ∈ (b.repr v).support
    · exact hav _ (Finset.mem_image_of_mem _ hj)
    · rw [Finsupp.notMem_support_iff.1 hj, mul_zero]
      exact zero_mem O
  have h₁ : (⟨a, ha⟩ : O) • v =
      ∑ j ∈ (b.repr v).support, (⟨a * b.repr v j, hav' j⟩ : O) • ⟨b j, hb j⟩ := Subtype.ext (by
    rw [Submodule.coe_smul, Submodule.coe_sum]
    simp only [Submodule.coe_smul, Subalgebra.smul_def, mul_smul, ← Finset.smul_sum]
    exact congrArg (a • ·) (b.linearCombination_repr (v : V)).symm)
  have h₂ := congrArg (fun w => (f w : V)) h₁
  simp only [map_smul, map_sum, Submodule.coe_smul, Submodule.coe_sum, Subalgebra.smul_def,
    mul_smul, ← Finset.smul_sum] at h₂
  rw [b.constr_apply]
  exact (smul_right_injective V ha0 h₂).symm

section lattice

variable {A K V : Type*} [CommRing A] [Field K] [Algebra A K] [AddCommGroup V] [Module K V]
  [Module A V] [IsScalarTower A K V] {O : Subalgebra A K} (P : Submodule O V)

/-- The endomorphisms of a vector space that keep a lattice. -/
def latticeEnd : Subalgebra A (Module.End K V) where
  carrier := {w | ∀ v ∈ P, w v ∈ P}
  mul_mem' hw hw' v hv := hw _ (hw' v hv)
  add_mem' hw hw' v hv := P.add_mem (hw v hv) (hw' v hv)
  algebraMap_mem' a v hv := by
    have : algebraMap A (Module.End K V) a v = algebraMap A O a • v := by
      rw [Module.algebraMap_end_apply, ← algebraMap_smul K a v]
      rfl
    rw [this]
    exact P.smul_mem _ hv

/-- The restriction of endomorphisms to a lattice. -/
def latticeEndHom : latticeEnd P →ₐ[A] Module.End O P :=
  AlgHom.ofLinearMap
    { toFun := fun w => (w.1.restrictScalars O).restrict w.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } rfl fun _ _ => rfl

theorem coe_latticeEndHom_apply (w : latticeEnd P) (v : P) : (latticeEndHom P w v : V) = w.1 v :=
  rfl

theorem latticeEndHom_bijective (hO : ∀ u : K, ∃ a ∈ O, a ≠ 0 ∧ a * u ∈ O)
    (hP : Submodule.span K (P : Set V) = ⊤) : Function.Bijective (latticeEndHom P) := by
  refine ⟨fun w w' h => Subtype.ext (LinearMap.ext_on hP fun v hv => ?_), fun f => ?_⟩
  · exact congrArg Subtype.val (LinearMap.congr_fun h ⟨v, hv⟩)
  · obtain ⟨g, hg⟩ := exists_end_eq_on_lattice O hO P hP f
    exact ⟨⟨g, fun v hv => by
      rw [hg ⟨v, hv⟩]
      exact (f ⟨v, hv⟩).2⟩, LinearMap.ext fun v => Subtype.ext (hg v)⟩

end lattice

/-- **The commutator with a connection** is a derivation of the endomorphisms of a projective module
that extends a partial derivative of the base. -/
theorem exists_derivation_end {k σ B : Type*} (P : Type*) [CommRing k] [CommRing B] [Algebra k B]
    [Algebra (MvPolynomial σ k) B] [IsScalarTower k (MvPolynomial σ k) B]
    [Algebra.FormallySmooth (MvPolynomial σ k) B] [AddCommGroup P] [Module k P] [Module B P]
    [IsScalarTower k B P] [Module.Projective B P] (i : σ) :
    ∃ D : Module.End B P →ₗ[k] Module.End B P, (∀ f g, D (f * g) = D f * g + f * D g) ∧
      ∀ p, D (algebraMap B (Module.End B P) (algebraMap (MvPolynomial σ k) B p)) =
        algebraMap B (Module.End B P) (algebraMap (MvPolynomial σ k) B (pderiv i p)) := by
  obtain ⟨D, hD⟩ := Algebra.FormallySmooth.exists_derivation (k := k)
    ((Algebra.linearMap (MvPolynomial σ k) B).compDer (pderiv i))
  obtain ⟨c, hc⟩ := Module.Projective.exists_connection (P := P) D
  refine ⟨⟨⟨fun f => ⟨⟨fun x => c (f x) - f (c x), fun x y => ?_⟩, fun b x => ?_⟩, fun f g => ?_⟩,
    fun a f => ?_⟩, fun f g => ?_, fun p => ?_⟩
  · rw [map_add, map_add, map_add, map_add, add_sub_add_comm]
  · show c (f (b • x)) - f (c (b • x)) = b • (c (f x) - f (c x))
    rw [map_smul, hc, hc, map_add, map_smul, map_smul, add_sub_add_left_eq_sub, smul_sub]
  · ext x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
    abel
  · ext x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, RingHom.id_apply,
      smul_sub]
  · ext x
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Module.End.mul_apply, map_sub]
    abel
  · ext x
    simp [hc, hD]

/-- The endomorphisms of a finite projective module are flat. -/
theorem flat_end (B P : Type*) [CommRing B] [AddCommGroup P] [Module B P] [Module.Finite B P]
    [Module.Projective B P] : Module.Flat B (Module.End B P) := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' B P
  obtain ⟨ι, hι⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have : Module.Flat B (Fin n → P) :=
    Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype B (Fin n) fun _ => P).symm
  let i : Module.End B P →ₗ[B] Fin n → P := LinearMap.pi fun j =>
    LinearMap.applyₗ (π (Pi.single j 1))
  let p : (Fin n → P) →ₗ[B] Module.End B P :=
    ∑ j, LinearMap.smulRightₗ (LinearMap.proj j ∘ₗ ι) ∘ₗ LinearMap.proj j
  refine Module.Flat.of_retract i p (LinearMap.ext fun f => LinearMap.ext fun x => ?_)
  have h : ∑ j, ι x j • π (Pi.single j 1) = x := by
    refine .trans ?_ (LinearMap.congr_fun hι x)
    simp only [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one, ← map_sum,
      Finset.univ_sum_single, LinearMap.comp_apply]
  conv_rhs => rw [LinearMap.id_apply, ← h, map_sum]
  simp [p, i]

end StatementNotions.GenusOne
