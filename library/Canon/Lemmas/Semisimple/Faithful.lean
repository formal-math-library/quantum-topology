import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Faithful semisimple modules

Over a left Artinian ring (for instance a finite-dimensional algebra over a field) a faithful
semisimple module forces the ring to be semisimple, and a jointly faithful family of simple
modules contains every simple module up to isomorphism.

Faithfulness is written elementwise: an element acting by zero is zero.  For a family of modules
`V i` this reads `∀ a, (∀ i (v : V i), a • v = 0) → a = 0`, so no direct sum has to be formed.

## Main results

* `FaithfulSemisimple.isSemisimpleRing_of_faithful`: a left Artinian ring with a faithful
  semisimple module is a semisimple ring.
* `FaithfulSemisimple.isSemisimpleRing_of_faithful_family`: the same for a jointly faithful
  family of semisimple modules.
* `FaithfulSemisimple.exists_linearEquiv_of_faithful_family`: if the members of a jointly
  faithful family are simple, every simple module is isomorphic to a member.
* `FaithfulSemisimple.isSemisimpleRing_of_finiteDimensional`,
  `FaithfulSemisimple.exists_linearEquiv_of_finiteDimensional`: the two statements for a
  finite-dimensional algebra over a field.
-/

namespace FaithfulSemisimple

universe u v w

variable {A : Type u} [Ring A]

/-- The Jacobson radical of a ring acts by zero on every semisimple module. -/
theorem jacobson_smul_eq_zero {M : Type v} [AddCommGroup M] [Module A M] [IsSemisimpleModule A M]
    {a : A} (ha : a ∈ Ring.jacobson A) (m : M) : a • m = 0 := by
  have h1 : a • m ∈ Ring.jacobson A • (⊤ : Submodule A M) :=
    Submodule.smul_mem_smul ha Submodule.mem_top
  have h2 := Ring.jacobson_smul_top_le A M h1
  rwa [IsSemisimpleModule.jacobson_eq_bot A M, Submodule.mem_bot] at h2

/-- A left Artinian ring that acts faithfully on a family of semisimple modules is a semisimple
ring. -/
theorem isSemisimpleRing_of_faithful_family [IsArtinianRing A] {ι : Type w} (V : ι → Type v)
    [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)] [∀ i, IsSemisimpleModule A (V i)]
    (hV : ∀ a : A, (∀ i (v : V i), a • v = 0) → a = 0) : IsSemisimpleRing A :=
  IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr <| le_bot_iff.mp fun a ha ↦
    hV a fun _ v ↦ jacobson_smul_eq_zero ha v

/-- A left Artinian ring with a faithful semisimple module is a semisimple ring. -/
theorem isSemisimpleRing_of_faithful [IsArtinianRing A] (M : Type v) [AddCommGroup M]
    [Module A M] [IsSemisimpleModule A M] (hM : ∀ a : A, (∀ m : M, a • m = 0) → a = 0) :
    IsSemisimpleRing A :=
  isSemisimpleRing_of_faithful_family (fun _ : Unit ↦ M) fun a ha ↦ hM a (ha ())

/-- Over a semisimple ring, if `V i` are simple modules such that only `0` acts by zero on all of
them, then every simple module `S` is isomorphic to some `V i`. -/
theorem exists_linearEquiv_of_isSemisimpleRing [IsSemisimpleRing A] {ι : Type w} (V : ι → Type v)
    [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)] [∀ i, IsSimpleModule A (V i)]
    (hV : ∀ a : A, (∀ i (v : V i), a • v = 0) → a = 0)
    (S : Type*) [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    ∃ i, Nonempty (S ≃ₗ[A] V i) := by
  obtain ⟨I, ⟨e⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule (R := A) (M := S)
  have : IsSimpleModule A I := IsSimpleModule.congr e.symm
  have : Nontrivial I := IsSimpleModule.nontrivial A I
  obtain ⟨x, hx⟩ := exists_ne (0 : I)
  have hx' : (x : A) ≠ 0 := fun h ↦ hx (Subtype.ext h)
  obtain ⟨i, v, hv⟩ : ∃ i, ∃ v : V i, (x : A) • v ≠ 0 := by
    by_contra hcon
    exact hx' (hV x fun i v ↦ not_not.mp fun h ↦ hcon ⟨i, v, h⟩)
  let f : I →ₗ[A] V i := (LinearMap.toSpanSingleton A (V i) v).comp I.subtype
  have hf : f ≠ 0 := fun h ↦ hv (by simpa [f] using LinearMap.congr_fun h x)
  exact ⟨i, ⟨e.trans (LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hf))⟩⟩

/-- If a left Artinian ring acts jointly faithfully on a family of simple modules, then every
simple module is isomorphic to a member of the family. -/
theorem exists_linearEquiv_of_faithful_family [IsArtinianRing A] {ι : Type w} (V : ι → Type v)
    [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)] [∀ i, IsSimpleModule A (V i)]
    (hV : ∀ a : A, (∀ i (v : V i), a • v = 0) → a = 0)
    (S : Type*) [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    ∃ i, Nonempty (S ≃ₗ[A] V i) :=
  haveI := isSemisimpleRing_of_faithful_family V hV
  exists_linearEquiv_of_isSemisimpleRing V hV S

section Field

variable (k : Type*) [Field k] [Algebra k A] [FiniteDimensional k A]

include k

/-- A finite-dimensional algebra over a field is a left Artinian ring. -/
theorem isArtinianRing_of_finiteDimensional : IsArtinianRing A :=
  IsArtinianRing.of_finite k A

/-- A finite-dimensional algebra over a field that acts jointly faithfully on a family of
semisimple modules is a semisimple ring. -/
theorem isSemisimpleRing_of_finiteDimensional {ι : Type w} (V : ι → Type v)
    [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)] [∀ i, IsSemisimpleModule A (V i)]
    (hV : ∀ a : A, (∀ i (v : V i), a • v = 0) → a = 0) : IsSemisimpleRing A :=
  haveI := isArtinianRing_of_finiteDimensional (A := A) k
  isSemisimpleRing_of_faithful_family V hV

/-- If a finite-dimensional algebra over a field acts jointly faithfully on a family of simple
modules, then every simple module is isomorphic to a member of the family. -/
theorem exists_linearEquiv_of_finiteDimensional {ι : Type w} (V : ι → Type v)
    [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)] [∀ i, IsSimpleModule A (V i)]
    (hV : ∀ a : A, (∀ i (v : V i), a • v = 0) → a = 0)
    (S : Type*) [AddCommGroup S] [Module A S] [IsSimpleModule A S] :
    ∃ i, Nonempty (S ≃ₗ[A] V i) :=
  haveI := isArtinianRing_of_finiteDimensional (A := A) k
  exists_linearEquiv_of_faithful_family V hV S

end Field

end FaithfulSemisimple
