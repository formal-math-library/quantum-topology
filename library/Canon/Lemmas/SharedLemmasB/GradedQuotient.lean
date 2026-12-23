/-
Restriction of graded modules along a surjective homomorphism of graded rings.
-/
import Canon.GradedModule.Restriction
import Canon.Lemmas.GradedModule.Basic
import Mathlib.RingTheory.GradedAlgebra.RingHom
import Mathlib.RingTheory.Ideal.Maps

/-!
# Graded modules over a quotient

Restriction along a surjective homomorphism `A → B` of graded rings is fully faithful, and its
image consists of the graded `A`-modules that the kernel annihilates.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `SharedLemmasB.GradedQuotient.restrictQuotientFullyFaithful`: the functor is fully faithful.
* `SharedLemmasB.GradedQuotient.exists_restrict_iso`: modules annihilated by the kernel come from `B`.
-/

universe u w w'

open CategoryTheory DirectSum

namespace SharedLemmasB.GradedQuotient

open GradedModuleCatB

variable {A B : Type u} [Ring A] [Ring B] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {τ : Type w'} [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℤ → σ} [GradedRing 𝒜]
  {ℬ : ℤ → τ} [GradedRing ℬ] (φ : A →+* B)

/-- A homomorphism with units restricts to the whole module. -/
theorem mem_restrictCarrier_ringHom (N : GradedModuleCatB ℬ) (x : N) :
    x ∈ restrictCarrier φ.toNonUnitalRingHom N := by
  show φ 1 • x = x
  rw [map_one, one_smul]

variable {φ} (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n) (hs : Function.Surjective φ)

include hφ hs in
/-- A homogeneous element of the quotient is the image of one of the same degree. -/
theorem exists_mem_of_surjective {n : ℤ} {b : B} (hb : b ∈ ℬ n) : ∃ a ∈ 𝒜 n, φ a = b := by
  obtain ⟨a, rfl⟩ := hs b
  let f : 𝒜 →+*ᵍ ℬ := ⟨φ, fun h => hφ _ _ h⟩
  refine ⟨decompose 𝒜 a n, SetLike.coe_mem _, ?_⟩
  exact (GradedRingHom.map_directSumDecompose 𝒜 ℬ f).trans (decompose_of_mem_same ℬ hb)

/-- **Restriction to the modules over a quotient is fully faithful.** -/
def restrictQuotientFullyFaithful :
    (restrict φ.toNonUnitalRingHom hφ : GradedModuleCatB ℬ ⥤ GradedModuleCatB 𝒜).FullyFaithful where
  preimage {M _} f :=
    ⟨{ toFun := fun x => (f.1 ⟨x, mem_restrictCarrier_ringHom φ M x⟩).1
       map_add' := fun x y => congrArg Subtype.val (map_add f.1
        ⟨x, mem_restrictCarrier_ringHom φ M x⟩ ⟨y, mem_restrictCarrier_ringHom φ M y⟩)
       map_smul' := fun b x => by
        obtain ⟨a, rfl⟩ := hs b
        exact congrArg Subtype.val (map_smul f.1 a ⟨x, mem_restrictCarrier_ringHom φ M x⟩) },
      fun n x hx => f.2 n _ hx⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- The kernel annihilates the modules over the quotient. -/
theorem smul_restrict_eq_zero (M : GradedModuleCatB ℬ) {a : A} (ha : φ a = 0)
    (x : (restrict φ.toNonUnitalRingHom hφ).obj M) : a • x = 0 :=
  Subtype.ext (by
    show φ a • (x.1 : M) = 0
    rw [ha, zero_smul])

/-- A module over the quotient has finite dimension if its restriction has. -/
theorem isFiniteDimensional_of_restrict {k : Type*} [Field k] [Algebra k A] [Algebra k B]
    (hk : ∀ c : k, φ (algebraMap k A c) = algebraMap k B c) (M : GradedModuleCatB ℬ)
    (hM : isFiniteDimensional k 𝒜 ((restrict φ.toNonUnitalRingHom hφ).obj M)) :
    isFiniteDimensional k ℬ M := by
  let E := ((restrict φ.toNonUnitalRingHom hφ).obj M).carrier
  let : Module k M := Module.compHom M (algebraMap k B)
  let : Module k E := Module.compHom E (algebraMap k A)
  have : Module.Finite k E := hM
  let f : E →ₗ[k] M :=
    { toFun := fun x : restrictCarrier φ.toNonUnitalRingHom M => (x : M)
      map_add' := fun _ _ => rfl
      map_smul' := fun c (x : restrictCarrier φ.toNonUnitalRingHom M) =>
        congrArg (· • (x : M)) (hk c) }
  exact Module.Finite.of_surjective f fun x => ⟨⟨x, mem_restrictCarrier_ringHom φ M x⟩, rfl⟩

include hs in
/-- **A graded module that the kernel annihilates is a module over the quotient.** -/
theorem exists_restrict_iso (N : GradedModuleCatB 𝒜) (hN : ∀ a, φ a = 0 → ∀ x : N, a • x = 0) :
    ∃ M : GradedModuleCatB ℬ, Nonempty ((restrict φ.toNonUnitalRingHom hφ).obj M ≅ N) := by
  let ρ : B →+* AddMonoid.End N := RingHom.liftOfSurjective φ hs
    ⟨Module.toAddMonoidEnd A N, fun a ha => AddMonoidHom.ext fun x => hN a ha x⟩
  have hρ : ∀ a (x : N), ρ (φ a) x = a • x := fun a x =>
    DFunLike.congr_fun (RingHom.liftOfSurjective_comp_apply φ hs _ a) x
  let M : GradedModuleCatB ℬ :=
    { carrier := N
      isModule := Module.compHom N ρ
      deg := N.deg
      isInternal := N.isInternal
      smul_mem := fun {i j b m} hb hm => by
        obtain ⟨a, ha, rfl⟩ := exists_mem_of_surjective hφ hs hb
        show ρ (φ a) m ∈ _
        rw [hρ]
        exact N.smul_mem ha hm }
  have hM : ∀ x : M, x ∈ restrictCarrier φ.toNonUnitalRingHom M := mem_restrictCarrier_ringHom φ M
  refine ⟨M, ⟨
    { hom := ⟨{ toFun := fun x : restrictCarrier φ.toNonUnitalRingHom M => (x.1 : N)
                map_add' := fun _ _ => rfl
                map_smul' := fun a x => hρ a x.1 }, fun _ _ hx => hx⟩
      inv := ⟨{ toFun := fun x : N => (⟨x, hM x⟩ : restrictCarrier φ.toNonUnitalRingHom M)
                map_add' := fun _ _ => rfl
                map_smul' := fun a x => Subtype.ext (hρ a x).symm }, fun _ _ hx => hx⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }⟩⟩

end SharedLemmasB.GradedQuotient
