import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.BaseChange
import Canon.Other.Proofs.Lemmas.QuantumGroup.SingularVectors
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Specialisation of singular vectors and of operators

For a weight representation over a principal ideal domain the extensions of its singular vectors
of a weight are singular and independent; they are all of them when the scalars are flat, or are a
field in which the dimension does not grow. An identity which holds after an injective extension of
scalars holds after every extension, and traces on singular vectors extend.

## Main results

* `Canon.WeightRepresentation.singular_baseChange_eq_of_finrank`
* `Canon.WeightRepresentation.singular_baseChange_eq_of_flat`
* `Canon.WeightRepresentation.singular_baseChange_eq_of_injective`
* `Canon.WeightRepresentation.baseChange_eqOn_singular`
* `Canon.WeightRepresentation.trace_singularMap_baseChange`
-/

noncomputable section

open scoped TensorProduct
open CategoryTheory

namespace Canon

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ}

namespace WeightRepresentation

/-- The restriction of a morphism to the singular vectors of a weight. -/
def singularMap {V W : WeightRepresentation R q} (f : V ⟶ W) (ν : X) :
    singular V ν →ₗ[S] singular W ν :=
  f.toLinearMap.restrict fun x hx => mem_singular.2 ⟨f.map_mem ν x (mem_singular.1 hx).1,
    fun i => by rw [← f.comm_E, (mem_singular.1 hx).2, map_zero]⟩

/-- The restriction to singular vectors has the values of the morphism. -/
@[simp]
theorem singularMap_apply {V W : WeightRepresentation R q} (f : V ⟶ W) (ν : X)
    (x : singular V ν) : (singularMap f ν x : W.space) = f.toLinearMap x :=
  rfl

/-- The identity restricts to the identity. -/
theorem singularMap_id (V : WeightRepresentation R q) (ν : X) :
    singularMap (𝟙 V) ν = LinearMap.id :=
  rfl

/-- Restriction to singular vectors respects composition. -/
theorem singularMap_comp {U V W : WeightRepresentation R q} (f : U ⟶ V) (g : V ⟶ W) (ν : X) :
    singularMap (f ≫ g) ν = singularMap g ν ∘ₗ singularMap f ν :=
  rfl

/-- An isomorphism identifies singular vectors. -/
def singularCongr {V W : WeightRepresentation R q} (e : V ≅ W) (ν : X) :
    singular V ν ≃ₗ[S] singular W ν :=
  LinearEquiv.ofLinearMap (singularMap e.hom ν) (singularMap e.inv ν)
    (by rw [← singularMap_comp, e.inv_hom_id, singularMap_id])
    (by rw [← singularMap_comp, e.hom_inv_id, singularMap_id])

/-- Conjugate endomorphisms have equal traces on singular vectors. -/
theorem trace_singularMap_congr {V W : WeightRepresentation R q} (e : V ≅ W) (f : V ⟶ V) (ν : X) :
    LinearMap.trace S _ (singularMap (e.inv ≫ f ≫ e.hom) ν) =
      LinearMap.trace S _ (singularMap f ν) :=
  LinearMap.trace_conj' (singularMap f ν) (singularCongr e ν)

variable (T : Type u) [CommRing T] [Algebra S T] (V : WeightRepresentation R q)

/-- Extensions of singular vectors are singular. -/
theorem baseChange_singular_le (ν : X) :
    (singular V ν).baseChange T ≤ singular (V.baseChange T) ν := by
  rw [Submodule.baseChange_eq_span, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hw, hE⟩ := mem_singular.1 hx
  exact mem_singular.2 ⟨V.tmul_mem_baseChangeWeightSpace T 1 hw, fun i => by
    change (V.E i).baseChange T ((1 : T) ⊗ₜ x) = 0
    rw [LinearMap.baseChange_tmul, hE, TensorProduct.tmul_zero]⟩

section Injective

/-- An identity on singular vectors after an injective extension of scalars holds before. -/
theorem eqOn_singular_of_baseChange (hT : Function.Injective (algebraMap S T))
    {W : WeightRepresentation R q} {ν : X} {f g : V.space →ₗ[S] W.space}
    (h : ∀ y ∈ singular (V.baseChange T) ν, f.baseChange T y = g.baseChange T y) :
    ∀ x ∈ singular V ν, f x = g x := fun x hx => by
  have h' := congrArg (Algebra.TensorProduct.basis T (Module.Free.chooseBasis S W.space)).repr
    (h _ (V.baseChange_singular_le T ν (Submodule.tmul_mem_baseChange_of_mem (1 : T) hx)))
  simp only [LinearMap.baseChange_tmul, Algebra.TensorProduct.basis_repr_tmul, one_smul] at h'
  exact (Module.Free.chooseBasis S W.space).repr.injective
    (Finsupp.mapRange_injective _ (map_zero _) hT h')

end Injective

/-- An identity on singular vectors holds on their extensions. -/
theorem baseChange_eqOn_singular {W : WeightRepresentation R q} {ν : X}
    (hν : singular (V.baseChange T) ν = (singular V ν).baseChange T)
    {f g : V.space →ₗ[S] W.space} (h : ∀ x ∈ singular V ν, f x = g x) :
    ∀ y ∈ singular (V.baseChange T) ν, f.baseChange T y = g.baseChange T y := fun y hy => by
  rw [hν] at hy
  obtain ⟨z, rfl⟩ := hy
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul t x => simp [h x x.2]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Over a flat extension of scalars all singular vectors are extended. -/
theorem singular_baseChange_eq_of_flat [Finite I] [Module.Flat S T] (ν : X) :
    singular (V.baseChange T) ν = (singular V ν).baseChange T := by
  refine le_antisymm (fun x hx => ?_) (V.baseChange_singular_le T ν)
  classical
  cases nonempty_fintype I
  let f : V.space →ₗ[S] Option I → V.space :=
    LinearMap.pi fun o => o.elim (LinearMap.id - V.weightProj ν) V.E
  have hf : LinearMap.ker f = singular V ν := by
    ext v
    simp only [LinearMap.mem_ker, f, funext_iff, LinearMap.pi_apply, Pi.zero_apply, Option.forall,
      Option.elim, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, mem_singular]
    exact and_congr_left fun _ =>
      ⟨fun e => e ▸ V.weightProj_mem ν v, fun e => (V.weightProj_self e).symm⟩
  obtain ⟨hw, hE⟩ := mem_singular.1 hx
  have hx' : x ∈ LinearMap.ker (f.baseChange T) := by
    refine (TensorProduct.piRight S T T fun _ : Option I => V.space).injective ?_
    rw [map_zero]
    funext o
    have e : ∀ z, TensorProduct.piRight S T T (fun _ : Option I => V.space)
        (f.baseChange T z) o = (LinearMap.proj o ∘ₗ f).baseChange T z := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul t v => simp
      | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
    rw [e, Pi.zero_apply]
    cases o with
    | none =>
      change (LinearMap.id - V.weightProj ν).baseChange T x = 0
      rw [LinearMap.baseChange_sub, LinearMap.sub_apply, LinearMap.baseChange_id,
        V.baseChange_weightProj T hw, if_pos rfl, LinearMap.id_apply, sub_self]
    | some i => exact hE i
  rw [← hf]
  exact (Module.Flat.ker_lTensor_eq T T f).le hx'

variable [IsDomain S] [IsPrincipalIdealRing S]

/-- Extension of scalars keeps the ranks of the weight spaces. -/
theorem finrank_baseChangeWeightSpace [Nontrivial T] (μ : X) :
    Module.finrank T (V.baseChangeWeightSpace T μ) = Module.finrank S (V.weightSpace μ) := by
  have h : Function.Injective ((V.weightSpace μ).subtype.baseChange T) :=
    Function.LeftInverse.injective
      (g := ((V.weightProj μ).codRestrict (V.weightSpace μ) (V.weightProj_mem μ)).baseChange T)
      fun x => by
        rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
          show (V.weightProj μ).codRestrict (V.weightSpace μ) (V.weightProj_mem μ) ∘ₗ
            (V.weightSpace μ).subtype = LinearMap.id from
              LinearMap.ext fun y => Subtype.ext (V.weightProj_self y.2),
          LinearMap.baseChange_id, LinearMap.id_apply]
  rw [baseChangeWeightSpace, LinearMap.finrank_range_of_inj h, Module.finrank_baseChange]

/-- The extension of the inclusion of the singular vectors is injective. -/
theorem baseChange_singular_subtype_injective (ν : X) :
    Function.Injective ((singular V ν).subtype.baseChange T) := by
  obtain ⟨P, hP⟩ := V.singular_exists_isCompl ν
  intro a b e
  have h := congrArg ((Submodule.projectionOnto (singular V ν) P hP).baseChange T) e
  rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    Submodule.projectionOnto_comp_subtype, LinearMap.baseChange_id] at h

/-- The extended singular vectors of a weight form a free module of the same rank. -/
theorem finrank_baseChange_singular [Nontrivial T] (ν : X) :
    Module.finrank T ((singular V ν).baseChange T) = Module.finrank S (singular V ν) :=
  (LinearMap.finrank_range_of_inj (V.baseChange_singular_subtype_injective T ν)).trans
    Module.finrank_baseChange

/-- The extended singular vectors are all singular vectors when the dimension does not grow. -/
theorem singular_baseChange_eq_of_finrank {T : Type u} [Field T] [Algebra S T] (ν : X)
    (h : Module.finrank T (singular (V.baseChange T) ν) ≤ Module.finrank S (singular V ν)) :
    singular (V.baseChange T) ν = (singular V ν).baseChange T :=
  (Submodule.eq_of_le_of_finrank_le (V.baseChange_singular_le T ν)
    (by rwa [finrank_baseChange_singular])).symm

/-- Into a domain in which the scalars embed all singular vectors are extended. -/
theorem singular_baseChange_eq_of_injective [Finite I] [IsDomain T]
    (hT : Function.Injective (algebraMap S T)) (ν : X) :
    singular (V.baseChange T) ν = (singular V ν).baseChange T :=
  have : FaithfulSMul S T := (faithfulSMul_iff_algebraMap_injective S T).2 hT
  V.singular_baseChange_eq_of_flat T ν

/-- The trace on singular vectors of an extended endomorphism is the extension of the trace. -/
theorem trace_singularMap_baseChange {V : WeightRepresentation R q} (f : V ⟶ V) (ν : X)
    (hν : singular (V.baseChange T) ν = (singular V ν).baseChange T) :
    LinearMap.trace T _ (singularMap (mapBaseChange T f) ν) =
      algebraMap S T (LinearMap.trace S _ (singularMap f ν)) := by
  let e : T ⊗[S] singular V ν ≃ₗ[T] singular (V.baseChange T) ν :=
    (LinearEquiv.ofInjective _ (V.baseChange_singular_subtype_injective T ν)).trans
      (LinearEquiv.ofEq _ _ hν.symm)
  rw [← LinearMap.trace_baseChange, ← LinearMap.trace_conj' _ e]
  refine congrArg _ (LinearMap.ext fun y => ?_)
  obtain ⟨z, rfl⟩ := e.surjective y
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
  refine Subtype.ext ?_
  change (f.toLinearMap.baseChange T) ((singular V ν).subtype.baseChange T z) =
    (singular V ν).subtype.baseChange T ((singularMap f ν).baseChange T z)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    ← LinearMap.baseChange_comp]
  rfl

end WeightRepresentation

end Canon
