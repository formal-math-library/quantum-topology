import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Canon.Lemmas.Soergel.Monoidal

/-!
# Algebras of operators on quotients and tensor products

Homomorphisms of algebras of operators: from the operators that preserve a pair of submodules to
the operators on the subquotient, from the operators that commute with the right (respectively
left) variables of a factor to the operators on a tensor product over the polynomial ring.

## Main definitions

* `Soergel.stabilizer p`: the algebra of endomorphisms that map the submodule `p` into itself.
* `Soergel.subquotientEnd p q`: the action of `stabilizer p ⊓ stabilizer q` on `p ⧸ q`.
* `Soergel.BimoduleComplex.rightCentralizer`, `leftCentralizer`, `biCentralizer`.
* `Soergel.BimoduleComplex.tensorLeftEnd`, `tensorRightEnd`: the actions on a tensor product.
-/

open TensorProduct

noncomputable section

namespace Soergel

section Subquotient

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The endomorphisms that map the submodule `p` into itself. -/
def stabilizer (p : Submodule R V) : Subalgebra R (Module.End R V) where
  carrier := {f | ∀ v ∈ p, f v ∈ p}
  mul_mem' hf hg v hv := hf _ (hg v hv)
  add_mem' hf hg v hv := add_mem (hf v hv) (hg v hv)
  algebraMap_mem' c v hv := by
    rw [Module.algebraMap_end_apply]
    exact p.smul_mem c hv

theorem mem_stabilizer {p : Submodule R V} {f : Module.End R V} :
    f ∈ stabilizer p ↔ ∀ v ∈ p, f v ∈ p :=
  Iff.rfl

/-- The action of the endomorphisms that preserve both submodules on the quotient of `p` by the
part of `q` in it. -/
def subquotientEnd (p q : Submodule R V) :
    ↥(stabilizer p ⊓ stabilizer q) →ₐ[R] Module.End R (↥p ⧸ q.submoduleOf p) :=
  AlgHom.ofLinearMap
    { toFun := fun f => (q.submoduleOf p).mapQ (q.submoduleOf p)
        ((f : Module.End R V).restrict f.2.1) (fun v hv => f.2.2 v.1 hv)
      map_add' := fun f g => by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
        rfl
      map_smul' := fun c f => by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
        rfl }
    (Submodule.linearMap_qext _ (LinearMap.ext fun v => rfl))
    (fun f g => Submodule.linearMap_qext _ (LinearMap.ext fun v => rfl))

theorem mem_stabilizer_ker {d f : Module.End R V} {g : Module.End R V} (h : d * f = g * d) :
    f ∈ stabilizer (LinearMap.ker d) := fun v hv => by
  rw [LinearMap.mem_ker] at hv ⊢
  have := LinearMap.congr_fun h v
  rw [Module.End.mul_apply, Module.End.mul_apply, hv, map_zero] at this
  exact this

theorem mem_stabilizer_range {d f : Module.End R V} {g : Module.End R V} (h : f * d = d * g) :
    f ∈ stabilizer (LinearMap.range d) := by
  rintro _ ⟨v, rfl⟩
  exact ⟨g v, (LinearMap.congr_fun h v).symm⟩

/-- The action of an algebra of operators that commute with `d` on `ker d ⧸ range d`. -/
def centralizerHomologyEnd (d : Module.End R V) :
    Subalgebra.centralizer R {d} →ₐ[R]
      Module.End R (↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) :=
  (subquotientEnd _ _).comp (Subalgebra.inclusion fun f hf => by
    have h := Subalgebra.mem_centralizer_iff R |>.mp hf d rfl
    exact ⟨mem_stabilizer_ker h, mem_stabilizer_range h.symm⟩)

/-- The action of the operators that commute with `a` on `V ⧸ range a`. -/
def centralizerQuotientEnd (a : Module.End R V) :
    Subalgebra.centralizer R {a} →ₐ[R] Module.End R (V ⧸ LinearMap.range a) :=
  AlgHom.ofLinearMap
    { toFun := fun f => (LinearMap.range a).mapQ (LinearMap.range a) (f : Module.End R V)
        (mem_stabilizer_range ((Subalgebra.mem_centralizer_iff R |>.mp f.2 a rfl).symm))
      map_add' := fun f g => by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
        rfl
      map_smul' := fun c f => by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
        rfl }
    (Submodule.linearMap_qext _ (LinearMap.ext fun v => rfl))
    (fun f g => Submodule.linearMap_qext _ (LinearMap.ext fun v => rfl))

theorem centralizerQuotientEnd_mk (a : Module.End R V) (f : Subalgebra.centralizer R {a}) (v : V) :
    centralizerQuotientEnd a f (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ((f : Module.End R V) v) :=
  rfl

end Subquotient

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The endomorphisms that commute with the right action of the variables. -/
def rightCentralizer (M : BimoduleComplex k n) : Subalgebra k (Module.End k M.carrier) :=
  Subalgebra.centralizer k (Set.range M.xr)

/-- The endomorphisms that commute with the left action of the variables. -/
def leftCentralizer (M : BimoduleComplex k n) : Subalgebra k (Module.End k M.carrier) :=
  Subalgebra.centralizer k (Set.range M.xl)

/-- The endomorphisms that commute with both actions of the variables. -/
def biCentralizer (M : BimoduleComplex k n) : Subalgebra k (Module.End k M.carrier) :=
  M.leftCentralizer ⊓ M.rightCentralizer

theorem mem_rightCentralizer {M : BimoduleComplex k n} {f : Module.End k M.carrier} :
    f ∈ M.rightCentralizer ↔ ∀ i, Commute f (M.xr i) := by
  simp only [rightCentralizer, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
  exact forall_congr' fun i => eq_comm

theorem mem_leftCentralizer {M : BimoduleComplex k n} {f : Module.End k M.carrier} :
    f ∈ M.leftCentralizer ↔ ∀ i, Commute f (M.xl i) := by
  simp only [leftCentralizer, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
  exact forall_congr' fun i => eq_comm

/-- An endomorphism of the first factor that commutes with its right action, acting on the
tensor product. -/
def tensorLeftEnd (M N : BimoduleComplex k n) :
    M.rightCentralizer →ₐ[k] Module.End k (M.tensor N).carrier :=
  AlgHom.ofLinearMap
    { toFun := fun f => tensorLift M N (tmulₗ M N ∘ₗ (f : Module.End k M.carrier)) fun i m m' => by
        have h := LinearMap.congr_fun (mem_rightCentralizer.mp f.2 i).eq m
        simp only [Module.End.mul_apply] at h
        change tmul M N ((f : Module.End k M.carrier) (M.xr i m)) m' = tmul M N _ (N.xl i m')
        rw [h, xr_tmul]
      map_add' := fun f g => tensor_ext M N fun m m' => add_tmul M N _ _ _
      map_smul' := fun c f => tensor_ext M N fun m m' => smul_tmul M N c _ _ }
    (tensor_ext M N fun _ _ => rfl)
    (fun _ _ => tensor_ext M N fun _ _ => rfl)

theorem tensorLeftEnd_tmul (M N : BimoduleComplex k n) (f : M.rightCentralizer) (m : M.carrier)
    (m' : N.carrier) :
    tensorLeftEnd M N f (tmul M N m m') = tmul M N ((f : Module.End k M.carrier) m) m' :=
  rfl

/-- An endomorphism of the second factor that commutes with its left action, acting on the tensor
product. -/
def tensorRightEnd (M N : BimoduleComplex k n) :
    N.leftCentralizer →ₐ[k] Module.End k (M.tensor N).carrier :=
  AlgHom.ofLinearMap
    { toFun := fun g => tensorLift M N ((tmulₗ M N).compl₂ (g : Module.End k N.carrier))
        fun i m m' => by
          have h := LinearMap.congr_fun (mem_leftCentralizer.mp g.2 i).eq m'
          simp only [Module.End.mul_apply] at h
          change tmul M N (M.xr i m) _ = tmul M N m ((g : Module.End k N.carrier) (N.xl i m'))
          rw [h, xr_tmul]
      map_add' := fun f g => tensor_ext M N fun m m' => tmul_add M N _ _ _
      map_smul' := fun c f => tensor_ext M N fun m m' => tmul_smul M N c _ _ }
    (tensor_ext M N fun _ _ => rfl)
    (fun _ _ => tensor_ext M N fun _ _ => rfl)

theorem tensorRightEnd_tmul (M N : BimoduleComplex k n) (g : N.leftCentralizer) (m : M.carrier)
    (m' : N.carrier) :
    tensorRightEnd M N g (tmul M N m m') = tmul M N m ((g : Module.End k N.carrier) m') :=
  rfl

/-- Operators on the two factors commute. -/
theorem commute_tensorLeftEnd_tensorRightEnd (M N : BimoduleComplex k n) (f : M.rightCentralizer)
    (g : N.leftCentralizer) : Commute (tensorLeftEnd M N f) (tensorRightEnd M N g) :=
  tensor_ext M N fun _ _ => rfl

end BimoduleComplex

end Soergel
