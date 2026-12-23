/-
Operators on the colours of the factors of a tensor power, and traces against them.
-/
import Canon.Lemmas.StrandChord.LieWeight.Closure
import Canon.Lemmas.StrandChord.LieWeight.Trace
import Canon.Lemmas.StrandChord.LieWeight.Braid

/-!
# Traces on a colouring of the factors

A family `p` of idempotent operators, one for every circle, that commute with a representation
colours the circles.  The operator `colourEnd` puts on every factor of the tensor power the
idempotent of its circle; it commutes with the operators of the representation and with the moves
along permutations that keep the circles.  A functional on chord diagrams on circles with the
coloured state sums gives a closure the trace of `colourEnd` times the weight of the strands and
the move of the permutation (`StrandChord.apply_closures_eq_trace`).
-/

open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Multiplying every factor of a nonempty product by an idempotent that commutes with the
factors multiplies the product by it. -/
theorem List.prod_map_mul_idempotent {M α : Type*} [Monoid M] {P : M} (hP : IsIdempotentElem P)
    (f : α → M) (l : List α) (hl : l ≠ []) (h : ∀ a ∈ l, Commute (f a) P) :
    (l.map fun a => P * f a).prod = P * (l.map f).prod := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    rcases eq_or_ne l [] with rfl | hl'
    · simp
    · rw [ih hl' fun x hx => h x (List.mem_cons_of_mem a hx), mul_assoc P (f a),
        ← mul_assoc (f a) P, (h a List.mem_cons_self).eq, ← mul_assoc, ← mul_assoc, hP.eq,
        mul_assoc]

/-- The trace of an idempotent times a product of operators commuting with it is the trace of
the product of the operators on its image. -/
theorem LinearMap.trace_mul_prod_eq_trace_prod_compress {R V W : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [Module.Free R V]
    [Module.Finite R V] [Module.Free R W] [Module.Finite R W] {π : V →ₗ[R] W} {ι : W →ₗ[R] V} {P : Module.End R V}
    (hπι : π ∘ₗ ι = LinearMap.id) (hιπ : ι ∘ₗ π = P) {α : Type*} (f : α → Module.End R V)
    (hf : ∀ a, Commute (f a) P) (l : List α) :
    LinearMap.trace R V (P * (l.map f).prod) =
      LinearMap.trace R W (l.map fun a => π ∘ₗ f a ∘ₗ ι).prod := by
  have key : (l.map fun a => π ∘ₗ f a ∘ₗ ι).prod = π ∘ₗ (l.map f).prod ∘ₗ ι := by
    induction l with
    | nil => simp [Module.End.one_eq_id, hπι]
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih]
      refine LinearMap.ext fun w => ?_
      have h1 : π (P (f a ((l.map f).prod (ι w)))) = π (f a (P ((l.map f).prod (ι w)))) :=
        congrArg π (LinearMap.congr_fun (hf a).eq _).symm
      simp only [Module.End.mul_apply, LinearMap.comp_apply]
      rw [← hιπ] at h1
      simp only [LinearMap.comp_apply] at h1
      rw [← h1]
      exact LinearMap.congr_fun hπι _
  rw [key, LinearMap.trace_comp_comm', ← hιπ, LinearMap.comp_assoc]
  exact (LinearMap.trace_mul_comm R _ _).symm

namespace StrandChord

section Operator

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {V : Type*} [AddCommGroup V]
  [Module R V] {ι : Type*}

/-- The operator on the tensor power that acts on each factor by the operator given for it. -/
def colourEnd (P : ι → Module.End R V) : Module.End R (⨂[R] _ : ι, V) :=
  tensorEnd (AlgHom.id R (Module.End R V)) (PiTensorProduct.tprod R P)

/-- The identity on every factor is the identity. -/
theorem colourEnd_one : colourEnd (fun _ : ι => (1 : Module.End R V)) = 1 :=
  PiTensorProduct.ext (MultilinearMap.ext fun v => by
    simp [colourEnd, tensorEnd_tprod])

/-- The operators of the factors followed by those of an element. -/
theorem colourEnd_mul_tensorEnd_tprod (P : ι → Module.End R V) (η : A →ₐ[R] Module.End R V)
    (m : ι → A) :
    colourEnd P * tensorEnd η (PiTensorProduct.tprod R m) =
      tensorEnd (AlgHom.id R (Module.End R V)) (PiTensorProduct.tprod R fun i => P i * η (m i)) :=
  PiTensorProduct.ext (MultilinearMap.ext fun v => by
    simp [colourEnd, tensorEnd_tprod, Module.End.mul_apply])

/-- Operators that commute with a representation on every factor commute with its operators on
the tensor power. -/
theorem commute_colourEnd_tensorEnd {P : ι → Module.End R V} (η : A →ₐ[R] Module.End R V)
    (hP : ∀ i a, Commute (η a) (P i)) (y : ⨂[R] _ : ι, A) :
    Commute (colourEnd P) (tensorEnd η y) := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r m =>
    rw [map_smul]
    refine Commute.smul_right (PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)) r
    simp only [colourEnd, LinearMap.compMultilinearMap_apply, Module.End.mul_apply,
      tensorEnd_tprod, AlgHom.coe_id, id_eq]
    refine congrArg _ (funext fun i => ?_)
    exact (LinearMap.congr_fun (hP i (m i)).eq (v i)).symm
  | add y z hy hz => rw [map_add]; exact hy.add_right hz

/-- Operators that are constant along a permutation commute with its move. -/
theorem commute_colourEnd_permEnd {P : ι → Module.End R V} {σ : Equiv.Perm ι}
    (hP : ∀ i, P (σ i) = P i) : Commute (colourEnd P) (permEnd σ) := by
  refine (show permEnd σ * colourEnd P = colourEnd P * permEnd σ from ?_).symm
  rw [colourEnd, permEnd_mul_tensorEnd, PiTensorProduct.reindex_tprod]
  refine congrArg (fun m => tensorEnd _ (PiTensorProduct.tprod R m) * permEnd σ)
    (funext fun i => ?_)
  rw [← hP (σ.symm i), Equiv.apply_symm_apply]

end Operator

section Closure

open ChordDiagram

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A] {g : Type*} [LieRing g]
  [LieAlgebra k g] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {N : ℕ}

/-- **The closure of coloured strands.**  A functional with the coloured state sums gives the
closure along a permutation the trace of the colours times the weight times the move. -/
theorem apply_closures_eq_trace (b : Module.Basis (Fin N) k g) (ρ : g →ₗ⁅k⁆ Module.End k V)
    (η : A →ₐ[k] Module.End k V) {x : Fin N → A} (hx : Raw.IsInvariantFamily k x)
    (hρ : ∀ a, η (x a) = ρ (b a)) {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {p : Fin m → Module.End k V} (hp : ∀ c, IsIdempotentElem (p c))
    (hηp : ∀ c a, Commute (η a) (p c)) {W : Space k m →ₗ[k] k}
    (hW : ∀ (w : Fin m → List ℕ) (hw : IsCode w), W (Space.of k (OnCircles.mk w hw)) =
      ∑ s : ↥(flat w).toFinset → Fin N, ∏ c, LinearMap.trace k V (p c * (stateOps b ρ w s c).prod))
    (σ : Equiv.Perm ι) {comp : ι → Fin m} {o : Fin m → List ι}
    (ho : ∀ s i, s ∈ o i ↔ comp s = i) (hnd : ∀ i, (o i).Nodup) (hne : ∀ i, o i ≠ [])
    (hcyc : ∀ i, (o i).map σ.symm = (o i).rotate 1) (X : ChordAlgebra k ι) :
    W (ChordAlgebra.closures k comp o X) =
      LinearMap.trace k _ (colourEnd (fun s => p (comp s)) *
        (tensorEnd η (ChordAlgebra.lieWeight k hx X) * permEnd σ)) := by
  obtain ⟨φ, hφ⟩ := exists_closureFunctional η
    (fun c => LinearMap.trace k V ∘ₗ LinearMap.mulLeft k (p c)) ho hnd
  rw [ChordAlgebra.apply_closures_eq_lift b ρ
    (T := fun c => LinearMap.trace k V ∘ₗ LinearMap.mulLeft k (p c)) hW η hx hρ ho hnd hφ]
  generalize ChordAlgebra.lieWeight k hx X = y
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    rw [map_smul, PiTensorProduct.lift.tprod, hφ, map_smul, smul_mul_assoc, mul_smul_comm,
      map_smul, ← mul_assoc, colourEnd_mul_tensorEnd_tprod,
      trace_tensorEnd_tprod_mul_permEnd (AlgHom.id k (Module.End k V)) σ _ ho hnd hne hcyc]
    refine congrArg (r • ·) (Finset.prod_congr rfl fun c _ => ?_)
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    refine congrArg _ ((List.prod_map_mul_idempotent (hp c) _ _ (hne c)
      fun s _ => hηp c (a s)).symm.trans (congrArg List.prod (List.map_congr_left fun s hs => ?_)))
    rw [(ho s c).mp hs]
    rfl
  | add y z hy hz => rw [map_add, map_add, add_mul, mul_add, map_add, hy, hz]

/-- A map of the cycles keeps the circles. -/
theorem comp_apply_eq_of_map_eq_rotate {ι : Type*} {m : ℕ} {σ : Equiv.Perm ι} {comp : ι → Fin m}
    {o : Fin m → List ι} (ho : ∀ s i, s ∈ o i ↔ comp s = i)
    (hcyc : ∀ i, (o i).map σ = (o i).rotate 1) (s : ι) : comp (σ s) = comp s := by
  refine (ho _ _).mp ((List.mem_rotate (n := 1)).mp ?_)
  rw [← hcyc]
  exact List.mem_map_of_mem ((ho s _).mpr rfl)

end Closure

end StrandChord

end
