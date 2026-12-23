import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Stack
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.DirectSum.Internal

/-!
# The algebra of Jacobi diagrams on strands

Stacking makes the space of Jacobi diagrams on `m` vertical strands an algebra, in which degrees
add. For `m = 0`
it is the commutative algebra of open diagrams under disjoint union, for `m = 1` the algebra of
diagrams on an interval.

## Main definitions

* `Canon.FiniteType.JacobiSpace.stackProduct`: the bilinear stacking product.
* the algebra structure on `StarredSpace R (Skeleton.strands m) C`, commutative for `m = 0`, in
  which the parts of each degree form a graded monoid.
-/

namespace Canon.FiniteType

open JacobiDiagram

noncomputable section

variable {R : Type*} [CommRing R] {m : ℕ} {C : Type*}

namespace JacobiSpace

/-- A map on diagrams killing every relation descends to the space. -/
theorem linearCombination_val_eq_zero {X : Skeleton} {M : Type*} [AddCommGroup M] [Module R M]
    {f : JacobiDiagram X C → M}
    (hf : ∀ r ∈ jacobiRelations R, Finsupp.linearCombination R f r = 0)
    (r : {D : JacobiDiagram X C // D.HasNoClosedComponent} →₀ R)
    (hr : r.mapDomain Subtype.val ∈ jacobiRelations R) :
    Finsupp.linearCombination R (fun D => f D.1) r = 0 :=
  (Finsupp.linearCombination_mapDomain R Subtype.val r).symm.trans (hf _ hr)

/-- The class of one stacked diagram. -/
def stackClass (R : Type*) [CommRing R] (D D' : JacobiDiagram (Skeleton.strands m) C) :
    StarredSpace R (Skeleton.strands m) C :=
  classMap R _ C (Finsupp.single (D.stack D') 1)

theorem linearCombination_stackClass_left (D' : JacobiDiagram (Skeleton.strands m) C)
    (r : JacobiDiagram (Skeleton.strands m) C →₀ R) (hr : r ∈ jacobiRelations R) :
    Finsupp.linearCombination R (fun D => stackClass R D D') r = 0 := by
  rcases hr with ((⟨D, E, ⟨e⟩, rfl⟩ | ⟨D, w, rfl⟩) | ⟨D, u, i, w, j, huw, h, rfl⟩) |
      ⟨T, x, p, hp, rfl⟩ <;>
    simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul, stackClass]
  · rw [← map_sub]
    exact classMap_eq_zero (Submodule.subset_span
      (Or.inl (Or.inl (Or.inl ⟨_, _, ⟨e.stack (Iso.refl D')⟩, rfl⟩))))
  · rw [← map_add, flipVertex_stack_left]
    exact classMap_eq_zero (Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨_, _, rfl⟩))))
  · have h1 := D.stack_rewire D' (D.ihxCycle u i w j) (Equiv.refl _)
    have h2 := D.stack_rewire D' (D.ihxCycle u i w j * D.ihxCycle u i w j)
      (Equiv.refl _ * Equiv.refl _)
    rw [stackPerm_mul, stackPerm_ihxCycle_left] at h2
    rw [stackPerm_ihxCycle_left, rewire_refl] at h1
    rw [show (Equiv.refl D'.Ends * Equiv.refl D'.Ends) = Equiv.refl _ from rfl, rewire_refl] at h2
    rw [h1, h2, ← map_add, ← map_add]
    refine classMap_eq_zero (Submodule.subset_span (Or.inl (Or.inr
      ⟨D.stack D', u.castAdd _, i, w.castAdd _, j, ?_, ?_, rfl⟩)))
    · exact fun h => huw (Fin.castAdd_injective _ _ h)
    · exact (D.mate_stack D' (.inl (vertexEnd u i))).trans
        (congrArg (fun a => D.stackEnd D' (.inl a)) h)
  · rw [swapPoints_stack_left, ← map_sub, ← map_add]
    have hiso := classMap_eq_zero (R := R) (Submodule.subset_span
      (Or.inl (Or.inl (Or.inl ⟨_, _, ⟨T.mergePointsStackLeft D' x p hp⟩, rfl⟩))))
    rw [map_sub, sub_eq_zero] at hiso
    rw [map_add, map_sub, hiso, ← map_sub, ← map_add]
    exact classMap_eq_zero (Submodule.subset_span (Or.inr ⟨_, x, _, _, rfl⟩))

theorem linearCombination_stackClass_right (D : JacobiDiagram (Skeleton.strands m) C)
    (r : JacobiDiagram (Skeleton.strands m) C →₀ R) (hr : r ∈ jacobiRelations R) :
    Finsupp.linearCombination R (fun D' => stackClass R D D') r = 0 := by
  rcases hr with ((⟨D', E, ⟨e⟩, rfl⟩ | ⟨D', w, rfl⟩) | ⟨D', u, i, w, j, huw, h, rfl⟩) |
      ⟨T, x, p, hp, rfl⟩ <;>
    simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul, stackClass]
  · rw [← map_sub]
    exact classMap_eq_zero (Submodule.subset_span
      (Or.inl (Or.inl (Or.inl ⟨_, _, ⟨(Iso.refl D).stack e⟩, rfl⟩))))
  · rw [← map_add, flipVertex_stack_right]
    exact classMap_eq_zero (Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨_, _, rfl⟩))))
  · have h1 := D.stack_rewire D' (Equiv.refl _) (D'.ihxCycle u i w j)
    have h2 := D.stack_rewire D' (Equiv.refl _ * Equiv.refl _)
      (D'.ihxCycle u i w j * D'.ihxCycle u i w j)
    rw [stackPerm_mul, stackPerm_ihxCycle_right] at h2
    rw [stackPerm_ihxCycle_right, rewire_refl] at h1
    rw [show (Equiv.refl D.Ends * Equiv.refl D.Ends) = Equiv.refl _ from rfl, rewire_refl] at h2
    rw [h1, h2, ← map_add, ← map_add]
    refine classMap_eq_zero (Submodule.subset_span (Or.inl (Or.inr
      ⟨D.stack D', u.natAdd _, i, w.natAdd _, j, ?_, ?_, rfl⟩)))
    · exact fun h => huw (Fin.natAdd_injective _ _ h)
    · exact (D.mate_stack D' (.inr (vertexEnd u i))).trans
        (congrArg (fun a => D.stackEnd D' (.inr a)) h)
  · rw [swapPoints_stack_right, ← map_sub, ← map_add]
    have hiso := classMap_eq_zero (R := R) (Submodule.subset_span
      (Or.inl (Or.inl (Or.inl ⟨_, _, ⟨D.mergePointsStackRight T x p hp⟩, rfl⟩))))
    rw [map_sub, sub_eq_zero] at hiso
    rw [map_add, map_sub, hiso, ← map_sub, ← map_add]
    exact classMap_eq_zero (Submodule.subset_span (Or.inr ⟨_, x, _, _, rfl⟩))

/-- Stacking a given diagram on the classes of diagrams. -/
def stackBy (D : JacobiDiagram (Skeleton.strands m) C) :
    StarredSpace R (Skeleton.strands m) C →ₗ[R] StarredSpace R (Skeleton.strands m) C :=
  JacobiModule.lift (fun D' => stackClass R D D'.1)
    (linearCombination_val_eq_zero (linearCombination_stackClass_right D))

/-- The product on the space of Jacobi diagrams on strands: stacking, extended bilinearly. On the
empty skeleton it is the disjoint union of open diagrams.


-/
def stackProduct : StarredSpace R (Skeleton.strands m) C →ₗ[R]
    StarredSpace R (Skeleton.strands m) C →ₗ[R] StarredSpace R (Skeleton.strands m) C :=
  JacobiModule.lift (fun D => stackBy D.1) fun r hr =>
    JacobiModule.linearMap_ext fun D' hD' => by
      have h := linearCombination_val_eq_zero
        (f := fun D => stackClass R D D') (linearCombination_stackClass_left D') r hr
      rw [Finsupp.linearCombination_apply] at h ⊢
      simpa [Finsupp.sum, LinearMap.sum_apply, stackBy] using h

theorem stackProduct_mk {D D' : JacobiDiagram (Skeleton.strands m) C}
    (h : D.HasNoClosedComponent) (h' : D'.HasNoClosedComponent) :
    stackProduct (R := R) (JacobiModule.mk D h) (JacobiModule.mk D' h') =
      JacobiModule.mk (D.stack D') (h.stack h') := by
  simp [stackProduct, stackBy, stackClass, classMap_single (h.stack h')]

theorem stackProduct_assoc (a b c : StarredSpace R (Skeleton.strands m) C) :
    stackProduct (stackProduct a b) c = stackProduct a (stackProduct b c) := by
  refine LinearMap.congr_fun (f := (stackProduct.flip c).comp (stackProduct.flip b))
    (g := stackProduct.flip (stackProduct b c)) (JacobiModule.linearMap_ext fun D hD => ?_) a
  refine LinearMap.congr_fun (f := (stackProduct.flip c).comp (stackProduct (JacobiModule.mk D hD)))
    (g := (stackProduct (JacobiModule.mk D hD)).comp (stackProduct.flip c))
    (JacobiModule.linearMap_ext fun D' hD' => ?_) b
  refine LinearMap.congr_fun
    (f := stackProduct (stackProduct (JacobiModule.mk D hD) (JacobiModule.mk D' hD')))
    (g := (stackProduct (JacobiModule.mk D hD)).comp (stackProduct (JacobiModule.mk D' hD')))
    (JacobiModule.linearMap_ext fun D'' hD'' => ?_) c
  simp only [LinearMap.comp_apply, stackProduct_mk]
  exact JacobiModule.mk_eq_of_iso _ _ (stackAssoc D D' D'')

theorem hasNoClosedComponent_bare : (bare m C).HasNoClosedComponent :=
  fun w => Fin.elim0 w

/-- The class of the bare skeleton. -/
def bareClass : StarredSpace R (Skeleton.strands m) C :=
  JacobiModule.mk (bare m C) hasNoClosedComponent_bare

theorem stackProduct_bareClass_left (a : StarredSpace R (Skeleton.strands m) C) :
    stackProduct bareClass a = a := by
  refine LinearMap.congr_fun (g := LinearMap.id) (JacobiModule.linearMap_ext fun D hD => ?_) a
  rw [bareClass, stackProduct_mk]
  exact JacobiModule.mk_eq_of_iso _ _ D.bareStack

theorem stackProduct_bareClass_right (a : StarredSpace R (Skeleton.strands m) C) :
    stackProduct a bareClass = a := by
  refine LinearMap.congr_fun (f := stackProduct.flip bareClass) (g := LinearMap.id)
    (JacobiModule.linearMap_ext fun D hD => ?_) a
  rw [LinearMap.flip_apply, bareClass, stackProduct_mk]
  exact JacobiModule.mk_eq_of_iso _ _ D.stackBare

instance instRing : Ring (StarredSpace R (Skeleton.strands m) C) :=
  { (inferInstance : AddCommGroup (StarredSpace R (Skeleton.strands m) C)) with
    mul := fun a b => stackProduct a b
    one := bareClass
    mul_assoc := stackProduct_assoc
    one_mul := stackProduct_bareClass_left
    mul_one := stackProduct_bareClass_right
    left_distrib := fun a => map_add (stackProduct a)
    right_distrib := fun a b c => LinearMap.map_add₂ stackProduct a b c
    zero_mul := fun a => LinearMap.map_zero₂ stackProduct a
    mul_zero := fun a => map_zero (stackProduct a) }

theorem mul_def (a b : StarredSpace R (Skeleton.strands m) C) : a * b = stackProduct a b := rfl

/-- The product of the classes of two diagrams is the class of the stacked diagram. -/
theorem mk_mul_mk {D D' : JacobiDiagram (Skeleton.strands m) C} (h : D.HasNoClosedComponent)
    (h' : D'.HasNoClosedComponent) :
    (JacobiModule.mk D h : StarredSpace R (Skeleton.strands m) C) * JacobiModule.mk D' h' =
      JacobiModule.mk (D.stack D') (h.stack h') :=
  stackProduct_mk h h'

instance instAlgebra : Algebra R (StarredSpace R (Skeleton.strands m) C) :=
  Algebra.ofModule (fun r a b => LinearMap.map_smul₂ stackProduct r a b)
    fun r a b => map_smul (stackProduct a) r b

/-- Without strands the product is commutative. -/
theorem stackProduct_comm (a b : StarredSpace R (Skeleton.strands 0) C) :
    stackProduct a b = stackProduct b a := by
  refine LinearMap.congr_fun₂ (f := stackProduct) (g := stackProduct.flip)
    (JacobiModule.linearMap_ext fun D hD => JacobiModule.linearMap_ext fun D' hD' => ?_) a b
  rw [LinearMap.flip_apply, stackProduct_mk, stackProduct_mk]
  exact JacobiModule.mk_eq_of_iso _ _ (stackComm _ _)

instance instCommRing : CommRing (StarredSpace R (Skeleton.strands 0) C) :=
  { instRing with mul_comm := stackProduct_comm }

/-- Stacking adds degrees. -/
theorem degree_stack (D D' : JacobiDiagram (Skeleton.strands m) C) :
    (D.stack D').degree = D.degree + D'.degree := by
  have h := (D.stack D').two_mul_degree
  have h₁ := D.two_mul_degree
  have h₂ := D'.two_mul_degree
  simp only [stack_numVertices, stack_numLegs, stack_numPoints, Finset.sum_add_distrib] at h
  omega

/-- A product of classes of degrees `i` and `j` has degree `i + j`. -/
theorem mul_mem_degreePart {i j : ℕ} {a b : StarredSpace R (Skeleton.strands m) C}
    (ha : a ∈ JacobiModule.degreePart R
      (fun D : JacobiDiagram (Skeleton.strands m) C => D.HasNoClosedComponent) i)
    (hb : b ∈ JacobiModule.degreePart R
      (fun D : JacobiDiagram (Skeleton.strands m) C => D.HasNoClosedComponent) j) :
    a * b ∈ JacobiModule.degreePart R
      (fun D : JacobiDiagram (Skeleton.strands m) C => D.HasNoClosedComponent) (i + j) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D', hD', rfl, rfl⟩ := hy
      rw [mk_mul_mk]
      exact Submodule.subset_span ⟨_, _, degree_stack D D', rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

instance instGradedMonoid : SetLike.GradedMonoid
    (JacobiModule.degreePart R
      (fun D : JacobiDiagram (Skeleton.strands m) C => D.HasNoClosedComponent)) where
  one_mem := Submodule.subset_span ⟨bare m C, _, by simp [degree, bare], rfl⟩
  mul_mem _ _ _ _ := mul_mem_degreePart

end JacobiSpace

end

end Canon.FiniteType
