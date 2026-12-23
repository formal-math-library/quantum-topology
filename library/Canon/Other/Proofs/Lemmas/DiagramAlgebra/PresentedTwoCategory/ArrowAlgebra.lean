import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Congruence
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.Diagrams

/-!
# The algebra of all 2-arrows with a given rightmost object

With the rightmost object fixed, the classes of diagrams between all pairs of paths act on the
product of all spaces of 2-arrows by stacking. The identities of the paths become orthogonal
idempotents of one algebra and every slice an element of it, so calculations modulo the relations
become calculations in a ring, without conditions on boundaries.

## Main statements

* `Canon.TwoPresentation.congr_iff_toArrows`: congruence of diagrams is equality in this algebra.
-/

noncomputable section

namespace Canon

universe w

namespace TwoPresentation

open GradedTwoQuiver MulOpposite

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  (S : TwoPresentation.{w} k L X Γ) (lam : X)

/-- The product of the spaces of combinations of diagrams between all pairs of paths. -/
abbrev DiagramSpace : Type _ := (p : List L × List L) → S.quiver.diagrams k p.1 p.2

/-- The families of combinations all of which vanish. -/
def relationSpace : Submodule k S.DiagramSpace :=
  Submodule.pi Set.univ fun p => (S.relations lam p.1 p.2).submoduleOf _

/-- The algebra in which 2-arrows with the given rightmost object are multiplied. -/
abbrev Arrows : Type _ := (Module.End k (S.DiagramSpace ⧸ S.relationSpace lam))ᵐᵒᵖ

variable {S lam}

lemma mem_relationSpace {f : S.DiagramSpace} :
    f ∈ S.relationSpace lam ↔
      ∀ p, (f p : S.quiver.DiagramAlgebra k) ∈ S.relations lam p.1 p.2 := by
  simp [relationSpace, Submodule.submoduleOf]

open scoped Classical in
/-- Stacking a typed combination on all combinations ending at its bottom path. -/
def stack {x y : List L} (a : S.quiver.diagrams k x y) : S.DiagramSpace →ₗ[k] S.DiagramSpace :=
  LinearMap.pi fun p =>
    if h : y = p.2 then
      ((LinearMap.mulRight k (a : S.quiver.DiagramAlgebra k)).restrict fun _ hb =>
        mul_mem_diagrams hb (h ▸ a.2)) ∘ₗ LinearMap.proj (p.1, x)
    else 0

open scoped Classical in
lemma coe_stack_apply {x y : List L} (a : S.quiver.diagrams k x y) (f : S.DiagramSpace)
    (p : List L × List L) :
    (stack a f p : S.quiver.DiagramAlgebra k) =
      if y = p.2 then (f (p.1, x) : S.quiver.DiagramAlgebra k) * a else 0 := by
  simp only [stack, LinearMap.pi_apply]
  split_ifs <;> rfl

lemma stack_mem_relationSpace {x y : List L} (a : S.quiver.diagrams k x y) :
    S.relationSpace lam ≤ (S.relationSpace lam).comap (stack a) := fun f hf => by
  rw [Submodule.mem_comap, mem_relationSpace]
  intro p
  rw [coe_stack_apply]
  split_ifs with h
  · exact mul_mem_relations_right (mem_relationSpace.1 hf (p.1, x)) (h ▸ a.2)
  · exact Submodule.zero_mem _

variable (S lam) in
/-- The element of the algebra of 2-arrows given by a combination of diagrams from `x` to `y`. -/
def arrow (x y : List L) : S.quiver.diagrams k x y →ₗ[k] S.Arrows lam where
  toFun a := op (Submodule.mapQ _ _ (stack a) (stack_mem_relationSpace a))
  map_add' a b := by
    apply unop_injective
    refine Submodule.linearMap_qext _ (LinearMap.ext fun f => ?_)
    simp only [unop_op, unop_add, LinearMap.add_comp, LinearMap.comp_apply,
      Submodule.mkQ_apply, LinearMap.add_apply, Submodule.mapQ_apply, ← Submodule.Quotient.mk_add]
    congr 1
    funext p
    apply Subtype.ext
    simp only [Pi.add_apply, Submodule.coe_add, coe_stack_apply, mul_add]
    split_ifs <;> simp
  map_smul' c a := by
    apply unop_injective
    refine Submodule.linearMap_qext _ (LinearMap.ext fun f => ?_)
    simp only [unop_op, unop_smul, RingHom.id_apply, LinearMap.smul_comp, LinearMap.comp_apply,
      Submodule.mkQ_apply, LinearMap.smul_apply, Submodule.mapQ_apply,
      ← Submodule.Quotient.mk_smul]
    congr 1
    funext p
    apply Subtype.ext
    simp only [Pi.smul_apply, Submodule.coe_smul, coe_stack_apply]
    split_ifs <;> simp

/-- Composable elements multiply by stacking. -/
lemma arrow_mul {x y z : List L} (a : S.quiver.diagrams k x y) (b : S.quiver.diagrams k y z) :
    S.arrow lam x y a * S.arrow lam y z b =
      S.arrow lam x z ⟨a.1 * b.1, mul_mem_diagrams a.2 b.2⟩ := by
  classical
  apply unop_injective
  refine Submodule.linearMap_qext _ (LinearMap.ext fun f => ?_)
  simp only [arrow, LinearMap.coe_mk, AddHom.coe_mk, unop_mul, unop_op, LinearMap.comp_apply,
    Module.End.mul_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
  congr 1
  funext p
  apply Subtype.ext
  simp only [coe_stack_apply]
  split_ifs with h
  · simp [mul_assoc]
  · simp

/-- An element vanishes exactly when the combination is a relation. -/
lemma arrow_eq_zero_iff {x y : List L} {a : S.quiver.diagrams k x y} :
    S.arrow lam x y a = 0 ↔ (a : S.quiver.DiagramAlgebra k) ∈ S.relations lam x y := by
  classical
  constructor
  · intro h
    have h' := LinearMap.congr_fun (congrArg unop h)
      (Submodule.Quotient.mk (Pi.single (x, x) ⟨1, one_mem_diagrams x⟩))
    simp only [arrow, LinearMap.coe_mk, AddHom.coe_mk, unop_op, Submodule.mapQ_apply, unop_zero,
      LinearMap.zero_apply] at h'
    simpa [coe_stack_apply] using
      mem_relationSpace.1 ((Submodule.Quotient.mk_eq_zero _).1 h') (x, y)
  · intro h
    apply unop_injective
    refine Submodule.linearMap_qext _ (LinearMap.ext fun f => ?_)
    simp only [arrow, LinearMap.coe_mk, AddHom.coe_mk, unop_op, LinearMap.comp_apply,
      Submodule.mkQ_apply, Submodule.mapQ_apply, unop_zero, LinearMap.zero_apply]
    refine (Submodule.Quotient.mk_eq_zero _).2 (mem_relationSpace.2 fun p => ?_)
    rw [coe_stack_apply]
    split_ifs with hy
    · subst hy
      exact mul_mem_relations_left (f (p.1, x)).2 h
    · exact Submodule.zero_mem _

variable (S lam) in
/-- The idempotent of a path. -/
def idArrow (x : List L) : S.Arrows lam :=
  S.arrow lam x x ⟨1, one_mem_diagrams x⟩

variable (S lam) in
/-- The element given by a slice, read between its own boundaries. -/
def sliceArrow (s : S.quiver.Slice) : S.Arrows lam :=
  S.arrow lam s.source s.target
    ⟨S.quiver.slice k s.left s.gen s.right, slice_mem_diagrams _ _ _⟩

variable (S lam) in
/-- A combination of diagrams in the algebra of 2-arrows, an empty diagram being the unit. -/
def toArrows : S.quiver.DiagramAlgebra k →ₐ[k] S.Arrows lam :=
  MonoidAlgebra.lift k (S.Arrows lam) _ (FreeMonoid.lift (S.sliceArrow lam))

@[simp] lemma toArrows_slice (l : List L) (g : S.quiver.Gen) (r : List L) :
    S.toArrows lam (S.quiver.slice k l g r) = S.sliceArrow lam ⟨l, g, r⟩ := by
  simp [toArrows, GradedTwoQuiver.slice, MonoidAlgebra.lift_single]

@[simp] lemma idArrow_mul_self (x : List L) :
    S.idArrow lam x * S.idArrow lam x = S.idArrow lam x := by
  simp [idArrow, arrow_mul]

/-- The identity of the bottom path is absorbed. -/
lemma idArrow_mul_arrow {x y : List L} (a : S.quiver.diagrams k x y) :
    S.idArrow lam x * S.arrow lam x y a = S.arrow lam x y a := by
  simp [idArrow, arrow_mul]

/-- The identity of the top path is absorbed. -/
lemma arrow_mul_idArrow {x y : List L} (a : S.quiver.diagrams k x y) :
    S.arrow lam x y a * S.idArrow lam y = S.arrow lam x y a := by
  simp [idArrow, arrow_mul]

@[simp] lemma idArrow_mul_sliceArrow (s : S.quiver.Slice) :
    S.idArrow lam s.source * S.sliceArrow lam s = S.sliceArrow lam s :=
  idArrow_mul_arrow _

@[simp] lemma sliceArrow_mul_idArrow (s : S.quiver.Slice) :
    S.sliceArrow lam s * S.idArrow lam s.target = S.sliceArrow lam s :=
  arrow_mul_idArrow _

/-- Cutting by the identity of the bottom path gives the element of a typed combination. -/
lemma idArrow_mul_toArrows {x y : List L} {a : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.diagrams k x y) :
    S.idArrow lam x * S.toArrows lam a = S.arrow lam x y ⟨a, ha⟩ := by
  have key : ∀ (p : List S.quiver.Slice) (x : List L) (h : IsDiagram x p y),
      S.idArrow lam x * (p.map (S.sliceArrow lam)).prod =
        S.arrow lam x y ⟨_, single_mem_diagrams h⟩ := by
    intro p
    induction p with
    | nil => intro x h; cases h; simp [idArrow]; rfl
    | cons s p ih =>
      intro x h
      obtain ⟨rfl, h⟩ := h
      rw [List.map_cons, List.prod_cons, ← mul_assoc, idArrow_mul_sliceArrow,
        ← sliceArrow_mul_idArrow s, mul_assoc, ih _ h, sliceArrow, arrow_mul]
      congr 1
      exact Subtype.ext (single_cons s p).symm
  suffices ∃ ha' : a ∈ S.quiver.diagrams k x y,
      S.idArrow lam x * S.toArrows lam a = S.arrow lam x y ⟨a, ha'⟩ from this.2
  rw [diagrams, MonoidAlgebra.supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | mem e he =>
    obtain ⟨p, hp, rfl⟩ := he
    refine ⟨single_mem_diagrams hp, (Eq.trans ?_ (key _ x hp)).trans rfl⟩
    simp [toArrows, MonoidAlgebra.lift_single, FreeMonoid.lift_apply]
  | zero => exact ⟨zero_mem _, by simp [show (⟨0, _⟩ : S.quiver.diagrams k x y) = 0 from rfl]⟩
  | add e e' _ _ h h' =>
    refine ⟨add_mem h.1 h'.1, ?_⟩
    rw [map_add, mul_add, h.2, h'.2, ← map_add]
    rfl
  | smul c e _ h =>
    refine ⟨Submodule.smul_mem _ c h.1, ?_⟩
    rw [map_smul, mul_smul_comm, h.2, ← map_smul]
    rfl

/-- Congruence of typed combinations is equality in the algebra of 2-arrows. -/
theorem congr_iff_toArrows {x y : List L} {a b : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.diagrams k x y) (hb : b ∈ S.quiver.diagrams k x y) :
    S.Congr lam x y a b ↔
      S.idArrow lam x * S.toArrows lam a = S.idArrow lam x * S.toArrows lam b := by
  rw [idArrow_mul_toArrows ha, idArrow_mul_toArrows hb, ← sub_eq_zero (a := S.arrow lam x y _),
    ← map_sub, arrow_eq_zero_iff]
  rfl

/-- A congruence becomes an equality, strands being added on both sides. -/
lemma Congr.toArrows_whisker {x y : List L} {a b : S.quiver.DiagramAlgebra k} {u v : List L}
    (h : S.Congr (lam + S.quiver.pathWeight v) x y a b)
    (ha : a ∈ S.quiver.diagrams k x y) (hb : b ∈ S.quiver.diagrams k x y) :
    S.idArrow lam (u ++ x ++ v) * S.toArrows lam (S.quiver.whisker k u v a) =
      S.idArrow lam (u ++ x ++ v) * S.toArrows lam (S.quiver.whisker k u v b) :=
  (congr_iff_toArrows (whisker_mem_diagrams u v ha) (whisker_mem_diagrams u v hb)).1
    (h.whisker u v)

end TwoPresentation

end Canon

end
