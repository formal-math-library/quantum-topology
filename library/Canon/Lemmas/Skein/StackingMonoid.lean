/-
The classes of the relative graphs in `X × [0, 1]` form a monoid under the stacking product, with
the edge along the constant loop as unit, and the relative graph algebra is the monoid algebra of
this monoid.  Used by the tests of the relative graph algebra.
-/
import Canon.Lemmas.Skein.BasePoint
import Canon.Lemmas.Skein.StackingAssoc
import Mathlib.Algebra.MonoidAlgebra.Basic

universe u v

open unitInterval

noncomputable section

namespace Skein

open SikoraGraph CellMap

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ}

/-- The edge along the constant loop is the straight edge. -/
theorem edgeGraph_one_eq_mk_straight (x₀ : X) (n : ℕ) :
    edgeGraph n (1 : FundamentalGroup.Concat X x₀) = Quot.mk _ (RelGraphRep.straight x₀ n) := by
  obtain ⟨F⟩ := homotopic_out_one x₀
  refine RelGraphRep.mk_eq_of_homotopic' (Iso.refl interval) ?_ ?_ ?_
  · intro v
    cases v <;> rfl
  · intro e
    exact ⟨(x₀, 0), (x₀, 1), (Quotient.out (s := Path.Homotopic.setoid x₀ x₀)
        (FundamentalGroup.toPath (1 : FundamentalGroup.Concat X x₀).unop)).prod
          ⟨ContinuousMap.id I, rfl, rfl⟩,
      (Path.refl x₀).prod ⟨ContinuousMap.id I, rfl, rfl⟩,
      ⟨Path.Homotopic.prodHomotopy F (Path.Homotopy.refl _)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · intro l
    exact l.elim

namespace RelGraphIn

/-- The stacking product of classes of relative graphs is associative. -/
theorem stack_assoc (a b c : RelGraphIn X x₀ n) : (a.stack b).stack c = a.stack (b.stack c) := by
  induction a using Quot.ind with
  | mk f =>
    induction b using Quot.ind with
    | mk g =>
      induction c using Quot.ind with
      | mk h => exact RelGraphRep.mk_stack_assoc f g h

/-- The edge along the constant loop is a left unit of the stacking product of classes. -/
theorem edgeGraph_one_stack (a : RelGraphIn X x₀ n) : (edgeGraph n 1).stack a = a := by
  rw [edgeGraph_one_eq_mk_straight]
  induction a using Quot.ind with
  | mk f => exact f.mk_straight_stack

/-- The edge along the constant loop is a right unit of the stacking product of classes. -/
theorem stack_edgeGraph_one (a : RelGraphIn X x₀ n) : a.stack (edgeGraph n 1) = a := by
  rw [edgeGraph_one_eq_mk_straight]
  induction a using Quot.ind with
  | mk f => exact f.mk_stack_straight

/-- The set of relative graphs in `X × [0, 1]` is a monoid under the stacking product, with the
edge along the constant loop as unit. -/
@[reducible]
def monoid : Monoid (RelGraphIn X x₀ n) where
  mul := RelGraphIn.stack
  one := edgeGraph n 1
  mul_assoc := stack_assoc
  one_mul := edgeGraph_one_stack
  mul_one := stack_edgeGraph_one

end RelGraphIn

attribute [local instance] RelGraphIn.monoid

variable (R : Type v) [CommRing R] (n x₀)

/-- The homomorphism from the relative graph algebra to the monoid algebra of the relative graphs
under the stacking product that sends the class of a relative graph to the graph. -/
def relGraphToMonoidAlgebra :
    RelGraphAlgebra X R n x₀ →ₐ[R] MonoidAlgebra R (RelGraphIn X x₀ n) :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun c : RelGraphIn X x₀ n ↦
    MonoidAlgebra.of R (RelGraphIn X x₀ n) c, by
    have hι : ∀ c : RelGraphIn X x₀ n,
        FreeAlgebra.lift R (fun c : RelGraphIn X x₀ n ↦
          MonoidAlgebra.of R (RelGraphIn X x₀ n) c) (FreeAlgebra.ι R c) =
            MonoidAlgebra.of R (RelGraphIn X x₀ n) c :=
      fun c ↦ FreeAlgebra.lift_ι_apply _ _
    rintro p q (⟨f, g, h, hst, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (hι _).trans ((congrArg (MonoidAlgebra.of R (RelGraphIn X x₀ n))
        (RelGraphIn.mk_eq_stack_of_isStackingOf hst)).trans
          (((MonoidAlgebra.of R (RelGraphIn X x₀ n)).map_mul (Quot.mk _ f) (Quot.mk _ g)).trans
            ((congrArg₂ (· * ·) (hι (Quot.mk _ f)) (hι (Quot.mk _ g))).symm.trans
              (map_mul _ _ _).symm)))
    · exact (hι _).trans (((MonoidAlgebra.of R (RelGraphIn X x₀ n)).map_one).trans
        (map_one _).symm)⟩

/-- The homomorphism from the relative graph algebra to the monoid algebra of the classes of
relative graphs sends the class of a relative graph to the basis element of its class. -/
theorem relGraphToMonoidAlgebra_of (c : RelGraphIn X x₀ n) :
    relGraphToMonoidAlgebra x₀ n R (RelGraphAlgebra.of X R n x₀ c) =
      MonoidAlgebra.of R (RelGraphIn X x₀ n) c := by
  rw [relGraphToMonoidAlgebra, RelGraphAlgebra.of, RingQuot.liftAlgHom_mkAlgHom_apply,
    FreeAlgebra.lift_ι_apply]

/-- The class of a relative graph in the relative graph algebra, as a homomorphism from the
monoid of the relative graphs under the stacking product. -/
def relGraphOfHom : RelGraphIn X x₀ n →* RelGraphAlgebra X R n x₀ where
  toFun := RelGraphAlgebra.of X R n x₀
  map_one' := (RingQuot.mkAlgHom_rel R (s := stackRel X R n x₀) (Or.inr ⟨rfl, rfl⟩)).trans
    (map_one _)
  map_mul' a b := by
    induction a using Quot.ind with
    | mk f =>
      induction b using Quot.ind with
      | mk g =>
        exact (RingQuot.mkAlgHom_rel R (s := stackRel X R n x₀)
          (Or.inl ⟨f, g, f.stack g, f.isStackingOf_stack g, rfl, rfl⟩)).trans (map_mul _ _ _)

/-- **The relative graph algebra is the monoid algebra of the relative graphs under the stacking
product**: the isomorphism of algebras that sends the class of a relative graph to the graph. -/
def relGraphEquivMonoidAlgebra :
    RelGraphAlgebra X R n x₀ ≃ₐ[R] MonoidAlgebra R (RelGraphIn X x₀ n) :=
  AlgEquiv.ofAlgHom (relGraphToMonoidAlgebra x₀ n R)
    (MonoidAlgebra.lift R (RelGraphAlgebra X R n x₀) (RelGraphIn X x₀ n) (relGraphOfHom x₀ n R))
    ((MonoidAlgebra.lift R _ (RelGraphIn X x₀ n)).symm.injective <| MonoidHom.ext fun c ↦ by
      change relGraphToMonoidAlgebra x₀ n R (MonoidAlgebra.lift R (RelGraphAlgebra X R n x₀)
        (RelGraphIn X x₀ n) (relGraphOfHom x₀ n R) (MonoidAlgebra.of R (RelGraphIn X x₀ n) c)) =
          MonoidAlgebra.of R (RelGraphIn X x₀ n) c
      rw [MonoidAlgebra.lift_of]
      exact relGraphToMonoidAlgebra_of x₀ n R c)
    (RingQuot.ringQuot_ext' _ _ _ <| FreeAlgebra.hom_ext <| funext fun c ↦ by
      change MonoidAlgebra.lift R (RelGraphAlgebra X R n x₀) (RelGraphIn X x₀ n)
        (relGraphOfHom x₀ n R) (relGraphToMonoidAlgebra x₀ n R (RelGraphAlgebra.of X R n x₀ c)) =
          RelGraphAlgebra.of X R n x₀ c
      rw [relGraphToMonoidAlgebra_of, MonoidAlgebra.lift_of]
      rfl)

/-- The isomorphism of the relative graph algebra with the monoid algebra of the classes of relative
graphs sends the class of a relative graph to the basis element of its class. -/
theorem relGraphEquivMonoidAlgebra_of (c : RelGraphIn X x₀ n) :
    relGraphEquivMonoidAlgebra x₀ n R (RelGraphAlgebra.of X R n x₀ c) =
      MonoidAlgebra.of R (RelGraphIn X x₀ n) c :=
  relGraphToMonoidAlgebra_of x₀ n R c

end Skein

end
