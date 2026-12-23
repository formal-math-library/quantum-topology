/-
The homotopy groups of the classifying space of the Brauer–Picard 2-group.
-/
import Canon.Lemmas.TensorCat.Picard.Nerve.Homotopy
import Canon.Lemmas.TensorCat.Picard.Nerve.Kan
import Canon.Lemmas.TensorCat.Picard.UnitAutomorphisms
import Canon.TensorCat.Picard.BrauerPicardGroup
import Canon.TensorCat.Picard.ClassifyingSpace

/-!
# The homotopy type of the classifying space of the Brauer–Picard 2-group

* `TensorCat.pi_brauerPicardSSet`: the homotopy groups of the nerve, at every vertex.
* `TensorCat.pi_brauerPicardSpace`: the classifying space `BBrPic(C)` of a fusion category is
  connected, its fundamental group is the Brauer–Picard group, its second homotopy group is that of
  the invertible objects of the Drinfeld centre, its third one is the group of units of the field,
  and the higher ones vanish.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory EquivClassCat

open scoped Topology

universe w

variable {k : Type w} [Field k] (C : FinTensorCat.{w, w, w + 1} k)

variable {C} in
/-- The class of an object of the Brauer–Picard categorical group. -/
private def objectClass (x : Skeleton (invertible C).FullSubcategory) : BrauerPicardClasses k C :=
  Quot.lift
    (fun X : (invertible C).FullSubcategory => BrauerPicardClasses.mk ⟨X.obj.as, X.property⟩)
    (fun _ _ ⟨e⟩ => Quot.sound ⟨rep e.hom.hom, Class.rep_isEquivalence e.hom.hom⟩) x

/-- The classes of the objects of the Brauer–Picard categorical group are the Brauer–Picard
classes, and the tensor product is the product of the classes. -/
theorem nonempty_skeleton_mulEquiv_brauerPicardClasses :
    letI := BrauerPicardClasses.group (k := k) (C := C)
    Nonempty (Skeleton (invertible C).FullSubcategory ≃* BrauerPicardClasses k C) := by
  let := BrauerPicardClasses.group (k := k) (C := C)
  have hval (X : (invertible C).FullSubcategory) :
      ((objectClass (toSkeleton X)).toUnit : Skeleton (EquivClassCat C C)) = toSkeleton X.obj := rfl
  have hmul (a b : BrauerPicardClasses k C) : (a * b).toUnit = a.toUnit * b.toUnit :=
    (Equiv.ofBijective _ BrauerPicardClasses.toUnit_bijective).apply_symm_apply _
  refine ⟨MulEquiv.mk (Equiv.ofBijective objectClass ⟨fun x y h => ?_, fun M => ?_⟩) fun x y => ?_⟩
  · obtain ⟨X, rfl⟩ : ∃ X, toSkeleton X = x := _root_.Quotient.exists_rep x
    obtain ⟨Y, rfl⟩ : ∃ Y, toSkeleton Y = y := _root_.Quotient.exists_rep y
    obtain ⟨e⟩ : Nonempty (X.obj ≅ Y.obj) := _root_.Quotient.exact
      ((hval X).symm.trans ((congrArg (fun a => a.toUnit.val) h).trans (hval Y)))
    exact _root_.Quotient.sound ⟨(invertible C).isoMk e⟩
  · obtain ⟨M, rfl⟩ := Quot.exists_rep M
    exact ⟨toSkeleton ⟨⟨M.1⟩, M.2⟩, rfl⟩
  · obtain ⟨X, rfl⟩ : ∃ X, toSkeleton X = x := _root_.Quotient.exists_rep x
    obtain ⟨Y, rfl⟩ : ∃ Y, toSkeleton Y = y := _root_.Quotient.exists_rep y
    refine BrauerPicardClasses.toUnit_bijective.1 (Units.ext ?_)
    calc (objectClass (toSkeleton X * toSkeleton Y)).toUnit.val
        = (objectClass (toSkeleton (X ⊗ Y))).toUnit.val := by rw [Skeleton.toSkeleton_tensorObj]
      _ = toSkeleton X.obj * toSkeleton Y.obj := Skeleton.toSkeleton_tensorObj X.obj Y.obj
      _ = (objectClass (toSkeleton X) * objectClass (toSkeleton Y)).toUnit.val := by
        rw [hmul, Units.val_mul, hval, hval]

attribute [local instance] BrauerPicardClasses.group in
/-- **The homotopy groups of the nerve of the Brauer–Picard 2-group** of a fusion category `C`,
whichever vertex is taken as base point: the nerve is connected, `π₁` is the Brauer–Picard group,
`π₂` the group of invertible objects of the Drinfeld centre of `C`, `π₃` the group of units of the
field, and the higher ones vanish. -/
theorem pi_brauerPicardSSet [IsAlgClosed k] [Simple (𝟙_ C.carrier)]
    (v : (brauerPicardSSet C).obj (Opposite.op (SimplexCategory.mk 0))) :
    PathConnectedSpace (SSet.toTop.obj (brauerPicardSSet C)) ∧
      Nonempty (π_ 1 (SSet.toTop.obj (brauerPicardSSet C)) (SSet.realizationPoint v) ≃*
        BrauerPicardClasses k C) ∧
      Nonempty (π_ 2 (SSet.toTop.obj (brauerPicardSSet C)) (SSet.realizationPoint v) ≃*
        (Skeleton (DrinfeldCenter C.carrier))ˣ) ∧
      Nonempty (π_ 3 (SSet.toTop.obj (brauerPicardSSet C)) (SSet.realizationPoint v) ≃* kˣ) ∧
      ∀ n, 4 ≤ n →
        Subsingleton (π_ n (SSet.toTop.obj (brauerPicardSSet C)) (SSet.realizationPoint v)) := by
  have hK : SSet.KanComplex (brauerPicardClass k C).sSet := kanComplex_brauerPicardSSet C
  let d := brauerPicardPresentation C
  obtain ⟨θ, -⟩ := d.exists_isCentreIdentification
  obtain ⟨φ, hφ⟩ := BimodClass.exists_pi_one_equiv v d
  obtain ⟨ψ⟩ := nonempty_skeleton_mulEquiv_brauerPicardClasses C
  exact ⟨SSet.pathConnectedSpace_toTop (v := v) (BimodClass.exists_δ_eq d v),
    ⟨(MulEquiv.mk φ hφ).symm.trans ψ⟩,
    (BimodClass.nonempty_pi_two_mulEquiv _ d).map fun e => e.trans θ.symm,
    BimodClass.nonempty_pi_three_mulEquiv _, fun _ hn => BimodClass.subsingleton_pi_of_four_le _ hn⟩

attribute [local instance] BrauerPicardClasses.group in
/-- **The homotopy groups of the Brauer–Picard space** `BBrPic(C)` of a fusion category `C`: it is
connected, `π₁` is the Brauer–Picard group, `π₂` the group of invertible objects of the Drinfeld
centre of `C`, `π₃` the group of units of the field, and the higher ones vanish. -/
theorem pi_brauerPicardSpace [IsAlgClosed k] [Simple (𝟙_ C.carrier)] :
    PathConnectedSpace (brauerPicardSpace C).right ∧
      Nonempty (π_ 1 (brauerPicardSpace C).right (brauerPicardSpace C).pt ≃*
        BrauerPicardClasses k C) ∧
      Nonempty (π_ 2 (brauerPicardSpace C).right (brauerPicardSpace C).pt ≃*
        (Skeleton (DrinfeldCenter C.carrier))ˣ) ∧
      Nonempty (π_ 3 (brauerPicardSpace C).right (brauerPicardSpace C).pt ≃* kˣ) ∧
      ∀ n, 4 ≤ n → Subsingleton (π_ n (brauerPicardSpace C).right (brauerPicardSpace C).pt) :=
  pi_brauerPicardSSet C (brauerPicardVertex C)

end TensorCat
