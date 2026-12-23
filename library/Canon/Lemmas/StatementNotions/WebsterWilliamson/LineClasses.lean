import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClassHomotopy
import Canon.Lemmas.StatementNotions.WebsterWilliamson.LineBundle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.LineHomotopy
import Canon.Lemmas.StatementNotions.WebsterWilliamson.TorusPower

/-!
# The class of a tensor product of lines

Isometric families of lines have the same class of degree two, and the class of a tensor product of
lines is the sum of their classes.

## Main results

* `WebsterWilliamson.pullClass_tensorLine`.
-/

universe w

open scoped lp unitInterval
open CategoryTheory TopCat.Sheaf.Microlocal StatementNotions.WebsterWilliamson

noncomputable section

namespace StatementNotions.WebsterWilliamson

attribute [local instance] sheafLinear

variable {k : Type} [CommRing k]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]

/-- Homotopic maps have the same inverse images of classes. -/
theorem pullClass_eq_of_homotopic {X Y : TopCat.{0}} [T2Space X] {f g : C(X, Y)}
    (h : f.Homotopic g) {m : ℤ} (a : CohomologyClass k Y m) :
    pullClass (TopCat.ofHom f) a = pullClass (TopCat.ofHom g) a := by
  obtain ⟨F⟩ := h
  have h := pullClass_cylinderEnd (X := X)
    (TopCat.ofHom ⟨fun z ↦ F (z.2, z.1), by fun_prop⟩ : TopCat.of (X × I) ⟶ Y) a 0 1
  rwa [show cylinderEnd X 0 ≫ _ = TopCat.ofHom f from
      ConcreteCategory.hom_ext _ _ fun x ↦ F.apply_zero x,
    show cylinderEnd X 1 ≫ _ = TopCat.ofHom g from
      ConcreteCategory.hom_ext _ _ fun x ↦ F.apply_one x] at h

/-- Inverse images of differences of classes. -/
theorem pullClass_sub {X Y : TopCat.{0}} (f : X ⟶ Y) {m : ℤ} (a b : CohomologyClass k Y m) :
    pullClass f (a - b) = pullClass f a - pullClass f b :=
  (transportLinear k (inverseImagePlus k f) (pullConstantIso f) m).map_sub a b

/-- If the classes of degree zero of a space with an Euler class are scalars, so are those of its
quotient. -/
theorem HasEulerClass.exists_smul_oneClass {P X : TopCat.{0}} {p : P ⟶ X}
    {c : CohomologyClass k X 2} (h : HasEulerClass p c)
    (hP : ∀ b : CohomologyClass k P 0, ∃ r : k, r • oneClass k P = b) (b : CohomologyClass k X 0) :
    ∃ r : k, r • oneClass k X = b := by
  obtain ⟨r, hr⟩ := hP (pullClass p b)
  refine ⟨r, ?_⟩
  obtain ⟨y, hy⟩ := h.exists_comp (m := -2) (by norm_num) (a := b + (-r) • oneClass k X) (by
    rw [pullClass_add, pullClass_smul, pullClass_one, ← hr, ← add_smul, add_neg_cancel, zero_smul])
  rw [cohomologyClass_eq_zero_of_neg (by norm_num) y, ShiftedHom.zero_comp, neg_smul,
    add_neg_eq_zero] at hy
  exact hy.symm

/-- If the classes of degree zero are scalars, then two classes of degree two with the same inverse
image differ by a multiple of the Euler class. -/
theorem HasEulerClass.exists_eq_smul_add {P X : TopCat.{0}} {p : P ⟶ X}
    {c : CohomologyClass k X 2} (h : HasEulerClass p c)
    (hX : ∀ b : CohomologyClass k X 0, ∃ r : k, r • oneClass k X = b) {a b : CohomologyClass k X 2}
    (hab : pullClass p a = pullClass p b) : ∃ r : k, a = r • c + b := by
  obtain ⟨y, hy⟩ := h.exists_comp (add_zero 2) (a := a - b) (by rw [pullClass_sub, hab, sub_self])
  obtain ⟨r, rfl⟩ := hX y
  exact ⟨r, sub_eq_iff_eq_add.1 (hy.trans (smul_oneClass_comp r c))⟩

end StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

/-- The projective space is an open quotient of the unit vectors. -/
theorem UnitVector.isOpenQuotientMap_line : IsOpenQuotientMap UnitVector.line :=
  isFreeQuotient_line.isOpenQuotientMap

/-- The unit sphere of Hilbert space is contractible. -/
instance : ContractibleSpace UnitVector :=
  let h : {v : Fin 1 → ℓ²(ℕ, ℂ) // Orthonormal ℂ v} ≃ₜ UnitVector :=
    { toFun := fun v ↦ ⟨v.1 0, v.2.1 0⟩
      invFun := fun ξ ↦ ⟨fun _ ↦ ξ.1, fun _ ↦ ξ.2, fun i j h ↦ (h (Subsingleton.elim i j)).elim⟩
      left_inv := fun v ↦ Subtype.ext (funext fun i ↦ congrArg v.1 (Subsingleton.elim 0 i))
      right_inv := fun _ ↦ rfl
      continuous_toFun := ((continuous_apply 0).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_pi fun _ ↦ UnitVector.continuous_val).subtype_mk _ }
  h.symm.contractibleSpace

/-- The tensor product of lines. -/
theorem exists_tensorLine : ∃ μ : C(Line × Line, Line),
    ∀ u v : UnitVector, μ (u.line, v.line) = (UnitVector.tensor (u, v)).line := by
  obtain ⟨μ, hμ⟩ := exists_lineMap
    (UnitVector.isOpenQuotientMap_line.prodMap UnitVector.isOpenQuotientMap_line)
    UnitVector.tensor fun y y' h ↦ by
      obtain ⟨u, v⟩ := y
      obtain ⟨u', v'⟩ := y'
      obtain ⟨hu, hv⟩ := Prod.mk.inj h
      obtain ⟨c, rfl⟩ := (UnitVector.line_eq_iff u u').1 hu
      obtain ⟨d, rfl⟩ := (UnitVector.line_eq_iff v v').1 hv
      exact ⟨c * d, UnitVector.tensor_smul c d u v⟩
  exact ⟨μ, fun u v ↦ hμ (u, v)⟩

/-- The tensor product of lines. -/
def tensorLine : C(Line × Line, Line) := exists_tensorLine.choose

/-- The tensor product of the lines of two unit vectors. -/
theorem tensorLine_line (u v : UnitVector) :
    tensorLine (u.line, v.line) = (UnitVector.tensor (u, v)).line :=
  exists_tensorLine.choose_spec u v

/-- Over the unit vectors of the first line, the tensor product of two lines is homotopic to the
second line. -/
theorem homotopic_tensorLine_base :
    (tensorLine.comp (CircleBundle.base (l := (.fst : C(Line × Line, Line))))).Homotopic
      (ContinuousMap.snd.comp CircleBundle.base) := by
  let e : UnitVector × Line ≃ₜ CircleBundle (.fst : C(Line × Line, Line)) :=
    { toFun := fun z ↦ ⟨((z.1.line, z.2), z.1), rfl⟩
      invFun := fun z ↦ (z.1.2, z.1.1.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ Subtype.ext (Prod.ext (Prod.ext z.2 rfl) rfl)
      continuous_toFun := Continuous.subtype_mk (((UnitVector.line.continuous.comp
        continuous_fst).prodMk continuous_snd).prodMk continuous_fst) _
      continuous_invFun := CircleBundle.vector.continuous.prodMk
        (continuous_snd.comp CircleBundle.base.continuous) }
  refine homotopic_of_isometry (e.isOpenQuotientMap.comp
    (IsOpenQuotientMap.id.prodMap UnitVector.isOpenQuotientMap_line)) (u := UnitVector.tensor)
    (v := .snd) (fun z ↦ tensorLine_line z.1 z.2) (fun _ ↦ rfl) fun z z' h ↦ ?_
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (e.injective h)
  obtain ⟨c, hc⟩ := (UnitVector.line_eq_iff z.2 z'.2).1 h₂
  refine ⟨c, ?_, hc⟩
  have h₃ := UnitVector.tensor_smul 1 c z.1 z.2
  rw [one_smul, one_mul, ← hc] at h₃
  exact (congrArg (fun u ↦ UnitVector.tensor (u, z'.2)) h₁.symm).trans h₃

/-- The tensor product with a fixed line is homotopic to the identity. -/
theorem homotopic_tensorLine_single : (tensorLine.comp ((ContinuousMap.id Line).prodMk
    (.const Line (UnitVector.single 0).line))).Homotopic (.id Line) := by
  refine homotopic_of_isometry UnitVector.isOpenQuotientMap_line (u := UnitVector.tensor.comp
    ((ContinuousMap.id _).prodMk (.const _ (UnitVector.single 0)))) (v := .id _)
    (fun u ↦ tensorLine_line u _) (fun _ ↦ rfl) fun u u' h ↦ ?_
  obtain ⟨c, rfl⟩ := (UnitVector.line_eq_iff u u').1 h
  refine ⟨c, ?_, rfl⟩
  have h' := UnitVector.tensor_smul c 1 u (UnitVector.single 0)
  rwa [one_smul, mul_one] at h'

variable {k : Type} [CommRing k]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]
  {x : CohomologyClass k (TopCat.of Line) 2} (hx : HasEulerClass (TopCat.ofHom UnitVector.line) x)
include hx

attribute [local instance] sheafLinear

/-- The classes of degree zero of the space of pairs of lines are scalars. -/
theorem exists_smul_oneClass_lineProd (b : CohomologyClass k (TopCat.of (Line × Line)) 0) :
    ∃ r : k, r • oneClass k _ = b := by
  let l : C(TopCat.of (Line × Line), Line) := .fst
  let m : C(TopCat.of (CircleBundle l), Line) := ContinuousMap.snd.comp CircleBundle.base
  let h : CircleBundle m ≃ₜ UnitVector × UnitVector :=
    { toFun := fun z ↦ (z.1.1.1.2, z.1.2)
      invFun := fun z ↦ ⟨(⟨((z.1.line, z.2.line), z.1), rfl⟩, z.2), rfl⟩
      left_inv := fun z ↦ Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (Prod.ext z.1.1.2 z.2) rfl))
        rfl)
      right_inv := fun _ ↦ rfl
      continuous_toFun := (CircleBundle.vector.continuous.comp CircleBundle.base.continuous).prodMk
        CircleBundle.vector.continuous
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _)
          continuous_snd) _
        exact ((UnitVector.line.continuous.comp continuous_fst).prodMk
          (UnitVector.line.continuous.comp continuous_snd)).prodMk continuous_fst }
  have : ContractibleSpace (CircleBundle m) := h.contractibleSpace
  exact (hasEulerClass_circleProj l hx).exists_smul_oneClass
    ((hasEulerClass_circleProj m hx).exists_smul_oneClass
      (bijective_smul_oneClass isIso_unit_toPoint).2) b

/-- The class of a tensor product of lines is the class of the second line and a multiple of that of
the first one. -/
theorem exists_pullClass_tensorLine : ∃ r : k, pullClass (TopCat.ofHom tensorLine) x =
    r • pullClass (X := TopCat.of (Line × Line)) (TopCat.ofHom .fst) x +
      pullClass (X := TopCat.of (Line × Line)) (TopCat.ofHom .snd) x := by
  refine HasEulerClass.exists_eq_smul_add (X := TopCat.of (Line × Line))
    (hasEulerClass_circleProj (X := TopCat.of (Line × Line)) _ hx)
    (exists_smul_oneClass_lineProd hx) ?_
  rw [← pullClass_comp, ← pullClass_comp]
  exact pullClass_eq_of_homotopic (X := TopCat.of (CircleBundle (.fst : C(Line × Line, Line))))
    (Y := TopCat.of Line) homotopic_tensorLine_base x

/-- **The class of a tensor product of lines** is the sum of their classes. -/
theorem pullClass_tensorLine : pullClass (TopCat.ofHom tensorLine) x =
    pullClass (X := TopCat.of (Line × Line)) (TopCat.ofHom .fst) x +
      pullClass (X := TopCat.of (Line × Line)) (TopCat.ofHom .snd) x := by
  have h := exists_pullClass_tensorLine hx
  obtain ⟨r, hr⟩ := h
  let i : TopCat.of Line ⟶ TopCat.of (Line × Line) :=
    TopCat.ofHom ((ContinuousMap.id Line).prodMk (.const Line (UnitVector.single 0).line))
  have h₁ : pullClass (i ≫ TopCat.ofHom tensorLine) x = x := (pullClass_eq_of_homotopic
    (X := TopCat.of Line) (Y := TopCat.of Line) homotopic_tensorLine_single x).trans
      (pullClass_id x)
  have h₂ : pullClass (i ≫ TopCat.ofHom .snd) x = 0 :=
    pullClass_const (UnitVector.single 0).line (fun _ ↦ rfl) two_ne_zero x
  have h₃ : pullClass (i ≫ TopCat.ofHom .fst) x = x := pullClass_id x
  have h₄ : x = r • x + 0 := (h₁.symm.trans (pullClass_comp i _ x)).trans
    ((congrArg (pullClass i) hr).trans ((pullClass_add i _ _).trans (congrArg₂ (· + ·)
      ((pullClass_smul i r _).trans (congrArg (r • ·) ((pullClass_comp i _ x).symm.trans h₃)))
        ((pullClass_comp i _ x).symm.trans h₂))))
  exact hr.trans (congrArg (· + _) ((pullClass_smul _ r x).symm.trans
    (congrArg (pullClass _) (h₄.trans (add_zero _)).symm)))

end WebsterWilliamson
