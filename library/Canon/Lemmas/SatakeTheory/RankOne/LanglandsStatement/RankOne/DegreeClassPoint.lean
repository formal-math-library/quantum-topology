import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Jacobian.GroupObj
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Jacobian.Translation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.AbelJacobiDegree

/-!
# Points of the Jacobian of classes of any degree

On a pointed curve `(X, x)` a class of degree `d` on the fibres of `X × S` gives an `S`-point of
the Jacobian, that of its twist by `-d` times `x`.  This is additive in the class and commutes
with base change; at the class of a point `y` it is the Abel–Jacobi map `y ↦ O(y - x)`.

See more: Milne, Jacobian Varieties, §1–2.

## Main definitions and results

* `AlgebraicGeometry.Autoduality.IsDegreeClass`;
* `AlgebraicGeometry.Autoduality.degreePoint`, `degreePoint_mul`, `comp_degreePoint`;
* `AlgebraicGeometry.Autoduality.curveMap`, `nonempty_tensor_curveMap_iso`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open ClassicalLanglands.Picard
open scoped MonObj

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Autoduality

open SatakeTheory.RankOne _root_.AlgebraicGeometry
open AlgebraicGeometry.Scheme.LineClass (along along_along along_mul along_one)

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  {S T : Over (Spec (CommRingCat.of k))}

/-- A class on `X × S` is that of a bundle of degree `d` on the fibres. -/
def IsDegreeClass (c : (X ⊗ S).left.LineClass) (d : ℤ) : Prop :=
  ∃ L hL, Scheme.LineClass.mk L hL = c ∧ HasFibreDegree L d

namespace IsDegreeClass

variable {c c' : (X ⊗ S).left.LineClass} {d e : ℤ}

omit [IsAlgClosed k] in
/-- Every bundle of the class has the degree. -/
theorem hasFibreDegree (h : IsDegreeClass c d) {L : (X ⊗ S).left.Modules} {hL : L.IsInvertible}
    (e : Scheme.LineClass.mk L hL = c) : HasFibreDegree L d := by
  obtain ⟨M, hM, rfl, hd⟩ := h
  exact hd.of_iso (Scheme.LineClass.mk_eq_mk_iff.1 e).some.symm

omit [IsAlgClosed k] in
/-- Degrees are kept by base change. -/
theorem along (h : IsDegreeClass c d) (f : T ⟶ S) :
    IsDegreeClass (Scheme.LineClass.along (X ◁ f) c) d := by
  obtain ⟨M, hM, rfl, hd⟩ := h
  exact ⟨_, hM.pullback _, rfl, hd.pullback f⟩

variable [IsSmoothProjectiveCurve X.hom]

/-- Degrees add in products. -/
theorem mul (h : IsDegreeClass c d) (h' : IsDegreeClass c' e) :
    IsDegreeClass (c * c') (d + e) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨M, hM, rfl, hd⟩ := h
  obtain ⟨M', hM', rfl, he⟩ := h'
  exact ⟨_, hM.tensorObj hM', rfl, hd.tensorObj C he hM hM'⟩

/-- The inverse has the opposite degree. -/
theorem inv (h : IsDegreeClass c d) : IsDegreeClass c⁻¹ (-d) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨M, hM, rfl, hd⟩ := h
  obtain ⟨i⟩ := Scheme.LineClass.mk_eq_one_iff.1
    ((Scheme.LineClass.mk_mul_mk hM hM.dual).symm.trans (Scheme.LineClass.mk_mul_mk_dual hM))
  exact ⟨_, hM.dual, (Scheme.LineClass.inv_mk hM).symm, hd.of_tensorObj_iso_unit C hM hM.dual i⟩

/-- Powers multiply the degree. -/
theorem zpow (h : IsDegreeClass c d) (n : ℤ) : IsDegreeClass (c ^ n) (n * d) := by
  induction n using Int.induction_on with
  | zero =>
    have h₀ := h.mul h.inv
    rwa [mul_inv_cancel, add_neg_cancel, ← zero_mul d, ← zpow_zero c] at h₀
  | succ n ih =>
    rw [zpow_add_one, add_mul, _root_.one_mul]
    exact ih.mul h
  | pred n ih =>
    rw [zpow_sub_one, sub_mul, _root_.one_mul, sub_eq_add_neg]
    exact ih.mul h.inv

end IsDegreeClass

variable [IsSmoothProjectiveCurve X.hom]

/-- The ideal of a graph has degree minus one. -/
theorem isDegreeClass_graphIdealClass (y : S ⟶ X) :
    IsDegreeClass (graphIdealClass y) (-1) := by
  obtain ⟨M, hM, e⟩ := Scheme.LineClass.mk_surjective (graphIdealClass y)⁻¹
  have h : IsDegreeClass (graphIdealClass y)⁻¹ 1 :=
    ⟨M, hM, e, hasFibreDegree_one_of_mul_graphIdealClass_eq_one y ⟨M, hM⟩
      ((congrArg (· * _) e).trans (inv_mul_cancel _))⟩
  simpa only [inv_inv] using h.inv

variable (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)

/-- The twist of a class of degree `d` by `-d` times the point. -/
abbrev degreeShift (d : ℤ) (c : (X ⊗ S).left.LineClass) : (X ⊗ S).left.LineClass :=
  c * graphIdealClass (toUnit S ≫ x) ^ d

/-- The twist has degree zero. -/
theorem IsDegreeClass.degreeShift {c : (X ⊗ S).left.LineClass} {d : ℤ}
    (h : IsDegreeClass c d) : IsDegreeClass (Autoduality.degreeShift x d c) 0 := by
  have := h.mul ((isDegreeClass_graphIdealClass (toUnit S ≫ x)).zpow d)
  rwa [mul_neg, _root_.mul_one, add_neg_cancel] at this

/-- The rigidified class of a class. -/
def rigidClass (c : (X ⊗ S).left.LineClass) : (rigidifiedPicard x).obj (op S) :=
  Quotient.lift (classOf x (surjective_app_snd_left x))
    (fun L L' h => (show Nonempty (L.1 ≅ L'.1) from h).elim fun e =>
    classOf_eq_of_iso x (surjective_app_snd_left x) e) c

theorem rigidClass_mk {L : (X ⊗ S).left.Modules} (hL : L.IsInvertible) :
    rigidClass x (Scheme.LineClass.mk L hL) = classOf x (surjective_app_snd_left x) ⟨L, hL⟩ :=
  rfl

variable {x} {J : Over (Spec (CommRingCat.of k))}
  (r : (picardDegreeFunctor x 0).RepresentableBy J)

/-- The point of the Jacobian of a class of degree zero. -/
def classPoint (c : (X ⊗ S).left.LineClass) (h : IsDegreeClass c 0) : S ⟶ J :=
  r.homEquiv.symm ⟨rigidClass x c, by
    obtain ⟨M, hM, rfl, hd⟩ := h
    exact (exists_hasFibreDegree_classOf_iff x (surjective_app_snd_left x) ⟨M, hM⟩ 0).2 hd⟩

theorem homEquiv_classPoint (c : (X ⊗ S).left.LineClass) (h : IsDegreeClass c 0) :
    (r.homEquiv (classPoint r c h)).1 = rigidClass x c :=
  congrArg Subtype.val (r.homEquiv.apply_symm_apply _)

/-- The point of a class commutes with base change. -/
theorem comp_classPoint (f : T ⟶ S) (c : (X ⊗ S).left.LineClass) (h : IsDegreeClass c 0) :
    f ≫ classPoint r c h = classPoint r (along (X ◁ f) c) (h.along f) := by
  refine r.homEquiv.injective (Subtype.ext ?_)
  rw [r.homEquiv_comp, homEquiv_classPoint]
  refine (congrArg ((rigidifiedPicard x).map f.op) (homEquiv_classPoint r c h)).trans ?_
  obtain ⟨M, hM, rfl⟩ := Scheme.LineClass.mk_surjective c
  exact (classOf_pullback x (surjective_app_snd_left x) f ⟨M, hM⟩).symm

/-- The point of a product of classes is the product of the points. -/
theorem classPoint_mul (C : TwoChartCover X.hom) {c c' : (X ⊗ S).left.LineClass}
    (h : IsDegreeClass c 0) (h' : IsDegreeClass c' 0) (hcc : IsDegreeClass (c * c') 0) :
    letI := jacobianGrpObj C x r
    classPoint r (c * c') hcc = classPoint r c h * classPoint r c' h' := by
  let := jacobianGrpObj C x r
  refine r.homEquiv.injective (Subtype.ext ?_)
  rw [homEquiv_mul, homEquiv_classPoint, homEquiv_classPoint, homEquiv_classPoint]
  obtain ⟨M, hM, rfl⟩ := Scheme.LineClass.mk_surjective c
  obtain ⟨M', hM', rfl⟩ := Scheme.LineClass.mk_surjective c'
  exact classOf_tensorObj x (surjective_app_snd_left x) ⟨M, hM⟩ ⟨M', hM'⟩

/-- The point of the Jacobian of a class of degree `d`. -/
def degreePoint {d : ℤ} (c : (X ⊗ S).left.LineClass) (h : IsDegreeClass c d) : S ⟶ J :=
  classPoint r (degreeShift x d c) (h.degreeShift x)

/-- The point of a class of degree `d` commutes with base change. -/
theorem comp_degreePoint {d : ℤ} (f : T ⟶ S) (c : (X ⊗ S).left.LineClass)
    (h : IsDegreeClass c d) :
    f ≫ degreePoint r c h = degreePoint r (along (X ◁ f) c) (h.along f) := by
  refine (comp_classPoint r f _ _).trans ?_
  congr 1
  refine (along_mul _ _ _).trans (congrArg (_ * ·) ((map_zpow _ _ d).trans (congrArg (· ^ d) ?_)))
  refine (along_graphIdealClass f _).trans (congrArg graphIdealClass ?_)
  rw [← Category.assoc, toUnit_unique (f ≫ toUnit S)]

/-- **The point of a class of degree `d` is additive.** -/
theorem degreePoint_mul (C : TwoChartCover X.hom) {d e : ℤ} {c c' : (X ⊗ S).left.LineClass}
    (h : IsDegreeClass c d) (h' : IsDegreeClass c' e) :
    letI := jacobianGrpObj C x r
    degreePoint r (c * c') (h.mul h') = degreePoint r c h * degreePoint r c' h' := by
  refine Eq.trans ?_ (classPoint_mul r C (h.degreeShift x) (h'.degreeShift x)
    ((h.degreeShift x).mul (h'.degreeShift x)))
  unfold degreePoint
  congr 1
  simp only [degreeShift, zpow_add, _root_.mul_mul_mul_comm]

/-- The map `y ↦ O(y - x)` of the curve to its Jacobian. -/
def curveMap : X ⟶ J :=
  degreePoint r (d := 1) (graphIdealClass (𝟙 X))⁻¹
    (by simpa only [neg_neg] using (isDegreeClass_graphIdealClass (𝟙 X)).inv)

/-- The point of the class of a point of the curve is its image under the map. -/
theorem degreePoint_eq_comp_curveMap (y : S ⟶ X) {c : (X ⊗ S).left.LineClass}
    (h : IsDegreeClass c 1) (hc : c * graphIdealClass y = 1) :
    degreePoint r c h = y ≫ curveMap r := by
  refine Eq.trans ?_ (comp_degreePoint r y _ _).symm
  congr 1
  refine Eq.trans ?_ (map_inv (Scheme.LineClass.pullback _) _).symm
  change c = (along (X ◁ y) (graphIdealClass (𝟙 X)))⁻¹
  rw [along_graphIdealClass, Category.comp_id, eq_inv_iff_mul_eq_one]
  exact hc

/-- **At a rational point `y` the map is the class of `O(y - x)`.** -/
theorem nonempty_tensor_curveMap_iso {U : RigidifiedLineBundle x J}
    (hU : (r.homEquiv (𝟙 J)).1 = Quotient.mk'' U)
    (y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) :
    Nonempty (Scheme.Modules.tensorObj
        ((Scheme.Modules.pullback (X ◁ (y ≫ curveMap r)).left).obj U.bundle.1)
        (Scheme.Modules.idealModule (lift y (𝟙 (𝟙_ _))).left) ≅
      Scheme.Modules.idealModule (lift x (𝟙 (𝟙_ _))).left) := by
  obtain ⟨M, hM, e⟩ := Scheme.LineClass.mk_surjective ((graphIdealClass y)⁻¹ * graphIdealClass x)
  have hd : IsDegreeClass (graphIdealClass y)⁻¹ 1 := by
    simpa only [neg_neg] using (isDegreeClass_graphIdealClass y).inv
  have hy : (r.homEquiv (y ≫ curveMap r)).1 =
      classOf x (surjective_app_snd_left x) ⟨M, hM⟩ := by
    rw [← degreePoint_eq_comp_curveMap r y hd (inv_mul_cancel _)]
    refine (homEquiv_classPoint r _ _).trans (Eq.trans ?_ (rigidClass_mk x hM))
    rw [e, degreeShift, zpow_one, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  have hs : Nonempty ((Scheme.Modules.pullback
      (sectionAlong x (𝟙_ (Over (Spec (CommRingCat.of k))))).left).obj M ≅
        SheafOfModules.unit _) :=
    have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    Scheme.LineClass.mk_eq_one_iff.1
      (Scheme.LineClass.eq_one_of_subsingleton (Scheme.LineClass.mk _ (hM.pullback _)))
  obtain ⟨ρ⟩ := hs
  let R : RigidifiedLineBundle x _ := ⟨⟨M, hM⟩, ρ⟩
  rw [homEquiv_eq_mk_pullback x r hU] at hy
  obtain ⟨i, -⟩ := Quotient.exact (s := RigidifiedLineBundle.setoid x _)
    (hy.trans (classOf_bundle x (surjective_app_snd_left x) R))
  suffices h : Scheme.LineClass.mk _ ((U.pullback (y ≫ curveMap r)).bundle.2) * graphIdealClass y =
      graphIdealClass x from Scheme.LineClass.mk_eq_mk_iff.1 h
  rw [(Scheme.LineClass.mk_eq_mk_iff (hM := hM)).2 ⟨i⟩, e]
  exact (mul_right_comm _ _ _).trans ((congrArg (· * _) (inv_mul_cancel _)).trans
    (_root_.one_mul _))

end SatakeTheory.RankOne.AlgebraicGeometry.Autoduality
