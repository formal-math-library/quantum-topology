import Canon.Lemmas.StatementNotions.ModuliSpace.Cartesian
import Canon.Lemmas.StatementNotions.ModuliSpace.ConstantMap
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.CategoryTheory.Limits.IsLimit

/-!
# Functions up to scaling

The tuples of functions on schemes over a field, with the maps of schemes under which they agree up
to a unit, are the families of points of the quotient of affine space by the multiplicative group.
For single functions there are two points, the classes of `0` and `1`, and every map to a scheme
identifies them.

## Main definitions

* `StatementNotions.ScaledFunction k ι`: the category of these families.
* `StatementNotions.ScaledFunction.toBase`: its projection to schemes.
* `StatementNotions.ScaledFunction.toPoint k ι`: the map to the point.

## Main results

* `StatementNotions.ScaledFunction.isColimitToPoint`: for single functions it is universal.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace StatementNotions

variable {k ι : Type u} [Field k]

/-- The inverse image of functions along a map of schemes over `k`. -/
def pullFunction {S T : Over (Spec (CommRingCat.of k))} (f : S ⟶ T) :
    Γ(T.left, ⊤) →+* Γ(S.left, ⊤) :=
  f.left.appTop.hom

@[simp]
theorem pullFunction_id (S : Over (Spec (CommRingCat.of k))) (s : Γ(S.left, ⊤)) :
    pullFunction (𝟙 S) s = s := by
  simp [pullFunction]

@[simp]
theorem pullFunction_comp {S T U : Over (Spec (CommRingCat.of k))} (f : S ⟶ T) (g : T ⟶ U)
    (s : Γ(U.left, ⊤)) : pullFunction (f ≫ g) s = pullFunction f (pullFunction g s) := by
  rw [pullFunction, Over.comp_left, Scheme.Hom.comp_appTop]
  rfl

variable (k ι) in
/-- A tuple of functions on a scheme over `k`, read up to units. -/
structure ScaledFunction where
  /-- The scheme. -/
  base : Over (Spec (CommRingCat.of k))
  /-- The functions. -/
  val : ι → Γ(base.left, ⊤)

namespace ScaledFunction

/-- A map of schemes under which the functions agree up to a unit. -/
@[ext]
structure Hom (a b : ScaledFunction k ι) where
  /-- The map of schemes. -/
  map : a.base ⟶ b.base
  /-- The unit. -/
  unit : Γ(a.base.left, ⊤)ˣ
  /-- The functions agree up to the unit. -/
  pull_val (i : ι) : pullFunction map (b.val i) = unit * a.val i

instance : Category (ScaledFunction k ι) where
  Hom := Hom
  id a := ⟨𝟙 _, 1, by simp⟩
  comp f g := ⟨f.map ≫ g.map, Units.map (pullFunction f.map).toMonoidHom g.unit * f.unit, by
    simp [f.pull_val, g.pull_val, mul_assoc]⟩
  id_comp f := Hom.ext (Category.id_comp _) (Units.ext (by simp))
  comp_id f := Hom.ext (Category.comp_id _) (Units.ext (by simp))
  assoc f g h := Hom.ext (Category.assoc _ _ _) (Units.ext (by simp [mul_assoc]))

/-- An isomorphism of schemes under which the functions agree. -/
def isoMk {a b : ScaledFunction k ι} (e : a.base ≅ b.base)
    (h : ∀ i, pullFunction e.hom (b.val i) = a.val i) : a ≅ b where
  hom := ⟨e.hom, 1, by simp [h]⟩
  inv := ⟨e.inv, 1, fun i => by rw [← h, ← pullFunction_comp]; simp⟩
  hom_inv_id := Hom.ext e.hom_inv_id
    (Units.ext ((mul_one _).trans (map_one (pullFunction e.hom))))
  inv_hom_id := Hom.ext e.inv_hom_id
    (Units.ext ((mul_one _).trans (map_one (pullFunction e.inv))))

/-- The projection to the schemes. -/
def toBase : ScaledFunction k ι ⥤ Over (Spec (CommRingCat.of k)) where
  obj a := a.base
  map f := f.map

variable (k ι) in
/-- The map of the families to the point. -/
def toPoint : Cocone (toBase (k := k) (ι := ι)) where
  pt := Over.mk (𝟙 _)
  ι :=
    { app := fun a => Over.homMk a.base.hom
      naturality := fun a b f =>
        Over.OverMorphism.ext ((Over.w f.map).trans (Category.comp_id a.base.hom).symm) }

/-- Every map of tuples is cartesian. -/
instance isStronglyCartesian_toBase {a b : ScaledFunction k ι} (f : a ⟶ b) :
    toBase.IsStronglyCartesian (toBase.map f) f :=
  isStronglyCartesian_of_existsUnique f fun d h (g : d.base ⟶ a.base) (hg : g ≫ f.map = h.map) => by
    let v := Units.map (pullFunction g).toMonoidHom f.unit
    have hv (i : ι) : pullFunction g (a.val i) = ↑(v⁻¹ * h.unit) * d.val i := by
      have h₁ := h.pull_val i
      rw [← hg, pullFunction_comp, f.pull_val, map_mul] at h₁
      rw [Units.val_mul, mul_assoc, ← h₁]
      exact (v.inv_mul_cancel_left _).symm
    refine ⟨⟨g, v⁻¹ * h.unit, hv⟩, ⟨rfl, Hom.ext hg (mul_inv_cancel_left v h.unit)⟩, ?_⟩
    rintro χ ⟨rfl, hχ⟩
    exact Hom.ext rfl (eq_inv_mul_of_mul_eq (congrArg Hom.unit hχ))

section Multiples

variable {K : Type u} [Field K] (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k))
  (c : ι → Γ(Spec (CommRingCat.of K), ⊤))

/-- The family over a point with coordinates in the field `K` that has the value `c`. -/
abbrev fieldPoint : ScaledFunction k ι := ⟨Over.mk b, c⟩

/-- The family over the point with value `c`. -/
abbrev point (c : ι → Γ(Spec (CommRingCat.of k), ⊤)) : ScaledFunction k ι := ⟨Over.mk (𝟙 _), c⟩

/-- The family of the multiples of `c`, over the affine line. -/
abbrev multiples : ScaledFunction k ι :=
  ⟨Over.mk (𝔸(PUnit; Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K) ≫ b), fun i =>
    AffineSpace.coord _ ⟨⟩ *
      (𝔸(PUnit; Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K)).appTop (c i)⟩

/-- The multiples of `c` by units, over the open set of the affine line where the coordinate is
invertible. -/
abbrev unitMultiples : ScaledFunction k ι :=
  let A := 𝔸(PUnit; Spec (CommRingCat.of K))
  let j := (A.basicOpen (AffineSpace.coord (Spec (CommRingCat.of K)) PUnit.unit)).ι
  ⟨Over.mk (j ≫ A ↘ Spec (CommRingCat.of K) ≫ b), fun i => j.appTop ((multiples b c).val i)⟩

/-- The multiples by units are a part of the family of all multiples. -/
def unitMultiplesι : unitMultiples b c ⟶ multiples b c where
  map := Over.homMk (Scheme.Opens.ι _)
  unit := 1
  pull_val _ := (one_mul _).symm

variable (K) in
/-- The coordinate is a unit on the open set where it is invertible. -/
theorem isUnit_coord : IsUnit
    ((𝔸(PUnit; Spec (CommRingCat.of K)).basicOpen (AffineSpace.coord _ ⟨⟩)).ι.appTop
      (AffineSpace.coord (Spec (CommRingCat.of K)) PUnit.unit)) := by
  let A := 𝔸(PUnit; Spec (CommRingCat.of K))
  let t := AffineSpace.coord (Spec (CommRingCat.of K)) PUnit.unit
  exact (congrArg IsUnit (ConcreteCategory.congr_hom (A.presheaf.map_comp
    (homOfLE (A.basicOpen_le t)).op (eqToHom (A.basicOpen t).ι_image_top).op) t)).mpr
      ((A.toRingedSpace.isUnit_res_basicOpen t).map (A.basicOpen t).topIso.inv.hom)

/-- The multiples of `c` by units form the constant family with value `c`. -/
def unitMultiplesToPoint : unitMultiples b c ⟶ fieldPoint b c where
  map := Over.homMk (Scheme.Opens.ι _ ≫ 𝔸(PUnit; Spec (CommRingCat.of K)) ↘ Spec (CommRingCat.of K))
    (Category.assoc _ _ _)
  unit := (isUnit_coord K).unit⁻¹
  pull_val i := by
    let A := 𝔸(PUnit; Spec (CommRingCat.of K))
    let j := (A.basicOpen (AffineSpace.coord (Spec (CommRingCat.of K)) PUnit.unit)).ι
    have h : (j ≫ A ↘ Spec (CommRingCat.of K)).appTop (c i) =
        j.appTop ((A ↘ Spec (CommRingCat.of K)).appTop (c i)) := by
      rw [Scheme.Hom.comp_appTop]
      rfl
    have h' : (unitMultiples b c).val i = j.appTop (AffineSpace.coord _ ⟨⟩) *
      j.appTop ((A ↘ Spec (CommRingCat.of K)).appTop (c i)) := map_mul _ _ _
    rw [h', ← mul_assoc]
    refine h.trans ((one_mul _).symm.trans (congrArg (· * _) ?_))
    exact (isUnit_coord K).val_inv_mul.symm

/-- The point `0` is a multiple of `c`. -/
def zeroToMultiples : fieldPoint b 0 ⟶ multiples b c where
  map := Over.homMk (AffineSpace.homOfVector (𝟙 _) fun _ => 0)
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ b) (AffineSpace.homOfVector_over _ _)).trans (Category.id_comp b)))
  unit := 1
  pull_val _ := by
    have h := AffineSpace.homOfVector_appTop_coord (𝟙 (Spec (CommRingCat.of K)))
      (fun _ : PUnit => 0) ⟨⟩
    refine (map_mul (pullFunction _) _ _).trans (Eq.trans ?_ (mul_zero _).symm)
    exact mul_eq_zero_of_left h _

/-- The coordinate is invertible somewhere. -/
theorem nonempty_unitMultiples : Nonempty (unitMultiples b c).base.left := by
  let A := 𝔸(PUnit; Spec (CommRingCat.of K))
  have h := AffineSpace.homOfVector_appTop_coord (𝟙 (Spec (CommRingCat.of K)))
    (fun _ : PUnit => 1) ⟨⟩
  have hne : A.basicOpen (AffineSpace.coord _ ⟨⟩) ≠ ⊥ := fun h' => by
    rw [basicOpen_eq_bot_iff] at h'
    rw [h', map_zero] at h
    exact zero_ne_one h
  obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 hne
  exact ⟨⟨x, hx⟩⟩

instance : IsOpenImmersion (toBase.map (unitMultiplesι b c)).left :=
  inferInstanceAs (IsOpenImmersion (𝔸(PUnit; Spec (CommRingCat.of K)).basicOpen _).ι)

end Multiples

/-- Every family of single functions comes from the coordinate of the affine line. -/
def toMultiples (a : ScaledFunction k PUnit) : a ⟶ multiples (𝟙 _) 1 where
  map := Over.homMk (AffineSpace.homOfVector a.base.hom a.val)
    ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (AffineSpace.homOfVector_over _ _))
  unit := 1
  pull_val i := by
    have h := AffineSpace.homOfVector_appTop_coord a.base.hom a.val i
    have e : (multiples (𝟙 _) (1 : PUnit.{u + 1} → Γ(Spec (CommRingCat.of k), ⊤))).val i =
        AffineSpace.coord _ i := (congrArg _ (map_one _)).trans (mul_one _)
    rw [e]
    exact h.trans (one_mul (a.val i)).symm

/-- Every map of the families to a scheme is constant on the affine line. -/
theorem ι_app_multiples (s : Cocone (toBase (k := k) (ι := ι)))
    (c : ι → Γ(Spec (CommRingCat.of k), ⊤)) :
    (s.ι.app (multiples (𝟙 _) c)).left =
      (multiples (𝟙 _) c).base.hom ≫ (s.ι.app (point c)).left := by
  have : Nonempty (𝔸(PUnit; Spec (CommRingCat.of k)).basicOpen (AffineSpace.coord _ ⟨⟩)) :=
    nonempty_unitMultiples (𝟙 _) c
  have h₁ := congrArg CommaMorphism.left (s.w (unitMultiplesι (𝟙 _) c))
  have h₂ := congrArg CommaMorphism.left (s.w (unitMultiplesToPoint (𝟙 _) c))
  exact eq_comp_of_constant_on_open (S := 𝔸(PUnit; Spec (CommRingCat.of k))) _ _ _
    (Scheme.Opens.ι _) (h₁.trans (h₂.symm.trans (Category.assoc _ _ _)))

/-- For single functions the map to the point is universal. -/
def isColimitToPoint : IsColimit (toPoint k PUnit) where
  desc s := s.ι.app (point 1)
  fac s a := Over.OverMorphism.ext <| by
    have h := congrArg CommaMorphism.left (s.w (toMultiples a))
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (ι_app_multiples s 1)).symm.trans h)
    exact (congrArg (· ≫ _) (Over.w (toMultiples a).map)).symm.trans (Category.assoc _ _ _)
  uniq s m h := (Category.id_comp m).symm.trans (h (point 1))

end ScaledFunction

end StatementNotions
