import Canon.Topology.Stratified.VariFraming.FrameChange
import Canon.Models.EuclideanStrictFraming
import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan
import Mathlib.CategoryTheory.Localization.Adjunction

open CategoryTheory MonoidalCategory

namespace ExitCollage

open VectInj.Framed

/-- The points of the two stratified spaces: the point of `ℝⁿ` (one stratum), and the points `0`,
`+`, `−` of `ℝ ⊃ {0}`.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9 and Remark 2.25, pdf p. 10, 14.
-/
inductive Pt : Type
  /-- The point of `ℝⁿ`, with one stratum. -/
  | euclid (n : ℕ)
  /-- The point `0` of `ℝ ⊃ {0}`, in the stratum `{0}`. -/
  | zero
  /-- A point of the stratum `ℝ_{>0}` of `ℝ ⊃ {0}`. -/
  | pos
  /-- A point of the stratum `ℝ_{<0}` of `ℝ ⊃ {0}`. -/
  | neg

namespace Pt

/-- The tangent space of the stratum through a point, by its dimension: `ℝⁿ` on `ℝⁿ`, `ℝ⁰` at the
stratum `{0}`, `ℝ¹` on the open strata `ℝ_{>0}`, `ℝ_{<0}`.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
def tangentSpace : Pt → VectInj
  | euclid n => ⟨n⟩
  | zero => ⟨0⟩
  | pos => ⟨1⟩
  | neg => ⟨1⟩

/-- The dimension of the stratum through a point, as a manifold.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
def stratumDim : Pt → ℕ
  | euclid n => n
  | zero => 0
  | pos => 1
  | neg => 1

/-- The exit paths among the points, up to homotopy: identities, and `0 → +`, `0 → −`.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
inductive Le : Pt → Pt → Prop
  /-- The constant exit path. -/
  | refl (a : Pt) : Le a a
  /-- The exit path from `0` into `ℝ_{>0}`. -/
  | zero_pos : Le zero pos
  /-- The exit path from `0` into `ℝ_{<0}`. -/
  | zero_neg : Le zero neg

/-- Exit paths compose.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
theorem Le.trans {a b c : Pt} (h : Le a b) (h' : Le b c) : Le a c := by
  cases h <;> cases h' <;> constructor

/-- An exit path does not lower the dimension of the tangent space.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
theorem Le.dim_le {a b : Pt} (h : Le a b) : a.tangentSpace.dim ≤ b.tangentSpace.dim := by
  cases h with
  | refl => exact le_rfl
  | zero_pos => exact Nat.zero_le 1
  | zero_neg => exact Nat.zero_le 1

end Pt

/-- The objects of the collage: `ℝⁿ` of `Vectinj`, or a point of one of the two spaces.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
inductive Obj : Type
  /-- `ℝⁿ` of `Vectinj`. -/
  | vect (n : ℕ)
  /-- A point of one of the two spaces. -/
  | pt (a : Pt)

/-- The tangent space of an object: `ℝⁿ` itself, or the tangent space of the stratum.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
def Obj.tangent : Obj → VectInj
  | vect n => ⟨n⟩
  | pt a => a.tangentSpace

/-- The hom-spaces of the collage.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
noncomputable def HomTop : Obj → Obj → TopCat.{0}
  | x, .vect n => TopCat.of (Inj x.tangent.dim n)
  | .vect _, .pt _ => TopCat.of PEmpty
  | .pt a, .pt b => TopCat.of {_u : Unit // a.Le b}

/-- The map of hom-spaces of `T`: an injection goes to itself, an exit path to the inclusion of
tangent spaces of strata.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
noncomputable def toInj :
    (x y : Obj) → (HomTop x y ⟶ TopCat.of (Inj x.tangent.dim y.tangent.dim))
  | x, .vect n => 𝟙 (TopCat.of (Inj x.tangent.dim n))
  | .vect _, .pt _ => TopCat.ofHom ⟨fun e => PEmpty.elim e, continuous_of_const fun e => e.elim⟩
  | .pt _, .pt _ => TopCat.ofHom ⟨fun h => NatPoset.inclusion (Pt.Le.dim_le h.2),
      continuous_of_const fun _ _ => rfl⟩

/-- The identities of the collage.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
noncomputable def idElem : (x : Obj) → HomTop x x
  | .vect _ => ⟨ContinuousLinearMap.id ℝ _, Function.injective_id⟩
  | .pt a => ⟨(), Pt.Le.refl a⟩

/-- Composition in the collage.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
noncomputable def compElem : (x y z : Obj) → HomTop x y → HomTop y z → HomTop x z
  | x, y, .vect n => fun f g =>
      ⟨(g : Inj y.tangent.dim n).1.comp (toInj x y f).1, g.2.comp (toInj x y f).2⟩
  | _, .vect _, .pt _ => fun _ g => PEmpty.elim g
  | .vect _, .pt _, .pt _ => fun f _ => PEmpty.elim f
  | .pt _, .pt _, .pt _ => fun f g => ⟨(), f.2.trans g.2⟩

/-- The inclusion `ℝᵐ ↪ ℝᵐ` is the identity.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
theorem inclusion_self_apply {m : ℕ} (h : m ≤ m) (v : EuclideanSpace ℝ (Fin m)) :
    (NatPoset.inclusion h).1 v = v :=
  PiLp.ext fun j => dif_pos j.2

/-- Inclusions compose: `ℝˡ ↪ ℝᵐ ↪ ℝⁿ` is `ℝˡ ↪ ℝⁿ`.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
theorem inclusion_comp_apply {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n)
    (v : EuclideanSpace ℝ (Fin l)) :
    (NatPoset.inclusion h₂).1 ((NatPoset.inclusion h₁).1 v) =
      (NatPoset.inclusion (h₁.trans h₂)).1 v := by
  refine PiLp.ext fun j => ?_
  simp only [NatPoset.inclusion_apply]
  split_ifs <;> first | rfl | omega

/-- `T` sends identities to identities.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
theorem toInj_id (x : Obj) : (toInj x x (idElem x)).1 = ContinuousLinearMap.id ℝ _ := by
  cases x with
  | vect n => rfl
  | pt a =>
    exact ContinuousLinearMap.ext fun v => inclusion_self_apply (Pt.Le.dim_le (Pt.Le.refl a)) v

/-- `T` sends composites to composites.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
theorem toInj_comp (x y z : Obj) (f : HomTop x y) (g : HomTop y z) :
    (toInj x z (compElem x y z f g)).1 = (toInj y z g).1.comp (toInj x y f).1 := by
  cases z with
  | vect n => rfl
  | pt c =>
    cases y with
    | vect m => exact PEmpty.elim g
    | pt b =>
      cases x with
      | vect l => exact PEmpty.elim f
      | pt a =>
        exact ContinuousLinearMap.ext fun v =>
          (inclusion_comp_apply (Pt.Le.dim_le f.2) (Pt.Le.dim_le g.2) v).symm

/-- Composition in the collage is continuous.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
theorem continuous_compElem (x y z : Obj) :
    Continuous fun p : HomTop x y × HomTop y z => compElem x y z p.1 p.2 := by
  cases z with
  | vect n =>
    exact (isBoundedBilinearMap_comp.continuous.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_subtype_val.comp
          ((toInj x y).hom.continuous.comp continuous_fst)))).subtype_mk _
  | pt c =>
    cases y with
    | vect m => exact continuous_of_const fun p => PEmpty.elim p.2
    | pt b =>
      cases x with
      | vect l => exact continuous_of_const fun p => PEmpty.elim p.1
      | pt a => exact continuous_of_const fun _ _ => rfl

/-- The identity is a left unit.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
theorem compElem_id_left (x y : Obj) (f : HomTop x y) : compElem x x y (idElem x) f = f := by
  cases y with
  | vect n =>
    exact Subtype.ext (by
      change (f : Inj x.tangent.dim n).1.comp (toInj x x (idElem x)).1 = f.1
      rw [toInj_id]
      rfl)
  | pt b =>
    cases x with
    | vect l => exact PEmpty.elim f
    | pt a => rfl

/-- The identity is a right unit.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
theorem compElem_id_right (x y : Obj) (f : HomTop x y) : compElem x y y f (idElem y) = f := by
  cases y with
  | vect n => rfl
  | pt b =>
    cases x with
    | vect l => exact PEmpty.elim f
    | pt a => rfl

/-- Composition is associative.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
theorem compElem_assoc (w x y z : Obj) (f : HomTop w x) (g : HomTop x y) (h : HomTop y z) :
    compElem w y z (compElem w x y f g) h = compElem w x z f (compElem x y z g h) := by
  cases z with
  | vect n =>
    exact Subtype.ext (by
      change (h : Inj y.tangent.dim n).1.comp (toInj w y (compElem w x y f g)).1 =
        (h.1.comp (toInj x y g).1).comp (toInj w x f).1
      rw [toInj_comp]
      rfl)
  | pt c =>
    cases y with
    | vect m => exact PEmpty.elim h
    | pt b =>
      cases x with
      | vect l => exact PEmpty.elim g
      | pt a' =>
        cases w with
        | vect k => exact PEmpty.elim f
        | pt a => rfl

/-- The collage as a topological category.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
noncomputable instance instEnrichedCategory : EnrichedCategory TopCat.{0} Obj where
  Hom := HomTop
  id x := TopCat.ofHom ⟨fun _ => idElem x, continuous_const⟩
  comp x y z := TopCat.ofHom ⟨fun p => compElem x y z p.1 p.2, continuous_compElem x y z⟩
  id_comp x y := ConcreteCategory.hom_ext _ _ fun f => compElem_id_left x y f
  comp_id x y := ConcreteCategory.hom_ext _ _ fun f => compElem_id_right x y f
  assoc w x y z := ConcreteCategory.hom_ext _ _ fun p => compElem_assoc w x y z p.1 p.2.1 p.2.2

/-- The tangent functor `T` of the collage (topological level): the identity on `Vectinj`, the
tangent space of the stratum on points.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
noncomputable def tangentTop : EnrichedFunctor TopCat.{0} Obj VectInj where
  obj := Obj.tangent
  map x y := toInj x y
  map_id x := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (toInj_id x)
  map_comp x y z := ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (toInj_comp x y z p.1 p.2)

/-- The collage as a simplicially enriched category (singular complexes of the hom-spaces).
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
abbrev Exit : Type := TransportEnrichment TopCat.toSSet.{0} Obj

/-- The tangent functor `T : Exit → Vectinj` of the collage.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
noncomputable abbrev tangent : EnrichedFunctor SSet.{0} Exit VectInj.Simplicial :=
  EnrichedFunctor.transport TopCat.toSSet tangentTop

open SimplicialCategory

/-- The inclusion of `π₀ Vectinj` into `π₀ Exit`, `ℝⁿ ↦ vect n`, the identity on maps: the right
adjoint of `π₀ T`.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
noncomputable def incl : HomotopyCategory VectInj.Simplicial ⥤ HomotopyCategory Exit where
  obj V := (Obj.vect (show VectInj from V).dim : Obj)
  map f := f
  map_id _ := rfl
  map_comp f g := by
    induction f using SSet.π₀.rec
    induction g using SSet.π₀.rec
    rfl

/-- A vertex of a composite in a category transported to simplicial sets is the composite of the
two vertices, read as points of the hom-spaces.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
theorem toSSetObjEquiv_eComp {C : Type} [EnrichedCategory TopCat.{0} C]
    (x y z : TransportEnrichment TopCat.toSSet.{0} C)
    (u : (TopCat.toSSet.obj (EnrichedCategory.Hom (V := TopCat.{0}) (C := C) x y)).obj
      (Opposite.op (SimplexCategory.mk 0)))
    (w : (TopCat.toSSet.obj (EnrichedCategory.Hom (V := TopCat.{0}) (C := C) y z)).obj
      (Opposite.op (SimplexCategory.mk 0)))
    (t : stdSimplex ℝ (Fin 1)) :
    TopCat.toSSetObjEquiv _ _
        ((eComp SSet.{0} x y z).app (Opposite.op (SimplexCategory.mk 0)) (u, w)) t =
      eComp TopCat.{0} (C := C) x y z
        (TopCat.toSSetObjEquiv _ _ u t, TopCat.toSSetObjEquiv _ _ w t) :=
  congrArg (eComp TopCat.{0} (C := C) x y z)
    (VectInj.Framed.toSSetObjEquiv_μ (Opposite.op (SimplexCategory.mk 0)) u w t)

/-- `π₀ T` is left adjoint to `incl`: maps `T x → V` are the maps `x → vect V` of the collage.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
noncomputable def adj : tangent.homotopyCategoryMap ⊣ incl :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ := Equiv.refl _
      homEquiv_naturality_left_symm {X' X Y} f g := by
        induction f using SSet.π₀.rec with
        | mk u =>
        induction g using SSet.π₀.rec with
        | mk w =>
        cases X with
        | vect m => rfl
        | pt b =>
          cases X' with
          | vect l =>
            exact PEmpty.elim (TopCat.toSSetObjEquiv _ _ u (default : stdSimplex ℝ (Fin 1)))
          | pt a =>
            change SSet.π₀.mk _ = SSet.π₀.mk _
            congr 1
            apply (TopCat.toSSetObjEquiv _ _).injective
            ext t : 1
            exact (toSSetObjEquiv_eComp (C := Obj) (Obj.pt a) (Obj.pt b) (incl.obj Y) u w t).trans
              (toSSetObjEquiv_eComp (C := VectInj) (Obj.pt a).tangent (Obj.pt b).tangent Y
                ((tangent.map (Obj.pt a) (Obj.pt b)).app _ u) w t).symm
      homEquiv_naturality_right f g := by
        induction f using SSet.π₀.rec
        induction g using SSet.π₀.rec
        rfl }

/-- `incl` is full: it is the identity on maps.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
instance full_incl : incl.Full := ⟨fun g => ⟨g, rfl⟩⟩

/-- `incl` is faithful: it is the identity on maps.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
instance faithful_incl : incl.Faithful := ⟨fun h => h⟩

/-- Theorem 2.9's clause at the collage: `π₀ T` is a localization, at the maps that it inverts.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
theorem isLocalization_tangent : tangent.homotopyCategoryMap.IsLocalization
    ((MorphismProperty.isomorphisms _).inverseImage tangent.homotopyCategoryMap) :=
  Adjunction.isLocalization adj

/-- The dimension of the stratum through an object: `n` at `ℝⁿ` of `Vectinj`, the dimension of
the stratum at a point.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
def Obj.stratumDim : Obj → ℕ
  | vect n => n
  | pt a => a.stratumDim

/-- The stratum dimension is the rank of the tangent space of the stratum, checked point by point.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
theorem Obj.stratumDim_eq (x : Obj) : x.stratumDim = x.tangent.dim := by
  cases x with
  | vect n => rfl
  | pt a => cases a <;> rfl

/-- The functor `dim : Exit → ℤ≥0` of the collage (topological level): an exit path, or an
injection of tangent spaces, does not lower the dimension of the stratum.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
noncomputable def dimTop : EnrichedFunctor TopCat.{0} Obj NatPoset where
  obj x := ⟨x.stratumDim⟩
  map x y := TopCat.ofHom ⟨fun f => ⟨(), by
      rw [Obj.stratumDim_eq, Obj.stratumDim_eq]
      exact VectInj.Framed.dim_le_of_injective (toInj x y f).2⟩,
    continuous_of_const fun _ _ => rfl⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => rfl
  map_comp _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The functor `dim : Exit → ℤ≥0` of the collage.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
noncomputable abbrev dim : EnrichedFunctor SSet.{0} Exit NatPoset.Simplicial :=
  EnrichedFunctor.transport TopCat.toSSet dimTop

/-- Nothing maps from `ℝⁿ` of `Vectinj` back to a point, in `π₀ Exit`.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
theorem isEmpty_hom_vect_pt (n : ℕ) (a : Pt) :
    IsEmpty ((show HomotopyCategory Exit from Obj.vect n) ⟶
      (show HomotopyCategory Exit from Obj.pt a)) :=
  ⟨fun g => by
    induction g using SSet.π₀.rec with
    | mk u => exact PEmpty.elim (TopCat.toSSetObjEquiv _ _ u (default : stdSimplex ℝ (Fin 1)))⟩

/-- The two stratified spaces: `ℝⁿ` with one stratum, and `ℝ ⊃ {0}`.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
inductive Space : Type
  /-- `ℝⁿ` with one stratum. -/
  | euclid (n : ℕ)
  /-- `ℝ ⊃ {0}`, with the strata `{0}`, `ℝ_{>0}`, `ℝ_{<0}`. -/
  | line

/-- The space a point lies in.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
def Pt.space : Pt → Space
  | .euclid n => .euclid n
  | .zero => .line
  | .pos => .line
  | .neg => .line

/-- An exit path stays in its space.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
theorem Pt.Le.space_eq {a b : Pt} (h : a.Le b) : a.space = b.space := by
  cases h <;> rfl

/-- The objects of `Bun` over the collage: the bundle of `Vectinj`, and one per space.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
inductive BunObj : Type
  /-- The bundle of `Vectinj`. -/
  | vect
  /-- The bundle `X → ∗` of a space `X`. -/
  | sp (s : Space)

/-- The hom-spaces of `Bun`: a point from a space to the bundle of `Vectinj` and on each space,
else empty.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
def BunHom : BunObj → BunObj → TopCat.{0}
  | .vect, .vect => TopCat.of PUnit
  | .sp _, .vect => TopCat.of PUnit
  | .vect, .sp _ => TopCat.of PEmpty
  | .sp s, .sp t => TopCat.of {_u : Unit // s = t}

/-- The hom-spaces of `Bun` have at most one point.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
instance subsingleton_bunHom : (x y : BunObj) → Subsingleton (BunHom x y)
  | .vect, .vect => inferInstanceAs (Subsingleton PUnit)
  | .sp _, .vect => inferInstanceAs (Subsingleton PUnit)
  | .vect, .sp _ => inferInstanceAs (Subsingleton PEmpty)
  | .sp _, .sp _ => inferInstanceAs (Subsingleton {_u : Unit // _})

/-- The identities of `Bun`.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
def bunId : (x : BunObj) → BunHom x x
  | .vect => PUnit.unit
  | .sp _ => ⟨(), rfl⟩

/-- Composition in `Bun`.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
def bunComp : (x y z : BunObj) → BunHom x y → BunHom y z → BunHom x z
  | .vect, _, .vect => fun _ _ => PUnit.unit
  | .sp _, _, .vect => fun _ _ => PUnit.unit
  | _, .vect, .sp _ => fun _ g => PEmpty.elim g
  | .vect, .sp _, .sp _ => fun f _ => PEmpty.elim f
  | .sp _, .sp _, .sp _ => fun f g => ⟨(), f.2.trans g.2⟩

/-- `Bun` over the collage as a topological category.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
noncomputable instance instEnrichedCategoryBun : EnrichedCategory TopCat.{0} BunObj where
  Hom := BunHom
  id x := TopCat.ofHom ⟨fun _ => bunId x, continuous_const⟩
  comp x y z := TopCat.ofHom ⟨fun p => bunComp x y z p.1 p.2,
    continuous_of_const fun _ _ => @Subsingleton.elim _ (subsingleton_bunHom x z) _ _⟩
  id_comp x y := ConcreteCategory.hom_ext _ _ fun _ =>
    @Subsingleton.elim _ (subsingleton_bunHom x y) _ _
  comp_id x y := ConcreteCategory.hom_ext _ _ fun _ =>
    @Subsingleton.elim _ (subsingleton_bunHom x y) _ _
  assoc w _ _ z := ConcreteCategory.hom_ext _ _ fun _ =>
    @Subsingleton.elim _ (subsingleton_bunHom w z) _ _

/-- The bundle an object lies in.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
def Obj.bun : Obj → BunObj
  | .vect _ => .vect
  | .pt a => .sp a.space

/-- The map of hom-spaces of `proj`.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
def projElem : (x y : Obj) → HomTop x y → BunHom x.bun y.bun
  | .vect _, .vect _ => fun _ => PUnit.unit
  | .pt _, .vect _ => fun _ => PUnit.unit
  | .vect _, .pt _ => fun f => PEmpty.elim f
  | .pt _, .pt _ => fun f => ⟨(), f.2.space_eq⟩

/-- The projection `Exit → Bun` of the collage (topological level), forgetting the point.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
noncomputable def projTop : EnrichedFunctor TopCat.{0} Obj BunObj where
  obj := Obj.bun
  map x y := TopCat.ofHom ⟨projElem x y,
    continuous_of_const fun _ _ => @Subsingleton.elim _ (subsingleton_bunHom x.bun y.bun) _ _⟩
  map_id x := ConcreteCategory.hom_ext _ _ fun _ =>
    @Subsingleton.elim _ (subsingleton_bunHom x.bun x.bun) _ _
  map_comp x _ z := ConcreteCategory.hom_ext _ _ fun _ =>
    @Subsingleton.elim _ (subsingleton_bunHom x.bun z.bun) _ _

/-- `Bun` over the collage as a simplicially enriched category.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
abbrev Bun : Type := TransportEnrichment TopCat.toSSet.{0} BunObj

/-- The projection `Exit → Bun` of the collage.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
noncomputable abbrev proj : EnrichedFunctor SSet.{0} Exit Bun :=
  EnrichedFunctor.transport TopCat.toSSet projTop

/-- The points of a space: the fiber of `proj` over it.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
def Fib (s : Space) : Type := {a : Pt // a.space = s}

/-- The fiber of a space as a full topological subcategory of the collage: its exit paths.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
noncomputable instance instEnrichedCategoryFib (s : Space) :
    EnrichedCategory TopCat.{0} (Fib s) where
  Hom a b := HomTop (.pt a.1) (.pt b.1)
  id a := eId TopCat.{0} (Obj.pt a.1)
  comp a b c := eComp TopCat.{0} (Obj.pt a.1) (Obj.pt b.1) (Obj.pt c.1)
  id_comp a b := e_id_comp (V := TopCat.{0}) (Obj.pt a.1) (Obj.pt b.1)
  comp_id a b := e_comp_id (V := TopCat.{0}) (Obj.pt a.1) (Obj.pt b.1)
  assoc a b c d := e_assoc (V := TopCat.{0}) (Obj.pt a.1) (Obj.pt b.1) (Obj.pt c.1) (Obj.pt d.1)

/-- The inclusion of a fiber into the collage (topological level).
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
noncomputable def fiberTop (s : Space) : EnrichedFunctor TopCat.{0} (Fib s) Obj where
  obj a := .pt a.1
  map a b := 𝟙 (HomTop (.pt a.1) (.pt b.1))
  map_id _ := Category.comp_id _
  map_comp _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The tangent functor of a space, `T_X : Exit(X) → Vectinj` (topological level): the composite
of the inclusion of its fiber with `T`.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
noncomputable def fiberTangentTop (s : Space) : EnrichedFunctor TopCat.{0} (Fib s) VectInj :=
  EnrichedFunctor.comp TopCat.{0} (fiberTop s) tangentTop

/-- Transport to simplicial sets commutes with composition of topological functors.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
theorem transport_comp {A B C : Type} [EnrichedCategory TopCat.{0} A]
    [EnrichedCategory TopCat.{0} B] [EnrichedCategory TopCat.{0} C]
    (F : EnrichedFunctor TopCat.{0} A B) (G : EnrichedFunctor TopCat.{0} B C) :
    EnrichedFunctor.comp SSet.{0} (EnrichedFunctor.transport TopCat.toSSet F)
        (EnrichedFunctor.transport TopCat.toSSet G) =
      EnrichedFunctor.transport TopCat.toSSet (EnrichedFunctor.comp TopCat.{0} F G) :=
  EnrichedFunctor.ext SSet.{0} (fun _ => rfl) (fun X Y =>
    (Category.comp_id _).trans
      (TopCat.toSSet.map_comp (F.map X Y) (G.map (F.obj X) (F.obj Y))).symm)

/-- The dimension bundle of `T_X` is `T_X` on the nose, on hom-objects: the exit paths go to the
standard inclusions of tangent spaces of strata.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
theorem dimensionBundle_fiberTangent_map (s : Space)
    (X Y : TransportEnrichment TopCat.toSSet.{0} (Fib s)) :
    (Stratified.dimensionBundle
        (EnrichedFunctor.transport TopCat.toSSet (fiberTangentTop s))).map X Y =
      (EnrichedFunctor.transport TopCat.toSSet (fiberTangentTop s)).map X Y := by
  show (TopCat.toSSet.map ((fiberTangentTop s).map X Y) ≫
      TopCat.toSSet.map (VectInj.dimensionTop.map _ _)) ≫
      TopCat.toSSet.map (NatPoset.euclideanTop.map _ _) =
    TopCat.toSSet.map ((fiberTangentTop s).map X Y)
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1

open EuclideanStrictFraming in
/-- The strict vari-framing of `T_X`: the identity `ε_X ≅ T_X`, the dimension bundle of `T_X` being
`T_X` itself.
See more: Ayala–Francis, The cobordism hypothesis, Remark 2.25, pdf p. 14.
-/
noncomputable def fiberFraming (s : Space) :
    Stratified.StrictVariFraming (EnrichedFunctor.transport TopCat.toSSet (fiberTangentTop s)) where
  hom :=
    { app X := eId SSet.{0} ((EnrichedFunctor.transport TopCat.toSSet (fiberTangentTop s)).obj X)
      naturality X Y := (unitBraiding_tensorHom_eId_eComp _).trans
        ((congrArg ((λ_ _).hom ≫ ·) (dimensionBundle_fiberTangent_map s X Y)).trans
          (eId_tensorHom_eComp _).symm) }
  inv :=
    { app X := eId SSet.{0} ((EnrichedFunctor.transport TopCat.toSSet (fiberTangentTop s)).obj X)
      naturality X Y := (unitBraiding_tensorHom_eId_eComp _).trans
        ((congrArg ((λ_ _).hom ≫ ·) (dimensionBundle_fiberTangent_map s X Y).symm).trans
          (eId_tensorHom_eComp _).symm) }
  hom_inv_id _ := leftUnitor_inv_eId_tensorHom_eId_eComp _
  inv_hom_id _ := leftUnitor_inv_eId_tensorHom_eId_eComp _

/-- Two maps into the singular complex of a space with at most one point are equal.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
theorem hom_ext_toSSet_subsingleton {A : SSet.{0}} {X : TopCat.{0}} [Subsingleton X]
    (f g : A ⟶ TopCat.toSSet.obj X) : f = g := by
  ext n a
  exact (TopCat.toSSetObjEquiv X n).injective (by ext t; exact Subsingleton.elim _ _)

section Point

attribute [local instance] TangentialStructure.pointEnriched

/-- The functor `∗ → Bun` classifying a space.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9 and Definition 2.10, pdf p. 10.
-/
noncomputable def classify (s : Space) : EnrichedFunctor SSet.{0} Unit Bun where
  obj _ := (BunObj.sp s : BunObj)
  map _ _ := eId SSet.{0} (C := Bun) (BunObj.sp s)
  map_id _ := Category.id_comp _
  map_comp _ _ _ := by
    have h : eId SSet.{0} (C := Bun) (BunObj.sp s) ▷ _ ≫
        eComp SSet.{0} (C := Bun) (BunObj.sp s) (BunObj.sp s) (BunObj.sp s) = (λ_ _).hom :=
      ((Iso.inv_comp_eq _).1
        (e_id_comp (V := SSet.{0}) (C := Bun) (BunObj.sp s) (BunObj.sp s))).trans
        (Category.comp_id _)
    rw [tensorHom_def', Category.assoc, h]
    exact (leftUnitor_naturality _).symm

/-- The functor `Exit(X) → ∗` of a space.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9 and Definition 2.10, pdf p. 10.
-/
noncomputable def base (s : Space) :
    EnrichedFunctor SSet.{0} (TransportEnrichment TopCat.toSSet.{0} (Fib s)) Unit where
  obj _ := ()
  map _ _ := CartesianMonoidalCategory.toUnit _
  map_id _ := CartesianMonoidalCategory.toUnit_unique _ _
  map_comp _ _ _ := CartesianMonoidalCategory.toUnit_unique _ _

/-- The classifying map `∗ → Bun(X, X)` is an isomorphism on the mapping space: `Bun(X, X)` is a
point.
See more: Ayala–Francis, The cobordism hypothesis, Theorem 2.9, pdf p. 10.
-/
theorem isIso_classify_map (s : Space) : IsIso ((classify s).map () ()) :=
  ⟨⟨CartesianMonoidalCategory.toUnit _, CartesianMonoidalCategory.toUnit_unique _ _,
    @hom_ext_toSSet_subsingleton _ _ (subsingleton_bunHom (.sp s) (.sp s)) _ _⟩⟩

end Point

end ExitCollage
