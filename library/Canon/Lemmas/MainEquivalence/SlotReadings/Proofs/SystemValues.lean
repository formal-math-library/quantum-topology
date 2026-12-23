import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.PairSlots
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SystemLabels

/-!
# Values of colours on modules

Let objects over operators of Hecke actions with labels be read as tuples of sheaves on local
systems with points.  A colour acts on a module by the tensor product of their readings.

## Main definitions and results

* `SatakeTheory.MainEquivalence.SystemPair`: a colour beside a module, read as two sheaves.
* `SatakeTheory.MainEquivalence.SystemPair.value`: an action of the colour on the module as a map from
  the tensor product.
* `SatakeTheory.MainEquivalence.SystemPair.value_square`: squares of actions over maps of labels.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)
open SatakeTheory.ModuleFibre (forgetColours)

noncomputable section

namespace SatakeTheory.MainEquivalence

open CommonSlots SystemOp SystemReading

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {P' : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {𝒞 : ℕ → Type*} [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}}
  {R : SheafReading hm X W P' O} {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}} {c : 𝒴 ⥤ 𝒳} {ℰ : ℕ → Type*}
  [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} {T : SystemReading R P c Z}
  {r s t r' s' t' : ℕ}

section Positions

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem levels_map_toSecondLevel {n : ℕ} (X : CommonSlots.{u + 1} (Fin n)) :
    (colourPositions.{u} (Fin n)).levels.map ((toSecondLevel _).app X) =
      (colourPositions.{u} (Fin n)).forgetOthers.app X :=
  Category.comp_id _

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem comp_allPoints_eqToHom {a b c d : FinPtd.{u + 1}} (e : a = b) (f : b ⟶ c)
    (e' : c = d) : (eqToHom e ≫ f ≫ eqToHom e') ≫ allPoints d = eqToHom e ≫ f ≫ allPoints c := by
  subst e e'
  simp

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem map_comp_eqToHom {C : Type*} [Category* C] (p : C ⥤ FinPtd.{u + 1}) {a b c : C}
    (f : a ⟶ b) (e : b = c) : p.map (f ≫ eqToHom e) ≫ allPoints _ = p.map f ≫ allPoints _ := by
  subst e
  simp

/-- The positions of the colours. -/
theorem SystemOp.positions_ofColours {n : ℕ} {x : BaseChange (forget.{u + 1} (Fin (n + 1))) P}
    {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))}
    {u : SheafOp R ((colourObjects T.keepsLifts (n + 1)).obj x) A}
    (hu : u.positions = allPoints _) : (ofColours T u).positions =
      eqToHom (Functor.congr_obj (T.read_comp (n + 1)) ((levelObjects P 0 (n + 1)).obj x)) ≫
        (colourPositions.{u} (Fin (n + 1))).forgetOthers.app x.base ≫ allPoints _ := by
  have h := Functor.congr_hom (T.read_comp (n + 1)) ((keepColours P (n + 1)).app x)
  have h₁ : (OpTo.push (T.restrict n) (restrictReadings T n) u).positions = allPoints _ := by
    rw [OpTo.positions_push, hu]
    exact comp_allPoints_of_isIso _
  refine (OpTo.positions_comp _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
  refine (map_comp_eqToHom _ _ _).trans ((congrArg (· ≫ allPoints _) h).trans ?_)
  refine (comp_allPoints_eqToHom _ _ _).trans ?_
  exact congrArg (fun f => eqToHom _ ≫ f ≫ allPoints _) (levels_map_toSecondLevel x.base)

end Positions

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem eq_of_isHomLift {C D : Type*} [Category* C] [Category* D] {p : C ⥤ D} {r s : D}
    {f g : r ⟶ s} {a b : C} {θ θ' : a ⟶ b} (hf : p.IsHomLift f θ) (hg : p.IsHomLift g θ')
    (h : θ = θ') : f = g := by
  subst h
  exact (IsHomLift.fac p f θ).trans (IsHomLift.fac p g θ).symm

variable (T) in
/-- A colour beside a module: at the labels `e` the colour is read as the sheaf `C`, and the module
is the sheaf `D`, with its labels going to `l`. -/
structure SystemPair (b : Bool) (e : Fin (r + 1) → Fin (t + 1)) (l : Fin s → Fin (t + 1)) (y : 𝒴)
    (C : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t)))
    (D : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin s)))) where
  obj_eq : P.obj y = ModuleFibre.withModule (oneColour r b) s
  /-- The colour. -/
  colour : SheafOp R ((colourObjects T.keepsLifts (t + 1)).obj ⟨pairSlots b e l, y, obj_eq⟩) C
  isUniversalArrow_colour : IsUniversalArrow (O t) colour
  positions_colour : colour.positions = allPoints _
  /-- The module. -/
  module : y ⟶ (T.module s).obj D
  isStronglyCocartesian_module : P.IsStronglyCocartesian (forgetColours (oneColour r b) s) module

namespace SystemPair

variable {b : Bool} {e : Fin (r + 1) → Fin (t + 1)} {l : Fin s → Fin (t + 1)} {y : 𝒴}
  {C : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t))}
  {D : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin s)))}
  (x : SystemPair T b e l y C D)
  {H H' : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin (t + 1))))}

/-- The pair with its labels. -/
abbrev object : BaseChange (forget.{u + 1} (Fin (t + 1))) P :=
  ⟨pairSlots b e l, y, x.obj_eq⟩

/-- The colour as an operation. -/
abbrev colourOp : SystemOp T x.object ((systemRestrict hm X W t).obj C) :=
  ofColours T x.colour

/-- The module as an operation. -/
abbrev moduleOp : SystemOp T x.object ((systemRelabel l).obj D) :=
  ofHom T l ⟨pairToModule, x.module, x.isStronglyCocartesian_module.toIsHomLift⟩

/-- An action of the colour on the module, as a map with labels. -/
abbrev action {a : y ⟶ (T.module (t + 1)).obj H} (ha : P.IsHomLift (pairAction b e l) a) :
    x.object ⟶ (T.point (t + 1)).obj H :=
  ⟨pairToValue, a, ha⟩

theorem isUniversalArrow_colourOp : IsUniversalArrow (Z (t + 1)) x.colourOp :=
  isUniversalArrow_ofColours T x.isUniversalArrow_colour

theorem isUniversalArrow_moduleOp : IsUniversalArrow (Z (t + 1)) x.moduleOp :=
  isUniversalArrow_ofHom T x.isStronglyCocartesian_module

theorem positions_colourOp : x.colourOp.positions =
    eqToHom (Functor.congr_obj (T.read_comp (t + 1)) _) ≫ pairColour.{u} b e l :=
  positions_ofColours x.positions_colour

theorem positions_moduleOp : x.moduleOp.positions =
    eqToHom (Functor.congr_obj (T.read_comp (t + 1)) _) ≫
      HeckeActionOperad.toFinPtd.map (pairToModule.{u} (b := b) (e := e) (l := l)).1 :=
  positions_ofHom T _

theorem disjoint_ops : Operators.Disjoint x.colourOp.positions x.moduleOp.positions := by
  rw [positions_colourOp, positions_moduleOp]
  exact disjoint_pairSlots.comp _

theorem union_ops : union x.colourOp.positions x.moduleOp.positions =
    eqToHom (Functor.congr_obj (T.read_comp (t + 1)) _) ≫
      HeckeActionOperad.toFinPtd.map (pairToValue.{u} (b := b) (e := e) (l := l)).1 := by
  rw [positions_colourOp, positions_moduleOp]
  exact (comp_union _ _ _).symm.trans (congrArg (_ ≫ ·) union_pairSlots.symm)

/-- An action is a map from the tensor product. -/
theorem existsUnique_value {a : y ⟶ (T.module (t + 1)).obj H}
    (ha : P.IsHomLift (pairAction b e l) a) :
    ∃! v, OpTo.IsValue x.colourOp x.moduleOp (ofModule T (x.action ha)) v :=
  OpTo.existsUnique_isValue x.disjoint_ops x.isUniversalArrow_colourOp x.isUniversalArrow_moduleOp
    ((positions_ofModule T (x.action ha)).trans x.union_ops.symm)

/-- **The value of an action**: a map from the tensor product of the colour and the module. -/
def value {a : y ⟶ (T.module (t + 1)).obj H} (ha : P.IsHomLift (pairAction b e l) a) :
    (systemRestrict hm X W t).obj C ⊗ (systemRelabel l).obj D ⟶ H :=
  (x.existsUnique_value ha).choose

theorem isValue {a : y ⟶ (T.module (t + 1)).obj H} (ha : P.IsHomLift (pairAction b e l) a) :
    OpTo.IsValue x.colourOp x.moduleOp (ofModule T (x.action ha)) (x.value ha) :=
  (x.existsUnique_value ha).choose_spec.1

theorem value_eq {a : y ⟶ (T.module (t + 1)).obj H} (ha : P.IsHomLift (pairAction b e l) a) {v}
    (hv : OpTo.IsValue x.colourOp x.moduleOp (ofModule T (x.action ha)) v) : x.value ha = v :=
  (x.existsUnique_value ha).unique (x.isValue ha) hv

/-- Values followed by maps of modules. -/
theorem value_comp {a : y ⟶ (T.module (t + 1)).obj H} (ha : P.IsHomLift (pairAction b e l) a)
    (h : H ⟶ H') (ha' : P.IsHomLift (pairAction b e l) (a ≫ (T.module (t + 1)).map h)) :
    x.value ha' = x.value ha ≫ h := by
  have e : x.action ha' = x.action ha ≫ (T.point (t + 1)).map h :=
    BaseChange.Hom.ext (Category.comp_id _).symm rfl
  exact x.value_eq ha' ((congrArg (OpTo.IsValue _ _ · _) ((congrArg (ofModule T) e).trans
    (ofModule_map T _ h))).mpr ((x.isValue ha).comp_map h))

/-- **The value of a colour on a module is the tensor product.** -/
theorem isIso_value {a : y ⟶ (T.module (t + 1)).obj H}
    (ha : P.IsStronglyCocartesian (pairAction b e l) a) : IsIso (x.value ha.toIsHomLift) :=
  (x.isValue ha.toIsHomLift).isIso x.isUniversalArrow_colourOp x.isUniversalArrow_moduleOp
    (isUniversalArrow_ofModule T (f := x.action ha.toIsHomLift) ha)

/-- **Actions are maps from the tensor product.** -/
theorem existsUnique_action (v : (systemRestrict hm X W t).obj C ⊗ (systemRelabel l).obj D ⟶ H) :
    ∃! a : y ⟶ (T.module (t + 1)).obj H,
      ∃ ha : P.IsHomLift (pairAction b e l) a, x.value ha = v := by
  have hw : OpTo.IsValue x.colourOp x.moduleOp
    ((x.colourOp.tensor x.moduleOp x.disjoint_ops).map v) v := ⟨x.disjoint_ops, rfl⟩
  obtain ⟨⟨_, a, h⟩, ⟨rfl, ha⟩, hu⟩ := existsUnique_ofHom T (x := x.object) (A := H) pairToValue
    (hw.positions.trans x.union_ops)
  refine ⟨a, ⟨h, x.value_eq h ((congrArg (OpTo.IsValue _ _ · v) ha).mpr hw)⟩, ?_⟩
  rintro a' ⟨h', rfl⟩
  exact congrArg (·.total) (hu (x.action h') ⟨rfl, (x.isValue h').2.symm⟩)

variable {φ : Fin (t + 1) → Fin (t' + 1)} {e' : Fin (r' + 1) → Fin (t' + 1)}
  {l' : Fin s' → Fin (t' + 1)} {y' : 𝒴} {C' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t'))}
  {D' : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin s')))}
  (x' : SystemPair T b e' l' y' C' D')
  {K : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin (t' + 1))))}

/-- **Squares of actions over maps of labels** are squares of values. -/
theorem value_square (p : (relabelModules P φ).obj x.object ⟶ x'.object)
    {α : (sheafRelabel φ).obj C ⟶ C'}
    (hα : OpTo.comp ((R.read t').map ((colourObjects T.keepsLifts (t' + 1)).map p)) x'.colour =
      OpTo.map (SheafOp.relabel R φ x.colour) α)
    {β : (systemRelabel φ).obj ((systemRelabel l).obj D) ⟶ (systemRelabel l').obj D'}
    (hβ : OpTo.comp ((T.slots (t' + 1)).map p) x'.moduleOp =
      OpTo.map (relabel T φ x.moduleOp) β)
    {a : y ⟶ (T.module (t + 1)).obj H} (ha : P.IsHomLift (pairAction b e l) a)
    {a' : y' ⟶ (T.module (t' + 1)).obj K} (ha' : P.IsHomLift (pairAction b e' l') a')
    {f : (T.module (t + 1)).obj H ⟶ (T.module (t' + 1)).obj K}
    (hf : P.IsHomLift (changeLabels φ).1 f) (h : a ≫ f = p.total ≫ a') :
    μ (systemRelabel φ) _ _ ≫ (systemRelabel φ).map (x.value ha) ≫ labelHom hf =
      (eqToHom (relabel_restrict φ C).symm ≫ (systemRestrict hm X W t').map α ⊗ₘ β) ≫
        x'.value ha' := by
  have hc : OpTo.comp ((T.slots (t' + 1)).map p) x'.colourOp = OpTo.map (relabel T φ x.colourOp)
      (eqToHom (relabel_restrict φ C).symm ≫ (systemRestrict hm X W t').map α) := by
    have h₀ := (OpTo.map_comp _ _ (eqToHom (relabel_restrict φ C).symm)).trans
      (congrArg (OpTo.map · _) (relabel_ofColours T φ x.colour).symm)
    rw [eqToHom_trans, eqToHom_refl, OpTo.map_id] at h₀
    exact (ofColours_comp T p x'.colour).symm.trans ((congrArg (ofColours T) hα).trans
      ((ofColours_map T _ α).trans ((congrArg (OpTo.map · _) h₀).trans (OpTo.map_comp _ _ _).symm)))
  have hv : OpTo.comp ((T.slots (t' + 1)).map p) (ofModule T (x'.action ha')) =
      OpTo.map (relabel T φ (ofModule T (x.action ha))) (labelHom hf) := by
    have e : p ≫ x'.action ha' = (relabelModules P φ).map (x.action ha) ≫ labelled hf := by
      exact BaseChange.Hom.ext (Subtype.ext (eq_of_isHomLift (p ≫ x'.action ha').isHomLift
        ((relabelModules P φ).map (x.action ha) ≫ labelled hf).isHomLift h.symm)) h.symm
    refine Eq.trans ?_ ((congrArg (ofModule T) e).trans ((ofModule_comp_labelled _ hf).trans
      (congrArg (OpTo.map · _) (relabel_ofModule T φ (x.action ha)).symm)))
    exact ((congrArg (· ≫ _) ((T.slots (t' + 1)).map_comp p _)).trans (Category.assoc _ _ _)).symm
  have hs := isValue_relabel T φ (x.isValue ha)
  exact (Category.assoc _ _ _).symm.trans (hs.square (x'.isValue ha')
    (isUniversalArrow_relabel T φ x.isUniversalArrow_colourOp)
      (isUniversalArrow_relabel T φ x.isUniversalArrow_moduleOp) _ hc hβ hv)

end SystemPair

end SatakeTheory.MainEquivalence

end
