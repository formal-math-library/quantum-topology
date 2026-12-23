import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadSquares
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.CrystalOperations

/-!
# Crystals beside modules

Let the objects of a category over the operators of Hecke actions be pairs of colours and a module.
A crystal on tuples of points of the curve is a base colour.  Let a functor keep what is carried and
the colours of crystals, and let its values be read as sheaves on spaces with points.  Then an
action of a crystal on a module is a map from the tensor product of the pullback of the crystal and
the sheaf of the module, naturally in both and in the labels.

## Main definitions and results

* `SatakeTheory.MainEquivalence.CrystalPair`: a crystal beside a module.
* `SatakeTheory.MainEquivalence.CrystalFunctor`: functors that keep the colours of crystals.
* `SatakeTheory.MainEquivalence.CrystalFunctor.value`: actions of crystals, as maps of sheaves.
* `SatakeTheory.MainEquivalence.CrystalFunctor.value_map`: maps of crystals and of modules.
* `SatakeTheory.MainEquivalence.CrystalFunctor.value_relabel`: maps of crystals over maps of labels.
-/

universe u

open CategoryTheory MonoidalCategory SSet DerivedGeometry InfinityCat LanglandsStatement
  AlgebraicGeometry InfinityCat.Operators LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre
open DerivedGeometry.Prestack (pullbackColourMap)
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {𝒴 : Type*} [Category* 𝒴] (P₀ : 𝒴 ⥤ PlainOperator.{u + 1}) {E₀ : SSet.{u + 1}}
  {p₀ : E₀ ⟶ nerve FactorisationOperad.{u + 1}} {g₀ : tupleFamily X ⟶ E₀}
  (hg₀ : g₀ ≫ p₀ = tupleFamily.proj X) (c₀ : 𝒴 ⥤ hoFunctor.obj E₀)

/-- **A crystal beside a module** `v` with `s` labels. -/
structure CrystalPair {n : ℕ} (A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))) (s : ℕ)
    (v : 𝒴) where
  /-- The pair. -/
  object : 𝒴
  /-- Its colour. -/
  colour : c₀.obj object ⟶ pulledCrystal hg₀ A
  isStronglyCocartesian_colour :
    (indexFunctor p₀).IsStronglyCocartesian (𝟙 (baseColour.{u + 1} n)) colour
  /-- Its module. -/
  module : object ⟶ v
  isStronglyCocartesian_module :
    P₀.IsStronglyCocartesian (PlainOperator.toModule ⟨baseColour.{u + 1} n, s⟩) module

section Labels

variable {m n s : ℕ} (φ : Fin (m + 1) → Fin (n + 1))

/-- A base colour beside a module, at other labels. -/
abbrev relabelBeside (φ : Fin (m + 1) → Fin (n + 1)) (s : ℕ) :
    (⟨baseColour.{u + 1} m, s⟩ : PlainOperator.{u + 1}) ⟶ ⟨baseColour n, s⟩ :=
  show ModuleFibre.withModule (baseColour.{u + 1} m) s ⟶ ModuleFibre.withModule (baseColour n) s
    from HeckeActionOperad.ofPoints (relabelBase φ) id

/-- It keeps the labels in a common set. -/
def BaseSlots.relabelPair {l : Fin s → Fin (m + 1)} {l' : Fin s → Fin (n + 1)}
    (h : ∀ i, φ (l i) = l' i) : (BaseSlots.relabel φ).obj (BaseSlots.pairSlots.{u} id l) ⟶
      BaseSlots.pairSlots id l' :=
  ObjectProperty.homMk ⟨relabelBeside φ s, fun q q' e i => by
    match q, q', e with
    | .module, .module, _ => exact (h _).symm
    | .colour a, .colour b, _ => rfl⟩

/-- A crystal acts on a module. -/
abbrev actingCrystal (n : ℕ) {s : ℕ} (l : Fin s → Fin (n + 1)) :
    (⟨baseColour.{u + 1} n, s⟩ : PlainOperator.{u + 1}) ⟶ PlainOperator.moduleObject (n + 1) :=
  show ModuleFibre.withModule (oneColour.{u} n false) s ⟶ HeckeActionOperad.moduleObject (n + 1)
    from pairAction false id l

end Labels

section Existence

variable {P₀ c₀} {m n s s' : ℕ} {v v' : 𝒴}

theorem obj_pulledCrystal (A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))) :
    (indexFunctor p₀).obj (pulledCrystal hg₀ A) = baseColour.{u + 1} n :=
  ((mapObjects (CommonLabels.forget _) hg₀).obj ((crystalPoint X n hm).obj A)).obj_total

private theorem eq_comp_comp_inv {C : Type*} [Category* C] {a b c d : C} (f : a ⟶ d) (g : a ⟶ b)
    (h : b ⟶ c) (i : d ≅ c) : f = g ≫ h ≫ i.inv ↔ f ≫ i.hom = g ≫ h := by
  rw [← Category.assoc, Iso.eq_comp_inv]

variable (hI : IsColouring (indexFunctor p₀) P₀ c₀)

include hI in
/-- There are pairs. -/
theorem nonempty_crystalPair (A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n)))
    (hv : P₀.obj v = PlainOperator.moduleObject s) :
    Nonempty (CrystalPair P₀ hg₀ c₀ A s v) := by
  obtain ⟨a, m, γ, h, h'⟩ := hI.exists_pair ⟨baseColour.{u + 1} n, s⟩ hv (obj_pulledCrystal hg₀ A)
  exact ⟨⟨a, γ.hom, .of_iso _ _ γ, m, h⟩⟩

variable {hg₀} {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} m))}
  {B : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))} (x : CrystalPair P₀ hg₀ c₀ A s v)
  (x' : CrystalPair P₀ hg₀ c₀ B s' v')

include hI in
/-- **Maps of pairs** are maps of crystals and of modules. -/
theorem CrystalPair.existsUnique_map
    {ρ : (⟨baseColour.{u + 1} m, s⟩ : PlainOperator.{u + 1}) ⟶ ⟨baseColour n, s'⟩}
    {ψ : pulledCrystal hg₀ A ⟶ pulledCrystal hg₀ B}
    (hψ : (indexFunctor p₀).IsHomLift (PlainOperator.colours.map ρ) ψ) {b : x.object ⟶ v'}
    (hb : P₀.IsHomLift (ρ ≫ PlainOperator.toModule _) b) :
    ∃! r : x.object ⟶ x'.object, P₀.IsHomLift ρ r ∧ c₀.map r ≫ x'.colour = x.colour ≫ ψ ∧
      r ≫ x'.module = b := by
  have h := x'.isStronglyCocartesian_colour
  let u : c₀.obj x'.object ≅ pulledCrystal hg₀ B :=
    @asIso _ _ _ _ x'.colour (Functor.IsStronglyCocartesian.isIso_of_base_isIso (indexFunctor p₀)
      (𝟙 (baseColour.{u + 1} n)) x'.colour)
  have hu : (indexFunctor p₀).IsHomLift (𝟙 (baseColour.{u + 1} n)) u.inv :=
    have : (indexFunctor p₀).IsHomLift (𝟙 (baseColour.{u + 1} n)) u.hom := h.toIsHomLift
    IsHomLift.lift_id_inv (indexFunctor p₀) (baseColour.{u + 1} n) u
  have hγ : (indexFunctor p₀).IsHomLift (PlainOperator.colours.map ρ) (x.colour ≫ ψ ≫ u.inv) :=
    (hψ.comp_right_id hu).comp_left_id x.isStronglyCocartesian_colour.toIsHomLift
  exact (existsUnique_congr fun r =>
    and_congr_right' (and_congr_left' (eq_comp_comp_inv _ _ _ u))).1
      (hI.existsUnique x'.isStronglyCocartesian_module ρ hγ hb)

include hI in
/-- A map of crystals, beside one module. -/
theorem CrystalPair.existsUnique_mapCrystal {A' : ColoursQCoh hm (tuplesDeRham X (Labels.{u} m))}
    (x' : CrystalPair P₀ hg₀ c₀ A' s v) (φ : A' ⟶ A) :
    ∃! r : x'.object ⟶ x.object, P₀.IsHomLift (𝟙 (⟨baseColour.{u + 1} m, s⟩ : PlainOperator)) r ∧
      c₀.map r ≫ x.colour = x'.colour ≫ (mapHo g₀).map ((tupleCrystal X m hm).map φ).1 ∧
        r ≫ x.module = x'.module := by
  refine x'.existsUnique_map hI x ?_ ?_
  · exact ((mapObjects (CommonLabels.forget _) hg₀).map ((crystalPoint X m hm).map φ)).isHomLift
  · rw [Category.id_comp]
    exact x'.isStronglyCocartesian_module.toIsHomLift

end Existence

variable {𝒴₁ : Type*} [Category* 𝒴₁] (P : 𝒴₁ ⥤ HeckeActionOperad.{u + 1}) {E : SSet.{u + 1}}
  {p : E ⟶ nerve FactorisationOperad.{u + 1}} {g : tupleFamily X ⟶ E}
  (hg : g ≫ p = tupleFamily.proj X) (c : 𝒴₁ ⥤ hoFunctor.obj E) (F : 𝒴 ⥤ 𝒴₁)

/-- The functor `F` keeps what is carried, and takes maps from the colours of an object to a crystal
to such maps. -/
structure CrystalFunctor (hm : IsCoCartesianFamily (moduleFamilyProj k)) where
  keepsLifts : KeepsLifts P₀ P PlainOperator.toHecke F
  /-- The colours. -/
  colour {y : 𝒴} {n : ℕ} {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))}
    (γ : c₀.obj y ⟶ pulledCrystal hg₀ A) : c.obj (F.obj y) ⟶ pulledCrystal hg A
  isStronglyCocartesian_colour {y : 𝒴} {n : ℕ}
    {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))} {γ : c₀.obj y ⟶ pulledCrystal hg₀ A}
    (_ : (indexFunctor p₀).IsStronglyCocartesian (𝟙 (baseColour.{u + 1} n)) γ) :
    (indexFunctor p).IsStronglyCocartesian (𝟙 (baseColour.{u + 1} n)) (colour γ)
  colour_comp {y z : 𝒴} {n : ℕ} {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))} (h : z ⟶ y)
    (γ : c₀.obj y ⟶ pulledCrystal hg₀ A) : colour (c₀.map h ≫ γ) = c.map (F.map h) ≫ colour γ
  colour_map {y : 𝒴} {m n : ℕ} {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} m))}
    {B : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))} (γ : c₀.obj y ⟶ pulledCrystal hg₀ A)
    (ψ : ((tupleCrystal X m hm).obj A).1 ⟶ ((tupleCrystal X n hm).obj B).1) :
    colour (γ ≫ (mapHo g₀).map ψ) = colour γ ≫ (mapHo g).map ψ


section Values

variable {G : PointedSpaces X} {𝒵 : Type*} [Category* 𝒵] {Q : 𝒵 ⥤ HeckeActionOperad.{u + 1}}
  {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)]
  {I : ∀ n, ℳ n ⥤ sheafColours (G.space n)} {T : BundleRead G Q Z I}

open BundleRead

omit [Quasicategory (DGAlgebra k)] in
/-- **Maps of pairs** give maps of the values of their actions. -/
theorem BasePair.value_map {r s t : ℕ} {e : Fin (r + 1) → Fin t} {l : Fin s → Fin t} {y y' : 𝒵}
    {C C' : sheafColours (G.space t)} {M M' : ℳ s} (x : BasePair T e l y C M)
    (x' : BasePair T e l y' C' M') (p : x.object ⟶ x'.object) {α : C ⟶ C'}
    (hα : OpTo.comp ((T.read t).map p) x'.colour = OpTo.map x.colour α) {β : M ⟶ M'}
    (hβ : p.total ≫ x'.module = x.module ≫ (T.module s).map β) {N N' : ℳ t}
    {a : y ⟶ (T.module t).obj N} (ha : Q.IsHomLift (pairAction false e l) a)
    {a' : y' ⟶ (T.module t).obj N'} (ha' : Q.IsHomLift (pairAction false e l) a') {κ : N ⟶ N'}
    (h : a ≫ (T.module t).map κ = p.total ≫ a') :
    x.value ha ≫ (I t).map κ =
      (α ⊗ₘ (G.pullSheaves l).map ((I s).map β)) ≫ x'.value ha' := by
  refine (x.isValue ha).square (x'.isValue ha') x.isUniversalArrow_colour
    x.isUniversalArrow_moduleOp ((T.read t).map p) hα ?_ ?_
  · refine (T.ofHom_comp p _).symm.trans (Eq.trans ?_ (T.ofHom_map _ β))
    exact congrArg (T.ofHom l) (BaseSlots.hom_ext_total hβ)
  · refine Eq.trans ?_ ((congrArg T.ofModule (BaseSlots.hom_ext_total h.symm :
      p ≫ x'.action ha' = x.action ha ≫ (T.point t).map κ)).trans (T.ofModule_map _ κ))
    exact ((congrArg (· ≫ _) ((T.read t).map_comp p _)).trans (Category.assoc _ _ _)).symm

end Values

section Colours

variable {G : PointedSpaces X} {𝒵 : Type*} [Category* 𝒵] {Q : 𝒵 ⥤ HeckeActionOperad.{u + 1}}
  {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)]
  {I : ∀ n, ℳ n ⥤ sheafColours (G.space n)} {T : BundleRead G Q Z I} {E : SSet.{u + 1}}
  {p : E ⟶ nerve FactorisationOperad.{u + 1}} {g : tupleFamily X ⟶ E}
  {hg : g ≫ p = tupleFamily.proj X} {c : 𝒵 ⥤ hoFunctor.obj E}
  {hc : KeepsLifts Q (indexFunctor p) HeckeActionOperad.algebraPart c}
  (K : CrystalOps T hg hm hc)

private theorem eq_of_isHomLift {C D : Type*} [Category* C] [Category* D] {p : C ⥤ D} {r s : D}
    {f g : r ⟶ s} {a b : C} {θ θ' : a ⟶ b} (hf : p.IsHomLift f θ) (hg : p.IsHomLift g θ')
    (h : θ = θ') : f = g := by
  subst h
  exact (IsHomLift.fac p f θ).trans (IsHomLift.fac p g θ).symm

/-- Maps with labels are equal if they are so without labels. -/
theorem CommonLabels.hom_ext_total {ι : Type} {𝒳 : Type*} [Category* 𝒳]
    {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {a b : BaseChange (CommonLabels.forget.{u + 1} ι) P}
    {f g : a ⟶ b} (h : f.total = g.total) : f = g :=
  BaseChange.Hom.ext (Subtype.ext (eq_of_isHomLift f.isHomLift g.isHomLift h)) h

variable {m n s t : ℕ} {l : Fin s → Fin (n + 1)} {y y' : 𝒵}
  {A B : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))}
  (hy : Q.obj y = ModuleFibre.withModule (oneColour n false) s)
  (hy' : Q.obj y' = ModuleFibre.withModule (oneColour n false) s) {γ : c.obj y ⟶ pulledCrystal hg A}
  (hγ : (indexFunctor p).IsHomLift (𝟙 (baseColour.{u + 1} n)) γ)
  {γ' : c.obj y' ⟶ pulledCrystal hg B}
  (hγ' : (indexFunctor p).IsHomLift (𝟙 (baseColour.{u + 1} n)) γ')

/-- Maps of crystals. -/
theorem CrystalOps.comp_op (r : (⟨BaseSlots.pairSlots id l, y, hy⟩ :
      BaseChange (BaseSlots.forget.{u} (Fin (n + 1))) Q) ⟶ ⟨BaseSlots.pairSlots id l, y', hy'⟩)
    (α : A ⟶ B) (h : c.map r.total ≫ γ' = γ ≫ (mapHo g).map ((tupleCrystal X n hm).map α).1) :
    OpTo.comp ((T.read (n + 1)).map r) (K.op (CrystalOps.colourMap (l := l) hy' hγ')) =
      OpTo.map (K.op (CrystalOps.colourMap (l := l) hy hγ))
        ((pullbackColourMap hm (G.tuple (n + 1))).map α) :=
  (K.op_comp r _).symm.trans ((congrArg K.op (CommonLabels.hom_ext_total h)).trans
    (K.op_map α _))

/-- **Maps of crystals over maps of labels.** -/
theorem CrystalOps.comp_op_relabel {s' : ℕ} (φ : Fin (m + 1) → Fin (n + 1))
    {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} m))} {l : Fin s' → Fin (m + 1)}
    (hy : Q.obj y = ModuleFibre.withModule (oneColour m false) s')
    {γ : c.obj y ⟶ pulledCrystal hg A}
    (hγ : (indexFunctor p).IsHomLift (𝟙 (baseColour.{u + 1} m)) γ) {l' : Fin s → Fin (n + 1)}
    (r : (BaseSlots.relabelObjects Q φ).obj (⟨BaseSlots.pairSlots id l, y, hy⟩ :
      BaseChange (BaseSlots.forget.{u} (Fin (m + 1))) Q) ⟶ ⟨BaseSlots.pairSlots id l', y', hy'⟩)
    {ψ : (relabelObjects φ).obj ((crystalPoint X m hm).obj A) ⟶ (crystalPoint X n hm).obj B}
    {f : (crystalRelabel X hm φ).obj A ⟶ B}
    (hψ : (crystalOp hm B).comp ((crystalRead X n hm).map ψ) =
      (CrystalOp.relabel φ (crystalOp hm A)).map f)
    (h : c.map r.total ≫ γ' = γ ≫ (mapHo g).map ψ.total) :
    OpTo.comp ((T.read (n + 1)).map r) (K.op (CrystalOps.colourMap (l := l') hy' hγ')) =
      OpTo.map (T.relabel φ (K.op (CrystalOps.colourMap (l := l) hy hγ)))
        (eqToHom (G.relabel_pullCrystals φ A) ≫ (pullbackColourMap hm (G.tuple (n + 1))).map f) :=
  (K.op_comp r _).symm.trans ((congrArg K.op (CommonLabels.hom_ext_total h)).trans
    (K.op_relabel φ _ hψ))

end Colours

namespace CrystalFunctor

variable {P₀ hg₀ c₀ P hg c F} {G : PointedSpaces X} {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)]
  {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)] {I : ∀ n, ℳ n ⥤ sheafColours (G.space n)}
  {T : BundleRead G P Z I} {hc : KeepsLifts P (indexFunctor p) HeckeActionOperad.algebraPart c}
  (K : CrystalOps T hg hm hc) (Φ : CrystalFunctor P₀ hg₀ c₀ P hg c F hm) {m n s t : ℕ}
  {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))} {v : 𝒴} (x : CrystalPair P₀ hg₀ c₀ A s v)
  {M : ℳ s} {i : F.obj v ≅ (T.module s).obj M}
  (hi : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} s)) i.hom) (l : Fin s → Fin (n + 1))

include Φ hi in
theorem isStronglyCocartesian_module :
    P.IsStronglyCocartesian (forgetColours (oneColour n false) s) (F.map x.module ≫ i.hom) :=
  (Φ.keepsLifts.isStronglyCocartesian x.isStronglyCocartesian_module).comp_right_id
    (U := HeckeActionOperad.moduleObject s) (.of_iso _ _ i)

/-- **A crystal beside a module**, read as two sheaves. -/
def pair : BasePair T id l (F.obj x.object) ((pullbackColourMap hm (G.tuple (n + 1))).obj A) M :=
  K.pair (@IsHomLift.domain_eq _ _ _ _ P _ _ _ _ _ _
      (Φ.isStronglyCocartesian_module x hi).toIsHomLift)
    (Φ.isStronglyCocartesian_colour x.isStronglyCocartesian_colour)
      (Φ.isStronglyCocartesian_module x hi)

variable {l} {N : 𝒴} {h : x.object ⟶ N} (hh : P₀.IsHomLift (actingCrystal n l) h) {L : ℳ (n + 1)}
  {j : F.obj N ≅ (T.module (n + 1)).obj L}
  (hj : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j.hom)

include Φ hh hj in
theorem isHomLift_action :
    P.IsHomLift (pairAction.{u} false id l : ModuleFibre.withModule (oneColour.{u} n false) s ⟶ _)
      (F.map h ≫ j.hom) :=
  (Φ.keepsLifts.isHomLift hh).comp_right_id hj

/-- **The action of a crystal** as a map of sheaves. -/
def value : (pullbackColourMap hm (G.tuple (n + 1))).obj A ⊗ (G.pullSheaves l).obj ((I s).obj M) ⟶
    (I (n + 1)).obj L :=
  (Φ.pair K x hi l).value (Φ.isHomLift_action x hh hj)

/-- **Maps of crystals and of modules** give maps of the values. -/
theorem value_map {B : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))} {v' : 𝒴}
    {x' : CrystalPair P₀ hg₀ c₀ B s v'} {M' : ℳ s} {i' : F.obj v' ≅ (T.module s).obj M'}
    (hi' : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} s)) i'.hom)
    {r : x.object ⟶ x'.object}
    (hr : P₀.IsHomLift (𝟙 (⟨baseColour.{u + 1} n, s⟩ : PlainOperator.{u + 1})) r) {α : A ⟶ B}
    (hα : c₀.map r ≫ x'.colour = x.colour ≫ (mapHo g₀).map ((tupleCrystal X n hm).map α).1)
    {w : v ⟶ v'} (hw : r ≫ x'.module = x.module ≫ w) {β : M ⟶ M'}
    (hβ : i.hom ≫ (T.module s).map β = F.map w ≫ i'.hom) {N' : 𝒴} {h' : x'.object ⟶ N'}
    (hh' : P₀.IsHomLift (actingCrystal n l) h') {L' : ℳ (n + 1)}
    {j' : F.obj N' ≅ (T.module (n + 1)).obj L'}
    (hj' : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j'.hom) {b : N ⟶ N'}
    (hb : h ≫ b = r ≫ h') {κ : L ⟶ L'}
    (hκ : j.hom ≫ (T.module (n + 1)).map κ = F.map b ≫ j'.hom) :
    Φ.value K x hi hh hj ≫ (I (n + 1)).map κ =
      ((pullbackColourMap hm (G.tuple (n + 1))).map α ⊗ₘ (G.pullSheaves l).map ((I s).map β)) ≫
        Φ.value K x' hi' hh' hj' := by
  let p : (Φ.pair K x hi l).object ⟶ (Φ.pair K x' hi' l).object :=
    ⟨𝟙 _, F.map r, Φ.keepsLifts.isHomLift hr⟩
  refine (Φ.pair K x hi l).value_map (Φ.pair K x' hi' l) p ?_ ?_ _ _ ?_
  · exact K.comp_op _ _ _ _ p α ((Φ.colour_comp r x'.colour).symm.trans
      ((congrArg Φ.colour hα).trans (Φ.colour_map x.colour _)))
  · change F.map r ≫ F.map x'.module ≫ i'.hom = (F.map x.module ≫ i.hom) ≫ _
    rw [Category.assoc, hβ, ← F.map_comp_assoc, hw, F.map_comp_assoc]
  · change (F.map h ≫ j.hom) ≫ _ = F.map r ≫ F.map h' ≫ j'.hom
    rw [Category.assoc, hκ, ← F.map_comp_assoc, hb, F.map_comp_assoc]

/-- **Maps of crystals over maps of labels** give maps of the values over them. -/
theorem value_relabel (φ : Fin (n + 1) → Fin (m + 1))
    {B : ColoursQCoh hm (tuplesDeRham X (Labels.{u} m))}
    {x' : CrystalPair P₀ hg₀ c₀ B s v} {l' : Fin s → Fin (m + 1)} (hl : ∀ i, φ (l i) = l' i)
    {r : x.object ⟶ x'.object} (hr : P₀.IsHomLift (relabelBeside φ s) r)
    {ψ : (relabelObjects φ).obj ((crystalPoint X n hm).obj A) ⟶ (crystalPoint X m hm).obj B}
    {f : (crystalRelabel X hm φ).obj A ⟶ B}
    (hψ : (crystalOp hm B).comp ((crystalRead X m hm).map ψ) =
      (CrystalOp.relabel φ (crystalOp hm A)).map f)
    (hα : c₀.map r ≫ x'.colour = x.colour ≫ (mapHo g₀).map ψ.total)
    (hw : r ≫ x'.module = x.module) {N' : 𝒴} {h' : x'.object ⟶ N'}
    (hh' : P₀.IsHomLift (actingCrystal m l') h') {L' : ℳ (m + 1)}
    {j' : F.obj N' ≅ (T.module (m + 1)).obj L'}
    (hj' : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (m + 1))) j'.hom) {b : N ⟶ N'}
    (hb : h ≫ b = r ≫ h') {κ : (T.module (n + 1)).obj L ⟶ (T.module (m + 1)).obj L'}
    (hκ : P.IsHomLift (CommonSlots.changeLabels φ).1 κ) (hκb : j.hom ≫ κ = F.map b ≫ j'.hom) :
    μ (G.pullSheaves φ) _ _ ≫ (G.pullSheaves φ).map (Φ.value K x hi hh hj) ≫
        BundleRead.sheafHom hκ =
      ((eqToHom (G.relabel_pullCrystals φ A) ≫ (pullbackColourMap hm (G.tuple (m + 1))).map f) ⊗ₘ
        eqToHom (G.pullSheaves_comp hl ((I s).obj M)).symm) ≫ Φ.value K x' hi hh' hj' := by
  let p : (BaseSlots.relabelObjects P φ).obj (Φ.pair K x hi l).object ⟶
      (Φ.pair K x' hi l').object :=
    ⟨BaseSlots.relabelPair φ hl, F.map r, Φ.keepsLifts.isHomLift hr⟩
  refine (Φ.pair K x hi l).value_colour_square _ hκ (Φ.pair K x' hi l') p ?_ hl ?_ _ ?_
  · exact K.comp_op_relabel _ _ φ _ _ p hψ ((Φ.colour_comp r x'.colour).symm.trans
      ((congrArg Φ.colour hα).trans (Φ.colour_map x.colour _)))
  · change F.map r ≫ F.map x'.module ≫ i.hom = F.map x.module ≫ i.hom
    rw [← F.map_comp_assoc, hw]
  · change (F.map h ≫ j.hom) ≫ _ = F.map r ≫ F.map h' ≫ j'.hom
    rw [Category.assoc, hκb, ← F.map_comp_assoc, hb, F.map_comp_assoc]

end CrystalFunctor

end SatakeTheory.MainEquivalence
