/-
Based simplicial maps that an extension defines.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Classify.Chart
import Canon.Lemmas.TensorCat.GradedExtension.Classify.ExistsComparison
import Canon.Lemmas.TensorCat.GradedExtension.Invertible

/-!
# Based data of an extension

Data are based at an object when the simplex on it is the base vertex.  For a category with
degrees in the group, an extension has a chart over data based at every object: the components
with the identification of `C` with the trivial one.

* `TensorCat.BimodClass.NerveData.IsBasedAt`: based data, with the criterion `isBasedAt_of`.
* `TensorCat.GradedExtension.unitComparison`: the comparison of the unit with itself.
* `TensorCat.GradedExtension.exists_chart`: an extension has a based chart.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory Opposite Simplicial

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w t v' u'

namespace BimodClass.NerveData

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {J : Type u'} [Category.{v'} J]

/-- The simplex of the data on an object is the base vertex. -/
def IsBasedAt (D : (brauerPicardClass k C).NerveData J) (j : J) : Prop :=
  D.simplex (ComposableArrows.mk₀ j) = brauerPicardVertex C

theorem isBasedAt_of {D : (brauerPicardClass k C).NerveData J} {j : J}
    (h₁ : D.obj (𝟙 j) = (brauerPicardClass k C).unit)
    (h₂ : HEq (D.comp (Category.id_comp (𝟙 j)))
      (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)))
    (h₃ : HEq (D.assoc (Category.id_comp (𝟙 j)) (Category.id_comp (𝟙 j)) (Category.id_comp (𝟙 j))
      (Category.id_comp (𝟙 j))) (BimodClass.leftUnitAssocIso (FinBimodCat.regular C))) :
    D.IsBasedAt j :=
  Simplex.ext' (fun _ _ _ => h₁) (fun _ _ => h₂) (fun _ _ _ => h₃)

variable {D : (brauerPicardClass k C).NerveData J} {j : J} (h : D.IsBasedAt j)

include h

theorem IsBasedAt.obj_id : D.obj (𝟙 j) = (brauerPicardClass k C).unit :=
  congrArg (fun x => x.edge 0 0 le_rfl) h

theorem IsBasedAt.comp_id : HEq (D.comp (Category.id_comp (𝟙 j)))
    (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)) :=
  congr_arg_heq (fun x => x.triangle (i := 0) (j := 0) (l := 0) le_rfl le_rfl) h

theorem IsBasedAt.assoc_id : HEq (D.assoc (Category.id_comp (𝟙 j)) (Category.id_comp (𝟙 j))
    (Category.id_comp (𝟙 j)) (Category.id_comp (𝟙 j)))
      (BimodClass.leftUnitAssocIso (FinBimodCat.regular C)) :=
  congr_arg_heq (fun x => x.tetrahedron (i := 0) (j := 0) (l := 0) (m := 0) le_rfl le_rfl le_rfl) h

end BimodClass.NerveData

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  (E : GradedExtension C G)

/-- The identification of `C` with the trivial component, into the extension. -/
abbrev unitMap : FinBimodCat.regular C ⟶ E.toBimod :=
  E.ιBimod ≫ E.componentIncl 1

instance : (intoTotal E.unitMap).Full :=
  componentFunctor_full E.ιBimod E.ι_isEquivalence

instance : (intoTotal E.unitMap).Faithful :=
  componentFunctor_faithful E.ιBimod E.ι_isEquivalence

theorem leftLineator_unitMap (c a : C.carrier) :
    leftLineator E.unitMap c a = δ E.incl c a :=
  Category.comp_id _

theorem rightLineator_unitMap (a c : C.carrier) :
    rightLineator E.unitMap a c = δ E.incl a c :=
  Category.comp_id _

/-- The tensorator of the identification compares the unit composite with the tensor product. -/
def unitComparison : Comparison (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C))
    E.unitMap E.unitMap E.unitMap where
  iso u v := (Functor.Monoidal.μIso E.incl u v).symm
  naturality_left f v := (δ_natural_left E.incl f v).symm
  naturality_right u {_ _} f := (δ_natural_right E.incl u f).symm
  balancing u β v := by
    erw [leftLineator_unitMap, rightLineator_unitMap]
    exact (Functor.OplaxMonoidal.associativity E.incl u β v).symm
  left d u v := by
    erw [leftLineator_unitMap, leftLineator_unitMap]
    exact (Functor.OplaxMonoidal.associativity E.incl d u v).symm
  right u v d := by
    erw [rightLineator_unitMap, rightLineator_unitMap]
    exact (Functor.OplaxMonoidal.associativity_inv E.incl u v d).symm

theorem assocIso_unitComparison :
    Comparison.assocIso E.unitComparison E.unitComparison E.unitComparison E.unitComparison =
      BimodClass.leftUnitAssocIso (FinBimodCat.regular C) :=
  BimodClass.AssocIso.ext' fun u v x => by
    apply (intoTotal E.unitMap).map_injective
    let m := E.unitComparison.iso u (((FinBimodCat.Composite.leftUnit
      (FinBimodCat.regular C)).functor.functor.obj v).obj x) ≪≫
        whiskerLeftIso ((intoTotal E.unitMap).obj u) (E.unitComparison.iso v x)
    rw [← cancel_mono m.hom]
    exact (Comparison.map_assocMap _ _ _ _ u v x).trans
      (Functor.OplaxMonoidal.associativity E.incl u v x).symm.symm

/-- Invertible categories with equivalences to the components, the trivial one being `C` itself. -/
theorem exists_componentFamily :
    ∃ (M : G → (brauerPicardClass k C).Obj)
      (F : ∀ g, (brauerPicardClass k C).toBimod (M g) ⟶ E.component g),
      (∀ g, (F g).toFunctor.IsEquivalence) ∧ M 1 = (brauerPicardClass k C).unit ∧
        HEq (F 1) E.ιBimod := by
  classical
  let P : G → Type _ := fun g =>
    Σ M : (brauerPicardClass k C).Obj, (brauerPicardClass k C).toBimod M ⟶ E.component g
  let Q : ∀ g, { p : P g // p.2.toFunctor.IsEquivalence } := fun g =>
    if h : g = 1 then h.symm ▸ ⟨⟨(brauerPicardClass k C).unit, E.ιBimod⟩, E.ι_isEquivalence⟩
    else ⟨⟨⟨E.component g, E.isInvertible_component g⟩, 𝟙 (E.component g)⟩,
      inferInstanceAs (𝟭 (E.component g).carrier).IsEquivalence⟩
  have hQ : Q 1 = ⟨⟨(brauerPicardClass k C).unit, E.ιBimod⟩, E.ι_isEquivalence⟩ := dif_pos rfl
  exact ⟨fun g => (Q g).1.1, fun g => (Q g).1.2, fun g => (Q g).2,
    congrArg (fun p => p.1.1) hQ, congr_arg_heq (fun p => p.1.2) hQ⟩

variable {M : G → (brauerPicardClass k C).Obj}
  {F : ∀ g, (brauerPicardClass k C).toBimod (M g) ⟶ E.component g}

theorem exists_unitComparison_heq {g h m : G} (hg : g = 1) (hh : h = 1) (hm : m = 1)
    (hM : M 1 = (brauerPicardClass k C).unit) (hF : HEq (F 1) E.ιBimod) :
    ∃ (c : FinBimodCat.Composite ((brauerPicardClass k C).toBimod (M g))
        ((brauerPicardClass k C).toBimod (M h)) ((brauerPicardClass k C).toBimod (M m)))
      (κ : Comparison c (F g ≫ E.componentIncl g) (F h ≫ E.componentIncl h)
        (F m ≫ E.componentIncl m)),
      HEq c (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)) ∧
        HEq κ E.unitComparison := by
  subst hg hh hm
  revert hF
  generalize F 1 = q
  revert q
  rw [hM]
  rintro q hq
  obtain rfl := eq_of_heq hq
  exact ⟨_, E.unitComparison, HEq.rfl, HEq.rfl⟩

theorem assocIso_heq_of_unitComparison
    {A B D AB BD X : (brauerPicardClass k C).Obj}
    {cP : FinBimodCat.Composite A.1 B.1 AB.1} {cX : FinBimodCat.Composite AB.1 D.1 X.1}
    {cQ : FinBimodCat.Composite B.1 D.1 BD.1} {cY : FinBimodCat.Composite A.1 BD.1 X.1}
    {a : A.1 ⟶ E.toBimod} {b : B.1 ⟶ E.toBimod} {d : D.1 ⟶ E.toBimod} {ab : AB.1 ⟶ E.toBimod}
    {bd : BD.1 ⟶ E.toBimod} {x : X.1 ⟶ E.toBimod} {_ : (intoTotal x).Full}
    {_ : (intoTotal x).Faithful}
    {kP : Comparison cP a b ab} {kX : Comparison cX ab d x} {kQ : Comparison cQ b d bd}
    {kY : Comparison cY a bd x} (hA : A = (brauerPicardClass k C).unit) (hB : B = A) (hD : D = A)
    (hAB : AB = A) (hBD : BD = A) (hX : X = A) (ha : HEq a E.unitMap) (hb : HEq b E.unitMap)
    (hd : HEq d E.unitMap) (hab : HEq ab E.unitMap) (hbd : HEq bd E.unitMap)
    (hx : HEq x E.unitMap)
    (hcP : HEq cP (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)))
    (hcX : HEq cX (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)))
    (hcQ : HEq cQ (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)))
    (hcY : HEq cY (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)))
    (hkP : HEq kP E.unitComparison) (hkX : HEq kX E.unitComparison)
    (hkQ : HEq kQ E.unitComparison) (hkY : HEq kY E.unitComparison) :
    HEq (Comparison.assocIso kP kX kQ kY)
      (BimodClass.leftUnitAssocIso (FinBimodCat.regular C)) := by
  subst hB hD hAB hBD hX hA
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq hd
  obtain rfl := eq_of_heq hab
  obtain rfl := eq_of_heq hbd
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hcP
  obtain rfl := eq_of_heq hcX
  obtain rfl := eq_of_heq hcQ
  obtain rfl := eq_of_heq hcY
  obtain rfl := eq_of_heq hkP
  obtain rfl := eq_of_heq hkX
  obtain rfl := eq_of_heq hkQ
  obtain rfl := eq_of_heq hkY
  exact heq_of_eq E.assocIso_unitComparison

theorem componentFunctor_heq_unitMap {g : G} (hg : g = 1)
    (hM : M 1 = (brauerPicardClass k C).unit) (hF : HEq (F 1) E.ιBimod) :
    HEq (F g ≫ E.componentIncl g) E.unitMap := by
  subst hg
  revert hF
  generalize F 1 = q
  revert q
  rw [hM]
  rintro q hq
  obtain rfl := eq_of_heq hq
  rfl

variable {J : Type u'} [Category.{v'} J] (deg : ∀ {a b : J}, (a ⟶ b) → G)

/-- An extension has a chart over based data on every category with degrees in its group. -/
theorem exists_chart (hdeg : ∀ {a b c : J} (f : a ⟶ b) (g : b ⟶ c),
    deg (f ≫ g) = deg f * deg g) :
    ∃ D : (brauerPicardClass k C).NerveData J,
      (∀ j, D.IsBasedAt j) ∧ Nonempty (E.Chart deg D) := by
  classical
  obtain ⟨M, F, hF, hM, hι⟩ := E.exists_componentFamily
  have hex : ∀ {g h m : G} (_ : g * h = m),
      ∃ (c : FinBimodCat.Composite ((brauerPicardClass k C).toBimod (M g))
          ((brauerPicardClass k C).toBimod (M h)) ((brauerPicardClass k C).toBimod (M m)))
        (κ : Comparison c (F g ≫ E.componentIncl g) (F h ≫ E.componentIncl h)
          (F m ≫ E.componentIncl m)),
        g = 1 → h = 1 → HEq c (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)) ∧
          HEq κ E.unitComparison := by
    intro g h m p
    by_cases hgh : g = 1 ∧ h = 1
    · obtain ⟨hg, hh⟩ := hgh
      obtain ⟨c, κ, hc, hκ⟩ := E.exists_unitComparison_heq (F := F) hg hh
        (show m = 1 by rw [← p, hg, hh, one_mul]) hM hι
      exact ⟨c, κ, fun _ _ => ⟨hc, hκ⟩⟩
    · obtain ⟨c, ⟨κ⟩⟩ := exists_composite_comparison p (F g) (hF g) (F h) (hF h) (F m) (hF m)
      exact ⟨c, κ, fun hg hh => absurd ⟨hg, hh⟩ hgh⟩
  choose c κ hcκ using @hex
  have hd : ∀ {a b d : J} {f : a ⟶ b} {g : b ⟶ d} {h : a ⟶ d}, f ≫ g = h →
      deg f * deg g = deg h := fun {_ _ _ f g _} p => by rw [← p, hdeg]
  let K : E.Comparisons deg :=
    { obj := fun f => M (deg f)
      map := fun f => F (deg f) ≫ E.componentIncl (deg f)
      full := fun f => componentFunctor_full _ (hF _)
      faithful := fun f => componentFunctor_faithful _ (hF _)
      essImage := fun f => componentFunctor_essImage _ (hF _)
      comp := fun p => c (hd p)
      cmp := fun p => κ (hd p) }
  refine ⟨K.data, fun j => ?_, ⟨K.chart⟩⟩
  have h1 : deg (𝟙 j) = 1 := by
    have h := hdeg (𝟙 j) (𝟙 j)
    rw [Category.id_comp] at h
    simpa using h
  have hq := E.componentFunctor_heq_unitMap h1 hM hι
  have hc := hcκ (hd (Category.id_comp (𝟙 j))) h1 h1
  have hobj : M (deg (𝟙 j)) = (brauerPicardClass k C).unit := by rw [h1, hM]
  refine BimodClass.NerveData.isBasedAt_of hobj hc.1 ?_
  exact E.assocIso_heq_of_unitComparison hobj rfl rfl rfl rfl rfl hq hq hq hq hq hq hc.1 hc.1 hc.1
    hc.1 hc.2 hc.2 hc.2 hc.2

end GradedExtension

end TensorCat

end
