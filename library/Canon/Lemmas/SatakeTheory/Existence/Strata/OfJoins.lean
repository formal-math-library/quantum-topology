import Canon.Lemmas.SatakeTheory.Existence.Joins.JoinObjects
import Canon.Lemmas.SatakeTheory.Existence.LabelCounts
import Canon.Lemmas.SatakeTheory.Existence.SplitProducts
import Canon.Lemmas.SatakeTheory.Existence.Strata.Functors
import Canon.Lemmas.SatakeTheory.Existence.Strata.OfColours

/-!
# Functors on separate tuples extend to all tuples

Let a functor be given on the tuples of colours with separate labels, over the operators of the
factorisation operad, whose values are exterior products, with split products and an exchange of two
steps.  Where triangulated fibres have strata on which maps are determined, its joins form a functor
on all tuples.  A quotient of the joins extends the given functor, so that maps along which one
input goes to each separate label are universal.

## Main definitions and results

* `SatakeTheory.IsSplitExterior P K`: the hypotheses on the functor.
* `SatakeTheory.Stratification.Realisation.exists_isSplit`: the functor of joins.
* `SatakeTheory.Stratification.Realisation.IsStratified`: universal maps to separate labels.
* `SatakeTheory.Stratification.Realisation.exists_isStratified`: the extension.
-/

universe v v' v'' u u' u'' w

open CategoryTheory Limits Pretriangulated Functor InfinityCat LanglandsStatement
  FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory

section Labels

variable {X Y Z : FactorisationOperad.{w}} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- A label of a composite passes through a label. -/
theorem goesTo_comp_iff {x : HeckeLabel X} {z : HeckeLabel Z} :
    GoesTo (f ≫ g) x z ↔ ∃ y, GoesTo f x y ∧ GoesTo g y z := by
  refine ⟨fun ⟨h, hz⟩ => ?_, fun ⟨y, ⟨hf, hy⟩, hg, hz⟩ => ⟨comp_eq_some hf hg, ?_⟩⟩
  · obtain ⟨b, hb, hc⟩ := exists_of_comp_eq_some h
    exact ⟨⟨⟨b, f.hecke_of_meets hb x.1.2⟩, f.label x.1.1 b hb x.2⟩, ⟨hb, rfl⟩, hc,
      (Hom.comp_label f g hb hc x.2).symm.trans hz⟩
  · exact (Hom.comp_label f g hf hg x.2).trans ((congrArg _ hy).trans hz)

/-- Labels from one label each, along a composite. -/
theorem existsUnique_goesTo_comp (hf : ∀ y, ∃! x, GoesTo f x y) (hg : ∀ z, ∃! y, GoesTo g y z)
    (z : HeckeLabel Z) : ∃! x, GoesTo (f ≫ g) x z := by
  obtain ⟨y, hy, hu⟩ := hg z
  obtain ⟨x, hx, hu'⟩ := hf y
  refine ⟨x, goesTo_comp_iff.2 ⟨y, hx, hy⟩, fun x' hx' => ?_⟩
  obtain ⟨y', h, h'⟩ := goesTo_comp_iff.1 hx'
  obtain rfl := hu y' h'
  exact hu' x' h

/-- Each label goes to itself along the identity. -/
theorem existsUnique_goesTo_id (x : HeckeLabel X) : ∃! y, GoesTo (𝟙 X) y x :=
  have h (y : HeckeLabel X) : GoesTo (𝟙 X) y y := ⟨rfl, rfl⟩
  ⟨x, h x, fun y hy => (h y).unique hy⟩

/-- Each label of a tuple comes from one step. -/
theorem existsUnique_goesTo_joinLabels (X : FactorisationOperad.{w}) (y : HeckeLabel X) :
    ∃! x, GoesTo (joinLabels X) x y := by
  obtain ⟨⟨b, hb⟩, j⟩ := y
  have hn : joinIndex X (numberOf b hb j) = some b := congrArg some (labelPosition_numberOf hb j)
  refine ⟨⟨⟨numberOf b hb j, rfl⟩, (0 : Fin 1)⟩, ⟨hn, joinLabel_numberOf hb j hn (0 : Fin 1)⟩,
    fun ⟨⟨c, hc⟩, i⟩ ⟨h, hj⟩ => ?_⟩
  obtain rfl : c = numberOf b hb j := (eq_numberOf h i).trans (congrArg _ hj)
  exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim (α := Fin 1) _ _))

/-- Each label of a part where labels stay apart comes from one label. -/
theorem RestrictsTo.existsUnique_goesTo {a : Fin X.index.card} (hf : RestrictsTo f a ⊥ ⊥)
    (y : HeckeLabel Y) : ∃! x, GoesTo f x y := by
  obtain ⟨x, hx⟩ := exists_goesTo f y
  refine ⟨x, hx, fun x' hx' => ?_⟩
  obtain ⟨⟨c, hc⟩, k⟩ := y
  obtain ⟨⟨b, hb⟩, i⟩ := x
  obtain ⟨⟨b', hb'⟩, i'⟩ := x'
  obtain ⟨h, hi⟩ := hx
  obtain ⟨h', hi'⟩ := hx'
  obtain ⟨s, hs, hsu, hR, -⟩ := hf.exists_label
  obtain rfl : c = s := hsu c
  obtain rfl : b = a := (hf.existsUnique c).unique h hs
  obtain rfl : b' = b := (hf.existsUnique c).unique h' hs
  obtain rfl : i' = i := (hR i' i).1 (hi'.trans hi.symm)
  rfl

end Labels

variable {𝒳 : Type u''} [Category.{v''} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}

variable (P) in
/-- A functor on the tuples with separate labels whose values are exterior products of its value
over one label, and whose products are split. -/
structure IsSplitExterior (K : SeparateTuple.{w} ⥤ 𝒳) : Prop extends IsExteriorFunctor P K where
  isStronglyCocartesian_of_existsUnique {U V : SeparateTuple.{w}} (f : U ⟶ V)
    (hf : ∀ y, ∃! x, GoesTo f.hom x y) : P.IsStronglyCocartesian f.hom (K.map f)
  isSplitOver_map {U V : SeparateTuple.{w}} (f : U ⟶ V) : IsSplitOver P f.hom (K.map f)

variable {K : SeparateTuple.{w} ⥤ 𝒳}

variable (K) in
/-- The values of a functor at several steps. -/
abbrev stepValues (m : ℕ) : 𝒳 :=
  K.obj (separateSteps m)

namespace StratifiedObject

variable {X : FactorisationOperad.{w}} {J : StratifiedObject P K X}

/-- A join restricts to its universal image where labels stay apart. -/
theorem isStronglyCocartesian_restrict (hK : IsSplitExterior P K)
    (hJ : IsJoin hK.toIsExteriorFunctor J) {U : SeparateTuple.{w}} (r : X ⟶ U.obj)
    (hr : ∀ y, ∃! x, GoesTo r x y) : P.IsStronglyCocartesian r (J.restrict r) := by
  obtain ⟨p, hp, hp'⟩ := hJ
  refine isStronglyCocartesian_of_comp hp' ?_ (J.isHomLift_restrict r)
  rw [hp.comp_restrict r]
  exact hK.isStronglyCocartesian_of_existsUnique (U := separateSteps _)
    (ObjectProperty.homMk (joinLabels X ≫ r))
    (existsUnique_goesTo_comp (existsUnique_goesTo_joinLabels X) hr)

/-- The restrictions of a join are split. -/
theorem isSplitOver_restrict (hK : IsSplitExterior P K)
    (hJ : IsJoin hK.toIsExteriorFunctor J) {U : SeparateTuple.{w}} (r : X ⟶ U.obj) :
    IsSplitOver P r (J.restrict r) := by
  obtain ⟨p, hp, hp'⟩ := hJ
  refine IsSplitOver.of_comp hp' (J.isHomLift_restrict r) ?_
  rw [hp.comp_restrict r]
  exact hK.isSplitOver_map (U := separateSteps _) (ObjectProperty.homMk (joinLabels X ≫ r))

end StratifiedObject

variable {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]

/-- The restriction to an open part keeps the labels of a colour apart. -/
theorem HasColourStrata.restrictsTo_toOpen
    {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} (h : HasColourStrata T)
    {X : FactorisationOperad.{w}} (a : Fin X.index.card) :
    RestrictsTo (h.stratification.toOpen a) a ⊥ ⊥ :=
  (exists_restrictsTo X a le_rfl bot_le).choose_spec.choose_spec

namespace Stratification.Realisation

section Images

variable {S : Stratification 𝒯} (M : S.Realisation P)

/-- The universal images of given objects over several steps. -/
def stepImages (Z : ℕ → 𝒳) (X : FactorisationOperad.{w}) : ObjectProperty (𝒯 X) := fun A =>
  ∃ (m : ℕ) (g : steps m ⟶ X) (φ : Z m ⟶ (M.incl X).obj A), P.IsStronglyCocartesian g φ

variable {M} {X Y : FactorisationOperad.{w}} {A : 𝒯 X} {Z : ℕ → 𝒳}

/-- Transports of universal images are universal images. -/
theorem stepImages_transport (hA : M.stepImages Z X A) (f : X ⟶ Y) :
    M.stepImages Z Y ((S.transport f).obj A) := by
  obtain ⟨m, g, φ, hφ⟩ := hA
  have := M.isStronglyCocartesian f A
  exact ⟨m, g ≫ f, φ ≫ (M.push f).app A, inferInstance⟩

/-- Isomorphic objects have the same universal images. -/
theorem stepImages_of_iso {Z' : ℕ → 𝒳} (i : ∀ m, Z m ≅ Z' m)
    (hi : ∀ m, P.IsHomLift (𝟙 (steps m)) (i m).hom) (hA : M.stepImages Z' X A) :
    M.stepImages Z X A := by
  obtain ⟨m, g, φ, hφ⟩ := hA
  have := hi m
  exact ⟨m, g, (i m).hom ≫ φ, isStronglyCocartesian_comp (IsStronglyCocartesian.of_isIso P _ _) hφ
    (Category.id_comp g).symm⟩

variable (M) in
/-- A functor on all tuples is universal where one input goes to each separate label, and its values
have no maps to negative shifts. -/
structure IsStratified (𝒩 : ∀ X, ObjectProperty (𝒯 X)) (F : FactorisationOperad.{w} ⥤ 𝒳) :
    Prop where
  isHomLift {X Y : FactorisationOperad.{w}} (f : X ⟶ Y) : P.IsHomLift f (F.map f)
  isStronglyCocartesian {X U : FactorisationOperad.{w}} (f : X ⟶ U) (hU : ∃ c, IsSeparateAt U c)
    (hf : ∀ {x x' u}, GoesTo f x u → GoesTo f x' u → x.1 = x'.1) :
    P.IsStronglyCocartesian f (F.map f)
  isStronglyCocartesian_joinLabels (X : FactorisationOperad.{w})
    (hX : ∀ b, (X.colour b).isHecke = true → (X.colour b).cluster = ⊥) :
    P.IsStronglyCocartesian (joinLabels X) (F.map (joinLabels X))
  target {X : FactorisationOperad.{w}} {A : 𝒯 X} (i : F.obj X ≅ (M.incl X).obj A)
    (hi : P.IsHomLift (𝟙 X) i.hom) : 𝒩 X A
  eq_zero {X Y : FactorisationOperad.{w}} (f : X ⟶ Y) {A : 𝒯 X} (i : F.obj X ≅ (M.incl X).obj A)
    (hi : P.IsHomLift (𝟙 X) i.hom) {N : 𝒯 Y} (hN : 𝒩 Y N)
    (φ : (S.transport f).obj A ⟶ N⟦(-1 : ℤ)⟧) : φ = 0

end Images

variable {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} {h : HasColourStrata T}
  (M : h.stratification.Realisation P) {𝒥 𝒩 : ∀ X, ObjectProperty (𝒯 X)}
  (hr : h.stratification.IsRigid 𝒥 𝒩)
  (h𝒥 : ∀ X, M.stepImages (stepValues K) X ≤ 𝒥 X) (himg : HasImages P)

include hr h𝒥 himg

/-- **Maps from steps** to an object that is given where labels stay apart are known there. -/
theorem eq_of_isMap (hK : IsExteriorFunctor P K) {Y : FactorisationOperad.{w}}
    {B : StratifiedObject P K Y} (hB : ∀ {U : SeparateTuple.{w}} (r : Y ⟶ U.obj),
      (∀ y, ∃! x, GoesTo r x y) → P.IsStronglyCocartesian r (B.restrict r))
    {N : 𝒯 Y} (hN : 𝒩 Y N) (i : B.obj ≅ (M.incl Y).obj N) (hi : P.IsHomLift (𝟙 Y) i.hom)
    {m : ℕ} (g : steps m ⟶ Y) (χ χ' : (stratifiedSteps hK m).obj ⟶ B.obj)
    (hχ : StratifiedObject.IsMap (stratifiedSteps hK m) B g χ)
    (hχ' : StratifiedObject.IsMap (stratifiedSteps hK m) B g χ') : χ = χ' := by
  obtain ⟨F, p, hp⟩ := himg g (stratifiedSteps hK m).obj (hK.obj_eq _)
  obtain ⟨A, e, he⟩ := M.exists_iso F (IsHomLift.codomain_eq P g p)
  have := IsStronglyCocartesian.of_isIso P (𝟙 Y) e.hom
  have hp' : P.IsStronglyCocartesian g (p ≫ e.hom) := by
    simpa using (inferInstance : P.IsStronglyCocartesian (g ≫ 𝟙 Y) (p ≫ e.hom))
  have := hχ.isHomLift
  have := hχ'.isHomLift
  obtain ⟨α, hα, -⟩ := M.existsUnique_desc _ hp' (χ ≫ i.hom) inferInstance
  obtain ⟨α', hα', -⟩ := M.existsUnique_desc _ hp' (χ' ≫ i.hom) inferInstance
  suffices hαα' : α = α' by
    rw [← cancel_mono i.hom, ← hα, ← hα', hαα']
  rw [← sub_eq_zero]
  refine hr.eq_zero_of_toOpen (h𝒥 _ _ ⟨m, g, _, hp'⟩) hN _ fun a => ?_
  -- on an open part both are given by the restriction
  have hra := h.restrictsTo_toOpen a
  let r := h.stratification.toOpen a
  have : (h.stratification.transport r).Additive := (h.isExact hra.toIsUnaryMap).additive
  refine (Functor.map_sub _).trans (sub_eq_zero.2 ?_)
  let U : SeparateTuple.{w} := ⟨h.stratification.openPart a, fun b => by
    obtain ⟨c, hc, hcl⟩ := h.stratification.isStratum_openPart a
    rwa [hc b]⟩
  have := M.isStronglyCocartesian r A
  have := M.isStronglyCocartesian r N
  have := hB (U := U) r hra.existsUnique_goesTo
  obtain ⟨θ, ⟨hθ, e'⟩, -⟩ := IsStronglyCocartesian.universal_property P r
    (B.restrict (U := U) r) (𝟙 _) r (Category.comp_id r).symm (i.hom ≫ (M.push r).app N)
  have hn (β : A ⟶ N) : (M.push r).app A ≫ (M.incl _).map ((h.stratification.transport r).map β) =
    (M.incl _).map β ≫ (M.push r).app N := ((M.push r).naturality β).symm
  refine (M.existsUnique_desc ((p ≫ e.hom) ≫ (M.push r).app A) (f := g ≫ r) inferInstance
    (χ ≫ i.hom ≫ (M.push r).app N) inferInstance).unique ?_ ?_
  · rw [Category.assoc, hn, ← Category.assoc, hα, Category.assoc]
  · rw [Category.assoc, hn, ← Category.assoc, hα', Category.assoc, ← e', ← Category.assoc,
      ← Category.assoc, hχ.comp_restrict (U := U) r, hχ'.comp_restrict (U := U) r]

variable (h𝒩 : ∀ {X : FactorisationOperad.{w}} {N : 𝒯 X}, (∀ {U : FactorisationOperad.{w}}
  (r : X ⟶ U), IsUnaryMap r → (∃ c, IsSeparateAt U c) →
    M.stepImages (stepValues K) U ((T r).obj N)) → 𝒩 X N)

include h𝒩

/-- **The functor of joins.** -/
theorem exists_isSplit (E : PairExchange P K) (hP : HasMembers P) (hK : IsSplitExterior P K) :
    ∃ (J : FactorisationOperad.{w} ⥤ 𝒳) (θ : ObjectProperty.ι IsSeparate.{w} ⋙ J ≅ K),
      (∀ U, P.IsHomLift (𝟙 U.obj) (θ.hom.app U)) ∧ M.IsSplit J 𝒥 𝒩 IsSeparate ∧
      (∀ {X U : FactorisationOperad.{w}} (r : X ⟶ U), IsSeparate U → (∀ y, ∃! x, GoesTo r x y) →
        P.IsStronglyCocartesian r (J.map r)) ∧
      ∀ X, P.IsStronglyCocartesian (joinLabels X) (J.map (joinLabels X)) := by
  choose J hJ using exists_isJoin himg hK.toIsExteriorFunctor
  choose p hp hp' using hJ
  have hJ : ∀ X, IsJoin hK.toIsExteriorFunctor (J X) := fun X => ⟨p X, hp X, hp' X⟩
  have hobj (X) : P.obj (J X).obj = X :=
    have := (hp X).isHomLift
    IsHomLift.codomain_eq P (joinLabels X) (p X)
  -- the joins lie in the second class
  have hN (X) : ∃ (N : 𝒯 X) (i : (J X).obj ≅ (M.incl X).obj N), P.IsHomLift (𝟙 X) i.hom ∧
      𝒩 X N := by
    obtain ⟨N, i, hi⟩ := M.exists_iso _ (hobj X)
    exact ⟨N, i, hi, h𝒩 fun r _ _ => stepImages_transport ⟨_, joinLabels X, p X ≫ i.hom,
      isStronglyCocartesian_comp (hp' X) (IsStronglyCocartesian.of_isIso P (𝟙 X) i.hom)
        (Category.comp_id _).symm⟩ r⟩
  have hex {X Y : FactorisationOperad.{w}} (f : X ⟶ Y) :
      ∃! φ, StratifiedObject.IsMap (J X) (J Y) f φ := by
    obtain ⟨N, i, hi, hN⟩ := hN Y
    exact (hJ X).existsUnique_isMap E hP himg (hJ Y) (StratifiedObject.isMap_id (hobj Y))
      (M.eq_of_isMap hr h𝒥 himg hK.toIsExteriorFunctor
        (StratifiedObject.isStronglyCocartesian_restrict hK (hJ Y)) hN i hi) f
  let F := StratifiedObject.functor J hex
  have hF {X Y : FactorisationOperad.{w}} (f : X ⟶ Y) :
      StratifiedObject.IsMap (J X) (J Y) f (F.map f) := (hex f).choose_spec.1
  -- over separate labels the joins are the values of `K`
  have hθ (U : SeparateTuple.{w}) : P.IsStronglyCocartesian (𝟙 U.obj) ((J U.obj).restrict (𝟙 _)) :=
    StratifiedObject.isStronglyCocartesian_restrict hK (hJ U.obj) (𝟙 U.obj) existsUnique_goesTo_id
  have hθ' (U : SeparateTuple.{w}) : IsIso ((J U.obj).restrict (𝟙 U.obj)) :=
    have := hθ U
    IsStronglyCocartesian.isIso_of_base_isIso P (𝟙 U.obj) _
  let θ : ObjectProperty.ι IsSeparate.{w} ⋙ F ≅ K :=
    NatIso.ofComponents (fun U => @asIso _ _ _ _ ((J U.obj).restrict (𝟙 U.obj)) (hθ' U))
      fun {U V} f => (((hF f.hom).comp_restrict (𝟙 V.obj)).trans (congrArg (J U.obj).restrict
        ((Category.comp_id f.hom).trans (Category.id_comp f.hom).symm))).trans
          ((J U.obj).restrict_map (𝟙 U.obj) f).symm
  have hθi (U : SeparateTuple.{w}) : P.IsHomLift (𝟙 U.obj) (θ.app U).inv :=
    have := (hθ U).toIsHomLift
    inferInstanceAs (P.IsHomLift (𝟙 U.obj) (@inv _ _ _ _ ((J U.obj).restrict (𝟙 U.obj)) (hθ' U)))
  -- the maps to separate labels are the restrictions
  have hFr {X : FactorisationOperad.{w}} {U : SeparateTuple.{w}} (r : X ⟶ U.obj) :
      F.map r = (J X).restrict r ≫ (θ.app U).inv := by
    refine (Iso.eq_comp_inv (θ.app U)).2 (((hF r).comp_restrict (𝟙 U.obj)).trans ?_)
    rw [Category.comp_id]
  have hFs {X U : FactorisationOperad.{w}} (r : X ⟶ U) (hU : IsSeparate U)
      (h : ∀ y, ∃! x, GoesTo r x y) : P.IsStronglyCocartesian r (F.map r) := by
    have := hθi ⟨U, hU⟩
    rw [hFr (U := ⟨U, hU⟩) r]
    exact isStronglyCocartesian_comp
      (StratifiedObject.isStronglyCocartesian_restrict hK (hJ X) (U := ⟨U, hU⟩) r h)
      (IsStronglyCocartesian.of_isIso P (𝟙 U) _) (Category.comp_id r).symm
  refine ⟨F, θ, fun U => (hθ U).toIsHomLift, ⟨fun f => (hF f).isHomLift, fun {X Y} f A φ hφ =>
    h𝒥 _ _ ⟨_, joinLabels X ≫ f, p X ≫ φ, isStronglyCocartesian_comp (hp' X) hφ rfl⟩,
    fun {X A} q hq hA => h𝒩 fun {U} r hr hU => ?_, fun {U} ⟨c, hc, hcl⟩ b => hc b ▸ hcl,
    fun {X U} ⟨c, hc⟩ f => ?_, fun {X U} r hr hU => ?_, fun {X U} hX r hr hU => ?_,
    fun {X U} r hr hU => ?_⟩, hFs, fun X => ?_⟩
  · obtain ⟨φ, hφ, -⟩ := hA r hr hU
    have hpush := M.isStronglyCocartesian r A
    obtain ⟨χ, hχ, e⟩ := exists_fac (g := 𝟙 U) hφ hpush.toIsHomLift (Category.comp_id r).symm
    exact ⟨_, joinLabels U, p U ≫ χ, isStronglyCocartesian_comp (hp' U)
      (isStronglyCocartesian_of_fac hφ hχ (e ▸ hpush) (Category.comp_id r).symm)
        (Category.comp_id _).symm⟩
  · obtain ⟨Y, x, g, e, hx, hg⟩ := exists_unary_separate f hc
    exact ⟨Y, x, g, hg.cluster_eq, hx, e⟩
  · obtain ⟨y, φ, μ, σ, hφ, hμ, hσ, e, e'⟩ :=
      StratifiedObject.isSplitOver_restrict hK (hJ X) (U := ⟨U, hU⟩) r
    refine ⟨y, φ, μ ≫ (θ.app ⟨U, hU⟩).inv, (θ.app ⟨U, hU⟩).hom ≫ σ, hφ,
      isHomLift_comp_id hμ (hθi ⟨U, hU⟩), isHomLift_comp_id (hθ ⟨U, hU⟩).toIsHomLift hσ, ?_, ?_⟩
    · rw [hFr (U := ⟨U, hU⟩) r, ← e, Category.assoc]
      rfl
    · rw [Category.assoc, reassoc_of% e', Iso.hom_inv_id]
  · obtain ⟨c, hc, hcl⟩ := hU
    obtain ⟨a, R, C, hrR, hRC, hC⟩ := hr.exists_restrictsTo hc
    obtain rfl := le_bot_iff.1 (hC.trans (hX a).le)
    obtain rfl := le_bot_iff.1 hRC
    exact hFs r (fun b => hc b ▸ hcl) hrR.existsUnique_goesTo
  · refine (h.closed_or_restrictsTo hr hU).imp_right fun ⟨a, ha⟩ => ?_
    obtain ⟨c, hc, hcl⟩ := hU
    exact hFs r (fun b => hc b ▸ hcl) ha.existsUnique_goesTo
  · let U := separateSteps.{w} (labelCount X)
    have h₁ : StratifiedObject.IsMap (J U.obj) (J X) (joinLabels X)
        ((J U.obj).restrict (𝟙 U.obj) ≫ p X) :=
      ⟨isHomLift_comp (hθ U).toIsHomLift (hp X).isHomLift (Category.id_comp _).symm, fun r =>
        (Category.assoc _ _ _).trans ((congrArg _ ((hp X).comp_restrict r)).trans
          (((J U.obj).restrict_map (𝟙 U.obj) _).trans
            (congrArg (J U.obj).restrict (Category.id_comp (joinLabels X ≫ r)))))⟩
    rw [(hex (joinLabels X)).unique (hF _) h₁]
    exact isStronglyCocartesian_comp (hθ U) (hp' X) (Category.id_comp _).symm

/-- **A functor on separate tuples extends to all tuples.** -/
theorem exists_isStratified (E : PairExchange P K) (hP : HasMembers P) (hK : IsSplitExterior P K) :
    ∃ (F : FactorisationOperad.{w} ⥤ 𝒳) (θ : K ≅ ObjectProperty.ι IsSeparate.{w} ⋙ F),
      (∀ U, P.IsHomLift (𝟙 U.obj) (θ.hom.app U)) ∧ M.IsStratified 𝒩 F := by
  obtain ⟨J, θ, hθ, hJ, hs, hj⟩ := M.exists_isSplit hr h𝒥 himg h𝒩 E hP hK
  obtain ⟨F, q, k, hk, hF, hq, hq', hu, hN⟩ := hJ.exists_functor hr
  have hsep {U : FactorisationOperad.{w}} (hU : ∃ c, IsSeparateAt U c) : IsSeparate U :=
    hJ.of_isStratum hU
  -- the quotient is the join where labels of Hecke kind are separate
  have hqi (X : FactorisationOperad.{w})
      (hX : ∀ b, (X.colour b).isHecke = true → (X.colour b).cluster = ⊥) : IsIso (q.app X) := by
    refine hq' X fun {U} r hr hU => hs r (hsep hU) fun y => ?_
    obtain ⟨c, hc, hcl⟩ := hU
    obtain ⟨a, R, C, hrR, hRC, hC⟩ := IsUnaryMap.exists_restrictsTo hr hc
    obtain ⟨s, hs', -⟩ := hrR.exists_label
    have ha : (X.colour a).isHecke = true := (hrR.isHecke_eq a s hs').symm.trans
      ((hc s).trans (hc y.1.1).symm ▸ y.1.2)
    obtain rfl := le_bot_iff.1 (hC.trans (hX a ha).le)
    obtain rfl := le_bot_iff.1 hRC
    exact hrR.existsUnique_goesTo y
  have hqs {X Y : FactorisationOperad.{w}} (f : X ⟶ Y) (hX : IsIso (q.app X))
      (hY : IsIso (q.app Y)) (h : P.IsStronglyCocartesian f (J.map f)) :
      P.IsStronglyCocartesian f (F.map f) := by
    refine isStronglyCocartesian_of_comp (IsStronglyCocartesian.of_isIso P (𝟙 X) (q.app X))
      (f := 𝟙 X) ?_ (hF f)
    rw [← q.naturality]
    exact isStronglyCocartesian_comp h (IsStronglyCocartesian.of_isIso P (𝟙 Y) (q.app Y))
      ((Category.id_comp f).trans (Category.comp_id f).symm)
  have hFj (X : FactorisationOperad.{w})
      (hX : ∀ b, (X.colour b).isHecke = true → (X.colour b).cluster = ⊥) :
      P.IsStronglyCocartesian (joinLabels X) (F.map (joinLabels X)) :=
    hqs (joinLabels X) (hqi _ fun b _ => (separateSteps (labelCount X)).2 b) (hqi X hX) (hj X)
  let ι : ObjectProperty.ι IsSeparate.{w} ⋙ J ≅ ObjectProperty.ι IsSeparate.{w} ⋙ F :=
    NatIso.ofComponents (fun U => @asIso _ _ _ _ (q.app U.obj) (hqi _ fun b _ => U.2 b))
      fun f => q.naturality f.hom
  have hι (U : SeparateTuple.{w}) : P.IsHomLift (𝟙 U.obj) ((θ.symm ≪≫ ι).app U).hom :=
    have : P.IsHomLift (𝟙 U.obj) (θ.app U).hom := hθ U
    isHomLift_comp_id (inferInstanceAs (P.IsHomLift (𝟙 U.obj) (θ.app U).inv)) (hq U.obj)
  refine ⟨F, θ.symm ≪≫ ι, hι, hF, fun {X U} f hU hf => ?_, hFj,
    fun {X A} i hi => h𝒩 fun {U} r hr hU => ?_, fun {X Y} f A i hi N hN' φ => ?_⟩
  · obtain ⟨c, hc⟩ := id hU
    obtain ⟨Y, x, g, rfl, hx, hg⟩ := exists_unary_separate f hc
    rw [F.map_comp]
    refine isStronglyCocartesian_comp (hu x hx hg.cluster_eq) (hqs g
      (hqi Y fun b _ => hg.cluster_eq b) (hqi U fun b _ => hsep hU b) (hs g (hsep hU) fun u => ?_))
        rfl
    obtain ⟨y, hy⟩ := exists_goesTo g u
    refine ⟨y, hy, fun y' hy' => ?_⟩
    obtain ⟨z, hz⟩ := exists_goesTo x y
    obtain ⟨z', hz'⟩ := exists_goesTo x y'
    have e := hf (goesTo_comp_iff.2 ⟨y, hz, hy⟩) (goesTo_comp_iff.2 ⟨y', hz', hy'⟩)
    obtain ⟨⟨b, hb⟩, i⟩ := y
    obtain ⟨⟨b', hb'⟩, i'⟩ := y'
    obtain ⟨hz, -⟩ := hz
    obtain ⟨hz', -⟩ := hz'
    obtain rfl : b' = b := Option.some_injective _ (hz'.symm.trans (e ▸ hz))
    obtain ⟨h₁, h₂⟩ := hy
    obtain ⟨h₁', h₂'⟩ := hy'
    obtain rfl : i' = i := hg.injective _ _ h₁ (h₂'.trans h₂.symm)
    rfl
  · have hpush := M.isStronglyCocartesian_comp_push hi r
    obtain ⟨χ, hχ, e⟩ := exists_fac (g := 𝟙 U) (hu r hr (hsep hU)) hpush.toIsHomLift
      (Category.comp_id r).symm
    have hc := isStronglyCocartesian_of_fac (hu r hr (hsep hU)) hχ (e ▸ hpush)
      (Category.comp_id r).symm
    have := hι (separateSteps (labelCount U))
    have h₁ := IsStronglyCocartesian.of_isIso P (𝟙 (steps (labelCount U)))
      ((θ.symm ≪≫ ι).app (separateSteps (labelCount U))).hom
    exact ⟨_, joinLabels U, _, isStronglyCocartesian_comp (isStronglyCocartesian_comp h₁
      (hFj U fun b _ => hsep hU b) (Category.id_comp _).symm) hc (Category.comp_id _).symm⟩
  · have := IsHomLift.eqToHom_domain_lift_id (p := P) (hk X) (IsHomLift.domain_eq P (𝟙 X) i.hom)
    obtain ⟨j, -⟩ := M.exists_iso_of_isStronglyCocartesian i.hom
      (IsStronglyCocartesian.of_isIso P (𝟙 X) i.hom) (eqToHom (hk X))
        (IsStronglyCocartesian.of_isIso P (𝟙 X) _)
    exact (cancel_epi ((T f).map j.inv)).1 (((hN Y).2 f N hN' _).trans comp_zero.symm)

end Stratification.Realisation

end SatakeTheory
