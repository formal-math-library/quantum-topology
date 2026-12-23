import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.FrobeniusPoints
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PointwiseWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StalkEigenvalues
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SubsitePoints
import Canon.StatementNotions.WebsterWilliamson.ClosedPart

/-!
# The stalks of the restriction to an open substack

A Weil sheaf and its restriction to an open substack have the same stalks at the points of the open
substack, with the same Frobenius automorphisms.

## Main results

* `WebsterWilliamson.HasStalkWeights.restriction`,
  `WebsterWilliamson.HasStalkWeights.of_restriction`: the weights of the restriction.
* `WebsterWilliamson.hasStalkWeights_leftAdjoint_iff`: the weights of the extension by zero.
-/

open CategoryTheory Limits Functor

noncomputable section

namespace WebsterWilliamson

open QuotientStack Weil GrothendieckTopology.Point

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  {U : OpenPart S}

section

variable [Algebra.IsAlgebraic k F] {P : (lisseEtaleTopology (openSubstack U) F).Point}
  {Q : (lisseEtaleTopology S F).Point} {ε : P.fiber ⟶ openInclusion F U ⋙ Q.fiber} {R : Type}
  [CommRing R]

variable (ε) in
/-- The map from the stalks of the restriction of a Weil sheaf to the stalks of the sheaf. -/
def restrictedStalk (V : WeilSystem S F R) :
    ((restriction F U R).obj V).obj.a ⋙ P.sheafFiber ⟶ V.obj.a ⋙ Q.sheafFiber where
  app m := fiberMap ε (V.obj.a.obj m).obj
  naturality _ _ f := fiberMap_naturality ε (V.obj.a.map f).hom

variable (hε : (mapElements ε).Initial) {n : ℕ}

include hε

/-- The stalks of a Weil sheaf and of its restriction with compatible Frobenius automorphisms. -/
theorem nonempty_systemStalk_restriction_iso
    {ε' : (frobeniusPoint^[n] P).fiber ⟶ openInclusion F U ⋙ (frobeniusPoint^[n] Q).fiber}
    {f : frobeniusPoint^[n] P ≅ P} {g : frobeniusPoint^[n] Q ≅ Q}
    (h : f.hom.hom ≫ ε' = ε ≫ whiskerLeft (openInclusion F U) g.hom.hom) {V : WeilSystem S F R}
    (hV : restrictedStalk ε' V ≫ stalkFrobeniusPow V n Q =
      stalkFrobeniusPow ((restriction F U R).obj V) n P ≫ restrictedStalk ε V) :
    Nonempty ((systemStalk f).obj ((restriction F U R).obj V) ≅ (systemStalk g).obj V) := by
  have (m : ℕᵒᵖ) : IsIso ((restrictedStalk ε V).app m) := isIso_fiberMap hε _
  have : IsIso (restrictedStalk ε V) := NatIso.isIso_of_isIso_app _
  let i : ((restriction F U R).obj V).obj.a ⋙ P.sheafFiber ≅ V.obj.a ⋙ Q.sheafFiber :=
    asIso (restrictedStalk ε V)
  have h' : restrictedStalk ε V ≫ whiskerLeft V.obj.a g.hom.sheafFiber =
      whiskerLeft ((restriction F U R).obj V).obj.a f.hom.sheafFiber ≫ restrictedStalk ε' V :=
    NatTrans.ext (funext fun m ↦ fiberMap_comp_presheafFiber h (V.obj.a.obj m).obj)
  exact ⟨Endofunctor.Algebra.isoMk i ((Category.assoc ..).symm.trans ((congrArg (· ≫ _) h').trans
    ((Category.assoc ..).trans ((congrArg (_ ≫ ·) hV).trans (Category.assoc ..).symm))))⟩

variable (R)

theorem exists_frobeniusPoint_fiber_hom :
    ∃ ε' : (frobeniusPoint P).fiber ⟶ openInclusion F U ⋙ (frobeniusPoint Q).fiber,
      (mapElements ε').Initial ∧ ∀ V : WeilSystem S F R,
        restrictedStalk ε' V ≫ stalkFrobenius V Q =
          stalkFrobenius ((restriction F U R).obj V) P ≫ restrictedStalk ε V := by
  let σ := (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm
  let i : openInclusion F U ⋙ LisseEtale.conj σ ≅ LisseEtale.conj σ ⋙ openInclusion F U :=
    Iso.refl _
  obtain ⟨ε', h', h⟩ := exists_map_fiber_hom (ModuleCat.{0} R) hε i
  refine ⟨ε', h', fun V ↦ NatTrans.ext (funext fun m ↦ ?_)⟩
  let W := (restriction F U R).obj V
  have h₁ := h (P := (V.obj.a.obj m).obj) (V.obj.str.app m).hom (W.obj.str.app m).hom fun X ↦
    congrArg (· ≫ _) ((V.obj.a.obj m).obj.map_id _).symm
  rw [← sheafFiberMapIso_hom_app] at h₁
  exact h₁.trans ((congrArg (· ≫ _) (sheafFiberMapIso_hom_app (Φ := P) _ _
    (W.obj.a.obj m)).symm).trans (Category.assoc ..).symm)

theorem exists_iterate_frobeniusPoint_fiber_hom (n : ℕ) :
    ∃ ε' : (frobeniusPoint^[n] P).fiber ⟶ openInclusion F U ⋙ (frobeniusPoint^[n] Q).fiber,
      (mapElements ε').Initial ∧ ∀ V : WeilSystem S F R,
        restrictedStalk ε' V ≫ stalkFrobeniusPow V n Q =
          stalkFrobeniusPow ((restriction F U R).obj V) n P ≫ restrictedStalk ε V := by
  induction n generalizing P Q with
  | zero => exact ⟨ε, hε, fun V ↦ (Category.comp_id _).trans (Category.id_comp _).symm⟩
  | succ n h =>
    obtain ⟨ε₁, h₁, h₂⟩ := exists_frobeniusPoint_fiber_hom R hε
    obtain ⟨ε', h', h₃⟩ := h h₁
    exact ⟨ε', h', fun V ↦ (Category.assoc ..).symm.trans ((congrArg (· ≫ _) (h₃ V)).trans
      ((Category.assoc ..).trans ((congrArg (_ ≫ ·) (h₂ V)).trans (Category.assoc ..).symm)))⟩

/-- Every Frobenius automorphism of the stalks of Weil sheaves acts on the stalks of the
restrictions. -/
theorem exists_iso_restriction (g : frobeniusPoint^[n] Q ≅ Q) :
    ∃ f : frobeniusPoint^[n] P ≅ P, ∀ V : WeilSystem S F R,
      Nonempty ((systemStalk f).obj ((restriction F U R).obj V) ≅ (systemStalk g).obj V) := by
  obtain ⟨ε', hε', h⟩ := exists_iterate_frobeniusPoint_fiber_hom R hε n
  have := isIso_of_initial hε
  have := isIso_of_initial hε'
  let f : frobeniusPoint^[n] P ≅ P :=
    isoOfFiberIso (asIso (ε ≫ whiskerLeft (openInclusion F U) g.hom.hom ≫ inv ε'))
  exact ⟨f, fun V ↦ nonempty_systemStalk_restriction_iso hε (ε' := ε')
    (by simp [f, isoOfFiberIso]) (h V)⟩

/-- Every Frobenius automorphism of the stalks of the restrictions acts on the stalks of Weil
sheaves. -/
theorem exists_iso_of_restriction (f : frobeniusPoint^[n] P ≅ P) :
    ∃ g : frobeniusPoint^[n] Q ≅ Q, ∀ V : WeilSystem S F R,
      Nonempty ((systemStalk f).obj ((restriction F U R).obj V) ≅ (systemStalk g).obj V) := by
  obtain ⟨ε', hε', h⟩ := exists_iterate_frobeniusPoint_fiber_hom R hε n
  obtain ⟨e, he⟩ := exists_iso_of_initial hε (ε' := f.hom.hom ≫ ε')
    (initial_equivalence_comp (CategoryOfElements.map f.hom.hom) (mapElements ε'))
  exact ⟨isoOfFiberIso e, fun V ↦ nonempty_systemStalk_restriction_iso hε he.symm (h V)⟩

end

variable [IsAlgClosure k F]

section

/-- The geometric points of an open substack. -/
def openPoint (U : OpenPart S) : GeometricPoint (openSubstack U) F ⥤ GeometricPoint S F where
  obj P := ⟨(openInclusion F U).obj P.scheme, P.value, P.value_comp_structureMap⟩
  map f := ⟨(openInclusion F U).map f.1, f.2⟩

instance : (openPoint (F := F) U).Full where
  map_surjective {P Q} f := by
    obtain ⟨g, hg⟩ := (openInclusion F U).map_surjective (X := P.scheme) (Y := Q.scheme) f.1
    have h := f.2
    rw [← hg] at h
    exact ⟨⟨g, h⟩, Subtype.ext hg⟩

variable {P : GeometricPoint (openSubstack U) F} {Q : GeometricPoint S F}

/-- The points of the schemes over the open substack. -/
theorem exists_openPoint_eq (h : Q.scheme.point ∈ U.1 Q.scheme.ring) :
    ∃ P, (openPoint U).obj P = Q :=
  ⟨⟨⟨⟨Q.scheme.ring, Q.scheme.structureMap, ⟨Q.scheme.point, h⟩⟩, Q.scheme.finiteType,
    isSmooth_mk Q.scheme.isSmooth h⟩, Q.value, Q.value_comp_structureMap⟩, rfl⟩

theorem exists_openPoint_hom (f : Q ⟶ (openPoint U).obj P) :
    ∃ (Q' : GeometricPoint (openSubstack U) F) (g : Q' ⟶ P) (i : (openPoint U).obj Q' ⟶ Q),
      i ≫ f = (openPoint U).map g := by
  obtain ⟨Q', rfl⟩ := exists_openPoint_eq
    (point_mem_of_hom f.1 (OpenPart.map f.1.algHom P.scheme.point.2))
  obtain ⟨g, rfl⟩ := (openPoint U).map_surjective f
  exact ⟨Q', g, 𝟙 _, Category.id_comp _⟩

/-- A point of the open substack has a neighbourhood there. -/
theorem exists_openPoint_hom_of_mem (hQ : Q.point ∈ U.1 F) :
    ∃ P : GeometricPoint (openSubstack U) F, Nonempty ((openPoint U).obj P ⟶ Q) := by
  obtain ⟨X, -, y, -, hX⟩ := exists_point_mem hQ
    (GeometricPoint.mapGerm (Over.mk (𝟙 Q)) (𝟙 Q.scheme))
  obtain ⟨W, f, -⟩ := GeometricPoint.exists_mapGerm_eq y
  obtain ⟨P, h⟩ := exists_openPoint_eq (point_mem_of_hom f (OpenPart.map f.algHom hX))
  exact ⟨P, ⟨eqToHom h ≫ W.hom⟩⟩

variable (g : (openPoint U).obj P ⟶ Q)

theorem initial_openPoint : (Over.post (X := P) (openPoint U) ⋙ Over.map g).Initial := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  refine initial_of_exists_of_isCofiltered _ (fun d ↦ ?_) fun {d c} s s' ↦ ?_
  · obtain ⟨W, a, b, -⟩ := IsCofilteredOrEmpty.cone_objs d (Over.mk g)
    obtain ⟨P', p, i, h⟩ := exists_openPoint_hom b.left
    exact ⟨Over.mk p, ⟨Over.homMk (i ≫ a.left) ((Category.assoc ..).trans ((congrArg (i ≫ ·)
      (a.w.trans b.w.symm)).trans ((Category.assoc ..).symm.trans (congrArg (· ≫ g) h))))⟩⟩
  · obtain ⟨W, a, ha⟩ := IsCofilteredOrEmpty.cone_maps s s'
    obtain ⟨P', p, i, h⟩ := exists_openPoint_hom a.left
    refine ⟨Over.mk (p ≫ c.hom), Over.homMk p, Over.OverMorphism.ext ?_⟩
    exact (congrArg (· ≫ s.left) h.symm).trans ((Category.assoc ..).trans
      (congr(i ≫ ($ha).left).trans ((Category.assoc ..).symm.trans (congrArg (· ≫ s'.left) h))))

include g in
/-- The stalks at a geometric point of an open substack. -/
theorem exists_toPoint_fiber_hom : ∃ ε : P.toPoint.fiber ⟶ openInclusion F U ⋙ Q.toPoint.fiber,
    (mapElements ε).Initial := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have := initial_openPoint g
  let i : openPoint (F := F) U ⋙ GeometricPoint.forget ≅
    GeometricPoint.forget ⋙ openInclusion F U := Iso.refl _
  let i' : (Over.post (X := P) (openPoint U) ⋙ Over.map g) ⋙ Over.forget Q ≅
    Over.forget P ⋙ openPoint U := Iso.refl _
  obtain ⟨ε, hε, -⟩ := exists_fiber_hom_of_initial (F := openInclusion F U)
    (p := Over.forget P ⋙ GeometricPoint.forget) (q := Over.forget Q ⋙ GeometricPoint.forget)
    (t := Over.post (X := P) (openPoint U) ⋙ Over.map g) ((Functor.associator ..).symm ≪≫
      isoWhiskerRight i' _ ≪≫ Functor.associator .. ≪≫ isoWhiskerLeft _ i ≪≫
        (Functor.associator ..).symm)
  exact ⟨ε, hε⟩

end

variable {O : Type} [CommRing O] [IsDomain O] [CharZero O] {A : Set ℤ}

/-- The restriction of a Weil sheaf to an open substack has the weights of the sheaf. -/
theorem HasStalkWeights.restriction {V : WeilSystem S F O} (h : HasStalkWeights V A)
    (U : OpenPart S) : HasStalkWeights ((restriction F U O).obj V) A := fun P n f hn α hα ↦ by
  obtain ⟨ε, hε⟩ := exists_toPoint_fiber_hom (𝟙 ((openPoint U).obj P))
  obtain ⟨g, hg⟩ := exists_iso_of_restriction O hε f
  obtain ⟨e⟩ := hg V
  exact h _ n g hn α (((withEigenvalue α).prop_iff_of_iso ((mapEndomorphism lim).mapIso e)).1 hα)

/-- A Weil sheaf has the weights of its restriction at the points of the open substack. -/
theorem HasStalkWeights.of_restriction {V : WeilSystem S F O}
    (h : HasStalkWeights ((Weil.restriction F U O).obj V) A) {Q : GeometricPoint S F}
    (hQ : Q.point ∈ U.1 F) {n : ℕ} (g : frobeniusPoint^[n] Q.toPoint ≅ Q.toPoint) (hn : n ≠ 0)
    {α : AlgebraicClosure (FractionRing O)} (hα : withEigenvalue α ((frobeniusStalk g).obj V)) :
    ∃ u ∈ A, IsWeilNumber (Nat.card k ^ n) u α := by
  obtain ⟨P, ⟨i⟩⟩ := exists_openPoint_hom_of_mem hQ
  obtain ⟨ε, hε⟩ := exists_toPoint_fiber_hom i
  obtain ⟨f, hf⟩ := exists_iso_restriction O hε g
  obtain ⟨e⟩ := hf V
  exact h P n f hn α (((withEigenvalue α).prop_iff_of_iso ((mapEndomorphism lim).mapIso e)).2 hα)

/-- The extension by zero of a Weil sheaf has the weights of the sheaf. -/
theorem hasStalkWeights_leftAdjoint_iff {V : WeilSystem (openSubstack U) F O} :
    HasStalkWeights ((Weil.restriction F U O).leftAdjoint.obj V) A ↔
      HasStalkWeights V A := by
  let adj := Adjunction.ofIsRightAdjoint (Weil.restriction F U O)
  have : IsIso adj.unit := (Adjunction.Triple.mk adj
    (.ofIsLeftAdjoint (Weil.restriction F U O))).isIso_unit_iff_isIso_counit.2 inferInstance
  refine ⟨fun h ↦ (h.restriction U).of_iso (asIso (adj.unit.app V)), fun h Q n g hn α hα ↦ ?_⟩
  by_cases hQ : Q.point ∈ U.1 F
  · exact (h.of_iso (asIso (adj.unit.app V)).symm).of_restriction hQ g hn hα
  · have h₀ : ¬ withEigenvalue α ((frobeniusStalk g).obj _) :=
      not_withEigenvalue_frobeniusStalk g (isZero_sheafFiber_leftAdjoint hQ V)
    exact (h₀ hα).elim

end WebsterWilliamson
