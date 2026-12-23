import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Descent.OpenParts
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SlicePart

/-!
# Discs lying in a smaller open subset

The simplices of discs and open subsets whose maps forget no point are closed under factoring
through inclusions of open subsets, in both directions. So the discs over an open subset which lie
in a smaller one are the discs over the smaller one.

## Main definitions

* `Canon.DiscsAndOpens.IsActiveSimplex`
* `Canon.DiscsAndOpens.landedIso`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial TopologicalSpace
open Canon.coherentNerve (Sub compAt constAt objAt)

universe u

namespace Canon.DiscsAndOpens

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E} {U W : Opens M.carrier}

variable {m m' : SimplexCategoryᵒᵖ}

/-- The maps of a simplex forget no point. -/
def IsActiveSimplex (x : (nerve M).obj m) : Prop :=
  ∀ (a b : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1)))) (L : SimplexCategoryᵒᵖ)
    (p : (CategoryTheory.nerve (a ⟶ b)).obj L) (i : Fin _),
    ((toGamma M).map ((x.map a b).app L p)).toFun i ≠ none

theorem IsActiveSimplex.map {x : (nerve M).obj m} (hx : IsActiveSimplex x) (g : m ⟶ m') :
    IsActiveSimplex ((nerve M).map g x) :=
  fun a b L p ↦
    hx _ _ L (((SimplicialThickening.functor g.unop.toOrderHom.uliftMap).map a b).app L p)

theorem isActiveSimplex_ofCone {U : Opens M.carrier} {l : ℕ}
    (σ : (DiscCone.nerve (M.restrictOpen U)).obj (op ⦋l⦌)) :
    IsActiveSimplex ((ofCone M U).app (op ⦋l⦌) σ) :=
  fun _ _ _ _ ↦ indexMap_ofConeHom_ne_none _

/-- Tensoring together is natural at simplices forgetting no point. -/
theorem pushedValue_map_of_isActiveSimplex {S : SymmetricMonoidalQuasicategory.{u}}
    (H : NerveSection (toGamma M).toNerve S.diagram) (g : m ⟶ m') {x : (nerve M).obj m}
    (hx : IsActiveSimplex x) :
    pushedValue H ((nerve M).map g x) = S.underlying.map g (pushedValue H x) := by
  refine pushedValue_map H g x fun {i j} h ↦ ?_
  let z : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1))) := ⟨⟨i⟩⟩
  let w : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1))) := ⟨⟨j⟩⟩
  let p : (CategoryTheory.nerve (z ⟶ w)).obj (op ⦋0⦌) :=
    ComposableArrows.mk₀ (CoherentProjection.twoPointPath z w h.le)
  exact fun a ↦ (toGamma M).map_app_eq_toNerve_map x (i := z) (j := w) h p ▸ hx z w _ p a

/-- Factoring through arrows forgetting no point keeps maps from forgetting a point. -/
theorem IsActiveSimplex.lift
    {σ : (SimplicialNerve (ForgetEnrichment SSet.{0} (DiscsAndOpens M))).obj m}
    (hσ : IsActiveSimplex σ) {D : ∀ x, Sub (objAt σ x)} (h : coherentNerve.Lifts σ D)
    (hD : ∀ x i, ((toGamma M).map (D x).hom).toFun i ≠ none) :
    IsActiveSimplex (coherentNerve.lift σ D h) := by
  intro a b L p i hi
  have hmap : ∀ {A B : DiscsAndOpens M} (f : (A ⟶[SSet.{0}] B).obj (op ⦋0⦌)),
      (toGamma M).map (constAt f L) = (toGamma M).map f := fun f ↦ (toGamma M).map_restrict _ f
  have e : (toGamma M).map (h.map p) ≫ (toGamma M).map (constAt (D b).hom L) =
      (toGamma M).map (constAt (D a).hom L) ≫ (toGamma M).map ((σ.map a b).app L p) :=
    ((toGamma M).map_comp _ _).symm.trans
      ((congrArg (toGamma M).map (h.map_comp_hom p)).trans ((toGamma M).map_comp _ _))
  rw [hmap, hmap] at e
  have e' := congrArg (fun φ ↦ φ.toFun i) e
  change (((toGamma M).map (h.map p)).toFun i).bind _ = Option.bind _ _ at e'
  change ((toGamma M).map (h.map p)).toFun i = none at hi
  rw [hi] at e'
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hD a i)
  rw [hj] at e'
  exact hσ a b L p j e'.symm

section Landed

variable {m : SimplexCategoryᵒᵖ}

/-- A simplex whose factoring forgets no point forgets none, if the arrows reach all points. -/
theorem IsActiveSimplex.of_lift
    {σ : (SimplicialNerve (ForgetEnrichment SSet.{0} (DiscsAndOpens M))).obj m}
    {D : ∀ x, Sub (objAt σ x)} (h : coherentNerve.Lifts σ D)
    (hl : IsActiveSimplex (coherentNerve.lift σ D h))
    (hD : ∀ x i, ((toGamma M).map (D x).hom).toFun i ≠ none)
    (hD' : ∀ x j, ∃ i, ((toGamma M).map (D x).hom).toFun i = some j) : IsActiveSimplex σ := by
  intro a b L p j hj
  have hmap : ∀ {A B : DiscsAndOpens M} (f : (A ⟶[SSet.{0}] B).obj (op ⦋0⦌)),
      (toGamma M).map (constAt f L) = (toGamma M).map f := fun f ↦ (toGamma M).map_restrict _ f
  obtain ⟨i, hi⟩ := hD' a j
  have e : (toGamma M).map (h.map p) ≫ (toGamma M).map (constAt (D b).hom L) =
      (toGamma M).map (constAt (D a).hom L) ≫ (toGamma M).map ((σ.map a b).app L p) :=
    ((toGamma M).map_comp _ _).symm.trans
      ((congrArg (toGamma M).map (h.map_comp_hom p)).trans ((toGamma M).map_comp _ _))
  rw [hmap, hmap] at e
  have e' := congrArg (fun φ ↦ φ.toFun i) e
  change (((toGamma M).map (h.map p)).toFun i).bind _ = Option.bind _ _ at e'
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (hl a b L p i)
  change ((toGamma M).map (h.map p)).toFun i = some k at hk
  rw [hk, hi] at e'
  exact hD b k (e'.trans hj)

/-- The active discs of a slice are the simplices over discs forgetting no point. -/
theorem mem_activeDiscs_iff (x : (SSet.overVertex (openVertex M U)).obj m) :
    x ∈ (activeDiscs M U).obj m ↔
      (∀ i : Fin (m.unop.len + 1),
        ((ForgetEnrichment.to SSet.{0} (x.1.obj ⟨⟨i.castSucc⟩⟩)).obj).isLeft) ∧
      IsActiveSimplex (m := op ⦋m.unop.len + 1⦌) x.1 := by
  refine and_congr_right fun _ ↦ ⟨fun hx a b L p i ↦ ?_, fun hx {i j} h a ↦ ?_⟩
  · rw [(toGamma M).map_app_eq_toNerve_map (m := op ⦋m.unop.len + 1⦌) x.1
      (homOfLE (CoherentInclusion.down_le ((p : ComposableArrows _ L.unop.len).obj 0))) p]
    exact hx _ i
  · let z : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1))) := ⟨⟨i⟩⟩
    let w : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1))) := ⟨⟨j⟩⟩
    let p : (CategoryTheory.nerve (z ⟶ w)).obj (op ⦋0⦌) :=
      ComposableArrows.mk₀ (CoherentProjection.twoPointPath z w h.le)
    exact (toGamma M).map_app_eq_toNerve_map (m := op ⦋m.unop.len + 1⦌) x.1 (i := z) (j := w)
      h p ▸ hx z w _ p a

variable (h : W ≤ U)

theorem toGamma_lastCorner (x : (SSet.overVertex (openVertex M U)).obj m)
    (a : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))) :
    (∀ i, ((toGamma M).map (coherentNerve.lastCorner (openPart h) x a).hom).toFun i ≠ none) ∧
    ∀ j, ∃ i, ((toGamma M).map (coherentNerve.lastCorner (openPart h) x a).hom).toFun
        i = some j := by
  have key : ∀ {A : DiscsAndOpens M} {D : Sub A},
      ((∃ e : coherentNerve.point (openVertex M U) = A, D = (openPart h).ofEq e) ∨
        D = Sub.refl A) →
      (∀ i, ((toGamma M).map D.hom).toFun i ≠ none) ∧
        ∀ j, ∃ i, ((toGamma M).map D.hom).toFun i = some j := by
    rintro A D (⟨rfl, rfl⟩ | rfl)
    · exact ⟨fun _ ↦ Option.some_ne_none _, fun j ↦ ⟨j, rfl⟩⟩
    · show (∀ i, ((toGamma M).map ((eId SSet.{0} A).app (op ⦋0⦌) PUnit.unit)).toFun i ≠ none) ∧
        ∀ j, ∃ i, ((toGamma M).map ((eId SSet.{0} A).app (op ⦋0⦌) PUnit.unit)).toFun i = some j
      rw [(toGamma M).map_id]
      exact ⟨fun _ ↦ Option.some_ne_none _, fun j ↦ ⟨j, rfl⟩⟩
  by_cases ha : a.as.down = Fin.last _
  · exact key (Or.inl ⟨_, dif_pos ha⟩)
  · exact key (Or.inr (dif_neg ha))

/-- Factoring through the smaller open subset keeps the vertices before the last. -/
theorem isLeft_toPart_iff (x : (coherentNerve.landing (openPart h) : SSet.{0}).obj m)
    (i : Fin (m.unop.len + 1)) :
    ((ForgetEnrichment.to SSet.{0}
        (((coherentNerve.toPart (openPart h)).app m x).1.obj ⟨⟨i.castSucc⟩⟩)).obj).isLeft =
      ((ForgetEnrichment.to SSet.{0} (x.1.1.obj ⟨⟨i.castSucc⟩⟩)).obj).isLeft := by
  show ((coherentNerve.lastCorner (openPart h) x.1 ⟨⟨i.castSucc⟩⟩).obj.obj).isLeft = _
  rw [show coherentNerve.lastCorner (openPart h) x.1 ⟨⟨i.castSucc⟩⟩ = Sub.refl _ from
    dif_neg (Fin.castSucc_lt_last i).ne]
  rfl

theorem partVertex_openPart :
    coherentNerve.partVertex (openPart h) = openVertex M W :=
  coherentNerve.vertex_ext rfl

/-- The simplices over an open subset factoring through a smaller one, in the slice over that. -/
noncomputable def toOpenSlice :
    (coherentNerve.landing (openPart h) : SSet.{0}) ⟶ SSet.overVertex (openVertex M W) where
  app m := ↾fun x ↦ ⟨((coherentNerve.toPart (openPart h)).app m x).1,
    ((coherentNerve.toPart (openPart h)).app m x).2.trans (partVertex_openPart h)⟩
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (by
    show ((coherentNerve.toPart (openPart h)).app m'
        ((coherentNerve.landing (openPart h) : SSet.{0}).map g x)).1 =
      (nerve M).map (SSet.overVertex.extendLast g.unop).op
        ((coherentNerve.toPart (openPart h)).app m x).1
    exact congrArg Subtype.val (NatTrans.naturality_apply (coherentNerve.toPart (openPart h)) g x))

theorem isIso_toOpenSlice : IsIso (toOpenSlice h) := by
  have hb : ∀ m, Function.Bijective ((coherentNerve.toPart (openPart h)).app m) := fun m ↦ by
    have := coherentNerve.isIso_toPart (openPart h)
    rw [← isIso_iff_bijective]
    infer_instance
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  rw [isIso_iff_bijective]
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · have hxy' : ((toOpenSlice h).app m x).1 = ((toOpenSlice h).app m y).1 :=
      congrArg Subtype.val hxy
    change ((coherentNerve.toPart (openPart h)).app m x).1 =
      ((coherentNerve.toPart (openPart h)).app m y).1 at hxy'
    exact (hb m).1 (Subtype.ext hxy')
  obtain ⟨x, hx⟩ := (hb m).2 ⟨y.1, y.2.trans (partVertex_openPart h).symm⟩
  refine ⟨x, Subtype.ext ?_⟩
  show ((coherentNerve.toPart (openPart h)).app m x).1 = y.1
  exact congrArg Subtype.val hx

/-- Factoring through the smaller open subset keeps and reflects being active discs. -/
theorem toPart_mem_activeDiscs_iff (x : (coherentNerve.landing (openPart h) : SSet.{0}).obj m) :
    (toOpenSlice h).app m x ∈ (activeDiscs M W).obj m ↔
      x.1 ∈ (activeDiscs M U).obj m := by
  refine (mem_activeDiscs_iff _).trans (Iff.trans ?_ (mem_activeDiscs_iff _).symm)
  refine and_congr (forall_congr' fun i ↦ Eq.to_iff (congrArg (· = true) (isLeft_toPart_iff h x i)))
      ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · exact IsActiveSimplex.of_lift (coherentNerve.lifts_lastCorner x.2) hx
      (fun a ↦ (toGamma_lastCorner h x.1 a).1) fun a ↦ (toGamma_lastCorner h x.1 a).2
  · exact IsActiveSimplex.lift hx (coherentNerve.lifts_lastCorner x.2)
      fun a ↦ (toGamma_lastCorner h x.1 a).1

/-- The discs lying in a smaller open subset among the simplices factoring through it. -/
noncomputable def landedIncl :
    (landedDiscs h : SSet.{0}) ⟶ (coherentNerve.landing (openPart h) : SSet.{0}) :=
  SSet.Subcomplex.lift ((landedDiscs h).ι ≫ discsToSlice M U) (by
    rintro m - ⟨x, rfl⟩
    exact x.2)

/-- The discs lying in a smaller open subset, in the slice over it. -/
noncomputable def landedToSlice :
    (landedDiscs h : SSet.{0}) ⟶ SSet.overVertex (openVertex M W) :=
  landedIncl h ≫ toOpenSlice h

instance : Mono (landedToSlice h) := by
  have := isIso_toOpenSlice h
  have e : landedIncl h ≫ (coherentNerve.landing (openPart h)).ι =
      (landedDiscs h).ι ≫ discsToSlice M U :=
    rfl
  have : Mono ((landedDiscs h).ι ≫ discsToSlice M U) := mono_comp _ _
  have : Mono (landedIncl h ≫ (coherentNerve.landing (openPart h)).ι) := by
    rw [e]
    exact this
  have : Mono (landedIncl h) := mono_of_mono _ (coherentNerve.landing (openPart h)).ι
  exact mono_comp (landedIncl h) (toOpenSlice h)

theorem range_landedToSlice :
    SSet.Subcomplex.range (landedToSlice h) = activeDiscs M W := by
  refine le_antisymm ?_ fun m y hy ↦ ?_
  · rintro m _ ⟨x, rfl⟩
    refine (toPart_mem_activeDiscs_iff h _).2 ?_
    rw [← range_discsToSlice]
    exact ⟨x.1, rfl⟩
  · have := isIso_toOpenSlice h
    have hb : Function.Surjective ((toOpenSlice h).app m) := by
      have : IsIso ((toOpenSlice h).app m) := inferInstance
      exact ((isIso_iff_bijective _).1 this).2
    obtain ⟨x, rfl⟩ := hb y
    have hx := (toPart_mem_activeDiscs_iff h x).1 hy
    rw [← range_discsToSlice] at hx
    obtain ⟨σ, hσ⟩ := hx
    have hσ' : σ ∈ (landedDiscs h).obj m := by
      show (discsToSlice M U).app m σ ∈ (coherentNerve.landing (openPart h)).obj m
      rw [hσ]
      exact x.2
    exact ⟨⟨σ, hσ'⟩, congrArg ((toOpenSlice h).app m) (Subtype.ext hσ)⟩

/-- The discs in an open subset which lie in a smaller one are the discs in the smaller one. -/
noncomputable def landedIso : (landedDiscs h : SSet.{0}) ≅ discsOver (M.restrictOpen W) :=
  asIso (SSet.Subcomplex.toRange (landedToSlice h)) ≪≫
    SSet.Subcomplex.eqToIso ((range_landedToSlice h).trans range_discsToSlice.symm) ≪≫
      (asIso (SSet.Subcomplex.toRange (discsToSlice M W))).symm

theorem landedIso_hom_discsToSlice :
    (landedIso h).hom ≫ discsToSlice M W = landedToSlice h := by
  have e : inv (SSet.Subcomplex.toRange (discsToSlice M W)) ≫ discsToSlice M W =
      (SSet.Subcomplex.range (discsToSlice M W)).ι := by
    rw [IsIso.inv_comp_eq]
    rfl
  simp only [landedIso, Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv, Category.assoc, e]
  rfl

end Landed

end Canon.DiscsAndOpens
