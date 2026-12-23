import Canon.Lemmas.InfinityCat.MappingBaseChangePullback
import Canon.Lemmas.LanglandsSpectral.SL.SectionsChange
import Canon.Lemmas.SatakeTheory.Tori.Scalars.PushAdjunct

/-!
# Restriction of sections to a part is a left fibration

Let `N` be a family over `S`, and `s`, `t` two maps `S' ⟶ S` with unique lifts from the first
vertex, such that the family at `s` is a part of the family at `t`.  Sections of a left fibration
over the families at `t` restrict to the families at `s`, and this restriction is a left fibration.

## Main results

* `LanglandsSpectral.mappingFibration.leftFibrations_change`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction InfinityCat InfinityCat.mappingFibration

noncomputable section

namespace LanglandsSpectral.mappingFibration

variable {S S' B : SSet.{u}} {π : S ⟶ B} {W₀ : Over B} {N : Over S} {s t : S' ⟶ S}
  (hs : IsDiscreteLeftFibration s) (ht : IsDiscreteLeftFibration t) (hπ : s ≫ π = t ≫ π)
  (j : pullback N.hom s ⟶ N.left) (hj : j ≫ N.hom = pullback.snd _ _ ≫ t)

/-- The family at the first map as a part of the family at the second. -/
def partMap : (Over.pullback s).obj N ⟶ (Over.pullback t).obj N :=
  Over.homMk (pullback.lift j (pullback.snd _ _) hj) (pullback.lift_snd _ _ _)

/-- The target over the new base as the target over the old one. -/
def targetMap (s : S' ⟶ S) {p : S' ⟶ B} (h : s ≫ π = p) :
    (Over.map s).obj ((Over.pullback p).obj W₀) ⟶ (Over.pullback π).obj W₀ :=
  Over.homMk (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ s)
    (pullback.condition.trans ((congrArg (_ ≫ ·) h.symm).trans (Category.assoc _ _ _).symm)))
    (pullback.lift_snd _ _ _)

/-- The lifted arrow of a triple is the arrow at the new base. -/
theorem liftedArrow_eq {K : SSet.{u}} (σ : K ⟶ S') :
    liftedArrow hs N σ (σ ≫ s) rfl = changeArrow hs σ := by
  refine hs.arrows_hom_ext ?_ ?_
  · rw [liftedArrow_source, changeArrow_source]
  · rw [changeArrow_map, liftedArrow, Category.assoc, hs.arrowsLift_map, pullback.lift_snd]

/-- The triples at a map as triples over the new base. -/
abbrev newTriples {K : SSet.{u}} (σ : K ⟶ S') :
    arrowTriples (σ ≫ s) N.hom ⟶ arrowTriples σ ((Over.pullback s).obj N).hom :=
  InfinityCat.mappingFibration.triplesLift hs (𝟙 _) σ (σ ≫ s) rfl

/-- The point of a triple over the new base. -/
theorem newTriples_point {K : SSet.{u}} (σ : K ⟶ S') :
    newTriples hs σ ≫ triplePoint σ _ = triplePoint (σ ≫ s) N.hom := by
  simp only [newTriples, InfinityCat.mappingFibration.triplesLift, triplePoint,
    pullback.lift_fst_assoc, pullback.lift_fst]

/-- The arrow of a triple over the new base. -/
theorem newTriples_arrow {K : SSet.{u}} (σ : K ⟶ S') :
    newTriples hs (N := N) σ ≫ tripleArrow σ _ = changeArrow hs σ := by
  rw [← liftedArrow_eq]
  simp only [newTriples, InfinityCat.mappingFibration.triplesLift, tripleArrow,
    pullback.lift_fst_assoc, pullback.lift_snd]

/-- The end of a triple over the new base. -/
theorem newTriples_end {K : SSet.{u}} (σ : K ⟶ S') :
    newTriples hs (N := N) σ ≫ tripleEnd σ _ =
      pullback.lift (tripleEnd _ _) (changeArrow hs σ ≫ arrowTarget S')
        (changeArrow_target hs σ) := by
  simp only [← liftedArrow_eq]
  simp only [newTriples, InfinityCat.mappingFibration.triplesLift, tripleEnd, pullback.lift_snd]
  exact Category.comp_id _

/-- Triples move to the new base and to the larger family in either order. -/
theorem newTriples_endMap {K : SSet.{u}} (σ : K ⟶ S') :
    newTriples hs σ ≫ endMap σ (partMap j hj).left (Over.w (partMap j hj)) =
      changeTriples hs j hj σ ≫ newTriples ht σ := by
  have ha : changeTriples hs j hj σ ≫ changeArrow ht σ = changeArrow hs σ := by
    refine ht.arrows_hom_ext ?_ ?_
    · rw [Category.assoc, changeArrow_source, changeArrow_source, ← Category.assoc, changeTriples,
        triplesLift_point]
    · rw [Category.assoc, changeArrow_map, changeTriples, triplesLift_arrow]
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, endMap_point, newTriples_point, newTriples_point,
      changeTriples, triplesLift_point]
  · rw [Category.assoc, Category.assoc, endMap_arrow, newTriples_arrow, newTriples_arrow, ha]
  · rw [Category.assoc, Category.assoc, endMap_end, newTriples_end, ← Category.assoc,
      newTriples_end]
    refine pullback.hom_ext ?_ ?_
    · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).trans ?_
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (triplesLift_end _ _ _ _ _ _ _))).symm
    · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        (pullback.lift_snd _ _ _))).trans ?_
      exact (congrArg (· ≫ _) ha).symm.trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).symm.trans (Category.assoc _ _ _).symm))

variable (W₀) in
/-- The sections over the new base as sections over the old one. -/
abbrev oldSections (s : S' ⟶ S) (hs : IsDiscreteLeftFibration s) {p : S' ⟶ B} (h : s ≫ π = p) :
    (Over.map s).obj (mappingFibration ((Over.pullback s).obj N) ((Over.pullback p).obj W₀)) ⟶
      mappingFibration N ((Over.pullback π).obj W₀) :=
  pushBase hs (𝟙 _) (targetMap s h)

/-- The sections over the new base are pulled back from the old one. -/
theorem isPullback_oldSections {p : S' ⟶ B} (h : s ≫ π = p) :
    IsPullback (oldSections (N := N) W₀ s hs h).left (mappingFibration _ _).hom
      (mappingFibration _ _).hom s := by
  refine isPullback_pushBase hs _ _ (IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback W₀.hom π))
  have e : (targetMap (W₀ := W₀) s h).left ≫ pullback.fst _ _ = pullback.fst _ _ :=
    pullback.lift_fst _ _ _
  rw [e, h]
  exact IsPullback.of_hasPullback W₀.hom p

/-- Restriction of sections over the new base is restriction over the old one. -/
theorem precomp_oldSections {p : S' ⟶ B} (h : s ≫ π = p) (h' : t ≫ π = p) :
    (precomp (partMap j hj) ((Over.pullback p).obj W₀)).left ≫ (oldSections W₀ s hs h).left =
      pullback.lift (oldSections W₀ t ht h').left (mappingFibration _ _).hom
        (isPullback_oldSections ht h').w ≫ (change hs (h.trans h'.symm) j hj).left := by
  let M := mappingFibration ((Over.pullback t).obj N) ((Over.pullback p).obj W₀)
  let f : Over.mk (M.hom ≫ t) ⟶ mappingFibration N ((Over.pullback π).obj W₀) :=
    oldSections W₀ t ht h'
  let k : Over.mk (M.hom ≫ s) ⟶ changeSource (π := π) (W₀ := W₀) (N := N) (s := s) (t := t) :=
    Over.homMk (pullback.lift f.left M.hom (isPullback_oldSections ht h').w)
      (pullback.lift_snd_assoc _ _ _ _)
  suffices e : (Over.map s).map (precomp (partMap j hj) ((Over.pullback p).obj W₀)) ≫
      oldSections W₀ s hs h = k ≫ change hs (h.trans h'.symm) j hj from
    congrArg CommaMorphism.left e
  refine hom_ext_adjunctMap (pullback.hom_ext ?_
    ((adjunctMap_hom _).trans (adjunctMap_hom _).symm))
  refine Eq.trans ?_ (adjunctMap_comp_change hs (h.trans h'.symm) j hj M.hom f k
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)).symm
  have e₁ : adjunctMap (precomp (partMap j hj) ((Over.pullback p).obj W₀)) =
      endMap M.hom (partMap j hj).left (Over.w (partMap j hj)) ≫ adjunctMap (𝟙 M) :=
    (congrArg adjunctMap (Category.id_comp _).symm).trans (adjunctMap_precomp (partMap j hj) (𝟙 M))
  have e₂ : adjunctMap f = newTriples ht M.hom ≫ adjunctMap (𝟙 M) ≫ (targetMap t h').left :=
    (congrArg adjunctMap ((congrArg (· ≫ _) ((Over.map t).map_id M)).trans
      (Category.id_comp f))).symm.trans (SatakeTheory.adjunctMap_pushBase ht (𝟙 _) _ (𝟙 M))
  have e₃ : (targetMap (W₀ := W₀) s h).left ≫ pullback.fst _ _ =
      (targetMap t h').left ≫ pullback.fst _ _ :=
    (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
  have key {Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ : SSet.{u}} {Z₇ : SSet.{u}} {n : Z₁ ⟶ Z₂} {x : Z₂ ⟶ Z₃} {a : Z₄ ⟶ Z₃}
      {m : Z₂ ⟶ Z₄} {c : Z₁ ⟶ Z₅} {n' : Z₅ ⟶ Z₄} {v v' : Z₃ ⟶ Z₆} {q : Z₆ ⟶ Z₇} {g : Z₅ ⟶ Z₆}
      (h₁ : x = m ≫ a) (h₂ : g = n' ≫ a ≫ v') (h₃ : v ≫ q = v' ≫ q) (h₄ : n ≫ m = c ≫ n') :
      (n ≫ x ≫ v) ≫ q = c ≫ g ≫ q := by
    subst h₁ h₂
    simp only [Category.assoc, h₃]
    rw [← Category.assoc, h₄, Category.assoc]
  exact (congrArg (· ≫ pullback.fst _ _) (SatakeTheory.adjunctMap_pushBase hs (𝟙 _) _ _)).trans
    (key e₁ e₂ e₃ (newTriples_endMap hs ht j hj M.hom))

include ht in
/-- **Restriction of sections to a part is a left fibration.** -/
theorem leftFibrations_change [SSet.Quasicategory S'] (hW : SSet.leftFibrations W₀.hom)
    (hm : Mono (partMap j hj).left) :
    SSet.leftFibrations (pullback.lift (change (W₀ := W₀) hs hπ j hj).left (pullback.snd _ _)
      (Over.w (change hs hπ j hj)) : _ ⟶ pullback (mappingFibration N _).hom s) := by
  let a := (isPullback_oldSections (W₀ := W₀) (N := N) hs hπ).isoPullback
  let b := (isPullback_oldSections (W₀ := W₀) (N := N) (π := π) ht rfl).isoPullback
  have e : b.inv ≫ (precomp (partMap j hj) ((Over.pullback (t ≫ π)).obj W₀)).left ≫ a.hom =
      pullback.lift (change hs hπ j hj).left (pullback.snd _ _) (Over.w (change hs hπ j hj)) := by
    refine (Iso.inv_comp_eq _).2 (pullback.hom_ext ?_ ?_)
    · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (IsPullback.isoPullback_hom_fst _)).trans (precomp_oldSections hs ht j hj hπ rfl))).trans ?_
      exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
    · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (IsPullback.isoPullback_hom_snd _)).trans (Over.w (precomp (partMap j hj) _)))).trans ?_
      exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        (IsPullback.isoPullback_hom_snd _))).symm
  have h₀ : SSet.leftFibrations ((Over.pullback (t ≫ π)).obj W₀).hom :=
    MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ hW
  have hi {Y Z : SSet.{u}} (f : Y ⟶ Z) [IsIso f] : SSet.leftFibrations f :=
    MorphismProperty.of_isIso SSet.leftHornInclusions.rlp f
  rw [← e]
  exact MorphismProperty.comp_mem (W := SSet.leftHornInclusions.rlp) _ _ (hi _)
    (MorphismProperty.comp_mem (W := SSet.leftHornInclusions.rlp) _ _
      (leftFibrations_precomp _ h₀) (hi _))

end LanglandsSpectral.mappingFibration

end
