import Canon.Lemmas.MainEquivalence.MovingDivisors.FramePositions
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ModificationMaps

/-!
# Positions of frames for modifications

The positions of frames of the modifications of an induced bundle are compatible with the maps of
modifications.  For the pair of a bundle with a push they come from the push.

## Main results

* `MainEquivalence.isFramePosition_comp_map`: maps of modifications.
* `MainEquivalence.TypePush.SectionMap.exists_isInducedFrom`: bundles with a push.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsTheory.BunPicard (inducedAlong inducedFunctor toInducedAlong toInducedAlong_proj)
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

section Maps

variable {k : Type u} [Field k] {X P G : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj G]
  {S : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
  {s : SectionOfLine ℓ}

/-- Maps of modifications are compatible with the maps to the bundle. -/
theorem restrictBundles_map_modificationMap {E : BunPoint X G} {g : E.algebra ⟶ S}
    {a b : (s.modifications E g).obj} (m : a ⟶ b) :
    ((restrictBundles s.partToBase G s.partToCurve).map m.fst).torsor.hom ≫
      (modificationMap a).hom = (modificationMap b).hom := by
  have h := congrArg (fun n => n.torsor.hom) (pairArrow_comp m)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (s.partBundleFst E g).hom) h)

variable [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] {j : P ⟶ G}
  [IsMonHom j] {E₀ : BunPoint X P} {g : E₀.algebra ⟶ S}
  {a b : (s.modifications ((inducedFunctor X j).obj E₀) g).obj}

/-- **Positions of frames under maps of modifications.** -/
theorem isFramePosition_comp_map (m : a ⟶ b) {W : Over (Spec (CommRingCat.of k))}
    {x : W ⟶ b.fst.fst.torsor.tot} {y : W ⟶ E₀.torsor.tot} {δ : W ⟶ G}
    (h : IsFramePosition (F := E₀.torsor) (modificationMap b) x y δ) :
    IsFramePosition (F := E₀.torsor) (modificationMap a) (x ≫ m.fst.fst.torsor.hom) y δ := by
  obtain ⟨z, rfl, h⟩ := h
  refine ⟨z ≫ ((restrictBundles s.partToBase G s.partToCurve).map m.fst).torsor.hom, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (PartialBundle.restrictionMap_hom_fst
      (p := s.partToBase) s.partToCurve m.fst.fst (modificationBase_comp m))).trans
        (Category.assoc _ _ _).symm)
  · exact (Category.assoc _ _ _).trans ((congrArg (z ≫ ·)
      (restrictBundles_map_modificationMap m)).trans h)

end Maps

/-- A point of an induced bundle over a part that comes from the bundle does so over the part. -/
theorem exists_pullback_point {B : Scheme.{u}} {P G Y V T : Over B} [GrpObj P] [GrpObj G]
    [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] {j : P ⟶ G} [IsMonHom j]
    {Q : SchemeTorsor P Y} {v : V ⟶ Y} {y : T ⟶ ((inducedAlong j Q).pullback v).tot} {x : T ⟶ Q.tot}
    (h : y ≫ (inducedAlong j Q).pullbackFst v = x ≫ toInducedAlong j Q) :
    ∃ z : T ⟶ (Q.pullback v).tot, z ≫ Q.pullbackFst v = x ∧
      z ≫ (Q.pullback v).proj = y ≫ ((inducedAlong j Q).pullback v).proj := by
  have hx : x ≫ Q.proj = (y ≫ ((inducedAlong j Q).pullback v).proj) ≫ v := by
    rw [Category.assoc, ← SchemeTorsor.pullbackFst_proj, reassoc_of% h, toInducedAlong_proj]
  exact ⟨(Q.isPullback_pullbackFst v).lift _ _ hx, IsPullback.lift_fst .., IsPullback.lift_snd ..⟩

section Pushes

variable {k : Type u} [Field k] {X P M G : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  [GrpObj G] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom] {c : Contraction P} {c' : Contraction M} {V V₀ : BunPoint X M}
  {t : TypePush c' V V₀} {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  (r : t.SectionMap s) {E₀ : BundlesOfType X π V₀} {j : P ⟶ G} [IsMonHom j]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] {g : E₀.right.algebra ⟶ S}
  (hg : ∀ {E : BundlesOfType X π V} (p : t.Push c E E₀), g ≫ r.base ≫ E.hom.map = p.base)
  (z : (t.pushPrestack c E₀).obj)

/-- The map of algebras under the pair of a bundle with a push. -/
theorem TypePush.SectionMap.modificationBase_pushedPairs :
    modificationBase (s := s) (E := (inducedFunctor X j).obj E₀.right) (g := g)
      ((r.pushedPairs j hg).obj z) = r.base ≫ z.1.hom.map :=
  Category.comp_id _

/-- The map from this pair to the bundle that is induced from the push. -/
theorem TypePush.SectionMap.modificationMap_pushedPairs :
    (modificationMap (s := s) (E := (inducedFunctor X j).obj E₀.right) (g := g)
      ((r.pushedPairs j hg).obj z)).hom = (PartialBundle.restrictionMap (p := s.partToBase)
        s.partToCurve (𝟙 ((inducedFunctor X j).obj z.1.right)) rfl).torsor.hom ≫
          (inducedRestriction j (z.2.toPushed r)).hom := by
  have h := congrArg (fun n => n.torsor.hom ≫
    (s.partBundleFst ((inducedFunctor X j).obj E₀.right) g).hom) (r.pairArrow_pushedPairs j hg z)
  refine h.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  exact s.partBundleHom_fst (E := (inducedFunctor X j).obj E₀.right) (hg z.2)
    (inducedRestriction j (z.2.toPushed r))

/-- **The pair of a bundle with a push comes from the push.** -/
theorem TypePush.SectionMap.exists_isInducedFrom :
    ∃ (L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op z.1.right.algebra)))
      (s' : SectionOfLine L) (w : MapOver (X ◁ (algSpec (.of k)).map (modificationBase (s := s)
        (E := (inducedFunctor X j).obj E₀.right) (g := g) ((r.pushedPairs j hg).obj z)).op) L ℓ)
      (p : PushMap c s' z.1.right.torsor (X ◁ (algSpec (.of k)).map (g ≫ modificationBase (s := s)
        (E := (inducedFunctor X j).obj E₀.right) (g := g) ((r.pushedPairs j hg).obj z)).op)
          E₀.right.torsor), w.hom ≫ s.toFun = s'.toFun ∧
      p.IsInducedFrom (E := inducedAlong j z.1.right.torsor) j (.idMap _ rfl)
        (modificationMap (s := s) (E := (inducedFunctor X j).obj E₀.right) (g := g)
          ((r.pushedPairs j hg).obj z)) := by
  have hb := r.modificationBase_pushedPairs (j := j) hg z
  let L := t.line.pullback (X ◁ (algSpec (.of k)).map z.1.hom.map.op)
  let s' : SectionOfLine L := t.sec.pullback _
  have hb' : g ≫ modificationBase (s := s) (E := (inducedFunctor X j).obj E₀.right) (g := g)
      ((r.pushedPairs j hg).obj z) = z.2.base := by
    rw [hb]
    exact hg z.2
  refine ⟨L, s', (MapOver.ofPullback t.line _).compOver r.line
    ((whiskerLeft_algSpec_comp X _ _).trans
      (congrArg (fun b => X ◁ (algSpec (.of k)).map (Quiver.Hom.op b)) hb.symm)),
    ⟨z.2.map.hom, ?_, z.2.map.act_hom⟩,
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) r.comp_toFun), ?_⟩
  · rw [hb']
    exact z.2.map.hom_proj
  · intro T x u z' hu hz'
    let Q := z.1.right.torsor
    let v := s.partMap (r.base ≫ z.1.hom.map)
    let e := (PartialBundle.restrictionMap (p := s.partToBase) s.partToCurve
      (𝟙 ((inducedFunctor X j).obj z.1.right)) (f := r.base ≫ z.1.hom.map) rfl).torsor.hom
    let y' : T ⟶ ((inducedAlong j Q).pullback v).tot := z' ≫ e
    have he : y' ≫ (inducedAlong j Q).pullbackFst v = (x ≫ Q.prodFst L) ≫ toInducedAlong j Q := by
      refine (Category.assoc _ _ _).trans ((congrArg (z' ≫ ·)
        ((PartialBundle.restrictionMap_hom_fst (p := s.partToBase) s.partToCurve
          (𝟙 ((inducedFunctor X j).obj z.1.right)) (f := r.base ≫ z.1.hom.map) rfl).trans
            (Category.comp_id _))).trans (hz'.trans ?_))
      exact (congrArg (x ≫ Q.prodFst L ≫ ·) (Category.comp_id _)).trans (Category.assoc _ _ _).symm
    obtain ⟨y, hy, hy'⟩ := exists_pullback_point he
    have h₁ := comp_inducedRestriction_hom j (z.2.toPushed r) (y := y) (y' := y')
      (he.trans ((congrArg (· ≫ _) hy.symm).trans (Category.assoc _ _ _))) hy'.symm
    have h₂ := PushMap.IsOffMap.comp_lift_hom (z.2.isOffMap_offMap r) hu hy
    refine (congrArg (z' ≫ ·) (r.modificationMap_pushedPairs hg z)).trans ?_
    refine (Category.assoc _ _ _).symm.trans (h₁.trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₂)

end Pushes

end MainEquivalence
