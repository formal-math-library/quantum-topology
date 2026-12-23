import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.PointCoverMaps
import Canon.Lemmas.SatakeTheory.Hecke.Proofs.ModificationSlice
import Canon.Lemmas.SatakeTheory.OpenWindow.ClassWindow

/-!
# Modifications of a bundle with a frame on the disc

A bundle on a family of curves may have a frame on the disc at a moving point.  Then each
modification of the bundle at this point gives a class in the affine Grassmannian: its source on the
disc, with the frame on the punctured disc.

## Main definitions

* `SatakeTheory.HeckeSlices.DiscFrame`: frames on the disc at a moving point.
* `SatakeTheory.HeckeSlices.modificationClass`: the class of a modification.
* `SatakeTheory.HeckeSlices.sliceClass`: the classes of all modifications of a bundle.

## Main results

* `SatakeTheory.HeckeSlices.map_modificationClass`: the classes are natural.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands LanglandsStatement LanglandsStatement.PuncturedDiscData DerivedGeometry
open SatakeTheory.CoarseFunctor SatakeTheory.OpenWindow

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens}
  {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)

/-- The spectrum of an algebra. -/
abbrev specOver (A : CommAlgCat.{u} k) : Over (Spec (CommRingCat.of k)) :=
  (Spec (.of A)).asOver (Spec (.of k))

section Point

variable {A : CommAlgCat.{u} k} (q : specOver A ⟶ X)

/-- The tuple of one point. -/
abbrev oneTuple : PUnit.{u + 1} → (specOver A ⟶ X) := fun _ => q

/-- The label of the point. -/
def oneLabel (_ : PUnit.{u + 1}) : {p // p ∈ (onePoint (R := A) q).points} :=
  ⟨q, Finset.mem_singleton_self _⟩

/-- The complement of the graph, with another label. -/
def oneRelabel : graphsComplement (PointFibre.pointTuple (onePoint (R := A) q)) ⟶
    graphsComplement (oneTuple q) :=
  (graphsComplementRelabel (oneLabel q) (PointFibre.pointTuple (onePoint (R := A) q)) :
    _ ⟶ graphsComplement (PointFibre.pointTuple (onePoint (R := A) q) ∘ oneLabel q))

variable {q} (hq : ⊤ ≤ q.left ⁻¹ᵁ V)

/-- The disc around a point in an open with a coordinate. -/
def seriesDisc : discOver k A ⟶ X ⊗ specOver A :=
  (pointCover (R := A) hq hV hs).discι

/-- The punctured disc lies off the graph. -/
def puncturedOff : puncturedDiscOver k A ⟶ graphsComplement (oneTuple q) :=
  ((pointCover (R := A) hq hV hs).toOff :
    puncturedDiscOver k A ⟶ graphsComplement (PointFibre.pointTuple (onePoint (R := A) q))) ≫
      oneRelabel q

theorem puncturedOff_ι : puncturedOff hV hs hq ≫ graphsComplementι (oneTuple q) =
    puncturedDiscInclusion k A ≫ seriesDisc hV hs hq :=
  (Category.assoc _ _ _).trans ((congrArg (CategoryStruct.comp (Y := graphsComplement
    (PointFibre.pointTuple (onePoint (R := A) q))) (pointCover (R := A) hq hV hs).toOff)
      (graphsComplementRelabel_ι (oneLabel q) _)).trans (pointCover hq hV hs).isPullback.w)

variable {B : CommAlgCat.{u} k} {q' : specOver B ⟶ X} (hq' : ⊤ ≤ q'.left ⁻¹ᵁ V)

/-- The covers by the discs around points and their complements are natural. -/
theorem exists_pointCover_map (f : A ⟶ B) (h : algHomEquivSpec f.hom ≫ q = q') :
    ∃ m : DiscCover.Hom (X ◁ algHomEquivSpec f.hom) (pointCover (R := B) hq' hV hs)
      (pointCover (R := A) hq hV hs), m.disc = discOverMap f := by
  have h' : testHom f ≫ (q : testScheme A ⟶ X) = q' := h
  obtain ⟨m, hm, -⟩ := exists_pointCover_hom hV hs hq hq' f (J := ⊥) ⟨1, by simp⟩ (fun a => by
      rw [Ideal.mem_bot, sub_eq_zero]
      exact (map_curveValue h' hq hq' a).symm) (PowerSeries.mapAlgHom f.hom)
    (LaurentSeries.mapCoeffAlgHom f.hom) (ofPowerSeriesAlgHom_mapAlgHom k f)
    (PowerSeries.map_C f.hom.toRingHom) (by
      rw [← map_curveValue h' hq hq' s]
      exact congrArg (_ + ·) (PowerSeries.map_X f.hom.toRingHom))
  exact ⟨m, hm⟩

/-- The discs around points are natural. -/
theorem seriesDisc_comp (f : A ⟶ B) (h : algHomEquivSpec f.hom ≫ q = q') :
    seriesDisc hV hs hq' ≫ X ◁ algHomEquivSpec f.hom = discOverMap f ≫ seriesDisc hV hs hq := by
  obtain ⟨m, hm⟩ := exists_pointCover_map hV hs hq hq' f h
  exact m.disc_comp.symm.trans (congrArg (· ≫ _) hm)

end Point

variable {R : CommAlgCat.{u} k} {x : specOver R ⟶ X} (hx : ⊤ ≤ x.left ⁻¹ᵁ V)
  (P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R))

/-- A frame of a bundle on the disc at a moving point. -/
structure DiscFrame where
  /-- The section. -/
  hom : discOver k R ⟶ P.tot
  hom_proj : hom ≫ P.proj = seriesDisc hV hs hx

variable {P}

section Param

variable {A : CommAlgCat.{u} k} (f : (R : Type u) →ₐ[k] A)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
include hx in
theorem le_preimage_paramTuple : ⊤ ≤ (paramTuple (oneTuple x) f ⟨⟩).left ⁻¹ᵁ V :=
  fun p _ => hx (trivial : (algHomEquivSpec f).left p ∈ (⊤ : (specOver R).left.Opens))

/-- The punctured disc lies off the graph, over an algebra under the parameters. -/
def paramOff : puncturedDiscOver k A ⟶ graphsComplement (paramTuple (oneTuple x) f) :=
  puncturedOff (q := paramTuple (oneTuple x) f ⟨⟩) hV hs (le_preimage_paramTuple hx f)

theorem paramOff_ι : paramOff hV hs hx f ≫ graphsComplementι (paramTuple (oneTuple x) f) =
    puncturedDiscInclusion k A ≫ seriesDisc hV hs (le_preimage_paramTuple hx f) :=
  puncturedOff_ι hV hs (le_preimage_paramTuple hx f)

theorem paramOff_comp : paramOff hV hs hx f ≫ offToBase (oneTuple x) f =
    puncturedDiscInclusion k A ≫ discOverMap (CommAlgCat.ofHom f) ≫ seriesDisc hV hs hx := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (puncturedOff_ι hV hs
    (le_preimage_paramTuple hx f))).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
  exact seriesDisc_comp hV hs hx (le_preimage_paramTuple hx f) (CommAlgCat.ofHom f) rfl

end Param

variable {hV hs hx} (σ : DiscFrame hV hs hx P) {A : CommAlgCat.{u} k}
  (M : Modification A (oneTuple x) P)

/-- The frame on the punctured disc off the graph. -/
def offFrame : puncturedDiscOver k A ⟶ (P.pullback (offToBase (oneTuple x) M.map)).tot :=
  (P.isPullback_pullbackFst (offToBase (oneTuple x) M.map)).lift
    (puncturedDiscInclusion k A ≫ discOverMap (CommAlgCat.ofHom M.map) ≫ σ.hom)
    (paramOff hV hs hx M.map) (by
      rw [paramOff_comp, Category.assoc, Category.assoc, σ.hom_proj])

theorem offFrame_fst : offFrame σ M ≫ P.pullbackFst (offToBase (oneTuple x) M.map) =
    puncturedDiscInclusion k A ≫ discOverMap (CommAlgCat.ofHom M.map) ≫ σ.hom :=
  IsPullback.lift_fst _ _ _ _

theorem offFrame_proj : offFrame σ M ≫ (P.pullback (offToBase (oneTuple x) M.map)).proj =
    paramOff hV hs hx M.map :=
  IsPullback.lift_snd _ _ _ _

/-- **The frame of the source of a modification** on the punctured disc. -/
def sourceFrame : puncturedDiscOver k A ⟶ M.source.tot :=
  offFrame σ M ≫ M.off.hom

theorem sourceFrame_proj : sourceFrame σ M ≫ M.source.proj =
    puncturedDiscInclusion k A ≫ seriesDisc hV hs (le_preimage_paramTuple hx M.map) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) M.off.isPullback.w).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (offFrame_proj σ M)).trans
      (puncturedOff_ι hV hs (le_preimage_paramTuple hx M.map)))))

/-- A torsor on a space over the disc, with a section over the punctured disc. -/
abbrev onDisc {Y : Over (Spec (CommRingCat.of k))} (Q : SchemeTorsor (hopfGroup k H) Y)
    (d : discOver k A ⟶ Y) (t : puncturedDiscOver k A ⟶ Q.tot)
    (ht : t ≫ Q.proj = puncturedDiscInclusion k A ≫ d) :
    TrivialisedTorsor (hopfGroup k H) (puncturedDiscInclusion k A) where
  torsor := Q.pullback d
  triv := (Q.isPullback_pullbackFst d).lift t (puncturedDiscInclusion k A) ht
  triv_proj := IsPullback.lift_snd _ _ _ _

/-- **The class of a modification** in the affine Grassmannian: its source on the disc, with the
frame on the punctured disc. -/
def modificationClass : (torsorGrassmannian (hopfGroup k H)).obj A :=
  (onDisc M.source (seriesDisc hV hs (le_preimage_paramTuple hx M.map)) (sourceFrame σ M)
    (sourceFrame_proj σ M)).toClass

variable {M} {B : CommAlgCat.{u} k} {M' : Modification B (oneTuple x) P}

omit [IsAlgClosed k] in
/-- The maps of discs with a map after them. -/
theorem inclusion_comp (g : A ⟶ B) {Z : Over (Spec (CommRingCat.of k))} {u : discOver k B ⟶ Z}
    {v : discOver k A ⟶ Z} (h : u = discOverMap g ≫ v) :
    puncturedDiscInclusion k B ≫ u = puncturedDiscOverMap g ≫ puncturedDiscInclusion k A ≫ v := by
  rw [h, ← Category.assoc, ← puncturedDiscOverMap_comp, Category.assoc]

/-- The maps of punctured discs off the graphs are natural. -/
theorem paramOff_complementMap {f : (R : Type u) →ₐ[k] A} {f' : (R : Type u) →ₐ[k] B} {g : A ⟶ B}
    (hg : g.hom.comp f = f') : paramOff hV hs hx f' ≫ complementMap (oneTuple x) hg =
      puncturedDiscOverMap g ≫ paramOff hV hs hx f := by
  refine graphsComplement.hom_ext ?_
  rw [Category.assoc, Category.assoc, complementMap_ι, paramOff_ι, ← Category.assoc, paramOff_ι,
    Category.assoc]
  exact inclusion_comp g (seriesDisc_comp hV hs (le_preimage_paramTuple hx f)
    (le_preimage_paramTuple hx f') g (paramTuple_comp (x := oneTuple x) hg PUnit.unit).symm)

/-- The frame on discs is natural. -/
theorem discFrame_comp {g : A ⟶ B} (hg : g.hom.comp M.map = M'.map) :
    puncturedDiscInclusion k B ≫ discOverMap (CommAlgCat.ofHom M'.map) ≫ σ.hom =
      puncturedDiscOverMap g ≫ puncturedDiscInclusion k A ≫
        discOverMap (CommAlgCat.ofHom M.map) ≫ σ.hom := by
  have h : CommAlgCat.ofHom M'.map = CommAlgCat.ofHom M.map ≫ g := CommAlgCat.hom_ext hg.symm
  exact inclusion_comp g (by rw [h, discOverMap_comp, Category.assoc])

theorem offFrame_offMap_fst {g : A ⟶ B} (hg : g.hom.comp M.map = M'.map) :
    (offFrame σ M' ≫ (offMap (oneTuple x) P hg).hom) ≫
      P.pullbackFst (offToBase (oneTuple x) M.map) =
    (puncturedDiscOverMap g ≫ offFrame σ M) ≫ P.pullbackFst (offToBase (oneTuple x) M.map) := by
  rw [Category.assoc, Category.assoc, offMap_hom_fst, offFrame_fst, offFrame_fst]
  exact discFrame_comp σ hg

theorem offFrame_offMap_proj {g : A ⟶ B} (hg : g.hom.comp M.map = M'.map) :
    (offFrame σ M' ≫ (offMap (oneTuple x) P hg).hom) ≫
      (P.pullback (offToBase (oneTuple x) M.map)).proj =
    (puncturedDiscOverMap g ≫ offFrame σ M) ≫
      (P.pullback (offToBase (oneTuple x) M.map)).proj := by
  rw [Category.assoc, Category.assoc, (offMap (oneTuple x) P hg).isPullback.w, offFrame_proj,
    ← Category.assoc, offFrame_proj]
  exact paramOff_complementMap hg

/-- The frames off the graphs are natural. -/
theorem offFrame_offMap {g : A ⟶ B} (hg : g.hom.comp M.map = M'.map) :
    offFrame σ M' ≫ (offMap (oneTuple x) P hg).hom = puncturedDiscOverMap g ≫ offFrame σ M :=
  (P.isPullback_pullbackFst (offToBase (oneTuple x) M.map)).hom_ext
    (offFrame_offMap_fst σ hg) (offFrame_offMap_proj σ hg)

/-- The frames of the sources are natural. -/
theorem sourceFrame_comp {g : A ⟶ B} (hg : g.hom.comp M.map = M'.map)
    (m : MapOver (X ◁ algHomEquivSpec g.hom) M'.source M.source)
    (hm : M'.off.hom ≫ m.hom = (offMap (oneTuple x) P hg).hom ≫ M.off.hom) :
    sourceFrame σ M' ≫ m.hom = puncturedDiscOverMap g ≫ sourceFrame σ M := by
  rw [sourceFrame, sourceFrame, Category.assoc, hm, ← Category.assoc, offFrame_offMap,
    Category.assoc]

/-- The maps of the sources of modifications on discs. -/
theorem seriesDisc_source {g : A ⟶ B} (hg : g.hom.comp M.map = M'.map) :
    discOverMap g ≫ seriesDisc hV hs (le_preimage_paramTuple hx M.map) =
      seriesDisc hV hs (le_preimage_paramTuple hx M'.map) ≫ X ◁ algHomEquivSpec g.hom :=
  (seriesDisc_comp hV hs _ _ g (paramTuple_comp (x := oneTuple x) hg PUnit.unit).symm).symm

omit [IsAlgClosed k] in
/-- Maps of torsors with sections over the punctured disc give maps of classes. -/
theorem map_onDisc {Y Y' : Over (Spec (CommRingCat.of k))} {g : A ⟶ B}
    {Q : SchemeTorsor (hopfGroup k H) Y} {Q' : SchemeTorsor (hopfGroup k H) Y'} {f : Y' ⟶ Y}
    (m : MapOver f Q' Q) {d : discOver k A ⟶ Y} {d' : discOver k B ⟶ Y'}
    (hd : discOverMap g ≫ d = d' ≫ f) {t : puncturedDiscOver k A ⟶ Q.tot}
    {t' : puncturedDiscOver k B ⟶ Q'.tot} (ht : t ≫ Q.proj = puncturedDiscInclusion k A ≫ d)
    (ht' : t' ≫ Q'.proj = puncturedDiscInclusion k B ≫ d')
    (h : t' ≫ m.hom = puncturedDiscOverMap g ≫ t) :
    (torsorGrassmannian (hopfGroup k H)).map g (onDisc Q d t ht).toClass =
      (onDisc Q' d' t' ht').toClass := by
  refine (TrivialisedTorsor.toClass_eq_pullback (a := onDisc Q d t ht) (b := onDisc Q' d' t' ht')
    (puncturedDiscOverMap_comp g) (m.restrict (discOverMap g) hd).hom
      (m.restrict (discOverMap g) hd).isPullback (m.restrict (discOverMap g) hd).act_hom ?_).symm
  refine (Q.isPullback_pullbackFst d).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, MapOver.restrict_hom_fst, IsPullback.lift_fst,
      ← Category.assoc, IsPullback.lift_fst, h]
  · rw [Category.assoc, Category.assoc, MapOver.restrict_hom_proj, IsPullback.lift_snd,
      ← Category.assoc, IsPullback.lift_snd, puncturedDiscOverMap_comp]

/-- **The classes of modifications are natural.** -/
theorem map_modificationClass (g : A ⟶ B) (h : Modification.IsPush g.hom M M') :
    (torsorGrassmannian (hopfGroup k H)).map g (modificationClass σ M) =
      modificationClass σ M' := by
  obtain ⟨hg, m, hm⟩ := h
  exact map_onDisc m (seriesDisc_source (hx := hx) hg) _ _ (sourceFrame_comp σ hg m hm)

variable {b : BunPoint X (hopfGroup k H)} {y : specOver b.algebra ⟶ X} {hy : ⊤ ≤ y.left ⁻¹ᵁ V}

/-- **The classes of the modifications of a bundle** with a frame on the disc at one point. -/
def sliceClass (σ : DiscFrame hV hs hy b.torsor) :
    NaturalClass H (Hecke.targetSlice b (oneTuple y)) where
  cls z := modificationClass σ (Hecke.modification z)
  map_cls φ := map_modificationClass σ _ (Hecke.isPush_modification φ)

end SatakeTheory.HeckeSlices
