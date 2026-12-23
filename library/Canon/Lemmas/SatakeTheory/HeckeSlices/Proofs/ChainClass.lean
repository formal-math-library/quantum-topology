import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.Proofs.SlicePoint
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.DiscSections
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.FramesIn

/-!
# Modifications by loops as points of the Grassmannian

Let a chain on the curve end at a bundle with a frame on the disc at a moving point, and let its
first bundle be the modification of this bundle by a loop.  Then a chain on the disc at the moving
point over it is a point of the Grassmannian, with the class of the inverse loop.

## Main results

* `SatakeTheory.HeckeSlices.isMove_of_sourceFrame`: the move between the two frames on the disc.
* `SatakeTheory.HeckeSlices.exists_openClass_chainPoint`: the point of the Grassmannian.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsTheory LanglandsTheory.ChainMoves SatakeTheory.OpenWindow SatakeTheory.HeckeKernel
open SatakeTheory.PointFibre (firstNode lastNode firstNode_le_offNode)
open SatakeTheory.Tori (sectionAt_nodeToCut section_nodeToCut_proj restrict_nodeToCut
  lift_act_mapOver)

namespace SatakeTheory.HeckeSlices

/-- The map off the graphs of a modification of torsors under a common one. -/
theorem comp_offOfIso_commonIso {B : Scheme.{u}} {G : Over B} [GrpObj G] {U U₀ D Y Y₀ W : Over B}
    {P : SchemeTorsor G Y₀} {S Q : SchemeTorsor G Y} {T : SchemeTorsor G D} {j : U ⟶ Y}
    {κ : U₀ ⟶ U} {o : U₀ ⟶ Y₀} {b c : D ⟶ Y} {f : Y ⟶ Y₀} {s : MapOver b T S} {t : MapOver c T Q}
    {v : U ⟶ D} {hs : v ≫ b = j} {ht : v ≫ c = j} {e : MapOver f Q P} {hκ : κ ≫ j ≫ f = o}
    {i : U₀ ⟶ Y} {hi : κ ≫ j = i} {w : W ⟶ T.tot} {w' : W ⟶ (P.pullback o).tot}
    (h₁ : w' ≫ P.pullbackFst o = w ≫ t.hom ≫ e.hom)
    (h₂ : w' ≫ (P.pullback o).proj ≫ κ ≫ v = w ≫ T.proj) :
    w' ≫ (offOfIso e hκ hi (commonIso s t hs ht)).hom = w ≫ s.hom := by
  let w₁ : W ⟶ (S.pullback j).tot := (toCommon s hs).isPullback.lift w
    (w' ≫ (P.pullback o).proj ≫ κ) (h₂.symm.trans (by simp only [Category.assoc]))
  have hw₁ : w₁ ≫ (toCommon s hs).hom = w := IsPullback.lift_fst _ _ _ _
  have hw₂ : w₁ ≫ (S.pullback j).proj = w' ≫ (P.pullback o).proj ≫ κ :=
    IsPullback.lift_snd _ _ _ _
  have key : w' ≫ (restrictionLift j e hκ).hom = w₁ ≫ (commonIso s t hs ht).hom.hom := by
    refine ((MapOver.ofPullback Q j).comp e).isPullback.hom_ext ?_ ?_
    · change _ ≫ Q.pullbackFst j ≫ e.hom = _ ≫ Q.pullbackFst j ≫ e.hom
      rw [Category.assoc, restrictionLift_hom, h₁, Category.assoc,
        ← Category.assoc (commonIso s t hs ht).hom.hom, commonIso_hom, ← Category.assoc w₁,
        ← Category.assoc w₁, hw₁, Category.assoc]
    · rw [Category.assoc, (restrictionLift j e hκ).isPullback.w, Category.assoc,
        SchemeTorsor.Hom.hom_proj, hw₂]
  rw [offOfIso_hom, ← Category.assoc, key, Category.assoc,
    ← Category.assoc (commonIso s t hs ht).hom.hom, LanglandsSpectral.hom_comp_inv,
    Category.id_comp, ← toCommon_hom s hs, ← Category.assoc, hw₁]

section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Fintype I] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {R : Type u} [CommRing R] [Algebra k R] {A : Type u} [CommRing A] [Algebra k A]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {y : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)}
  {D : Over (Spec (CommRingCat.of k))} {T : SchemeTorsor G D}
  {P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {S Q : SchemeTorsor G (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
  {b c : D ⟶ X ⊗ (Spec (.of A)).asOver (Spec (.of k))} {s : MapOver b T S} {t : MapOver c T Q}
  {v : graphsComplement y ⟶ D} {hs : v ≫ b = graphsComplementι y}
  {ht : v ≫ c = graphsComplementι y} {f : R →ₐ[k] A} {hx : y = paramTuple x f}
  {e : MapOver (X ◁ algHomEquivSpec f) Q P}

/-- The modification of two torsors under a common one. -/
theorem exists_modificationOfData_eq (hb : Mono b) :
    ∃ off : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) S,
      modificationOfData f hx (commonIso s t hs ht) e = ⟨f, S, off⟩ ∧
      ∀ {W : Over (Spec (CommRingCat.of k))} (w : W ⟶ T.tot)
        (w' : W ⟶ (P.pullback (offToBase x f)).tot),
        w' ≫ P.pullbackFst (offToBase x f) = w ≫ t.hom ≫ e.hom →
        w' ≫ (P.pullback (offToBase x f)).proj ≫ graphsComplementι (paramTuple x f) =
          w ≫ T.proj ≫ b → w' ≫ off.hom = w ≫ s.hom := by
  refine ⟨_, rfl, fun w w' h₁ h₂ => ?_⟩
  refine comp_offOfIso_commonIso (hi := tupleMap_ι hx) h₁ ((cancel_mono b).1 ?_)
  simp only [Category.assoc] at h₂ ⊢
  rw [hs, LanglandsSpectral.tupleMap_ι hx, h₂]

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
  {C : GlobalChain.{u, u + 1} X (hopfGroup k H)} {d c : GlobalCut C.operation}
  {N : GlobalNode C.operation} {τ : ColourOperation.{u + 1}}

section Restrictions

variable {A : RootedGrassmannianPoint k H X 0}
  {e : A.point.chain.operation = ColourOperation.toFactorisation.obj τ}
  (y : CrossChain C ⟨τ, A.point.chain, e⟩) (hA : IsLabelIn V A)

include hV hs hA in
/-- Sections off the point are determined by their restrictions to the curve. -/
theorem eq_of_openOff_comp
    (h : d.1 ≤ y.operation.lift (ColourChain.node ⟨τ, A.point.chain, e⟩ (PointFibre.offNode A)))
    {p q : Disc A.point.chain (PointFibre.offNode A) ⟶
      (A.point.chain.torsor (PointFibre.offNode A)).tot}
    (hpq : p ≫ (A.point.chain.torsor (PointFibre.offNode A)).proj =
      q ≫ (A.point.chain.torsor (PointFibre.offNode A)).proj)
    (hp : openOff hV hs hA ≫ (p ≫ (y.restriction (PointFibre.offNode A)).torsor.hom) ≫
        (nodeToCut h).hom =
      openOff hV hs hA ≫ (q ≫ (y.restriction (PointFibre.offNode A)).torsor.hom) ≫
        (nodeToCut h).hom) :
    p = q :=
  ((y.restriction (PointFibre.offNode A)).torsor.comp (nodeToCut h)).isPullback.hom_ext
    ((Category.assoc _ _ _).symm.trans (((cancel_epi _).1 hp).trans (Category.assoc _ _ _))) hpq

variable (hV hs)

/-- The punctured disc in that of a node around the point. -/
theorem openOff_discMap_first : openOff hV hs hA ≫ discMap (firstNode_le_offNode A) =
    puncturedDiscInclusion k A.point.chain.algebra ≫ openOn hV hs hA :=
  (congrArg (openOff hV hs hA ≫ ·) (ChainPoint.functionsTestHom_congr rfl)).trans
    (openOff_comp hV hs hA)

/-- Sections of the first bundle off the point, read on the curve. -/
theorem openOff_sectionAt_first {t : Disc A.point.chain (firstNode A) ⟶
      (A.point.chain.torsor (firstNode A)).tot}
    (ht : t ≫ (A.point.chain.torsor (firstNode A)).proj = 𝟙 _)
    (h : d.1 ≤ y.operation.lift (ColourChain.node ⟨τ, A.point.chain, e⟩ (firstNode A)))
    (h' : d.1 ≤ y.operation.lift (ColourChain.node ⟨τ, A.point.chain, e⟩ (PointFibre.offNode A))) :
    openOff hV hs hA ≫ (sectionAt (firstNode_le_offNode A) t ht ≫
        (y.restriction (PointFibre.offNode A)).torsor.hom) ≫ (nodeToCut h').hom =
      puncturedDiscInclusion k A.point.chain.algebra ≫ openOn hV hs hA ≫ t ≫
        (y.restriction (firstNode A)).torsor.hom ≫ (nodeToCut h).hom := by
  have hN : (PointFibre.offNode A).support.Nonempty := ⟨0, trivial⟩
  refine (congrArg (openOff hV hs hA ≫ ·) (sectionAt_nodeToCut y h ht (firstNode_le_offNode A) hN
    h')).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ _) (openOff_discMap_first hV hs hA)).trans (Category.assoc _ _ _)

/-- Sections of the last bundle off the point, read on the curve. -/
theorem openOff_sectionAt_last {t : Disc A.point.chain (lastNode A) ⟶
      (A.point.chain.torsor (lastNode A)).tot}
    (ht : t ≫ (A.point.chain.torsor (lastNode A)).proj = 𝟙 _)
    (h : d.1 ≤ y.operation.lift (ColourChain.node ⟨τ, A.point.chain, e⟩ (lastNode A)))
    (h' : d.1 ≤ y.operation.lift (ColourChain.node ⟨τ, A.point.chain, e⟩ (PointFibre.offNode A))) :
    openOff hV hs hA ≫ (sectionAt ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) t
        ht ≫ (y.restriction (PointFibre.offNode A)).torsor.hom) ≫ (nodeToCut h').hom =
      puncturedDiscInclusion k A.point.chain.algebra ≫ openOn hV hs hA ≫ t ≫
        (y.restriction (lastNode A)).torsor.hom ≫ (nodeToCut h).hom := by
  have hN : (PointFibre.offNode A).support.Nonempty := ⟨0, trivial⟩
  refine (congrArg (openOff hV hs hA ≫ ·) (sectionAt_nodeToCut y h ht
    ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) hN h')).trans
      ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ _) (openOff_comp hV hs hA)).trans (Category.assoc _ _ _)

end Restrictions

variable {hd : d.1 ≤ N} {hc : c.1 ≤ N} {R : CommAlgCat.{u} k}
  {x : specOver R ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R)}
  (σ : DiscFrame hV hs hx P) {f : (R : Type u) →ₐ[k] C.algebra}
  (m : MapOver (X ◁ algHomEquivSpec f) (cutWhole C c) P)

section Off

variable (off : MapOver (Y := X ⊗ testScheme C.algebra)
    (graphsComplementι (paramTuple (oneTuple x) f)) (P.pullback (offToBase (oneTuple x) f))
      (cutWhole C d))
  (hoff : ∀ {W : Over (Spec (CommRingCat.of k))} (w : W ⟶ (C.torsor N).tot)
    (w' : W ⟶ (P.pullback (offToBase (oneTuple x) f)).tot),
    w' ≫ P.pullbackFst _ = w ≫ (nodeToCut hc).hom ≫ m.hom →
    w' ≫ (P.pullback _).proj ≫ graphsComplementι _ = w ≫ (C.torsor N).proj ≫ nodeι C.points N →
    w' ≫ off.hom = w ≫ (nodeToCut hd).hom)

include hoff

omit [Algebra.FiniteType k H] in
/-- The frame of the source of a modification whose source is the bundle at a cut. -/
theorem comp_sourceFrame {B : CommAlgCat.{u} k} {κ : C.algebra ⟶ B}
    {w : puncturedDiscOver k B ⟶ (C.torsor N).tot}
    (h₁ : w ≫ (nodeToCut hc).hom ≫ m.hom =
      puncturedDiscInclusion k B ≫ discOverMap (CommAlgCat.ofHom f ≫ κ) ≫ σ.hom)
    (h₂ : w ≫ (C.torsor N).proj ≫ nodeι C.points N = puncturedDiscOverMap κ ≫
      puncturedDiscInclusion k C.algebra ≫ seriesDisc hV hs (le_preimage_paramTuple hx f)) :
    puncturedDiscOverMap κ ≫ sourceFrame σ ⟨f, cutWhole C d, off⟩ = w ≫ (nodeToCut hd).hom := by
  let M : Modification C.algebra (oneTuple x) P := ⟨f, cutWhole C d, off⟩
  refine (Category.assoc _ _ _).symm.trans (hoff w (puncturedDiscOverMap κ ≫ offFrame σ M) ?_ ?_)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (offFrame_fst σ M)).trans ?_)
    refine (inclusion_comp κ ?_).symm.trans h₁.symm
    rw [discOverMap_comp, Category.assoc]
  · refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) h₂.symm)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (offFrame_proj σ M)).trans
      (paramOff_ι hV hs hx f))

/-- **The move of a point of the Grassmannian over a modification** by a loop. -/
theorem isMove_of_sourceFrame {A : RootedGrassmannianPoint k H X 0}
    {e : A.point.chain.operation = ColourOperation.toFactorisation.obj τ}
    (y : CrossChain C ⟨τ, A.point.chain, e⟩) (hA : IsLabelIn V A)
    (h₀ : d.1 ≤ y.operation.lift (ColourChain.node ⟨τ, A.point.chain, e⟩ (firstNode A)))
    (h₁ : c.1 ≤ y.operation.lift (ColourChain.node ⟨τ, A.point.chain, e⟩ (lastNode A)))
    (hN : N ≤ y.operation.lift (ColourChain.node ⟨τ, A.point.chain, e⟩ (PointFibre.offNode A)))
    (hp : testHom y.map ≫ paramTuple (oneTuple x) f ⟨⟩ = hA.isDiscIn.point)
    {t : Disc A.point.chain (lastNode A) ⟶ (A.point.chain.torsor (lastNode A)).tot}
    (ht : t ≫ (A.point.chain.torsor (lastNode A)).proj = 𝟙 _)
    {s' : discOver k C.algebra ⟶ (cutWhole C d).tot}
    (hframe : openOn hV hs hA ≫ A.frame ≫ (y.restriction (firstNode A)).torsor.hom ≫
      (nodeToCut h₀).hom = discOverMap y.map ≫ s')
    (hlast : openOn hV hs hA ≫ t ≫ (y.restriction (lastNode A)).torsor.hom ≫
      (nodeToCut h₁).hom ≫ m.hom = discOverMap (CommAlgCat.ofHom f ≫ y.map) ≫ σ.hom)
    {a : puncturedDiscOver k C.algebra ⟶ hopfGroup k H}
    (ha : lift (puncturedDiscInclusion k C.algebra ≫ s') a ≫ (cutWhole C d).act =
      sourceFrame σ ⟨f, cutWhole C d, off⟩)
    {b : Disc A.point.chain (PointFibre.offNode A) ⟶ hopfGroup k H}
    (hb : openOff hV hs hA ≫ b = puncturedDiscOverMap y.map ≫ a) :
    ChainMoves.IsMove (firstNode_le_offNode A)
      ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) A.frame_proj ht b := by
  refine eq_of_openOff_comp (hV := hV) (hs := hs) y hA (hd.trans hN)
    ((act_proj_eq_id _ (sectionAt_proj _ _ _) b).trans (sectionAt_proj _ _ _).symm) ?_
  let w : puncturedDiscOver k A.point.chain.algebra ⟶ (C.torsor N).tot :=
    (openOff hV hs hA ≫ sectionAt ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) t
      ht ≫ (y.restriction (PointFibre.offNode A)).torsor.hom) ≫ (C.restrict hN).hom
  have hw {c : GlobalCut C.operation} (hc : c.1 ≤ N) : w ≫ (nodeToCut hc).hom =
      openOff hV hs hA ≫ (sectionAt ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ)
        t ht ≫ (y.restriction (PointFibre.offNode A)).torsor.hom) ≫
          (nodeToCut (hc.trans hN)).hom := by
    rw [Category.assoc, restrict_nodeToCut, Category.assoc]
  have hw' : w ≫ (nodeToCut hc).hom = puncturedDiscInclusion k A.point.chain.algebra ≫
      openOn hV hs hA ≫ t ≫ (y.restriction (lastNode A)).torsor.hom ≫ (nodeToCut h₁).hom :=
    (hw hc).trans (openOff_sectionAt_last hV hs y hA ht h₁ _)
  have hlast' : w ≫ (nodeToCut hc).hom ≫ m.hom = puncturedDiscInclusion k A.point.chain.algebra ≫
      discOverMap (CommAlgCat.ofHom f ≫ y.map) ≫ σ.hom := by
    rw [← hlast, ← Category.assoc, hw']
    simp only [Category.assoc]
  have hproj : w ≫ (C.torsor N).proj ≫ nodeι C.points N = puncturedDiscOverMap y.map ≫
      puncturedDiscInclusion k C.algebra ≫ seriesDisc hV hs (le_preimage_paramTuple hx f) := by
    have hb : openOn hV hs hA ≫ (y.restriction (lastNode A)).base ≫ graphsComplementι _ =
        discOverMap y.map ≫ seriesDisc hV hs (le_preimage_paramTuple hx f) :=
      (openSeries_comp_discToCurve hV hs hA.isDiscIn hA.isDiscIn.le_preimage_point rfl
        (y.restriction (lastNode A)).isDiscToCurve).trans
          (seriesDisc_comp hV hs _ hA.isDiscIn.le_preimage_point y.map hp)
    have h₂ : w ≫ (nodeToCut hc).hom ≫ (cutWhole C c).proj =
        puncturedDiscInclusion k A.point.chain.algebra ≫ openOn hV hs hA ≫
          (t ≫ (y.restriction (lastNode A)).torsor.hom ≫ (nodeToCut h₁).hom) ≫
            (cutWhole C c).proj := by
      rw [← Category.assoc, hw']
      simp only [Category.assoc]
    exact (congrArg (w ≫ ·) (nodeToCut hc).isPullback.w.symm).trans (h₂.trans
      ((congrArg (fun z => _ ≫ openOn hV hs hA ≫ z) (section_nodeToCut_proj y h₁ ht)).trans
        (inclusion_comp y.map hb)))
  have key := comp_sourceFrame σ m (κ := y.map) off hoff (w := w) hlast' hproj
  refine Eq.trans ?_ (key.trans (hw hd))
  have h₂ : openOff hV hs hA ≫ (sectionAt (firstNode_le_offNode A) A.frame A.frame_proj ≫
      (y.restriction (PointFibre.offNode A)).torsor.hom) ≫ (nodeToCut (hd.trans hN)).hom =
        puncturedDiscOverMap y.map ≫ puncturedDiscInclusion k C.algebra ≫ s' :=
    (openOff_sectionAt_first hV hs y hA A.frame_proj h₀ _).trans (inclusion_comp y.map hframe)
  refine Eq.trans ?_ (congrArg (puncturedDiscOverMap y.map ≫ ·) ha)
  refine Eq.trans ?_ ((congrArg₂ (fun p q => lift p q ≫ (cutWhole C d).act) h₂ hb).trans
    (by rw [comp_lift_assoc]))
  rw [← lift_act_mapOver, ← lift_act_mapOver, comp_lift_assoc]

end Off

variable [Algebra.FinitePresentation k H] {P₀ : RootedChainPoint.{u, u + 1} k H X}
  (ho : P₀.chain.operation = FactorisationOperation.identity (FactorisationColour.whole 0 true))
  {e : P₀.chain.operation = ColourOperation.toFactorisation.obj τ}
  (y : CrossChain C ⟨τ, P₀.chain, e⟩)
  (h₀ : d.1 ≤ y.operation.lift (ColourChain.node ⟨τ, P₀.chain, e⟩
    ((ChainPoint.startNode (ho ▸ rfl)).around Set.univ)))
  (h₁ : c.1 ≤ y.operation.lift (ColourChain.node ⟨τ, P₀.chain, e⟩
    ((ChainPoint.endNode (ho ▸ rfl)).around Set.univ)))
  (hN : N ≤ y.operation.lift (ColourChain.node ⟨τ, P₀.chain, e⟩
    ((ChainPoint.endNode (ho ▸ rfl)).offPoints Set.univ)))
  (hp : ∀ i, P₀.chain.points i = testHom y.map ≫ paramTuple (oneTuple x) f ⟨⟩)
  {g : LoopGroup k H C.algebra}

include h₀ h₁ hN hp

/-- The point of the Grassmannian of a modification with a given map off the graph. -/
theorem exists_openClass_of_off {M : Modification C.algebra (oneTuple x) P}
    {off : MapOver (Y := X ⊗ testScheme C.algebra) (graphsComplementι (paramTuple (oneTuple x) f))
      (P.pullback (offToBase (oneTuple x) f)) (cutWhole C d)} (hM : M = ⟨f, cutWhole C d, off⟩)
    {s' : (C.torsor N).tot ⟶ (cutWhole C d).tot} (hs' : (nodeToCut hd).hom = s')
    {t' : (C.torsor N).tot ⟶ P.tot} (ht' : (nodeToCut hc).hom ≫ m.hom = t')
    {b' : (C.torsor N).tot ⟶ X ⊗ specOver C.algebra}
    (hb' : (C.torsor N).proj ≫ nodeι C.points N = b')
    {o' : (P.pullback (offToBase (oneTuple x) f)).tot ⟶ (cutWhole C d).tot} (ho' : off.hom = o')
    (hoff : ∀ {W : Over (Spec (CommRingCat.of k))} (w : W ⟶ (C.torsor N).tot)
      (w' : W ⟶ (P.pullback (offToBase (oneTuple x) f)).tot),
      w' ≫ P.pullbackFst _ = w ≫ t' → w' ≫ (P.pullback _).proj ≫ graphsComplementι _ = w ≫ b' →
      w' ≫ o' = w ≫ s')
    (hg : loopTorsorClass k H C.algebra g = modificationClass σ M) :
    ∃ s₀ hs₀, ∃ hA : IsLabelIn V (⟨P₀, ho, s₀, hs₀⟩ : RootedGrassmannianPoint k H X 0),
      openClass hV hs hA =
        (torsorGrassmannian (hopfGroup k H)).map y.map (loopTorsorClass k H C.algebra g⁻¹) ∧
      ∃ t, t ≫ (P₀.chain.torsor ((ChainPoint.endNode (ho ▸ rfl)).around Set.univ)).proj = 𝟙 _ := by
  subst hM hs' ht' hb' ho'
  obtain ⟨s', hs', ha⟩ := exists_section_of_loopTorsorClass hg
  have hV' (i) : ⊤ ≤ (P₀.chain.points i).left ⁻¹ᵁ V := hp i ▸ fun p _ => le_preimage_paramTuple hx f
    (trivial : (testHom y.map).left p ∈ (⊤ : (testScheme _).left.Opens))
  have hD : IsDiscIn V (P₀.chain.discOn Set.univ) := by
    have : Subsingleton (FactorisationOperation.Label P₀.chain.operation) := by
      rw [ho]
      exact inferInstanceAs (Subsingleton (Fin 1))
    refine ⟨discOn_punctured _, OneLabel.card_points_of_subsingleton _, fun q hq => ?_⟩
    obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact hV' i
  have hpD : testHom y.map ≫ paramTuple (oneTuple x) f ⟨⟩ = hD.point := by
    obtain ⟨i, -, hi⟩ := (ChainNode.mem_pointsAt _).1 hD.point_mem
    exact (hp i).symm.trans hi
  let n₀ : ChainNode P₀.chain.operation := (ChainPoint.startNode (ho ▸ rfl)).around Set.univ
  let n₁ : ChainNode P₀.chain.operation := (ChainPoint.endNode (ho ▸ rfl)).around Set.univ
  have hb₀ : IsDiscToCurve (P₀.chain.discOn Set.univ) y.map ((y.restriction n₀).base ≫
      nodeι C.points _) := (y.restriction n₀).isDiscToCurve
  let T₀ := (y.restriction n₀).torsor.comp (nodeToCut h₀)
  obtain ⟨s₀, hs₀, hframe⟩ :=
    exists_section_of_series hV hs hD (le_preimage_paramTuple hx f) hpD T₀ hb₀ hs'
  have hb₁ : IsDiscToCurve (P₀.chain.discOn Set.univ) (CommAlgCat.ofHom f ≫ y.map)
      (((y.restriction n₁).base ≫ nodeι C.points _) ≫ X ◁ testHom (CommAlgCat.ofHom f)) :=
    (y.restriction n₁).isDiscToCurve.comp_testHom (CommAlgCat.ofHom f)
  let T₁ := ((y.restriction n₁).torsor.comp (nodeToCut h₁)).comp m
  have hxD : testHom (CommAlgCat.ofHom f ≫ y.map) ≫ x = hD.point :=
    (congrArg (· ≫ x) (PuncturedDiscData.testHom_comp _ _)).trans
      ((Category.assoc _ _ _).trans hpD)
  obtain ⟨t, ht, hlast⟩ := exists_section_of_series hV hs hD hx hxD T₁ hb₁ σ.hom_proj
  let A : RootedGrassmannianPoint k H X 0 := ⟨P₀, ho, s₀, hs₀⟩
  have hA : IsLabelIn V A := hV'
  let b : Disc A.point.chain (PointFibre.offNode A) ⟶ hopfGroup k H :=
    inv (openOff hV hs hA) ≫ puncturedDiscOverMap y.map ≫ loopSection k H C.algebra g⁻¹
  have hb : openOff hV hs hA ≫ b = puncturedDiscOverMap y.map ≫ loopSection k H C.algebra g⁻¹ :=
    IsIso.hom_inv_id_assoc _ _
  have hmove := isMove_of_sourceFrame σ m off hoff (A := A) y hA h₀ h₁ hN hpD ht
    hframe hlast ha hb
  refine ⟨s₀, hs₀, hA, ?_, t, ht⟩
  have hloop : pointMap (openLaurent hA.isDiscIn hV hs).toAlgHom b =
      HopfAlgebra.pointsMap k H (LaurentSeries.mapCoeffAlgHom y.map.hom) g⁻¹ := by
    refine Units.ext (WithConv.ofConv_injective (algHomEquivSpec.injective ?_))
    exact (PointFibre.loopSection_pointMap _ b).trans
      (hb.trans (puncturedDiscOverMap_loopSection k H y.map g⁻¹))
  exact (openClass_eq_loopTorsorClass hV hs hA hmove).trans
    ((congrArg (loopTorsorClass k H P₀.chain.algebra) hloop).trans
      (OneLabel.map_loopTorsorClass y.map g⁻¹).symm)

/-- **The point of the Grassmannian of a modification** by a loop, whose last bundle has a
section. -/
theorem exists_openClass_chainPoint {l : PUnit.{u + 1} → Fin C.operation.tgt.size}
    {hl : N.punctured ⊆ Set.range l}
    {hf : (fun i => C.points (l i)) = paramTuple (oneTuple x) f}
    (hg : loopTorsorClass k H C.algebra g =
      modificationClass σ (modificationOf (chainPoint hd hc hl) f hf m)) :
    ∃ s₀ hs₀, ∃ hA : IsLabelIn V (⟨P₀, ho, s₀, hs₀⟩ : RootedGrassmannianPoint k H X 0),
      openClass hV hs hA =
        (torsorGrassmannian (hopfGroup k H)).map y.map (loopTorsorClass k H C.algebra g⁻¹) ∧
      ∃ t, t ≫ (P₀.chain.torsor ((ChainPoint.endNode (ho ▸ rfl)).around Set.univ)).proj = 𝟙 _ := by
  obtain ⟨off, hM, hoff⟩ := exists_modificationOfData_eq (b := nodeι C.points N)
    (s := nodeToCut hd) (t := nodeToCut hc) (hs := complementToNode_ι C.points hl)
    (ht := complementToNode_ι C.points hl) (hx := hf) (e := m)
    (inferInstanceAs (Mono (graphsComplementι _)))
  have eM : modificationOf (chainPoint hd hc hl) f hf m = ⟨f, cutWhole C d, off⟩ := by
    refine Eq.trans ?_ hM
    exact rfl
  refine exists_openClass_of_off (hd := hd) (hc := hc) σ m ho y h₀ h₁ hN hp (off := off) eM
    ?_ ?_ ?_ ?_ hoff hg <;> exact rfl

end SatakeTheory.HeckeSlices

end
