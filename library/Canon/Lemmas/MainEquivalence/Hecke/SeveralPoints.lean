import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.OffPoints
import Canon.MainEquivalence.FramedPoint

/-!
# The classes of a modification at several points

A modification of a bundle at several points whose graphs do not meet has exactly one class in the
affine Grassmannian at each of them.  The classes are natural in the algebra, and at one point they
are those of `SatakeTheory.MainEquivalence.PointSection.modificationClass`.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Sections 1.4 and 3.1.

## Main results

* `SatakeTheory.MainEquivalence.existsUnique_hasClass`: the class at each point.
* `SatakeTheory.MainEquivalence.FramedPoint.hasClass_iff`: the case of a single point.
* `SatakeTheory.MainEquivalence.FramedPoint.HasClass.map`: the classes are natural.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral SatakeTheory.OpenWindow
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.PointFibre (puncture allPunctured)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {P : BunPoint X (hopfGroup k H)} {I : Type u} [Fintype I] {A B : CommAlgCat.{u} k}

/-- Sections of a bundle on the punctured disc that map to a given one determine the classes. -/
theorem FramedPoint.hasClass_iff_of_eq {y : I → (testScheme P.algebra ⟶ X)} (F : FramedPoint P)
    {M : Modification A y P.torsor}
    {t : testScheme (functionsFunctor.obj (allPunctured (pointDisc (movedPoint F.point M.map)))) ⟶
      (P.torsor.pullback (offToBase y M.map)).tot}
    (ht : t ≫ P.torsor.pullbackFst (offToBase y M.map) = F.band M.map)
    (ht' : (t ≫ M.off.hom) ≫ M.source.proj =
      functionsTestHom X (puncture (pointDisc (movedPoint F.point M.map))) ≫
        pointDiscι (movedPoint F.point M.map)) {c : (torsorGrassmannian (hopfGroup k H)).obj A} :
    F.HasClass M c ↔ seriesClass F.isAffineOpen F.isCoordinate (F.isDiscIn M.map)
      (TrivialisedTorsor.ofPart M.source (pointDiscι (movedPoint F.point M.map)) _
        (t ≫ M.off.hom) ht').toClass = c := by
  constructor
  · rintro ⟨t', a, m, h, hm, rfl⟩
    have hp (s : testScheme (functionsFunctor.obj
        (allPunctured (pointDisc (movedPoint F.point M.map)))) ⟶
        (P.torsor.pullback (offToBase y M.map)).tot) :
        (s ≫ (P.torsor.pullback (offToBase y M.map)).proj) ≫ graphsComplementι _ =
          (s ≫ M.off.hom) ≫ M.source.proj := by
      rw [Category.assoc, Category.assoc, M.off.isPullback.w]
    obtain rfl : t' = t := by
      refine (P.torsor.isPullback_pullbackFst (offToBase y M.map)).hom_ext (h.trans ht.symm)
        (graphsComplement.hom_ext ((hp t').trans (Eq.trans ?_ (ht'.symm.trans (hp t).symm))))
      rw [← hm, Category.assoc, m.isPullback.w, ← Category.assoc, a.triv_proj]
    let l := (MapOver.ofPullback M.source (pointDiscι (movedPoint F.point M.map))).lift m (𝟙 _)
      (Category.id_comp _)
    refine congrArg _ (TrivialisedTorsor.toClass_eq_iff.2 ⟨l.toIso rfl, ?_⟩).symm
    refine (M.source.isPullback_pullbackFst _).hom_ext ?_ ?_
    · rw [MapOver.toIso_hom_hom, Category.assoc]
      exact (congrArg (a.triv ≫ ·) (MapOver.lift_hom_fst _ _ _ _)).trans
        (hm.trans (IsPullback.lift_fst _ _ _ _).symm)
    · rw [MapOver.toIso_hom_hom, Category.assoc, l.isPullback.w, Category.comp_id, a.triv_proj]
      exact (IsPullback.lift_snd _ _ _ _).symm
  · intro h
    exact ⟨t, .ofPart M.source (pointDiscι (movedPoint F.point M.map)) _ (t ≫ M.off.hom) ht',
      .ofPullback _ _, ht, IsPullback.lift_fst _ _ _ _, h⟩

/-- At a single point the class is the class of the modification. -/
theorem FramedPoint.hasClass_iff [Nonempty I] {y : I → (testScheme P.algebra ⟶ X)}
    (F : FramedPoint P) (hy : ∀ i, y i = F.point) (M : Modification A y P.torsor)
    (c : (torsorGrassmannian (hopfGroup k H)).obj A) : F.HasClass M c ↔
      F.frame.modificationClass hy F.isAffineOpen F.isCoordinate F.le_preimage M = c :=
  F.hasClass_iff_of_eq (F.frame.bandSection_fst hy M.map) (TrivialisedTorsor.comp_hom_proj
    (isPullback_pointBand (paramTuple_eq_movedPoint hy M.map)).w
      (F.frame.bandSection_proj hy M.map) M.off)

/-- The punctured disc of a base change of a point that misses the graphs of some points misses the
graphs of their base changes. -/
theorem exists_lift_of_discMapOff {x : testScheme P.algebra ⟶ X}
    {y : I → (testScheme P.algebra ⟶ X)} {φ : P.algebra →ₐ[k] A} {ψ : P.algebra →ₐ[k] B}
    {f : A ⟶ B} (h : f.hom.comp φ = ψ)
    {q : testScheme (functionsFunctor.obj (allPunctured (pointDisc (movedPoint x φ)))) ⟶
      graphsComplement (paramTuple y φ)}
    (hq : q ≫ graphsComplementι _ =
      functionsTestHom X (puncture (pointDisc (movedPoint x φ))) ≫ pointDiscι (movedPoint x φ)) :
    ∃ q' : testScheme (functionsFunctor.obj (allPunctured (pointDisc (movedPoint x ψ)))) ⟶
        graphsComplement (paramTuple y ψ),
      q' ≫ graphsComplementι _ =
        functionsTestHom X (puncture (pointDisc (movedPoint x ψ))) ≫
          pointDiscι (movedPoint x ψ) ∧
      q' ≫ complementMap y h =
        functionsTestHom X (discMapOff f (PointSection.movedPoint_eq x h)) ≫ q := by
  have h₂ : functionsTestHom X (discMapOff f (PointSection.movedPoint_eq x h)) ≫
      functionsTestHom X (puncture (pointDisc (movedPoint x φ))) ≫ pointDiscι (movedPoint x φ) =
      (functionsTestHom X (puncture (pointDisc (movedPoint x ψ))) ≫
        pointDiscι (movedPoint x ψ)) ≫ X ◁ testHom f := by
    rw [← Category.assoc, discMapOff_comp, Category.assoc, PointSection.discMap_comp f _
      (isDiscToCurve_pointDiscι _) (isDiscToCurve_pointDiscι _), Category.assoc]
  have h₃ : (functionsTestHom X (puncture (pointDisc (movedPoint x ψ))) ≫
      pointDiscι (movedPoint x ψ)) ≫ X ◁ testHom f =
      (functionsTestHom X (discMapOff f (PointSection.movedPoint_eq x h)) ≫ q) ≫
        graphsComplementι (paramTuple y φ) :=
    h₂.symm.trans ((congrArg (_ ≫ ·) hq.symm).trans (Category.assoc _ _ _).symm)
  obtain ⟨q', hq'⟩ := SatakeTheory.CoarseFunctor.exists_lift_graphsComplement
    (x := paramTuple y ψ) (functionsTestHom X (puncture (pointDisc (movedPoint x ψ))) ≫
      pointDiscι (movedPoint x ψ)) fun p => by
    have hm : ((functionsTestHom X (discMapOff f (PointSection.movedPoint_eq x h)) ≫ q) ≫
        graphsComplementι (paramTuple y φ)).left p ∈ graphsComplementOpens (paramTuple y φ) :=
      ((functionsTestHom X (discMapOff f (PointSection.movedPoint_eq x h)) ≫ q).left p).2
    rw [← h₃] at hm
    rw [show paramTuple y ψ = fun i => testHom f ≫ paramTuple y φ i from
      funext (paramTuple_comp h), ← preimage_graphsComplementOpens]
    exact hm
  refine ⟨q', hq', graphsComplement.hom_ext ?_⟩
  refine (Category.assoc _ _ _).trans ((congrArg (q' ≫ ·) (complementMap_ι y h)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X ◁ testHom f) hq').trans h₃)

omit [IsAlgClosed k] in
/-- The frame on the punctured disc is natural. -/
theorem FramedPoint.discMapOff_band (F : FramedPoint P) {φ : P.algebra →ₐ[k] A}
    {ψ : P.algebra →ₐ[k] B} {f : A ⟶ B} (h : f.hom.comp φ = ψ) :
    functionsTestHom X (discMapOff f (PointSection.movedPoint_eq F.point h)) ≫ F.band φ =
      F.band ψ := by
  have hd : functionsTestHom X (PointSection.discMap f (PointSection.movedPoint_eq F.point h)) ≫
      functionsTestHom X (PointSection.discMap (CommAlgCat.ofHom φ : P.algebra ⟶ A) rfl) =
        functionsTestHom X (PointSection.discMap (CommAlgCat.ofHom ψ : P.algebra ⟶ B) rfl) :=
    ChainPoint.functionsTestHom_comp _ _ _ (CommAlgCat.hom_ext h)
  rw [band, ← Category.assoc, discMapOff_comp, Category.assoc, ← Category.assoc
    (functionsTestHom X (PointSection.discMap f _)), hd, band]

/-- Classes are natural, for a given map of torsors. -/
theorem FramedPoint.HasClass.map_of_map {y : I → (testScheme P.algebra ⟶ X)} {F : FramedPoint P}
    {f : A ⟶ B} {M : Modification A y P.torsor} {M' : Modification B y P.torsor}
    (hg : f.hom.comp M.map = M'.map) (m : MapOver (X ◁ testHom f) M'.source M.source)
    (h : M'.off.hom ≫ m.hom = (offMap y P.torsor hg).hom ≫ M.off.hom)
    {c : (torsorGrassmannian (hopfGroup k H)).obj A} (hc : F.HasClass M c) :
    F.HasClass M' ((torsorGrassmannian (hopfGroup k H)).map f c) := by
  obtain ⟨t, a, n, ht, hn, -⟩ := id hc
  have ht' : (t ≫ M.off.hom) ≫ M.source.proj =
      functionsTestHom X (puncture (pointDisc (movedPoint F.point M.map))) ≫
        pointDiscι (movedPoint F.point M.map) := by
    rw [← hn, Category.assoc, n.isPullback.w, ← Category.assoc, a.triv_proj]
  have hx := PointSection.movedPoint_eq F.point hg
  let v := functionsTestHom X (discMapOff f hx)
  obtain ⟨q, hq, hq'⟩ := exists_lift_of_discMapOff (x := F.point) hg
    (q := t ≫ (P.torsor.pullback (offToBase y M.map)).proj) (by
      rw [Category.assoc, ← M.off.isPullback.w, ← Category.assoc]
      exact ht')
  obtain ⟨t', h₁, h₂⟩ := (offMap y P.torsor hg).isPullback.exists_lift (v ≫ t) q
    ((Category.assoc _ _ _).trans hq'.symm)
  have ht₁ : t' ≫ P.torsor.pullbackFst (offToBase y M'.map) = F.band M'.map := by
    have h₀ : (offMap y P.torsor hg).hom ≫ P.torsor.pullbackFst (offToBase y M.map) =
      P.torsor.pullbackFst (offToBase y M'.map) := offMap_hom_fst hg
    rw [← h₀, ← Category.assoc, h₁, Category.assoc, ht]
    exact F.discMapOff_band hg
  have ht₂ : (t' ≫ M'.off.hom) ≫ M'.source.proj =
      functionsTestHom X (puncture (pointDisc (movedPoint F.point M'.map))) ≫
        pointDiscι (movedPoint F.point M'.map) := by
    rw [Category.assoc, M'.off.isPullback.w, ← Category.assoc, h₂, hq]
  refine (F.hasClass_iff_of_eq ht₁ ht₂).2 ?_
  rw [← (F.hasClass_iff_of_eq ht ht').1 hc]
  have h₃ : (t' ≫ M'.off.hom) ≫ m.hom = v ≫ t ≫ M.off.hom := by
    rw [Category.assoc, h, ← Category.assoc, h₁, Category.assoc]
  have e := TrivialisedTorsor.toClass_ofPart m (PointSection.discMap_comp f hx
    (isDiscToCurve_pointDiscι _) (isDiscToCurve_pointDiscι _)) (discMapOff_comp f hx) ht' ht₂ h₃
  rw [e]
  exact seriesClass_pullback F.isAffineOpen F.isCoordinate (F.isDiscIn M.map) (F.isDiscIn M'.map) _
    (PointSection.discMap f hx) (discMapOff f hx) rfl (discMapOff_comp f hx)

/-- Classes are natural. -/
theorem FramedPoint.HasClass.map {y : I → (testScheme P.algebra ⟶ X)} {F : FramedPoint P}
    {f : A ⟶ B} {M : Modification A y P.torsor} {M' : Modification B y P.torsor}
    (h : M.IsPush f.hom M')
    {c : (torsorGrassmannian (hopfGroup k H)).obj A} (hc : F.HasClass M c) :
    F.HasClass M' ((torsorGrassmannian (hopfGroup k H)).map f c) :=
  let ⟨hg, m, h⟩ := h
  hc.map_of_map hg m h

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Fintype I] in
/-- Points whose graphs do not meet stay apart after a change of the algebra. -/
theorem AreApart.map {R S : CommAlgCat.{u} k} {y : I → (testScheme R ⟶ X)} (hy : AreApart y)
    (φ : R ⟶ S) : AreApart fun i => testHom φ ≫ y i := fun _ _ h =>
  LiesOffGraphs.restrict (hy h) (testHom φ).left

/-- **The punctured disc at a point** misses the graphs of this point and of those that do not meet
it. -/
theorem exists_lift_of_eq_or_liesOffGraphs {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
    {y : I → (testScheme R ⟶ X)}
    (hy : ∀ j, y j = x ∨ LiesOffGraphs (fun _ : PUnit.{1} => x.left) (𝟙 _) (y j).left) :
    ∃ q : testScheme (functionsFunctor.obj (allPunctured (pointDisc x))) ⟶ graphsComplement y,
      q ≫ graphsComplementι y = functionsTestHom X (puncture (pointDisc x)) ≫ pointDiscι x := by
  classical
  have hid (p : testScheme R ⟶ X) : testHom (𝟙 R) ≫ p = p := by
    rw [PuncturedDiscData.testHom_id]
    exact Category.id_comp p
  let D : PuncturedDiscData X :=
    ⟨R, insert x (Finset.univ.image y), insert x (Finset.univ.image y), subset_rfl⟩
  obtain ⟨g, hg⟩ := exists_discToComplement y D (𝟙 R) fun j => (hid _).symm ▸
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem y (Finset.mem_univ j))
  let f : D ⟶ allPunctured (pointDisc x) :=
    { map := 𝟙 R
      exists_eq := fun q hq => ⟨x, Finset.mem_insert_self _ _,
        (hid _).trans (Finset.mem_singleton.1 hq).symm⟩
      mem_punctured := fun p hp => by
        rw [hid]
        obtain hp | hp := Finset.mem_insert.1 hp
        · exact .inl (Finset.mem_singleton.2 hp)
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
          refine (hy j).imp Finset.mem_singleton.2 fun h t ⟨q, hq⟩ => ?_
          obtain rfl := (Finset.mem_singleton.1 hq).symm
          exact h t PUnit.unit }
  refine ⟨functionsTestHom X f ≫ g, ?_⟩
  have h₁ := hg.functionsTestHom_comp f
  have h₂ := (isDiscToCurve_pointDiscι x).functionsTestHom_comp (puncture (pointDisc x))
  exact (Category.assoc _ _ _).trans (discToCurve_eq h₁ h₂)

/-- **The punctured disc at one of several points** misses the graphs of all if these do not
meet. -/
theorem AreApart.exists_lift {R : CommAlgCat.{u} k} {y : I → (testScheme R ⟶ X)} (hy : AreApart y)
    (i : I) : ∃ q : testScheme (functionsFunctor.obj (allPunctured (pointDisc (y i)))) ⟶
        graphsComplement y, q ≫ graphsComplementι y =
      functionsTestHom X (puncture (pointDisc (y i))) ≫ pointDiscι (y i) :=
  exists_lift_of_eq_or_liesOffGraphs fun j =>
    (eq_or_ne i j).imp (fun h => congrArg y h.symm) fun h => hy h

/-- The frame on the punctured disc lies over the curve. -/
theorem FramedPoint.band_proj (F : FramedPoint P) (φ : P.algebra →ₐ[k] A) :
    F.band φ ≫ P.torsor.proj = (functionsTestHom X (puncture (pointDisc (movedPoint F.point φ))) ≫
      pointDiscι (movedPoint F.point φ)) ≫ X ◁ testHom (CommAlgCat.ofHom φ : P.algebra ⟶ A) := by
  rw [band, Category.assoc, Category.assoc, PointSection.discMap_comp _ rfl F.frame.isDiscToCurve
    (isDiscToCurve_pointDiscι (movedPoint F.point φ)), Category.assoc]

/-- **A modification at several points** whose graphs do not meet has one class at each of them. -/
theorem existsUnique_hasClass (F : I → FramedPoint P) (hF : AreApart fun i => (F i).point)
    (M : Modification A (fun i => (F i).point) P.torsor) (i : I) : ∃! c, (F i).HasClass M c := by
  obtain ⟨q, hq⟩ := (hF.map (CommAlgCat.ofHom M.map)).exists_lift i
  obtain ⟨t, ht, ht'⟩ := (P.torsor.isPullback_pullbackFst
    (offToBase (fun i => (F i).point) M.map)).exists_lift ((F i).band M.map) q
    (((F i).band_proj M.map).trans ((congrArg (· ≫ X ◁ testHom _) hq.symm).trans
      (Category.assoc _ _ _)))
  have h c := (F i).hasClass_iff_of_eq (M := M) (c := c) ht (by
    rw [Category.assoc, M.off.isPullback.w, ← Category.assoc, ht']
    exact hq)
  exact ⟨_, (h _).2 rfl, fun c hc => ((h c).1 hc).symm⟩

end SatakeTheory.MainEquivalence

end
