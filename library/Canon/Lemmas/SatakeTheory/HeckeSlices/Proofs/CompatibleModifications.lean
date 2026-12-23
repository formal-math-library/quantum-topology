import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.RootExtension
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.DeformationValue
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.TypedModifications

/-!
# Covectors that agree under modifications of constant class

A covector of the parameters of a bundle may agree with a covector at the source of a modification,
on all deformations with a constant lattice.  Then it takes the values of the latter at the sources
of the modifications of constant class.

## Main results

* `SatakeTheory.HeckeSlices.toFun_eq_deformationValue`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
open DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor SatakeTheory.OneLabel
open SatakeTheory.Transforms

namespace SatakeTheory.HeckeSlices

section Push

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {ι : Type u} [Fintype ι] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

section Tuples

variable {R : Type u} [CommRing R] [Algebra k R] {A : Type u} [CommRing A] [Algebra k A]
  {B : Type u} [CommRing B] [Algebra k B] {x : ι → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} {M : Modification A x P}
  {g : A →ₐ[k] B}

/-- A map of the bundles before two modifications makes one of them the inverse image of the
other. -/
def IsPushBy {M' : Modification B x P} (m : MapOver (X ◁ algHomEquivSpec g) M'.source M.source) :
    Prop :=
  ∃ hg : g.comp M.map = M'.map, M'.off.hom ≫ m.hom = (offMap x P hg).hom ≫ M.off.hom

/-- Such a map commutes with the isomorphisms off the graphs. -/
theorem IsPushBy.comm {y : ι → ((Spec (.of B)).asOver (Spec (.of k)) ⟶ X)}
    {S T : SchemeTorsor G (X ⊗ (Spec (.of B)).asOver (Spec (.of k)))} {f : R →ₐ[k] B}
    {hy : y = paramTuple x f} {α : S.pullback (graphsComplementι y) ≅ T.pullback _}
    {e : MapOver (X ◁ algHomEquivSpec f) T P} {m : MapOver (X ◁ algHomEquivSpec g) S M.source}
    (hm : IsPushBy (M := M) (M' := modificationOfData f hy α e) m)
    (hp : ∀ i, y i = algHomEquivSpec g ≫ paramTuple x M.map i)
    (t : MapOver (X ◁ algHomEquivSpec g) T (P.pullback (X ◁ algHomEquivSpec M.map)))
    (ht : t.hom ≫ P.pullbackFst (X ◁ algHomEquivSpec M.map) = e.hom) :
    α.hom.hom ≫ T.pullbackFst (graphsComplementι y) ≫ t.hom =
      (m.restrict (graphsComplementMap _ _ y hp) (graphsComplementMap_ι _ _ y hp)).hom ≫
        (isoOfOff (X ◁ algHomEquivSpec M.map)
          (graphsComplementι (paramTuple x M.map)) M.off).hom.hom ≫
            (P.pullback (X ◁ algHomEquivSpec M.map)).pullbackFst _ := by
  obtain ⟨hf, hm⟩ := hm
  have h := offOfIso_isoOfOff M.off (graphsComplement.hom_ext
    ((tupleMap_ι (f := M.map) rfl).trans (Category.id_comp _).symm)) (tupleMap_ι_whiskerLeft rfl)
      (tupleMap_ι rfl)
  exact comm_of_offOfIso_comp (e := MapOver.ofPullback P _) ht (tupleMap_ι_whiskerLeft rfl)
    (tupleMap_ι_whiskerLeft hy) (offMap x P hf) (offMap_hom_fst hf) (tupleMap_comp hp hf rfl hy)
    (tupleMap_ι rfl) (tupleMap_ι hy) (hm.trans (congrArg (_ ≫ ·) h.symm))

end Tuples

variable {A : Type u} [CommRing A] [Algebra k A]

/-- A map of modifications comes from a morphism from the point of the first. -/
theorem exists_heckePointOf_hom {R : CommAlgCat.{u} k}
    {x : ι → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
    {P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} {h : HeckePoint X G ι}
    {f : R →ₐ[k] h.algebra} {hx : h.points = paramTuple x f}
    {e : MapOver (X ◁ algHomEquivSpec f) h.target P} {M : Modification A x P}
    {g : A →ₐ[k] h.algebra} {n : MapOver (X ◁ algHomEquivSpec g) h.source M.source}
    (hn : IsPushBy (M := M) (M' := modificationOf h f hx e) n) :
    ∃ m : HeckePoint.Hom (heckePointOf (A := .of k A) M) h, m.map = CommAlgCat.ofHom g ∧
      m.source.hom = n.hom ∧
        m.target.hom ≫ P.pullbackFst (X ◁ algHomEquivSpec M.map) = e.hom := by
  have hf : g.comp M.map = f := hn.1
  have hpts : ∀ i, h.points i = algHomEquivSpec g ≫ paramTuple x M.map i :=
    fun i => (congrFun hx i).trans (paramTuple_comp hf i)
  have hw : (X ◁ algHomEquivSpec g) ≫ X ◁ algHomEquivSpec M.map = X ◁ algHomEquivSpec f := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← algHomEquivSpec_comp, hf]
  let t : MapOver (X ◁ algHomEquivSpec g) h.target (P.pullback (X ◁ algHomEquivSpec M.map)) :=
    (MapOver.ofPullback P _).lift e _ hw
  have ht : t.hom ≫ P.pullbackFst (X ◁ algHomEquivSpec M.map) = e.hom :=
    MapOver.lift_hom_fst _ _ _ hw
  exact ⟨⟨CommAlgCat.ofHom g, hpts, n, t, hn.comm hpts t ht⟩, rfl, rfl, ht⟩

/-- A map of modifications comes from a morphism of their points. -/
theorem exists_sliceOf_hom {b : BunPoint X G} {x : ι → (specOver b.algebra ⟶ X)}
    {M : Modification A x b.torsor} {y : (Hecke.targetSlice b x).obj}
    {g : A →ₐ[k] (Hecke.heckePt y).algebra}
    {n : MapOver (X ◁ algHomEquivSpec g) (Hecke.modification y).source M.source}
    (hn : IsPushBy (M := M) (M' := Hecke.modification y) n) :
    ∃ φ : Hecke.sliceOf (A := .of k A) M ⟶ y,
      (show HeckePoint.Hom _ _ from φ.1).map = CommAlgCat.ofHom g ∧
        (show HeckePoint.Hom _ _ from φ.1).source.hom = n.hom := by
  obtain ⟨m, hg, hm, ht⟩ := exists_heckePointOf_hom hn
  exact ⟨CategoryOfElements.homMk _ _ m (Subtype.ext
    (BunPoint.Hom.ext ((congrArg (_ ≫ ·) hg).trans (CommAlgCat.hom_ext hn.1)) ht)), hg, hm⟩

end Push

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {b : BunPoint X (hopfGroup k H)} {x : specOver b.algebra ⟶ X}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} (σ : DiscFrame hV hs hx b.torsor) {ρ : MatrixRealisation k H} {N : ℕ}
  {Γ : Over (Spec (CommRingCat.of k))} (i : Γ ⟶ ρ.latticeAmbient N k) [IsClosedImmersion i.left]
  (U : Γ.left.Opens) (L : StackLine (bunStack X (hopfGroup k H)))

/-- A modification of constant class has a constant lattice. -/
theorem exists_latticePoint_eq {z : (typedSlice σ i U).obj} {A : CommAlgCat.{u} k}
    (g : (Hecke.heckePt z.obj).algebra ⟶ A) {M : Modification A (oneTuple x) b.torsor}
    (h : modificationClass σ M = (torsorGrassmannian (hopfGroup k H)).map g
      (modificationClass σ (Hecke.modification z.obj))) :
    ∃ hM : IsTypeIn σ i U (Hecke.sliceOf M),
      latticePoint σ i U ⟨Hecke.sliceOf M, hM⟩ = testHom g ≫ latticePoint σ i U z := by
  have e : (sliceClass σ).cls (Hecke.sliceOf M) =
      (torsorGrassmannian (hopfGroup k H)).map g ((sliceClass σ).cls z.obj) := by
    have h1 := map_modificationClass σ (𝟙 A) (isPush_modificationOf_heckePointOf M)
    rw [CategoryTheory.Functor.map_id] at h1
    exact h1.symm.trans h
  have h' : IsLoopClass ρ N ((sliceClass σ).cls (Hecke.sliceOf M)) :=
    (congrArg (IsLoopClass ρ N) e).mpr (z.property.choose.map g)
  have hu : (testHom g ≫ latticePoint σ i U z) ≫ openPartι U ≫ i = classWindow h' :=
    (Category.assoc _ _ _).trans ((congrArg (testHom g ≫ ·) (latticePoint_comp σ i U z)).trans
      ((map_classWindow _ g).trans ((classWindow_eq_iff _ h').2 e.symm)))
  have : Mono i := Over.mono_of_mono_left _
  have : Mono (openPartι U) := Over.mono_of_mono_left _
  exact ⟨⟨h', _, hu⟩, (cancel_mono (openPartι U ≫ i)).1
    ((latticePoint_comp σ i U ⟨Hecke.sliceOf M, _⟩).trans hu.symm)⟩

/-- The universal point of the spectrum of an algebra. -/
abbrev universalPoint (R : CommAlgCat.{u} k) : (schemePoints (testScheme R)).obj :=
  ⟨R, 𝟙 _⟩

variable {σ i U L} {w : (typedRoots σ i U L).obj}

/-- **Covectors that agree under modifications of constant class**: the first has the values of the
second at the sources of these modifications. -/
theorem toFun_eq_deformationValue {ξ : Covector ((typedBase σ i U L).obj w)}
    {ν : Covector ((typedResult σ i U L).obj w)}
    (h : ∀ ⦃y : (typedRoots σ i U L).obj⦄ (f : y ⟶ w)
      (j : (typedKind σ i U L).obj w ⟶ (typedKind σ i U L).obj y)
      (D : tangentVectors ((typedRoots σ i U L).p.map f).hom), j ≫ (typedKind σ i U L).map f = 𝟙 _ →
        (∀ a, D.1 (algebraIso (typedKind σ i U L) y
          (((schemePoints (openPart U)).p.map j).hom a)) = 0) →
        (ν.pullback (typedResult σ i U L)).toFun f D = (ξ.pullback (typedBase σ i U L)).toFun f D)
    {η : Covector (X := bunStack X (hopfGroup k H))
      (bunPoint _ (Hecke.modification w.point.obj).source)}
    (hη : ∀ ⦃v : (squareRootGerbe L).obj⦄ (g : v ⟶ (typedResult σ i U L).obj w)
      (D : tangentVectors ((bunStack X (hopfGroup k H)).p.map g.point).hom),
        η.toFun g.point D = ν.toFun g D)
    (g : universalPoint b.algebra ⟶ (typedBase σ i U L).obj w)
    {d : b.algebra ⟶ dual (Hecke.heckePt w.point.obj).algebra}
    (hd : d ≫ dualπ _ = (schemePoints (testScheme b.algebra)).p.map g)
    {M' : Modification (dual (Hecke.heckePt w.point.obj).algebra) (oneTuple x) b.torsor}
    (hM' : CommAlgCat.ofHom M'.map = d)
    (hc : modificationClass σ M' = (torsorGrassmannian (hopfGroup k H)).map (dualι _)
      (modificationClass σ (Hecke.modification w.point.obj)))
    (hp : (dualπ _).hom.comp M'.map = (Hecke.modification w.point.obj).map)
    (n : MapOver (X ◁ testHom (dualπ _)) (Hecke.modification w.point.obj).source M'.source)
    (hn : (Hecke.modification w.point.obj).off.hom ≫ n.hom =
      (offMap (oneTuple x) _ hp).hom ≫ M'.off.hom) :
    ξ.toFun g (dualTangent d hd :) = deformationValue η n := by
  have hpush : IsPushBy (g := (dualπ (Hecke.heckePt w.point.obj).algebra).hom) (M := M')
      (M' := Hecke.modification w.point.obj) n := ⟨hp, hn⟩
  obtain ⟨φ, hφ, hφn⟩ := exists_sliceOf_hom hpush
  obtain ⟨hM, hl⟩ := exists_latticePoint_eq σ i U (z := w.point) (dualι _) hc
  let t : (typedSlice σ i U).obj := ⟨Hecke.sliceOf M', hM⟩
  let p : t ⟶ w.point := ⟨φ⟩
  have hpφ : (typedSlice σ i U).p.map p = dualπ (Hecke.heckePt w.point.obj).algebra := hφ
  have hz (a c : DualNumber (Hecke.heckePt w.point.obj).algebra) (ha : a.fst = 0)
      (hc : c.fst = 0) : a * c = 0 := TrivSqZeroExt.ext (by simp [ha]) (by simp [ha, hc])
  obtain ⟨E, hE, sq, hsq, f, hf⟩ := Presentation.exists_root_of_thickening
    (L := L.pullback (typedSource σ i U)) w p (hpφ ▸ TrivSqZeroExt.fst_surjective) (hpφ ▸ hz)
  let y : (typedRoots σ i U L).obj := ⟨t, E, hE, sq, hsq⟩
  have hyf : (typedRoots σ i U L).p.map f = dualπ _ := (congrArg _ hf).trans hpφ
  let j : (typedKind σ i U L).obj w ⟶ (typedKind σ i U L).obj y := ⟨dualι _,
    (congrArg (testHom (dualι _) ≫ ·) (prod.lift_snd _ _)).trans
      (hl.symm.trans (prod.lift_snd _ _).symm)⟩
  let D : tangentVectors ((typedRoots σ i U L).p.map f).hom :=
    dualTangent (𝟙 _) ((Category.id_comp _).trans hyf.symm)
  have hm (l : testScheme (dual (Hecke.heckePt w.point.obj).algebra) ⟶ openPart U) :
      testHom d ≫ 𝟙 _ = (prod.lift (testHom (CommAlgCat.ofHom M'.map)) l ≫
        prod.map (𝟙 _) (openPartι U)) ≫ prod.fst := by
    rw [hM', Category.assoc, prod.map_fst, ← Category.assoc, prod.lift_fst]
    rfl
  let m : universalPoint b.algebra ⟶ (typedBase σ i U L).obj y := ⟨d, hm _⟩
  have hg : g = m ≫ (typedBase σ i U L).map f :=
    CategoryOfElements.ext _ _ _ (hd.symm.trans (congrArg (d ≫ ·) hyf.symm))
  have hnf : ((typedResult σ i U L).map f).point = bunHom (dualπ _) n :=
    (congrArg (typedSource σ i U).map hf).trans (BunPoint.Hom.ext hφ hφn)
  have h₁ : ξ.toFun g (dualTangent d hd :) = (ξ.pullback (typedBase σ i U L)).toFun f D :=
    (ξ.toFun_congr hg (LinearMap.ext fun a => rfl)).trans
      (ξ.map_comp m ((typedBase σ i U L).map f) (Covector.pushTangent (typedBase σ i U L) f D))
  have h₂ : (ν.pullback (typedResult σ i U L)).toFun f D = deformationValue η n :=
    (hη ((typedResult σ i U L).map f) (Covector.pushTangent (typedResult σ i U L) f D)).symm.trans
      (η.toFun_congr hnf (LinearMap.ext fun a => rfl))
  exact h₁.trans ((h f j D (CategoryOfElements.ext _ _ _ ((congrArg (dualι _ ≫ ·) hyf).trans
    dualι_dualπ)) fun a => TrivSqZeroExt.snd_inl _ a).symm.trans h₂)

end SatakeTheory.HeckeSlices

end
