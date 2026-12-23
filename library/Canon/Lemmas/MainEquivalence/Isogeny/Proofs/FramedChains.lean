import Canon.Lemmas.MainEquivalence.Isogeny.GrassmannianMap
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.OuterLifts
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.LiftedPoints
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.FirstGrassmannian

/-!
# Chains with a frame along an isogeny

An isogeny of groups maps the chains of modifications with a frame over an operation without order
to those of the second group.  This is compatible with parts of chains, so the parts of a chain that
lifts to the first group do so.

## Main definitions and results

* `MainEquivalence.firstChainsMap`: chains with a frame along an isogeny.
* `MainEquivalence.exists_firstChainsMap_iso`: parts.
* `MainEquivalence.mem_pointsOff_of_firstTransport`: parts of chains that lift.
-/

universe u

open DerivedGeometry.ClassicalPrestack (elementsPrestack)
open CategoryTheory AlgebraicGeometry HopfAlgebra SSet DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  SatakeTheory SatakeTheory.LocalHecke LanglandsStatement.FactorisationOperation
  LanglandsStatement.ChainPoint

noncomputable section

namespace MainEquivalence

section Squares

variable {k : Type u} [Field k] {E P E' P' : ClassicalPrestack k}
  {Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory} {Ψ : E'.toBasedCategory ⥤ᵇ P'.toBasedCategory}
  {T : E.toBasedCategory ⥤ᵇ E'.toBasedCategory} {T' : P.toBasedCategory ⥤ᵇ P'.toBasedCategory}

/-- Images of points that lift do so. -/
theorem mem_pointsOff_of_obj (h : ∀ b, Nonempty (Ψ.obj (T.obj b) ≅ T'.obj (Φ.obj b))) {a : P.obj}
    (ha : T'.obj a ∈ pointsOff Ψ) : a ∈ pointsOff Φ := fun b hb =>
  ⟨fun m => (ha (T.obj b) ((T.w_obj b).symm ▸ hb)).false (T'.map m ≫ (h b).some.inv)⟩

/-- Points lift when their images along a full morphism do, if lifts of images come from points. -/
theorem obj_mem_pointsOff (h : ∀ b, Nonempty (Ψ.obj (T.obj b) ≅ T'.obj (Φ.obj b)))
    (hT' : ∀ a b, Function.Surjective (T'.map : (a ⟶ b) → _))
    (hT : ∀ a c, (T'.obj a ⟶ Ψ.obj c) → ∃ (b : E.obj) (ψ : T.obj b ⟶ c),
      E'.p.IsHomLift (𝟙 (E'.p.obj c)) ψ) {a : P.obj} (ha : a ∈ pointsOff Φ) :
    T'.obj a ∈ pointsOff Ψ := fun c hc => ⟨fun m => by
  obtain ⟨b, ψ, hψ⟩ := hT a c m
  have := BunPicard.isIso_of_isHomLift_id E' ψ (R := E'.p.obj c)
  obtain ⟨g, -⟩ := hT' a _ (m ≫ Ψ.map (inv ψ) ≫ (h b).some.hom)
  have e := IsHomLift.domain_eq E'.p (𝟙 (E'.p.obj c)) ψ
  exact (ha b (e.symm.trans (T.w_obj b) ▸ hc)).false g⟩

/-- Loci contain the ends of maps of points with elements. -/
theorem mem_locus_of_elementsTransport {X : Over (Spec (CommRingCat.of k))} {ι : Type}
    {x : PointLabels X P ι} {R C : Setoid ι} {T : E.toBasedCategory ⥤ᵇ P.toBasedCategory}
    {T' : E'.toBasedCategory ⥤ᵇ P.toBasedCategory} {G : E.obj ⥤ Type u} {G' : E'.obj ⥤ Type u}
    {K : P.obj ⥤ Type u} {θ : G ⟶ T.toFunctor ⋙ K} {θ' : G' ⟶ T'.toFunctor ⋙ K}
    {a : (elementsPrestack E G).obj} {b : (elementsPrestack E' G').obj}
    (m : (elementsTransport T θ).obj a ⟶ (elementsTransport T' θ').obj b)
    (h : T.obj a.1 ∈ x.locus R C) : T'.obj b.1 ∈ x.locus R C :=
  PointLabels.locus_of_hom m.1 h

end Squares

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

namespace InducedBundles

variable {A B : ChainPoint.{u, u + 1} X (hopfGroup k H₁)}

/-- The image of a frame. -/
def firstFrame (T : InducedBundles φ A) {hA : (colour A.operation).isHecke = true}
    (s : FirstFrame A hA) : FirstFrame T.chain hA :=
  ⟨s.1 ≫ (T.along _).hom, (Category.assoc _ _ _).trans
    ((congrArg (s.1 ≫ ·) (TorsorMapAlong.hom_proj _)).trans s.2)⟩

/-- Images of frames of parts. -/
theorem pushFirstFrame_firstFrame (T : InducedBundles φ A) (S : InducedBundles φ B)
    (f : ChainPoint.Hom A B) (hA : IsParallel A.operation)
    (hB : (colour B.operation).isHecke = true) (s : FirstFrame A hA.isHecke) :
    pushFirstFrame (map T S f) hA hB (T.firstFrame s) =
      S.firstFrame (pushFirstFrame f hA hB s) := by
  have h := start_le_lift hA.isHecke hB hA.not_precedes f.operation
  have e : (pushTorsor f h).hom ≫ (T.along _).hom =
      (S.along _).hom ≫ (pushTorsor (map T S f) h).hom :=
    ((CommSq.mk (along_mapTorsor T S f _).symm).horiz_comp ⟨T.restrict_along h⟩).w
  refine pullSection_eq_iff.2 ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e.symm).trans ?_))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullSection_hom _ s)).trans
    (Category.assoc _ _ _))

end InducedBundles

variable [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
  (hφ : DetTransfer.{u, u + 1} φ)
  (hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X)))
  (hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X)))
  {ρ σ : FactorisationOperation.{u + 1}} (hρ : IsParallel ρ) (hσ : IsParallel σ)

/-- The images of frames of chains. -/
def firstFramesAlong : firstFrames hL₁ hρ ⟶
    (localFibreMap hφ hL₁ hL₂ ρ).toFunctor ⋙ firstFrames hL₂ hρ where
  app a := ↾(induced φ a.1.chain).firstFrame
  naturality a b f := ConcreteCategory.hom_ext _ _ fun s =>
    (InducedBundles.pushFirstFrame_firstFrame _ _ (RootedChainPoint.Hom.chain f.1)
      (isParallel_of_fibre hL₁ hρ a) (isParallel_of_fibre hL₁ hρ b).isHecke s).symm

/-- **Chains with a frame along an isogeny.** -/
abbrev firstChainsMap :
    (firstChains hL₁ hρ).toBasedCategory ⥤ᵇ (firstChains hL₂ hρ).toBasedCategory :=
  elementsTransport (localFibreMap hφ hL₁ hL₂ ρ) (firstFramesAlong hφ hL₁ hL₂ hρ)

/-- **Parts of chains with a frame** and the map along an isogeny. -/
theorem exists_firstChainsMap_iso (o : ρ ⟶ σ) (b : (firstChains hL₁ hρ).obj) :
    ∃ i : (firstChainsMap hφ hL₁ hL₂ hσ).obj ((firstTransport hL₁ hρ hσ o).obj b) ≅
        (firstTransport hL₂ hρ hσ o).obj ((firstChainsMap hφ hL₁ hL₂ hρ).obj b),
      ∃ e, (firstChains hL₂ hσ).p.map i.hom = eqToHom e := by
  obtain ⟨b, s⟩ := b
  have hlift₁ := exists_isHomLift_of_leftFibrations hL₁
  have hlift₂ := exists_isHomLift_of_leftFibrations hL₂
  have hfac₂ := fun {a b c} => existsUnique_factor_of_leftFibrations hL₂ (a := a) (b := b) (c := c)
  let i := fibreTransportApp (rootedFunctor hφ X) (𝟭 _) rfl hlift₁ hlift₂ hfac₂ o b
  have hi := fibreTransportApp_spec (rootedFunctor hφ X) (𝟭 _) rfl hlift₁ hlift₂ hfac₂ o b
  let t := transportHom (RootedChainPoint.toBase k H₁ X) hlift₁ o b
  have ha := isParallel_of_fibre hL₁ hρ b
  have hb := isParallel_of_fibre hL₁ hσ ((localTransport hL₁ o).obj b)
  have hc := isParallel_of_fibre hL₂ hσ ((localTransport hL₂ o).obj
    ((localFibreMap hφ hL₁ hL₂ ρ).obj b))
  let T := induced φ b.1.chain
  let S := induced φ ((localTransport hL₁ o).obj b).1.chain
  refine ⟨CategoryOfElements.isoMk _ _ i ((congrArg (pushFirstFrame (RootedChainPoint.Hom.chain
    i.hom.1) hb hc.isHecke) (InducedBundles.pushFirstFrame_firstFrame T S
      (RootedChainPoint.Hom.chain t) ha hb.isHecke s).symm).trans ?_), _,
    (congrArg Prod.snd hi.1).trans (eqToHom_fst_snd _).2⟩
  refine (pushFirstFrame_pushFirstFrame (A := T.chain) (B := S.chain)
    (InducedBundles.map T S (RootedChainPoint.Hom.chain t)) _ ha hb hc.isHecke _).trans ?_
  exact congrFun (pushFirstFrame_congr (congrArg RootedChainPoint.Hom.chain hi.2) ha hc.isHecke) _

/-- **Parts of chains that lift** do so. -/
theorem mem_pointsOff_of_firstTransport {o : ρ ⟶ σ} {a : (firstChains hL₂ hρ).obj}
    (ha : (firstTransport hL₂ hρ hσ o).obj a ∈ pointsOff (firstChainsMap hφ hL₁ hL₂ hσ)) :
    a ∈ pointsOff (firstChainsMap hφ hL₁ hL₂ hρ) :=
  mem_pointsOff_of_obj (fun b => (exists_firstChainsMap_iso hφ hL₁ hL₂ hρ hσ o b).nonempty) ha

/-- The labelled points of a chain are those of its image. -/
theorem localFibreMap_mem_locus {R C : Setoid (Label σ)} {c : (localFibre hL₁ σ).obj}
    (hc : (localFibreMap hφ hL₁ hL₂ σ).obj c ∈ (labelledPoints hL₂ σ).locus R C) :
    c ∈ (labelledPoints hL₁ σ).locus R C :=
  hc

end MainEquivalence

end
