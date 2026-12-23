import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FamilyLoops
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PointMaps

/-!
# The classes of the bundles on the discs of chains

A chain on a curve whose first bundle has a section over the disc at a rational point gives frames
off the point of all bundles on its discs, and so classes of these bundles in the affine
Grassmannian.  Maps of chains keep the classes.  When a part of the chain changes a bundle by a
point of the affine Grassmannian, its last bundle has the class of the loop of the point.

## Main results

* `SatakeTheory.MainEquivalence.loopClass_curveOuter_eq`: maps keep the classes.
* `SatakeTheory.MainEquivalence.exists_loopClass_eq`: the last bundle of a change by a point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke InfinityCat
open DerivedGeometry.ClassicalPrestack (fiberProductFst)
open LanglandsTheory.LoopFamilies (nodeAt lift_transport nodeAt_endNodes)
open LanglandsStatement.FactorisationOperation (heckeInputs inputsBelow labelMap)
open LanglandsStatement.HeckeActionOperad SatakeTheory.HeckeKernel SatakeTheory.Tori
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.OneLabel SatakeTheory.OpenWindow
open SatakeTheory.PointFibre (ratPoint)
open SatakeTheory.LocalHecke (localFibre)

namespace SatakeTheory.MainEquivalence

section Class

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)

/-- **Classes of bundles are kept by maps over maps of operations.** -/
theorem map_loopClass_eq {P Q : OuterChain H x} {f : P.chain ⟶ Q.chain}
    (hf : OuterChain.IsOuterHom P Q f) {ρ ρ' : FactorisationOperation.{u + 1}} {g : ρ ⟶ ρ'}
    (e : P.chain.operation = ρ) (e' : Q.chain.operation = ρ')
    (ho : ChainPoint.Hom.operation f = eqToHom e ≫ g ≫ eqToHom e'.symm)
    {h : P.chain.algebra = Q.chain.algebra} (hm : ChainPoint.Hom.map f = eqToHom h)
    {c : ChainNode ρ} {c' : ChainNode ρ'} (hc : (aroundAll c' ∅).lift g = aroundAll c ∅)
    {R : CommAlgCat.{u} k} (hP : P.chain.algebra = R) (hQ : Q.chain.algebra = R) (hn hn') :
    (torsorGrassmannian (hopfGroup k H)).map (eqToHom hP)
        (P.loopClass ht (nodeAt e.symm c) hn) =
      (torsorGrassmannian (hopfGroup k H)).map (eqToHom hQ)
        (Q.loopClass ht (nodeAt e'.symm c') hn') := by
  have h₁ := OuterChain.map_loopClass ht hf (hn := hn) (hm := hn')
    (lift_transport e.symm e'.symm ho hc).ge
  rw [← h₁, hm, ← CategoryTheory.Functor.map_comp_apply, eqToHom_trans]

end Class

section Curve

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {ρ ρ' : ModuleOperation.{u + 1}}
  {b : (squareRootGerbe L).obj} {x : testScheme (CommAlgCat.of k k) ⟶ X}
  (σ : DiscSection x ((squareRootGerbeProj L).obj b))
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)
  {a : (rootedCurveFibre L ρ).obj} {a' : (rootedCurveFibre L ρ').obj}
  {q : b ⟶ (rootFunctor L (GlobalCut.start ρ)).obj a}
  {q' : b ⟶ (rootFunctor L (GlobalCut.start ρ')).obj a'}
  {B B' : RootedColourChain.{u, u + 1} k H X} {y : RootedCrossChain χ a.1 B}
  {y' : RootedCrossChain χ a'.1 B'} {l : Fin ρ.tgt.size} {l' : Fin ρ'.tgt.size}
  {hl : ActsAt ρ l} {hl' : ActsAt ρ' l'}
  {h : (FactorisationOperation.colour B.point.chain.operation).isHecke = true}
  {h' : (FactorisationOperation.colour B'.point.chain.operation).isHecke = true}
  {hx : ∀ i, B.point.chain.points i = constPoint x B.point.chain.algebra}
  {hx' : ∀ i, B'.point.chain.points i = constPoint x B'.point.chain.algebra}
  {f : a.1 ⟶ a'.1}

omit [Algebra.FinitePresentation k H] in
/-- Maps of chains give maps of the discs, with frames. -/
theorem isOuterHom_of_precomp
    [Subsingleton (FactorisationOperation.Label B.point.chain.operation)] (hf : StartsTo f q q')
    {ψ : B ⟶ B'} (hs : y'.precomp f hχ = y.postcomp hχ ψ) :
    OuterChain.IsOuterHom (curveOuter σ q y hl h hx) (curveOuter σ q' y' hl' h' hx')
      (RootedChainPoint.Hom.chain ψ.point) :=
  isOuterHom_curveOuter σ hf (congrArg (fun x => x.chain) hs) (topNode_le_lift _ _ _)

/-- **Maps of chains keep the classes of the bundles on their discs.** -/
theorem loopClass_curveOuter_eq
    [Subsingleton (FactorisationOperation.Label B.point.chain.operation)] (hf : StartsTo f q q')
    {ψ : B ⟶ B'} (hs : y'.precomp f hχ = y.postcomp hχ ψ) {τ τ' : FactorisationOperation.{u + 1}}
    {g : τ ⟶ τ'} (hψ : IsMapOver (RootedChainPoint.toBase k H X) g ψ.point)
    {c : ChainNode τ} {c' : ChainNode τ'} (hc : (aroundAll c' ∅).lift g = aroundAll c ∅)
    {R : CommAlgCat.{u} k} (hP : B.point.chain.algebra = R) (hQ : B'.point.chain.algebra = R)
    (e : B.point.chain.operation = τ) (e' : B'.point.chain.operation = τ') (hn hn') :
    (torsorGrassmannian (hopfGroup k H)).map (eqToHom hP)
        ((curveOuter σ q y hl h hx).loopClass ht (nodeAt e.symm c) hn) =
      (torsorGrassmannian (hopfGroup k H)).map (eqToHom hQ)
        ((curveOuter σ q' y' hl' h' hx').loopClass ht (nodeAt e'.symm c') hn') := by
  obtain ⟨_, _, h₁, h₂⟩ := hψ
  exact map_loopClass_eq ht (isOuterHom_of_precomp σ hf hs) e e' (congrArg Prod.fst h₂) (h := h₁)
    (congrArg Prod.snd h₂) hc hP hQ hn hn'

end Curve

section Point

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)

/-- **The class of the last bundle of a chain** that maps to a point of the affine Grassmannian. -/
theorem loopClass_eq_canonicalLoops {P : OuterChain H x} (a : (canonicalFibre hH 𝒜 F x).obj)
    {f : P.chain ⟶ a.1.obj.obj.obj.point.chain}
    (hf : OuterChain.IsOuterHom P (OuterChain.ofPoint a.1.obj.obj.obj a.1.obj.property) f)
    {ρ σ : FactorisationOperation.{u + 1}} [Subsingleton (FactorisationOperation.Label ρ)]
    {g : ρ ⟶ σ} (hg : inputsBelow g = heckeInputs ρ) (e : P.chain.operation = ρ)
    (e' : a.1.obj.obj.obj.point.chain.operation = σ)
    (ho : ChainPoint.Hom.operation f = eqToHom e ≫ g ≫ eqToHom e'.symm)
    {h : P.chain.algebra = a.1.obj.obj.obj.point.chain.algebra}
    (hm : ChainPoint.Hom.map f = eqToHom h) (hρ : (FactorisationOperation.colour ρ).isHecke = true)
    {R : CommAlgCat.{u} k} (hP : P.chain.algebra = R)
    (hQ : FramedChain.base ((canonicalLoops hH 𝒜 F ht).obj a) = R) (hn) :
    (torsorGrassmannian (hopfGroup k H)).map (eqToHom hP)
        (P.loopClass ht (nodeAt e.symm (ChainPoint.endNode hρ)) hn) =
      (torsorGrassmannian (hopfGroup k H)).map (eqToHom hQ) (loopTorsorClass k H _
        (FramedChain.loop ((canonicalLoops hH 𝒜 F ht).obj a) 0)) := by
  let A := a.1.obj.obj.obj
  let Q := OuterChain.ofPoint A a.1.obj.property
  have hσ : (FactorisationOperation.colour σ).isHecke = true :=
    LoopFamilies.isHecke_of_eq e'.symm A.isHecke
  have hc : (aroundAll (ChainPoint.endNode hσ) ∅).lift g = aroundAll (ChainPoint.endNode hρ) ∅ :=
    lift_endNode hg (fun j => ⟨0, Subsingleton.elim _ j⟩) hσ
  have hn' := hn.map f (lift_transport e.symm e'.symm ho hc).ge
  have key {n n' : ChainNode Q.chain.operation} (E : n = n') (h₁ h₂) :
      Q.loopClass ht n h₁ = Q.loopClass ht n' h₂ := by
    subst E
    rfl
  have h₁ := map_loopClass_eq ht hf e e' ho hm hc hP hQ hn hn'
  have E := (nodeAt_endNodes e'.symm hσ A.isHecke).2
  refine h₁.trans (congrArg _ ((key E hn' (E ▸ hn')).trans ?_))
  exact (OuterChain.loopClass_ofPoint ht a.1.obj.property (E ▸ hn')).trans
    (exists_loopTorsorClass_eq_chartedClass hH 𝒜 F ht a.1).choose_spec.symm

end Point

section Part

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  {x : ULift.{u} (Fin (mapOperation (colourAction.{u + 1} 0 e)).tgt.size) →
    (testScheme (CommAlgCat.of k k) ⟶ X)}
  {b : (squareRootGerbe L).obj} (σ : DiscSection (x ⟨e 0⟩) ((squareRootGerbeProj L).obj b))
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X)))}
  {Z : ClassicalPrestack k}
  {p : Z.toBasedCategory ⥤ᵇ
    ((canonicalFibre hH 𝒜 F (x ⟨e 0⟩)).prod (sliceBase b)).toBasedCategory}
  {ρ : ModuleOperation.{u + 1}}
  {W : Z.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory} {κ : ColourOperation.{u + 1}}
  {K : Z.toBasedCategory ⥤ᵇ
    (localFibre hL (ColourOperation.toFactorisation.obj κ)).toBasedCategory}
  {w : DiscMaps χ hχ (chainFamily W) (K.toFunctor ⋙ overColour hL κ)}
  {t : ModuleOperation.toOperation.obj ρ ⟶ κ.whole}
  (hw : ∀ z, IsMapOver (HeckeChain.toBase χ hχ) t (w.app z))
  {o : ρ ⟶ mapOperation (colourAction.{u + 1} 0 e)} {g : κ ⟶ actingColour.{u} s}
  (ht : t ≫ (KeptOperation.toWhole algebraEmbedding).map g =
    ModuleOperation.toOperation.map o ≫ toActing.{u} e)
  (i : W.comp (rootedCurveTransport L o) ⟶ modifiedChains hH 𝒜 F hG σ hL p)
  {q : ∀ z, b ⟶ (rootFunctor L (GlobalCut.start ρ)).obj (W.obj z)}
  (hq : ∀ z, StartsTo (toTransport L o (W.obj z) ≫ (i.app z).1) (q z)
    ((modifiedChain hH 𝒜 F hG σ hL).obj (p.obj z)).2)
  (hκ : HasOneLabel (ColourOperation.toFactorisation.obj κ)) {l : Fin ρ.tgt.size}
  (hl : ActsAt ρ l)
  (hg : inputsBelow (ColourOperation.toFactorisation.map g) = heckeInputs _)
  {r : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨e 0⟩)))}
  (hr : IsUniformizerAt (ratPoint (x ⟨e 0⟩)) r)

include hw ht hq hg in
/-- **The last bundle of a chain** with a part that changes a bundle by a point has the class of the
loop of the point. -/
theorem exists_loopClass_eq :
    ∃ hx : ∀ z i, (K.obj z).1.chain.points i = constPoint (x ⟨e 0⟩) (K.obj z).1.chain.algebra,
      ∀ z hn, (torsorGrassmannian (hopfGroup k H)).map (eqToHom (K.w_obj z))
          ((curveOuter σ (q z) (familyDisc w z) hl
            (LoopFamilies.isHecke_of_eq (K.obj z).2 hκ.isHecke) (hx z)).loopClass hr
              (nodeAt (K.obj z).2.symm (ChainPoint.endNode hκ.isHecke)) hn) =
        (torsorGrassmannian (hopfGroup k H)).map
          (eqToHom (((p.comp (fiberProductFst _ _)).comp (canonicalLoops hH 𝒜 F hr)).w_obj z))
          (loopTorsorClass k H _
            (FramedChain.loop ((canonicalLoops hH 𝒜 F hr).obj (p.obj z).fst) 0)) := by
  obtain ⟨ν, hν, hx, ho⟩ := exists_pointMaps hH 𝒜 F hG σ hw ht i hq hκ hl
  refine ⟨hx, fun z hn => ?_⟩
  have := hκ.subsingleton
  obtain ⟨_, h₂, h₃, h₄⟩ := hν z
  exact loopClass_eq_canonicalLoops hH 𝒜 F hr (p.obj z).fst (ho z) hg (K.obj z).2 h₂
    (congrArg Prod.fst h₄) (h := h₃) (congrArg Prod.snd h₄) hκ.isHecke _ _ hn

end Part

end SatakeTheory.MainEquivalence
