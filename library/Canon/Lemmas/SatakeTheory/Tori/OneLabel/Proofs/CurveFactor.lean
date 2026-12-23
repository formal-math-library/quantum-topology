import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ReachedUnits
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.CurvePoints
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.CurvePosition
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.PointChains
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ShiftStack

/-!
# The factor by which a colour of a torus acts

A Hecke colour with one label acts on untwisted crystals by a sheaf on the discs of the chains on
the curve.  Let the chains shift the degrees of the bundles by the negative of a cocharacter, and
let the sheaf be invertible there.  Then these discs are in one position, and the sheaf comes from
the curve: it is the pullback of one on the de Rham prestack of the curve.

## Main results

* `SatakeTheory.Tori.reachesPoints_discOperation`: discs in the position, through every point.
* `SatakeTheory.Tori.exists_curveFactor`: the sheaf on the curve.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral SSet InfinityCat
open LanglandsStatement.FactorisationOperation (Label)
open LanglandsStatement.HeckeActionOperad SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open DerivedGeometry.Prestack (pullbackClass SheafClasses sheafClass)
open DerivedGeometry.ClassicalPrestack (deRham deRhamMap restrictPoints restrictPointsι
  restrictPointsLift dmodPullback elementsProj)

namespace SatakeTheory

/-- Pullback of classes along an equivalence of crystals is bijective. -/
theorem bijective_pullbackClass_deRhamMap {k : Type u} [Field k] [CharZero k]
    {X Z : ClassicalPrestack k} {G : Z.toBasedCategory ⥤ᵇ X.toBasedCategory}
    (hG : InfinityCat.IsEquivalence (dmodPullback G)) :
    Function.Bijective (pullbackClass (deRhamMap G)) := by
  have := InfinityCat.isEquivalence_hoFunctor_map hG
  let F := (SSet.hoFunctor.map (dmodPullback G)).toFunctor
  refine ⟨fun c d h => ?_, fun c => ?_⟩
  · obtain ⟨x, rfl⟩ := Prestack.exists_sheafClass_eq c
    obtain ⟨y, rfl⟩ := Prestack.exists_sheafClass_eq d
    rw [Prestack.pullbackClass_sheafClass, Prestack.pullbackClass_sheafClass] at h
    exact Prestack.sheafClass_eq_iff.2 ⟨F.preimageIso (Prestack.sheafClass_eq_iff.1 h).some⟩
  · obtain ⟨x, rfl⟩ := Prestack.exists_sheafClass_eq c
    exact ⟨sheafClass (F.objPreimage (SSet.hoObj x)).as.as,
      (Prestack.pullbackClass_sheafClass _ _).trans
        (Prestack.sheafClass_eq_iff.2 ⟨F.objObjPreimageIso (SSet.hoObj x)⟩)⟩

/-- Smooth algebras over reduced ones are reduced. -/
theorem isReduced_of_smoothHom {k : Type u} [CommRing k] {R S : CommAlgCat.{u} k} {g : R ⟶ S}
    (hg : g.hom.toRingHom.Smooth) (hR : IsReduced R) : IsReduced S := by
  let : Algebra R S := g.hom.toRingHom.toAlgebra
  have : Algebra.Smooth R S := RingHom.smooth_algebraMap.1 hg
  exact isReduced_of_smooth R S

namespace Tori

/-- The chains on the curve for the action of a colour at the only label of the module. -/
abbrev aloneChains (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] : ClassicalPrestack k :=
  curveFibre X (hopfGroup k H) (mapOperation (colourAction.{u + 1} 0 (id : Fin 1 → Fin 1)))

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Coalgebra.IsCocomm k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (t : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L)
  {r : ℕ} (f : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {l : Fin r → ℤ}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {μ : Λ →+ ℤ} (hT : Function.Injective P.torus)
  (hn : ∀ i, P.cocharacterHom μ (coordinate f i (.single 1 1)) = AddMonoidAlgebra.single (-l i) 1)

include hT hn in
/-- **Smooth locally there is a chain through every point of the curve** that shifts the degrees and
whose disc is in the position and has a section. -/
theorem exists_framed_chain {A : CommAlgCat.{u} k} (hA : IsReduced A) (x : testScheme A ⟶ X)
    (p : PrimeSpectrum A) :
    ∃ (a : (aloneChains k H X).obj) (g : A ⟶ ((curveDisc hL hG id t).obj a).1.algebra),
      (IsAtPosition hH rfl P μ ((curveDisc hL hG id t).obj a) ∧ ShiftsDegrees H f X _ l a) ∧
      Nonempty (StartFrame ((curveDisc hL hG id t).obj a).1) ∧
      ((curveDisc hL hG id t).obj a).1.points 0 = testHom g ≫ x ∧
        g.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap g.hom.toRingHom) := by
  obtain ⟨a, g, hg, ⟨d, h₀, h₁⟩, hs, q, rfl⟩ := exists_chain_of_points t f l id (fun _ => x) p
  obtain ⟨b, m, hb, hm, q, rfl⟩ :=
    exists_isAtPosition_curveDisc hH hL hG t f hT hn (isReduced_of_smoothHom hs hA) h₀ h₁ q
  obtain ⟨c, n, hc, hn', q, rfl⟩ := holdsSmoothLocally_comap
    (fun m h => h.map ((discFrames k H X discOperation).map m))
    (exists_startFrame (X := X) (isConnectedHecke_of_eq (ρ := discOperation.{u}) rfl))
      (curveDisc hL hG id t) b q
  let T := (tupleFunctor X (hopfGroup k H) (mapOperation (colourAction.{u + 1} 0 id))).comp
    (pointsStackMap X fun i : ULift.{u} (Fin 1) => ULift.up (id i.down))
  let κ : T.obj a ⟶ ((curveDisc hL hG id t).comp (labelPoint k H X discOperation)).obj c :=
    T.map (m ≫ n) ≫ (curveLabelPoint hL hG id t).app c
  obtain ⟨e, he⟩ := exists_map_crossDisc hG ((trivialRoots t _).obj c)
  have hκ : κ.1 = (GlobalChain.Hom.map m.1 ≫ GlobalChain.Hom.map n.1) ≫ eqToHom e :=
    congrArg (fun x => GlobalChain.Hom.map (m ≫ n).1 ≫ x) he
  have key : ∀ {R S : CommAlgCat.{u} k} (e : R = S), (eqToHom e).hom.toRingHom.Smooth ∧
      Function.Surjective (PrimeSpectrum.comap (eqToHom e).hom.toRingHom) := by
    rintro R _ rfl
    exact ⟨RingHom.Smooth.id _, fun q => ⟨q, rfl⟩⟩
  refine ⟨c, g ≫ κ.1, ⟨hb.map ((curveDisc hL hG id t).map n), d,
    h₀.of_hom ((cutFunctor _).map (m ≫ n)), h₁.of_hom ((cutFunctor _).map (m ≫ n))⟩, hc, ?_, ?_, ?_⟩
  · refine (congrFun κ.2 ⟨0⟩).symm.trans ((congrArg (testHom κ.1 ≫ ·) (hg (0 : Fin 1))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ x) (PuncturedDiscData.testHom_comp _ _).symm)
  · rw [hκ]
    exact hs.comp ((hm.comp hn').comp (key e).1)
  · rw [hκ]
    obtain ⟨q', rfl⟩ := (key e).2 q
    exact ⟨q', rfl⟩

include hL hG t f hT hn in
/-- **Smooth locally every point of the curve is that of a disc in the position with a section.** -/
theorem reachesPoints_discOperation :
    ReachesPoints (X := X) hH (ρ := discOperation.{u}) rfl P μ := fun A x hA p => by
  obtain ⟨a, g, ⟨hb, -⟩, ⟨s⟩, hg⟩ := exists_framed_chain hH hL hG t f hT hn hA x p
  exact ⟨⟨(curveDisc hL hG id t).obj a, hb⟩, s, g, hg⟩

section Factor

variable {v₀ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (Limits.pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)

/-- The class of a colour at the chains on discs with the unit roots. -/
abbrev discClass : SheafClasses (deRham (OneLabel.chainsOver k H X discOperation.{u})) :=
  pullbackClass (deRhamMap (unitRoots hH discOperation hL)) (sheafClass (discSheaf hL hv₀))

variable
  (hχt : ∀ {A : GlobalChain.{u, u + 1} X (hopfGroup k H)}
    {B : ColourChain.{u, u + 1} X (hopfGroup k H)} (f : CrossChain A B)
    (D : RootSet B.chain.operation) (a : f.LineRatio L D.before D.after rfl rfl),
      runScalar B.chain D (χ f D a) = f.map.hom (lineScalar t f a))
  (hu : ∀ {V : ClassicalPrestack k} (F : V.toBasedCategory ⥤ᵇ (aloneChains k H X).toBasedCategory),
    (∀ (v : V.obj) (d d' : Fin r → ℤ), Nontrivial (V.p.obj v) →
      HasDegrees (coordinate f) d ((cutFunctor (GlobalCut.start _)).obj (F.obj v)) →
      HasDegrees (coordinate f) d' ((cutFunctor (finish _)).obj (F.obj v)) → d' = d + l) →
    IsUnit (pullbackClass (deRhamMap (F.comp ((trivialRoots t _).comp
      ((chainColour hG id).comp (discChain hL hG 1))))) (sheafClass (discSheaf hL hv₀))))

include hT hn hχt hu

/-- **The class of the colour is a unit at the chains in the position.** -/
theorem isUnit_discClass : IsUnit (pullbackClass (deRhamMap (restrictPointsι
    (OneLabel.chainsOver k H X discOperation.{u}) (IsAtPosition hH rfl P μ) fun m h => h.map m))
      (discClass hH hL hv₀)) := by
  let Q : ObjectProperty (aloneChains k H X).obj := fun a =>
    IsAtPosition hH rfl P μ ((curveDisc hL hG id t).obj a) ∧ ShiftsDegrees H f X _ l a
  have hQ : ∀ {a b}, (a ⟶ b) → Q a → Q b := fun m h =>
    ⟨h.1.map ((curveDisc hL hG id t).map m), h.2.of_hom f m⟩
  let F := restrictPointsι (aloneChains k H X) Q hQ
  let G : (restrictPoints (aloneChains k H X) Q hQ).toBasedCategory ⥤ᵇ
      (positionDiscs (X := X) hH (ρ := discOperation.{u}) rfl P μ).toBasedCategory :=
    restrictPointsLift (F.comp (curveDisc hL hG id t)) fun z => z.property.1
  refine isUnit_of_reached G (fun x hx p => ?_) ?_
  · have := isCommMonObj_hopfGroup f
    obtain ⟨y₀, m₀, ⟨s₀⟩, hm₀, q, rfl⟩ :=
      exists_startFrame (X := X) (isConnectedHecke_of_eq (ρ := discOperation.{u}) rfl) x.obj p
    obtain ⟨a, g, ha, ⟨s⟩, hp, hg, q, rfl⟩ := exists_framed_chain hH hL hG t f hT hn
      (isReduced_of_smoothHom hm₀ hx) (y₀.1.points 0) q
    obtain ⟨m, ⟨hm, -⟩, -⟩ := existsUnique_positionMap (hH := hH) (μ := μ)
      (b := ⟨y₀, x.property.map m₀⟩) (b' := G.obj ⟨a, ha⟩) s₀ s g hp
    let n : x ⟶ ⟨y₀, x.property.map m₀⟩ := ObjectProperty.homMk m₀
    have e : (positionDiscs (X := X) hH (ρ := discOperation.{u}) rfl P μ).p.map (n ≫ m) =
        (OneLabel.chainsOver k H X _).p.map m₀ ≫ g :=
      (Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·) hm)
    refine ⟨G.obj ⟨a, ha⟩, n ≫ m, ⟨⟨a, ha⟩, ⟨𝟙 _⟩⟩, ?_, ?_⟩
    · rw [e]
      exact hm₀.comp hg
    · rw [e]
      exact ⟨q, rfl⟩
  · rw [← pullbackClass_deRhamMap_comp]
    have h := hu F fun v d d' hv h₀ h₁ => by
      obtain ⟨d₀, h₀', h₁'⟩ := v.property.2
      exact (h₁.eq hv h₁').trans (congrArg (· + l) (h₀'.eq hv h₀))
    rw [pullbackClass_comp_discChain hH hL hG t hχt F] at h
    exact h

/-- **The class of the colour at the chains in the position comes from the curve.** -/
theorem exists_pointClass : ∃ τ : SheafClasses (tuplesDeRham X (ULift.{u} (Fin 1))), IsUnit τ ∧
    pullbackClass (deRhamMap (restrictPointsι (OneLabel.chainsOver k H X discOperation.{u})
      (IsAtPosition hH rfl P μ) fun m h => h.map m)) (discClass hH hL hv₀) =
        pullbackClass (deRhamMap (positionPoint (X := X) hH (ρ := discOperation.{u}) rfl P μ))
          (pullbackClass (stackTuples X _) τ) := by
  have := isCommMonObj_hopfGroup f
  obtain ⟨c, hc⟩ := isUnit_discClass hH hL hG t f hT hn hv₀ hχt hu
  have hr := reachesPoints_discOperation (X := X) hH hL hG t f hT hn
  have hE := bijective_pullbackClass_deRhamMap (isEquivalence_dmodPullback_framedPoint hr)
  let e := MulEquiv.ofBijective _ hE
  let E := elementsProj _ (positionFrames (X := X) hH (ρ := discOperation.{u}) rfl P μ)
  let Q := positionPoint (X := X) hH (ρ := discOperation.{u}) rfl P μ
  let τ : (SheafClasses (deRham (pointsStack X (ULift.{u} (Fin 1)))))ˣ :=
    (Units.mapEquiv e).symm (Units.map (pullbackClass (deRhamMap E)) c)
  have := isIso_stackTuples X (ULift.{u} (Fin 1))
  have hid (a : SheafClasses (deRham (pointsStack X (ULift.{u} (Fin 1))))) :
      pullbackClass (𝟙 _) a = a := by
    obtain ⟨x, rfl⟩ := Prestack.exists_sheafClass_eq a
    rw [Prestack.pullbackClass_sheafClass, Prestack.underlyingPullback_id]
    rfl
  let v := Units.map (pullbackClass (deRhamMap Q)) τ
  have hv : Units.map (pullbackClass (deRhamMap E)) v = Units.map (pullbackClass (deRhamMap E)) c :=
    Units.ext ((pullbackClass_deRhamMap_comp E Q τ.val).symm.trans
      (congrArg Units.val ((Units.mapEquiv e).apply_symm_apply _)))
  have h : (v * c⁻¹).val = 1 := eq_one_of_frames hT hr (by
    have h := congrArg Units.val (mul_inv_eq_one.2 hv)
    rw [← map_inv, ← map_mul] at h
    exact h)
  have hτ : pullbackClass (stackTuples X _) (pullbackClass (inv (stackTuples X _)) τ.val) =
      τ.val := by
    rw [Prestack.pullbackClass_pullbackClass, IsIso.hom_inv_id, hid]
  exact ⟨_, τ.isUnit.map (pullbackClass (inv (stackTuples X _))), hc.symm.trans
    ((congrArg Units.val (mul_inv_eq_one.1 (Units.ext h))).symm.trans
      (congrArg (pullbackClass (deRhamMap Q)) hτ.symm))⟩

include hH in
/-- **The factor by which a colour acts comes from the curve.** If it is invertible on the chains
that shift the degrees by `l`, it is there the value at the point of the label of an invertible
class on the de Rham prestack of the curve. -/
theorem exists_curveFactor : ∃ τ : SheafClasses (tuplesDeRham X (ULift.{u} (Fin 1))), IsUnit τ ∧
    ∀ {s : ℕ} (e : Fin 1 → Fin s) {V : ClassicalPrestack k} (F : V.toBasedCategory ⥤ᵇ
      (curveFibre X (hopfGroup k H) (mapOperation (colourAction.{u + 1} 0 e))).toBasedCategory),
      (∀ (v : V.obj) (d d' : Fin r → ℤ), Nontrivial (V.p.obj v) →
        HasDegrees (coordinate f) d ((cutFunctor (GlobalCut.start _)).obj (F.obj v)) →
        HasDegrees (coordinate f) d' ((cutFunctor (finish _)).obj (F.obj v)) → d' = d + l) →
      pullbackClass (deRhamMap (F.comp ((trivialRoots t _).comp
        ((chainColour hG e).comp (discChain hL hG s))))) (sheafClass (discSheaf hL hv₀)) =
          pullbackClass (deRhamMap (F.comp (tupleFunctor X (hopfGroup k H) _)) ≫ stackTuples X _)
            (pullbackClass (tuplesDiagonal X fun i : ULift.{u} (Fin 1) => ULift.up (e i.down))
              τ) := by
  obtain ⟨τ, hτ, h⟩ := exists_pointClass hH hL hG t f hT hn hv₀ hχt hu
  refine ⟨τ, hτ, fun {s} e {V} F hF => ?_⟩
  rw [pullbackClass_comp_discChain hH hL hG t hχt F, pullbackClass_curveDisc hL hG e t F τ]
  let D := F.comp (curveDisc hL hG e t)
  let Q : ObjectProperty V.obj := fun v =>
    IsAtPosition hH (ρ := discOperation.{u}) rfl P μ (D.obj v)
  have hQ : ∀ {v w}, (v ⟶ w) → Q v → Q w := fun m h => h.map (D.map m)
  have hι : IsEquivalence (dmodPullback (restrictPointsι V Q hQ)) := by
    have hst : ∀ {b b' : (bunStack X (hopfGroup k H)).obj}, (b ⟶ b') →
        (∃ d, HasDegrees (coordinate f) d b) → ∃ d, HasDegrees (coordinate f) d b' :=
      fun m ⟨d, hd⟩ => ⟨d, hd.of_hom m⟩
    have hloc (D : GlobalCut (mapOperation (colourAction.{u + 1} 0 e))) := holdsSmoothLocally_comap
      hst (holdsSmoothLocally_hasDegrees (X := X) (coordinate f)) (F.comp (cutFunctor D))
    refine OneLabel.isEquivalence_dmodPullback_restrictPointsι_of_isReduced hQ fun v hv p => ?_
    obtain ⟨w, m, ⟨⟨d, h₀⟩, d', h₁⟩, hm, q, rfl⟩ := (hloc (GlobalCut.start _)).inf
      (fun m => hst ((F.comp (cutFunctor _)).map m)) (hloc (finish _)) v p
    have hw : Nontrivial (V.p.obj w) := PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨q⟩
    have hr : _root_.IsReduced (V.p.obj w) := isReduced_of_smoothHom hm hv
    obtain rfl := hF w d d' hw h₀ h₁
    obtain ⟨z, n, hz, hn', q, rfl⟩ := exists_smooth_comap
      (fun m h => h.map ((curveDisc hL hG e t).map m)) F w
      (exists_isAtPosition_curveDisc hH hL hG t f hT hn ((F.w_obj w).symm ▸ hr) h₀ h₁) q
    refine ⟨z, m ≫ n, hz, ?_, ?_⟩
    · rw [Functor.map_comp]
      exact hm.comp hn'
    · rw [Functor.map_comp]
      exact ⟨q, rfl⟩
  let G : (restrictPoints V Q hQ).toBasedCategory ⥤ᵇ
      (positionDiscs (X := X) hH (ρ := discOperation.{u}) rfl P μ).toBasedCategory :=
    restrictPointsLift ((restrictPointsι V Q hQ).comp D) fun z => z.property
  refine (bijective_pullbackClass_deRhamMap hι).1 ?_
  have key := congrArg (pullbackClass (deRhamMap G)) h
  let c := pullbackClass (stackTuples X (ULift.{u} (Fin 1))) τ
  have h₁ := pullbackClass_deRhamMap_comp (restrictPointsι V Q hQ) D (discClass hH hL hv₀)
  have h₂ := pullbackClass_deRhamMap_comp (restrictPointsι V Q hQ) D
    (pullbackClass (deRhamMap (labelPoint k H X discOperation)) c)
  have h₃ := pullbackClass_deRhamMap_comp ((restrictPointsι V Q hQ).comp D)
    (labelPoint k H X discOperation) c
  have h₄ := pullbackClass_deRhamMap_comp G
    (positionPoint (X := X) hH (ρ := discOperation.{u}) rfl P μ) c
  exact h₁.symm.trans ((pullbackClass_deRhamMap_comp G (restrictPointsι _ _ _) _).trans
    (key.trans (h₄.symm.trans (h₃.trans h₂))))

end Factor

end Tori

end SatakeTheory
