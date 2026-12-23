import Canon.Lemmas.MainEquivalence.HighestParts.PoleEquations
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.MatchedRoots
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.LiftedLoci


noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra DerivedGeometry InfinityCat LanglandsStatement
  SSet SatakeTheory SatakeTheory.OneLabel SatakeTheory.MainEquivalence
open DerivedGeometry.ClassicalPrestack (restrictPointsι restrictPointsLift elementsProj)
open SatakeTheory.LocalHecke (localFibre inputCentre_mul_self)

namespace MainEquivalence

/-- Crystals that agree on a part of the points agree at families whose points over reduced algebras
lie in it. -/
theorem nonempty_crystalPullback_iso_of_isReduced {k : Type u} [Field k] [CharZero k]
    {E P : ClassicalPrestack k} {S : ObjectProperty P.obj}
    (hS : ∀ {a b : P.obj}, (a ⟶ b) → S a → S b) {N N' : Crystals P}
    (e : (crystalPullback (restrictPointsι P S hS)).obj N ≅
      (crystalPullback (restrictPointsι P S hS)).obj N')
    (ℓ : E.toBasedCategory ⥤ᵇ P.toBasedCategory) (h : ∀ z, IsReduced (E.p.obj z) → S (ℓ.obj z)) :
    Nonempty ((crystalPullback ℓ).obj N ≅ (crystalPullback ℓ).obj N') := by
  have := fun Y : Prestack k => Prestack.quasicategory_qcoh Y
  let T : ObjectProperty E.obj := fun z => S (ℓ.obj z)
  let Φ := restrictPointsι E T fun f => hS (ℓ.map f)
  have : (crystalPullback Φ).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_dmodPullback_restrictPointsι_of_isReduced
      (fun f => hS (ℓ.map f)) fun x hx p => ⟨x, 𝟙 x, h x hx, by
        have h : E.p.map (𝟙 x) = 𝟙 _ := E.p.map_id x
        exact h.symm ▸ ⟨RingHom.Smooth.id _, p, rfl⟩⟩)
  let Ψ := restrictPointsLift (hP := hS) (Φ.comp ℓ) fun z => z.property
  have hΨ : crystalPullback ℓ ⋙ crystalPullback Φ =
      crystalPullback (restrictPointsι P S hS) ⋙ crystalPullback Ψ :=
    (crystalPullback_comp Φ ℓ).symm.trans (crystalPullback_comp Ψ (restrictPointsι P S hS))
  exact ⟨(crystalPullback Φ).preimageIso (eqToIso (Functor.congr_obj hΨ N) ≪≫
    (crystalPullback Ψ).mapIso e ≪≫ eqToIso (Functor.congr_obj hΨ N').symm)⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {x : H} (hx : IsGroupLikeElem k x) {d : ℤ}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ : FactorisationOperation.{u + 1}} (hρ : HasOneLabel ρ) [Subsingleton (RootSet ρ)]
  {a : Fin ρ.src.index.card} (ha : (ρ.src.colour a).isHecke = true)
  (hr : ρ.hom.index a = some ρ.root) {I : Type} [Nonempty I] (c : I → ChainNode ρ)
  {Z : ClassicalPrestack k} (K : Z.toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory)

include ha hr in
/-- Half-twisted crystals of crystals on loops that agree where the loops of a family lie agree at
this family. -/
theorem nonempty_rootedCrystals_iso_of_loops (hK : ∀ z, hasSpinorChart 𝒜 F (K.obj z).1.chain)
    {S : ObjectProperty (loopPrestack k H I).obj}
    (hS : ∀ {a b : (loopPrestack k H I).obj}, (a ⟶ b) → S a → S b)
    {N N' : Crystals (loopPrestack k H I)}
    (e : (crystalPullback (restrictPointsι (loopPrestack k H I) S hS)).obj N ≅
      (crystalPullback (restrictPointsι (loopPrestack k H I) S hS)).obj N')
    (h : ∀ z, IsReduced (Z.p.obj z) → S ((loopsOf hH 𝒜 F hρ hL c K hK).obj z)) :
    Nonempty ((crystalPullback K).obj ((rootedCrystals hH 𝒜 F hρ hL c).obj N) ≅
      (crystalPullback K).obj ((rootedCrystals hH 𝒜 F hρ hL c).obj N')) := by
  obtain ⟨e₁⟩ := nonempty_rootedCrystals_elements_iso hH 𝒜 F hρ hL c (signedRoots ha hL K)
    fun z => hK z.1
  obtain ⟨e₂⟩ := nonempty_crystalPullback_iso_of_isReduced hS e
    ((elementsProj _ (signedCover hH 𝒜 F ha hL K hK)).comp
      (loopsOf hH 𝒜 F hρ hL c (signedRoots ha hL K) fun z => hK z.1)) fun z hz => h z.1.1 hz
  let R (M) : Discrete PUnit.{1} ⥤ Crystals (localFibre hL ρ) :=
    (Functor.const _).obj ((rootedCrystals hH 𝒜 F hρ hL c).obj M)
  obtain ⟨i⟩ := nonempty_iso_of_elements (inputCentre_mul_self hL ha) K (inputCentre_mul_self hL ha)
    K (isDoubleCover_signedCover hH 𝒜 F ha hr hL K hK) (M := R N) (M' := R N')
    (fun _ => negatedAtInputs_rootedCrystals hH 𝒜 F hρ hL c N ⟨a, ha, hr⟩)
    (fun _ => negatedAtInputs_rootedCrystals hH 𝒜 F hρ hL c N' ⟨a, ha, hr⟩)
    (Discrete.natIso fun _ => e₁.app N ≪≫ e₂ ≪≫ (e₁.app N').symm)
  exact ⟨i.app ⟨⟨⟩⟩⟩

variable {i j : I}
  (hd : ∀ z : (spinorPoints hH 𝒜 F hρ hL K).obj, IsField ((spinorPoints hH 𝒜 F hρ hL K).p.obj z) →
    LoopChain.hasDegree x d i j ((pointLoops hH 𝒜 F hρ hL c K).obj z))
  {N N' : Crystals (loopPrestack k H I)}
  (e : (crystalPullback (restrictPointsι (loopPrestack k H I) (LoopChain.hasDegree x d i j)
      (LoopChain.hasDegree.map hx))).obj N ≅
    (crystalPullback (restrictPointsι (loopPrestack k H I) (LoopChain.hasDegree x d i j)
      (LoopChain.hasDegree.map hx))).obj N')

include ha hr hd e in
/-- **Half-twisted crystals at chains whose loops have degree `d`** see only the part of degree
`d`. -/
theorem nonempty_rootedCrystals_iso_of_hasDegree :
    Nonempty ((crystalPullback K).obj ((rootedCrystals hH 𝒜 F hρ hL c).obj N) ≅
      (crystalPullback K).obj ((rootedCrystals hH 𝒜 F hρ hL c).obj N')) := by
  let Φ := spinorPointsι hH 𝒜 F hρ hL K
  have := isEquivalence_pullback_spinorPointsι hH 𝒜 F hρ hL K
  obtain ⟨i⟩ := nonempty_rootedCrystals_iso_of_loops hH 𝒜 F hL hρ ha hr c (Φ.comp K)
    (fun z => z.property) (LoopChain.hasDegree.map hx) e fun z hz =>
      ((cutOut_hasDegree hx d i j).preimage
        (pointLoops hH 𝒜 F hρ hL c K)).mem_closed_of_forall_isField hz fun b _ hb => hd b hb
  have h := crystalPullback_comp Φ K
  exact ⟨(crystalPullback Φ).preimageIso (eqToIso (Functor.congr_obj h _).symm ≪≫ i ≪≫
    eqToIso (Functor.congr_obj h _))⟩

end MainEquivalence
