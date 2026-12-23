import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ReductiveFamily
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.InvariantKernels
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ChainEnds
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.SignlessValues
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.ColourQuotient
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.Pushes
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.BundleObjects

/-!
# Products with invariants of Hecke kernels do not see the first sign

A Hecke colour acts by a kernel on the pairs of bundles with roots that agree off labelled points.
If the points are ordered only after a finite base change, then the kernel lives on the pairs over
the cover, and its invariants under the permutations live on the pairs over the base.  Their product
with the inverse image of a half-twisted crystal at the first bundle does not see the sign of the
root of this bundle.

## Main results

* `SatakeTheory.MainEquivalence.exists_hoCentre_eq_id_of_isUniversalInvariant`: automorphisms of the
  points that are trivial on a crystal are trivial on its invariants.
* `SatakeTheory.MainEquivalence.exists_hasProductArrow`: a colour acts on every half-twisted crystal.
* `SatakeTheory.MainEquivalence.PairLabels.exists_fixed_invariants`: the products.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral InfinityCat
open LanglandsTheory DerivedGeometry SSet Simplicial LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.Tori

namespace SatakeTheory.MainEquivalence

section Signs

variable {k : Type u} [Field k] [CharZero k] {A B : ClassicalPrestack k}
  {F : A.toBasedCategory ⥤ᵇ B.toBasedCategory} {β : A.baseCenter} {γ : B.baseCenter}

/-- **Automorphisms of the points that are trivial on a crystal** are trivial on its invariants. -/
theorem exists_hoCentre_eq_id_of_isUniversalInvariant
    [Quasicategory (Prestack.QCoh A.deRham : SSet.{u + 1})]
    [Quasicategory (Prestack.QCoh B.deRham : SSet.{u + 1})]
    (h : ∀ P, F.map (β.1.app P) = γ.1.app (F.obj P)) {G : Type*} [Group G]
    {c : sheafColours A.deRham} {a : ArrowAction (colourPullback (deRhamMap F)) c G}
    {M : sheafColours B.deRham} {ν : c ⟶ (colourPullback (deRhamMap F)).obj M}
    (hν : IsUniversalInvariant (fun _ : Unit => a) fun _ => ν)
    (hc : ∃ M₀ : Prestack.qcohHo.obj (op A.deRham), (A.hoCentre β).app M₀ = 𝟙 M₀ ∧
      Nonempty ((toSheafColours _).obj M₀ ≅ c)) :
    ∃ M' : Prestack.qcohHo.obj (op B.deRham), (B.hoCentre γ).app M' = 𝟙 M' ∧
      Nonempty ((toSheafColours _).obj M' ≅ M) := by
  have (Y : Prestack k) : (toSheafColours Y).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours _
  obtain ⟨M₀, hM₀, ⟨i⟩⟩ := hc
  let M' := (toSheafColours _).objPreimage M
  let j : (toSheafColours _).obj M' ≅ M := (toSheafColours _).objObjPreimageIso M
  let w := Functor.congr_obj (sheafPullback_comp_toSheafColours (deRhamMap F)) M'
  obtain ⟨e, he⟩ := (toSheafColours A.deRham).map_surjective
    (i.hom ≫ ν ≫ (colourPullback (deRhamMap F)).map j.inv ≫ eqToHom w.symm)
  refine ⟨M', hoCentre_app_eq_id_of_detected h hM₀ (e := e) fun f g hfg => ?_, ⟨j⟩⟩
  refine (toSheafColours _).map_injective ((cancel_epi j.inv).1 ?_)
  have hn (f : M' ⟶ M') : (toSheafColours _).map
      (e ≫ (Prestack.sheafPullback (deRhamMap F)).map f) ≫ eqToHom w =
        i.hom ≫ ν ≫ (colourPullback (deRhamMap F)).map (j.inv ≫ (toSheafColours _).map f) := by
    have := Functor.congr_hom (sheafPullback_comp_toSheafColours (deRhamMap F)) f
    simp only [Functor.comp_map] at this
    rw [Functor.map_comp, he, this]
    simp
  have hu := (cancel_epi i.hom).1 ((hn f).symm.trans ((congrArg (fun x => (toSheafColours _).map x ≫
    eqToHom w) hfg).trans (hn g)))
  exact (hν.2 (fun _ => ν ≫ (colourPullback (deRhamMap F)).map (j.inv ≫ (toSheafColours _).map g))
    fun _ => (hν.1 ()).comp _).unique (fun _ => hu) fun _ => rfl

end Signs

section Centre

variable {k : Type u} [CommRing k] {A B C : ClassicalPrestack k}
  (F : A.toBasedCategory ⥤ᵇ C.toBasedCategory) {E : B.toBasedCategory ⥤ᵇ C.toBasedCategory}

/-- Automorphisms of the points of a family over a base act on its base changes. -/
def secondCentre (γ : B.baseCenter) (hγ : ∀ b, E.map (γ.1.app b) = 𝟙 (E.obj b)) :
    (fiberProduct F E).baseCenter :=
  ⟨{ app z := ⟨𝟙 z.fst, γ.1.app z.snd, (congrArg (· ≫ _) (F.map_id z.fst)).trans
        ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
          (congrArg (_ ≫ ·) (hγ z.snd).symm)))⟩
     naturality _ _ m := FiberProductPoint.Hom.ext
       ((Category.comp_id m.fst).trans (Category.id_comp m.fst).symm) (γ.1.naturality m.snd) },
    fun z => A.p.map_id z.fst⟩

end Centre

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X}

section Fitted

variable {ι : Type u} [Fintype ι] {ρ : ModuleOperation.{u + 1}} {l : ι → Fin ρ.tgt.size}

/-- The sign of the first root of a pair is the sign of the first root of its chain. -/
theorem isFittedHom_startCentre {h : IsStep l} {y : (rootedPairsOff L p v).obj}
    {x : Fin ρ.tgt.size → (testScheme y.fst.point.fst.algebra ⟶ X)} (F : FittedChain h y x) :
    IsFittedHom F F (𝟙 ρ) ((pairSign L p v).1.app y) ((startCentre L ρ).1.app F.chain).1 where
  operation := by simp; rfl
  first e := by
    have h₁ : (rootOver L).map ((gerbeNeg (lineOver L S)).hom.app y.fst) =
        (gerbeNeg L).hom.app ((rootOver L).obj y.fst) :=
      SquareRootPoint.Hom.ext ((fiberProductFst _ _).map_id _) (AddMonoidHom.ext fun _ => rfl)
    exact (congrArg (F.first ≫ ·) (rootHom_startCentre_start F.chain)).trans
      (((gerbeNeg L).hom.naturality F.first).trans (congrArg (· ≫ F.first) h₁.symm))
  second e := by
    have hf : (finish ρ).1.inputs ≠ ∅ := by
      obtain ⟨i, hi, -⟩ := h.exists_actingInputs
      exact hi.trans_ne (Set.singleton_ne_empty i)
    exact (comp_eq_comp_of_eq_id ((rootOver L).map_id y.snd)
      (rootHom_startCentre_of_nonempty F.chain hf) F.second).symm

variable [IsAlgClosed k] {D : ClassicalPrestack k}
  {β : D.toBasedCategory ⥤ᵇ (rootedPairsOff L p v).toBasedCategory}

namespace PairLabels

variable (z : PairLabels β l) (h : IsStep l) [Mono (lift v p)]

/-- **The sign of the first root** of the pairs of a family is that of their chains. -/
theorem map_chains_eq_startCentre {δ : D.baseCenter}
    (hδ : ∀ a, β.map (δ.1.app a) = (pairSign L p v).1.app (β.obj a)) (a : D.obj) :
    (z.chains h).map (δ.1.app a) = (startCentre L ρ).1.app ((z.chains h).obj a) :=
  Subtype.ext ((z.isFittedHom_map h (δ.1.app a)).unique
    (hδ a ▸ isFittedHom_startCentre (z.fitted h a)) (.id l))

end PairLabels

end Fitted

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n s : ℕ} {e : Fin (n + 1) → Fin s}
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)
  (hH : HopfAlgebra.IsReductive k H)
  {c₀ : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject n).points) :
    SSet.{u + 1}) _⦋0⦌} (hc₀ : c₀.1.1 = ⟨_, v₀, hv₀⟩)

include hH hc₀

/-- **A colour acts on every half-twisted crystal** on bundles with points. -/
theorem exists_hasProductArrow
    (M : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) _⦋0⦌) :
    ∃ N, HasProductArrow (startCentre L _) (labelsFirst L e) (labelsLast L e)
      (labelsChainSheaf hG e hv₀) (tupleCrystal (k := k) M) N := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have := hA.1
  have : Quasicategory (fibre (globalAutomorphicFamily.proj χ hχ) (moduleTuple.{u} s) :
    SSet.{u + 1}) := quasicategory_fibre _ _
  obtain ⟨-, -, R, -, hR⟩ := isEquivalence_crystalsToFibre (χ := χ) (hχ := hχ) hG s
  obtain ⟨a, ha⟩ := exists_isAction hG hL hA e (SSet.const c₀ : Δ[0] ⟶ _)
    (SSet.const M ≫ crystalsToFibre hG s)
  obtain ⟨N, hN⟩ := exists_eq_const (a ≫ R)
  have h : AreNaturallyEquivalent (SSet.const N ≫ crystalsToFibre hG s) a :=
    (congrArg₂ AreNaturallyEquivalent ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ crystalsToFibre hG s) hN)) (Category.comp_id a)).mp (hR.comp_left a)
  exact ⟨_, hasProductArrow_of_isAction hG hv₀ hL hA
    (isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG) hc₀
      (ha.of_areNaturallyEquivalent hA
        (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA).1
        (areNaturallyEquivalent_refl _) (areNaturallyEquivalent_refl _) h.symm)⟩

variable {D : ClassicalPrestack k}
  {β : D.toBasedCategory ⥤ᵇ (rootedPairsOff L p v).toBasedCategory} [Mono (lift v p)]
  (z : PairLabels (ρ := mapOperation (colourAction.{u + 1} n e)) β (actionLabels.{u} e))
  {δ : D.baseCenter} (hδ : ∀ a, β.map (δ.1.app a) = (pairSign L p v).1.app (β.obj a))
  (T : StableHomotopy (isStableCategory_halfTwisted L))

include hδ

/-- **Products with the sheaf of a colour** on the chains of pairs do not see the sign of the first
root. -/
theorem PairLabels.exists_fixed_product :
    ∃ P : Prestack.qcohHo.obj (op D.deRham),
      (have := Prestack.quasicategory_qcoh D.deRham; (D.hoCentre δ).app P = 𝟙 P) ∧
      Nonempty ((toSheafColours _).obj P ≅
        (colourPullback (deRhamMap β)).obj ((colourPullback (deRhamMap (fiberProductFst _ _))).obj
          ((colourPullback (deRhamMap (rootOver L))).obj
            ((toSheafColours _).obj ((ofHalfTwisted L).obj T)))) ⊗
        (colourPullback (deRhamMap (z.chains (isStep_colourAction.{u} e)))).obj
          ((toSheafColours _).obj (hoObj (labelsChainSheaf hG e hv₀)))) := by
  have := Prestack.quasicategory_qcoh D.deRham
  have := Prestack.quasicategory_qcoh (labelsActionFibre L e).deRham
  obtain ⟨N, P, -, -, hP, hc⟩ := exists_hasProductArrow (e := e) hG hv₀ hH hc₀
    ((halfTwistedFst L _).app _ T.as.as)
  let c := z.chains (isStep_colourAction.{u} e)
  have h₁ := (sheafPullback_map_hoCentre_app c _ _ (z.map_chains_eq_startCentre _ hδ)
    (hoObj P)).symm.trans ((congrArg (Prestack.sheafPullback (deRhamMap c)).map hP).trans
      (CategoryTheory.Functor.map_id _ _))
  have h₂ : Prestack.sheafClass ((Prestack.underlyingPullback (deRhamMap c)).app _ P) =
      Prestack.pullbackClass (deRhamMap β) (Prestack.pullbackClass (deRhamMap (fiberProductFst _ _))
        (Prestack.pullbackClass (deRhamMap (rootOver L)) (Prestack.sheafClass T.as.as.1))) *
      Prestack.sheafClass ((Prestack.underlyingPullback (deRhamMap c)).app _
        (labelsChainSheaf hG e hv₀)) := by
    have h₃ : Prestack.pullbackClass
        (deRhamMap (β.comp ((fiberProductFst _ _).comp (rootOver L)))) = Prestack.pullbackClass
          (deRhamMap ((c.comp (labelsFirst L e)).comp (fiberProductFst _ _))) :=
      pullbackClass_eq_of_natTrans (z.chainsStart _)
    have h₄ : Prestack.sheafClass (tupleCrystal (s := s) ((halfTwistedFst L _).app _ T.as.as)) =
        Prestack.pullbackClass (deRhamMap (fiberProductFst _ _)) (Prestack.sheafClass T.as.as.1) :=
      (Prestack.pullbackClass_sheafClass _ _).symm
    rw [← Prestack.pullbackClass_sheafClass, hc, map_mul, Prestack.pullbackClass_sheafClass, h₄,
      ← pullbackClass_deRhamMap_comp, ← pullbackClass_deRhamMap_comp, ← h₃,
      pullbackClass_deRhamMap_comp, pullbackClass_deRhamMap_comp, mul_comm]
  refine ⟨_, h₁, CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (h₂.trans ?_)⟩
  rw [Skeleton.toSkeleton_tensorObj, toSkeleton_colourPullback, toSkeleton_colourPullback,
    toSkeleton_colourPullback]
  rfl

omit hδ in
/-- **Products with the invariants of the sheaf of a colour**, taken on a cover of the base, do not
see the sign of the first root. -/
theorem PairLabels.exists_fixed_invariants {A : ClassicalPrestack k}
    {φ : A.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
    (z : PairLabels (ρ := mapOperation (colourAction.{u + 1} n e))
      (fiberProductSnd φ (pairsToBase (p := p) (v := v) L)) (actionLabels.{u} e))
    {G : Type*} [Group G] [Finite G]
    {t : G → ((fiberProduct φ (pairsToBase (p := p) (v := v) L)).deRham ⟶
      (fiberProduct φ (pairsToBase L)).deRham)} {ht : ∀ σ τ, t σ ≫ t τ = t (σ * τ)}
    (hr : ∀ σ, t σ ≫ deRhamMap (fiberProductSnd φ _) = deRhamMap (fiberProductSnd φ _))
    (hr' : Prestack.IsUniversallyLeftAdjointable
      (deRhamMap (fiberProductSnd φ (pairsToBase (p := p) (v := v) L))))
    {K : ActedSheaf ht}
    (i : K.obj ≅ (colourPullback (deRhamMap (z.chains (isStep_colourAction.{u} e)))).obj
      ((toSheafColours _).obj (hoObj (labelsChainSheaf hG e hv₀))))
    {K' : sheafColours (rootedPairsOff L p v).deRham}
    {κ : K.obj ⟶ (colourPullback (deRhamMap (fiberProductSnd φ (pairsToBase L)))).obj K'}
    (hκ : IsUniversalInvariant (fun _ : Unit => K.toBase hr) fun _ => κ) :
    ∃ P : Prestack.qcohHo.obj (op (rootedPairsOff L p v).deRham),
      (have := Prestack.quasicategory_qcoh (rootedPairsOff L p v).deRham;
        ((rootedPairsOff L p v).hoCentre (pairSign L p v)).app P = 𝟙 P) ∧
      Nonempty ((toSheafColours _).obj P ≅ (colourPullback (deRhamMap (fiberProductFst _ _)) ⋙
        tensorRight K').obj ((colourPullback (deRhamMap (rootOver L))).obj
          ((toSheafColours _).obj ((ofHalfTwisted L).obj T)))) := by
  have := Prestack.quasicategory_qcoh (fiberProduct φ (pairsToBase (p := p) (v := v) L)).deRham
  have := Prestack.quasicategory_qcoh (rootedPairsOff L p v).deRham
  let δ : (fiberProduct φ (pairsToBase (p := p) (v := v) L)).baseCenter :=
    secondCentre φ (pairSign L p v) fun _ => CategoryOfElements.ext _ _ _ rfl
  obtain ⟨P, hP, ⟨j⟩⟩ := z.exists_fixed_product hG hv₀ hH hc₀ (δ := δ) (fun _ => rfl) T
  exact exists_hoCentre_eq_id_of_isUniversalInvariant (β := δ) (fun _ => rfl)
    (hκ.whiskerLeft hr hr' ((colourPullback (deRhamMap (fiberProductFst _ _))).obj
      ((colourPullback (deRhamMap (rootOver L))).obj
        ((toSheafColours _).obj ((ofHalfTwisted L).obj T)))))
    ⟨P, hP, ⟨j ≪≫ whiskerLeftIso _ i.symm⟩⟩

end SatakeTheory.MainEquivalence

end
