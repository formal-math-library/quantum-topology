import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.RootedCrystals

/-!
# Half-twisted crystals for two choices of canonical roots

The half-twisted crystal of a crystal on loops is built with the canonical square roots of the
relative determinants, for an atlas of half forms and an invariant form.  If two such choices have
naturally isomorphic roots on the chains that have charts with spinors for both, the half-twisted
crystals agree: these chains exist smooth locally.

## Main results

* `SatakeTheory.nonempty_crystalPullback_addRoots_iso`: pullback to chains with isomorphic roots.
* `SatakeTheory.nonempty_rootedCrystals_iso`: the half-twisted crystals agree.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
open SatakeTheory.OneLabel
open SatakeTheory.LocalHecke (localFibre)

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {G : ObjectProperty (ChainPoint.{u, u + 1} X (hopfGroup k H))}
  {ρ : FactorisationOperation.{u + 1}}
  (hG : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)}, (A ⟶ B) → IsInputPart ρ B.operation →
    G A → G B)

/-- A map whose image is an equality lies over the identity. -/
theorem isHomLift_of_map_eq_eqToHom {C D : Type*} [Category* C] [Category* D] {p : C ⥤ D} {a b : C}
    {φ : a ⟶ b} {Y : D} (ha : p.obj a = Y) (hb : p.obj b = Y)
    (h : p.map φ = eqToHom (ha.trans hb.symm)) : p.IsHomLift (𝟙 Y) φ :=
  IsHomLift.of_fac' _ _ _ ha hb (by rw [h, Category.id_comp, eqToHom_trans])

section AddRoots

variable {κ κ' : G.FullSubcategory ⥤ RootedChainPoint.{u, u + 1} k H X}
  (hκ : κ ⋙ RootedChainPoint.toChain k H X = G.ι)
  (hκ' : κ' ⋙ RootedChainPoint.toChain k H X = G.ι)

/-- Maps over the chains between the roots that two functors add. -/
def addRootsMap {τ : κ ⟶ κ'} (hτ : ∀ A, (RootedChainPoint.toChain k H X).map (τ.app A) =
    eqToHom (Functor.congr_obj (hκ.trans hκ'.symm) A)) :
    addRoots hL hG hκ ⟶ addRoots hL hG hκ' where
  app c := ⟨τ.app ((chainWith hG).obj c), isHomLift_of_map_eq_eqToHom
    ((addRoots hL hG hκ).obj c).2 ((addRoots hL hG hκ').obj c).2
    ((congrArg (chainBase k H X ⋙ CategoryTheory.Prod.fst _ _).map (hτ _)).trans
      (eqToHom_map _ _))⟩
  naturality _ _ f := Functor.Fiber.hom_ext (τ.naturality ((chainWith hG).map f))
  isHomLift' c := isHomLift_of_map_eq_eqToHom ((addRoots hL hG hκ).w_obj c)
    ((addRoots hL hG hκ').w_obj c)
    ((congrArg (chainBase k H X ⋙ CategoryTheory.Prod.snd _ _).map (hτ _)).trans
      (eqToHom_map _ _))

include hG in
/-- **Pullback to chains with isomorphic roots.** -/
theorem nonempty_crystalPullback_addRoots_iso [CharZero k] {τ : κ ⟶ κ'}
    (hτ : ∀ A, (RootedChainPoint.toChain k H X).map (τ.app A) =
      eqToHom (Functor.congr_obj (hκ.trans hκ'.symm) A)) :
    Nonempty (crystalPullback (addRoots hL hG hκ) ≅ crystalPullback (addRoots hL hG hκ')) := by
  have := Prestack.quasicategory_qcoh (localFibre hL ρ).deRham
  have := Prestack.quasicategory_qcoh (chainsWith hG).deRham
  exact (areNaturallyEquivalent_underlyingPullback_deRhamMap
    (addRootsMap hL hG hκ hκ' hτ)).nonempty_iso_hoFunctor

end AddRoots

variable {G' : ObjectProperty (ChainPoint.{u, u + 1} X (hopfGroup k H))}
  (hG' : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)}, (A ⟶ B) → IsInputPart ρ B.operation →
    G' A → G' B)

/-- The inclusion of the chains with a stronger property. -/
def chainsOfLE (h : G ≤ G') :
    (chainsWith hG).toBasedCategory ⥤ᵇ (chainsWith hG').toBasedCategory where
  toFunctor := ObjectProperty.ιOfLE fun c => h c.1
  w := rfl

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {𝒜 𝒜' : HalfFormAtlas X} {F F' : AdjointForm k H} (hρ : HasOneLabel ρ)
  {I : Type} [Nonempty I] (c : I → ChainNode ρ)

variable (𝒜 F) in
/-- **The half-twisted crystal on chains with a chart with spinors**, for some of these chains. -/
def rootedCrystalsRestrictIso (h : G ≤ hasSpinorChart 𝒜 F) : rootedCrystals hH 𝒜 F hρ hL c ⋙
    crystalPullback (addRoots hL hG (κ := ObjectProperty.ιOfLE h ⋙ spinorRoot hH 𝒜 F) rfl) ≅
      crystalPullback ((chainsOfLE hG (hasSpinorChart_of_hom hH hρ) h).comp
        (spinorLoops hH 𝒜 F hρ c)) :=
  eqToIso (congrArg (rootedCrystals hH 𝒜 F hρ hL c ⋙ ·)
      (crystalPullback_comp (chainsOfLE hG (hasSpinorChart_of_hom hH hρ) h)
        (spinorRoots hH 𝒜 F hρ hL))) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (rootedCrystalsIso hH 𝒜 F hρ hL c) _ ≪≫
      eqToIso (crystalPullback_comp _ _).symm

variable (𝒜 𝒜' F F') in
/-- The chains that have charts with spinors for both choices. -/
@[reducible] def hasSpinorCharts : ObjectProperty (ChainPoint.{u, u + 1} X (hopfGroup k H)) :=
  hasSpinorChart 𝒜 F ⊓ hasSpinorChart 𝒜' F'

/-- **Half-twisted crystals for two choices of canonical roots agree**, if the roots are naturally
isomorphic on the chains that have charts with spinors for both. -/
theorem nonempty_rootedCrystals_iso
    {τ : ObjectProperty.ιOfLE (inf_le_left : hasSpinorCharts 𝒜 𝒜' F F' ≤ _) ⋙ spinorRoot hH 𝒜 F ⟶
      ObjectProperty.ιOfLE inf_le_right ⋙ spinorRoot hH 𝒜' F'}
    (hτ : ∀ A, (RootedChainPoint.toChain k H X).map (τ.app A) = 𝟙 A.obj) :
    Nonempty (rootedCrystals hH 𝒜 F hρ hL c ≅ rootedCrystals hH 𝒜' F' hρ hL c) := by
  have := hρ.subsingleton
  have hG {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : A ⟶ B)
      (h : IsInputPart ρ B.operation) (hA : hasSpinorCharts 𝒜 𝒜' F F' A) :
      hasSpinorCharts 𝒜 𝒜' F F' B :=
    ⟨hasSpinorChart_of_hom hH hρ f h hA.1, hasSpinorChart_of_hom hH hρ f h hA.2⟩
  have hl : HoldsSmoothLocally (X := chainsOver k H X ρ) fun c => hasSpinorCharts 𝒜 𝒜' F F' c.1 :=
    (holdsSmoothLocally_isSpinorChart hH F hρ.isHecke).inf
      (fun {_ b} φ => hasSpinorChart_of_hom hH hρ φ.1 (.inl b.2))
      (holdsSmoothLocally_isSpinorChart hH F' hρ.isHecke)
  let P := negatedAtInputs hL ρ
  have : (P.ι ⋙ crystalPullback (addRoots hL hG (κ := ObjectProperty.ιOfLE inf_le_left ⋙
      spinorRoot hH 𝒜 F) rfl)).IsEquivalence := isEquivalence_hoPullback_addRoots hL hG _ hH hl
  obtain ⟨e⟩ := nonempty_crystalPullback_addRoots_iso hL hG
    (κ := ObjectProperty.ιOfLE inf_le_left ⋙ spinorRoot hH 𝒜 F)
    (κ' := ObjectProperty.ιOfLE inf_le_right ⋙ spinorRoot hH 𝒜' F') rfl rfl (τ := τ)
    fun A => (hτ A).trans (eqToHom_refl _ _).symm
  let R := P.lift _ (negatedAtInputs_rootedCrystals hH 𝒜 F hρ hL c)
  let R' := P.lift _ (negatedAtInputs_rootedCrystals hH 𝒜' F' hρ hL c)
  let i : R ⋙ (P.ι ⋙ crystalPullback _) ≅ R' ⋙ (P.ι ⋙ crystalPullback _) :=
    rootedCrystalsRestrictIso hL hG hH 𝒜 F hρ c inf_le_left ≪≫
      (rootedCrystalsRestrictIso hL hG hH 𝒜' F' hρ c inf_le_right).symm ≪≫
        Functor.isoWhiskerLeft _ e.symm
  exact ⟨Functor.isoWhiskerRight (Functor.fullyFaithfulCancelRight _ i) P.ι⟩

end SatakeTheory

end
