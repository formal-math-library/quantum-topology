import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.RootsFinite
import Canon.Lemmas.LanglandsTheory.SegalLocal.InputRuns
import Canon.Lemmas.SatakeTheory.Existence.Proofs.ColourTwist
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.LiftCover
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.SeveralSigns

/-!
# Chains with two roots

Over an operation with one run the chains with two roots are a double cover of the chains with one
root: the two roots are isomorphic smooth locally, and in two ways that differ by the sign.  So maps
between crystals on the chains with two roots that the sign of the first root negates are maps
between their pullbacks to the chains with one root, taken twice.

## Main definitions and results

* `SatakeTheory.rootPairs`: the chains with two roots, with the sign `SatakeTheory.firstSign` of the
  first root and the chains with a root taken twice, `SatakeTheory.twice`.
* `SatakeTheory.bijective_map_twice`: maps between negated crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke SSet SatakeTheory.LocalHecke
open DerivedGeometry.ClassicalPrestack (FiberProductPoint fiberProduct fiberProductFst
  fiberProductSnd)

namespace SatakeTheory

section Pairs

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k}
  (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)

/-- An involution of the points that is the identity below acts on the first points of pairs. -/
def firstCentre (γ : X.baseCenter) (hγ : ∀ a, F.map (γ.1.app a) = 𝟙 (F.obj a)) :
    (fiberProduct F F).baseCenter :=
  ⟨{ app z := ⟨γ.1.app z.fst, 𝟙 z.snd, (congrArg (· ≫ _) (hγ z.fst)).trans
        ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
          (congrArg (_ ≫ ·) (F.map_id z.snd).symm)))⟩
     naturality _ _ m := FiberProductPoint.Hom.ext (γ.1.naturality m.fst)
       ((Category.comp_id m.snd).trans (Category.id_comp m.snd).symm) }, fun z => γ.2 z.fst⟩

/-- The points taken twice. -/
def twice : X.toBasedCategory ⥤ᵇ (fiberProduct F F).toBasedCategory where
  obj x := ⟨x, x, Iso.refl _, IsHomLift.id (F.w_obj x)⟩
  map m := ⟨m, m, (Category.comp_id _).trans (Category.id_comp _).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

end Pairs

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (ρ : FactorisationOperation.{u + 1})

/-- The chains of chains with roots over an operation. -/
@[reducible] def localForget : (localFibre hL ρ).toBasedCategory ⥤ᵇ
    (operationFibre (chainBase k H X) chainBase_exists_lift chainBase_existsUnique_factor
      ρ).toBasedCategory :=
  forgetRoots (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL)
    chainBase_exists_lift chainBase_existsUnique_factor ρ

/-- The chains over an operation with two roots. -/
@[reducible] def rootPairs : ClassicalPrestack k :=
  fiberProduct (localForget hL ρ) (localForget hL ρ)

/-- The chain with the first root. -/
@[reducible] def firstRoot : (rootPairs hL ρ).obj ⥤ RootedChainPoint.{u, u + 1} k H X :=
  (fiberProductFst (localForget hL ρ) (localForget hL ρ)).toFunctor ⋙ Functor.Fiber.fiberInclusion

/-- The chain with the second root. -/
@[reducible] def secondRoot : (rootPairs hL ρ).obj ⥤ RootedChainPoint.{u, u + 1} k H X :=
  (fiberProductSnd (localForget hL ρ) (localForget hL ρ)).toFunctor ⋙ Functor.Fiber.fiberInclusion

/-- Both are roots of one chain. -/
def rootPairsIso : firstRoot hL ρ ⋙ RootedChainPoint.toChain k H X ≅
    secondRoot hL ρ ⋙ RootedChainPoint.toChain k H X :=
  NatIso.ofComponents (fun z => Functor.Fiber.fiberInclusion.mapIso z.iso) fun m =>
    congrArg Subtype.val m.w

variable {ρ} {a : Fin ρ.src.index.card} (ha : (ρ.src.colour a).isHecke = true)

/-- The sign of the first root. -/
def firstSign : (rootPairs hL ρ).baseCenter :=
  firstCentre (localForget hL ρ) (inputCentre hL ha) fun _ => rfl

theorem firstSign_mul_self : firstSign hL ha * firstSign hL ha = 1 :=
  Subtype.ext (NatTrans.ext (funext fun z => FiberProductPoint.Hom.ext
    (congrArg (fun γ : (localFibre hL ρ).baseCenter => γ.1.app z.fst) (inputCentre_mul_self hL ha))
    (Category.comp_id (𝟙 z.snd))))

/-- Over an operation with one run the sign at an input of the run is that of the root. -/
theorem isNegation_inputCentre [Subsingleton (RootSet ρ)] (h : ρ.hom.index a = some ρ.root)
    (x : (localFibre hL ρ).obj) :
    RootedChainPoint.IsNegation ((inputCentre hL ha).1.app x).1 := by
  obtain ⟨x, rfl⟩ := x
  have : Subsingleton (RootSet x.chain.operation) := ‹_›
  let D : RootSet x.chain.operation := inputRun (x := a) ⟨ha, h⟩
  exact isNegation_markNeg ⟨D⟩ fun D' => ⟨a, Subsingleton.elim D D' ▸ Set.mem_singleton a, rfl⟩

end

section Cover

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ : FactorisationOperation.{u + 1}} [Subsingleton (RootSet ρ)] {a : Fin ρ.src.index.card}
  (ha : (ρ.src.colour a).isHecke = true) (h : ρ.hom.index a = some ρ.root)

include h in
/-- **The chains with two roots are a double cover of the chains with one root**: the isomorphisms
between the roots. -/
theorem isSignCover_twice :
    IsSignCover (fun _ : Unit => firstSign hL ha) (fun _ => rootMaps hH (rootPairsIso hL ρ).symm)
      (twice (localForget hL ρ)) fun _ x => ⟨𝟙 x.1, rfl⟩ where
  mul_self _ := firstSign_mul_self hL ha
  isDoubleCover _ := isDoubleCover_rootMaps hH _ (Iso.refl _) (fun _ => rfl) fun z =>
    isNegation_inputCentre hL ha h z.fst
  map_eq h := (h rfl).elim
  map_section _ _ := (LiftMap.eq_map (factorsUniquely_toChain hH) _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm)).symm
  existsUnique_map {c d} φ h := by
    have hφ := LiftMap.comp_map (factorsUniquely_toChain hH)
      (⟨𝟙 c.1, rfl⟩ : LiftMap (rootPairsIso hL ρ).symm.hom ((twice (localForget hL ρ)).obj c)) φ
    have e : φ.fst = φ.snd := Functor.Fiber.hom_ext ((Category.id_comp _).symm.trans
      (hφ.symm.trans ((congrArg (fun s : LiftMap _ _ => φ.snd.1 ≫ s.1) (h ())).trans
        (Category.comp_id _))))
    exact ⟨φ.fst, FiberProductPoint.Hom.ext rfl e,
      fun _ h' => congrArg FiberProductPoint.Hom.fst h'⟩
  exists_map y t := by
    let m : y.snd ⟶ y.fst := rootedFibreHom (t ()).1
      ((congrArg ChainPoint.Hom.operation (t ()).2).trans (chainFibre_hom_operation y.iso.inv))
    have hm : (localForget hL ρ).map m = y.iso.inv := Subtype.ext (t ()).2
    refine ⟨y.snd, ⟨m, 𝟙 _, ?_⟩, fun _ => ?_⟩
    · exact (congrArg (· ≫ y.iso.hom) hm).trans (y.iso.inv_hom_id.trans
        ((Category.id_comp _).trans (CategoryTheory.Functor.map_id _ _)).symm)
    · exact (LiftMap.eq_map (factorsUniquely_toChain hH) _ _
        ((Category.id_comp _).trans (Category.id_comp _).symm)).symm

include hH h in
/-- **Maps between crystals that the sign of the first root negates** are maps between their
pullbacks to the chains with one root. -/
theorem bijective_map_twice {M N : HoCrystals (rootPairs hL ρ)}
    (hM : negatedCrystals ((rootPairs hL ρ).hoCentre (firstSign hL ha)) M)
    (hN : negatedCrystals ((rootPairs hL ρ).hoCentre (firstSign hL ha)) N) :
    Function.Bijective ((hoPullback (twice (localForget hL ρ))).map : (M ⟶ N) → _) :=
  (isSignCover_twice hH hL ha h).bijective_map (fun _ => hM) fun _ => hN

end Cover

end SatakeTheory

end
