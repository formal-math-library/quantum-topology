import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ChainTransports
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.FactoringLoci
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.ChainSlices

/-!
# Maps of chains and maps of their outer parts

A map of the chains of two points over an operation has an image between their outer parts.  Over
reduced algebras the maps of outer parts that come from maps of chains are cut out by finitely many
functions, and the points with a map to their outer part descend to algebras of finite type.

## Main definitions

* `MainEquivalence.chainHom`: a map of the chains of two points, without their roots.

## Main results

* `MainEquivalence.cutOut_range_chainImage`: the maps that come from maps of chains.
* `MainEquivalence.isSeenAtFields_chainMaps`: crystals on the points with a map to their outer part.
-/

noncomputable section

universe u

open CategoryTheory SSet AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry InfinityCat SatakeTheory
open LanglandsTheory LanglandsTheory.Hecke
open LanglandsTheory.Kashiwara (CutOut avoiding cutOut_avoiding_of_isReduced)
open SatakeTheory.LocalHecke (localFibre localTransport)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ σ : FactorisationOperation.{u + 1}}

/-- A map of the chains of two points as one over the operation. -/
def chainHom {w y : (localFibre hL ρ).obj} (χ : (chainMaps hL w).obj y) :
    forgetObj w ⟶ forgetObj y :=
  ⟨χ.1, IsHomLift.of_fac' _ _ _ w.2 y.2 (χ.2.trans
    ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm)⟩

variable {hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (chainBase k H X).IsHomLift f φ}
  {hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (chainBase k H X).obj b ⟶ (chainBase k H X).obj c),
    (chainBase k H X).map φ ≫ w = (chainBase k H X).map g →
      ∃! χ : b ⟶ c, (chainBase k H X).map χ = w ∧ φ ≫ χ = g}

/-- The image of a map of chains without the roots. -/
theorem operationTransport_map_chainHom (o : ρ ⟶ σ) {w y : (localFibre hL ρ).obj}
    (χ : (chainMaps hL w).obj y) :
    (operationTransport (chainBase k H X) hC hC' o).map (chainHom hL χ) =
      (forgetTransportIso (exists_isHomLift_of_leftFibrations hL) hC hC' o w).inv ≫
        chainHom hL ((chainImage hL o w).app y χ) ≫
          (forgetTransportIso (exists_isHomLift_of_leftFibrations hL) hC hC' o y).hom := by
  have hr (a : (localFibre hL ρ).obj) := transportHom_comp_forgetTransportIso
    (exists_isHomLift_of_leftFibrations hL) hC hC' o a
  have hm : transportHom (chainBase k H X) hC o (forgetObj w) ≫
      ((operationTransport (chainBase k H X) hC hC' o).map (chainHom hL χ)).1 =
        χ.1 ≫ transportHom (chainBase k H X) hC o (forgetObj y) :=
    (existsUnique_transportMap (chainBase k H X) hC hC' o (chainHom hL χ)).choose_spec.1.2
  have hi := congrArg (fun m : forgetObj _ ⟶ forgetObj _ => m.1)
    (forgetTransportIso (exists_isHomLift_of_leftFibrations hL) hC hC' o w).hom_inv_id
  refine transportObj_hom_ext hC hC' (hm.trans ?_)
  rw [← hr w, ← hr y]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.assoc _ _ _))
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (comp_chainImage hL o χ).symm)).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  exact (Category.id_comp _).symm.trans (congrArg (· ≫ _) hi.symm)

/-- Maps of images come from maps of chains when they do without the roots. -/
theorem chainImage_eq_iff (o : ρ ⟶ σ) {w y : (localFibre hL ρ).obj} (χ : (chainMaps hL w).obj y)
    (χ' : (chainMaps hL ((localTransport hL o).obj w)).obj ((localTransport hL o).obj y)) :
    (chainImage hL o w).app y χ = χ' ↔
      (operationTransport (chainBase k H X) hC hC' o).map (chainHom hL χ) =
        (forgetTransportIso (exists_isHomLift_of_leftFibrations hL) hC hC' o w).inv ≫
          chainHom hL χ' ≫
            (forgetTransportIso (exists_isHomLift_of_leftFibrations hL) hC hC' o y).hom := by
  rw [operationTransport_map_chainHom, Iso.cancel_iso_inv_left, Iso.cancel_iso_hom_right]
  exact ⟨fun h => by rw [h], fun h => Subtype.ext
    (congrArg (fun m : forgetObj _ ⟶ forgetObj _ => m.1) h)⟩

/-- **The maps of images that come from maps of chains** are cut out. -/
theorem cutOut_range_chainImage {o : ρ ⟶ σ}
    (h : HasClosedLifts (operationTransport (chainBase k H X) hC hC' o))
    {w : (localFibre hL ρ).obj} (hw : _root_.IsReduced w.1.chain.algebra) :
    CutOut (ClassicalPrestack.elementsPrestack (localFibre hL ρ)
        ((localTransport hL o).toFunctor ⋙ chainMaps hL ((localTransport hL o).obj w)))
      {a | a.2 ∈ Set.range ((chainImage hL o w).app a.1)}
      (avoiding _ {a | a.2 ∈ Set.range ((chainImage hL o w).app a.1)}) := by
  refine cutOut_avoiding_of_isReduced ?_ ?_
  · rintro ⟨y, t⟩ ⟨z, t'⟩ ⟨m, hm⟩ ⟨χ, hχ⟩
    exact ⟨(chainMaps hL w).map m χ, congr($((chainImage hL o w).naturality m) χ).trans
      ((congrArg _ hχ).trans hm)⟩
  · rintro ⟨y, t⟩ hy
    let U := operationTransport (chainBase k H X) hC hC' o
    let e (a : (localFibre hL ρ).obj) :=
      forgetTransportIso (exists_isHomLift_of_leftFibrations hL) hC hC' o a
    obtain ⟨s, hs⟩ := h (x := forgetObj w) (y := forgetObj y)
      ((e w).inv ≫ chainHom hL t ≫ (e y).hom) hw hy
    refine ⟨s, ?_⟩
    rintro ⟨z, t'⟩ ⟨m, hm⟩ hz
    refine Iff.trans ?_ (hs (forgetObj z) (forgetMap m) hz)
    have ht : chainHom hL t ≫ forgetMap ((localTransport hL o).map m) = chainHom hL t' :=
      Subtype.ext (congrArg (fun χ : (chainMaps hL ((localTransport hL o).obj w)).obj
        ((localTransport hL o).obj z) => χ.1) hm)
    have hn : ((e w).inv ≫ chainHom hL t ≫ (e y).hom) ≫ U.map (forgetMap m) =
        (e w).inv ≫ chainHom hL t' ≫ (e z).hom := by
      rw [← ht]
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)))
      exact (forgetTransportIso_naturality (exists_isHomLift_of_leftFibrations hL)
        (existsUnique_factor_of_leftFibrations hL) hC hC' o m).symm
    rw [hn]
    exact ⟨fun ⟨χ, hχ⟩ => ⟨chainHom hL χ, (chainImage_eq_iff hL o χ t').1 hχ⟩, fun ⟨f, hf⟩ =>
      ⟨⟨f.1, chainFibre_hom_operation f⟩, (chainImage_eq_iff hL o _ t').2 hf⟩⟩

end

section

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ : FactorisationOperation.{u + 1}}

include hH in
/-- **Chains with a map to their outer parts are seen at fields.** -/
theorem isSeenAtFields_chainMaps {v : (localFibre hL (outputPart ρ)).obj}
    (hv : Algebra.FiniteType k v.1.chain.algebra) (hv' : _root_.IsReduced v.1.chain.algebra) :
    IsSeenAtFields (ClassicalPrestack.elementsPrestack (localFibre hL ρ)
      ((localTransport hL (toOutputPart ρ)).toFunctor ⋙ chainMaps hL v)) := by
  refine isSeenAtFields_of_exists_hom ?_
  rintro ⟨y, t⟩ hy
  let U := operationTransport (chainBase k H X) chainBase_exists_lift chainBase_existsUnique_factor
    (toOutputPart ρ)
  let e (a : (localFibre hL ρ).obj) := forgetTransportIso (exists_isHomLift_of_leftFibrations hL)
    chainBase_exists_lift chainBase_existsUnique_factor (toOutputPart ρ) a
  let x : (sliceTotal U (forgetObj v)).obj := ⟨forgetObj y, chainHom hL t ≫ (e y).hom⟩
  obtain ⟨z, ⟨χ⟩, hz, -⟩ : ∃ z : (sliceTotal U (forgetObj v)).obj, Nonempty (z ⟶ x) ∧
      Algebra.FiniteType k z.1.1.algebra ∧ _root_.IsReduced z.1.1.algebra := by
    by_cases hρ : (FactorisationOperation.colour ρ).isHecke = true
    · exact exists_descended_slice_of_isHecke (hC := chainBase_exists_lift)
        (hC' := chainBase_existsUnique_factor) hρ (forgetObj v) hH hv hv' _ hy
    · exact exists_descended_slice_of_not_isHecke chainBase_exists_lift
        chainBase_existsUnique_factor hρ (forgetObj v) hv hv' _
  have : IsIso (ChainPoint.Hom.operation χ.1.1) := isIso_operation χ.1
  obtain ⟨B, m, g, hB, hBt, -, hgm, hg⟩ := exists_rootedChainPoint_descend
    (invertible_runDet_chainPoint (X := X) hH) (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
    (fun P _ _ _ h => (RunMul.exists_bijective_runCompositeMap hH P h).imp fun _ hm => hm.2)
    (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h') y.1 χ.1.1 hz
  let b : (localFibre hL ρ).obj := ⟨B, hB.trans z.1.2⟩
  have hm : ChainPoint.Hom.operation (RootedChainPoint.Hom.chain m) =
      eqToHom (b.2.trans y.2.symm) := by
    have h := (congrArg ChainPoint.Hom.operation hgm).trans (chainFibre_hom_operation χ.1)
    refine (cancel_epi (eqToHom hB.symm)).1 (Eq.trans ?_ (h.trans (eqToHom_trans _ _).symm))
    exact congrArg (· ≫ _) hg.symm
  let n : b ⟶ y := ⟨m, IsHomLift.of_fac' _ _ _ b.2 y.2 (hm.trans
    ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm)⟩
  let l : z.1 ⟶ forgetObj b := ⟨g, IsHomLift.of_fac' _ _ _ z.1.2 b.2 (hg.trans
    ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm)⟩
  let j : forgetObj v ⟶ forgetObj ((localTransport hL (toOutputPart ρ)).obj b) :=
    z.2 ≫ U.map l ≫ (e b).inv
  have hj : j ≫ forgetMap ((localTransport hL (toOutputPart ρ)).map n) = chainHom hL t := by
    have hn : (e b).inv ≫ forgetMap ((localTransport hL (toOutputPart ρ)).map n) =
        U.map (forgetMap n) ≫ (e y).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact forgetTransportIso_naturality (exists_isHomLift_of_leftFibrations hL)
        (existsUnique_factor_of_leftFibrations hL) chainBase_exists_lift
          chainBase_existsUnique_factor (toOutputPart ρ) n
    have hl : l ≫ forgetMap n = χ.1 := Subtype.ext hgm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) hn))).trans ?_)
    rw [← Category.assoc, ← Category.assoc, Iso.comp_inv_eq, Category.assoc, ← U.map_comp, hl]
    exact χ.2
  exact ⟨⟨b, j.1, chainFibre_hom_operation j⟩, ⟨CategoryOfElements.homMk _ _ n (Subtype.ext
    (congrArg (fun m : forgetObj _ ⟶ forgetObj _ => m.1) hj))⟩, hBt⟩

end

end MainEquivalence
