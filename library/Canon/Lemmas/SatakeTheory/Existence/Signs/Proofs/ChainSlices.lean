import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.InputImages
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.LiftCover
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.SignSlices

/-!
# The maps from a chain with roots cover those from its chain

Two chains with roots over one operation have maps between their chains, and these have images over
other operations.  A map of the chains with the roots over it at every input is a map of the chains
with roots.  So the maps from a chain with roots are a cover, for the signs at the inputs, of the
points with a map from its chain.

## Main definitions and results

* `SatakeTheory.chainMaps`: the maps from a chain, with their images `SatakeTheory.chainImage`.
* `SatakeTheory.bijective_chainImage_of_existsUnique`: when these are all maps of the images.
* `SatakeTheory.existsUnique_hom_inputs`: maps of chains with roots.
* `SatakeTheory.isSignSlice_of_chainMaps`: the cover.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.FactorisationOperation (heckeInputs)
open SatakeTheory.LocalHecke (localFibre localTransport colourIdentity toInputIdentity inputCentre)

namespace SatakeTheory

/-- One map between objects with several names. -/
theorem eqToHom_conj_comp {C : Type*} [Category* C] {a b x x' y y' : C} (f : a ⟶ b) (e₁ : x = a)
    (e₂ : b = y) (e₃ : y = y') (e₄ : x = x') (e₅ : x' = a) (e₆ : b = y') :
    (eqToHom e₁ ≫ f ≫ eqToHom e₂) ≫ eqToHom e₃ = eqToHom e₄ ≫ eqToHom e₅ ≫ f ≫ eqToHom e₆ := by
  subst e₁ e₂ e₃ e₄
  simp

section Images

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ σ : FactorisationOperation.{u + 1}}

/-- **The maps from the chain of a point** over the identity of the operation. -/
def chainMaps (w : (localFibre hL ρ).obj) : (localFibre hL ρ).obj ⥤ Type u where
  obj y := {χ : w.1.chain ⟶ y.1.chain //
    ChainPoint.Hom.operation χ = eqToHom (w.2.trans y.2.symm)}
  map m := TypeCat.ofHom fun χ => ⟨χ.1 ≫ (RootedChainPoint.toChain k H X).map m.1,
    (congrArg₂ (· ≫ ·) χ.2 (fiber_map_fst (RootedChainPoint.toBase k H X) m)).trans
      (eqToHom_trans _ _)⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun χ => Subtype.ext (Category.comp_id χ.1)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun χ => Subtype.ext (Category.assoc χ.1 _ _).symm

/-- The identity of the chain. -/
def chainMapId (w : (localFibre hL ρ).obj) : (chainMaps hL w).obj w :=
  ⟨𝟙 _, rfl⟩

/-- The map to the image over another operation. -/
@[reducible] def toImage (o : ρ ⟶ σ) (y : (localFibre hL ρ).obj) :
    y.1 ⟶ ((localTransport hL o).obj y).1 :=
  transportHom (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL) o y

/-- Maps of chains have images over other operations. -/
theorem existsUnique_chainImage (o : ρ ⟶ σ) {w y : (localFibre hL ρ).obj}
    (χ : (chainMaps hL w).obj y) :
    ∃! χ' : (chainMaps hL ((localTransport hL o).obj w)).obj ((localTransport hL o).obj y),
      (RootedChainPoint.toChain k H X).map (toImage hL o w) ≫ χ'.1 =
        χ.1 ≫ (RootedChainPoint.toChain k H X).map (toImage hL o y) := by
  have h (y : (localFibre hL ρ).obj) := map_transportHom (RootedChainPoint.toBase k H X)
    (exists_isHomLift_of_leftFibrations hL) o y
  have hm (y : (localFibre hL ρ).obj) : IsIso (RootedChainPoint.Hom.chain (toImage hL o y)).map :=
    isIso_map_transportHom (RootedChainPoint.toBase k H X)
      (exists_isHomLift_of_leftFibrations hL) o y
  obtain ⟨χ', ⟨h₁, -, h₃⟩, hu⟩ := LanglandsSpectral.ChainPoint.existsUnique_factor
    (RootedChainPoint.Hom.chain (toImage hL o w))
    (ChainPoint.Hom.comp χ.1 (RootedChainPoint.Hom.chain (toImage hL o y)))
    (eqToHom (((localTransport hL o).obj w).2.trans ((localTransport hL o).obj y).2.symm))
    (inv (RootedChainPoint.Hom.chain (toImage hL o w)).map ≫ ChainPoint.Hom.map χ.1 ≫
      (RootedChainPoint.Hom.chain (toImage hL o y)).map)
    (by
      refine (congrArg (Prod.fst · ≫ _) (h w)).trans (Eq.trans ?_
        (congrArg₂ (· ≫ Prod.fst ·) χ.2 (h y)).symm)
      exact eqToHom_conj_comp o _ _ _ _ _ _)
    (IsIso.hom_inv_id_assoc _ _)
  refine ⟨⟨χ', h₁⟩, h₃, fun χ'' h' => Subtype.ext (hu χ''.1 ⟨χ''.2, ?_, h'⟩)⟩
  exact (IsIso.eq_inv_comp _).2 (congrArg ChainPoint.Hom.map h')

/-- The maps to the images are natural, on the chains. -/
theorem toImage_naturality (o : ρ ⟶ σ) {w y : (localFibre hL ρ).obj} (n : w ⟶ y) :
    (RootedChainPoint.toChain k H X).map (toImage hL o w) ≫
        (RootedChainPoint.toChain k H X).map ((localTransport hL o).map n).1 =
      (RootedChainPoint.toChain k H X).map n.1 ≫
        (RootedChainPoint.toChain k H X).map (toImage hL o y) :=
  (Functor.map_comp _ _ _).symm.trans ((congrArg (RootedChainPoint.toChain k H X).map
    ((transportTransformation (RootedChainPoint.toBase k H X)
      (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL)
        o).naturality n).symm).trans (Functor.map_comp _ _ _))

/-- **Images of maps of chains** over another operation. -/
def chainImage (o : ρ ⟶ σ) (w : (localFibre hL ρ).obj) :
    chainMaps hL w ⟶ (localTransport hL o).toFunctor ⋙ chainMaps hL ((localTransport hL o).obj w)
    where
  app _ := TypeCat.ofHom fun χ => (existsUnique_chainImage hL o χ).choose
  naturality y z m := ConcreteCategory.hom_ext _ _ fun χ => by
    refine (existsUnique_chainImage hL o ((chainMaps hL w).map m χ)).unique
      (existsUnique_chainImage hL o ((chainMaps hL w).map m χ)).choose_spec.1 ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (existsUnique_chainImage hL o χ).choose_spec.1).trans ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (χ.1 ≫ ·) (toImage_naturality hL o m)).trans (Category.assoc _ _ _).symm

theorem comp_chainImage (o : ρ ⟶ σ) {w y : (localFibre hL ρ).obj} (χ : (chainMaps hL w).obj y) :
    (RootedChainPoint.toChain k H X).map (toImage hL o w) ≫ ((chainImage hL o w).app y χ).1 =
      χ.1 ≫ (RootedChainPoint.toChain k H X).map (toImage hL o y) :=
  (existsUnique_chainImage hL o χ).choose_spec.1

theorem chainImage_id (o : ρ ⟶ σ) (w : (localFibre hL ρ).obj) :
    (chainImage hL o w).app w (chainMapId hL w) = chainMapId hL ((localTransport hL o).obj w) :=
  (existsUnique_chainImage hL o (chainMapId hL w)).unique (comp_chainImage hL o _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The images of the maps of chains with roots. -/
theorem toChain_map_localTransport (o : ρ ⟶ σ) {w y : (localFibre hL ρ).obj} (n : w ⟶ y)
    {χ : (chainMaps hL w).obj y} (h : (RootedChainPoint.toChain k H X).map n.1 = χ.1) :
    (RootedChainPoint.toChain k H X).map ((localTransport hL o).map n).1 =
      ((chainImage hL o w).app y χ).1 :=
  congrArg Subtype.val ((existsUnique_chainImage hL o χ).unique
    (y₁ := ⟨_, fiber_map_fst (RootedChainPoint.toBase k H X) ((localTransport hL o).map n)⟩)
    ((toImage_naturality hL o n).trans (congrArg (· ≫ _) h)) (comp_chainImage hL o χ))

/-- **Maps of chains are those of their images** when maps to an image come from unique ones. -/
theorem bijective_chainImage_of_existsUnique {o : ρ ⟶ σ} {w y : (localFibre hL ρ).obj}
    (h : ∀ (φ : w.1.chain.algebra ⟶ y.1.chain.algebra)
      (g : w.1.chain ⟶ ((localTransport hL o).obj y).1.chain),
      eqToHom (w.2.trans y.2.symm) ≫ ChainPoint.Hom.operation
        ((RootedChainPoint.toChain k H X).map (toImage hL o y)) = ChainPoint.Hom.operation g →
      φ ≫ ChainPoint.Hom.map ((RootedChainPoint.toChain k H X).map (toImage hL o y)) =
        ChainPoint.Hom.map g → ∃! χ : w.1.chain ⟶ y.1.chain,
          ChainPoint.Hom.operation χ = eqToHom (w.2.trans y.2.symm) ∧ ChainPoint.Hom.map χ = φ ∧
            χ ≫ (RootedChainPoint.toChain k H X).map (toImage hL o y) = g) :
    Function.Bijective ((chainImage hL o w).app y) := by
  have h' (y : (localFibre hL ρ).obj) := map_transportHom (RootedChainPoint.toBase k H X)
    (exists_isHomLift_of_leftFibrations hL) o y
  let u (y : (localFibre hL ρ).obj) : y.1.chain ⟶ ((localTransport hL o).obj y).1.chain :=
    (RootedChainPoint.toChain k H X).map (toImage hL o y)
  have hm : IsIso (RootedChainPoint.Hom.chain (toImage hL o y)).map := isIso_map_transportHom
    (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL) o y
  refine (Function.bijective_iff_existsUnique _).2 fun χ' => ?_
  obtain ⟨χ, ⟨h₁, -, h₃⟩, hu⟩ := h (ChainPoint.Hom.map (u w ≫ χ'.1) ≫
    inv (RootedChainPoint.Hom.chain (toImage hL o y)).map) (u w ≫ χ'.1) (by
      refine Eq.trans ?_ (congrArg₂ (Prod.fst · ≫ ·) (h' w) χ'.2).symm
      refine (congrArg (_ ≫ Prod.fst ·) (h' y)).trans ?_
      exact (eqToHom_conj_comp o _ _ _ _ _ _).symm)
    ((IsIso.eq_comp_inv (RootedChainPoint.Hom.chain (toImage hL o y)).map).1 rfl)
  refine ⟨⟨χ, h₁⟩, (existsUnique_chainImage hL o ⟨χ, h₁⟩).unique (comp_chainImage hL o _) h₃.symm,
    fun χ'' h' => ?_⟩
  have e : χ''.1 ≫ u y = u w ≫ χ'.1 := h' ▸ (comp_chainImage hL o χ'').symm
  exact Subtype.ext (hu χ''.1 ⟨χ''.2, (IsIso.eq_comp_inv _).2 (congrArg ChainPoint.Hom.map e), e⟩)

end Images

section Lifts

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] [IsAlgClosed k] [CharZero k]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ : FactorisationOperation.{u + 1}}

include hH in
/-- **Maps of chains with roots** are maps of the chains with maps of the roots at the inputs. -/
theorem existsUnique_hom_inputs {w y : (localFibre hL ρ).obj} (χ : (chainMaps hL w).obj y)
    (t : ∀ a, (inputImage hL a).obj w ⟶ (inputImage hL a).obj y)
    (ht : ∀ a, (RootedChainPoint.toChain k H X).map (t a) =
      ((chainImage hL (toInputPart a) w).app y χ).1) :
    ∃! n : w ⟶ y, (RootedChainPoint.toChain k H X).map n.1 = χ.1 ∧
      ∀ a, (inputImage hL a).map n = t a := by
  let F := RootedChainPoint.toChain k H X
  obtain ⟨n, ⟨hn, hn'⟩, hu⟩ := (areInputParts_toInputImage hL y).existsUnique_hom hH χ.1
    (fun a => (toInputImage hL a).app w ≫ t a) fun a =>
      ((F.map_comp _ _).trans ((congrArg (_ ≫ ·) (ht a)).trans
        (comp_chainImage hL (toInputPart a) χ))).symm
  let n' : w ⟶ y := ⟨n, IsHomLift.of_fac' _ _ _ w.2 y.2
    ((congrArg ChainPoint.Hom.operation hn).trans (χ.2.trans
      ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm))⟩
  refine ⟨n', ⟨hn, fun a => ?_⟩, fun m hm => Functor.Fiber.hom_ext (hu m.1 ⟨hm.1, fun a => ?_⟩)⟩
  · exact (factorsUniquely_toChain hH ((toInputImage hL a).app w) (n ≫ (toInputImage hL a).app y)
      (F.map (t a)) ((F.map_comp _ _).symm.trans (congrArg F.map (hn' a).symm))).unique
        ⟨(toChain_map_localTransport hL (toInputPart a) n' hn).trans (ht a).symm,
          ((toInputImage hL a).naturality n').symm⟩ ⟨rfl, (hn' a).symm⟩
  · exact ((toInputImage hL a).naturality m).trans (congrArg (_ ≫ ·) (hm.2 a))

variable {hL} {w : (localFibre hL ρ).obj} {G : (localFibre hL ρ).obj ⥤ Type u}
  (χ : G ⟶ chainMaps hL w)

/-- The maps of the chains over an input at the points with a map of chains. -/
def inputChainMaps (a : heckeInputs ρ) :
    (Functor.const (ClassicalPrestack.elementsPrestack (localFibre hL ρ) G).obj).obj
        ((inputImage hL a).obj w) ⋙ RootedChainPoint.toChain k H X ⟶
      (CategoryOfElements.π G ⋙ inputImage hL a) ⋙ RootedChainPoint.toChain k H X where
  app y := ((chainImage hL (toInputPart a) w).app y.1 (χ.app y.1 y.2)).1
  naturality y z φ := by
    have h : (chainImage hL (toInputPart a) w).app z.1 (χ.app z.1 z.2) =
        ((localTransport hL (toInputPart a)).toFunctor ⋙ chainMaps hL _).map φ.1
          ((chainImage hL (toInputPart a) w).app y.1 (χ.app y.1 y.2)) := by
      rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, φ.2]
    exact (Category.id_comp _).trans (congrArg Subtype.val h)

variable (hχ : ∀ y, Function.Injective (χ.app y)) {g : G.obj w} (hg : χ.app w g = chainMapId hL w)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
include hg in
/-- The map of chains of the image of the identity. -/
theorem chainMaps_app_map {y : (localFibre hL ρ).obj} (m : w ⟶ y) :
    (χ.app y (G.map m g)).1 = (RootedChainPoint.toChain k H X).map m.1 := by
  rw [NatTrans.naturality_apply, hg]
  exact Category.id_comp _

/-- The maps of the roots at an input over the maps of chains. -/
@[reducible] def inputRootMaps (a : heckeInputs ρ) :
    (ClassicalPrestack.elementsPrestack (localFibre hL ρ) G).obj ⥤ Type u :=
  liftMaps (inputChainMaps χ a) (factorsUniquely_toChain hH)

/-- Those of the maps of chains with roots. -/
def sliceRootMap (a : heckeInputs ρ) (c : (sliceBase w).obj) :
    (inputRootMaps hH χ a).obj ((sliceElements G g).obj c) :=
  ⟨(inputImage hL a).map c.2,
    toChain_map_localTransport hL (toInputPart a) c.2 (chainMaps_app_map χ hg c.2).symm⟩

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
include hχ in
/-- The signs do nothing to maps of chains. -/
theorem map_inputCentre_eq (a : heckeInputs ρ) (y : (localFibre hL ρ).obj) (t : G.obj y) :
    G.map ((inputCentre hL a.2.1).1.app y) t = t :=
  hχ y (by
    rw [NatTrans.naturality_apply]
    exact Subtype.ext (Category.comp_id _))

theorem map_sliceRootMap_eq_iff {a : heckeInputs ρ} {c : (sliceBase w).obj}
    {y : (ClassicalPrestack.elementsPrestack (localFibre hL ρ) G).obj}
    (φ : (sliceElements G g).obj c ⟶ y) (t : (inputRootMaps hH χ a).obj y) :
    (inputRootMaps hH χ a).map φ (sliceRootMap hH χ hg a c) = t ↔
      (inputImage hL a).map (c.2 ≫ φ.1) = t.1 := by
  have h := (sliceRootMap hH χ hg a c).comp_map (factorsUniquely_toChain hH) φ
  have h' : ((inputRootMaps hH χ a).map φ (sliceRootMap hH χ hg a c)).1 =
      (inputImage hL a).map (c.2 ≫ φ.1) :=
    (Category.id_comp _).symm.trans (h.trans ((inputImage hL a).map_comp _ _).symm)
  rw [← h']
  exact Subtype.ext_iff

include hχ hg in
/-- **The maps from a chain with roots are a cover** of the points with a map from its chain. -/
theorem isSignCover_of_chainMaps : IsSignCover
    (fun a : heckeInputs ρ => elementsCentre (inputCentre hL a.2.1) G (map_inputCentre_eq χ hχ a))
    (inputRootMaps hH χ) (sliceElements G g) (sliceRootMap hH χ hg) where
  mul_self a := Subtype.ext (NatTrans.ext (funext fun y => CategoryOfElements.ext _ _ _
    (congrArg (fun γ : (localFibre hL ρ).baseCenter => γ.1.app y.1)
      (LocalHecke.inputCentre_mul_self hL a.2.1))))
  isDoubleCover a := isDoubleCover_liftMaps hH _
    (Functor.isoWhiskerLeft (CategoryOfElements.π G) (inputAlgebra hL a)) (fun _ => rfl)
    (fun y => isNegation_inputImage hL a y.1) fun _ => subsingleton_rootSet_inputImage hL a w
  map_eq h y t := by
    refine (LiftMap.eq_map (factorsUniquely_toChain hH) t _ ?_).symm
    exact (Category.id_comp t.1).trans ((Category.comp_id t.1).symm.trans
      (congrArg (t.1 ≫ ·) (inputImage_map_inputCentre hL h y.1).symm))
  map_section {c d} ψ a := (map_sliceRootMap_eq_iff hH χ hg ((sliceElements G g).map ψ) _).2
    (congrArg (inputImage hL a).map ψ.2)
  existsUnique_map {c d} φ h := by
    have e : c.2 ≫ φ.1 = d.2 := by
      refine (existsUnique_hom_inputs hH hL (χ.app _ (G.map d.2 g)) _ fun a =>
        (sliceRootMap hH χ hg a d).2).unique
          ⟨?_, fun a => (map_sliceRootMap_eq_iff hH χ hg φ _).1 (h a)⟩
          ⟨(chainMaps_app_map χ hg d.2).symm, fun _ => rfl⟩
      exact (chainMaps_app_map χ hg (c.2 ≫ φ.1)).symm.trans (congrArg (fun t => (χ.app _ t).1)
        ((Functor.map_comp_apply G c.2 φ.1 g).trans φ.2))
    exact ⟨CategoryOfElements.homMk _ _ φ.1 e, CategoryOfElements.ext _ _ _ rfl,
      fun ψ h' => CategoryOfElements.ext _ _ _ (congrArg Subtype.val h' : ψ.1 = φ.1)⟩
  exists_map y t := by
    obtain ⟨n, ⟨hn, hn'⟩, -⟩ := existsUnique_hom_inputs hH hL (χ.app y.1 y.2)
      (fun a => (t a).1) fun a => (t a).2
    have hy : G.map n g = y.2 := hχ _ (Subtype.ext ((chainMaps_app_map χ hg n).trans hn))
    let m : (sliceElements G g).obj ⟨y.1, n⟩ ⟶ y :=
      CategoryOfElements.homMk _ _ (𝟙 y.1) ((Functor.map_id_apply G y.1 _).trans hy)
    exact ⟨⟨y.1, n⟩, m, fun a => (map_sliceRootMap_eq_iff hH χ hg m (t a)).2
      ((congrArg (inputImage hL a).map (Category.comp_id n)).trans (hn' a))⟩

include hH hχ hg in
/-- The cover is one for the signs at all inputs. -/
theorem isSignSlice_of_chainMaps :
    IsSignSlice (fun a : heckeInputs ρ => inputCentre hL a.2.1) G g :=
  ⟨map_inputCentre_eq χ hχ, _, _, isSignCover_of_chainMaps hH χ hχ hg⟩

end Lifts

end SatakeTheory

end
