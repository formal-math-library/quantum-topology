import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.ChainBase
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.Charts
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.InputImages
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.RootCover
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.SeveralSigns

/-!
# Crystals negated at every step on chains without roots

Let a functor add square roots of the relative determinants to the chains of modifications with a
property.  A chain over an operation with any roots has, at each input, the isomorphisms from the
added root to the given one.  These are double covers for the changes of sign at the inputs, and the
chains without roots are their elements.  So the crystals that every change of sign negates are the
crystals on the chains without roots.

## Main definitions and results

* `SatakeTheory.withRoots`: the chains over an operation with the roots that the functor adds.
* `SatakeTheory.isSignCover_withRoots`: they are a cover for the signs of the inputs.
* `SatakeTheory.isEquivalence_hoPullback_addRoots`: negated crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.FactorisationOperation (heckeInputs)
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι)
open SatakeTheory.OneLabel (chainsOver HoldsSmoothLocally exists_smooth_map
  isEquivalence_dmodPullback_restrictPointsι)
open LanglandsTheory.Hecke (forgetRoots)
open SatakeTheory.LocalHecke (localFibre localTransport colourIdentity toInputIdentity inputCentre)

namespace SatakeTheory

/-- Images of maps between lifts may be checked after a map. -/
theorem LiftMap.eq_map_of_comp {R C D : Type*} [Category* R] [Category* C] [Category* D]
    {q : R ⥤ C} {K T : D ⥤ R} {e : K ⋙ q ⟶ T ⋙ q} (hq : FactorsUniquely q) {d d' : D}
    (s : LiftMap e d) (φ : d ⟶ d') {t : LiftMap e d'} {a : R} (m : a ⟶ K.obj d)
    (h : m ≫ K.map φ ≫ t.1 = m ≫ s.1 ≫ T.map φ) : t = s.map hq φ :=
  s.eq_map hq φ ((hq m _ _ (q.map_comp m (s.1 ≫ T.map φ)).symm).unique ⟨by
    rw [q.map_comp, q.map_comp, t.2, s.2]
    exact e.naturality φ, h⟩ ⟨rfl, rfl⟩)

/-- The image of a map over another one lies over it, also if its ends are equal to others. -/
theorem isHomLift_map {A B C : Type*} [Category* A] [Category* B] [Category* C] {p : A ⥤ B}
    {q : B ⥤ C} {R S : C} {f : R ⟶ S} {a b : A} {φ : a ⟶ b} (h : (p ⋙ q).IsHomLift f φ) {x y : B}
    {e : x = p.obj a} {e' : p.obj b = y} {ψ : x ⟶ y} (hψ : ψ = eqToHom e ≫ p.map φ ≫ eqToHom e') :
    q.IsHomLift f ψ := by
  subst hψ e e'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact IsHomLift.of_fac' q f _ (IsHomLift.domain_eq (p ⋙ q) f φ)
    (IsHomLift.codomain_eq (p ⋙ q) f φ) (IsHomLift.fac' (p ⋙ q) f φ)

/-- A property that holds smooth locally does so after a morphism. -/
theorem holdsSmoothLocally_inverseImage {k : Type u} [CommRing k] {O W : ClassicalPrestack k}
    {P : ObjectProperty W.obj} (hP : ∀ {a b : W.obj}, (a ⟶ b) → P a → P b)
    (h : HoldsSmoothLocally P) (q : O.toBasedCategory ⥤ᵇ W.toBasedCategory) :
    HoldsSmoothLocally fun x => P (q.obj x) := by
  obtain ⟨⟨C, _, p⟩, hl, hc⟩ := O
  obtain ⟨F, hF⟩ := q
  change C ⥤ W.obj at F
  change F ⋙ W.p = p at hF
  subst hF
  intro x s
  obtain ⟨b, m, hb, hm, s', hs'⟩ := h (F.obj x) s
  obtain ⟨y, μ, e, hμ, hsm, hs⟩ := exists_smooth_map x (W.p.map m) hm s'
  obtain ⟨θ, -, -⟩ := W.existsUnique_factor m (F.map μ) (eqToHom e) hμ.symm
  exact ⟨y, μ, hP θ hb, hsm, hs' ▸ hs⟩

/-- An operation, or the identity of one of its inputs. -/
def IsInputPart (ρ σ : FactorisationOperation.{u + 1}) : Prop :=
  σ = ρ ∨ ∃ a : heckeInputs ρ, σ = colourIdentity ρ.src a.1

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {G : ObjectProperty (ChainPoint.{u, u + 1} X (hopfGroup k H))}
  {ρ : FactorisationOperation.{u + 1}}
  (hG : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)}, (A ⟶ B) → IsInputPart ρ B.operation →
    G A → G B)

include hG in
/-- Morphisms of chains with roots keep a property of chains. -/
theorem chain_of_hom {y z : (localFibre hL ρ).obj} (φ : y ⟶ z) (h : G y.1.chain) : G z.1.chain :=
  hG ((RootedChainPoint.toChain k H X).map φ.1) (.inl z.2) h

/-- The chains with roots over an operation whose chain has a property. -/
@[reducible] def rootedWith : ClassicalPrestack k :=
  restrictPoints (localFibre hL ρ) (fun y => G y.1.chain) (chain_of_hom hL hG)

/-- The chains over an operation with a property. -/
@[reducible] def chainsWith : ClassicalPrestack k :=
  restrictPoints (chainsOver k H X ρ) (fun c => G c.1) fun {_ b} φ => hG φ.1 (.inl b.2)

/-- The chains with roots over an operation, whose chain has the property. -/
@[reducible] def rootedPoint : (rootedWith hL hG).obj ⥤ RootedChainPoint.{u, u + 1} k H X :=
  ObjectProperty.ι _ ⋙ Functor.Fiber.fiberInclusion

/-- The chains over an input. -/
@[reducible]
def imageWith (a : heckeInputs ρ) : (rootedWith hL hG).obj ⥤ RootedChainPoint.{u, u + 1} k H X :=
  ObjectProperty.ι _ ⋙ inputImage hL a

/-- The map to the chain over an input. -/
@[reducible] def toImageWith (a : heckeInputs ρ) : rootedPoint hL hG ⟶ imageWith hL hG a :=
  Functor.whiskerLeft _ (toInputImage hL a)

/-- The change of the sign at an input. -/
@[reducible] def stepSign (a : heckeInputs ρ) : (rootedWith hL hG).baseCenter :=
  restrictCentre (chain_of_hom hL hG) (inputCentre hL a.2.1)

variable (ρ) in
/-- The crystals on the chains with roots that the changes of the signs at all inputs negate. -/
def negatedAtInputs [CharZero k] : ObjectProperty (HoCrystals (localFibre hL ρ)) := fun M =>
  ∀ a : heckeInputs ρ, negatedCrystals ((localFibre hL ρ).hoCentre (inputCentre hL a.2.1)) M

section Section

variable {κ : G.FullSubcategory ⥤ RootedChainPoint.{u, u + 1} k H X}
  (hκ : κ ⋙ RootedChainPoint.toChain k H X = G.ι)

/-- The chains over an operation with the property. -/
@[reducible] def chainWith : (chainsWith hG).obj ⥤ G.FullSubcategory :=
  G.lift (ObjectProperty.ι _ ⋙ Functor.Fiber.fiberInclusion) fun c => c.property

include hκ in
theorem chainWith_comp_operation : (chainWith hG ⋙ κ) ⋙ RootedChainPoint.toBase k H X ⋙
    CategoryTheory.Prod.fst _ _ = (Functor.const _).obj ρ :=
  (congrArg (fun F => chainWith hG ⋙ F ⋙ ChainPoint.toOperation) hκ).trans
    (congrArg (fun F => (ObjectProperty.ι fun c : (chainsOver k H X ρ).obj => G c.1) ⋙ F)
      Functor.Fiber.fiberInclusion_comp_eq_const)

/-- **The section**: chains with the roots that it adds. -/
def withRoots : (chainsWith hG).toBasedCategory ⥤ᵇ (rootedWith hL hG).toBasedCategory where
  toFunctor := ObjectProperty.lift _
    (Functor.Fiber.inducedFunctor (chainWith_comp_operation hG (ρ := ρ) hκ)) fun c =>
      (congrArg G (CategoryTheory.Functor.congr_obj hκ ((chainWith hG).obj c))).mpr c.property
  w := congrArg (fun F => chainWith hG ⋙ F ⋙ ChainPoint.toAlgebra) hκ

/-- The chains over the inputs have the property. -/
theorem chain_imageWith (a : heckeInputs ρ) (y : (rootedWith hL hG).obj) :
    G ((imageWith hL hG a).obj y).chain :=
  hG ((RootedChainPoint.toChain k H X).map ((toImageWith hL hG a).app y))
    (.inr ⟨a, operation_inputImage hL a y.obj⟩) y.property

/-- The chains over an input, as objects with the property. -/
@[reducible] def inputChain (a : heckeInputs ρ) : (rootedWith hL hG).obj ⥤ G.FullSubcategory :=
  G.lift (imageWith hL hG a ⋙ RootedChainPoint.toChain k H X) (chain_imageWith hL hG a)

/-- The map to the chain over an input, with the roots of the section. -/
def toInputChain (a : heckeInputs ρ) (c : (chainsWith hG).obj) :
    (chainWith hG).obj c ⟶ (inputChain hL hG a).obj ((withRoots hL hG hκ).obj c) :=
  G.homMk ((eqToIso hκ).inv.app ((chainWith hG).obj c) ≫
    (RootedChainPoint.toChain k H X).map
      ((toImageWith hL hG a).app ((withRoots hL hG hκ).obj c)))

/-- The maps to the chains over an input follow those of chains with roots. -/
theorem toInputChain_comp (a : heckeInputs ρ) {c : (chainsWith hG).obj}
    {y : (rootedWith hL hG).obj} (φ : (withRoots hL hG hκ).obj c ⟶ y)
    (u : ((chainWith hG).obj c).obj ⟶
      (RootedChainPoint.toChain k H X).obj ((rootedPoint hL hG).obj y))
    (hu : (eqToIso hκ).hom.app ((chainWith hG).obj c) ≫ u =
      (RootedChainPoint.toChain k H X).map ((rootedPoint hL hG).map φ)) :
    (toInputChain hL hG hκ a c ≫ (inputChain hL hG a).map φ).hom =
      u ≫ (RootedChainPoint.toChain k H X).map ((toImageWith hL hG a).app y) := by
  have h := congrArg (RootedChainPoint.toChain k H X).map ((toImageWith hL hG a).naturality φ)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h.symm).trans
    ((congrArg (fun v => _ ≫ v ≫ _) hu.symm).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      (Iso.inv_hom_id_app_assoc _ _ _))))

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

/-- The isomorphisms of the root over an input with that of the section. -/
@[reducible] def stepRoots (a : heckeInputs ρ) : (rootedWith hL hG).obj ⥤ Type u :=
  canonicalRoots hH (eqToIso hκ) (imageWith hL hG a) (chain_imageWith hL hG a)

theorem isDoubleCover_stepRoots (a : heckeInputs ρ) :
    IsDoubleCover (stepSign hL hG a) (stepRoots hL hG hκ hH a) :=
  isDoubleCover_canonicalRoots hH (eqToIso hκ) (imageWith hL hG a) (chain_imageWith hL hG a)
    (Functor.isoWhiskerLeft _ (inputAlgebra hL a)) fun y => isNegation_inputImage hL a y.obj

include hH in
theorem exists_sectionRoot (a : heckeInputs ρ) (c : (chainsWith hG).obj) :
    ∃ s : (stepRoots hL hG hκ hH a).obj ((withRoots hL hG hκ).obj c),
      κ.map (toInputChain hL hG hκ a c) ≫ s.1 =
        (toImageWith hL hG a).app ((withRoots hL hG hκ).obj c) := by
  obtain ⟨s, ⟨h, h'⟩, -⟩ := factorsUniquely_toChain hH (κ.map (toInputChain hL hG hκ a c))
    ((toImageWith hL hG a).app ((withRoots hL hG hκ).obj c)) ((eqToIso hκ).hom.app _) (by
      refine ((eqToIso hκ).hom.naturality (toInputChain hL hG hκ a c)).trans ?_
      exact (eqToIso hκ).hom_inv_id_app_assoc _ _)
  exact ⟨⟨s, h⟩, h'⟩

/-- The root of the section over an input. -/
def sectionRoot (a : heckeInputs ρ) (c : (chainsWith hG).obj) :
    (stepRoots hL hG hκ hH a).obj ((withRoots hL hG hκ).obj c) :=
  (exists_sectionRoot hL hG hκ hH a c).choose

theorem map_comp_sectionRoot (a : heckeInputs ρ) (c : (chainsWith hG).obj) :
    κ.map (toInputChain hL hG hκ a c) ≫ (sectionRoot hL hG hκ hH a c).1 =
      (toImageWith hL hG a).app ((withRoots hL hG hκ).obj c) :=
  (exists_sectionRoot hL hG hκ hH a c).choose_spec

variable {hL hG hκ hH} in
/-- The image of the root of the section over an input. -/
theorem map_sectionRoot_eq_iff {a : heckeInputs ρ} {c : (chainsWith hG).obj}
    {y : (rootedWith hL hG).obj} {φ : (withRoots hL hG hκ).obj c ⟶ y}
    {t : (stepRoots hL hG hκ hH a).obj y} {u : ((chainWith hG).obj c).obj ⟶
      (RootedChainPoint.toChain k H X).obj ((rootedPoint hL hG).obj y)}
    (hu : (eqToIso hκ).hom.app ((chainWith hG).obj c) ≫ u =
      (RootedChainPoint.toChain k H X).map ((rootedPoint hL hG).map φ))
    {v : (chainWith hG).obj c ⟶ (inputChain hL hG a).obj y}
    (hv : v.hom = u ≫ (RootedChainPoint.toChain k H X).map ((toImageWith hL hG a).app y)) :
    (stepRoots hL hG hκ hH a).map φ (sectionRoot hL hG hκ hH a c) = t ↔
      κ.map v ≫ t.1 = (rootedPoint hL hG).map φ ≫ (toImageWith hL hG a).app y := by
  have hq := factorsUniquely_toChain.{u, u + 1} (X := X) hH
  have h : κ.map v = κ.map (toInputChain hL hG hκ a c) ≫ κ.map ((inputChain hL hG a).map φ) :=
    (congrArg κ.map (ObjectProperty.hom_ext _
      (hv.trans (toInputChain_comp hL hG hκ a φ u hu).symm))).trans (κ.map_comp _ _)
  have h' : (rootedPoint hL hG).map φ ≫ (toImageWith hL hG a).app y =
      κ.map (toInputChain hL hG hκ a c) ≫ (sectionRoot hL hG hκ hH a c).1 ≫
        (imageWith hL hG a).map φ :=
    ((toImageWith hL hG a).naturality φ).trans ((congrArg (· ≫ _)
      (map_comp_sectionRoot hL hG hκ hH a c).symm).trans (Category.assoc _ _ _))
  rw [h, h', Category.assoc]
  constructor
  · rintro rfl
    exact congrArg (_ ≫ ·) ((sectionRoot hL hG hκ hH a c).comp_map hq φ)
  · exact fun e => (LiftMap.eq_map_of_comp hq _ φ _ e).symm

variable {hL hG hκ hH} in
theorem map_sectionRoot_eq_sectionRoot_iff {a : heckeInputs ρ} {c d : (chainsWith hG).obj}
    {φ : (withRoots hL hG hκ).obj c ⟶ (withRoots hL hG hκ).obj d} {ψ : c ⟶ d}
    (h : (RootedChainPoint.toChain k H X).map (κ.map ((chainWith hG).map ψ)) =
      (RootedChainPoint.toChain k H X).map ((rootedPoint hL hG).map φ)) :
    (stepRoots hL hG hκ hH a).map φ (sectionRoot hL hG hκ hH a c) = sectionRoot hL hG hκ hH a d ↔
      κ.map ((chainWith hG).map ψ) ≫
          (toImageWith hL hG a).app ((withRoots hL hG hκ).obj d) =
        (rootedPoint hL hG).map φ ≫ (toImageWith hL hG a).app _ := by
  refine (map_sectionRoot_eq_iff (φ := φ) (t := sectionRoot hL hG hκ hH a d)
    (u := ((chainWith hG).map ψ).hom ≫ (eqToIso hκ).inv.app ((chainWith hG).obj d))
    (Eq.trans ?_ h) (v := (chainWith hG).map ψ ≫ toInputChain hL hG hκ a d)
    (Category.assoc _ _ _).symm).trans (Eq.congr_left ?_)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((eqToIso hκ).hom.naturality
      ((chainWith hG).map ψ)).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) ((eqToIso hκ).hom_inv_id_app _)).trans (Category.comp_id _))))
  · rw [κ.map_comp, Category.assoc, map_comp_sectionRoot]

/-- **The chains without roots are a cover** of those with roots. -/
theorem isSignCover_withRoots : IsSignCover (stepSign hL hG) (stepRoots hL hG hκ hH)
    (withRoots hL hG hκ) (sectionRoot hL hG hκ hH) where
  mul_self a := by
    rw [← map_mul, LocalHecke.inputCentre_mul_self, map_one]
  isDoubleCover a := isDoubleCover_stepRoots hL hG hκ hH a
  map_eq {a b} h y t := by
    refine (LiftMap.eq_map (factorsUniquely_toChain hH) t _ ?_).symm
    have hT := inputImage_map_inputCentre hL h y.obj
    refine Eq.trans (congrArg (· ≫ t.1) ?_) ((Category.id_comp t.1).trans
      ((Category.comp_id t.1).symm.trans (congrArg (t.1 ≫ ·) hT.symm)))
    exact (congrArg κ.map (ObjectProperty.hom_ext _ ((congrArg (RootedChainPoint.toChain k H X).map
      hT).trans (CategoryTheory.Functor.map_id _ _)))).trans (κ.map_id _)
  map_section {c d} ψ a := (map_sectionRoot_eq_sectionRoot_iff (ψ := ψ) rfl).2 rfl
  existsUnique_map {c d} φ h := by
    let φ₀ := (rootedPoint hL hG).map φ
    let ψ₀ : c.obj.1 ⟶ d.obj.1 := (eqToIso hκ).inv.app ((chainWith hG).obj c) ≫
      (RootedChainPoint.toChain k H X).map φ₀ ≫ (eqToIso hκ).hom.app ((chainWith hG).obj d)
    let ψ : c ⟶ d := ObjectProperty.homMk ⟨ψ₀, isHomLift_map (p := RootedChainPoint.toChain k H X)
      (q := chainBase k H X ⋙ CategoryTheory.Prod.fst _ _)
      (φ := φ₀) φ.hom.2
        (congrArg₂ (fun a b => a ≫ _ ≫ b) (eqToHom_app hκ.symm _) (eqToHom_app hκ _))⟩
    have hψ : (RootedChainPoint.toChain k H X).map (κ.map ((chainWith hG).map ψ)) =
        (RootedChainPoint.toChain k H X).map φ₀ :=
      (cancel_mono ((eqToIso hκ).hom.app ((chainWith hG).obj d))).1
        (((eqToIso hκ).hom.naturality ((chainWith hG).map ψ)).trans
          (Iso.hom_inv_id_app_assoc _ _ _))
    refine ⟨ψ, ObjectProperty.hom_ext _ (Functor.Fiber.hom_ext ?_), fun ψ' h' => ?_⟩
    · refine ((areInputParts_toInputImage hL ((withRoots hL hG hκ).obj d).obj).existsUnique_hom hH
        ((RootedChainPoint.toChain k H X).map φ₀) (fun a => φ₀ ≫ (toImageWith hL hG a).app _)
        fun _ => rfl).unique ⟨hψ, fun a => ?_⟩ ⟨rfl, fun _ => rfl⟩
      exact (map_sectionRoot_eq_sectionRoot_iff hψ).1 (h a)
    · refine ObjectProperty.hom_ext _ (Functor.Fiber.hom_ext
        (((eqToIso hκ).inv_hom_id_app_assoc _ _).symm.trans (congrArg (_ ≫ ·)
          (((eqToIso hκ).hom.naturality ((chainWith hG).map ψ')).symm.trans (congrArg (fun φ =>
            (RootedChainPoint.toChain k H X).map ((rootedPoint hL hG).map φ) ≫
              (eqToIso hκ).hom.app ((chainWith hG).obj d)) h')))))
  exists_map y t := by
    let c : (chainsWith hG).obj := ⟨⟨y.obj.1.chain, y.obj.2⟩, y.property⟩
    let v (a : heckeInputs ρ) : (chainWith hG).obj c ⟶ (inputChain hL hG a).obj y :=
      ObjectProperty.homMk ((RootedChainPoint.toChain k H X).map ((toImageWith hL hG a).app y))
    obtain ⟨m₀, ⟨hm, hm'⟩, -⟩ := (areInputParts_toInputImage hL y.obj).existsUnique_hom hH
      (A := κ.obj ((chainWith hG).obj c)) ((eqToIso hκ).hom.app ((chainWith hG).obj c))
      (fun a => κ.map (v a) ≫ (t a).1) fun a => by
        have h : (RootedChainPoint.toChain k H X).map (κ.map (v a) ≫ (t a).1) = _ :=
          CategoryTheory.Functor.map_comp _ _ _
        exact ((eqToIso hκ).hom.naturality (v a)).symm.trans
          ((congrArg (_ ≫ ·) (t a).2.symm).trans h.symm)
    let m : (withRoots hL hG hκ).obj c ⟶ y := ObjectProperty.homMk ⟨m₀, by
      refine IsHomLift.of_fac' _ _ _ ((withRoots hL hG hκ).obj c).obj.2 y.obj.2 ?_
      refine (congrArg (chainBase k H X ⋙ CategoryTheory.Prod.fst _ _).map
        (hm.trans (eqToHom_app hκ _))).trans ((eqToHom_map _ _).trans ?_)
      exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm⟩
    refine ⟨c, m, fun a => (map_sectionRoot_eq_iff (φ := m) (t := t a) (u := 𝟙 _) ?_ (v := v a)
      (Category.id_comp _).symm).2 (hm' a).symm⟩
    exact (Category.comp_id _).trans hm.symm

/-- The chains without roots, with the roots that the functor adds, among all chains with roots. -/
@[reducible] def addRoots : (chainsWith hG).toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory :=
  (withRoots hL hG hκ).comp
    (restrictPointsι (localFibre hL ρ) (fun y => G y.1.chain) (chain_of_hom hL hG))

include hH in
/-- **Crystals that are negated at every step** are the crystals on the chains without roots. -/
theorem isEquivalence_hoPullback_addRoots
    (h : HoldsSmoothLocally (X := chainsOver k H X ρ) fun c => G c.1) :
    ((negatedAtInputs hL ρ).ι ⋙ hoPullback (addRoots hL hG hκ)).IsEquivalence := by
  let ι := restrictPointsι (localFibre hL ρ) (fun y => G y.1.chain) (chain_of_hom hL hG)
  have := (Prestack.isStableCategory_qcoh (localFibre hL ρ).deRham).quasicategory
  have := (Prestack.isStableCategory_qcoh (rootedWith hL hG).deRham).quasicategory
  have h' : HoldsSmoothLocally (X := localFibre hL ρ) fun y => G y.1.chain :=
    holdsSmoothLocally_inverseImage (W := chainsOver k H X ρ) (P := fun c => G c.1)
      (fun {_ b} φ => hG φ.1 (.inl b.2)) h (forgetRoots (exists_isHomLift_of_leftFibrations hL)
        (existsUnique_factor_of_leftFibrations hL) chainBase_exists_lift
        chainBase_existsUnique_factor ρ)
  have hι : (hoPullback ι).IsEquivalence := InfinityCat.isEquivalence_hoFunctor_map
    (isEquivalence_dmodPullback_restrictPointsι (chain_of_hom hL hG) h')
  have hS := isSignCover_withRoots hL hG hκ hH
  rw [← hoPullback_comp]
  refine isEquivalence_ι_comp (fun {M N} hM hN => ?_) fun N => ?_
  · exact (hS.bijective_map (fun a => negatedCrystals_hoPullback ι (fun _ => rfl) (hM a)) fun a =>
      negatedCrystals_hoPullback ι (fun _ => rfl) (hN a)).comp
        ((Functor.FullyFaithful.ofFullyFaithful (hoPullback ι)).map_bijective M N)
  · obtain ⟨L, hL', ⟨e⟩⟩ := hS.exists_iso N
    let i := (hoPullback ι).objObjPreimageIso L
    exact ⟨_, fun a => negatedCrystals_of_hoPullback ι (fun _ => rfl) (hoPullback ι).map_injective
      ((negatedCrystals _).prop_of_iso i.symm (hL' a)),
      ⟨(hoPullback (withRoots hL hG hκ)).mapIso i ≪≫ e⟩⟩

end Section

end SatakeTheory

end
