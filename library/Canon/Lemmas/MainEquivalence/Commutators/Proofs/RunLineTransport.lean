import Canon.Lemmas.MainEquivalence.Commutators.Proofs.JoinedCrystals
import Canon.Lemmas.MainEquivalence.Lines.Proofs.LineClass

/-!
# Relative determinants and transport of chains

A map of operations maps the chains with roots over the one to those over the other.  The relative
determinants of a run are the inverse images of those of the run over it, so their classes are
equal.

## Main definitions and results

* `LanglandsStatement.StackLine.isoPullback`: when a line is the inverse image of another.
* `SatakeTheory.MainEquivalence.runLineIso`: the relative determinants of a run are an inverse image.
* `SatakeTheory.MainEquivalence.lineClass_rootedRunLine`: their classes are equal.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement SSet DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral SatakeTheory.LocalHecke LanglandsTheory.Hecke

namespace LanglandsStatement.StackLine

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k}

/-- **A line is the inverse image of another** along a morphism when its values map to those of the
other line, naturally and onto generators. -/
def isoPullback {L : StackLine Y} {M : StackLine X} (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (m : ∀ a, L.module a →+ M.module (F.obj a))
    (hs : ∀ a (r : Y.p.obj a) x, m a (r • x) = (eqToHom (F.w_obj a).symm).hom r • m a x)
    (hm : ∀ a, Submodule.span (X.p.obj (F.obj a)) (Set.range (m a)) = ⊤)
    (hn : ∀ {a b} (φ : a ⟶ b) x, m b (L.map φ x) = M.map (F.map φ) (m a x)) :
    Iso L (M.pullback F) :=
  let f (a : Y.obj) : L.module a →ₗ[Y.p.obj a] (M.pullback F).module a :=
    { m a with map_smul' := hs a }
  have hf (a : Y.obj) : Function.Surjective (f a) :=
    LinearMap.range_eq_top.1 (top_unique
      ((span_transportModule_eq_top (F.w_obj a).symm _ (hm a)).ge.trans
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun x => ⟨x, rfl⟩))))
  { app a := LinearEquiv.ofBijective (f a) (Module.Invertible.bijective_of_surjective (hf a))
    naturality φ x := hn φ x }

end LanglandsStatement.StackLine

namespace SatakeTheory.MainEquivalence

section General

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ} {D : RootSet ρ} {E : RootSet σ}

omit [Algebra.FiniteType k H] in
/-- Runs over runs, for a map of chains over a map of operations. -/
theorem isComap_runAt_of_isMapOver (h : RootSet.IsComap f D E) {A : ChainFibre k H X ρ}
    {B : ChainFibre k H X σ} {m : A.1 ⟶ B.1} (hm : IsMapOver (chainBase k H X) f m) :
    RootSet.IsComap (ChainPoint.Hom.operation m) (runAt A D) (runAt B E) := by
  obtain ⟨A, rfl⟩ := A
  obtain ⟨B, rfl⟩ := B
  obtain ⟨ha, hb, _, e⟩ := hm
  have h' : ChainPoint.Hom.operation m = f :=
    (congrArg Prod.fst e).trans ((Category.id_comp _).trans (Category.comp_id f))
  exact h' ▸ h

variable
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (chainBase k H X).IsHomLift f φ)
  (hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (chainBase k H X).obj b ⟶ (chainBase k H X).obj c),
    (chainBase k H X).map φ ≫ w = (chainBase k H X).map g →
      ∃! χ : b ⟶ c, (chainBase k H X).map χ = w ∧ φ ≫ χ = g)
  {M : ∀ A : ChainPoint.{u, u + 1} X (hopfGroup k H),
    RootSet A.operation → ModuleCat.{u} A.algebra}
  (hM : ∀ A D, Module.Invertible A.algebra (M A D))
  (m : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (g : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation},
    RootSet.IsComap g.operation D E → (M A D →ₛₗ[g.map.hom.toRingHom] M B E))
  (hspan : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (g : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation} (h : RootSet.IsComap g.operation D E),
    Submodule.span B.algebra (Set.range (m g h)) = ⊤)
  (hid : ∀ {A : ChainPoint.{u, u + 1} X (hopfGroup k H)} {D : RootSet A.operation}
    (h : RootSet.IsComap (ChainPoint.Hom.id A).operation D D) (x : M A D),
    m (ChainPoint.Hom.id A) h x = x)
  (hcomp : ∀ {A B C : ChainPoint.{u, u + 1} X (hopfGroup k H)} (g : ChainPoint.Hom A B)
    (g' : ChainPoint.Hom B C) {D : RootSet A.operation} {E : RootSet B.operation}
    {F : RootSet C.operation} (h : RootSet.IsComap g.operation D E)
    (h' : RootSet.IsComap g'.operation E F)
    (h'' : RootSet.IsComap (ChainPoint.Hom.comp g g').operation D F) (x : M A D),
    m (ChainPoint.Hom.comp g g') h'' x = m g' h' (m g h x))

/-- A line at the runs of chains is, at a run, the inverse image of that at the run over it. -/
def fibreLineIso (h : RootSet.IsComap f D E) :
    StackLine.Iso ((fibreLine hC hC' hM m hspan hid hcomp D).pullback
        (forgetRoots hR hR' hC hC' ρ))
      (((fibreLine hC hC' hM m hspan hid hcomp E).pullback (forgetRoots hR hR' hC hC' σ)).pullback
        (operationTransport (RootedChainPoint.toBase k H X) hR hR' f)) :=
  let t (A : RootedFibre k H X ρ) : ChainPoint.Hom A.1.chain
      (transportObj (RootedChainPoint.toBase k H X) hR f A).1.chain :=
    RootedChainPoint.Hom.chain (transportHom (RootedChainPoint.toBase k H X) hR f A)
  have ht (A : RootedFibre k H X ρ) : IsMapOver (chainBase k H X) f (t A) :=
    isMapOver_transportHom (p := RootedChainPoint.toBase k H X) hR f A
  have hc (A : RootedFibre k H X ρ) : RootSet.IsComap (t A).operation (runAt (forgetObj A) D)
      (runAt (forgetObj (transportObj (RootedChainPoint.toBase k H X) hR f A)) E) :=
    isComap_runAt_of_isMapOver (A := forgetObj A)
      (B := forgetObj (transportObj (RootedChainPoint.toBase k H X) hR f A)) h (ht A)
  StackLine.isoPullback (operationTransport (RootedChainPoint.toBase k H X) hR hR' f)
    (fun A => (m (t A) (hc A)).toAddMonoidHom)
    (fun A r x => by
      obtain ⟨_, _, _, e⟩ := ht A
      exact ((m (t A) (hc A)).map_smulₛₗ r x).trans (congrArg (fun r => r • m (t A) (hc A) x)
        (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (congrArg Prod.snd e)) r)))
    (fun A => span_transportModule_eq_top ((forgetRoots hR hR' hC hC' σ).w_obj _).symm _
      (hspan (t A) (hc A)))
    (fun {A B} φ x => by
      have e : ChainPoint.Hom.comp (forgetMap φ).1 (t B) = ChainPoint.Hom.comp (t A)
          (forgetMap ((operationTransport (RootedChainPoint.toBase k H X) hR hR' f).map φ)).1 :=
        congrArg RootedChainPoint.Hom.chain (existsUnique_transportMap
          (RootedChainPoint.toBase k H X) hR hR' f φ).choose_spec.1.2.symm
      have h₁ := (isComap_runAt (forgetMap φ) D).comp (hc B)
      have key {C : ChainPoint.{u, u + 1} X (hopfGroup k H)} {g g' : ChainPoint.Hom A.1.chain C}
          {E : RootSet C.operation} (e : g = g')
          (h : RootSet.IsComap g.operation (runAt (forgetObj A) D) E)
          (h' : RootSet.IsComap g'.operation (runAt (forgetObj A) D) E) : m g h x = m g' h' x := by
        subst e
        rfl
      exact (hcomp _ (t B) _ (hc B) h₁ x).symm.trans ((key e h₁ (e ▸ h₁)).trans
        (hcomp (t A) _ (hc A) (isComap_runAt (forgetMap
          ((operationTransport (RootedChainPoint.toBase k H X) hR hR' f).map φ)) E) _ x)))

/-- The relative determinants of a run are the inverse images of those of the run over it. -/
def runLineIso
    (hinv : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet A.operation),
      Module.Invertible A.algebra (A.RunDet D))
    (hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
      {D : RootSet A.operation} {E : RootSet B.operation}
      (h : RootSet.IsComap f.operation D E),
      ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
        Submodule.span B.algebra (Set.range p) = ⊤ ∧
          ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x) (h : RootSet.IsComap f D E) :
    StackLine.Iso ((runLine hinv hpush hC hC' D).pullback (forgetRoots hR hR' hC hC' ρ))
      (((runLine hinv hpush hC hC' E).pullback (forgetRoots hR hR' hC hC' σ)).pullback
        (operationTransport (RootedChainPoint.toBase k H X) hR hR' f)) :=
  fibreLineIso hR hR' hC hC' (M := fun A D => A.RunDet D) hinv
    (fun {_ _} g {_ _} h => runPush hpush g h)
    (fun {_ _} g {_ _} h => span_runPush hpush g h) (fun {_ _} h x => runPush_id hpush h x)
    (fun {_ _ _} _ g' {_ _ _} _ h' h'' x => (runPush_comp hpush g' h' rfl h'' x).symm) h

end General

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)
  {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
  (c : unitSheaf (linePrestack k).deRham ⟶
    (LanglandsSpectral.hoPullback (Prestack.toPoint (linePrestack k).deRham)).obj L)

/-- **Transport of chains keeps the classes of relative determinants.** -/
theorem lineClass_rootedRunLine {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ} {D : RootSet ρ}
    {E : RootSet σ} (h : RootSet.IsComap f D E) :
    ((rootedRunLine hL hH E).pullback (localTransport hL f)).lineClass c =
      (rootedRunLine hL hH D).lineClass c :=
  (StackLine.lineClass_eq_of_iso c (runLineIso
    (LanglandsTheory.exists_isHomLift_of_leftFibrations hL)
    (LanglandsTheory.existsUnique_factor_of_leftFibrations hL) chainBase_exists_lift
    chainBase_existsUnique_factor (invertible_runDet_chainPoint hH)
    (LanglandsTheory.exists_runPushMap hH) h)).symm

end SatakeTheory.MainEquivalence

end
