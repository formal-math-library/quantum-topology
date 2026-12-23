import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.RootsFinite
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.NaturalOver
import Canon.Lemmas.LanglandsTheory.RunMul.RunComposite
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushComposite
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine
import Canon.Lemmas.SatakeTheory.Existence.TwoStepRoots
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.OperationTransport

/-!
# Families of chains over two steps with roots

A family of chains over two steps has roots when two of its images have them, the union of the
steps and one of the steps, and the maps to these images become maps of chains with roots.

## Main results

* `SatakeTheory.exists_toFibre_of_images`: the family of chains with roots;
* `SatakeTheory.natOver_of_chains`: the maps to its images lie over the maps of operations.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke

namespace SatakeTheory

/-- Functors to the objects over one object are equal when their values are. -/
theorem eq_of_comp_fiberInclusion {A C D : Type*} [Category* A] [Category* C] [Category* D]
    {p : C ⥤ D} {d : D} {F G : A ⥤ p.Fiber d}
    (h : F ⋙ Functor.Fiber.fiberInclusion = G ⋙ Functor.Fiber.fiberInclusion) : F = G :=
  CategoryTheory.Functor.ext
    (fun a => Functor.Fiber.fiberInclusion_obj_inj (CategoryTheory.Functor.congr_obj h a))
    fun a b φ => Functor.Fiber.fiberInclusion.map_injective (by
      simpa [eqToHom_map] using CategoryTheory.Functor.congr_hom h φ)

/-- Maps to a union of steps and to one of them, for equal operations. -/
theorem IsStepSpan.congr {ρ ρ₁ σ σ₁ σ' σ₁' : FactorisationOperation.{w}} {f : ρ ⟶ σ} {g : ρ ⟶ σ'}
    (h : IsStepSpan f g) (e : ρ₁ = ρ) (e₁ : σ = σ₁) (e₂ : σ' = σ₁') :
    IsStepSpan (eqToHom e ≫ f ≫ eqToHom e₁) (eqToHom e ≫ g ≫ eqToHom e₂) := by
  subst e e₁ e₂
  simpa using h

section Chains

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {τ σ σ' : FactorisationOperation.{u + 1}} {f : τ ⟶ σ} {f' : τ ⟶ σ'}
  {A B C : ChainPoint.{u, u + 1} X (hopfGroup k H)}

/-- Maps of chains over a map of operations, for equal sources. -/
theorem isMapOver_eqToHom_comp (e : A = B) {g : B ⟶ C} (h : IsMapOver (chainBase k H X) f g) :
    IsMapOver (chainBase k H X) f (eqToHom e ≫ g) := by
  subst e
  rwa [eqToHom_refl, Category.id_comp]

/-- The operations of two maps of chains over maps to a union of steps and to one of them. -/
theorem IsStepSpan.of_isMapOver (hs : IsStepSpan f f') {m : A ⟶ B} {n : A ⟶ C}
    (hm : IsMapOver (chainBase k H X) f m) (hn : IsMapOver (chainBase k H X) f' n) :
    IsStepSpan (ChainPoint.Hom.operation m) (ChainPoint.Hom.operation n) := by
  obtain ⟨ha, hb, _, e⟩ := hm
  obtain ⟨_, hb', _, e'⟩ := hn
  have h : ChainPoint.Hom.operation m = eqToHom ha ≫ f ≫ eqToHom hb.symm := congrArg Prod.fst e
  have h' : ChainPoint.Hom.operation n = eqToHom ha ≫ f' ≫ eqToHom hb'.symm :=
    congrArg Prod.fst e'
  rw [h, h']
  exact hs.congr ha hb.symm hb'.symm

/-- A map of chains over a map of operations is over an isomorphism of algebras. -/
theorem isIso_map_of_isMapOver {m : A ⟶ B} (hm : IsMapOver (chainBase k H X) f m) :
    IsIso (ChainPoint.Hom.map m) := by
  obtain ⟨_, _, h, e⟩ := hm
  exact isIso_of_hom_eq_eqToHom (e := h) (congrArg Prod.snd e)

end Chains

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

section Families

variable [IsProper X.hom]
  {hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ}
  {hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g}
  {hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (chainBase k H X).IsHomLift f φ}
  {hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (chainBase k H X).obj b ⟶ (chainBase k H X).obj c),
    (chainBase k H X).map φ ≫ w = (chainBase k H X).map g →
      ∃! χ : b ⟶ c, (chainBase k H X).map χ = w ∧ φ ≫ χ = g}
  {Q : ClassicalPrestack k} {τ σ : FactorisationOperation.{u + 1}} {f : τ ⟶ σ}
  {K : Q.toBasedCategory ⥤ᵇ (operationFibre (chainBase k H X) hC hC' τ).toBasedCategory}
  {Φ : Q.toBasedCategory ⥤ᵇ
    (operationFibre (RootedChainPoint.toBase k H X) hR hR' τ).toBasedCategory}
  {V : Q.toBasedCategory ⥤ᵇ
    (operationFibre (RootedChainPoint.toBase k H X) hR hR' σ).toBasedCategory}
  {F : K.toFunctor ⋙ Functor.Fiber.fiberInclusion ⟶
    (V.toFunctor ⋙ Functor.Fiber.fiberInclusion) ⋙ RootedChainPoint.toChain k H X}

/-- **Maps of chains with roots lie over a map of operations when those of chains do.** -/
theorem natOver_of_chains (hF : ∀ q, IsMapOver (chainBase k H X) f (F.app q))
    {φ : Φ.toFunctor ⋙ Functor.Fiber.fiberInclusion ⟶
      V.toFunctor ⋙ Functor.Fiber.fiberInclusion} {e}
    (hφ : Functor.whiskerRight φ (RootedChainPoint.toChain k H X) = eqToHom e ≫ F) :
    NatOver f Φ V := by
  refine ⟨φ.app, fun q => ?_, fun _ _ m => φ.naturality m⟩
  have h : (RootedChainPoint.toChain k H X).map (φ.app q) = eqToHom _ ≫ F.app q :=
    (NatTrans.congr_app hφ q).trans (congrArg (· ≫ F.app q) (eqToHom_app e q))
  have h' := isMapOver_eqToHom_comp (CategoryTheory.Functor.congr_obj e q) (hF q)
  rw [← h] at h'
  exact h'

end Families

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  [IsSmoothProjectiveCurve X.hom] (hH : HopfAlgebra.IsReductive k H)
  {hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ}
  {hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g}
  {hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (chainBase k H X).IsHomLift f φ}
  {hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (chainBase k H X).obj b ⟶ (chainBase k H X).obj c),
    (chainBase k H X).map φ ≫ w = (chainBase k H X).map g →
      ∃! χ : b ⟶ c, (chainBase k H X).map χ = w ∧ φ ≫ χ = g}
  {Q : ClassicalPrestack k} {τ σ σ' : FactorisationOperation.{u + 1}} {f : τ ⟶ σ} {f' : τ ⟶ σ'}

include hH in
/-- **A family of chains over two steps has roots when two images have them**, the union of the
steps and one of the steps. -/
theorem exists_toFibre_of_images (hs : IsStepSpan f f')
    {K : Q.toBasedCategory ⥤ᵇ (operationFibre (chainBase k H X) hC hC' τ).toBasedCategory}
    {V : Q.toBasedCategory ⥤ᵇ
      (operationFibre (RootedChainPoint.toBase k H X) hR hR' σ).toBasedCategory}
    {V' : Q.toBasedCategory ⥤ᵇ
      (operationFibre (RootedChainPoint.toBase k H X) hR hR' σ').toBasedCategory}
    {F : K.toFunctor ⋙ Functor.Fiber.fiberInclusion ⟶
      (V.toFunctor ⋙ Functor.Fiber.fiberInclusion) ⋙ RootedChainPoint.toChain k H X}
    (hF : ∀ q, IsMapOver (chainBase k H X) f (F.app q))
    {G : K.toFunctor ⋙ Functor.Fiber.fiberInclusion ⟶
      (V'.toFunctor ⋙ Functor.Fiber.fiberInclusion) ⋙ RootedChainPoint.toChain k H X}
    (hG : ∀ q, IsMapOver (chainBase k H X) f' (G.app q)) :
    ∃ (Φ : Q.toBasedCategory ⥤ᵇ
        (operationFibre (RootedChainPoint.toBase k H X) hR hR' τ).toBasedCategory)
      (e : (Φ.toFunctor ⋙ Functor.Fiber.fiberInclusion) ⋙ RootedChainPoint.toChain k H X =
        K.toFunctor ⋙ Functor.Fiber.fiberInclusion)
      (φ : Φ.toFunctor ⋙ Functor.Fiber.fiberInclusion ⟶
        V.toFunctor ⋙ Functor.Fiber.fiberInclusion)
      (ψ : Φ.toFunctor ⋙ Functor.Fiber.fiberInclusion ⟶
        V'.toFunctor ⋙ Functor.Fiber.fiberInclusion),
      Φ.comp (forgetRoots hR hR' hC hC' τ) = K ∧
        Functor.whiskerRight φ (RootedChainPoint.toChain k H X) = eqToHom e ≫ F ∧
          Functor.whiskerRight ψ (RootedChainPoint.toChain k H X) = eqToHom e ≫ G := by
  obtain ⟨J, e, φ, ψ, hφ, hψ⟩ := exists_functor_of_images (invertible_runDet_chainPoint hH)
    (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
    (fun P {_ _ _} h => RunMul.exists_bijective_runCompositeMap hH P h)
    (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h')
    _ _ _ F G (fun q => isIso_map_of_isMapOver (hF q)) (fun q => isIso_map_of_isMapOver (hG q))
    fun q => hs.of_isMapOver (hF q) (hG q)
  have h₁ : J ⋙ RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _ =
      (Functor.const _).obj τ :=
    (congrArg (· ⋙ chainBase k H X ⋙ CategoryTheory.Prod.fst _ _) e).trans
      (congrArg (K.toFunctor ⋙ ·) Functor.Fiber.fiberInclusion_comp_eq_const)
  exact ⟨⟨Functor.Fiber.inducedFunctor h₁,
      (congrArg (· ⋙ chainBase k H X ⋙ CategoryTheory.Prod.snd _ _) e).trans K.w⟩, e, φ, ψ,
    ModuleFibre.eq_of_toFunctor_eq (eq_of_comp_fiberInclusion e), hφ, hψ⟩

end SatakeTheory

end
