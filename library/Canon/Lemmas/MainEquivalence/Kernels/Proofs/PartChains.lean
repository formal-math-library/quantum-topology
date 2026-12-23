import Canon.Lemmas.MainEquivalence.Kernels.CommonBundle
import Canon.Lemmas.MainEquivalence.Kernels.CommonRoots
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PartMorphisms

/-!
# Chains with roots from two parts

Let two parts of an operation have together all its cuts, and one cut in common.  Chains with roots
over the parts and a map of their roots at the common cut come from a chain over the operation.

## Main results

* `SatakeTheory.MainEquivalence.exists_hom_transportObj`: maps from a chain over a map of operations.
* `SatakeTheory.MainEquivalence.exists_obj_of_parts`
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory.Hecke SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
  SatakeTheory.CoarseFunctor
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace SatakeTheory.MainEquivalence

section Transport

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B]
  {C : Type (u + 1)} [Category.{u} C] (p : C ⥤ B × CommAlgCat.{u} k)
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {ρ σ : B} {f : ρ ⟶ σ} {a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ}
  {A : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber σ}

include hfac in
/-- A map from an object over a map of operations is one from its image. -/
theorem exists_hom_transportObj (u : a.1 ⟶ A.1)
    (hu : (p.map u).1 = eqToHom a.2 ≫ f ≫ eqToHom A.2.symm) :
    ∃ χ : transportObj p hlift f a ⟶ A, transportHom p hlift f a ≫ χ.1 = u ∧
      (p.map χ.1).2 = eqToHom (transportObj_snd p hlift f a).symm ≫ (p.map u).2 := by
  obtain ⟨χ, ⟨hχ, h⟩, -⟩ := hfac (transportHom p hlift f a) u
    (Prod.mkHom (eqToHom ((transportObj p hlift f a).2.trans A.2.symm))
      (eqToHom (transportObj_snd p hlift f a).symm ≫ (p.map u).2)) (by
    rw [map_transportHom]
    refine Prod.ext ?_ ?_
    · simp [hu]
    · simp)
  exact ⟨⟨χ, IsHomLift.of_fac' _ _ _ (transportObj p hlift f a).2 A.2
    ((congrArg Prod.fst hχ).trans (by simp))⟩, h, congrArg Prod.snd hχ⟩

end Transport

section Points

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- A composite of maps of bundles. -/
theorem bunPoint_comp_eq {A B C : BunPoint X G} (f : A ⟶ B) {β : B.algebra ⟶ C.algebra}
    {μ : MapOver (X ◁ testHom β) C.torsor B.torsor} {g : A ⟶ C}
    (h : BunPoint.Hom.map f ≫ β = BunPoint.Hom.map g)
    (h' : LanglandsTheory.SegalSquare.Sends μ.hom (BunPoint.Hom.torsor g).hom
      (BunPoint.Hom.torsor f).hom) :
    f ≫ (⟨β, μ⟩ : BunPoint.Hom B C) = g :=
  BunPoint.Hom.ext h h'

end Points

section Chains

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ : ModuleOperation.{u + 1}} {L : StackLine (bunStack X (hopfGroup k H))}
  {P Q : RootedGlobalChain.{u, u + 1} L}
  {o : ρ ⟶ P.chain.operation} {o' : ρ ⟶ Q.chain.operation}
  {c : GlobalCut P.chain.operation} {c' : GlobalCut Q.chain.operation}
  {β : P.chain.algebra ⟶ Q.chain.algebra} [IsIso β]
  {μ : MapOver (X ◁ testHom β) (cutWhole Q.chain c') (cutWhole P.chain c)}
  (m : P.rootPoint c ⟶ Q.rootPoint c') (hm : SquareRootPoint.Hom.point m = ⟨β, μ⟩)
  {x : Fin ρ.tgt.size → (testScheme P.chain.algebra ⟶ X)}
  (hx : ∀ i, P.chain.points i = x (ModuleOperation.labelMap o i))
  (hx' : ∀ i, Q.chain.points i = testHom β ≫ x (ModuleOperation.labelMap o' i))
  (hl : Function.Surjective (ModuleOperation.labelMap o))
  (hl' : Function.Surjective (ModuleOperation.labelMap o'))
  (hi : Function.Injective (GlobalCut.lift o)) (hi' : Function.Injective (GlobalCut.lift o'))
  (hcut : ∀ D : GlobalCut ρ, (∃ d : GlobalCut P.chain.operation, D = d.lift o) ∨
    ∃ d : GlobalCut Q.chain.operation, D = d.lift o')
  (hc : c.lift o = c'.lift o')
  (hcommon : ∀ (d : GlobalCut P.chain.operation) (d' : GlobalCut Q.chain.operation),
    d.lift o = d'.lift o' → d = c)
  (hρ : CoversSteps o o')

include hm hx hx' hl hl' hi hi' hcut hc hcommon hρ in
/-- Two chains with roots and a map of their roots at one cut make one chain with roots. -/
theorem exists_rootedChain_of_common :
    ∃ (A : RootedGlobalChain.{u, u + 1} L) (hA : A.chain.operation = ρ)
      (hα : A.chain.algebra = P.chain.algebra) (u : A ⟶ P) (v : A ⟶ Q),
      (GlobalChain.Hom.operation (RootedGlobalChain.Hom.chain u) = eqToHom hA ≫ o ∧
        GlobalChain.Hom.operation (RootedGlobalChain.Hom.chain v) = eqToHom hA ≫ o' ∧
        GlobalChain.Hom.map (RootedGlobalChain.Hom.chain u) = eqToHom hα ∧
        GlobalChain.Hom.map (RootedGlobalChain.Hom.chain v) =
          eqToHom hα ≫ β) ∧
      ∀ {D : GlobalCut A.chain.operation}
        (h : D = c.lift (RootedGlobalChain.Hom.chain u).operation)
        (h' : D = c'.lift (RootedGlobalChain.Hom.chain v).operation),
        RootedGlobalChain.Hom.root u h ≫ m = RootedGlobalChain.Hom.root v h' := by
  obtain ⟨C, rfl, hα, f, g, ⟨hf, hg, hf', hg'⟩, h⟩ :=
    exists_chain_of_common hx hx' μ hl hl' hi hi' hcut hc hcommon hρ
  have : IsIso f.map := by
    rw [hf']
    infer_instance
  have : IsIso g.map := by
    rw [hg']
    infer_instance
  obtain rfl : f.operation = o := hf.trans (Category.id_comp _)
  obtain rfl : g.operation = o' := hg.trans (Category.id_comp _)
  obtain ⟨N, hN, s, hs, u, v, rfl, rfl, hr⟩ := exists_rooted_of_common f g hcut hi hi' m
    (fun {D} h₁ h₂ => by
      rw [hm]
      exact bunPoint_comp_eq _ ((congrArg (· ≫ β) hf').trans hg'.symm) (h h₁ h₂)) fun p d e =>
        ⟨hcommon p d e, hi' (e.symm.trans ((congrArg _ (hcommon p d e)).trans hc))⟩
  exact ⟨⟨C, N, hN, s, hs⟩, rfl, hα, u, v, ⟨hf, hg, hf', hg'⟩, hr⟩

end Chains

section Fibres

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ σ τ : ModuleOperation.{u + 1}} (L : StackLine (bunStack X (hopfGroup k H)))
  {o : ρ ⟶ σ} {o' : ρ ⟶ τ} {D : GlobalCut ρ} {c : GlobalCut σ} {c' : GlobalCut τ}
  (hD : D = c.lift o) (hD' : D = c'.lift o') {A : (rootedCurveFibre L σ).obj}
  {B : (rootedCurveFibre L τ).obj} {β : A.1.chain.algebra ⟶ B.1.chain.algebra} [IsIso β]
  (m : (rootFunctor L c).obj A ⟶ (rootFunctor L c').obj B)
  (hm : BunPoint.Hom.map (SquareRootPoint.Hom.point m) = β)
  {x : Fin ρ.tgt.size → (testScheme A.1.chain.algebra ⟶ X)}
  (hx : ∀ i, A.1.chain.points (labelAt ((forgetCurveRoots L σ).obj A) i) =
    x (ModuleOperation.labelMap o i))
  (hx' : ∀ i, B.1.chain.points (labelAt ((forgetCurveRoots L τ).obj B) i) =
    testHom β ≫ x (ModuleOperation.labelMap o' i))
  (hl : Function.Surjective (ModuleOperation.labelMap o))
  (hl' : Function.Surjective (ModuleOperation.labelMap o'))
  (hi : Function.Injective (GlobalCut.lift o)) (hi' : Function.Injective (GlobalCut.lift o'))
  (hcut : ∀ D : GlobalCut ρ, (∃ d : GlobalCut σ, D = d.lift o) ∨ ∃ d : GlobalCut τ, D = d.lift o')
  (hcommon : ∀ (d : GlobalCut σ) (d' : GlobalCut τ), d.lift o = d'.lift o' → d = c)
  (hρ : CoversSteps o o')

omit [IsAlgClosed k] in
include hD in
/-- The cut of a chain over that of a chain to which it maps. -/
theorem cutAt_eq_lift {a : (rootedCurveFibre L ρ).obj} {u : a.1 ⟶ A.1}
    (hu : GlobalChain.Hom.operation (RootedGlobalChain.Hom.chain u) =
      eqToHom a.2 ≫ o ≫ eqToHom A.2.symm) :
    cutAt ((forgetCurveRoots L ρ).obj a) D =
      (cutAt ((forgetCurveRoots L σ).obj A) c).lift (RootedGlobalChain.Hom.chain u).operation := by
  refine (congrArg _ hD).trans ((lift_lift (eqToHom _) o c).trans
    (Eq.trans ?_ (lift_lift _ _ c).symm))
  refine congrArg (fun g => GlobalCut.lift g c) (Eq.trans ?_ (congrArg (· ≫ eqToHom _) hu).symm)
  exact (eqToHom_conj_comp_eqToHom o _ _ _ _).symm

omit [IsAlgClosed k] in
/-- The map of roots of a morphism from a chain to a part. -/
theorem rootAlong_comp_map {a : (rootedCurveFibre L ρ).obj} {u : a.1 ⟶ A.1}
    {f : (rootedCurveTransport L o).obj a ⟶ A} (h : toTransport L o a ≫ f.1 = u)
    (h' : cutAt ((forgetCurveRoots L ρ).obj a) D =
      (cutAt ((forgetCurveRoots L σ).obj A) c).lift (RootedGlobalChain.Hom.chain u).operation) :
    rootAlong L hD a ≫ (rootFunctor L c).map f = RootedGlobalChain.Hom.root u h' := by
  subst h
  exact (RootedGlobalChain.Hom.comp_root _ _ _ _ _).symm

include hm hx hx' hl hl' hi hi' hcut hcommon hρ in
/-- **Chains with roots over two parts** and a map of their roots at the common cut come from one
over the operation. -/
theorem exists_obj_of_parts :
    ∃ (a : (rootedCurveFibre L ρ).obj) (f : (rootedCurveTransport L o).obj a ⟶ A)
      (g : (rootedCurveTransport L o').obj a ⟶ B),
      (rootedCurveFibre L σ).p.IsHomLift (𝟙 ((rootedCurveFibre L σ).p.obj A)) f ∧
      (rootAlong L hD a ≫ (rootFunctor L c).map f) ≫ m =
        rootAlong L hD' a ≫ (rootFunctor L c').map g := by
  obtain ⟨A, rfl⟩ := A
  obtain ⟨B, rfl⟩ := B
  subst hm
  have e₁ : cutAt ((forgetCurveRoots L _).obj ⟨A, rfl⟩) c = c := lift_id c
  have e₂ : cutAt ((forgetCurveRoots L _).obj ⟨B, rfl⟩) c' = c' := lift_id c'
  obtain ⟨a, hA, hα, u, v, ⟨h₁, h₂, h₃, -⟩, h⟩ := exists_rootedChain_of_common (o := o) (o' := o')
    (μ := BunPoint.Hom.torsor (SquareRootPoint.Hom.point m)) m rfl hx hx' hl hl' hi hi' hcut
    ((congrArg _ e₁).trans (hD.symm.trans (hD'.trans (congrArg _ e₂.symm))))
    (fun d d' e => (hcommon d d' e).trans e₁.symm) hρ
  have h₁' := h₁.trans (congrArg (eqToHom hA ≫ ·) (Category.comp_id o).symm)
  have h₂' := h₂.trans (congrArg (eqToHom hA ≫ ·) (Category.comp_id o').symm)
  obtain ⟨f, hf, hf'⟩ := exists_hom_transportObj (rootedCurveBase L) (rootedCurveBase_exists_lift L)
    (rootedCurveBase_existsUnique_factor L) (f := o) (a := ⟨a, hA⟩) (A := ⟨A, rfl⟩) u h₁'
  obtain ⟨g, hg, -⟩ := exists_hom_transportObj (rootedCurveBase L) (rootedCurveBase_exists_lift L)
    (rootedCurveBase_existsUnique_factor L) (f := o') (a := ⟨a, hA⟩) (A := ⟨B, rfl⟩) v h₂'
  refine ⟨⟨a, hA⟩, f, g, IsHomLift.of_fac' _ _ _ ((transportObj_snd (rootedCurveBase L)
    (rootedCurveBase_exists_lift L) o ⟨a, hA⟩).symm.trans hα) rfl (hf'.trans
      ((congrArg (eqToHom _ ≫ ·) h₃).trans ((eqToHom_trans _ _).trans ?_))), ?_⟩
  · exact ((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm
  exact (congrArg (· ≫ m) (rootAlong_comp_map L hD hf (cutAt_eq_lift L hD h₁'))).trans
    ((h _ _).trans (rootAlong_comp_map L hD' hg (cutAt_eq_lift L hD' h₂')).symm)

end Fibres

end SatakeTheory.MainEquivalence

end
