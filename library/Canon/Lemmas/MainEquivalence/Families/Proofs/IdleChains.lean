import Canon.Lemmas.MainEquivalence.Families.Proofs.IdleMaps
import Canon.Lemmas.MainEquivalence.Families.Proofs.PairChains
import Canon.Lemmas.SatakeTheory.ModuleFibre.CutTransport
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.ModuleSections

/-!
# The constant chains of bundles with points, with an action

A group acts on an arrow to a module by which no Hecke colour acts.  Then it permutes the labels of
the module, and acts on the bundles with a root and points at these labels and on their constant
chains.

## Main definitions

* `SatakeTheory.MainEquivalence.tupleChains`: the constant chains.
* `SatakeTheory.MainEquivalence.idleChains`: the constant chains with the action.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry LanglandsTheory.Hecke InfinityCat
open SatakeTheory.ModuleFibre

namespace SatakeTheory.MainEquivalence

section Points

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}
  {ι : Type u} (x y : ((squareRootGerbe L).prod (pointsStack X ι)).obj)

/-- The points beside a bundle with a root, over the algebra of the bundle. -/
def besidePoints (i : ι) : testScheme x.fst.point.algebra ⟶ X :=
  testHom (eqToHom x.base_eq) ≫ x.snd.2 i

variable {x y} in
/-- Maps keep them. -/
theorem besidePoints_map (g : x ⟶ y) (i : ι) : besidePoints y i =
    testHom (BunPoint.Hom.map (SquareRootPoint.Hom.point g.fst)) ≫ besidePoints x i := by
  have := ClassicalPrestack.FiberProductPoint.isHomLift_snd g
  have e := IsHomLift.fac' (pointsStack X ι).p ((squareRootGerbe L).p.map g.fst) g.snd
  have h : g.snd.1 ≫ eqToHom y.base_eq =
      eqToHom x.base_eq ≫ BunPoint.Hom.map (SquareRootPoint.Hom.point g.fst) := by
    refine (congrArg (· ≫ eqToHom y.base_eq) e).trans ?_
    simp
    rfl
  refine (congrArg (testHom (eqToHom y.base_eq) ≫ ·) (congrFun g.snd.2 i).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x.snd.2 i) ?_).trans
    (Category.assoc _ _ _))
  exact (PuncturedDiscData.testHom_comp _ _).symm.trans ((congrArg testHom h).trans
    (PuncturedDiscData.testHom_comp _ _))

end Points

section Chains

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (L : StackLine (bunStack X (hopfGroup k H))) {ρ : ModuleOperation.{u + 1}}

variable (ρ) in
/-- The constant chain of a bundle with a root and points. -/
@[reducible]
def tupleChain (x : (rootedTuples L ρ.tgt.size).obj) : RootedGlobalChain.{u, u + 1} L :=
  constantChain (ρ := ρ) x.fst fun i => besidePoints x ⟨i⟩

variable (hρ : IsIdle ρ)

include hρ in
theorem exists_tupleChainMap
    {x y : (rootedTuples L ρ.tgt.size).obj} (g : x ⟶ y) :
    ∃ f : tupleChain L ρ x ⟶ tupleChain L ρ y, IsConstantHom (𝟙 ρ) g.fst f :=
  exists_isConstantHom hρ hρ (𝟙 ρ) g.fst fun i => besidePoints_map g ⟨i⟩

/-- **The constant chains of bundles with a root and points.** -/
def tupleChains : (rootedTuples L ρ.tgt.size).obj ⥤
    RootedGlobalChain.{u, u + 1} L where
  obj x := tupleChain L ρ x
  map g := (exists_tupleChainMap L hρ g).choose
  map_id x := (exists_tupleChainMap L hρ (𝟙 x)).choose_spec.unique hρ hρ .id
  map_comp f g := by
    have e := (exists_tupleChainMap L hρ f).choose_spec.comp hρ hρ
      (exists_tupleChainMap L hρ g).choose_spec
    rw [Category.comp_id] at e
    exact (exists_tupleChainMap L hρ (f ≫ g)).choose_spec.unique hρ hρ e

include hρ in
theorem exists_tupleChainMove (o : ρ ⟶ ρ)
    (x : (rootedTuples L ρ.tgt.size).obj) :
    ∃ f : tupleChain L ρ x ⟶ tupleChain L ρ ((relabel L (labels o)).obj x),
      IsConstantHom o (𝟙 x.fst) f :=
  exists_isConstantHom hρ hρ o (𝟙 x.fst) fun i =>
    besidePoints_map (𝟙 ((relabel L (labels o)).obj x)) ⟨i⟩

end Chains

section Acted

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  {G : Type} [Group G] {S₀ : Type (u + 1)} [Category.{0} S₀] {F : S₀ ⥤ HeckeActionOperad.{u + 1}}
  (h : Deck.Action G F) {e₀ e₁ : S₀} (he₀ : IsInitial e₀) (he₁ : IsTerminal e₁)
  (hr : ∀ (σ : G) (e : S₀) (r : Fin (HeckeActionOperad.toFinPtd.obj (F.obj e)).card),
    positionMap HeckeActionOperad.toFinPtd ((h.act σ).app e ≫ F.map (he₁.from e)) r =
      some (ModuleOperation.modulePosition (F.obj e₁)))
  (hρ : IsIdle (moduleWhole F e₁ he₀))

/-- The labels of the module, moved by an element of the group. -/
@[reducible] def idlePoint (L : StackLine (bunStack X (hopfGroup k H))) (σ : G) :
    (rootedTuples L (F.obj e₁).size).toBasedCategory ⥤ᵇ
      (rootedTuples L (F.obj e₁).size).toBasedCategory :=
  relabel L (labels (moduleMove h he₀ he₁ hr σ))

omit [IsProper X.hom] [Algebra.FiniteType k H] in
/-- They compose. -/
theorem idlePoint_comp (σ τ : G) :
    (idlePoint h he₀ he₁ hr L σ).comp (idlePoint h he₀ he₁ hr L τ) =
      idlePoint h he₀ he₁ hr L (σ * τ) := by
  have e := congrArg (fun o => relabel L (labels o)) (moduleMove_comp h he₀ he₁ hr σ τ)
  exact e

/-- **The constant chains with an action.** -/
def idleChains : Deck.ActedChains he₀ he₁ hr (HeckeChain.toBase χ hχ)
    (rootedTuples L (F.obj e₁).size).p where
  chain := tupleChains L hρ ⋙ Collage.inclLeft
  chain_comp := CategoryTheory.Functor.hext (fun _ => rfl) fun x y g => by
    have hg := (exists_tupleChainMap L hρ g).choose_spec
    refine heq_of_eq (Prod.ext ?_ ?_)
    · exact (congrArg (fun o => ModuleOperation.toOperation.map o) hg.operation).trans
        (ModuleOperation.toOperation.map_id _)
    · exact hg.map_eq hρ
  point σ := (idlePoint h he₀ he₁ hr L σ).toFunctor
  point_comp σ := (idlePoint h he₀ he₁ hr L σ).w
  point_mul σ τ := congrArg BasedFunctor.toFunctor (idlePoint_comp h he₀ he₁ hr σ τ)
  move σ :=
    { app x := Collage.inclLeft.map
        (exists_tupleChainMove L hρ (moduleMove h he₀ he₁ hr σ) x).choose
      naturality x y g := by
        have h₁ := (exists_tupleChainMap L hρ g).choose_spec.comp hρ hρ
          (exists_tupleChainMove L hρ (moduleMove h he₀ he₁ hr σ) y).choose_spec
        have h₂ := (exists_tupleChainMove L hρ (moduleMove h he₀ he₁ hr σ) x).choose_spec.comp hρ hρ
          (exists_tupleChainMap L hρ ((idlePoint h he₀ he₁ hr L σ).map g)).choose_spec
        rw [Category.id_comp] at h₁
        rw [Category.comp_id] at h₂
        have e : g.fst ≫ 𝟙 y.fst = 𝟙 x.fst ≫ ((idlePoint h he₀ he₁ hr L σ).map g).fst :=
          (Category.comp_id _).trans (Category.id_comp g.fst).symm
        rw [e] at h₁
        refine (Collage.inclLeft.map_comp _ _).symm.trans ((congrArg
          (fun f => Collage.inclLeft.map f) (h₁.unique hρ hρ h₂)).trans
            (Collage.inclLeft.map_comp _ _)) }
  isHomLift_move σ x := by
    have hf := (exists_tupleChainMove L hρ (moduleMove h he₀ he₁ hr σ) x).choose_spec
    have e : (HeckeChain.toBase χ hχ).map (Collage.inclLeft.map
        (exists_tupleChainMove L hρ (moduleMove h he₀ he₁ hr σ) x).choose) =
          Prod.mkHom (Deck.wholeMap h he₀ he₁ hr σ) (𝟙 x.fst.point.algebra) :=
      Prod.ext (congrArg (fun o => ModuleOperation.toOperation.map o) hf.operation) (hf.map_eq hρ)
    exact e ▸ IsHomLift.map (HeckeChain.toBase χ hχ) _
  move_mul σ τ x := by
    have e := CategoryTheory.Functor.congr_obj (congrArg BasedFunctor.toFunctor
      (idlePoint_comp (L := L) h he₀ he₁ hr σ τ)) x
    have h₁ := (exists_tupleChainMove L hρ (moduleMove h he₀ he₁ hr σ) x).choose_spec.comp hρ hρ
      ((exists_tupleChainMove L hρ (moduleMove h he₀ he₁ hr τ)
        ((idlePoint h he₀ he₁ hr L σ).obj x)).choose_spec.comp hρ hρ
          (exists_tupleChainMap L hρ (eqToHom e)).choose_spec)
    have e₁ : 𝟙 x.fst ≫ 𝟙 x.fst ≫ (eqToHom e).fst = 𝟙 x.fst :=
      (Category.id_comp _).trans ((Category.id_comp _).trans (fst_eqToHom e))
    have e₂ : moduleMove h he₀ he₁ hr σ ≫ moduleMove h he₀ he₁ hr τ ≫ 𝟙 _ =
        moduleMove h he₀ he₁ hr (σ * τ) :=
      (congrArg (_ ≫ ·) (Category.comp_id _)).trans (moduleMove_comp h he₀ he₁ hr σ τ)
    have h₂ := (exists_tupleChainMove L hρ (moduleMove h he₀ he₁ hr (σ * τ)) x).choose_spec.unique
      hρ hρ (e₁ ▸ e₂ ▸ h₁)
    refine (congrArg (fun f => Collage.inclLeft.map f) h₂).trans ?_
    refine (Collage.inclLeft.map_comp _ _).trans (congrArg (_ ≫ ·)
      ((Collage.inclLeft.map_comp _ _).trans (congrArg (_ ≫ ·) ?_)))
    exact eqToHom_map (tupleChains L hρ ⋙ Collage.inclLeft) e

end Acted

end SatakeTheory.MainEquivalence

end
