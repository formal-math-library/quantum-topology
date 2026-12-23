import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.ModulePushes
import Canon.Lemmas.MainEquivalence.Families.ActedPoints
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.MovedChains

/-!
# The chains of a family of pairs of bundles with an action

A group acts on an arrow from a colour to a module, and on a family of pairs of bundles with points
so that the elements permute the points as they do in the arrow.  Then it acts on the chains of the
pairs in which the colour acts at the points.

## Main definitions and results

* `SatakeTheory.MainEquivalence.pairChains`: the chains of the pairs.
* `SatakeTheory.MainEquivalence.PairLabels.Move.chainHom`: the maps of chains of a move; they compose,
  `SatakeTheory.MainEquivalence.PairLabels.Move.chainHom_comp`.
* `SatakeTheory.MainEquivalence.moduleMove`: the maps of the operation of the arrow.
* `SatakeTheory.MainEquivalence.actedPairs`: the chains with the action.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral InfinityCat
open DerivedGeometry (ClassicalPrestack)
open SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre LanglandsTheory.Hecke

namespace SatakeTheory.MainEquivalence

/-- A functor to a product with given components. -/
theorem eq_prod'_of_comp {A B C : Type*} [Category* A] [Category* B] [Category* C] {T : C ⥤ A × B}
    {T₁ : C ⥤ A} {T₂ : C ⥤ B} (h : T ⋙ CategoryTheory.Prod.fst A B = T₁)
    (h' : T ⋙ CategoryTheory.Prod.snd A B = T₂) : T = T₁.prod' T₂ := by
  subst h h'
  rfl

/-- The first components of identified points of a product. -/
theorem fst_eqToHom {k : Type u} [CommRing k] {Y Z : ClassicalPrestack k} {x y : (Y.prod Z).obj}
    (e : x = y) : ClassicalPrestack.FiberProductPoint.Hom.fst (eqToHom e) =
      eqToHom (congrArg ClassicalPrestack.FiberProductPoint.fst e) := by
  subst e
  rfl

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  {S : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} [Mono (lift v p)] {ι : Type u} [Fintype ι]
  {D : ClassicalPrestack k}
  {β : D.toBasedCategory ⥤ᵇ (rootedPairsOff L p v).toBasedCategory}

section Chains

variable {ρ : ModuleOperation.{u + 1}} {l : ι → Fin ρ.tgt.size} (z : PairLabels β l) (h : IsStep l)

/-- The chains of a family of pairs, as chains of all outputs. -/
@[reducible] def pairChains : D.obj ⥤ HeckeChain χ hχ :=
  ((z.chains h).toFunctor ⋙ Functor.Fiber.fiberInclusion) ⋙ Collage.inclLeft

theorem pairChains_comp : pairChains χ hχ z h ⋙ HeckeChain.toBase χ hχ =
    Functor.prod' ((Functor.const _).obj (ModuleOperation.toOperation.obj ρ)) D.p :=
  eq_prod'_of_comp
    (congrArg (fun T => (z.chains h).toFunctor ⋙ T ⋙ ModuleOperation.toOperation)
      Functor.Fiber.fiberInclusion_comp_eq_const) (z.chains h).w

variable {ι' : Type u} [Fintype ι'] {D' : ClassicalPrestack k}
  {β' : D'.toBasedCategory ⥤ᵇ (rootedPairsOff L p v).toBasedCategory} {ρ' : ModuleOperation.{u + 1}}
  {l' : ι' → Fin ρ'.tgt.size} {z' : PairLabels β' l'} (h' : IsStep l') {w : ρ ⟶ ρ'}
  (m : z.Move z' w) (hk : KeepsStep l l' w)

omit [Algebra.FiniteType k H] in
variable {z} in
/-- Moves of chains do not change the algebras. -/
theorem PairLabels.Move.map_hom_eq (a : D.obj) :
    GlobalChain.Hom.map (RootedGlobalChain.Hom.chain (m.hom h h' hk a)) =
      eqToHom ((z.fitted h a).algebra_eq.symm.trans
        ((congrArg (rootedPairsOff L p v).p.obj (m.comp_eq a)).trans
          (z'.fitted h' (m.map.obj a)).algebra_eq)) := by
  have e := (m.isFittedHom_hom h h' hk a).map_eq hk
  have e' : (rootedPairsOff L p v).p.map (eqToHom (m.comp_eq a)) =
    eqToHom (congrArg (rootedPairsOff L p v).p.obj (m.comp_eq a)) := eqToHom_map _ _
  rw [eqToHom_comp_iff] at e
  refine e.trans ((congrArg (fun g => eqToHom _ ≫ g ≫ eqToHom _) e').trans ?_)
  simp

variable {z} in
/-- The maps of chains of a move. -/
def PairLabels.Move.chainHom : pairChains χ hχ z h ⟶ m.map.toFunctor ⋙ pairChains χ hχ z' h' where
  app a := Collage.inclLeft.map (m.hom h h' hk a)
  naturality _ _ f := (Collage.inclLeft.map_comp _ _).symm.trans ((congrArg
    (fun g => Collage.inclLeft.map g) (m.hom_naturality h h' hk f)).trans
      (Collage.inclLeft.map_comp _ _))

variable {z} in
/-- They are over the map of the operations. -/
theorem PairLabels.Move.isHomLift_chainHom (a : D.obj) : (HeckeChain.toBase χ hχ).IsHomLift
    (Prod.mkHom (ModuleOperation.toOperation.map w) (𝟙 (D.p.obj a)))
      ((m.chainHom χ hχ h h' hk).app a) := by
  have e₁ := (m.isFittedHom_hom h h' hk a).operation
  refine IsHomLift.of_fac' _ _ _ (CategoryTheory.Functor.congr_obj (pairChains_comp χ hχ z h) a)
    ((CategoryTheory.Functor.congr_obj (pairChains_comp χ hχ z' h') _).trans
      (congrArg (Prod.mk _) (m.map.w_obj a))) (Prod.ext ?_ ?_)
  · refine (congrArg (fun f => ModuleOperation.toOperation.map f) e₁).trans ?_
    simp [eqToHom_map]
  · refine (m.map_hom_eq h h' hk a).trans ?_
    simp

variable {z} in
/-- They compose. -/
theorem PairLabels.Move.chainHom_comp {ι'' : Type u} [Fintype ι''] {D'' : ClassicalPrestack k}
    {β'' : D''.toBasedCategory ⥤ᵇ (rootedPairsOff L p v).toBasedCategory}
    {ρ'' : ModuleOperation.{u + 1}} {l'' : ι'' → Fin ρ''.tgt.size} {z'' : PairLabels β'' l''}
    (h'' : IsStep l'') {w' : ρ' ⟶ ρ''} {w'' : ρ ⟶ ρ''} (hw : w ≫ w' = w'') (m' : z'.Move z'' w')
    (m'' : z.Move z'' w'') (hk' : KeepsStep l' l'' w') (hk'' : KeepsStep l l'' w'') (a : D.obj)
    (e : m'.map.obj (m.map.obj a) = m''.map.obj a) :
    (m''.chainHom χ hχ h h'' hk'').app a = (m.chainHom χ hχ h h' hk).app a ≫
      (m'.chainHom χ hχ h' h'' hk').app (m.map.obj a) ≫
        eqToHom (congrArg (pairChains χ hχ z'' h'').obj e) := by
  refine (congrArg (fun g => Collage.inclLeft.map g)
    (m.hom_comp h h' h'' hk hw m' m'' hk' hk'' a e)).trans ?_
  refine (Collage.inclLeft.map_comp _ _).trans (congrArg (_ ≫ ·)
    ((Collage.inclLeft.map_comp _ _).trans (congrArg (_ ≫ ·) ?_)))
  exact eqToHom_map (pairChains χ hχ z'' h'') e

end Chains

variable {G : Type} [Group G] {S₀ : Type (u + 1)} [Category.{0} S₀]
  {F : S₀ ⥤ HeckeActionOperad.{u + 1}}
  (h : Deck.Action G F) {e₀ e₁ : S₀} (he₀ : IsInitial e₀) (he₁ : IsTerminal e₁)

variable (e₁ F) in
/-- The operation of an arrow to a module. -/
@[reducible] def moduleWhole : ModuleOperation.{u + 1} :=
  ⟨F.obj e₀, F.obj e₁, F.map (he₀.to e₁)⟩

variable (hr : ∀ (σ : G) (e : S₀) (r : Fin (HeckeActionOperad.toFinPtd.obj (F.obj e)).card),
    positionMap HeckeActionOperad.toFinPtd ((h.act σ).app e ≫ F.map (he₁.from e)) r =
      some (ModuleOperation.modulePosition (F.obj e₁)))

/-- The maps of the operation of the elements of the group. -/
def moduleMove (σ : G) : moduleWhole F e₁ he₀ ⟶ moduleWhole F e₁ he₀ :=
  Deck.wholeMap h he₀ he₁ hr σ

theorem moduleMove_comp (σ τ : G) : moduleMove h he₀ he₁ hr σ ≫ moduleMove h he₀ he₁ hr τ =
    moduleMove h he₀ he₁ hr (σ * τ) := by
  refine Operation.Hom.ext ?_ ?_
  · exact (congrArg (fun f => f.app e₀) (h.act_mul σ τ)).symm
  · refine (congrArg (fun f => f.app e₁) (h.act_mul τ⁻¹ σ⁻¹)).symm.trans ?_
    exact congrArg (fun g => (h.act g).app e₁) (mul_inv_rev σ τ).symm

variable {l : ι → Fin (F.obj e₁).size} {z : PairLabels (ρ := moduleWhole F e₁ he₀) β l}
  (hl : IsStep (ρ := moduleWhole F e₁ he₀) l)
  (hk : ∀ σ, KeepsStep l l (moduleMove h he₀ he₁ hr σ))
  (m : ∀ σ, z.Move z (moduleMove h he₀ he₁ hr σ))

/-- **The chains of a family of pairs with an action.** -/
def actedPairs (hm : ∀ σ τ, (m σ).map.comp (m τ).map = (m (σ * τ)).map) :
    Deck.ActedChains he₀ he₁ hr (HeckeChain.toBase χ hχ) D.p where
  chain := pairChains χ hχ z hl
  chain_comp := pairChains_comp χ hχ z hl
  point σ := (m σ).map.toFunctor
  point_comp σ := (m σ).map.w
  point_mul σ τ := congrArg BasedFunctor.toFunctor (hm σ τ)
  move σ := (m σ).chainHom χ hχ hl hl (hk σ)
  isHomLift_move σ a := (m σ).isHomLift_chainHom χ hχ hl hl (hk σ) a
  move_mul σ τ a := (m σ).chainHom_comp χ hχ hl hl (hk σ) hl (moduleMove_comp h he₀ he₁ hr σ τ)
    (m τ) (m (σ * τ)) (hk τ) (hk _) a
      (CategoryTheory.Functor.congr_obj (congrArg BasedFunctor.toFunctor (hm σ τ)) a)

end SatakeTheory.MainEquivalence

end
