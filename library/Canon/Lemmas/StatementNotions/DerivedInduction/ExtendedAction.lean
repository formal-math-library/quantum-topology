/-
Actions of a larger algebra of chains.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.ActionNaturality
import Canon.Lemmas.FurtherProofs.BlobAction.LinearComplexes
import Canon.Lemmas.StatementNotions.ChainPairing.Components
import Canon.Lemmas.StatementNotions.DerivedInduction.InducedMaps
import Canon.Lemmas.StatementNotions.DerivedInduction.Retract

/-!
# Extending the action of a simplicial group to a larger simplicial monoid

Let the chains of a simplicial group `G` act on a complex as in `ActionData`, and let `G` be a
simplicial submonoid of `E` such that the inclusion of the chains is a quasi-isomorphism.  Then the
chains of `E` act on the complex.

## Main definitions

* `FurtherProofs.BlobAction.ActionData.IsExtendedAction`: the actions of the chains of `E`.

## Main results

* `FurtherProofs.BlobAction.ActionData.exists_isExtendedAction_of_π₀`: there is an action in which
  a vertex of `E` acts as a given vertex of `G` in its component does.
* `FurtherProofs.BlobAction.ActionData.exists_isExtendedAction`: the case that `G` has all
  vertices of `E`.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open scoped MonObj
open FieldTheoryResults.BlobAction StatementNotions.ChainPairing StatementNotions.SimplicialMonoid
open StatementNotions.DerivedInduction
open _root_.BlobAction (restrictLeft)

universe u v w

noncomputable section

/-- The restrictions of a pairing to homologous elements are homotopic. -/
theorem BlobAction.homotopy_restrictLeft {R : Type u} [CommRing R]
    {X Y Z : ChainComplex (ModuleCat.{u} R) ℕ} (a : X ⊗ Y ⟶ Z) {x x' : X.X 0} (c : X.X 1)
    (hc : (X.d 1 0).hom c = x - x') :
    Nonempty (Homotopy (restrictLeft a x) (restrictLeft a x')) := by
  refine ⟨FurtherProofs.BlobAction.homotopyOfLinear _ _
    (fun q => pairing a (add_comm 1 q) c) (fun y => ?_) fun q y => ?_⟩
  · refine (pairing_leibniz a (add_comm 1 0) rfl c y).trans ?_
    rw [dif_pos (by omega), dif_neg (by omega), smul_zero, add_zero]
    refine (congrArg (fun z => pairing a (zero_add 0) z y) hc).trans ?_
    rw [map_sub]
    rfl
  · refine (congrArg (· + _) (pairing_leibniz a (add_comm 1 (q + 1)) rfl c y)).trans ?_
    rw [dif_pos (by omega), dif_pos (by omega), pow_one, neg_smul, one_smul]
    refine (neg_add_cancel_right _ _).trans ?_
    refine (congrArg (fun z => pairing a (zero_add (q + 1)) z y) hc).trans ?_
    rw [map_sub]
    rfl

namespace FurtherProofs.BlobAction

/-- The vertex `1` acts on the total complex as the identity. -/
theorem StrictAction.unitFactor_total {R : Type (max v w)} [CommRing R]
    {E : SimplicialObject MonCat.{v}}
    {M : SimplicialObject (ChainComplex (ModuleCat.{max v w} R) ℕ)} (α : StrictAction E M) :
    unitFactor ((chainAlgebra.{v, w} R).obj E).X (BlobAction.total M) ≫ α.total = 𝟙 _ := by
  have h : vertexAct α.simplexAction ⟨1⟩ = 𝟙 M := by
    refine NatTrans.ext (funext fun n => ?_)
    show α.act n (E.map (SimplexCategory.const n.unop ⦋0⦌ 0).op 1) = 𝟙 _
    rw [map_one, map_one]
    rfl
  refine (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 ?_)
  refine (unit_left_iff _ _ (𝟙 _)).2 fun {n} y => ?_
  refine (pairing_totalAction_vertex α.simplexAction ⟨1⟩ y).trans ?_
  rw [h]
  suffices e : ((mapTotal (𝟙 M)).f n).hom = LinearMap.id from congr($e y)
  exact total_ext fun q s _ y => mapTotal_incl (𝟙 M) q s n y

/-- Two squares that commute up to homotopy, side by side. -/
theorem homotopy_comp_squares {R : Type*} [Ring R] {X Y Z X' Y' Z' : ChainComplex (ModuleCat R) ℕ}
    {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'} {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    (h₁ : Nonempty (Homotopy (a ≫ f') (f ≫ b))) (h₂ : Nonempty (Homotopy (b ≫ g') (g ≫ c))) :
    Nonempty (Homotopy (a ≫ f' ≫ g') ((f ≫ g) ≫ c)) :=
  ⟨(Homotopy.ofEq (Category.assoc _ _ _).symm).trans <| (h₁.some.compRight g').trans <|
    (Homotopy.ofEq (Category.assoc _ _ _)).trans <| (h₂.some.compLeft f).trans <|
      Homotopy.ofEq (Category.assoc _ _ _).symm⟩

namespace ActionData

variable {k : Type (max v w)} [CommRing k] {G : SimplicialObject GrpCat.{v}}
  {E : SimplicialObject MonCat.{v}} (D : ActionData.{v, w} k G) (j : G ⋙ forget₂ GrpCat MonCat ⟶ E)

/-- The strict module over the larger algebra of chains. -/
abbrev extendedModel : ChainComplex (ModuleCat.{max v w} k) ℕ :=
  inducedModule ((chainAlgebra.{v, w} k).map j)
    (D.actL.strictAction D.proper D.le_top D.supp_top).total_assoc

/-- The map to the strict module over the larger algebra. -/
abbrev toExtendedModel : D.model ⟶ D.extendedModel j :=
  toInduced ((chainAlgebra.{v, w} k).map j)
    (D.actL.strictAction D.proper D.le_top D.supp_top).total_assoc

/-- The action on the strict module over the larger algebra. -/
abbrev extendedAct : ((chainAlgebra.{v, w} k).obj E).X ⊗ D.extendedModel j ⟶ D.extendedModel j :=
  inducedAct ((chainAlgebra.{v, w} k).map j)
    (D.actL.strictAction D.proper D.le_top D.supp_top).total_assoc

variable {j}

theorem exists_homotopyEquiv_toExtendedModel (hj : ∀ n, Function.Injective (j.app n))
    (h : QuasiIso ((chainAlgebra.{v, w} k).map j).hom) :
    ∃ e : HomotopyEquiv D.model (D.extendedModel j), e.hom = D.toExtendedModel j := by
  obtain ⟨r, hr, ⟨H⟩⟩ := exists_retraction_of_quasiIso (simplices.{v, w}.map j)
    (fun n σ τ e => ULift.ext _ _ (hj n congr(ULift.down $e))) h
  exact exists_homotopyEquiv_toInduced _ _ hr H (StrictAction.unitFactor_total _)

variable {C : ChainComplex (ModuleCat.{max v w} k) ℕ}

variable (j) in
/-- Actions of the larger algebra of chains that come from the strict module. -/
def IsExtendedAction (φ : C ⟶ D.complex) (e : ((chainAlgebra.{v, w} k).obj E).X ⊗ C ⟶ C) : Prop :=
  ∃ (ψ : D.complex ⟶ D.model) (χ : HomotopyEquiv C (D.extendedModel j)), D.IsComparison ψ ∧
    Nonempty (Homotopy χ.hom (φ ≫ ψ ≫ D.toExtendedModel j)) ∧
    Nonempty (Homotopy e (transferredAction (D.extendedAct j) χ.hom χ.inv))

theorem homotopy_restrictLeft_toExtendedModel (g : G _⦋0⦌) : Nonempty (Homotopy
    (restrictLeft D.modelAct
      (simplexChain k (K := simplices.{v, w}.obj (G ⋙ forget₂ GrpCat MonCat)) ⟨g⟩) ≫
        D.toExtendedModel j)
    (D.toExtendedModel j ≫ restrictLeft (D.extendedAct j)
      (simplexChain k (K := simplices.{v, w}.obj E) ⟨j.app (op ⦋0⦌) g⟩))) := by
  have h := homotopy_restrictLeft_toInduced ((chainAlgebra.{v, w} k).map j)
    (D.actL.strictAction D.proper D.le_top D.supp_top).total_assoc
    (simplexChain k (K := simplices.{v, w}.obj (G ⋙ forget₂ GrpCat MonCat)) ⟨g⟩)
  have e : ((chainAlgebra.{v, w} k).map j).hom.f 0
      (simplexChain k (K := simplices.{v, w}.obj (G ⋙ forget₂ GrpCat MonCat)) ⟨g⟩) =
        simplexChain k (K := simplices.{v, w}.obj E) ⟨j.app (op ⦋0⦌) g⟩ :=
    chainComplexMap_simplexChain k (simplices.{v, w}.map j) _
  rwa [e] at h

/-- **The action**, with given values on the vertices: the vertex `p` acts as a vertex `s p` of the
simplicial group in the same component does. -/
theorem exists_isExtendedAction_of_π₀ (hj : ∀ n, Function.Injective (j.app n))
    (s : E _⦋0⦌ → G _⦋0⦌) (hs : ∀ p, SSet.π₀.mk (X := simplices.{v, w}.obj E) ⟨p⟩ =
      SSet.π₀.mk (X := simplices.{v, w}.obj E) ⟨j.app (op ⦋0⦌) (s p)⟩)
    (h : QuasiIso ((chainAlgebra.{v, w} k).map j).hom)
    (φ : HomotopyEquiv C D.complex) (F : G _⦋0⦌ → (C ⟶ C))
    (hF : ∀ g, Nonempty (Homotopy (F g ≫ φ.hom) (φ.hom ≫ D.value g))) :
    ∃ e, D.IsExtendedAction j φ.hom e ∧ ∀ p, restrictLeft e
      (simplexChain k (K := simplices.{v, w}.obj E) ⟨p⟩) = F (s p) := by
  obtain ⟨ψ, hψ⟩ := D.exists_isComparison
  obtain ⟨ω, hω⟩ := D.exists_homotopyEquiv_toExtendedModel hj h
  let : MonObj ((simplices.{v, w}.obj E).chainComplex (ModuleCat.of k k)) :=
    ((chainAlgebra.{v, w} k).obj E).mon
  have key (g : (simplices.{v, w}.obj E) _⦋0⦌) : Nonempty (Homotopy
      (F (s g.down) ≫ φ.hom ≫ ψ.hom ≫ ω.hom)
      ((φ.hom ≫ ψ.hom ≫ ω.hom) ≫ restrictLeft (D.extendedAct j) (simplexChain k g))) := by
    have h := D.homotopy_restrictLeft_toExtendedModel (j := j) (s g.down)
    rw [← hω] at h
    obtain ⟨c, hc⟩ := SSet.exists_d_eq_simplexChain_sub k (hs g.down).symm
    obtain ⟨H⟩ := _root_.BlobAction.homotopy_restrictLeft (D.extendedAct j) c hc
    obtain ⟨H'⟩ := homotopy_comp_squares (hF (s g.down))
      (homotopy_comp_squares (hψ.homotopy_value D _) h)
    exact ⟨H'.trans (H.compLeft _)⟩
  obtain ⟨e, he, hv, -⟩ := _root_.BlobAction.exists_action_of_homotopyEquiv
    (K := simplices.{v, w}.obj E) (D.extendedAct j) (inducedAct_assoc _ _) (φ.trans (ψ.trans ω))
    (fun g => F (s g.down)) key
  exact ⟨e, ⟨ψ.hom, φ.trans (ψ.trans ω), hψ,
    ⟨Homotopy.ofEq (congrArg (φ.hom ≫ ψ.hom ≫ ·) hω)⟩, he⟩, fun p => hv ⟨p⟩⟩

/-- **The action** of a larger algebra with the same vertices, with given values on these. -/
theorem exists_isExtendedAction (hj : ∀ n, Function.Injective (j.app n))
    (hv : Function.Surjective (j.app (op ⦋0⦌))) (h : QuasiIso ((chainAlgebra.{v, w} k).map j).hom)
    (φ : HomotopyEquiv C D.complex) (F : G _⦋0⦌ → (C ⟶ C))
    (hF : ∀ g, Nonempty (Homotopy (F g ≫ φ.hom) (φ.hom ≫ D.value g))) :
    ∃ e, D.IsExtendedAction j φ.hom e ∧ ∀ g, restrictLeft e
      (simplexChain k (K := simplices.{v, w}.obj E) ⟨j.app (op ⦋0⦌) g⟩) = F g := by
  choose s hs using hv
  obtain ⟨e, he, hv⟩ := D.exists_isExtendedAction_of_π₀ hj s (fun p => by rw [hs]) h φ F hF
  exact ⟨e, he, fun g => (hv _).trans (congrArg F (hj _ (hs (j.app _ g))))⟩

variable {D} in
/-- An action is associative up to homotopy and the first operation of an A∞ module. -/
theorem IsExtendedAction.exists_aInfinityModule {φ : C ⟶ D.complex}
    {e : ((chainAlgebra.{v, w} k).obj E).X ⊗ C ⟶ C} (h : D.IsExtendedAction j φ e) :
    Nonempty (Homotopy (μ ▷ C ≫ e) ((α_ _ _ _).hom ≫ _ ◁ e ≫ e)) ∧
      ∃ m : ChainFactorization.AInfinityModule ((chainAlgebra.{v, w} k).obj E) C, ∀ p q a b,
        m.op 1 ![DirectSum.lof k ℕ _ p a] (DirectSum.lof k ℕ (fun l => C.X l) q b) =
          DirectSum.lof k ℕ (fun l => C.X l) (p + q) (pairing e rfl a b) := by
  obtain ⟨ψ, χ, -, -, ⟨he⟩⟩ := h
  exact _root_.BlobAction.exists_aInfinityModule_of_homotopy_transferredAction (D.extendedAct j)
    (inducedAct_assoc _ _) χ.homotopyInvHomId e he

/-- **Naturality** of the action. -/
theorem IsExtendedAction.naturality {G' : SimplicialObject GrpCat.{v}} {D : ActionData.{v, w} k G}
    {D' : ActionData.{v, w} k G'} {θ : G ⟶ G'} (f : D.Hom D' θ) {E' : SimplicialObject MonCat.{v}}
    {j' : G' ⋙ forget₂ GrpCat MonCat ⟶ E'} {ϑ : E ⟶ E'}
    (hθ : j ≫ ϑ = Functor.whiskerRight θ (forget₂ GrpCat MonCat) ≫ j')
    {C' : ChainComplex (ModuleCat.{max v w} k) ℕ} {φ : C ⟶ D.complex} {φ' : C' ⟶ D'.complex} {e e'}
    (he : D.IsExtendedAction j φ e) (he' : D'.IsExtendedAction j' φ' e') (γ : C ⟶ C')
    (hγ : Nonempty (Homotopy (γ ≫ φ') (φ ≫ f.complex))) :
    Nonempty (Homotopy ((((chainAlgebra.{v, w} k).map ϑ).hom ⊗ₘ γ) ≫ e') (e ≫ γ)) := by
  obtain ⟨ψ, χ, hψ, ⟨h⟩, ⟨he⟩⟩ := he
  obtain ⟨ψ', χ', hψ', ⟨h'⟩, ⟨he'⟩⟩ := he'
  have hι : (chainAlgebra.{v, w} k).map j ≫ (chainAlgebra.{v, w} k).map ϑ =
      (chainAlgebra.{v, w} k).map (Functor.whiskerRight θ (forget₂ GrpCat MonCat)) ≫
        (chainAlgebra.{v, w} k).map j' := by
    rw [← Functor.map_comp, ← Functor.map_comp, hθ]
  let F := inducedMap (D.actL.strictAction D.proper D.le_top D.supp_top).total_assoc hι
    (D'.actL.strictAction D'.proper D'.le_top D'.supp_top).total_assoc f.modelAct_mapTotal
  obtain ⟨H⟩ := homotopy_comp_squares hγ (homotopy_comp_squares (f.homotopy_complex hψ hψ')
    ⟨Homotopy.ofEq (toInduced_inducedMap _ hι _ f.modelAct_mapTotal).symm⟩)
  exact _root_.BlobAction.nonempty_homotopy_action_naturality (D.extendedAct j) (D'.extendedAct j')
    χ χ' ((chainAlgebra.{v, w} k).map ϑ).hom F γ
    (Homotopy.ofEq (inducedAct_inducedMap _ hι _ f.modelAct_mapTotal).symm)
    ((h'.compLeft γ).trans (H.trans (h.symm.compRight F))) he he'

end ActionData

end FurtherProofs.BlobAction

end
