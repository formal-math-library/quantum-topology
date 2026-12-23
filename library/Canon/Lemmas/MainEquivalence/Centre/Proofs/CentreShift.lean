import Canon.Lemmas.InfinityCat.Stable.EndomorphismShift
import Canon.Lemmas.MainEquivalence.Centre.Proofs.HalfTwistedCentre

/-!
# The centre acts on shifts

A monoid that acts on a stable ∞-category acts on its homotopy category through the centre, and this
action commutes with the shifts.  So the action of a central subgroup of `G` on the half-twisted
crystals on the stack of `G`-bundles does.

## Main results

* `SatakeTheory.MainEquivalence.shift_map_centralAction`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  InfinityFoundations

/-- An action that commutes with the shifts still does so on a full subcategory. -/
theorem CategoryTheory.Functor.shift_map_restrictCentre {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.Full] [F.Faithful] [F.CommShift ℤ]
    {β : CatCenter D} {n : ℤ} (h : ∀ Y, (β.app Y)⟦n⟧' = β.app (Y⟦n⟧)) (X : C) :
    ((SatakeTheory.MainEquivalence.restrictCentre F β).app X)⟦n⟧' =
      (SatakeTheory.MainEquivalence.restrictCentre F β).app (X⟦n⟧) := by
  refine F.map_injective ?_
  rw [SatakeTheory.MainEquivalence.map_restrictCentre_app,
    ← cancel_mono ((F.commShiftIso n).hom.app X), F.commShiftIso_hom_naturality,
    SatakeTheory.MainEquivalence.map_restrictCentre_app, h]
  exact β.naturality _

namespace InfinityCat.MonoidAction

variable {C : SSet.{u}} {M : Type u} [Monoid M] (W : C ⊗ nerve (SingleObj M) ⟶ C)
  (hW : lift (𝟙 C) (SSet.const (basePoint M)) ≫ W = 𝟙 C)

/-- **The action of a monoid on a stable ∞-category commutes with the shifts.** -/
theorem shift_map_toCatCenter (hC : IsStableCategory C) (m : M) (n : ℤ) (a : hoFunctor.obj C) :
    letI := suspensionHasShift hC
    (shiftFunctor (hoFunctor.obj C) n).map ((toCatCenter W hW m).app a) =
      (toCatCenter W hW m).app ((shiftFunctor (hoFunctor.obj C) n).obj a) := by
  have := hC.quasicategory
  let := suspensionHasShift hC
  let e : Δ[1] ⟶ nerve (SingleObj M) := SSet.yonedaEquiv.symm (elementEdge m).edge
  let h : C ⊗ Δ[1] ⟶ C := C ◁ e ≫ W
  have h₀ : ι₀ ≫ h = 𝟙 C := hW
  have h₁ : ι₁ ≫ h = 𝟙 C := hW
  have key (b) : (toCatCenter W hW m).app b = (hoEndo h h₀ h₁).app b := by
    obtain ⟨x, rfl⟩ : ∃ x, hoObj x = b := ⟨b.as.as, rfl⟩
    rw [hoEndo_app]
    refine congrArg (fun d => Truncated.HomotopyCategory.homMk d) (Truncated.Edge.ext ?_)
    refine congrArg₂ (fun s t => W.app (op ⦋1⦌) (s, t)) (?_ : C.σ 0 x = _)
      (SSet.yonedaEquiv.apply_symm_apply (elementEdge m).edge).symm
    exact congrArg (fun t => C.map (Quiver.Hom.op t) x) (Subsingleton.elim _ _)
  exact (congrArg (shiftFunctor (hoFunctor.obj C) n).map (key a)).trans
    ((shift_map_hoEndo hC (suspensionShiftIso hC) h₀ h₁ n a).trans (key _).symm)

end InfinityCat.MonoidAction

open AlgebraicGeometry AlgebraicGeometry.SchemeTorsor ClassicalLanglands DerivedGeometry
  LanglandsStatement
open scoped MonObj

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X F G : Over (Spec (CommRingCat.of k))} [GrpObj F]
  [GrpObj G] {j : F ⟶ G} [IsMonHom j] (hj : IsCentralPoint j) {L : StackLine (bunStack X G)}
  (hL : ∀ z, bunCentre hj z ∈ lineStabiliser L)

/-- **The action of a central subgroup commutes with the shifts.** -/
theorem shift_map_centralAction (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F) (n : ℤ)
    (N : StableHomotopy (isStableCategory_halfTwisted L)) :
    ((centralAction hj hL z).app N)⟦n⟧' = (centralAction hj hL z).app (N⟦n⟧) := by
  let c := rootCentre L ⟨bunCentre hj z, hL z⟩
  have := (Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham).quasicategory
  exact (ofHalfTwisted L).shift_map_restrictCentre (β := (squareRootGerbe L).hoCentre c) (fun Y =>
    InfinityCat.MonoidAction.shift_map_toCatCenter _
      (squareRootGerbe L).lift_basePoint_centreAction
      (Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham) c n Y) N

end SatakeTheory.MainEquivalence

end
