import Canon.Lemmas.LanglandsStatement.Whittaker.RhoTorsorExists
import Canon.Lemmas.MainEquivalence.Chart.FrameExists
import Canon.Lemmas.MainEquivalence.Torus.Pinning
import Canon.Lemmas.MainEquivalence.VacuumUnique.TorusBundleMaps
import Canon.Lemmas.FurtherProofs.LoopAtlas.Generation

/-!
# Frames of the torus bundle `ρ(ω)`

The torus bundle `ρ(ω)` is the push-out of a line along the sum of the positive coroots.  So it has
a frame whose transition is the value of this cocharacter at a unit.  Such a point is a product of
root elements.

## Main results

* `MainEquivalence.exists_torusFrame_of_isRhoTorsor`: the frame.
* `HopfAlgebra.CellDatum.tor_mem_elementary_of_mem_closure`: products of root elements.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsTheory.BunPicard MainEquivalence.VacuumUnique
open Multiplicative (ofAdd)

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

namespace HopfAlgebra.CellDatum

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι Λ Y : Type*} [AddCommGroup Λ]
  [AddCommGroup Y] (D : CellDatum k H ι Λ Y) {R : Type*} [CommRing R] [Algebra k R]

/-- The values at units of sums of coroots are products of root elements. -/
theorem tor_mem_elementary_of_mem_closure {l : Λ →+ ℤ}
    (hl : l ∈ AddSubgroup.closure (Set.range fun i ↦ (D.P.coroot' i).toAddMonoidHom)) (a : Rˣ) :
    D.tor (cocharacterPoint l.toIntLinearMap a) ∈ D.elementary R := by
  induction hl using AddSubgroup.closure_induction with
  | mem l hl =>
    obtain ⟨i, rfl⟩ := hl
    exact D.cotor_mem_elementary i a
  | zero =>
    convert one_mem (D.elementary R)
    rw [← torusPoint_one D.torus]
    exact congrArg _ (MonoidHom.ext fun χ => by simp [cocharacterPoint])
  | add l l' _ _ h h' =>
    convert mul_mem h h'
    refine Eq.trans (congrArg D.tor (MonoidHom.ext fun χ => ?_)) (torusPoint_mul D.torus _ _)
    simp [cocharacterPoint, zpow_add]
  | neg l _ h =>
    convert inv_mem h using 1
    refine eq_inv_of_mul_eq_one_right ?_
    rw [tor, tor, ← torusPoint_mul, ← torusPoint_one D.torus]
    exact congrArg _ (MonoidHom.ext fun χ => by simp [cocharacterPoint])

end HopfAlgebra.CellDatum

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {P : Pinning k H Λ} {F : SchemeTorsor P.toBorelTorus.torusGroup X} {θ : X.left.Modules}

/-- **The torus bundle `ρ(ω)` has a frame** whose transition is the value of the sum of the positive
coroots at a unit. -/
theorem exists_torusFrame_of_isRhoTorsor (hθ : θ.IsLocallyFreeOfRank 1)
    (hF : IsRhoTorsor P.toBorelTorus θ F) : ∃ (w : TorusFrame F) (a : w.curve.Aˣ),
      w.point = cocharacterPoint (∑ᶠ l ∈ P.positiveCoroots, l).toIntLinearMap a := by
  have : AlgebraicGeometry.IsIntegral X.left := CurveBridge.isIntegral X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let l : Λ →+ ℤ := ∑ᶠ l ∈ P.positiveCoroots, l
  let f : Λ →+ ULift.{u} ℤ := AddEquiv.ulift.symm.toAddMonoidHom.comp l
  obtain ⟨T, -⟩ := exists_torusPinning (ULift.{u} ℤ) k
  obtain ⟨F₀, hF₀⟩ := SplitTorus.exists_pushoutTorsor
    (AddEquiv.ulift : ULift.{u} ℤ ≃+ ℤ).toAddMonoidHom hθ
  obtain ⟨w⟩ := nonempty_torusFrame (P := T.toBorelTorus) F₀
  let E : SchemeTorsor P.toBorelTorus.torusGroup X := inducedAlong (torusMap k f) F₀
  have hl (χ : Λ) : l χ = ∑ᶠ c ∈ P.positiveCoroots, c χ := by
    have h := finite_positiveCoroots P.toBorelTorus
    rw [finsum_mem_eq_finite_toFinset_sum _ h, ← AddMonoidHom.finsetSum_apply]
    exact congrArg (fun c : Λ →+ ℤ => c χ) (finsum_mem_eq_finite_toFinset_sum _ h)
  have hE : IsRhoTorsor P.toBorelTorus θ E := fun χ => by
    obtain ⟨i⟩ := StatementNotions.nonempty_associatedBundle_inducedAlong
      (AddMonoidAlgebra.mapDomainBialgHom k f) F₀ (FDComod.character k χ)
    rw [restrict_character] at i
    exact ⟨i ≪≫ (hF₀ (f χ)).some ≪≫ eqToIso (congrArg _ (hl χ))⟩
  obtain ⟨e⟩ := hE.nonempty_iso hF
  let q : TorusBundleMap (P₁ := T) (P₂ := P) f F₀ F :=
    { hom := toInducedAlong (torusMap k f) F₀ ≫ e.hom.hom
      hom_proj := by
        rw [Category.assoc]
        exact (congrArg (_ ≫ ·) e.hom.hom_proj).trans (toInducedAlong_proj _ _)
      act_hom := by
        refine (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ e.hom.hom) (act_toInducedAlong (torusMap k f) F₀)).trans ?_)
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e.hom.act_hom).trans ?_)
        rw [comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc] }
  refine ⟨q.frame w, w.point.toHomUnits (ofAdd ⟨1⟩), MonoidHom.ext fun χ => ?_⟩
  let z : Multiplicative (ULift.{u} ℤ) := ofAdd ⟨1⟩
  have h : f.toMultiplicative χ = z ^ l χ.toAdd :=
    congrArg ofAdd (ULift.ext _ _ (mul_one (l χ.toAdd)).symm)
  have h' : w.point (z ^ l χ.toAdd) = ((w.point.toHomUnits z ^ l χ.toAdd : w.curve.Aˣ) :
      w.curve.A) := congrArg Units.val (map_zpow w.point.toHomUnits z (l χ.toAdd))
  exact (congrArg w.point h).trans h'

end MainEquivalence

end
