import Canon.Lemmas.MainEquivalence.Centre.Proofs.HalfTwistedCentre
import Canon.Lemmas.MainEquivalence.Contraction.GerbeParts
import Canon.Lemmas.MainEquivalence.LocallyClosed.Proofs.PartTriangle
import Canon.Lemmas.MainEquivalence.PrincipalSteps.Proofs.BundleBound
import Canon.Lemmas.MainEquivalence.Translates.TrivialLines
import Canon.Lemmas.MainEquivalence.Truncation.Proofs.OverOpenParts
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup

/-!
# Crystals on bundles with a trivial line and their translates

Let a torsor of a central subgroup have a line along a character that is not trivial.  Twists by the
torsor move the bundles whose line along the character is trivial away from each other.  So crystals
that are generated on these bundles have no maps to their translates.

## Main results

* `SatakeTheory.MainEquivalence.eq_zero_of_translate`: translates away from a locus.
* `SatakeTheory.MainEquivalence.eq_zero_of_lineClassAlong_ne_one`: bundles with a trivial line.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.SchemeTorsor ClassicalLanglands DerivedGeometry
open LanglandsTheory.BunPicard LanglandsStatement
open AlgebraicGeometry.Scheme.LineClass (along along_along along_one)
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open LanglandsTheory.Kashiwara (CutOut)
open SatakeTheory.OneLabel (ZeroOver)
open SatakeTheory.Tori (lineClassAlong lineClassAlong_twist)
open _root_.MainEquivalence
open scoped MonObj

namespace SatakeTheory.MainEquivalence

/-- **Crystals generated on a locus have no maps to translates** that move the locus into the
complement of a closed locus around it. -/
theorem eq_zero_of_translate {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}
    {L : StackLine X} {F : X.toBasedCategory ⥤ᵇ X.toBasedCategory}
    {e : StackLine.Iso L (L.pullback F)} {P S O : Set (squareRootGerbe L).obj}
    (h : CutOut (squareRootGerbe L) S O) (hS : P ⊆ S)
    (hO : ∀ a ∈ P, (squareRootGerbeMap F e).obj a ∈ O)
    {M N : StableHomotopy (isStableCategory_halfTwisted L)}
    (hM : ∀ Z, ZeroOver P ((ofHalfTwisted L).obj Z) → ∀ f : M ⟶ Z, f = 0)
    (hN : ∀ Z, ZeroOver P ((ofHalfTwisted L).obj Z) → ∀ f : N ⟶ Z, f = 0)
    (f : M ⟶ (pullHalfTwisted F e).obj N) : f = 0 := by
  obtain ⟨N₁, C, t, g, d, hT, h₁, h₂⟩ := exists_partTriangle h ((ofHalfTwisted L).obj N)
  obtain rfl : g = 0 := eq_zero_of_halfTwisted L hN (fun y hy => h₂ y (hS hy)) g
  obtain ⟨r, hr⟩ := Triangle.coyoneda_exact₂ _ hT (𝟙 _) comp_zero
  have hN' : ZeroOver O ((ofHalfTwisted L).obj N) := h₁.of_retract ⟨r, t, hr.symm⟩
  refine hM _ (fun y hy => ?_) f
  have h₃ := (zeroOver_pullback_iff (G := squareRootGerbeMap F e)).2 fun y hy => hN' y hy.1
  rw [← Functor.comp_obj, pullHalfTwisted_comp_ofHalfTwisted]
  exact h₃ y (hO _ hy)

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {F : Over (Spec (CommRingCat.of k))} [GrpObj F] {j : F ⟶ hopfGroup k H} [IsMonHom j]
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- **Crystals on bundles with a trivial line have no maps to translates** by a torsor whose line is
not trivial. -/
theorem eq_zero_of_lineClassAlong_ne_one (hG : HopfAlgebra.IsReductive k H)
    (hj : SchemeTorsor.IsCentralPoint j) (χ : hopfGroup k H ⟶ multiplicativeGroup k) [IsMonHom χ]
    {ξ : SchemeTorsor F X} (hξ : lineClassAlong (j ≫ χ) ξ ≠ 1) (e')
    {P : Set (squareRootGerbe L).obj}
    (hP : ∀ a ∈ P, lineClassAlong χ (BunPoint.torsor (SquareRootPoint.point (L := L) a)) = 1)
    {M N : StableHomotopy (isStableCategory_halfTwisted L)}
    (hM : ∀ Z, ZeroOver P ((ofHalfTwisted L).obj Z) → ∀ f : M ⟶ Z, f = 0)
    (hN : ∀ Z, ZeroOver P ((ofHalfTwisted L).obj Z) → ∀ f : N ⟶ Z, f = 0)
    (f : M ⟶ (translation hj ξ e').obj N) : f = 0 := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  refine eq_zero_of_translate (((isOpenPart_lineClassAlong C χ).squareRootGerbe L).cutOut fun a _ =>
    exists_finiteType_squareRootGerbe hG L a) (fun a ha b m hb hUb => ?_) (fun a ha => ?_) hM hN f
  · let b' : BunPoint X (hopfGroup k H) := SquareRootPoint.point (L := L) b
    have hb' : Nontrivial b'.algebra := hb
    obtain ⟨p, hp⟩ := Ideal.exists_maximal b'.algebra
    refine hUb p.ResidueField (CommAlgCat.ofHom (IsScalarTower.toAlgHom k b'.algebra _)) ?_
    rw [lineClassAlong_of_hom χ (SquareRootPoint.Hom.point (L := L) m), hP a ha, along_one,
      along_one]
  · intro K _ _ φ h
    have := isMonHom_centralMul hj
    have hρ : lift (𝟙 (hopfGroup k H)) 1 ≫ centralMul j = 𝟙 _ := by
      rw [centralMul, MonObj.comp_mul, lift_fst, lift_snd_assoc, MonObj.one_comp, mul_one]
    have hψ : lift 1 (𝟙 F) ≫ centralMul j ≫ χ = j ≫ χ := by
      rw [centralMul, ← Category.assoc, MonObj.comp_mul, lift_fst, lift_snd_assoc, Category.id_comp,
        one_mul]
    let b : BunPoint X (hopfGroup k H) := SquareRootPoint.point (L := L) a
    have hc : lineClassAlong χ (twist (centralMul j) b.torsor (ξ.pullback (fst X _))) =
        along (fst X _) (lineClassAlong (j ≫ χ) ξ) := by
      rw [lineClassAlong_twist hρ χ hψ, hP a ha, one_mul]
      exact SatakeTheory.Tori.mk_characterLine_of_mapOver (inducedMapOver (j ≫ χ) (.ofPullback ξ _))
    refine hξ (eq_one_of_along_fst_eq_one C (K := K) ?_)
    rw [← whiskerLeft_fst X (testHom φ), ← along_along, ← h]
    exact congrArg _ hc.symm

end SatakeTheory.MainEquivalence

end
