/-
The ample generator is the positive generator of the group of line bundles.
-/
import Canon.Lemmas.Supplements.BasicLineBundle.DeterminantRoot

/-!
# The positive generator of the group of line bundles

Let `G` be a simple simply connected complex group. On the stack of `G`-bundles on a curve every
line bundle is a power of one of them or the inverse of a power. The inverse of this generator is
one too, but only one of the two has positive powers with sections. Its powers by Dynkin indices are
inverse to determinants of cohomology, and it is the ample generator.

## Main results

* `Supplements.isAmpleGenerator_iff_sections_ne_bot`: **the ample generator is the generator whose
  powers have sections.**
* `Supplements.isAmpleGenerator_iff_isDeterminantRoot`: **the ample generator is the root of
  determinant bundles.**
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry HopfAlgebra StatementNotions ClassicalLanglands FurtherProofs
open LieAlgebra LieAlgebra.IsKilling
open scoped Matrix.Norms.L2Operator

/-- A line bundle isomorphic to an ample generator is one. -/
theorem StatementNotions.IsAmpleGenerator.of_iso {k : Type u} [Field k] {Y : Type w} [Category.{v} Y]
    {π : Y ⥤ Over (Spec (CommRingCat.of k))} {P : ObjectProperty Y} {L M : StackModule π}
    (hL : IsAmpleGenerator P L) (i : M ≅ L) : IsAmpleGenerator P M := by
  have hpow (m : ℕ) : Nonempty (M.tensorPow m ≅ L.tensorPow m) := by
    induction m with
    | zero => exact ⟨Iso.refl _⟩
    | succ m ih => exact ⟨StackModule.tensorIsoOfIso ih.some i⟩
  obtain ⟨hL, hg, hne, hU, c, m, N, hc, hm, hs, hN, ⟨j⟩⟩ := hL
  refine ⟨isLineBundle_of_iso i hL, fun L' h => (hg L' h).imp fun m => Or.imp
    (Nonempty.map (· ≪≫ (hpow m).some.symm)) (Nonempty.map fun e =>
      StackModule.tensorIsoOfIso (Iso.refl _) (hpow m).some ≪≫ e ≪≫ (hpow 0).some.symm), hne, hU, c,
    m, N, hc, hm, fun h => hs ?_, hN,
    ⟨j ≪≫ (StackModule.pullbackFunctor P.ι).mapIso (hpow m).some.symm⟩⟩
  obtain ⟨E⟩ := StackModule.nonempty_sections_equiv (hpow m).some
  rw [← Submodule.subsingleton_iff_eq_bot] at h ⊢
  exact E.symm.toEquiv.subsingleton

namespace Supplements

variable {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom] {A : Type}
  [CommRing A] [HopfAlgebra ℂ A] {n : ℕ} {K : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
  [CompactSpace K] {L : Type} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L]
  [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
  (hK : IsSimplyConnectedCompactForm (K.toSubmonoid.map (Matrix.unitaryGroup (Fin n) ℂ).subtype) φ)
  {κ : K →* WithConv (A →ₐ[ℂ] ℂ)} (hκ : IsComplexification κ)
  {N : StackModule (Bun.toBase (C := X)
    (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))))}

include hK hκ

variable (X) in
/-- There is an ample generator to which all roots of determinant bundles are isomorphic, and all
generators with sections. -/
theorem exists_isAmpleGenerator :
    ∃ M : StackModule (Bun.toBase (C := X)
        (G := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ)))),
      IsAmpleGenerator Bun.IsSemistable M ∧
      (∀ (b : LinearMap.BilinForm ℂ (PointDerivation ℂ A))
        (T : LieSubalgebra ℂ (PointDerivation ℂ A)), T.IsLongRootNormalized b →
          ∀ N, FurtherNotions.IsDeterminantRoot X b N → Nonempty (N ≅ M)) ∧
      ∀ N : StackModule _, N.IsLineBundle →
        (∃ m : ℕ, Nonempty (M ≅ N.tensorPow m) ∨
          Nonempty (M.tensor (N.tensorPow m) ≅ N.tensorPow 0)) →
        (∃ m, 0 < m ∧ (N.tensorPow m).sections ≠ ⊥) → Nonempty (N ≅ M) := by
  have := VerlindeRow.finiteType_of_isComplexification hκ
  obtain ⟨g, hg⟩ := StableMappingClass.Moduli.exists_isOfType
    (CurveField.Complex.Surface (StackVerlinde.Bridge.RationalFunctions X))
  obtain ⟨H, _, _, a, r, C, e, he, hint⟩ := VerlindeRow.exists_isFactorDecomposition_unit K L φ hK
  obtain ⟨η, β, hβ, -, M, hM, -, hample, -, -⟩ :=
    VerlindeRow.exists_ampleLineBundle_of_isComplexification hK he hint hg X
      ⟨(StackVerlinde.Bridge.surfaceHomeo X).symm⟩ hκ
  have := isKilling_of_equiv η
  have := AffineDatum.isSimple_of_lieEquiv inferInstance η
  obtain ⟨_, θ, D, hD, hroot⟩ := CompactFactors.exists_cellDatum_of_base hK (.refl K) hκ a
    ((Equiv.uniqueSigma fun _ : Unit => Fin r).symm.trans e) hint
  obtain ⟨F, -, -, hlong, hvec⟩ := AffineDatum.exists_of_lieEquiv (he.isFiniteType ())
    (he.isIndecomposable ()) (e := (Equiv.uniqueSigma fun _ : Unit => Fin r).symm.trans e)
    (fun i j => he.pairing_eq () i j) θ
  obtain ⟨_, hF⟩ : ∃ T : LieSubalgebra ℂ (PointDerivation ℂ A), T.IsLongRootNormalized F.form :=
    ⟨_, FurtherNotions.isLongRootNormalized_comap θ.symm (fun x y => by simp) hlong⟩
  have hvec' (a) := hvec a _ (hroot a)
  obtain rfl : β = F.form := CompactFactors.eq_of_isLongRootNormalized
    (FurtherNotions.isLongRootNormalized_comap η.symm (fun x y => by simp) hβ) hF
  refine ⟨M, hample, fun b T hb N hN => ?_, fun N hN hgen ⟨m, hm, hs⟩ => ?_⟩
  · obtain rfl : b = F.form := CompactFactors.eq_of_isLongRootNormalized hb hF
    exact hN.nonempty_iso hD hvec' hM
  · obtain ⟨-, -, -, -, -, l, -, -, hl, hl', -⟩ := hample
    exact nonempty_iso_of_sections_ne_bot hD hvec' hM hl hl' hN hgen hm hs

/-- **The ample generator is the generator whose powers have sections**: a line bundle is the ample
generator if and only if every line bundle is a power of it or the inverse of one and some positive
power of it has a non-zero section. -/
theorem isAmpleGenerator_iff_sections_ne_bot : IsAmpleGenerator Bun.IsSemistable N ↔
    N.IsLineBundle ∧
      (∀ M : StackModule _, M.IsLineBundle → ∃ m : ℕ, Nonempty (M ≅ N.tensorPow m) ∨
        Nonempty (M.tensor (N.tensorPow m) ≅ N.tensorPow 0)) ∧
      ∃ m, 0 < m ∧ (N.tensorPow m).sections ≠ ⊥ := by
  obtain ⟨M, hM, -, h⟩ := exists_isAmpleGenerator X hK hκ
  refine ⟨fun ⟨h1, h2, _, _, _, m, _, _, hm, hs, _⟩ => ⟨h1, h2, m, hm, hs⟩, fun ⟨h1, h2, h3⟩ => ?_⟩
  exact hM.of_iso (h N h1 (h2 M hM.1) h3).some

/-- **The ample generator is the root of determinant bundles**: a line bundle is the ample generator
if and only if its power by the Dynkin index of every representation is inverse to the normalised
determinant of cohomology. -/
theorem isAmpleGenerator_iff_isDeterminantRoot {b : LinearMap.BilinForm ℂ (PointDerivation ℂ A)}
    {T : LieSubalgebra ℂ (PointDerivation ℂ A)} (hb : T.IsLongRootNormalized b) :
    IsAmpleGenerator Bun.IsSemistable N ↔ FurtherNotions.IsDeterminantRoot X b N := by
  have := VerlindeRow.finiteType_of_isComplexification hκ
  obtain ⟨M, hM, h, -⟩ := exists_isAmpleGenerator X hK hκ
  exact ⟨fun hN => (exists_root hK hκ hN).2.2 b T hb, fun hN => hM.of_iso (h b T hb N hN).some⟩

end Supplements
