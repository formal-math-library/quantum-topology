import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.MainEquivalence.LeviTwist.LeviPart
import Canon.Lemmas.MainEquivalence.LeviTwist.OppositeRadical
import Canon.Lemmas.MainEquivalence.LeviTwist.Proofs.DetClass
import Canon.Lemmas.MainEquivalence.LeviTwist.SectionsPullback
import Canon.Lemmas.MainEquivalence.Parabolic.Groups
import Canon.Lemmas.SatakeTheory.Parabolic.Connected
import Canon.Lemmas.SatakeTheory.Parabolic.Levi

/-!
# The determinant line of a group and that of a Levi subgroup

Let `P` be a parabolic subgroup of a reductive group `G`, with Levi subgroup `M`.  The Lie algebra
of `G` is as a representation of `M` the sum of that of `M` and of two dual representations.  So on
the stack of `P`-bundles on a curve the inverse images of the determinant lines of `G` and of `M`
differ by the square of a line, once the canonical bundle of the curve has a square root.

## Main results

* `MainEquivalence.LeviTwist.exists_detLine_levi`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory.BunPicard
open HopfAlgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence.LeviTwist

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver
  HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] [IsAlgClosed k]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]

section

variable {H A B : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing A]
  [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
  (j : H →ₐc[k] A) (r : B →ₐc[k] A) {M : StackModule
    (Bun.toBase (C := C) (G := (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of k))))}

/-- An identity of classes gives an isomorphism of lines. -/
theorem nonempty_iso_of_inducedPullback_eq (hM : M.IsLineBundle)
    (h : inducedPullback j C (Bun.isLineBundle_detAdjoint H C).class =
      inducedPullback r C ((Bun.isLineBundle_detAdjoint B C).class * (hM.class * hM.class)))
    {L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}
    {L' : StackLine (bunStack C ((Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of k))))}
    (hL : IsDetLine L) (hL' : IsDetLine L') :
    Nonempty (StackLine.Iso (L.pullback (bunStackMap C (algHomEquivSpec (j : H →ₐ[k] A))))
      ((L'.tensor ((sectionsLine hM).tensor (sectionsLine hM))).pullback
        (bunStackMap C (algHomEquivSpec (r : B →ₐ[k] A))))) := by
  have h₁ := Bun.isLineBundle_detAdjoint H C
  have h₂ := Bun.isLineBundle_detAdjoint B C
  have hT := h₂.tensor (hM.tensor hM)
  have hc : hT.class = h₂.class * (hM.class * hM.class) :=
    (hT.class_eq_mul h₂ (hM.tensor hM) (Iso.refl _)).trans
      (congrArg (h₂.class * ·) ((hM.tensor hM).class_eq_mul hM hM (Iso.refl _)))
  rw [← hc, inducedPullback_class, inducedPullback_class,
    StackModule.IsLineBundle.class_eq_iff] at h
  obtain ⟨e⟩ := h
  obtain ⟨i₁⟩ := nonempty_iso_sectionsLine hL h₁
  obtain ⟨i₂⟩ := nonempty_iso_sectionsLine hL' h₂
  exact ⟨(i₁.pullback _).trans ((sectionsPullbackIso j h₁).trans ((sectionsIso _ _ e).trans
    ((sectionsPullbackIso r hT).symm.trans (StackLine.Iso.pullback _
      ((sectionsTensorIso h₂ (hM.tensor hM)).symm.trans
        (i₂.symm.tensor (sectionsTensorIso hM hM).symm))))))⟩

end

variable [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)

include hH in
/-- The Lie algebra of a reductive group as a representation of a Levi subgroup: it is the sum of
that of the Levi subgroup and of two dual representations. -/
theorem exists_adjoint_iso {H' : Type u} [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
    [ConnectedSpace (PrimeSpectrum H')] {l : Λ →+ ℤ} {π : H →ₐc[k] H'}
    (hπ : ∀ a ∈ fixedIdeal (innerAction P.torus) l, π a = 0)
    (hinj : Function.Injective (PointDerivation.map π))
    (hrange : ∀ ξ, ξ ∈ idealLie k (fixedIdeal (innerAction P.torus) l) ↔
      ∃ η, PointDerivation.map π η = ξ) :
    ∃ N N' : FDComod.{u, u} k H', Nonempty (N' ≅ FDComod.dual N) ∧
      Nonempty ((adjointComodule k H).restrict π.toCoalgHom ≅
        FDComod.prod (adjointComodule k H') (FDComod.prod N N')) := by
  obtain ⟨B, hB0, -, hB⟩ := exists_lieInvariantForm hH
  obtain ⟨ι, _, R, F, -, -⟩ := P.exists_rootDecomposition hH
  exact ⟨_, _, nonempty_opposite_iso hB F hB0 hπ,
    ⟨(FDComod.isoOfBijective _ (bijective_sumMap _ hπ hinj hrange)).symm⟩⟩

include hH in
/-- **The determinant line of a Levi subgroup.**  On the stack of bundles of a parabolic subgroup
the determinant line of the group is that of the Levi subgroup times the square of a line from the
Levi subgroup. -/
theorem exists_detLine_levi {θ : C.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle C.hom)) (l : Λ →+ ℤ) :
    ∃ R : StackLine (bunStack C (leviGroup (innerAction P.torus) l)),
      ∀ (L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))
        (L' : StackLine (bunStack C (leviGroup (innerAction P.torus) l))),
        IsDetLine L → IsDetLine L' → Nonempty (StackLine.Iso
          (L.pullback (bunStackMap C (parabolicInclusion (innerAction P.torus) l)))
          ((L'.tensor (R.tensor R)).pullback
            (bunStackMap C (parabolicToLevi (innerAction P.torus) l)))) := by
  obtain ⟨N, N', ⟨e'⟩, ⟨e⟩⟩ := exists_adjoint_iso hH P
    (π := Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction P.torus) l))
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.2 ha) (map_mkBialgHom_injective _)
    (fun ξ => ⟨exists_map_mkBialgHom_eq _, fun ⟨η, hη⟩ => hη ▸ map_mkBialgHom_mem _ η⟩)
  have h := inducedPullback_class_detAdjoint (C := C)
    (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction P.torus) l))
    (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal (innerAction P.torus) l))
    (leviHom (innerAction P.torus) l) (fun V hV => exists_levi_subobject V) e e' hθ hθω
  exact ⟨_, fun L L' hL hL' => nonempty_iso_of_inducedPullback_eq _ _ _ h hL hL'⟩

end MainEquivalence.LeviTwist
