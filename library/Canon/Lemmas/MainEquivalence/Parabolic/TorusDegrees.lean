import Canon.Lemmas.MainEquivalence.ParabolicComodules.ConeDegrees
import Canon.Lemmas.MainEquivalence.Push.TypeDegree
import Canon.Lemmas.SatakeTheory.Tori.Modification.CharacterTorsor

/-!
# The degrees of a torsor of a torus

The lines of the characters of a torus for a torsor on a curve have degrees, and these are additive
in the character. They can be read off from each torsor that induces the given one.

## Main results

* `MainEquivalence.exists_hasFibreDegree_character`: the degrees.
* `MainEquivalence.hasFibreDegree_characterTorsor`: the degrees for a torsor that induces it.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsTheory.BunPicard LanglandsSpectral LanglandsStatement
open AlgebraicGeometry.Autoduality (IsDegreeClass)
open SatakeTheory.Tori (characterTorsor convMul_single lineClassAlong lineClassAlong_mul
  lineClassAlong_of_equivariant)
open scoped MonObj

namespace MainEquivalence

variable {k Λ : Type u} [Field k] [AddCommGroup Λ]

/-- Characters of a torus multiply as homomorphisms to the multiplicative group. -/
theorem characterMap_mul (χ χ' : Λ) :
    characterMap k χ * characterMap k χ' = characterMap k (χ + χ') := by
  refine (algHomEquivSpec_mul (WithConv.toConv _) (WithConv.toConv _)).symm.trans
    (congrArg algHomEquivSpec (AddMonoidAlgebra.algHom_ext (fun x ↦ ?_) ?_))
  · have h (χ : Λ) := AddMonoidAlgebra.mapDomainBialgHom_single (R := k) (zmultiplesHom Λ χ) x 1
    refine ((convMul_single _ _ x).trans (congrArg₂ _ (h χ) (h χ'))).trans
      (Eq.trans ?_ (h (χ + χ')).symm)
    simp [AddMonoidAlgebra.single_mul_single, smul_add]
  · ext

/-- A character of a torus, restricted along a homomorphism. -/
theorem groupMap_comp_characterMap_eq {H : Type u} [CommRing H] [HopfAlgebra k H]
    {ρ : AddMonoidAlgebra k Λ →ₐc[k] H} {χ : Λ} {g : GroupLike k H}
    (hg : ρ (AddMonoidAlgebra.single χ 1) = g) :
    groupMap ρ ≫ characterMap k χ = groupMap (groupLikeHom g) := by
  have h₁ := AddMonoidAlgebra.mapDomainBialgHom_single (R := k) (zmultiplesHom Λ χ) 1 1
  have h₂ := (congrArg ρ (h₁.trans (congrArg (AddMonoidAlgebra.single · 1) (one_zsmul χ)))).trans
    (hg.trans ((groupLikeHom_single g 1).trans (congrArg GroupLike.val (zpow_one g))).symm)
  have h : (ρ.comp (AddMonoidAlgebra.mapDomainBialgHom k (zmultiplesHom Λ χ)) :
      AddMonoidAlgebra k ℤ →ₐ[k] H) = groupLikeHom g := by
    refine AddMonoidAlgebra.algHom_ext' ?_ ?_
    · exact MonoidHom.ext_mint h₂
    · ext
  exact (groupMap_comp _ _).trans (congrArg algHomEquivSpec h)

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **The degrees of a torsor of a torus** on a curve are a homomorphism. -/
theorem exists_hasFibreDegree_character
    (F : SchemeTorsor ((Spec (.of (AddMonoidAlgebra k Λ))).asOver (Spec (CommRingCat.of k)))
      (X ⊗ Picard.specOver k k)) :
    ∃ d : Λ →+ ℤ, ∀ χ, HasFibreDegree (F.associatedBundle (FDComod.character k χ)) (d χ) := by
  have h (χ : Λ) : ∃ e, IsDegreeClass (lineClassAlong (characterMap k χ) F) e :=
    (exists_hasFibreDegree (inducedAlong (characterMap k χ) F).isInvertible_characterLine).imp
      fun _ h ↦ ⟨_, _, rfl, h⟩
  choose e he using h
  refine ⟨AddMonoidHom.mk' e fun χ χ' ↦ ?_, fun χ ↦ ?_⟩
  · have h := (he χ).mul (he χ')
    rw [← lineClassAlong_mul (characterMap_mul χ χ')] at h
    exact HasFibreDegree.eq (inducedAlong (characterMap k (χ + χ')) F).isInvertible_characterLine
      (IsLocalRing.closedPoint k) ((he _).hasFibreDegree rfl) (h.hasFibreDegree rfl)
  · obtain ⟨i⟩ := nonempty_characterLine_iso F χ
    exact ((he χ).hasFibreDegree rfl).of_iso i

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The degree of the line of a character for a torsor that induces one of the torus. -/
theorem hasFibreDegree_characterTorsor {S : Over (Spec (CommRingCat.of k))} {H : Type u}
    [CommRing H] [HopfAlgebra k H] {ρ : AddMonoidAlgebra k Λ →ₐc[k] H}
    {B : SchemeTorsor ((Spec (.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
    {F : SchemeTorsor ((Spec (.of (AddMonoidAlgebra k Λ))).asOver (Spec (CommRingCat.of k)))
      (X ⊗ S)} (t : TorsorMapAlong ρ B F) {χ : Λ} {g : GroupLike k H}
    (hg : ρ (AddMonoidAlgebra.single χ 1) = g) {d : ℤ}
    (h : HasFibreDegree (F.associatedBundle (FDComod.character k χ)) d) :
    HasFibreDegree (characterTorsor (groupLikeHom g) B).characterLine d := by
  obtain ⟨i⟩ := nonempty_characterLine_iso F χ
  have h₀ : IsDegreeClass (lineClassAlong (characterMap k χ) F) d := ⟨_, _, rfl, h.of_iso i.symm⟩
  rw [← lineClassAlong_of_equivariant (groupMap_comp_characterMap_eq hg) t.hom_proj t.act_hom] at h₀
  exact h₀.hasFibreDegree rfl

end MainEquivalence
