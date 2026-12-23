import Canon.Lemmas.AffineGroup.AdjointDeterminant
import Canon.Lemmas.MainEquivalence.Lines.LineDegree
import Canon.Lemmas.MainEquivalence.Parabolic.ExtremalDegrees
import Canon.Lemmas.MainEquivalence.Truncation.OpenUnions
import Canon.Lemmas.SatakeTheory.Tori.Modification.CharacterLines

/-!
# Bundles on which all characters have given degrees

The characters of a reductive group are determined by their restrictions to a maximal torus, so they
form a finitely generated group. The degree of the line of a character on a bundle is additive in
the character. So the bundles on which the line of each character has a given degree are an open
part of the stack of bundles.

## Main results

* `HopfAlgebra.BorelTorus.eq_of_isGroupLikeElem`: characters and their restrictions to the torus.
* `MainEquivalence.hasFibreDegree_groupLikeHom_mul`: additivity.
* `MainEquivalence.isOpenPart_forall_hasFibreDegree`: the open part.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra LanglandsSpectral LanglandsStatement PositiveGradedBialgebra SatakeTheory.Tori
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Characters of a reductive group are determined by their restrictions to a maximal torus.** -/
theorem HopfAlgebra.BorelTorus.eq_of_isGroupLikeElem {k H Λ : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (hH : IsReductive k H) (P : BorelTorus k H Λ) {a b : H} (ha : IsGroupLikeElem k a)
    (hb : IsGroupLikeElem k b) (h : P.torus a = P.torus b) : a = b := by
  obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus hH
  have := Fintype.ofFinite ι
  have hc := ha.mul hb.antipode
  have h₁ : P.torus (a * antipode k b) = AddMonoidAlgebra.single 0 1 := by
    rw [map_mul, h, ← map_mul, hb.mul_antipode_cancel, map_one]
    rfl
  have h₂ (ξ η : PointDerivation k H) :
      PointDerivation.toForm k H ⁅ξ, η⁆ (a * antipode k b) = 0 := by
    simp [PointDerivation.toForm_lie, LinearMap.convMul_apply, hc.comul_eq_tmul_self, mul_comm]
  have h₃ (i) : PointDerivation.toForm k H (D.rootVec i) (a * antipode k b) = 0 := by
    have := h₂ (torusLie P.torus (corootMap k R i)) (D.rootVec i)
    rwa [D.lie_corootMap_self, map_smul, LinearMap.smul_apply,
      smul_eq_zero_iff_right two_ne_zero] at this
  have h₄ := eq_one_of_isGroupLikeElem hc fun ξ => by
    obtain ⟨l, c, rfl⟩ := D.exists_eq_add_sum ξ
    rw [map_add, LinearMap.add_apply, toForm_torusLie, h₁, characterForm_single, map_sum,
      LinearMap.sum_apply]
    simp [h₃]
  simpa [mul_assoc, hb.antipode_mul_cancel] using congrArg (· * b) h₄

open scoped MonObj

namespace MainEquivalence

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup
  HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

/-- The product of two characters, as maps to the multiplicative group. -/
theorem algHomEquivSpec_groupLikeHom_mul {k L : Type u} [Field k] [CommRing L] [HopfAlgebra k L]
    (g g' : GroupLike k L) :
    algHomEquivSpec (groupLikeHom g : AddMonoidAlgebra k ℤ →ₐ[k] L) *
      algHomEquivSpec (groupLikeHom g' : AddMonoidAlgebra k ℤ →ₐ[k] L) =
        algHomEquivSpec (groupLikeHom (g * g') : AddMonoidAlgebra k ℤ →ₐ[k] L) := by
  refine ((congrArg algHomEquivSpec (AddMonoidAlgebra.algHom_ext (fun x => ?_)
    (Subsingleton.elim _ _))).trans
      (algHomEquivSpec_mul (WithConv.toConv _) (WithConv.toConv _))).symm
  refine Eq.trans ?_ (convMul_single _ _ x).symm
  refine (groupLikeHom_single _ _).trans (Eq.trans ?_
    (congrArg₂ _ (groupLikeHom_single g x) (groupLikeHom_single g' x)).symm)
  rw [mul_zpow]
  rfl

section Degrees

variable {k L : Type u} [Field k] [IsAlgClosed k] [CommRing L] [HopfAlgebra k L]
  {X S : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- The line of the trivial character has degree zero. -/
theorem hasFibreDegree_groupLikeHom_one (Q : SchemeTorsor (hopfGroup k L) (X ⊗ S)) :
    HasFibreDegree (characterTorsor (groupLikeHom (1 : GroupLike k L)) Q).characterLine 0 := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  have h := lineClassAlong_mul (algHomEquivSpec_groupLikeHom_mul (1 : GroupLike k L) 1) Q
  simp only [mul_one] at h
  obtain ⟨i⟩ := Scheme.LineClass.mk_eq_one_iff.1 (left_eq_mul.1 h)
  exact (hasFibreDegree_unit C).of_iso i.symm

/-- **The degrees of the lines of characters add.** -/
theorem hasFibreDegree_groupLikeHom_mul (Q : SchemeTorsor (hopfGroup k L) (X ⊗ S))
    {g g' : GroupLike k L} {d d' : ℤ}
    (h : HasFibreDegree (characterTorsor (groupLikeHom g) Q).characterLine d)
    (h' : HasFibreDegree (characterTorsor (groupLikeHom g') Q).characterLine d') :
    HasFibreDegree (characterTorsor (groupLikeHom (g * g')) Q).characterLine (d + d') := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨i⟩ := Scheme.LineClass.mk_eq_mk_iff.1
    (lineClassAlong_mul (algHomEquivSpec_groupLikeHom_mul g g') Q)
  exact (h.tensorObj C h' (SchemeTorsor.isInvertible_characterLine _)
    (SchemeTorsor.isInvertible_characterLine _)).of_iso i.symm

end Degrees

/-- **The bundles on which all characters have given degrees** are an open part. -/
theorem isOpenPart_forall_hasFibreDegree {k L Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing L] [HopfAlgebra k L] [Algebra.FiniteType k L] [ConnectedSpace (PrimeSpectrum L)]
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (hL : IsReductive k L) (P : BorelTorus k L Λ) (q : Λ →+ ℤ) :
    (bunStack X P.ambientGroup).IsOpenPart fun Q : BunPoint X P.ambientGroup =>
      ∀ (W : FDComod.{u, u} k L) (c : L) (χ : Λ), Module.finrank k W = 1 →
        (∀ w : W, W.coact w = w ⊗ₜ[k] c) → P.torus c = AddMonoidAlgebra.single χ 1 →
          HasFibreDegree (Q.torsor.associatedBundle W) (q χ) := by
  -- the weights of the characters
  let S : AddSubgroup Λ :=
    { carrier := {χ | ∃ g : GroupLike k L, P.torus g = AddMonoidAlgebra.single χ 1}
      zero_mem' := ⟨1, map_one _⟩
      add_mem' := by
        rintro _ _ ⟨g, hg⟩ ⟨g', hg'⟩
        refine ⟨g * g', ?_⟩
        rw [GroupLike.val_mul, map_mul, hg, hg', AddMonoidAlgebra.single_mul_single, one_mul]
      neg_mem' := by
        rintro χ ⟨g, hg⟩
        refine ⟨g⁻¹, left_inv_eq_right_inv (a := P.torus g) ?_ ?_⟩
        · rw [← map_mul, ← GroupLike.val_mul, inv_mul_cancel, GroupLike.val_one, map_one]
        · rw [hg, AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]
          rfl }
  have hS : S.FG := by
    rw [← AddSubgroup.toIntSubmodule_toAddSubgroup S, ← Submodule.fg_iff_addSubgroup_fg]
    exact IsNoetherian.noetherian _
  obtain ⟨T, hT⟩ := (AddSubgroup.fg_iff_addSubmonoid_fg S).1 hS
  choose g hg using fun t : T => show (t : Λ) ∈ S from hT.le (AddSubmonoid.subset_closure t.2)
  have h := DerivedGeometry.ClassicalPrestack.isOpenPart_iInf fun t : T =>
    isOpenPart_hasFibreDegree (X := X) (FDComod.characterObj (g t : L) (g t).2)
      (Module.finrank_self k) (q t)
  refine (congrArg _ (funext fun Q => propext ⟨fun h W c χ hW hc hχ => ?_, fun h t => ?_⟩)).mp h
  · have key (χ : Λ) (hχ : χ ∈ AddSubmonoid.closure (T : Set Λ)) : ∃ g' : GroupLike k L,
        P.torus g' = AddMonoidAlgebra.single χ 1 ∧
          HasFibreDegree (characterTorsor (groupLikeHom g') Q.torsor).characterLine (q χ) := by
      induction hχ using AddSubmonoid.closure_induction with
      | mem χ hχ =>
        obtain ⟨i⟩ := nonempty_characterLine_iso_of_coact Q.torsor (g := g ⟨χ, hχ⟩)
          (W := FDComod.characterObj _ (g ⟨χ, hχ⟩).2) (Module.finrank_self k) fun _ => rfl
        exact ⟨_, hg ⟨χ, hχ⟩, (h ⟨χ, hχ⟩).of_iso i.symm⟩
      | zero => exact ⟨1, map_one _, (map_zero q).symm ▸ hasFibreDegree_groupLikeHom_one _⟩
      | add χ χ' _ _ h h' =>
        obtain ⟨g, hg, hd⟩ := h
        obtain ⟨g', hg', hd'⟩ := h'
        refine ⟨g * g', ?_, map_add q χ χ' ▸ hasFibreDegree_groupLikeHom_mul _ hd hd'⟩
        rw [GroupLike.val_mul, map_mul, hg, hg', AddMonoidAlgebra.single_mul_single, one_mul]
    have := Module.nontrivial_of_finrank_pos (hW.symm ▸ one_pos : 0 < Module.finrank k W)
    have hc' := W.isGroupLikeElem_of_coact hc
    obtain ⟨g', hg', hd⟩ := key χ (hT.ge ⟨⟨c, hc'⟩, hχ⟩)
    obtain rfl : c = g' := P.eq_of_isGroupLikeElem hL hc' g'.2 (hχ.trans hg'.symm)
    obtain ⟨i⟩ := nonempty_characterLine_iso_of_coact Q.torsor hW hc
    exact hd.of_iso i
  · exact h _ _ _ (Module.finrank_self k) (fun _ => rfl) (hg t)

end MainEquivalence

end
