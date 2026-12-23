/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.Picard.UniversalBundle
import Canon.Lemmas.ClassicalLanglands.Picard.NontrivialClasses
import Canon.Lemmas.LanglandsSpectral.HK.BundleSectionsBaseChange
import Canon.Lemmas.MainEquivalence.Parabolic.TorusDegrees
import Canon.Lemmas.SatakeTheory.TorusTorsors.OfLines
import Canon.Lemmas.StatementNotions.RankOne

/-!
# The family of all torsors of degree zero of a split torus

The torsors of a split torus on a curve whose lines have degree zero are the members of one family
over a power of the Jacobian. On a curve of positive genus its general members have no trivial lines
for given non-zero characters.

## Main results

* `AlgebraicGeometry.SplitTorus.exists_lineClasses`
* `AlgebraicGeometry.SplitTorus.exists_universalTorsor`
* `AlgebraicGeometry.SplitTorus.exists_opens_forall_not_iso`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Autoduality (IsDegreeClass)
open AlgebraicGeometry.Scheme (LineClass)
open AlgebraicGeometry.Scheme.LineClass (along)
open SatakeTheory.MainEquivalence (curveGenus)

namespace AlgebraicGeometry.SplitTorus

variable {k Λ : Type u} [Field k] [AddCommGroup Λ]

/-- The line of a character is invertible. -/
theorem isInvertible_character {Y : Over (Spec (CommRingCat.of k))}
    (F : SchemeTorsor (scheme k Λ) Y) (χ : Λ) :
    (F.associatedBundle (FDComod.character k χ)).IsInvertible :=
  StatementNotions.isInvertible_of_rank_one
    (Module.finrank_self k ▸ F.isTorsorAction.isLocallyFreeOfRank_associatedBundle _)

/-- The lines of an inverse image. -/
theorem along_character {Y Y' : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Y}
    {F : SchemeTorsor (scheme k Λ) Y} {E : SchemeTorsor (scheme k Λ) Y'}
    (m : SchemeTorsor.MapOver f E F) (χ : Λ) :
    along f (LineClass.mk _ (isInvertible_character F χ)) =
      LineClass.mk _ (isInvertible_character E χ) :=
  have := LanglandsSpectral.isIso_pullbackComparison m (FDComod.character k χ)
  LineClass.mk_eq_mk_iff.2 ⟨asIso (LanglandsSpectral.pullbackComparison m _)⟩

/-- **The lines of a torsor** of a split torus are additive in the character. -/
theorem exists_lineClasses {Y : Over (Spec (CommRingCat.of k))}
    (F : SchemeTorsor (scheme k Λ) Y) : ∃ c : Λ →+ Additive Y.left.LineClass,
      ∀ χ, (c χ).toMul = LineClass.mk _ (isInvertible_character F χ) :=
  ⟨AddMonoidHom.mk' (fun χ ↦ .ofMul
    (SatakeTheory.Tori.lineClassAlong (MainEquivalence.characterMap k χ) F)) fun χ χ' ↦
      congrArg Additive.ofMul
        (SatakeTheory.Tori.lineClassAlong_mul (MainEquivalence.characterMap_mul χ χ') F),
    fun χ ↦ Scheme.LineClass.mk_eq_mk_iff.2 (MainEquivalence.nonempty_characterLine_iso F χ)⟩

variable [IsAlgClosed k] {X S : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor (scheme k Λ) (X ⊗ S)} {I : Type*}

/-- If the lines of a basis of characters have degree zero, so have all. -/
theorem hasFibreDegree_zero_of_basis (b : Module.Basis I ℤ Λ)
    (h : ∀ i, HasFibreDegree (F.associatedBundle (FDComod.character k (b i))) 0) (χ : Λ) :
    HasFibreDegree (F.associatedBundle (FDComod.character k χ)) 0 := by
  obtain ⟨c, hc⟩ := exists_lineClasses F
  suffices H : IsDegreeClass (c χ).toMul 0 from H.hasFibreDegree (hc χ).symm
  refine Submodule.span_induction (p := fun χ _ ↦ IsDegreeClass (c χ).toMul 0) ?_ ?_ ?_ ?_
    (b.mem_span χ)
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, _, (hc _).symm, h i⟩
  · obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
    rw [map_zero]
    exact ⟨_, Scheme.Modules.isInvertible_unit _, rfl, hasFibreDegree_unit C⟩
  · intro x y _ _ hx hy
    rw [map_add]
    exact hx.mul hy
  · intro n x _ hx
    rw [map_zsmul, toMul_zsmul]
    exact mul_zero n ▸ hx.zpow n

variable (k Λ) in
/-- **All torsors of degree zero** of a split torus are members of one family over a proper
variety. -/
theorem exists_universalTorsor (X : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve X.hom] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] :
    ∃ (S : Over (Spec (CommRingCat.of k))) (F : SchemeTorsor (scheme k Λ) (X ⊗ S)),
      (IsProper S.hom ∧ IsIntegral S.left) ∧
      (∀ χ, HasFibreDegree (F.associatedBundle (FDComod.character k χ)) 0) ∧
      ∀ {Z : Over (Spec (CommRingCat.of k))} (E : SchemeTorsor (scheme k Λ) (X ⊗ Z)),
        Subsingleton Z.left → LocallyOfFiniteType Z.hom →
        (∀ χ, HasFibreDegree (E.associatedBundle (FDComod.character k χ)) 0) →
          ∃ s : Z ⟶ S, Nonempty (SchemeTorsor.MapOver (X ◁ s) E F) := by
  let b := Module.finBasis ℤ Λ
  obtain ⟨S, N, ⟨_, _, _⟩, hN, hS⟩ := ComplementaryLemmas.Picard.exists_universalBundles X 0
    (Module.finrank ℤ Λ)
  obtain ⟨F, hF⟩ := exists_torsor_of_lines b fun i ↦ (hN i).1
  have := LocallyOfFiniteType.isLocallyNoetherian S.hom
  refine ⟨S, F, ⟨‹_›, Scheme.isIntegral_of_connectedSpace_of_isDomain_stalk
    (Scheme.isDomain_stalk_of_smooth S.hom)⟩, hasFibreDegree_zero_of_basis b fun i ↦
      (hN i).2.of_iso (hF i).some.symm, fun {Z} E _ _ hE ↦ ?_⟩
  obtain ⟨s, hs⟩ := hS Z (fun i ↦ E.associatedBundle (FDComod.character k (b i))) ‹_›
    fun i ↦ ⟨isInvertible_character E _, hE _⟩
  have : LocallyOfFiniteType (X ⊗ Z).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst X.hom Z.hom ≫ X.hom))
  have := LocallyOfFiniteType.isLocallyNoetherian (X ⊗ Z).hom
  obtain ⟨e⟩ := nonempty_iso_of_lines b (F := E) (F' := F.pullback (X ◁ s)) fun i ↦
    have := LanglandsSpectral.isIso_pullbackComparison (.ofPullback F (X ◁ s))
      (FDComod.character k (b i))
    (hs i).some.symm ≪≫ (Scheme.Modules.pullback _).mapIso (hF i).some.symm ≪≫
      asIso (LanglandsSpectral.pullbackComparison (.ofPullback F (X ◁ s)) _)
  exact ⟨s, ⟨(SchemeTorsor.MapOver.ofIso e).compOver (.ofPullback F _) (Category.id_comp _)⟩⟩

/-- **The general members** of the family of all torsors of degree zero on a curve of positive genus
have no trivial lines for given non-zero characters. -/
theorem exists_opens_forall_not_iso [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [CharZero k]
    (hg : curveGenus X ≠ 0) [IsIntegral S.left]
    (hF : ∀ χ, HasFibreDegree (F.associatedBundle (FDComod.character k χ)) 0)
    (hS : ∀ E : SchemeTorsor (scheme k Λ) (X ⊗ 𝟙_ _),
      (∀ χ, HasFibreDegree (E.associatedBundle (FDComod.character k χ)) 0) →
        ∃ s : 𝟙_ _ ⟶ S, Nonempty (SchemeTorsor.MapOver (X ◁ s) E F))
    {R : Set Λ} (hR : R.Finite) (h0 : 0 ∉ R) :
    ∃ W : S.left.Opens, (W : Set S.left).Nonempty ∧
      ∀ {Z : Over (Spec (CommRingCat.of k))} {E : SchemeTorsor (scheme k Λ) (X ⊗ Z)} {s : Z ⟶ S},
        SchemeTorsor.MapOver (X ◁ s) E F → Nonempty Z.left → Set.range s.left ⊆ W → ∀ α ∈ R,
          ¬Nonempty (E.associatedBundle (FDComod.character k α) ≅
            SheafOfModules.unit (X ⊗ Z).left.ringCatSheaf) := by
  classical
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  have key (α : Λ) (hα : α ≠ 0) : ∃ W : S.left.Opens, (W : Set S.left).Nonempty ∧
      ∀ {Z : Over (Spec (CommRingCat.of k))} (t : Z ⟶ S), Nonempty Z.left →
        Set.range t.left ⊆ W → along (X ◁ t) (LineClass.mk _ (isInvertible_character F α)) ≠ 1 := by
    let b := Module.finBasis ℤ Λ
    obtain ⟨i, hi⟩ : ∃ i, b.repr α i ≠ 0 := by
      by_contra! h
      exact hα (b.repr.map_eq_zero_iff.1 (Finsupp.ext h))
    obtain ⟨v, hv, hvi⟩ := Autoduality.exists_isDegreeClass_zpow_ne_one hg hi
    let w : _ → (X ⊗ 𝟙_ (Over (Spec (CommRingCat.of k)))).left.LineClass := Pi.mulSingle i v
    have hw : w i = v := by simp [w]
    have hw' {j} (hj : j ≠ i) : w j = 1 := by simp [w, hj]
    choose N hN hNv using fun j ↦ LineClass.mk_surjective (w j)
    obtain ⟨E, hE⟩ := exists_torsor_of_lines b hN
    have hEv (j) : LineClass.mk _ (isInvertible_character E (b j)) = w j :=
      (LineClass.mk_eq_mk_iff.2 (hE j)).trans (hNv j)
    obtain ⟨s, ⟨m⟩⟩ := hS E <| hasFibreDegree_zero_of_basis b fun j ↦ by
      refine IsDegreeClass.hasFibreDegree ?_ (hEv j)
      obtain rfl | hj := eq_or_ne j i
      · rwa [hw]
      · rw [hw' hj]
        exact ⟨_, Scheme.Modules.isInvertible_unit _, rfl, hasFibreDegree_unit C⟩
    refine Autoduality.exists_opens_along_ne_one ⟨_, _, rfl, hF α⟩ (s := s) ?_
    obtain ⟨c, hc⟩ := exists_lineClasses E
    have hcb (j) : c (b j) = .ofMul (w j) :=
      congrArg Additive.ofMul ((hc _).trans (hEv j))
    rw [along_character m, ← hc, ← b.sum_repr α, map_sum, Finset.sum_eq_single i]
    · rwa [map_zsmul, hcb, hw]
    · intro j _ hj
      rw [map_zsmul, hcb, hw' hj]
      exact zsmul_zero _
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  choose! W hW hWα using key
  have hR0 {α} (hα : α ∈ R) : α ≠ 0 := fun h ↦ h0 (h ▸ hα)
  refine ⟨hR.toFinset.inf W, ⟨genericPoint S.left, ?_⟩, fun {Z E s} m hZ hs α hα e ↦
    hWα α (hR0 hα) s hZ (hs.trans (SetLike.coe_subset_coe.2
      (Finset.inf_le (hR.mem_toFinset.2 hα)))) ?_⟩
  · simp only [TopologicalSpace.Opens.coe_finset_inf, Finset.inf_set_eq_iInter, Set.mem_iInter]
    exact fun α hα ↦ ((genericPoint_spec S.left).mem_open_set_iff (W α).2).2
      ((Set.univ_inter _).symm ▸ hW α (hR0 (hR.mem_toFinset.1 hα)))
  · rw [along_character m]
    exact LineClass.mk_eq_one_iff.2 e

end AlgebraicGeometry.SplitTorus

end
