/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.CrossedRibbon.Examples
import Canon.Lemmas.FurtherTheory.CrossedRibbon.SMatrix
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.GCrossed.SelfExtension
import Canon.Lemmas.TensorCat.SplittingSimple

/-!
# Modular categories over the trivial group

A modular category, all in degree `1`, is a `G`-modular category for the trivial group `G`.

## Main results

* `TensorCat.BraidedGCrossed.isGModular_overPUnit`: it is `G`-modular.
* `TensorCat.BraidedGCrossed.exists_equiv_simpleClass_overPUnit`: its representative sets are those
  of the isomorphism classes of simple objects.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

noncomputable section

namespace TensorCat.BraidedGCrossed

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [BraidedCategory A]

variable (k A) in
/-- A fusion category, all in degree `1`, has a representative set of simple objects. -/
theorem exists_isRepresentativeSet_overPUnit [IsAlgClosed k] [IsFusion k A]
    [Finite (SimpleClass A)] : ∃ (n : ℕ) (I : Fin n → A),
      (overPUnit k A).grading.IsRepresentativeSet k (fun _ => n) fun _ => I := by
  classical
  let e := (Finite.equivFin (SimpleClass A)).symm
  let u := SimpleClass.unit k A
  let I : Fin (Nat.card (SimpleClass A)) → A := fun i => if e i = u then 𝟙_ A else (e i).out
  have hI : ∀ i, Nonempty (I i ≅ (e i).out) := fun i => by
    by_cases h : e i = u
    · exact ⟨eqToIso (if_pos h) ≪≫ (SimpleClass.nonempty_unit_out_iso k).some.symm ≪≫
        eqToIso (congrArg SimpleClass.out h.symm)⟩
    · exact ⟨eqToIso (if_neg h)⟩
  have hs (i) : Simple (I i) := Simple.of_iso (hI i).some
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := A)
  refine ⟨_, I, fun _ => (e.symm u).pos, ⟨e.symm u, if_pos (e.apply_symm_apply u)⟩,
    fun _ _ => Or.inl rfl, fun _ i => IsLocallyFinite.bijective_algebraMap_end k (I i), ?_, ?_⟩
  · rintro ⟨⟨⟩, i⟩ ⟨⟨⟩, j⟩ h f
    by_contra hf
    have := isIso_of_hom_simple hf
    refine h (congrArg (Sigma.mk PUnit.unit) (e.injective (SimpleClass.eq_of_nonempty_out_iso ?_)))
    exact ⟨(hI i).some.symm ≪≫ asIso f ≪≫ (hI j).some⟩
  · intro X
    obtain ⟨m, T, b, hT, ⟨hb⟩, ⟨φ⟩⟩ := exists_bicone_simple k X
    choose a ha using fun j => SimpleClass.exists_nonempty_iso_out (T j) (hT j)
    let g (j : Fin m) : T j ≅ I (e.symm (a j)) := (ha j).some ≪≫
      eqToIso (congrArg SimpleClass.out (e.apply_symm_apply (a j)).symm) ≪≫ (hI _).some.symm
    let c : Bicone fun j => I (e.symm (a j)) :=
      { pt := b.pt
        π := fun j => b.π j ≫ (g j).hom
        ι := fun j => (g j).inv ≫ b.ι j
        ι_π := fun j j' => by
          by_cases h : j = j'
          · subst h; simp
          · simp [bicone_ι_π_ne_assoc b h, h] }
    refine ⟨m, fun j => ⟨PUnit.unit, e.symm (a j)⟩, c, ⟨isBilimitOfTotal c ?_⟩, ⟨φ⟩⟩
    simpa [c] using IsBilimit.total hb

/-- The members of a representative set are the simple objects, up to isomorphism. -/
theorem exists_equiv_simpleClass_overPUnit {n : ℕ} {I : Fin n → A}
    (hI : (overPUnit k A).grading.IsRepresentativeSimples k 1 I) :
    ∃ e : Fin n ≃ SimpleClass A, ∀ i, Nonempty (I i ≅ (e i).out) := by
  refine Splitting.exists_equiv_simpleClass_self (k := k) hI.end_scalar hI.eq_zero fun X => ?_
  obtain ⟨m, s, p, q, h, -⟩ := DefectTQFT.KirbyColour.exists_splitting hI (X := X) (Or.inl rfl)
  exact ⟨m, fun a => ⟨s a, p a, q a⟩, h⟩

/-- The braiding of degree `1` is the braiding. -/
theorem trivialBraiding_overPUnit (X : A) (hX) (Y : A) :
    ((overPUnit k A).trivialBraiding X hX Y).hom = (β_ X Y).hom := by
  rw [trivialBraiding_hom, ofBraided_unitIso_hom_app]
  exact (congrArg (_ ≫ ·) (id_whiskerRight Y X)).trans (Category.comp_id _)

variable [MonoidalLinear k A] [RightRigidCategory A] [PivotalCategoryB A]

/-- **A modular category, all in degree `1`, is modular over the trivial group.** -/
theorem isGModular_overPUnit [IsAlgClosed k]
    (h : IsModular k (pivotalTwist A pivotalIso pivotalIso_naturality)) :
    (overPUnit k A).IsGModular := by
  classical
  obtain ⟨⟨hF, hR⟩, hfin, hdet⟩ := h
  have hR' : (overPUnit k A).IsGRibbon :=
    (FurtherTheory.CrossedRibbon.isGRibbon_ofBraided_iff _ _).2 hR
  obtain ⟨n, I, hI⟩ := exists_isRepresentativeSet_overPUnit k A
  have hbi : HasFiniteBiproducts A := by
    obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := A)
    exact Abelian.hasFiniteBiproducts
  have hsph : IsSpherical A := hR'.isSpherical
  refine ⟨⟨inferInstance, hR'.dual_mem _ _, hbi, _, _, hI⟩, hsph, hR', fun m J hJ => ?_⟩
  obtain ⟨e, he⟩ := exists_equiv_simpleClass_overPUnit hJ
  let _ : Fintype (SimpleClass A) := Fintype.ofEquiv _ e
  have h0 := Matrix.nondegenerate_iff_det_ne_zero.1 hdet
  rw [← Matrix.det_submatrix_equiv_self e] at h0
  refine isUnit_iff_ne_zero.2 ?_
  convert h0 using 3
  ext i j
  rw [Matrix.submatrix_apply, Matrix.of_apply, sMatrix, ← sPairing_congr _ (he i).some (he j).some,
    trivialBraiding_overPUnit, trivialBraiding_overPUnit, sPairing, ribbonTrace,
    pivotalTwist_hom_app_comp_drinfeldMorphism]
  exact congrArg (endScalar k) (IsSpherical.leftTrace_eq_rightTrace _)

end TensorCat.BraidedGCrossed

end
