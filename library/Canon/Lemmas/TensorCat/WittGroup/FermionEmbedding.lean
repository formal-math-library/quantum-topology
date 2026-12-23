/-
The embedding of super vector spaces given by a fermion.
-/
import Canon.Lemmas.SemisimpleAbelian.FullSubcategory
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.IsingBraiding
import Canon.Lemmas.TensorCat.PointedBraided.Classification
import Canon.Lemmas.TensorCat.PointedBraided.Realisation
import Canon.Lemmas.TensorCat.SubcategoryCentralizer
import Canon.Lemmas.TensorCat.VecG.SuperLine
import Canon.TensorCat.SuperVec

/-!
# Fermions and embeddings of super vector spaces

* `TensorCat.exists_superVec_embedding`: a simple object `ψ` with `ψ ⊗ ψ ≅ 𝟙` and self-braiding
  `-1`, centralized by no simple object besides itself and the unit, gives a braided full
  embedding of super vector spaces whose image is its own centralizer.
* `TensorCat.IsIsingBraided.exists_superVec_embedding`: an Ising braided category has one.
-/

universe v u

open CategoryTheory MonoidalCategory groupCohomology
open Multiplicative (ofAdd)

namespace TensorCat

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k] {M : Type u} [Category.{v} M]
  [Preadditive M] [Linear k M] [MonoidalCategory M] [BraidedCategory M] [IsFusion k M]

omit [CharZero k] in
/-- A fermion that no other non-trivial simple object centralizes gives an embedding of super
vector spaces whose image contains its centralizer. -/
theorem exists_superVec_embedding {ψ : M} (hψ : Simple ψ) (hψ1 : IsEmpty (ψ ≅ 𝟙_ M))
    (hψψ : Nonempty (ψ ⊗ ψ ≅ 𝟙_ M)) (hβ : (β_ ψ ψ).hom = (-1 : k) • 𝟙 (ψ ⊗ ψ))
    (hc : ∀ Y : M, Simple Y → Centralize Y ψ → Nonempty (Y ≅ 𝟙_ M) ∨ Nonempty (Y ≅ ψ)) :
    ∃ (s : (SuperVec k).1 ⥤ M) (_ : s.Braided), s.Additive ∧ s.Linear k ∧ s.Full ∧ s.Faithful ∧
      centralizer s.essImage ≤ s.essImage := by
  classical
  let _ : RigidCategory M := IsMultitensor.rigidCategory k M
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := M)
  have := IsMultitensor.monoidalLinear (k := k) (C := M)
  let P : ObjectProperty M := fun X => Nonempty (X ≅ ψ)
  let K : ObjectProperty M := centralizer P
  have hK : IsFusion k K.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k K
  have hψK : K ψ := fun Y ⟨e⟩ => by
    refine Centralize.of_iso_right e.symm ?_
    rw [centralize_iff, hβ, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul]
    simp
  let ψK : K.FullSubcategory := ⟨ψ, hψK⟩
  have hψKs : Simple ψK := (SemisimpleAbelian.simple_fullSubcategory_iff (k := k) K ψK).2 hψ
  have h1K : Simple (𝟙_ K.FullSubcategory) := IsFusion.simple_unit k _
  have hne : IsEmpty (ψK ≅ 𝟙_ K.FullSubcategory) := ⟨fun e => hψ1.false (K.ι.mapIso e)⟩
  obtain ⟨d⟩ := hψψ
  let x : Multiplicative (ZMod 2) → K.FullSubcategory := fun g =>
    if g = 1 then 𝟙_ K.FullSubcategory else ψK
  have hcases : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = ofAdd 1 := by decide
  have h01 : (ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
  have hx1 : x 1 = 𝟙_ K.FullSubcategory := if_pos rfl
  have hxa : x (ofAdd 1) = ψK := if_neg h01
  have hxs : ∀ g, Simple (x g) := fun g => by
    rcases hcases g with rfl | rfl
    · rw [hx1]; exact h1K
    · rw [hxa]; exact hψKs
  have hx : IsGroupOfSimples x := by
    refine IsGroupOfSimples.of_simple_unit h1K hxs (fun X hX => ?_) fun g h => ?_
    · have hXs : Simple X.obj := (SemisimpleAbelian.simple_fullSubcategory_iff (k := k) K X).1 hX
      rcases hc X.obj hXs (X.property ψ ⟨Iso.refl ψ⟩) with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
      · refine ⟨1, ⟨K.isoMk e ≪≫ eqToIso hx1.symm⟩, fun g ⟨e'⟩ => ?_⟩
        rcases hcases g with rfl | rfl
        · rfl
        · exact (hne.false ((e' ≪≫ eqToIso hxa).symm ≪≫ K.isoMk e)).elim
      · refine ⟨ofAdd 1, ⟨(K.isoMk e : X ≅ ψK) ≪≫ eqToIso hxa.symm⟩, fun g ⟨e'⟩ => ?_⟩
        rcases hcases g with rfl | rfl
        · exact (hne.false ((K.isoMk e : X ≅ ψK).symm ≪≫ e' ≪≫ eqToIso hx1)).elim
        · rfl
    · rcases hcases g with rfl | rfl <;> rcases hcases h with rfl | rfl
      · rw [one_mul, hx1]; exact ⟨λ_ _⟩
      · rw [one_mul, hx1]; exact ⟨λ_ _⟩
      · rw [mul_one, hx1]; exact ⟨ρ_ _⟩
      · rw [show (ofAdd 1 * ofAdd 1 : Multiplicative (ZMod 2)) = 1 by decide, hx1, hxa]
        exact ⟨K.isoMk d⟩
  obtain ⟨ζ, F, hFb, hFe, hFx⟩ := hx.exists_isBraidedEquivalence_vecG (k := k)
  have := hFe.1.additive
  have := hFe.1.linear
  have := hFe.2
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := K.FullSubcategory)
  have hdiag : ∀ g, (ζ.1.2 g g : k) = ((VecG.sVecCocycle k).1.2 g g : k) := by
    have key : ∀ g (s : k), (β_ (x g) (x g)).hom = s • 𝟙 (x g ⊗ x g) →
        (ζ.1.2 g g : k) = s := by
      intro g s hs
      obtain ⟨e⟩ := hFx g
      have h := map_braiding_self_eq_smul F
        (VecG.braiding_self_of_iso_single (ζ := ζ) (Iso.refl (VecG.single k _ g)))
      have h' := braiding_self_eq_smul_of_iso e h
      obtain ⟨t⟩ := hx.tensor_iso g g
      have := hxs (g * g)
      have : Simple (x g ⊗ x g) := Simple.of_iso t
      exact smul_left_injective k (id_nonzero (x g ⊗ x g)) (h'.symm.trans hs)
    intro g
    rcases hcases g with rfl | rfl
    · rw [key 1 1]
      · simp [VecG.sVecCocycle_braid, VecG.zsign]
      · rw [hx1, one_smul, braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
    · rw [key (ofAdd 1) (-1)]
      · simp [VecG.sVecCocycle_braid, VecG.zsign]
      · rw [hxa]
        exact ObjectProperty.hom_ext _ hβ
  obtain ⟨G, hGb, hGt, hGe⟩ := VecG.isBraidedEquivalent_of_diag_eq (MulEquiv.refl _)
    (ζ := VecG.sVecCocycle k) (ζ' := ζ) fun g => Units.ext (hdiag g)
  let G' : (SuperVec k).1 ⥤ VecG k (mulAbelianCocycles₃.toCocycle ζ) := G
  let hG' : G'.Braided := hGb
  have : G'.Additive := hGt.additive
  have : G'.Linear k := hGt.linear
  have : G'.IsEquivalence := hGe
  refine ⟨G' ⋙ F ⋙ K.ι, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun W hW => ?_⟩
  have hW' : K W := by
    rintro Y ⟨e⟩
    obtain ⟨i⟩ := hFx (ofAdd 1)
    refine hW Y ⟨G'.objPreimage (VecG.single k _ (ofAdd 1)), ⟨?_⟩⟩
    exact (K.ι.mapIso (F.mapIso (G'.objObjPreimageIso _) ≪≫ i ≪≫ eqToIso hxa)) ≪≫ e.symm
  obtain ⟨Z, ⟨i⟩⟩ : ∃ Z, Nonempty ((G' ⋙ F).obj Z ≅ (⟨W, hW'⟩ : K.FullSubcategory)) :=
    ⟨_, ⟨(G' ⋙ F).objObjPreimageIso _⟩⟩
  exact ⟨Z, ⟨K.ι.mapIso i⟩⟩

/-- An Ising braided category contains super vector spaces as a subcategory that is its own
centralizer. -/
theorem IsIsingBraided.exists_superVec_embedding (h : IsIsingBraided k M) :
    ∃ (s : (SuperVec k).1 ⥤ M) (_ : s.Braided), s.Additive ∧ s.Linear k ∧ s.Full ∧ s.Faithful ∧
      centralizer s.essImage ≤ s.essImage := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := M)
  have := IsMultitensor.monoidalLinear (k := k) (C := M)
  obtain ⟨-, ψ, σ, hψ, hσ, hψ1, hall, hψψ, hψσ, hσψ', b, hb, hσσ⟩ :=
    (isIsing_iff_FPdimCat_eq_four k).2 h
  have := IsMultifusion.toIsSemisimple (k := k) (C := M)
  have : Simple (𝟙_ M) := IsFusion.simple_unit k M
  have hns : ¬ Simple b.pt := fun hs => by
    have : Mono b.inl := (SplitMono.mk b.fst b.inl_fst).mono
    have hne0 : b.inl ≠ 0 := fun h0 => id_nonzero (𝟙_ M) (by
      rw [← b.inl_fst, h0, Limits.zero_comp])
    have hiso : IsIso b.inl := (Simple.mono_isIso_iff_nonzero _).mpr hne0
    have h0 : b.snd = 0 := by rw [← cancel_epi b.inl, b.inl_snd, Limits.comp_zero]
    exact id_nonzero ψ (by rw [← b.inr_snd, h0, Limits.comp_zero])
  obtain ⟨e⟩ := hσσ
  have hσ1 : IsEmpty (σ ≅ 𝟙_ M) :=
    ⟨fun i => hns (Simple.of_iso (e.symm ≪≫ (i ⊗ᵢ i) ≪≫ λ_ (𝟙_ M)))⟩
  have hσψ : IsEmpty (σ ≅ ψ) :=
    ⟨fun i => hns (Simple.of_iso (e.symm ≪≫ (i ⊗ᵢ i) ≪≫ hψψ.some))⟩
  obtain ⟨hβ, hmon, -⟩ := exists_isingBraidingScalars k hψ hσ hψ1 hσ1 hσψ hall hψψ hψσ hσψ'
    ⟨b, hb, ⟨e⟩⟩
  refine TensorCat.exists_superVec_embedding k hψ hψ1 hψψ hβ fun Y hY hc => ?_
  rcases hall Y hY with h1 | h1 | ⟨⟨i⟩⟩
  · exact Or.inl h1
  · exact Or.inr h1
  · exfalso
    obtain ⟨l⟩ := hψσ
    have : Simple (ψ ⊗ σ) := Simple.of_iso l
    have hz : (2 : k) • 𝟙 (ψ ⊗ σ) = 0 := by
      rw [show (2 : k) = 1 - -1 by norm_num, sub_smul, one_smul, ← hmon,
        centralize_iff.mp (hc.of_iso_left i).symm, sub_self]
    rcases smul_eq_zero.1 hz with h2 | h2
    · exact two_ne_zero h2
    · exact id_nonzero _ h2

end TensorCat
