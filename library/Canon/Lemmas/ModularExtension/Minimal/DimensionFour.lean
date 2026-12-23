import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.ModularExtension.Sixteen.CentralizerCriterion
import Canon.Lemmas.ModularExtension.SixteenFold
import Canon.Lemmas.ModularExtension.Minimal.CentralizingDimension
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.ModularExtension.Basic
import Canon.TensorCat.GlobalDim

/-!
# Minimal extensions of super vector spaces are the extensions of dimension four

Let `M` be a braided fusion category over `ℂ` with trivial Müger centre and `ι : sVec ⥤ M` a
linear braided full embedding, with image `D`, a fusion subcategory of dimension `2`.  The
formula `dim D * dim D' = dim M` for the centralizer `D'` of `D`
(`TensorCat.sum_squaredNorm_mul_sum_centralizer`) gives `dim M = 2 * dim D'`.  As `D` is
symmetric it lies in `D'`, and the dimension of a non-empty set of simple objects is not zero,
so `D' = D` exactly when `dim M = 4`.

* `TensorCat.isMinimalExtension_sVec_iff_centralizer_essImage`: the centralizer clause of a
  minimal extension of `sVec` says that the image is its own centralizer.
* `TensorCat.centralizer_essImage_eq_iff_globalDim_eq_four`: this happens exactly when
  `dim M = 4`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] (ι : SVec.1 ⥤ M) [ι.Braided]

/-- A linear braided full embedding of `sVec` in a braided fusion category with trivial Müger
centre is a minimal extension exactly when its image is its own centralizer. -/
theorem isMinimalExtension_sVec_iff_centralizer_essImage [IsFusion ℂ M] [ι.Additive]
    [ι.Linear ℂ] [ι.Full] [ι.Faithful] (hM : HasTrivialMugerCenter M) :
    IsMinimalExtension ι ↔ centralizer ι.essImage = ι.essImage := by
  have hmap : (mugerCenter SVec.1).map ι = ι.essImage := by
    rw [SVec.mugerCenter_eq_top]
    ext Y
    constructor
    · rintro h
      obtain ⟨X, -, ⟨e⟩⟩ := (ObjectProperty.prop_map_iff _ _ _).1 h
      exact ⟨X, ⟨e⟩⟩
    · rintro ⟨X, ⟨e⟩⟩
      exact (ObjectProperty.prop_map_iff _ _ _).2 ⟨X, trivial, ⟨e⟩⟩
  exact ⟨fun h => (congrArg centralizer hmap).symm.trans h.centralizer_map_mugerCenter,
    fun h => ⟨‹_›, hM, ‹_›, ‹_›, ‹_›, ‹_›, (congrArg centralizer hmap).trans h⟩⟩

/-- **Dimension four.**  For a linear braided full embedding of `sVec` in a braided fusion
category `M` with trivial Müger centre, the image is its own centralizer exactly when
`dim M = 4`. -/
theorem centralizer_essImage_eq_iff_globalDim_eq_four [RightRigidCategory M] [IsFusion ℂ M]
    [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful] (hM : HasTrivialMugerCenter M) :
    centralizer ι.essImage = ι.essImage ↔ globalDim ℂ M = 4 := by
  classical
  have hfin : Finite (SimpleClass M) := SimpleClass.finite_of_isFiniteAbelian ℂ M
  let _ : Fintype (SimpleClass M) := Fintype.ofFinite _
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := M)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := M)
  have := IsLocallyFinite.hasFiniteBiproducts ℂ M
  have : Limits.HasFiniteBiproducts SVec.1 := IsLocallyFinite.hasFiniteBiproducts ℂ SVec.1
  let _ := IsLocallyFinite.toAbelian ℂ SVec.1
  let _ := IsLocallyFinite.toAbelian ℂ M
  have hD : IsThickMonoidal ι.essImage := isThickMonoidal_essImage ι
  have h1s : Simple (𝟙_ M) := IsFusion.simple_unit ℂ M
  have hsvec : ∀ X Y : SVec.1, Module.Finite ℂ (X ⟶ Y) :=
    fun X Y => IsLocallyFinite.finite_hom X Y
  have hMfin : ∀ X Y : M, Module.Finite ℂ (X ⟶ Y) := fun X Y => IsLocallyFinite.finite_hom X Y
  -- the fermion of `M`
  have hfsimp : Simple (ι.obj SVec.fermion) :=
    simple_of_finrank_end_eq_one ℂ _ (by
      rw [← (LinearEquiv.ofBijective
        (ι.mapLinearMap ℂ (X := SVec.fermion) (Y := SVec.fermion))
        ⟨ι.map_injective, ι.map_surjective⟩).finrank_eq]
      exact finrank_endomorphism_simple_eq_one ℂ SVec.fermion)
  obtain ⟨ff⟩ := nonempty_map_fermion_tensor_iso_unit ι
  have hfinv : IsInvertible (ι.obj SVec.fermion) := IsInvertible.of_tensorIso ff ff
  have hfu : ¬ Nonempty (ι.obj SVec.fermion ≅ 𝟙_ M) := fun ⟨e⟩ =>
    SVec.not_nonempty_fermion_iso_unit ⟨ι.preimageIso (e ≪≫ Functor.Monoidal.εIso ι)⟩
  let one : SimpleClass M := SimpleClass.mk (h := h1s) (𝟙_ M)
  obtain ⟨e1⟩ : Nonempty (one.out ≅ 𝟙_ M) := SimpleClass.nonempty_out_mk_iso (𝟙_ M)
  let f : SimpleClass M := SimpleClass.mk (h := hfsimp) (ι.obj SVec.fermion)
  obtain ⟨ef⟩ : Nonempty (f.out ≅ ι.obj SVec.fermion) := SimpleClass.nonempty_out_mk_iso _
  -- the simple objects of the image
  have hmem : ∀ a : SimpleClass M, ι.essImage a.out ↔ a = one ∨ a = f := by
    intro a
    constructor
    · rintro ⟨V, ⟨e⟩⟩
      have hV : Simple V := simple_of_finrank_end_eq_one ℂ V (by
        rw [(LinearEquiv.ofBijective (ι.mapLinearMap ℂ (X := V) (Y := V))
          ⟨ι.map_injective, ι.map_surjective⟩).finrank_eq, (Linear.homCongr ℂ e e).finrank_eq]
        exact finrank_endomorphism_simple_eq_one ℂ a.out)
      rcases SVec.nonempty_iso_unit_or_fermion_of_simple V with ⟨⟨t⟩⟩ | ⟨⟨t⟩⟩
      · left
        rw [← SimpleClass.mk_out a]
        exact (SimpleClass.mk_eq_mk_iff _ _).2
          ⟨e.symm ≪≫ ι.mapIso t ≪≫ (Functor.Monoidal.εIso ι).symm⟩
      · right
        rw [← SimpleClass.mk_out a]
        exact (SimpleClass.mk_eq_mk_iff _ _).2 ⟨e.symm ≪≫ ι.mapIso t⟩
    · rintro (rfl | rfl)
      · exact ⟨𝟙_ SVec.1, ⟨(Functor.Monoidal.εIso ι).symm ≪≫ e1.symm⟩⟩
      · exact ⟨SVec.fermion, ⟨ef.symm⟩⟩
  have hne : one ≠ f := fun h =>
    hfu ⟨ef.symm ≪≫ eqToIso (congrArg SimpleClass.out h.symm) ≪≫ e1⟩
  have hK : (Finset.univ.filter fun a : SimpleClass M => ι.essImage a.out) = {one, f} := by
    ext a
    simp [hmem]
  let L : Finset (SimpleClass M) :=
    Finset.univ.filter fun w => centralizer ι.essImage w.out
  have hL : ∀ w, w ∈ L ↔ centralizer ι.essImage w.out := fun w => by simp [L]
  have hKsum : ∑ i ∈ ({one, f} : Finset (SimpleClass M)), squaredNorm ℂ i.out = 2 := by
    rw [Finset.sum_pair hne,
      squaredNorm_out_eq_one_of_isInvertible ℂ (IsInvertible.unit.of_iso e1.symm),
      squaredNorm_out_eq_one_of_isInvertible ℂ (hfinv.of_iso ef.symm)]
    norm_num
  -- `dim M = 2 * dim D'`
  have hdim : globalDim ℂ M = 2 * ∑ w ∈ L, squaredNorm ℂ w.out := by
    rw [← sum_squaredNorm_mul_sum_centralizer ℂ hM ι.essImage, hK, hKsum]
  -- the image is symmetric
  have hsymm : ι.essImage ≤ centralizer ι.essImage := by
    rintro _ ⟨A, ⟨a⟩⟩ _ ⟨B, ⟨b⟩⟩
    have hAB : Centralize A B := SymmetricCategory.symmetry (C := SVec.1) A B
    exact ((hAB.map ι).of_iso_left a).of_iso_right b
  have hsub : ({one, f} : Finset (SimpleClass M)) ⊆ L := fun i hi => by
    rw [← hK, Finset.mem_filter] at hi
    exact (hL i).2 (hsymm _ hi.2)
  rw [hdim, ← Finset.sum_sdiff hsub, hKsum]
  constructor
  · intro h
    have he : L \ {one, f} = ∅ := Finset.sdiff_eq_empty_iff_subset.2 fun w hw => by
      rw [← hK, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, h ▸ (hL w).1 hw⟩
    rw [he]
    norm_num
  · intro h
    have he : L ⊆ {one, f} := by
      rw [← Finset.sdiff_eq_empty_iff_subset]
      by_contra hne'
      exact sum_squaredNorm_ne_zero ℂ _ (Finset.nonempty_iff_ne_empty.2 hne')
        (by linear_combination h / 2)
    refine le_antisymm (fun Z hZ => ?_) hsymm
    obtain ⟨Dec⟩ := nonempty_decomposition_out ℂ Z
    refine IsThickMonoidal.prop_of_decomposition ι.essImage Dec fun j => ?_
    have hj := he ((hL _).2 (centralizer_of_retract ⟨Dec.ι j, Dec.π j, Dec.ι_π j⟩ hZ))
    rw [← hK, Finset.mem_filter] at hj
    exact hj.2

end TensorCat
