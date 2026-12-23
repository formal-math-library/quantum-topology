/-
The Deligne product of a non-degenerate braided fusion category with super vector spaces.
-/
import Canon.Lemmas.DeligneProduct.Rigid
import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.DeligneProduct.Variables
import Canon.Lemmas.ModularExtension.Sixteen.CentralizerCriterion
import Canon.Lemmas.TensorCat.DeligneProductBox
import Canon.Lemmas.TensorCat.ModularDeligneProduct
import Canon.Lemmas.TensorCat.PointedBraided.MugerCentre
import Canon.Lemmas.TensorCat.RelativeCenter

/-!
# The product of a non-degenerate category with super vector spaces

Let `T : C × D ⥤ P` exhibit the braided category `P` as the Deligne product of two braided
fusion categories over an algebraically closed field, compatibly with the braidings.

* `TensorCat.IsDeligneProduct.full_sndFunctor`, `TensorCat.IsDeligneProduct.faithful_sndFunctor`:
  the second variable `Y ↦ T (𝟙, Y)` is full and faithful.
* `TensorCat.IsDeligneProduct.essImage_sndFunctor_eq_mugerCenter`: when `C` is non-degenerate
  and `D` is symmetric, the image of the second variable is the Müger centre of `P`.
* `TensorCat.exists_superization`: a non-degenerate braided fusion category has a product with
  super vector spaces, in which these are embedded as the Müger centre.
-/

universe w v u₁ u₂ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

section SecondVariable

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear k P]
  {T : C × D ⥤ P}

/-- The second variable of a Deligne product with a fusion category is full. -/
theorem IsDeligneProduct.full_sndFunctor [IsFusion k C] (hT : IsDeligneProduct k T) :
    (sndFunctor T).Full where
  map_surjective {Y Y'} q := by
    obtain ⟨g, hg⟩ := hT.exists_eq_map_of_forall_eq_smul_left (𝟙 (𝟙_ C))
      (fun f => by
        obtain ⟨a, ha⟩ := (IsTensor.unit_end (k := k) (C := C)).2 f
        exact ⟨a, by rw [← ha, Algebra.algebraMap_eq_smul_one]; rfl⟩) q
    exact ⟨g, hg.symm⟩

/-- The second variable of a Deligne product with a fusion category is faithful. -/
theorem IsDeligneProduct.faithful_sndFunctor [IsFusion k C] (hT : IsDeligneProduct k T) :
    (sndFunctor T).Faithful where
  map_injective h := by
    have : Simple (𝟙_ C) := IsFusion.simple_unit k C
    exact hT.eq_of_map_eq_left (id_nonzero (𝟙_ C)) h

end SecondVariable

section Muger

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [SymmetricCategory D] [IsFusion k D]
  {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P] {T : C × D ⥤ P} [T.Monoidal]

/-- **The Müger centre of the product of a non-degenerate and a symmetric category** is the
image of the symmetric factor. -/
theorem IsDeligneProduct.essImage_sndFunctor_eq_mugerCenter [IsFusion k P]
    (hT : IsDeligneProduct k T) (hb : IsProdBraided T) (hC : HasTrivialMugerCenter C) :
    (sndFunctor T).essImage = mugerCenter P := by
  have := IsLocallyFinite.hasFiniteBiproducts k D
  have := hT.additive_sndFunctor
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := P)
  have : Simple (𝟙_ C) := IsFusion.simple_unit k C
  rw [hasTrivialMugerCenter_iff_forall_simple k] at hC
  let _ : RigidCategory P := IsMultitensor.rigidCategory k P
  refine le_antisymm ?_ ?_
  · rintro Z ⟨V, ⟨i⟩⟩
    refine centralizer_of_iso i (mugerCenter_of_forall_simple k fun S hS => ?_)
    obtain ⟨X, Y, -, -, ⟨j⟩⟩ := (hT.simple_iff_exists_iso_obj S).1 hS
    exact (hb.centralize_map_prod (centralize_unit_left X)
      (SymmetricCategory.symmetry V Y)).of_iso_right j.symm
  · intro Z hZ
    obtain ⟨n, S, b, hS, ⟨hb'⟩, ⟨i⟩⟩ := exists_bicone_simple k Z
    suffices h : (sndFunctor T).essImage b.pt from
      (sndFunctor T).essImage.prop_of_iso i.symm h
    refine essImage_of_isBilimit (sndFunctor T) hb' fun j => ?_
    have hSj : mugerCenter P (S j) :=
      centralizer_of_retract ⟨b.ι j ≫ i.inv, i.hom ≫ b.π j, by simp⟩ hZ
    obtain ⟨X, Y, hX, hY, ⟨l⟩⟩ := (hT.simple_iff_exists_iso_obj (S j)).1 (hS j)
    obtain ⟨eX⟩ := hC X hX
      (hb.mugerCenter_left hT (id_nonzero Y) (centralizer_of_iso l hSj))
    exact ⟨Y, ⟨(l ≪≫ T.mapIso (eX.prod (Iso.refl Y))).symm⟩⟩

end Muger

attribute [local instance] matCompletionLinear

/-- A non-degenerate braided fusion category has a Deligne product with super vector spaces, a
braided fusion category in which they are embedded as the Müger centre. -/
theorem exists_superization (k : Type v) [Field k] [IsAlgClosed k]
    (C : Type (v + 1)) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [IsFusion k C] (hC : HasTrivialMugerCenter C) :
    ∃ (P : Type (v + 1)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P)
      (_ : MonoidalCategory P) (_ : BraidedCategory P) (_ : IsFusion k P)
      (e : (SuperVec k).1 ⥤ P) (_ : e.Braided),
      e.Additive ∧ e.Linear k ∧ e.Full ∧ e.Faithful ∧ e.essImage = mugerCenter P ∧
        ∃ (T : C × (SuperVec k).1 ⥤ P) (_ : T.Monoidal), IsDeligneProduct k T ∧
          IsProdBraided T ∧
            Nonempty (e ≅ CategoryTheory.Prod.sectR (𝟙_ C) (SuperVec k).1 ⋙ T) := by
  have : IsFusion k (SuperVec k).1 := VecG.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  let _ : RigidCategory (SuperVec k).1 := IsMultitensor.rigidCategory k (SuperVec k).1
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := IsLocallyFinite.hasFiniteBiproducts k (SuperVec k).1
  let P := DeligneProduct k C (SuperVec k).1
  let T : C × (SuperVec k).1 ⥤ P := DeligneProduct.box k C (SuperVec k).1
  let _ : T.Monoidal := DeligneProduct.boxMonoidal k C (SuperVec k).1
  have hT : IsDeligneProduct k T := DeligneProduct.isDeligneProduct_box k C (SuperVec k).1
  have hb : IsProdBraided T := DeligneProduct.isProdBraided_box k C (SuperVec k).1
  have hP : IsFusion k P := hT.isFusion
  have : Fact (IsProdBraided T) := ⟨hb⟩
  exact ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hP,
    sndFunctor T, inferInstance, hT.additive_sndFunctor, hT.linear_sndFunctor,
    hT.full_sndFunctor, hT.faithful_sndFunctor,
    hT.essImage_sndFunctor_eq_mugerCenter hb hC, T, inferInstance, hT, hb,
    ⟨NatIso.ofComponents (fun _ => Iso.refl _) fun {Y Y'} g =>
      (Category.comp_id _).trans (Category.id_comp _).symm⟩⟩

end TensorCat
