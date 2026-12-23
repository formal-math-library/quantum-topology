/-
Factors of the unit object, their Gauss sums and anomalies under monoidal equivalences.
-/
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.UnitFactor.Basic
import Canon.Lemmas.TensorCat.UnitSubobject.Unique

/-!
# Factors of the unit object under monoidal equivalences

A monoidal functor `F : C ⥤ D` that is an equivalence of categories carries a factor `s` of
`C` to a factor `TensorCat.UnitFactor.map F s` of `D`, the image of the inclusion of `s`
followed by the unit isomorphism `F 𝟙 ≅ 𝟙` of `F`; its underlying object is isomorphic to
`F s` (`TensorCat.UnitFactor.mapIso`).

* When the unit object of `D` is semisimple, `map F s` is the only factor of `D` whose
  underlying object is isomorphic to `F s` (`TensorCat.UnitFactor.eq_map_of_iso`); in
  particular two factors with isomorphic underlying objects are equal
  (`TensorCat.UnitFactor.eq_of_iso`).
* The classes of simple objects preserved by `map F s` are the images of those preserved by
  `s` (`TensorCat.UnitFactor.map_mem_simples_iff`).
* If `F` is linear, an endomorphism `f` of the unit object of `C` and its transport to `D`
  act by the same scalar on `s` and on `map F s` (`TensorCat.UnitFactor.scalar_map`).
* If `F` is moreover braided and preserves the twists, the Gauss sums and the anomaly of
  `map F s` are those of `s` (`TensorCat.UnitFactor.gaussSum_map`,
  `TensorCat.UnitFactor.anomaly_map`).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal

universe w v₁ v₂ u₁ u₂

namespace UnitFactor

section Map

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence]

/-- The image of a factor `s` under a monoidal equivalence `F`: the factor of the target given
by the image of the inclusion of `s`, followed by the unit isomorphism `F 𝟙 ≅ 𝟙` of `F`. -/
noncomputable def map (s : UnitFactor C) : UnitFactor D :=
  haveI := s.simple
  haveI : Simple (F.obj (s.subobject : C)) := simple_obj F _
  ofMono (F.map s.subobject.arrow ≫ η F)

/-- The underlying object of the image of a factor `s` under `F` is isomorphic to `F s`. -/
noncomputable def mapIso (s : UnitFactor C) :
    ((map F s).subobject : D) ≅ F.obj (s.subobject : C) :=
  haveI := s.simple
  haveI : Simple (F.obj (s.subobject : C)) := simple_obj F _
  ofMonoIso (F.map s.subobject.arrow ≫ η F)

/-- The isomorphism `mapIso F s`, followed by the image under `F` of the inclusion of `s` and by the
unit isomorphism of `F`, is the inclusion of the factor `map F s`. -/
@[reassoc]
theorem mapIso_hom_comp (s : UnitFactor C) :
    (mapIso F s).hom ≫ F.map s.subobject.arrow ≫ η F = (map F s).subobject.arrow :=
  haveI := s.simple
  haveI : Simple (F.obj (s.subobject : C)) := simple_obj F _
  ofMonoIso_hom_comp (F.map s.subobject.arrow ≫ η F)

/-- Every factor of the source of a monoidal equivalence `F` has a matching factor in the
target, one whose underlying object is isomorphic to its image under `F`. -/
theorem exists_iso_obj (s : UnitFactor C) :
    ∃ s' : UnitFactor D, Nonempty (F.obj (s.subobject : C) ≅ (s'.subobject : D)) :=
  ⟨map F s, ⟨(mapIso F s).symm⟩⟩

/-- A class of simple objects is preserved by a factor `s` exactly when its image under a
monoidal equivalence `F` is preserved by the image of `s`. -/
theorem map_mem_simples_iff (s : UnitFactor C) (a : SimpleClass C) :
    SimpleClass.map F a ∈ (map F s).simples ↔ a ∈ s.simples := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_map_iso F a
  let j : ((map F s).subobject : D) ⊗ (SimpleClass.map F a).out ≅
      F.obj ((s.subobject : C) ⊗ a.out) :=
    (mapIso F s ⊗ᵢ e) ≪≫ Functor.Monoidal.μIso F _ _
  constructor
  · rintro ⟨f⟩
    exact ⟨F.preimageIso (j.symm ≪≫ f ≪≫ e)⟩
  · rintro ⟨f⟩
    exact ⟨j ≪≫ F.mapIso f ≪≫ e.symm⟩

/-- The classes of simple objects preserved by the image of a factor `s` under a monoidal
equivalence `F` are the images of the classes preserved by `s`. -/
theorem bijOn_map_simples (s : UnitFactor C) :
    Set.BijOn (SimpleClass.map F) s.simples (map F s).simples := by
  refine ⟨fun a ha => (map_mem_simples_iff F s a).2 ha,
    (SimpleClass.map_injective F).injOn, fun b hb => ?_⟩
  obtain ⟨a, rfl⟩ := (SimpleClass.map_bijective F).2 b
  exact ⟨a, (map_mem_simples_iff F s a).1 hb, rfl⟩

end Map

section Unique

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasKernels C] [MonoidalCategory C]

/-- When the unit object is a direct sum of finitely many simple objects, two factors whose
underlying objects are isomorphic are equal. -/
theorem eq_of_iso
    (h : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ C ≅ b.pt))
    {s s' : UnitFactor C}
    (e : (s.subobject : C) ≅ (s'.subobject : C)) : s = s' :=
  have := s.simple
  have := s'.simple
  UnitFactor.ext (unitSubobject_eq_of_iso h s.subobject s'.subobject e)

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasKernels D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence]

omit [HasKernels C] in
/-- When the unit object of the target of a monoidal equivalence `F` is a direct sum of finitely
many simple objects, the image of a factor `s` is the only factor of the target whose underlying
object is isomorphic to `F s`. -/
theorem eq_map_of_iso
    (h : ∃ (n : ℕ) (T : Fin n → D) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ D ≅ b.pt))
    (s : UnitFactor C) {s' : UnitFactor D}
    (e : F.obj (s.subobject : C) ≅ (s'.subobject : D)) : s' = map F s :=
  eq_of_iso h (e.symm ≪≫ (mapIso F s).symm)

omit [HasKernels D] in
/-- When the unit object of the source of a monoidal equivalence is a direct sum of finitely
many simple objects, distinct factors have distinct images. -/
theorem map_injective
    (h : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ C ≅ b.pt)) :
    Function.Injective (map F) := by
  intro s s' hs
  exact eq_of_iso h (F.preimageIso ((mapIso F s).symm ≪≫ eqToIso (by rw [hs]) ≪≫ mapIso F s'))

end Unique

section Scalar

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] [F.Linear k]

/-- An endomorphism `f` of the unit object acts on a factor `s` by the scalar `a` exactly when
its transport along a linear monoidal equivalence `F` acts by `a` on the image of `s`. -/
theorem map_arrow_comp_eq_smul_iff (s : UnitFactor C) (f : End (𝟙_ C)) (a : k) :
    (map F s).subobject.arrow ≫ (ε F ≫ F.map f ≫ η F) = a • (map F s).subobject.arrow ↔
      s.subobject.arrow ≫ f = a • s.subobject.arrow := by
  have h1 : (map F s).subobject.arrow ≫ (ε F ≫ F.map f ≫ η F) =
      (mapIso F s).hom ≫ F.map (s.subobject.arrow ≫ f) ≫ η F := by
    rw [← mapIso_hom_comp F s]
    simp only [Category.assoc, Functor.Monoidal.η_ε_assoc, Functor.map_comp]
  have h2 : a • (map F s).subobject.arrow =
      (mapIso F s).hom ≫ F.map (a • s.subobject.arrow) ≫ η F := by
    rw [← mapIso_hom_comp F s, F.map_smul, Linear.smul_comp, Linear.comp_smul]
  rw [h1, h2]
  constructor
  · intro h
    exact F.map_injective ((cancel_mono (η F)).1 ((cancel_epi (mapIso F s).hom).1 h))
  · intro h
    rw [h]

/-- An endomorphism `f` of the unit object acts on a factor `s` by the same scalar as its
transport along a linear monoidal equivalence `F` on the image of `s`. -/
theorem scalar_map (s : UnitFactor C) (f : End (𝟙_ C)) :
    (map F s).scalar k (ε F ≫ F.map f ≫ η F) = s.scalar k f := by
  by_cases h : ∃ a : k, s.subobject.arrow ≫ f = a • s.subobject.arrow
  · obtain ⟨a, ha⟩ := h
    rw [s.scalar_eq k ha, (map F s).scalar_eq k ((map_arrow_comp_eq_smul_iff k F s f a).2 ha)]
  · rw [s.scalar_eq_zero_of_not_exists k h, (map F s).scalar_eq_zero_of_not_exists k]
    rintro ⟨a, ha⟩
    exact h ⟨a, (map_arrow_comp_eq_smul_iff k F s f a).1 ha⟩

end Scalar

section GaussSum

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] [F.IsEquivalence]
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

omit [F.Additive] in
/-- Under a linear braided equivalence `F` that preserves the twists, the dimension of the
representative of the class `[F X]` acts on the image of a factor `s` by the scalar by which
the dimension of the representative of `[X]` acts on `s`. -/
theorem scalar_ribbonDim_out_map (h : PreservesTwist F θ θ') (s : UnitFactor C)
    (a : SimpleClass C) :
    (map F s).scalar k (ribbonDim θ' (SimpleClass.map F a).out) =
      s.scalar k (ribbonDim θ a.out) := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_map_iso F a
  rw [ribbonDim_eq_of_iso θ' e, ribbonDim_map F h, scalar_map]

omit [F.Additive] in
/-- Under a linear braided equivalence `F` that preserves the twists, the trace of the double
braiding of the representatives of `[F X]`, `[F Y]` acts on the image of a factor `s` by the
scalar by which that of the representatives of `[X]`, `[Y]` acts on `s`. -/
theorem scalar_sPairing_out_map (h : PreservesTwist F θ θ') (s : UnitFactor C)
    (a b : SimpleClass C) :
    (map F s).scalar k (sPairing θ' (SimpleClass.map F a).out (SimpleClass.map F b).out) =
      s.scalar k (sPairing θ a.out b.out) := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_map_iso F a
  obtain ⟨e'⟩ := SimpleClass.nonempty_out_map_iso F b
  rw [sPairing_congr θ' e e', sPairing_map F h, scalar_map]

/-- A linear braided equivalence that preserves the twists preserves the Gauss sums of the
factors. -/
theorem gaussSum_map (h : PreservesTwist F θ θ') (s : UnitFactor C) (ε : ℤˣ) :
    (map F s).gaussSum k θ' ε = s.gaussSum k θ ε := by
  unfold gaussSum
  refine (finsum_mem_eq_of_bijOn (SimpleClass.map F) (bijOn_map_simples F s) fun a _ => ?_).symm
  rw [twistScalar_out_map k F h, scalar_ribbonDim_out_map k F h]

/-- A linear braided equivalence that preserves the twists preserves the anomalies of the
factors. -/
theorem anomaly_map (h : PreservesTwist F θ θ') (s : UnitFactor C) :
    (map F s).anomaly k θ' = s.anomaly k θ := by
  unfold anomaly
  rw [gaussSum_map k F h, gaussSum_map k F h]

end GaussSum

end UnitFactor

end TensorCat
