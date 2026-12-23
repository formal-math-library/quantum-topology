import Canon.Lemmas.DeligneProduct.Variables
import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebra
import Canon.Lemmas.TensorCat.CanonicalAlgebra.Unit
import Canon.Lemmas.TensorCat.DeligneProductPremodular
import Canon.Lemmas.TensorCat.FreeMod.Central
import Canon.TensorCat.Condensable

/-!
# Morphisms of free modules over the canonical algebra

Let `L = ⨁ₓ T (ι x*, ι' x)` be the canonical algebra of a braided fusion category `B` in a
Deligne product `T : N × N' ⥤ P` of two categories to which `B` maps by `ι` and `ι'`
(`Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebra`).  When `ι` and `ι'` are full, the only
summand of `L` that receives a non-zero morphism from the unit object of `N` or of `N'` is the
summand of the unit object of `B`, onto which the unit of `L` is an isomorphism.  Hence:

* `TensorCat.canonicalAlgebra.full_fstFunctor_comp_free`,
  `TensorCat.canonicalAlgebra.faithful_fstFunctor_comp_free`: the functor from `N` to the
  modules over `L` that sends `x` to the free module on `T (x, 𝟙)` is full and faithful;
* `TensorCat.canonicalAlgebra.full_sndFunctor_comp_free`,
  `TensorCat.canonicalAlgebra.faithful_sndFunctor_comp_free`: so is the functor from `N'` that
  sends `y` to the free module on `T (𝟙, y)`;
* `TensorCat.canonicalAlgebra.finrank_hom_unit`: the algebra `L` is connected;
* `TensorCat.canonicalAlgebra.isCondensable`: the algebra `L` is condensable.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

universe w v₁ v₂ v u₁ u₂ u₃ u₄

namespace TensorCat

section Simple

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

/-- In a fusion category there is no non-zero morphism from the unit object to the
representative of a class of simple objects other than the class of the unit object. -/
theorem SimpleClass.hom_unit_out_eq_zero {a : SimpleClass C} (ha : a ≠ SimpleClass.unit k C)
    (f : 𝟙_ C ⟶ a.out) : f = 0 := by
  have := IsFusion.simple_unit k C
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  have h : Subsingleton ((SimpleClass.mk (𝟙_ C)).out ⟶ a.out) :=
    SimpleClass.homOrthogonal_out (C := C) (Ne.symm ha)
  have h1 : e.hom ≫ f = 0 := Subsingleton.elim _ _
  rw [← cancel_epi e.hom, h1, comp_zero]

/-- In a fusion category there is no non-zero morphism from the unit object to a dual of the
representative of a class of simple objects other than the class of the unit object. -/
theorem SimpleClass.hom_unit_dual_out_eq_zero {a : SimpleClass C}
    (ha : a ≠ SimpleClass.unit k C) (Y : C) [ExactPairing a.out Y] (f : 𝟙_ C ⟶ Y) : f = 0 := by
  have := IsFusion.simple_unit k C
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  have h : Subsingleton (a.out ⟶ (SimpleClass.mk (𝟙_ C)).out) :=
    SimpleClass.homOrthogonal_out (C := C) ha
  have h1 : ∀ q : 𝟙_ C ⊗ a.out ⟶ 𝟙_ C, q = 0 := fun q => by
    have h2 : (λ_ a.out).inv ≫ q ≫ e.inv = 0 := Subsingleton.elim _ _
    rw [← cancel_epi (λ_ a.out).inv, ← cancel_mono e.inv, Category.assoc, h2, comp_zero,
      zero_comp]
  have h3 : Subsingleton (𝟙_ C ⟶ 𝟙_ C ⊗ Y) :=
    (tensorRightHomEquiv (𝟙_ C) a.out Y (𝟙_ C)).subsingleton_congr.1
      ⟨fun q q' => (h1 q).trans (h1 q').symm⟩
  have h4 : f ≫ (λ_ Y).inv = 0 := Subsingleton.elim _ _
  rw [← cancel_mono (λ_ Y).inv, h4, zero_comp]

end Simple

section Transfer

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Full]

/-- A full additive monoidal functor carries an object that receives no non-zero morphism from
the unit object to an object of the same kind. -/
theorem hom_unit_obj_eq_zero_of_full {X : C} (hX : ∀ f : 𝟙_ C ⟶ X, f = 0)
    (g : 𝟙_ D ⟶ F.obj X) : g = 0 := by
  obtain ⟨f, hf⟩ := F.map_surjective (η F ≫ g)
  rw [hX f, F.map_zero] at hf
  rw [← cancel_epi (η F), ← hf, comp_zero]

end Transfer

section Deligne

variable {k : Type w} [Field k]
  {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
  {M' : Type u₂} [Category.{v} M'] [Preadditive M'] [Linear k M'] [MonoidalCategory M']
  {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear k P]
  {T : M × M' ⥤ P}

omit [MonoidalCategory M] in
/-- The first variable of a functor exhibiting a Deligne product is full when the endomorphisms
of the unit object of the second factor are the scalars. -/
theorem IsDeligneProduct.full_fstFunctor (hT : IsDeligneProduct k T)
    (h : ∀ g : 𝟙_ M' ⟶ 𝟙_ M', ∃ a : k, g = a • 𝟙 (𝟙_ M')) : (fstFunctor T).Full :=
  hT.full_prod'_const_comp (𝟭 M) (𝟙_ M') h

omit [MonoidalCategory M] in
/-- The first variable of a functor exhibiting a Deligne product is faithful when the unit
object of the second factor is not zero. -/
theorem IsDeligneProduct.faithful_fstFunctor (hT : IsDeligneProduct k T)
    (h0 : 𝟙 (𝟙_ M') ≠ 0) : (fstFunctor T).Faithful :=
  hT.faithful_prod'_const_comp (𝟭 M) (𝟙_ M') h0

omit [MonoidalCategory M'] in
/-- The second variable of a functor exhibiting a Deligne product is full when the
endomorphisms of the unit object of the first factor are the scalars. -/
theorem IsDeligneProduct.full_sndFunctor (hT : IsDeligneProduct k T)
    (h : ∀ f : 𝟙_ M ⟶ 𝟙_ M, ∃ a : k, f = a • 𝟙 (𝟙_ M)) : (sndFunctor T).Full := by
  refine ⟨fun {y y'} q => ?_⟩
  obtain ⟨g, hg⟩ := hT.exists_eq_map_of_forall_eq_smul_left (Y := y) (Y' := y') (𝟙 (𝟙_ M)) h q
  exact ⟨g, hg.symm⟩

omit [MonoidalCategory M'] in
/-- The second variable of a functor exhibiting a Deligne product is faithful when the unit
object of the first factor is not zero. -/
theorem IsDeligneProduct.faithful_sndFunctor (hT : IsDeligneProduct k T)
    (h0 : 𝟙 (𝟙_ M) ≠ 0) : (sndFunctor T).Faithful :=
  ⟨fun {_ _} _ _ hgg => hT.eq_of_map_eq_left (X := 𝟙_ M) (X' := 𝟙_ M) h0 hgg⟩

variable [MonoidalCategory P] [T.Monoidal]

/-- In a Deligne product of monoidal categories there is no non-zero morphism
`T (x, y) ⟶ T (x', y') ⊗ T (z, w)` when there is no non-zero morphism `y ⟶ y' ⊗ w`. -/
theorem IsDeligneProduct.eq_zero_of_forall_right_tensor_eq_zero (hT : IsDeligneProduct k T)
    {x x' z : M} {y y' w : M'} (h0 : ∀ g : y ⟶ y' ⊗ w, g = 0)
    (q : T.obj (x, y) ⟶ T.obj (x', y') ⊗ T.obj (z, w)) : q = 0 := by
  have h2 : q ≫ μ T (x', y') (z, w) = 0 :=
    hT.eq_zero_of_forall_right_eq_zero (X := x) (X' := x' ⊗ z) h0 _
  rw [← cancel_mono (μ T (x', y') (z, w)), h2, zero_comp]

/-- In a Deligne product of monoidal categories there is no non-zero morphism
`T (x, y) ⟶ T (x', y') ⊗ T (z, w)` when there is no non-zero morphism `x ⟶ x' ⊗ z`. -/
theorem IsDeligneProduct.eq_zero_of_forall_left_tensor_eq_zero (hT : IsDeligneProduct k T)
    {x x' z : M} {y y' w : M'} (h0 : ∀ f : x ⟶ x' ⊗ z, f = 0)
    (q : T.obj (x, y) ⟶ T.obj (x', y') ⊗ T.obj (z, w)) : q = 0 := by
  have h2 : q ≫ μ T (x', y') (z, w) = 0 :=
    hT.eq_zero_of_forall_left_eq_zero (Y := y) (Y' := y' ⊗ w) h0 _
  rw [← cancel_mono (μ T (x', y') (z, w)), h2, zero_comp]

end Deligne

namespace FreeMod

open MonObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- A morphism of free modules that is not changed by a morphism `e : A ⟶ 𝟙` followed by the
unit of the algebra is given by a morphism of the generating objects. -/
theorem eq_inc_of_comp_whiskerLeft_eq {V W : FreeMod A} (g : V ⟶ W) (e : A ⟶ 𝟙_ C)
    (hg : g.hom ≫ W.obj ◁ (e ≫ η[A]) = g.hom) :
    g = (inc (g.hom ≫ W.obj ◁ e ≫ (ρ_ W.obj).hom) : V ⟶ W) := by
  ext
  rw [inc_hom, unit]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp, hg]

end FreeMod

section Algebra

open CanonicalAlgebra

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RightRigidCategory B]
  [IsFusion ℂ B]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {N' : Type u₃} [Category.{v} N'] [Preadditive N'] [Linear ℂ N'] [MonoidalCategory N']
  [BraidedCategory N']
  {P : Type u₄} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [HasFiniteBiproducts P]
  (ι : B ⥤ N) [ι.Braided] [ι.Additive] [ι.Linear ℂ]
  (ι' : B ⥤ N') [ι'.Braided] [ι'.Additive] [ι'.Linear ℂ]
  (T : RevBraided N × N' ⥤ P) [T.Monoidal] [Fact (IsDeligneProduct ℂ T)]

attribute [local instance] CanonicalAlgebra.fintypeSimpleClass

/-- The projection of the canonical algebra onto its summand `T (ι x*, ι' x)`, for the
representative `x` of a class of simple objects. -/
noncomputable def canonicalAlgebra.proj (i : SimpleClass B) :
    canonicalAlgebra ι ι' T ⟶ T.obj ((RevBraided.toRev ι).obj ((i.out)ᘁ), ι'.obj i.out) :=
  prj (pairFunctor ι ι' T) (fun c : SimpleClass B => c.out) (fun c : SimpleClass B => (c.out)ᘁ) i

/-- The unit of the canonical algebra has a retraction `r`, and a morphism `V ⟶ W ⊗ L` whose
components at the summands of the simple objects other than the unit object vanish is not
changed by `r` followed by the unit. -/
theorem canonicalAlgebra.exists_retraction :
    ∃ r : canonicalAlgebra ι ι' T ⟶ 𝟙_ P,
      (MonObj.one : 𝟙_ P ⟶ canonicalAlgebra ι ι' T) ≫ r = 𝟙 (𝟙_ P) ∧
      ∀ {V W : P} (φ : V ⟶ W ⊗ canonicalAlgebra ι ι' T),
        (∀ i : SimpleClass B, i ≠ SimpleClass.unit ℂ B →
          φ ≫ W ◁ canonicalAlgebra.proj ι ι' T i = 0) →
        φ ≫ W ◁ (r ≫ MonObj.one) = φ := by
  have := IsFusion.simple_unit ℂ B
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ B)
  exact ⟨unitRetraction (pairFunctor ι ι' T) (fun c : SimpleClass B => (c.out)ᘁ)
      (SimpleClass.unit ℂ B) e,
    one_comp_unitRetraction (fun c : SimpleClass B => (c.out)ᘁ)
      (isBilinear_pairFunctor ι ι' Fact.out) (isSplitSemisimple_out ℂ inferInstance) _ e,
    fun φ hφ => comp_whiskerLeft_unitRetraction_comp_one (fun c : SimpleClass B => (c.out)ᘁ)
      (isBilinear_pairFunctor ι ι' Fact.out) (isSplitSemisimple_out ℂ inferInstance) _ e φ hφ⟩

omit [MonoidalPreadditive B] [MonoidalLinear ℂ B] [BraidedCategory N] [MonoidalPreadditive P]
  [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι'.Linear ℂ] in
variable {ι ι' T} in
/-- A morphism `T (x, 𝟙) ⟶ T (x', 𝟙) ⊗ L` to a free module over the canonical algebra has no
component at the summand of a simple object other than the unit object, when `ι'` is full. -/
theorem canonicalAlgebra.comp_whiskerLeft_proj_eq_zero_fst [ι'.Full] {i : SimpleClass B}
    (hi : i ≠ SimpleClass.unit ℂ B) {x x' : RevBraided N}
    (φ : T.obj (x, 𝟙_ N') ⟶ T.obj (x', 𝟙_ N') ⊗ canonicalAlgebra ι ι' T) :
    φ ≫ T.obj (x', 𝟙_ N') ◁ canonicalAlgebra.proj ι ι' T i = 0 := by
  refine (Fact.out : IsDeligneProduct ℂ T).eq_zero_of_forall_right_tensor_eq_zero
    (x := x) (x' := x') (z := (RevBraided.toRev ι).obj ((i.out)ᘁ)) (y := 𝟙_ N') (y' := 𝟙_ N')
    (w := ι'.obj i.out) (fun g => ?_) _
  rw [← cancel_mono (λ_ (ι'.obj i.out)).hom, zero_comp]
  exact hom_unit_obj_eq_zero_of_full ι' (SimpleClass.hom_unit_out_eq_zero ℂ hi) _

omit [MonoidalPreadditive B] [MonoidalLinear ℂ B] [BraidedCategory N'] [MonoidalPreadditive P]
  [ι.Linear ℂ] [ι'.Braided] [ι'.Additive] [ι'.Linear ℂ] in
variable {ι ι' T} in
/-- A morphism `T (𝟙, y) ⟶ T (𝟙, y') ⊗ L` to a free module over the canonical algebra has no
component at the summand of a simple object other than the unit object, when `ι` is full. -/
theorem canonicalAlgebra.comp_whiskerLeft_proj_eq_zero_snd [ι.Full] {i : SimpleClass B}
    (hi : i ≠ SimpleClass.unit ℂ B) {y y' : N'}
    (φ : T.obj (𝟙_ (RevBraided N), y) ⟶ T.obj (𝟙_ (RevBraided N), y') ⊗
      canonicalAlgebra ι ι' T) :
    φ ≫ T.obj (𝟙_ (RevBraided N), y') ◁ canonicalAlgebra.proj ι ι' T i = 0 := by
  refine (Fact.out : IsDeligneProduct ℂ T).eq_zero_of_forall_left_tensor_eq_zero
    (x := 𝟙_ (RevBraided N)) (x' := 𝟙_ (RevBraided N))
    (z := (RevBraided.toRev ι).obj ((i.out)ᘁ)) (y := y) (y' := y') (w := ι'.obj i.out)
    (fun f => ?_) _
  rw [← cancel_mono (λ_ ((RevBraided.toRev ι).obj ((i.out)ᘁ))).hom, zero_comp]
  exact hom_unit_obj_eq_zero_of_full (RevBraided.toRev ι)
    (SimpleClass.hom_unit_dual_out_eq_zero ℂ hi ((i.out)ᘁ)) _

/-- The free module functor of the canonical algebra is full on the objects `T (x, 𝟙)`, when
`ι'` is full. -/
theorem canonicalAlgebra.full_fstFunctor_comp_free [IsFusion ℂ N'] [ι'.Full] :
    (fstFunctor T ⋙ ProjMod.free (canonicalAlgebra ι ι' T)).Full where
  map_surjective {x x'} φ := by
    have hT : IsDeligneProduct ℂ T := Fact.out
    obtain ⟨r, -, hr⟩ := canonicalAlgebra.exists_retraction ι ι' T
    have hend := IsTensor.unit_end (k := ℂ) (C := N')
    have := hT.full_fstFunctor (exists_eq_smul_id_of_surjective_algebraMap hend.2)
    have h1 := FreeMod.eq_inc_of_comp_whiskerLeft_eq φ.f r
      (hr φ.f.hom fun i hi => comp_whiskerLeft_proj_eq_zero_fst hi _)
    obtain ⟨f, hf⟩ := (fstFunctor T).map_surjective
      (φ.f.hom ≫ T.obj (x', 𝟙_ N') ◁ r ≫ (ρ_ (T.obj (x', 𝟙_ N'))).hom)
    refine ⟨f, CategoryTheory.Idempotents.Karoubi.Hom.ext ?_⟩
    change FreeMod.inc ((fstFunctor T).map f) = φ.f
    rw [hf]
    exact h1.symm

/-- The free module functor of the canonical algebra is faithful on the objects
`T (x, 𝟙)`. -/
theorem canonicalAlgebra.faithful_fstFunctor_comp_free [IsFusion ℂ N'] :
    (fstFunctor T ⋙ ProjMod.free (canonicalAlgebra ι ι' T)).Faithful := by
  obtain ⟨r, hr, -⟩ := canonicalAlgebra.exists_retraction ι ι' T
  have hend := IsTensor.unit_end (k := ℂ) (C := N')
  have := (Fact.out : IsDeligneProduct ℂ T).faithful_fstFunctor
    (id_ne_zero_of_injective_algebraMap hend.1)
  have := ProjMod.free_faithful hr
  exact Functor.Faithful.comp _ _

/-- The free module functor of the canonical algebra is full on the objects `T (𝟙, y)`, when
`ι` is full. -/
theorem canonicalAlgebra.full_sndFunctor_comp_free [IsFusion ℂ N] [ι.Full] :
    (sndFunctor T ⋙ ProjMod.free (canonicalAlgebra ι ι' T)).Full where
  map_surjective {y y'} φ := by
    have hT : IsDeligneProduct ℂ T := Fact.out
    obtain ⟨r, -, hr⟩ := canonicalAlgebra.exists_retraction ι ι' T
    have hend := IsTensor.unit_end (k := ℂ) (C := N)
    have := hT.full_sndFunctor (M := RevBraided N)
      (exists_eq_smul_id_of_surjective_algebraMap hend.2)
    have h1 := FreeMod.eq_inc_of_comp_whiskerLeft_eq φ.f r
      (hr φ.f.hom fun i hi => comp_whiskerLeft_proj_eq_zero_snd hi _)
    obtain ⟨g, hg⟩ := (sndFunctor T).map_surjective
      (φ.f.hom ≫ T.obj (𝟙_ (RevBraided N), y') ◁ r ≫ (ρ_ (T.obj (𝟙_ (RevBraided N), y'))).hom)
    refine ⟨g, CategoryTheory.Idempotents.Karoubi.Hom.ext ?_⟩
    change FreeMod.inc ((sndFunctor T).map g) = φ.f
    rw [hg]
    exact h1.symm

/-- The free module functor of the canonical algebra is faithful on the objects
`T (𝟙, y)`. -/
theorem canonicalAlgebra.faithful_sndFunctor_comp_free [IsFusion ℂ N] :
    (sndFunctor T ⋙ ProjMod.free (canonicalAlgebra ι ι' T)).Faithful := by
  obtain ⟨r, hr, -⟩ := canonicalAlgebra.exists_retraction ι ι' T
  have hend := IsTensor.unit_end (k := ℂ) (C := N)
  have := (Fact.out : IsDeligneProduct ℂ T).faithful_sndFunctor (M := RevBraided N)
    (id_ne_zero_of_injective_algebraMap hend.1)
  have := ProjMod.free_faithful hr
  exact Functor.Faithful.comp _ _

/-- **The canonical algebra is connected**: the morphisms from the unit object to it form a
line, when `ι'` is full. -/
theorem canonicalAlgebra.finrank_hom_unit [IsFusion ℂ N] [IsFusion ℂ N'] [ι'.Full] :
    Module.finrank ℂ (𝟙_ P ⟶ canonicalAlgebra ι ι' T) = 1 := by
  have hT : IsDeligneProduct ℂ T := Fact.out
  obtain ⟨r, hr, hr'⟩ := canonicalAlgebra.exists_retraction ι ι' T
  have hP : Function.Bijective (algebraMap ℂ (End (𝟙_ P))) :=
    hT.bijective_algebraMap_end_unit (C := RevBraided N)
      (IsTensor.unit_end (k := ℂ) (C := N)) (IsTensor.unit_end (k := ℂ) (C := N'))
  have hη : (MonObj.one : 𝟙_ P ⟶ canonicalAlgebra ι ι' T) ≠ 0 := fun h0 => by
    rw [h0, zero_comp] at hr
    exact id_ne_zero_of_injective_algebraMap hP.1 hr.symm
  refine (finrank_eq_one_iff_of_nonzero' _ hη).2 fun φ => ?_
  -- the components of `φ` at the simple objects other than the unit object vanish
  have h0 : ∀ i : SimpleClass B, i ≠ SimpleClass.unit ℂ B →
      φ ≫ canonicalAlgebra.proj ι ι' T i = 0 := fun i hi => by
    have h1 : ε T ≫ η T ≫ φ ≫ canonicalAlgebra.proj ι ι' T i = 0 := by
      rw [hT.eq_zero_of_forall_right_eq_zero (X := 𝟙_ (RevBraided N))
        (X' := (RevBraided.toRev ι).obj ((i.out)ᘁ)) (Y := 𝟙_ N') (Y' := ι'.obj i.out)
        (hom_unit_obj_eq_zero_of_full ι' (SimpleClass.hom_unit_out_eq_zero ℂ hi))
        (η T ≫ φ ≫ canonicalAlgebra.proj ι ι' T i), comp_zero]
    rwa [Functor.Monoidal.ε_η_assoc] at h1
  have h2 := hr' (φ ≫ (λ_ _).inv) fun i hi => by
    rw [Category.assoc, ← leftUnitor_inv_naturality, reassoc_of% (h0 i hi), zero_comp]
  rw [Category.assoc, ← leftUnitor_inv_naturality, ← Category.assoc, ← Category.assoc,
    cancel_mono, Category.assoc] at h2
  obtain ⟨a, ha⟩ := exists_eq_smul_id_of_surjective_algebraMap hP.2 (φ ≫ r)
  refine ⟨a, ?_⟩
  rw [← h2, ← Category.assoc, ha, Linear.smul_comp, Category.id_comp]

/-- **The canonical algebra is condensable**: commutative, separable and connected, when `T`
is braided for the product of the reverse braiding of `N` and the braiding of `N'` and `ι'` is
full. -/
theorem canonicalAlgebra.isCondensable [BraidedCategory P] [MonoidalLinear ℂ P]
    [Fact (IsProdBraided T)] [IsFusion ℂ N] [IsFusion ℂ N'] [ι'.Full] :
    IsCondensable ℂ (canonicalAlgebra ι ι' T) :=
  ⟨inferInstance, canonicalAlgebra.isSeparableAlgebra ι ι' T,
    canonicalAlgebra.finrank_hom_unit ι ι' T⟩

end Algebra

end TensorCat
