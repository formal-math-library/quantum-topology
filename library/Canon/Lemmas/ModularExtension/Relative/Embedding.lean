import Canon.Lemmas.Checks.TensorCat.SurfaceDefectEquivalence
import Canon.Lemmas.FurtherTheorems.RelativeProduct.MapEquivalence
import Canon.Lemmas.ModularExtension.Minimal.DiagonalAlgebra
import Canon.Lemmas.ModularExtension.Relative.Centralizing
import Canon.Lemmas.ModularExtension.Relative.MonoidalIso
import Canon.Lemmas.ModularExtension.Relative.Recognition

/-!
# The embedding of the product over a symmetric category

Let `C` and `D` be braided fusion categories over `E`, with minimal extensions `M` and `N`.  The
relative product of `M` and `N` is the category of local modules over the gluing algebra of `E` in
`M ⊠ N`.  In it the product of `C` and `D` over `E` is embedded, which is the category of local
modules over the gluing algebra of `E` in `C ⊠ D`.

* `FurtherTheorems.isRelativeProduct_iff_exists_isFreeOn`: any Deligne product of `M` and `N` and any
  gluing algebra in it give the relative products.
* `FurtherTheorems.isRelativeProduct_iff_exists_embedding`: an embedding of the product of `C` and `D`
  over `E` makes a category a relative product exactly when it is equivalent to the one in the local
  modules over the gluing algebra in `M ⊠ N`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Functor (MonoidallyIso)
open TensorCat TensorCat.LocalMod FurtherTheorems.RelativeProduct StandardForms.GaloisSignature
open scoped Obj

universe v v₄ u₀ u u' u₁ u₂ u₃ u₄ u₅

namespace CategoryTheory.Functor.MonoidallyIso

/-- Composition of isomorphic functors with an inverse. -/
theorem comp_inverse {B X Y : Type*} [Category* B]
    [MonoidalCategory B] [Category* X] [MonoidalCategory X] [Category* Y] [MonoidalCategory Y]
    {H : X ⥤ Y} [H.Monoidal] {K : Y ⥤ X} [K.Monoidal] (h : MonoidallyIso (H ⋙ K) (𝟭 X))
    {f : B ⥤ Y} [f.Monoidal] {j : B ⥤ X} [j.Monoidal] (hj : MonoidallyIso f (j ⋙ H)) :
    MonoidallyIso (f ⋙ K) j :=
  (hj.comp_right K).trans ((MonoidallyIso.assoc j H K).trans ((h.comp_left j).trans (.comp_id j)))

end CategoryTheory.Functor.MonoidallyIso

namespace TensorCat

open Functor.LaxMonoidal

variable {C : Type*} [Category* C] [MonoidalCategory C] {D : Type*} [Category* D]
  [MonoidalCategory D] {M : Type*} [Category* M] [MonoidalCategory M] {N : Type*} [Category* N]
  [MonoidalCategory N] {P : Type*} [Category* P] [MonoidalCategory P] {Q : Type*} [Category* Q]
  [MonoidalCategory Q]

/-- An algebra that is isomorphic to a condensable one is condensable. -/
theorem IsCondensable.of_iso {k : Type*} [Field k] [Preadditive Q] [Linear k Q]
    [BraidedCategory Q] {A B : Q} [MonObj A] [hB : MonObj B] (h : IsCondensable k A) (e : A ≅ B)
    [IsMonHom e.hom] : IsCondensable k B := by
  have h0 : hB = MonObj.ofIso e := by
    refine MonObj.ext_iff.2 ?_
    rw [MonObj.ofIso_mul, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc]
    simp
  rw [h0]
  exact h.monObjOfIso k e

/-- A braided equivalence has a braided inverse. -/
theorem exists_comp_monoidallyIso_id [Preadditive P] [Linear ℂ P] [BraidedCategory P]
    [Preadditive Q] [Linear ℂ Q] [BraidedCategory Q] (H : P ⥤ Q) [H.Braided] [H.IsEquivalence]
    [H.Additive] [H.Linear ℂ] :
    ∃ (K : Q ⥤ P) (_ : K.Braided), K.IsEquivalence ∧ K.Additive ∧ K.Linear ℂ ∧
      MonoidallyIso (H ⋙ K) (𝟭 P) := by
  obtain ⟨K, _, h1, h2, h3, e, he⟩ := (IsEquivalentExtension.comp_equivalence (𝟭 P) H).symm
  exact ⟨K, _, h1, h2, h3, ((MonoidallyIso.id_comp H).symm.comp_right K).trans ⟨e, he⟩⟩

/-- The first variable of a composite of functors. -/
theorem monoidallyIso_fstFunctor {S : C × D ⥤ Q} [S.Monoidal] {Φ : Q ⥤ P} [Φ.Monoidal]
    {T : C × D ⥤ P} [T.Monoidal] (h : MonoidallyIso (S ⋙ Φ) T) :
    MonoidallyIso (fstFunctor S ⋙ Φ) (fstFunctor T) :=
  let _ := Functor.constUnitMonoidalB C (D := D)
  (MonoidallyIso.assoc _ S Φ).trans (h.comp_left _)

/-- The second variable of a composite of functors. -/
theorem monoidallyIso_sndFunctor {S : C × D ⥤ Q} [S.Monoidal] {Φ : Q ⥤ P} [Φ.Monoidal]
    {T : C × D ⥤ P} [T.Monoidal] (h : MonoidallyIso (S ⋙ Φ) T) :
    MonoidallyIso (sndFunctor S ⋙ Φ) (sndFunctor T) :=
  let _ := Functor.constUnitMonoidalB D (D := C)
  (MonoidallyIso.assoc _ S Φ).trans (h.comp_left _)

variable (F : C ⥤ M) [F.Monoidal] (F' : D ⥤ N) [F'.Monoidal] (T : M × N ⥤ P) [T.Monoidal]

/-- The composite of two products of functors. -/
theorem monoidallyIso_prod_comp {B : Type*} [Category* B] [MonoidalCategory B] (a : B ⥤ C)
    [a.Monoidal] (b : B ⥤ D) [b.Monoidal] :
    MonoidallyIso (a.prod b ⋙ F.prod F' ⋙ T) ((a ⋙ F).prod (b ⋙ F') ⋙ T) := by
  refine ⟨Iso.refl _, ?_, fun x y => ?_⟩
  · simp only [Functor.LaxMonoidal.comp_ε, Iso.refl_hom, NatTrans.id_app, Category.comp_id,
      Category.assoc, Functor.comp_map, ← T.map_comp]
    congr 2
  · simp only [Functor.LaxMonoidal.comp_μ, Iso.refl_hom, NatTrans.id_app, Category.comp_id,
      Category.assoc, Functor.comp_map, ← T.map_comp, id_tensorHom_id, Category.id_comp]
    congr 2

/-- The first variable of a functor on a product of functors. -/
theorem monoidallyIso_fstFunctor_prod :
    MonoidallyIso (F ⋙ fstFunctor T) (fstFunctor (F.prod F' ⋙ T)) := by
  refine ⟨NatIso.ofComponents
    (fun b => T.mapIso (Iso.prod (Iso.refl (F.obj b)) (Functor.Monoidal.εIso F')))
    (fun {b c} f => ?_), ⟨?_, fun b c => ?_⟩⟩
  · change T.map (Prod.mkHom (F.map f) (𝟙 _)) ≫ T.map (Prod.mkHom (𝟙 _) (ε F')) =
        T.map (Prod.mkHom (𝟙 _) (ε F')) ≫ T.map (Prod.mkHom (F.map f) (F'.map (𝟙 _)))
    rw [← T.map_comp, ← T.map_comp]
    congr 1
    ext <;> simp
  · change (ε (fstFunctor T) ≫ (fstFunctor T).map (ε F)) ≫
      T.map (Prod.mkHom (𝟙 (F.obj (𝟙_ C))) (ε F')) = ε (fstFunctor (F.prod F' ⋙ T))
    rw [ε_fstFunctor, ε_fstFunctor]
    change (ε T ≫ T.map (Prod.mkHom (ε F) (𝟙 _))) ≫ T.map (Prod.mkHom (𝟙 _) (ε F')) =
      ε T ≫ T.map (Prod.mkHom (ε F) (ε F'))
    rw [Category.assoc, ← T.map_comp]
    congr 2
    ext <;> simp
  · change (μ (fstFunctor T) (F.obj b) (F.obj c) ≫ (fstFunctor T).map (μ F b c)) ≫
      T.map (Prod.mkHom (𝟙 (F.obj (b ⊗ c))) (ε F')) =
        (T.map (Prod.mkHom (𝟙 (F.obj b)) (ε F')) ⊗ₘ T.map (Prod.mkHom (𝟙 (F.obj c)) (ε F'))) ≫
          μ (fstFunctor (F.prod F' ⋙ T)) b c
    simp only [μ_fstFunctor, fstFunctor_map, fstFunctor_obj, Functor.LaxMonoidal.comp_μ,
      Functor.comp_obj, Functor.comp_map, Functor.prod_obj, Functor.prod_map, Category.assoc]
    rw [Functor.LaxMonoidal.μ_natural_assoc, ← T.map_comp, ← T.map_comp, ← T.map_comp,
      ← T.map_comp]
    congr 2
    ext
    · simp
    · simp only [CategoryTheory.prod_comp_snd, prodMonoidal_tensorHom, Prod.mkHom,
        Functor.prod_μ_snd]
      rw [Category.id_comp]
      exact leftUnitor_hom_comp_ε F'

/-- The second variable of a functor on a product of functors. -/
theorem monoidallyIso_sndFunctor_prod :
    MonoidallyIso (F' ⋙ sndFunctor T) (sndFunctor (F.prod F' ⋙ T)) := by
  refine ⟨NatIso.ofComponents
    (fun b => T.mapIso (Iso.prod (Functor.Monoidal.εIso F) (Iso.refl (F'.obj b))))
    (fun {b c} f => ?_), ⟨?_, fun b c => ?_⟩⟩
  · change T.map (Prod.mkHom (𝟙 _) (F'.map f)) ≫ T.map (Prod.mkHom (ε F) (𝟙 _)) =
        T.map (Prod.mkHom (ε F) (𝟙 _)) ≫ T.map (Prod.mkHom (F.map (𝟙 _)) (F'.map f))
    rw [← T.map_comp, ← T.map_comp]
    congr 1
    ext <;> simp
  · change (ε (sndFunctor T) ≫ (sndFunctor T).map (ε F')) ≫
      T.map (Prod.mkHom (ε F) (𝟙 (F'.obj (𝟙_ D)))) = ε (sndFunctor (F.prod F' ⋙ T))
    rw [ε_sndFunctor, ε_sndFunctor]
    change (ε T ≫ T.map (Prod.mkHom (𝟙 _) (ε F'))) ≫ T.map (Prod.mkHom (ε F) (𝟙 _)) =
      ε T ≫ T.map (Prod.mkHom (ε F) (ε F'))
    rw [Category.assoc, ← T.map_comp]
    congr 2
    ext <;> simp
  · change (μ (sndFunctor T) (F'.obj b) (F'.obj c) ≫ (sndFunctor T).map (μ F' b c)) ≫
      T.map (Prod.mkHom (ε F) (𝟙 (F'.obj (b ⊗ c)))) =
        (T.map (Prod.mkHom (ε F) (𝟙 (F'.obj b))) ⊗ₘ T.map (Prod.mkHom (ε F) (𝟙 (F'.obj c)))) ≫
          μ (sndFunctor (F.prod F' ⋙ T)) b c
    simp only [μ_sndFunctor, sndFunctor_map, sndFunctor_obj, Functor.LaxMonoidal.comp_μ,
      Functor.comp_obj, Functor.comp_map, Functor.prod_obj, Functor.prod_map, Category.assoc]
    rw [Functor.LaxMonoidal.μ_natural_assoc, ← T.map_comp, ← T.map_comp, ← T.map_comp,
      ← T.map_comp]
    congr 2
    ext
    · simp only [CategoryTheory.prod_comp_fst, prodMonoidal_tensorHom, Prod.mkHom,
        Functor.prod_μ_fst]
      rw [Category.id_comp]
      exact leftUnitor_hom_comp_ε F
    · simp

end TensorCat

namespace FurtherTheorems.RelativeProduct.IsFreeOn

/-- The free modules over an algebra, along a braided functor and an isomorphism of algebras. -/
theorem map_restrictScalars {C : Type*} [Category* C] [MonoidalCategory C] {Z : Type*} [Category* Z]
    [MonoidalCategory Z] {P : Type*} [Category* P] [MonoidalCategory P] [BraidedCategory P]
    [HasCoequalizers P] [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {Q : Type*} [Category* Q]
    [MonoidalCategory Q] [BraidedCategory Q] [HasCoequalizers Q]
    [∀ X : Q, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : Q, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {A : P} [MonObj A] [IsCommMonObj A]
    (hA : IsSeparableAlgebra A) (G : P ⥤ Q) [G.Braided] {B : Q} [MonObj B] [IsCommMonObj B]
    (f : B ⟶ G.obj A) [IsMonHom f] [IsIso f] {t : C ⥤ P} [t.Monoidal] {j : C ⥤ Z} [j.Monoidal]
    {H : Z ⥤ LocalMod A} [H.Monoidal] (h : IsFreeOn t A (j ⋙ H)) {s : C ⥤ Q} [s.Monoidal]
    (hs : MonoidallyIso s (t ⋙ G)) :
    letI := Published.LocalModule.mapBraided G hA
    letI := restrictScalarsBraided f
    IsFreeOn s B (j ⋙ H ⋙ Published.LocalModule.map G A ⋙ RelativeProduct.restrictScalars f) := by
  let _ := Published.LocalModule.mapBraided G hA
  let _ := restrictScalarsBraided f
  obtain ⟨a, _⟩ := hs
  obtain ⟨b, _⟩ := (MonoidallyIso.assoc (j ⋙ H) (Published.LocalModule.map G A)
    (RelativeProduct.restrictScalars f)).trans (MonoidallyIso.assoc j H _)
  exact (((h.map hA G).restrictScalars f).of_iso_left a).of_iso_right b

end FurtherTheorems.RelativeProduct.IsFreeOn

namespace Published3.IsGluingAlgebra

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] {P : Type u'} [Category.{v} P] [Preadditive P] [Linear ℂ P]
  [MonoidalCategory P] {F : B × B ⥤ P} [F.Monoidal]

/-- Linear monoidal functors preserve gluing algebras. -/
theorem map {A : P} [MonObj A] (h : IsGluingAlgebra F A) {P' : Type u₁} [Category.{v₄} P']
    [Preadditive P'] [Linear ℂ P'] [MonoidalCategory P'] (Φ : P ⥤ P') [Φ.Monoidal] [Φ.Additive]
    [Φ.Linear ℂ] : IsGluingAlgebra (F ⋙ Φ) (Φ.obj A) := by
  obtain ⟨hB, Q, _, _, _, _, D, _, t, _, e, R, _, adj, G, _, e', i, h1, h2, h3, h4, h5, h6, _,
    hi⟩ := h
  refine ⟨hB, Q, _, _, _, _, D, _, t, _, e, R, _, adj, G ⋙ Φ, inferInstance,
    (Functor.associator D G Φ).symm ≪≫ Functor.isoWhiskerRight e' Φ, Φ.mapIso i, h1, h2, h3, h4,
    inferInstance, inferInstance, inferInstanceAs (NatTrans.IsMonoidal
      ((Functor.associator D G Φ).inv ≫ Functor.whiskerRight e'.hom Φ)), ⟨?_, ?_⟩⟩
  · have h := congrArg (Functor.LaxMonoidal.ε Φ ≫ Φ.map ·) hi.one_hom
    rw [Functor.obj.η_def (F := G ⋙ Φ)]
    simpa using h
  · have h := congrArg (Functor.LaxMonoidal.μ Φ _ _ ≫ Φ.map ·) hi.mul_hom
    rw [Functor.obj.μ_def (F := G ⋙ Φ)]
    simpa using h

end Published3.IsGluingAlgebra

namespace FurtherTheorems

variable {E : Type u₀} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [RightRigidCategory E] [IsFusion ℂ E]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] {D : Type u'} [Category.{v} D] [Preadditive D] [Linear ℂ D]
  [MonoidalCategory D] [BraidedCategory D] {η : E ⥤ C} {θ : E ⥤ D} {Q : Type u₄} [Category.{v} Q]
  [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q] [BraidedCategory Q] [MonoidalPreadditive Q]
  [HasFiniteBiproducts Q] {S : C × D ⥤ Q} [S.Monoidal] [hS : Fact (IsProdBraided S)]

section

omit [Linear ℂ Q]

omit [Preadditive D] [Linear ℂ D] in
/-- The objects of the first factor are local over the gluing algebra. -/
theorem centralize_fst_glue [η.Braided] (hη : IsBraidedFusionOver ℂ η) (c : C) :
    Centralize ((fstFunctor S).obj c) (glue η θ S) :=
  canonicalAlgebra.centralize_fst (RevBraided.toRev η) θ
    (show IsProdBraided (revRev S) from hS.out) (X := c) fun e =>
      ((mugerCenter_iff C).1 (hη.essImage_eq ▸ η.obj_mem_essImage e) c).symm

omit [Preadditive C] [Linear ℂ C] in
/-- The objects of the second factor are local over the gluing algebra. -/
theorem centralize_snd_glue [θ.Braided] (hθ : IsBraidedFusionOver ℂ θ) (d : D) :
    Centralize ((sndFunctor S).obj d) (glue η θ S) :=
  canonicalAlgebra.centralize_snd (RevBraided.toRev η) θ
    (show IsProdBraided (revRev S) from hS.out) fun e =>
      ((mugerCenter_iff D).1 (hθ.essImage_eq ▸ θ.obj_mem_essImage e) d).symm

end

variable [MonoidalPreadditive E] [MonoidalLinear ℂ E] [IsFusion ℂ C] [IsFusion ℂ D]
  [η.Braided] [η.Additive] [η.Linear ℂ] [η.Full] [η.Faithful]
  [θ.Braided] [θ.Additive] [θ.Linear ℂ] [θ.Full] [θ.Faithful]
  [Fact (IsDeligneProduct ℂ S)]
  [MonoidalLinear ℂ Q] [HasCoequalizers Q] [∀ X : Q, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : Q, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The functor from the local modules over the gluing algebra in the product of `C` and `D`. -/
noncomputable instance {P : Type u₅} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P]
    [HasCoequalizers P] [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)] (Φ : Q ⥤ P) [Φ.Braided] :
    (Published.LocalModule.map Φ (glue η θ S)).Braided :=
  Published.LocalModule.mapBraided Φ (isCondensable_glue η θ S hS.out).2.1

variable {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {Z : Type u₃} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]
  {ι : C ⥤ M} [ι.Braided] {κ : D ⥤ N} [κ.Braided] {j : C ⥤ Z} [j.Braided] {l : D ⥤ Z} [l.Braided]
  {P : Type (max 1 u₁ u₂)} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P]
  [HasCoequalizers P] [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

omit [IsFusion ℂ C] [IsFusion ℂ D] in
/-- Every Deligne product of `M` and `N`, with every gluing algebra, gives the relative products. -/
theorem isRelativeProduct_iff_exists_isFreeOn (hη : IsBraidedFusionOver ℂ η)
    (hθ : IsBraidedFusionOver ℂ θ) (hι : IsMinimalExtension ι) (hκ : IsMinimalExtension κ)
    {T : M × N ⥤ P} [T.Monoidal] (hT : IsDeligneProduct ℂ T) (hb : IsProdBraided T) {A : P}
    [MonObj A] [IsCommMonObj A] (hA : IsCondensable ℂ A)
    (hg : Published3.IsGluingAlgebra ((η ⋙ ι).prod (θ ⋙ κ) ⋙ T) A) :
    IsRelativeProduct η θ ι κ j l ↔
      ∃ (H : Z ⥤ LocalMod A) (_ : H.Braided), H.IsEquivalence ∧ H.Additive ∧ H.Linear ℂ ∧
        IsFreeOn (ι ⋙ fstFunctor T) A (j ⋙ H) ∧ IsFreeOn (κ ⋙ sndFunctor T) A (l ⋙ H) := by
  let _ := Functor.constUnitMonoidalB C (D := N)
  let _ := Functor.constUnitMonoidalB D (D := M)
  have := hι.isFusion
  have := hκ.isFusion
  obtain ⟨_, _, _, _, _, _, -⟩ := id hι
  obtain ⟨_, _, _, _, _, _, -⟩ := id hκ
  have := hT.isFusion
  have := hT.hasFiniteBiproducts
  constructor
  · rintro ⟨-, -, -, -, P', _, _, _, _, _, _, _, _, _, _, T', _, hT', hb', A', _, _, hA', hg', H, _,
      _, _, _, ⟨u, _, hu⟩, w, _, hw⟩
    have : Fact (IsDeligneProduct ℂ T) := ⟨hT⟩
    obtain ⟨G, _, _, _, e, _, _⟩ := exists_braidedEquivalence_iso hT' hb' hT hb
    have he : MonoidallyIso (T' ⋙ G) T := ⟨e, ‹_›⟩
    let _ := Published.LocalModule.mapBraided G hA'.2.1
    -- an isomorphism of the two algebras
    obtain ⟨s, _⟩ := (MonoidallyIso.assoc ((η ⋙ ι).prod (θ ⋙ κ)) T' G).trans (he.comp_left _)
    obtain ⟨i, _⟩ := exists_glue_iso (η ⋙ ι) (θ ⋙ κ) T hg
    obtain ⟨i', _⟩ := exists_glue_iso (η ⋙ ι) (θ ⋙ κ) T ((hg'.map G).of_natIso s)
    let f : A ⟶ G.obj A' := i.inv ≫ i'.hom
    have : IsIso f := inferInstance
    have : IsMonHom f := inferInstance
    let _ := restrictScalarsBraided f
    refine ⟨H ⋙ Published.LocalModule.map G A' ⋙ restrictScalars f, inferInstance, inferInstance,
      inferInstance, inferInstance, ?_, ?_⟩
    · exact .map_restrictScalars hA'.2.1 G f
        ⟨u ≫ (Functor.associator j H (forget A')).inv, inferInstance, fun c => by simpa using hu c⟩
        (((monoidallyIso_fstFunctor he).symm.comp_left ι).trans
          ((MonoidallyIso.assoc ι (fstFunctor T') G).symm.trans
            (MonoidallyIso.comp_right (exists_prod'_const_iso ι T') G)))
    · exact .map_restrictScalars hA'.2.1 G f
        ⟨w ≫ (Functor.associator l H (forget A')).inv, inferInstance, fun c => by simpa using hw c⟩
        (((monoidallyIso_sndFunctor he).symm.comp_left κ).trans
          ((MonoidallyIso.assoc κ (sndFunctor T') G).symm.trans
            (MonoidallyIso.comp_right (exists_const_prod'_iso κ T') G)))
  · rintro ⟨H, _, h1, h2, h3, h4, h5⟩
    obtain ⟨s, _⟩ := exists_prod'_const_iso ι T
    obtain ⟨s', _⟩ := exists_const_prod'_iso κ T
    have : NatTrans.IsMonoidal s.symm.hom := inferInstanceAs (NatTrans.IsMonoidal s.inv)
    have : NatTrans.IsMonoidal s'.symm.hom := inferInstanceAs (NatTrans.IsMonoidal s'.inv)
    obtain ⟨u, _, hu⟩ := h4.of_iso_left s.symm
    obtain ⟨u', _, hu'⟩ := h5.of_iso_left s'.symm
    exact ⟨hη, hθ, hι, hκ, P, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›,
      T, ‹_›, hT, hb, A, ‹_›, ‹_›, hA, hg, H, ‹_›, h1, h2, h3,
      ⟨u ≫ (Functor.associator j H (forget _)).hom, inferInstance, fun c => by simpa using hu c⟩,
      u' ≫ (Functor.associator l H (forget _)).hom, inferInstance, fun x => by simpa using hu' x⟩

/-- **The embedding in the relative product.**  Let `Q` and `P` be Deligne products of `C` and `D`
and of `M` and `N`, and let `Φ : Q ⥤ P` be the product of the two extensions.  The local modules
over the gluing algebra of `E` in `Q` are the product of `C` and `D` over `E`, in which `C` and `D`
are the free modules.  A category `Z` is a relative product exactly when an embedding `F` of this
category makes it an extension that is equivalent to the local modules over the gluing algebra in
`P`; the functors from `C` and `D` are the restrictions of `F`. -/
theorem isRelativeProduct_iff_exists_embedding (hη : IsBraidedFusionOver ℂ η)
    (hθ : IsBraidedFusionOver ℂ θ) (hι : IsMinimalExtension ι) (hκ : IsMinimalExtension κ)
    (T : M × N ⥤ P) [T.Monoidal] (hT : IsDeligneProduct ℂ T) (hb : IsProdBraided T) (Φ : Q ⥤ P)
    [Φ.Braided] [Φ.Additive] [Φ.Linear ℂ] (hΦ : MonoidallyIso (S ⋙ Φ) (ι.prod κ ⋙ T)) :
    IsRelativeProduct η θ ι κ j l ↔
      ∃ (F : LocalMod (glue η θ S) ⥤ Z) (_ : F.Braided),
        IsEquivalentExtension (Published.LocalModule.map Φ (glue η θ S)) F ∧
        MonoidallyIso (freeFunctor (fstFunctor S) (centralize_fst_glue hη) ⋙ F) j ∧
        MonoidallyIso (freeFunctor (sndFunctor S) (centralize_snd_glue hθ) ⋙ F) l := by
  have := hι.isFusion
  have := hκ.isFusion
  obtain ⟨_, _, _, _, _, _, -⟩ := id hι
  obtain ⟨_, _, _, _, _, _, -⟩ := id hκ
  have := hT.isFusion
  have := hT.hasFiniteBiproducts
  have : IsFusion ℂ Q := (Fact.out : IsDeligneProduct ℂ S).isFusion
  have : Fact (IsDeligneProduct ℂ T) := ⟨hT⟩
  have hA := isCondensable_glue η θ S hS.out
  have hfst : MonoidallyIso (fstFunctor S ⋙ Φ) (ι ⋙ fstFunctor T) :=
    (monoidallyIso_fstFunctor hΦ).trans (monoidallyIso_fstFunctor_prod ι κ T).symm
  have hsnd : MonoidallyIso (sndFunctor S ⋙ Φ) (κ ⋙ sndFunctor T) :=
    (monoidallyIso_sndFunctor hΦ).trans (monoidallyIso_sndFunctor_prod ι κ T).symm
  have hg : Published3.IsGluingAlgebra ((η ⋙ ι).prod (θ ⋙ κ) ⋙ T) (Φ.obj (glue η θ S)) := by
    obtain ⟨s, _⟩ := (MonoidallyIso.assoc (η.prod θ) S Φ).trans
      ((hΦ.comp_left (η.prod θ)).trans (monoidallyIso_prod_comp ι κ T η θ))
    exact ((isGluingAlgebra_glue η θ S).map Φ).of_natIso s
  obtain ⟨i, _⟩ := exists_glue_iso (η ⋙ ι) (θ ⋙ κ) T hg
  have hA' : IsCondensable ℂ (Φ.obj (glue η θ S)) :=
    (isCondensable_glue (η ⋙ ι) (θ ⋙ κ) T hb).of_iso i
  -- the free modules in the product of `C` and `D`
  have hj₀ : IsFreeOn (fstFunctor S ⋙ Φ) (Φ.obj (glue η θ S))
      (freeFunctor (fstFunctor S) (centralize_fst_glue hη) ⋙
        Published.LocalModule.map Φ (glue η θ S)) :=
    (IsFreeOn.free (centralize_fst_glue hη)).map hA.2.1 Φ
  have hl₀ : IsFreeOn (sndFunctor S ⋙ Φ) (Φ.obj (glue η θ S))
      (freeFunctor (sndFunctor S) (centralize_snd_glue hθ) ⋙
        Published.LocalModule.map Φ (glue η θ S)) :=
    (IsFreeOn.free (centralize_snd_glue hθ)).map hA.2.1 Φ
  let Ψ := Published.LocalModule.map Φ (glue η θ S)
  rw [isRelativeProduct_iff_exists_isFreeOn hη hθ hι hκ hT hb hA' hg]
  constructor
  · rintro ⟨H, _, _, _, _, hj, hl⟩
    obtain ⟨K, _, _, _, _, hK⟩ := exists_comp_monoidallyIso_id H
    obtain ⟨a, _⟩ := hfst
    obtain ⟨b, _⟩ := hsnd
    exact ⟨Ψ ⋙ K, inferInstance, .comp_equivalence Ψ K,
      (MonoidallyIso.assoc _ Ψ K).symm.trans (hK.comp_inverse (hj₀.exists_iso (hj.of_iso_left a))),
      (MonoidallyIso.assoc _ Ψ K).symm.trans (hK.comp_inverse (hl₀.exists_iso (hl.of_iso_left b)))⟩
  · rintro ⟨F, _, ⟨K, _, _, _, _, e, _⟩, hj, hl⟩
    have he : MonoidallyIso F (Ψ ⋙ K) := MonoidallyIso.symm ⟨e, ‹_›⟩
    obtain ⟨H, _, h1, h2, h3, hH⟩ := exists_comp_monoidallyIso_id K
    obtain ⟨c, _⟩ := (hH.comp_inverse (hj.symm.trans ((he.comp_left _).trans
      (MonoidallyIso.assoc _ Ψ K).symm))).symm
    obtain ⟨d, _⟩ := (hH.comp_inverse (hl.symm.trans ((he.comp_left _).trans
      (MonoidallyIso.assoc _ Ψ K).symm))).symm
    obtain ⟨a, _⟩ := hfst.symm
    obtain ⟨b, _⟩ := hsnd.symm
    exact ⟨H, inferInstance, h1, h2, h3, (hj₀.of_iso_left a).of_iso_right c,
      (hl₀.of_iso_left b).of_iso_right d⟩

end FurtherTheorems
