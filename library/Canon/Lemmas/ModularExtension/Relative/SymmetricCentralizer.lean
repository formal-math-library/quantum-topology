import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.TransparentAlgebra
import Canon.Lemmas.TensorCat.CentralizeSum
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.Condensation.CenterFactorization
import Canon.Lemmas.TensorCat.LocalModule.BosonFusion
import Canon.Lemmas.TensorCat.SubcategoryCentralizer
import Canon.Lemmas.TensorCat.SymmetricAnisotropic
import Canon.Lemmas.TensorCat.WittGroup.CondensationStep
import Canon.Lemmas.TensorCat.WittGroup.FermionHalf
import Canon.Lemmas.TensorCat.WittGroup.LocalDimension

/-!
# The dimension of the centralizer of a symmetric subcategory

Let `P` be a symmetric fusion subcategory of a non-degenerate braided fusion category `M`. The
dimension of `M` is that of `P` times that of its centralizer:
`TensorCat.FPdimCat_mul_FPdimCat_centralizer`.

Let `A` be a largest connected étale algebra in `P`. The free local `A`-modules on `P` are a
symmetric category without connected étale algebras, so it has at most two simple objects, and its
centralizer is that of the free local modules on the centralizer of `P`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.Obj

universe w v v₁ u u₁

namespace TensorCat

/-- If an object `A` represents the maps from `F X` to the unit object up to dimension, the
dimension of the source of `F` is the dimension of `A` times that of the fusion subcategory of the
retracts of the values of `F`. -/
theorem FPdimCat_eq_mul_FPdim_of_retract (k : Type w) [Field k] [IsAlgClosed k] {B : Type u₁}
    [Category.{v₁} B] [Preadditive B] [Linear k B] [MonoidalCategory B] [IsFusion k B]
    {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q] [IsFusion k Q]
    (F : B ⥤ Q) [F.Monoidal] [F.Additive] [F.Linear k] (A : B)
    (hA : ∀ X, Module.finrank k (X ⟶ A) = Module.finrank k (F.obj X ⟶ 𝟙_ Q)) (K : ObjectProperty Q)
    [IsThickMonoidal K] [IsFusion k K.FullSubcategory] (hK : ∀ X, K (F.obj X))
    (hF : ∀ Y, K Y → ∃ X, Nonempty (Retract Y (F.obj X))) :
    FPdimCat k B = FPdimCat k K.FullSubcategory * FPdim A := by
  let _ : (K.lift F hK).Monoidal := SubcategoryLift.monoidal K F hK
  have : (K.lift F hK).Additive := SubcategoryLift.additive K F hK
  have : (K.lift F hK).Linear k := SubcategoryLift.linear K F hK
  refine FPdimCat_eq_mul_FPdim_of_surjective k (K.lift F hK) A (fun X => ?_) fun Y _ => ?_
  · rw [hA]
    exact (finrank_hom_fullSubcategory k K ((K.lift F hK).obj X) (𝟙_ _)).symm
  · obtain ⟨X, ⟨r⟩⟩ := hF Y.obj Y.property
    refine ⟨X, ObjectProperty.homMk r.r, fun h => id_nonzero Y (ObjectProperty.hom_ext _ ?_)⟩
    have h1 : r.r = 0 := congrArg InducedCategory.Hom.hom h
    exact r.retract.symm.trans (h1 ▸ comp_zero)

namespace LocalMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- An object that centralizes the algebra centralizes the local modules that are centralized by the
free module on it. -/
theorem centralize_of_centralize_free {A : C} [MonObj A] [IsCommMonObj A] {V : C}
    (hV : Centralize V A) (N : LocalMod A) (h : Centralize (free A V hV) N) :
    Centralize V N.X := by
  have hi := isIso_freeGen_whiskerRight_tensorπ V hV N
  refine (cancel_mono (freeGen V hV ▷ N.X ≫ tensorπ (free A V hV) N)).1 ?_
  have h1 : tensorπ (free A V hV) N ≫ (β_ (free A V hV) N).hom.1 =
      (β_ (free A V hV).X N.X).hom ≫ tensorπ N (free A V hV) := tensorπ_braiding _ _
  have h2 : tensorπ N (free A V hV) ≫ (β_ N (free A V hV)).hom.1 =
      (β_ N.X (free A V hV).X).hom ≫ tensorπ (free A V hV) N := tensorπ_braiding _ _
  have h3 : (β_ (free A V hV) N).hom.1 ≫ (β_ N (free A V hV)).hom.1 = 𝟙 _ :=
    congrArg Subtype.val h
  rw [Category.id_comp, Category.assoc, ← reassoc_of% doubleBraiding_naturality_left, ← h2,
    ← reassoc_of% h1, h3]
  exact congrArg (_ ≫ ·) (Category.comp_id _)

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear k D] (G : D ⥤ C)
  [G.Additive] [G.Linear k] [G.Full] [G.Faithful]

/-- The maps from a free module to the unit object, if the algebra is a value of a full
embedding. -/
theorem finrank_hom_freeFunctor {A : C} [MonObj A] [IsCommMonObj A]
    (h : ∀ d, Centralize (G.obj d) A) {B : D} (i : G.obj B ≅ A) (X : D) :
    Module.finrank k (X ⟶ B) =
      Module.finrank k ((freeFunctor G h).obj X ⟶ 𝟙_ (LocalMod A)) := by
  let l : ((freeFunctor G h).obj X ⟶ 𝟙_ (LocalMod A)) ≃ₗ[k] (G.obj X ⟶ A) :=
    { toFun := fun g => freeFunctorGen G h X ≫ g.1
      invFun := fun g => freeFunctorDesc G h (𝟙_ (LocalMod A)) g
      map_add' := fun g g' => Preadditive.comp_add ..
      map_smul' := fun r g => Linear.comp_smul ..
      left_inv := fun g => freeFunctor_hom_ext _ _ (freeFunctorGen_desc _ _ _ _)
      right_inv := fun g => freeFunctorGen_desc G h (𝟙_ (LocalMod A)) g }
  let m : (X ⟶ B) →ₗ[k] (G.obj X ⟶ G.obj B) := G.mapLinearMap k
  exact ((LinearEquiv.ofBijective m ⟨fun _ _ h => G.map_injective h, G.map_surjective⟩).trans
    ((Linear.homCongr k (Iso.refl _) i).trans l.symm)).finrank_eq

end LocalMod

/-- An object centralizes a fusion subcategory if it centralizes its simple objects. -/
theorem centralizer_of_forall_simple (k : Type w) [Field k] {N : Type u} [Category.{v} N]
    [Preadditive N] [Linear k N] [MonoidalCategory N] [BraidedCategory N] [IsFusion k N]
    (K : ObjectProperty N) [IsThickMonoidal K] [IsFusion k K.FullSubcategory] {X : N}
    (h : ∀ Y : K.FullSubcategory, Simple Y → Centralize X Y.obj) : centralizer K X := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := N)
  intro Y hY
  obtain ⟨m, a, i, p, hp⟩ := exists_simpleClass_decomposition k (⟨Y, hY⟩ : K.FullSubcategory)
  refine (Centralize.of_sum_comp_eq_id (fun j => (p j).hom) (fun j => (i j).hom) ?_
    fun j => (h (a j).out inferInstance).symm).symm
  exact (K.ι.map_sum _ _).symm.trans (congrArg K.ι.map hp)

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]

/-- Let `F` be a braided functor whose source is larger by a factor that no transparent connected
étale algebra of the source exceeds. Then the unit object is the only transparent connected étale
algebra of the target. -/
theorem nonempty_iso_unit_of_transparent {E : Type u₁} [Category.{v₁} E] [Preadditive E]
    [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsFusion k E] {S : Type u}
    [Category.{v} S] [Preadditive S] [Linear k S] [MonoidalCategory S] [BraidedCategory S]
    [IsFusion k S] (F : E ⥤ S) [F.Braided] [F.Additive] [F.Linear k] {A : E}
    (hA : ∀ (A' : E) [MonObj A'], IsCondensable k A' → (∀ Y, Centralize A' Y) → FPdim A' ≤ FPdim A)
    (hd : FPdimCat k E = FPdimCat k S * FPdim A) (B : S) [MonObj B] (hB : IsCondensable k B)
    (h : ∀ Y, Centralize Y B) : Nonempty (B ≅ 𝟙_ S) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := S)
  have := IsMultitensor.monoidalLinear (k := k) (C := S)
  have := IsMultitensor.hasCoequalizers k S
  have : ∀ X : S, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft k
  have : ∀ X : S, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight k
  have : IsCommMonObj B := hB.1
  have : IsFusion k (LocalMod B) := LocalMod.isFusion_of_isCondensable k B hB fun N => h N.X
  let L : S ⥤ LocalMod B := LocalMod.freeFunctor (𝟭 S) h
  have h1 := FPdimCat_eq_mul_FPdim_of_surjective k L B
    (LocalMod.finrank_hom_freeFunctor k (𝟭 S) h (Iso.refl B)) fun N _ => by
      obtain ⟨i, r, hir⟩ := LocalMod.exists_retract_free hB.2.1 N (h N.X)
      exact ⟨N.X, r, fun h0 => id_nonzero N (hir.symm.trans (h0 ▸ comp_zero))⟩
  have h2 := FurtherProofs.EmergentFermions.le_FPdimCat_of_transparent k hA hd (F ⋙ L)
  have h3 := zero_lt_one.trans_le (one_le_FPdimCat_of_isFusion k (LocalMod B))
  rw [h1] at h2
  exact ⟨(exists_isMonHom_iso_unit_of_FPdim_lt_two k hB.2.2 (by nlinarith)).choose⟩

/-- The dimension of the centralizer of a completely anisotropic symmetric subcategory. -/
theorem FPdimCat_mul_FPdimCat_centralizer_of_anisotropic {N : Type u} [Category.{v} N]
    [Preadditive N] [Linear k N] [MonoidalCategory N] [BraidedCategory N] [IsFusion k N]
    (hN : HasTrivialMugerCenter N) (K : ObjectProperty N) [IsThickMonoidal K]
    [IsFusion k K.FullSubcategory] [IsFusion k (centralizer K).FullSubcategory]
    (hK : K ≤ centralizer K)
    (hA : ∀ (B : K.FullSubcategory) [MonObj B], IsCondensable k B → Nonempty (B ≅ 𝟙_ _)) :
    FPdimCat k K.FullSubcategory * FPdimCat k (centralizer K).FullSubcategory = FPdimCat k N := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := N)
  have hsym : ∀ X Y : K.FullSubcategory, Centralize X Y := fun X Y =>
    Centralize.of_map K.ι (hK X.obj X.property Y.obj Y.property)
  have hfin : Finite (SimpleClass K.FullSubcategory) := SimpleClass.finite_of_isFiniteAbelian k _
  let _ : Fintype (SimpleClass K.FullSubcategory) := Fintype.ofFinite _
  have h1 : FPdimCat k K.FullSubcategory = Fintype.card (SimpleClass K.FullSubcategory) := by
    rw [FPdimCat, finsum_eq_sum_of_fintype, Fintype.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(FrobeniusPerron.isInvertible_iff_FPdim_eq_one k a.out).1
      (isInvertible_of_symmetric_of_anisotropic k hsym hA a.out), one_pow, Nat.cast_one]
  have : Simple (𝟙_ K.FullSubcategory) := IsFusion.simple_unit k _
  by_cases h : ∀ X : K.FullSubcategory, Simple X → Nonempty (X ≅ 𝟙_ _)
  · have h2 : Fintype.card (SimpleClass K.FullSubcategory) = 1 :=
      Fintype.card_eq_one_iff.2 ⟨.mk (𝟙_ _), fun a => by
        rw [← SimpleClass.mk_out a, SimpleClass.mk_eq_mk_iff]
        exact h a.out inferInstance⟩
    have hfin : Finite (SimpleClass N) := SimpleClass.finite_of_isFiniteAbelian k _
    let _ : Fintype (SimpleClass N) := Fintype.ofFinite _
    rw [h1, h2, Nat.cast_one, one_mul, FPdimCat_fullSubcategory, FPdimCat, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun a _ => if_pos (centralizer_of_forall_simple k K fun Y hY => ?_)
    exact (centralize_unit_right a.out).of_iso_right (K.ι.mapIso (h Y hY).some).symm
  · push Not at h
    obtain ⟨g, hg, hg1⟩ := h
    have hgY (Y : K.FullSubcategory) (_ : Simple Y) : Nonempty (Y ≅ 𝟙_ _) ∨ Nonempty (Y ≅ g) :=
      or_iff_not_imp_left.2 fun h' =>
        nonempty_iso_of_symmetric_of_anisotropic k hsym hA Y g h' (not_nonempty_iff.2 hg1)
    have h2 : Fintype.card (SimpleClass K.FullSubcategory) = 2 := by
      rw [← Finset.card_univ, ← Finset.card_pair (a := SimpleClass.mk (𝟙_ K.FullSubcategory))
        (b := .mk g) fun h' => hg1.false ((SimpleClass.mk_eq_mk_iff _ _).1 h').some.symm]
      congr 1
      ext a
      rw [← SimpleClass.mk_out a]
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
        SimpleClass.mk_eq_mk_iff]
      exact hgY a.out inferInstance
    obtain ⟨g', ⟨e⟩, ⟨e'⟩⟩ := (exists_exactPairing_isIso_iff g).1
      (isInvertible_of_symmetric_of_anisotropic k hsym hA g)
    have : Simple g' := IsInvertible.simple k (IsInvertible.of_tensorIso e' e)
    obtain ⟨i⟩ : Nonempty (g' ≅ g) := (hgY g' inferInstance).resolve_left fun ⟨i⟩ =>
      hg1.false ((ρ_ g).symm ≪≫ whiskerLeftIso g i.symm ≪≫ e)
    rw [h1, h2, FPdimCat_eq_two_mul_of_centralizes k hN (g := g.obj)
      (K.ι.mapIso (whiskerLeftIso g i.symm ≪≫ e)) ⟨fun i => hg1.false (K.isoMk i)⟩ (centralizer K)
        fun X _ => ?_]
    · norm_cast
    · refine ⟨fun hX => hX g.obj g.property, fun hX => ?_⟩
      refine centralizer_of_forall_simple k K fun Y hY => ?_
      obtain ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ := hgY Y hY
      · exact (centralize_unit_right X).of_iso_right (K.ι.mapIso i).symm
      · exact hX.of_iso_right (K.ι.mapIso i).symm

/-- **The dimension of the centralizer of a symmetric subcategory.** -/
theorem FPdimCat_mul_FPdimCat_centralizer {M : Type u} [Category.{v} M] [Preadditive M]
    [Linear k M] [MonoidalCategory M] [BraidedCategory M] [IsFusion k M]
    (hM : HasTrivialMugerCenter M) (P : ObjectProperty M) [IsThickMonoidal P]
    [IsFusion k P.FullSubcategory] [IsFusion k (centralizer P).FullSubcategory]
    (hP : P ≤ centralizer P) :
    FPdimCat k P.FullSubcategory * FPdimCat k (centralizer P).FullSubcategory = FPdimCat k M := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := M)
  have := IsMultitensor.monoidalLinear (k := k) (C := M)
  have := IsMultitensor.hasCoequalizers k M
  have : ∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft k
  have : ∀ X : M, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight k
  have := IsLocallyFinite.hasFiniteBiproducts k P.FullSubcategory
  have : HasBinaryBiproducts P.FullSubcategory := hasBinaryBiproducts_of_finite_biproducts _
  obtain ⟨T, _, hT, -, hmax⟩ :=
    FurtherProofs.EmergentFermions.exists_isCondensable_transparent k (B := P.FullSubcategory)
  let A : M := P.ι.obj T
  have hA : IsCondensable k A := isCondensable_map T k P.ι hT
  have : IsCommMonObj A := hA.1
  have : IsFusion k (LocalMod A) := LocalMod.isFusion_of_isNondegenerate k hM hA
  have h (X : P.FullSubcategory) : Centralize (P.ι.obj X) A := hP _ X.property _ T.property
  have h' (X : (centralizer P).FullSubcategory) : Centralize ((centralizer P).ι.obj X) A :=
    X.property _ T.property
  let F := LocalMod.freeFunctor P.ι h
  let F' := LocalMod.freeFunctor (centralizer P).ι h'
  let K : ObjectProperty (LocalMod A) := fun Y => ∃ X, Nonempty (Retract Y (F.obj X))
  have hK : IsThickMonoidal K := isThickMonoidal_retract_obj F
  have := IsThickMonoidal.isFusion_fullSubcategory k K
  have := IsThickMonoidal.isFusion_fullSubcategory k (centralizer K)
  have hFF' (X : P.FullSubcategory) (Y : (centralizer P).FullSubcategory) :
      Centralize (F'.obj Y) (F.obj X) := by
    let G := centralizer fun Z : M => Z = A
    have hG (Z : G.FullSubcategory) : Centralize (G.ι.obj Z) A := Z.property A rfl
    let X' : G.FullSubcategory := ⟨X.obj, fun _ e => e ▸ h X⟩
    let Y' : G.FullSubcategory := ⟨Y.obj, fun _ e => e ▸ h' Y⟩
    exact Centralize.map (X := Y') (Y := X') (LocalMod.freeFunctor G.ι hG)
      (Centralize.of_map G.ι (Y.property _ X.property))
  have hKK : K ≤ centralizer K := fun Y ⟨X, ⟨r⟩⟩ Y' ⟨X', ⟨r'⟩⟩ =>
    .of_retract r (Centralize.of_retract r' (Centralize.map F
      (Centralize.of_map P.ι (hP _ X'.property _ X.property)))).symm
  have h1 : FPdimCat k P.FullSubcategory = FPdimCat k K.FullSubcategory * FPdim T :=
    FPdimCat_eq_mul_FPdim_of_retract k F T (LocalMod.finrank_hom_freeFunctor k P.ι h (Iso.refl A)) K
      (fun X => ⟨X, ⟨.refl _⟩⟩) fun _ hY => hY
  let T' : (centralizer P).FullSubcategory := ⟨A, hP A T.property⟩
  have h2 : FPdimCat k (centralizer P).FullSubcategory =
      FPdimCat k (centralizer K).FullSubcategory * FPdim T' := by
    refine FPdimCat_eq_mul_FPdim_of_retract k F' T'
      (LocalMod.finrank_hom_freeFunctor k (centralizer P).ι h' (Iso.refl A)) (centralizer K)
      (fun Y Z ⟨X, ⟨r⟩⟩ => (Centralize.of_retract r (hFF' X Y).symm).symm) fun N hN => ?_
    have hN' : centralizer P N.X := fun Z hZ =>
      (LocalMod.centralize_of_centralize_free (h ⟨Z, hZ⟩) N
        (hN _ ⟨⟨Z, hZ⟩, ⟨.refl _⟩⟩).symm).symm
    obtain ⟨i, r, hir⟩ := LocalMod.exists_retract_free hA.2.1 N (h' ⟨N.X, hN'⟩)
    exact ⟨⟨N.X, hN'⟩, ⟨i, r, hir⟩⟩
  let _ : (K.lift F fun X => ⟨X, ⟨.refl _⟩⟩).Monoidal := SubcategoryLift.monoidal K F _
  let _ : (K.lift F fun X => ⟨X, ⟨.refl _⟩⟩).Braided :=
    ⟨fun X Y => ObjectProperty.hom_ext K (Functor.Braided.braided (F := F) X Y)⟩
  have : (K.lift F fun X => ⟨X, ⟨.refl _⟩⟩).Additive := SubcategoryLift.additive K F _
  have : (K.lift F fun X => ⟨X, ⟨.refl _⟩⟩).Linear k := SubcategoryLift.linear K F _
  have h3 := FPdimCat_mul_FPdimCat_centralizer_of_anisotropic k
    (LocalMod.hasTrivialMugerCenter k hM hA) K hKK fun B _ hB =>
      nonempty_iso_unit_of_transparent k (K.lift F fun X => ⟨X, ⟨.refl _⟩⟩) hmax h1 B hB
        fun Y => Centralize.of_map K.ι (hKK _ Y.property _ B.property)
  rw [h1, h2, FPdim_fullSubcategory k P, FPdim_fullSubcategory k (centralizer P),
    ← LocalMod.FPdimCat_mul_FPdim_sq k hM hA, ← h3]
  change _ * FPdim A * (_ * FPdim A) = _
  ring

end TensorCat
