import Canon.Other.Proofs.Category.Modular.DeligneProduct
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Semisimple
import Canon.Other.Proofs.Lemmas.Category.Fusion.Tensor
import Canon.Other.Proofs.Lemmas.Category.GradedVect.SmallModel
import Canon.Other.Proofs.Lemmas.Category.HomFinrank
import Canon.Other.Proofs.Lemmas.Category.Mat.Braided
import Canon.Other.Proofs.Lemmas.Category.Modular.SplitFamily
import Canon.Other.Proofs.Lemmas.Category.Rigidity.MonoidalFunctorPairing
import Canon.Other.Proofs.Lemmas.Category.Split.Rigid
import Canon.Other.Proofs.Lemmas.Category.LinearTensor.Monoidal
import Canon.Other.Proofs.Lemmas.Category.LinearTensor.Splitting
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.SimpleClass
import Mathlib.CategoryTheory.Monoidal.Braided.Transport
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Existence of Deligne products of ribbon fusion categories

Two ribbon fusion categories over an algebraically closed field have a ribbon Deligne product
which is a ribbon fusion category with objects in any given universe and morphisms in any given
universe at least that of the field: the formal
direct sums of pairs of objects, with tensor products of morphism spaces, moved to a small model.
-/

open CategoryTheory MonoidalCategory Limits ExactPairing Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace Canon

universe u v w v₁ v₂ u₁ u₂

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory k C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D] [BraidedCategory D]
  [RibbonCategory D] [IsFusionCategory k D]

/-- A fusion category over an algebraically closed field is split by finitely many members, one of
them isomorphic to the unit. -/
theorem IsFusionCategory.exists_fin_splittingFamily (k : Type w) [Field k] [IsAlgClosed k]
    (C : Type u₁) [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFusionCategory k C] :
    ∃ (n : ℕ) (s : Fin n → C) (i : Fin n), IsSplittingFamily k s ∧ Nonempty (s i ≅ 𝟙_ C) := by
  have : Finite (SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := k)
  have := simple_unit k (C := C)
  have h := isSplittingFamily_simpleRep k (C := C)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (SimpleClass C)
  obtain ⟨i⟩ := SimpleClass.rep_mk (𝟙_ C)
  refine ⟨n, fun a => (e.symm a).rep, e (SimpleClass.mk (𝟙_ C)), ?_, ⟨?_⟩⟩
  · exact
      { eq_zero := fun a b hab => h.eq_zero _ _ (e.symm.injective.ne hab)
        exists_smul := fun a => h.exists_smul _
        id_ne_zero := fun a => h.id_ne_zero _
        id_mem_span := fun X => by
          refine Submodule.span_mono ?_ (h.id_mem_span X)
          rintro f ⟨x, p, q, rfl⟩
          obtain ⟨a, rfl⟩ := e.symm.surjective x
          exact ⟨a, p, q, rfl⟩ }
  · exact eqToIso (congrArg SimpleClass.rep (e.symm_apply_apply _)) ≪≫ i

attribute [local instance] Mat_.linear Mat_.monoidal Mat_.monoidalPreadditive Mat_.monoidalLinear
  Mat_.braided Mat_.embeddingMonoidal_o

/-- An equivalence between the formal direct sums of pairs and the small model of graded spaces
carries the pairing to a ribbon Deligne product which is a ribbon fusion category. It has a fully
faithful braided functor back to the formal direct sums whose comparisons have every property
of the unit of the equivalence. -/
theorem exists_isRibbonDeligneProduct_of_equivalence {m n : ℕ} {s : Fin m → C} {t : Fin n → D}
    {i₀ : Fin m} {j₀ : Fin n} (hs : IsSplittingFamily k s) (ht : IsSplittingFamily k t)
    (ei : s i₀ ≅ 𝟙_ C) (ej : t j₀ ≅ 𝟙_ D)
    (e : @CategoryTheory.Equivalence (Mat_ (LinearTensor k C D))
      (GradedVect.SmallModel.{u} k (Fin m × Fin n)) _ GradedVect.SmallModel.category.{u, v, w})
    [e.inverse.Additive] [e.inverse.Linear k] :
    ∃ (Q : Type u) (_ : Category.{max v w} Q) (_ : Abelian Q) (_ : Linear k Q)
      (_ : MonoidalCategory Q)
      (_ : MonoidalPreadditive Q) (_ : MonoidalLinear k Q) (_ : RigidCategory Q)
      (_ : IsFusionCategory k Q) (_ : BraidedCategory Q) (_ : RibbonCategory Q)
      (G : C × D ⥤ Q) (_ : G.Monoidal) (T : Q ⥤ Mat_ (LinearTensor k C D)) (_ : T.Braided)
      (_ : T.Full) (_ : T.Faithful) (_ : T.Additive) (_ : T.Linear k),
      IsRibbonDeligneProduct k G ∧
        ∀ P : ∀ {A B : Mat_ (LinearTensor k C D)}, (A ≅ B) → Prop, (∀ Z, P (e.unitIso.app Z)) →
          (∀ X Y, P (Functor.Monoidal.μIso T X Y)) ∧ P (Functor.Monoidal.εIso T) := by
  classical
  let p : Fin m × Fin n → LinearTensor k C D := fun l => ⟨s l.1, t l.2⟩
  let Φ : GradedVect k (Fin m × Fin n) ⥤ Mat_ (LinearTensor k C D) := gradedLines p
  have : Φ.IsEquivalence := gradedLines_isEquivalence (LinearTensor.isSplittingFamily hs ht)
  let T := e.inverse
  let Q := Monoidal.Transported e
  let _ : Preadditive Q := GradedVect.SmallModel.preadditive.{u, v, w}
  let _ : Abelian Q := GradedVect.SmallModel.abelian.{u, v, w}
  let _ : Linear k Q := GradedVect.SmallModel.linear.{u, v, w}
  let G : Q ⥤ Mat_ (LinearTensor k C D) := (Monoidal.equivalenceTransported e).inverse
  let _ : G.Braided := (inferInstance : (Monoidal.equivalenceTransported e).inverse.Braided)
  have : G.IsEquivalence :=
    (inferInstance : (Monoidal.equivalenceTransported e).inverse.IsEquivalence)
  have : G.Additive := inferInstanceAs T.Additive
  have : G.Linear k := inferInstanceAs (T.Linear k)
  let _ : MonoidalPreadditive Q := monoidalPreadditive_of_faithful G
  have : MonoidalLinear k Q := MonoidalLinear.ofFaithful k G
  let F : Mat_ (LinearTensor k C D) ⥤ Q := (Monoidal.equivalenceTransported e).functor
  let _ : F.Braided := (inferInstance : (Monoidal.equivalenceTransported e).functor.Braided)
  have : F.IsEquivalence :=
    (inferInstance : (Monoidal.equivalenceTransported e).functor.IsEquivalence)
  have : F.Additive := @Equivalence.inverse_additive _ _ _ _ _ _
    (Monoidal.equivalenceTransported e).symm ‹G.Additive›
  have : F.Linear k := @Equivalence.inverseLinear _ _ _ _ _ _ _ _ _ _
    (Monoidal.equivalenceTransported e).symm ‹G.Linear k›
  -- the pairing functor
  let H : LinearTensor k C D ⥤ Q := Mat_.embedding _ ⋙ F
  let K : C × D ⥤ Q := LinearTensor.pairProd k C D ⋙ H
  let _ : H.Monoidal := inferInstanceAs (Mat_.embedding _ ⋙ F).Monoidal
  let _ : K.Monoidal := inferInstanceAs (LinearTensor.pairProd k C D ⋙ H).Monoidal
  have : H.Additive := inferInstanceAs (Mat_.embedding _ ⋙ F).Additive
  have hHlin : ∀ {X Y : LinearTensor k C D} (f : X ⟶ Y) (c : k), H.map (c • f) = c • H.map f :=
    fun f c => by
      show F.map ((Mat_.embedding _).map (c • f)) = _
      rw [show (Mat_.embedding _).map (c • f) = c • (Mat_.embedding _).map f from rfl, F.map_smul]
      rfl
  -- the members split the product
  have hu : IsSplittingFamily k fun l : Fin m × Fin n => K.obj (s l.1, t l.2) :=
    (GradedVect.isSplittingFamily_single.map_of_isEquivalence Φ).map_of_isEquivalence F
  -- duals
  have hdual : ∀ l : Fin m × Fin n, ∃ y, Nonempty (ExactPairing (K.obj (s l.1, t l.2)) y) :=
    fun l =>
      let _ : ExactPairing (s l.1, t l.2) (((s l.1)ᘁ : C), ((t l.2)ᘁ : D)) :=
        prodExactPairing _ _ _ _
      ⟨_, ⟨mapExactPairing K (s l.1, t l.2) (((s l.1)ᘁ : C), ((t l.2)ᘁ : D))⟩⟩
  have : HasFiniteBiproducts Q := Abelian.hasFiniteBiproducts
  obtain ⟨rr⟩ := hu.nonempty_rightRigidCategory hdual
  let _ : RigidCategory Q :=
    @BraidedCategory.rigidCategoryOfRightRigidCategory Q _ _ _ rr
  have hs' : IsSemisimpleCategory Q :=
    { isSemisimpleObject := fun X => by
        obtain ⟨r, idx, b, ⟨hb⟩, hpt⟩ := hu.exists_fin_bicone X
        exact ⟨r, _, fun a => hu.simple (idx a), b, ⟨hb⟩, ⟨eqToIso hpt.symm⟩⟩ }
  have : IsFusionCategory k Q :=
    { isSemisimpleObject := hs'.isSemisimpleObject
      finiteDimensional_hom := fun X Y => by
        obtain ⟨r, idx, pX, qX, hXtot⟩ := hu.exists_sum_eq_id X
        have := fun l => hu.finite_hom l Y
        refine Module.Finite.of_injective
          (LinearMap.pi fun a => Linear.leftComp k Y (qX a) :
            (X ⟶ Y) →ₗ[k] (∀ a : Fin r, K.obj (s (idx a).1, t (idx a).2) ⟶ Y)) fun f f' hff => ?_
        rw [← Category.id_comp f, ← Category.id_comp f', ← hXtot, Preadditive.sum_comp,
          Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Category.assoc, Category.assoc]
        exact congrArg (pX a ≫ ·) (congrFun hff a)
      finite_simpleClass := by
        refine Finite.of_surjective
          (fun l => have := hu.simple l; SimpleClass.mk (K.obj (s l.1, t l.2))) fun c => ?_
        obtain ⟨X, hX, rfl⟩ := SimpleClass.mk_surjective c
        obtain ⟨l, ⟨i⟩⟩ := hu.exists_iso_of_simple X
        have := hu.simple l
        exact ⟨l, SimpleClass.mk_eq_mk_iff.2 ⟨i.symm⟩⟩
      finrank_end_unit := by
        let i : 𝟙_ Q ≅ K.obj (s i₀, t j₀) :=
          Functor.Monoidal.εIso K ≪≫ K.mapIso (Iso.prod ei.symm ej.symm)
        rw [HomFinrank.finrank_hom_congr i i]
        exact hu.finrank_end_eq_one (i₀, j₀) }
  -- the twist
  let θ : ∀ X : LinearTensor k C D, X ⟶ X := fun X =>
    LinearTensor.homMk (RibbonCategory.twist X.fst).hom (RibbonCategory.twist X.snd).hom
  have : ∀ X, IsIso (θ X) := fun X => (LinearTensor.isoMk (RibbonCategory.twist X.fst)
    (RibbonCategory.twist X.snd)).isIso_hom
  have hθnat : ∀ {X Y : LinearTensor k C D} (f : X ⟶ Y), f ≫ θ Y = θ X ≫ f := fun {X Y} f => by
    induction f using LinearTensor.hom_induction with
    | zero => rw [zero_comp, comp_zero]
    | homMk a b => simp [θ, RibbonCategory.twist_naturality]
    | add x y hx hy => rw [Preadditive.add_comp, Preadditive.comp_add, hx, hy]
  have hθbal : ∀ X Y : LinearTensor k C D,
      θ (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ X ⊗ₘ θ Y) := fun X Y => by
    simp only [θ, LinearTensor.braiding_hom_eq, LinearTensor.homMk_tensorHom,
      LinearTensor.homMk_comp_homMk]
    exact congrArg₂ LinearTensor.homMk (RibbonCategory.twist_tensor ..)
      (RibbonCategory.twist_tensor ..)
  let τ : ∀ N : Mat_ (LinearTensor k C D), N ⟶ N := fun N => Mat_.diagonal fun i => θ (N.X i)
  have : ∀ N, IsIso (τ N) := fun N =>
    (Mat_.diagonalIso fun i => asIso (θ (N.X i))).isIso_hom
  have hτnat : ∀ {M N : Mat_ (LinearTensor k C D)} (f : M ⟶ N), f ≫ τ N = τ M ≫ f :=
    fun f => Mat_.diagonal_naturality θ hθnat f
  have hτbal : ∀ M N : Mat_ (LinearTensor k C D),
      τ (M ⊗ N) = (β_ M N).hom ≫ (β_ N M).hom ≫ (τ M ⊗ₘ τ N) :=
    fun M N => Mat_.diagonal_balanced θ hθbal M N
  let tw : ∀ X : Q, X ≅ X := fun X => G.preimageIso (asIso (τ (G.obj X)))
  have hG : ∀ X, G.map (tw X).hom = τ (G.obj X) := fun X => G.map_preimage _
  have htwnat : ∀ {X Y : Q} (f : X ⟶ Y), f ≫ (tw Y).hom = (tw X).hom ≫ f := fun f =>
    G.map_injective (by rw [G.map_comp, G.map_comp, hG, hG, hτnat])
  have htwbal : ∀ X Y : Q, (tw (X ⊗ Y)).hom =
      (β_ X Y).hom ≫ (β_ Y X).hom ≫ ((tw X).hom ⊗ₘ (tw Y).hom) := fun X Y => by
    apply G.map_injective
    rw [hG, ← cancel_epi (μ G X Y), hτnat, hτbal, G.map_comp, G.map_comp]
    simp [Functor.map_braiding, Functor.Monoidal.map_tensor, hG]
  have hKtw : ∀ X : C × D, (tw (K.obj X)).hom =
      K.map (Prod.mkHom (RibbonCategory.twist X.1).hom (RibbonCategory.twist X.2).hom) :=
    fun X => by
    apply G.map_injective
    let w := (Monoidal.equivalenceTransported e).unitIso.app ((Mat_.embedding _).obj ⟨X.1, X.2⟩)
    rw [hG]
    refine (cancel_epi w.hom).1 ((hτnat w.hom).trans (Eq.trans ?_
      ((Monoidal.equivalenceTransported e).unitIso.hom.naturality _)))
    refine congrArg (· ≫ w.hom) (Mat_.hom_ext _ _ fun a b => ?_)
    exact Mat_.diagonal_self _ a
  have hKdual : ∀ l : Fin m × Fin n, (tw ((K.obj (s l.1, t l.2))ᘁ : Q)).hom =
      (tw (K.obj (s l.1, t l.2))).homᘁ := fun l => by
    let _ : ExactPairing (s l.1, t l.2) (((s l.1)ᘁ : C), ((t l.2)ᘁ : D)) :=
      prodExactPairing _ _ _ _
    refine twist_rightDual_of_pairing (fun X => (tw X).hom) htwnat
      (mapExactPairing K (s l.1, t l.2) (((s l.1)ᘁ : C), ((t l.2)ᘁ : D))) ?_
    show (tw _).hom ▷ _ ≫ μ K _ _ ≫ K.map _ ≫ η K = _ ◁ (tw _).hom ≫ μ K _ _ ≫ K.map _ ≫ η K
    rw [hKtw, hKtw, μ_natural_left_assoc, μ_natural_right_assoc]
    rw [← K.map_comp_assoc, ← K.map_comp_assoc]
    congr 3
    refine Prod.ext ?_ ?_
    · show _ ▷ s l.1 ≫ ε_ (s l.1) _ = _ ◁ _ ≫ ε_ (s l.1) _
      exact (congrArg (fun z => z ▷ s l.1 ≫ ε_ (s l.1) _)
        (RibbonCategory.twist_rightDual _)).trans (rightAdjointMate_comp_evaluation _)
    · show _ ▷ t l.2 ≫ ε_ (t l.2) _ = _ ◁ _ ≫ ε_ (t l.2) _
      exact (congrArg (fun z => z ▷ t l.2 ≫ ε_ (t l.2) _)
        (RibbonCategory.twist_rightDual _)).trans (rightAdjointMate_comp_evaluation _)
  obtain ⟨R, hR⟩ := hu.exists_ribbonCategory tw htwnat htwbal hKdual
  -- bilinearity
  have hpairl : ∀ (X : C) {Y Y' : D} (g g' : Y ⟶ Y') (c : k),
      K.map (Prod.mkHom (𝟙 X) (c • g + g') : (X, Y) ⟶ (X, Y')) =
        c • K.map (Prod.mkHom (𝟙 X) g : (X, Y) ⟶ (X, Y')) +
          K.map (Prod.mkHom (𝟙 X) g' : (X, Y) ⟶ (X, Y')) := fun X Y Y' g g' c => by
    refine (congrArg H.map ?_).trans (H.map_add.trans (congrArg (· + _) (hHlin _ c)))
    exact (TensorProduct.tmul_add _ _ _).trans
      (congrArg (· + _) (TensorProduct.tmul_smul c (𝟙 X) g))
  have hpairr : ∀ (Y : D) {X X' : C} (f f' : X ⟶ X') (c : k),
      K.map (Prod.mkHom (c • f + f') (𝟙 Y) : (X, Y) ⟶ (X', Y)) =
        c • K.map (Prod.mkHom f (𝟙 Y) : (X, Y) ⟶ (X', Y)) +
          K.map (Prod.mkHom f' (𝟙 Y) : (X, Y) ⟶ (X', Y)) := fun Y X X' f f' c => by
    refine (congrArg H.map ?_).trans (H.map_add.trans (congrArg (· + _) (hHlin _ c)))
    exact (TensorProduct.add_tmul _ _ _).trans
      (congrArg (· + _) (TensorProduct.smul_tmul' c _ _).symm)
  have hlin : IsRightExactBilinear k (Functor.curry.obj K) := by
    refine ⟨fun X => ?_, fun Y => ?_⟩
    · have hadd : ((Functor.curry.obj K).obj X).Additive := ⟨fun {Y Y' g g'} => by
        simpa using hpairl X g g' 1⟩
      have hsmul : ((Functor.curry.obj K).obj X).Linear k := ⟨fun {Y Y'} g c => by
        have h := hpairl X g 0 c
        rw [add_zero] at h
        refine h.trans (add_eq_left.2 ?_)
        exact ((Functor.curry.obj K).obj X).map_zero Y Y'⟩
      exact ⟨hadd, hsmul, preservesFiniteColimits_of_isSemisimpleCategory _⟩
    · have hadd : ((Functor.curry.obj K).flip.obj Y).Additive := ⟨fun {X X' f f'} => by
        simpa using hpairr Y f f' 1⟩
      have hsmul : ((Functor.curry.obj K).flip.obj Y).Linear k := ⟨fun {X X'} f c => by
        have h := hpairr Y f 0 c
        rw [add_zero] at h
        refine h.trans (add_eq_left.2 ?_)
        exact ((Functor.curry.obj K).flip.obj Y).map_zero X X'⟩
      exact ⟨hadd, hsmul, preservesFiniteColimits_of_isSemisimpleCategory _⟩
  refine ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, R, K, inferInstance, G,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ?_, fun P hP => ⟨fun X Y => hP _, hP _⟩⟩
  refine
    { isDeligneProduct := isDeligneProduct_of_isSplittingFamily _ hlin hs ht hu
      map_braiding := fun X Y => ?_
      map_twist := fun X => ?_
      isTensorCategory_left := IsFusionCategory.isTensorCategory k C
      isTensorCategory_right := IsFusionCategory.isTensorCategory k D
      isTensorCategory_target := IsFusionCategory.isTensorCategory k Q }
  · have hHb : ∀ A B : LinearTensor k C D,
        μ H A B ≫ H.map (β_ A B).hom = (β_ (H.obj A) (H.obj B)).hom ≫ μ H B A := fun A B => by
      show (μ F _ _ ≫ F.map (Mat_.embeddingTensorIso_o A B).hom) ≫
        F.map ((Mat_.embedding _).map (β_ A B).hom) =
          _ ≫ μ F _ _ ≫ F.map (Mat_.embeddingTensorIso_o B A).hom
      rw [Category.assoc, ← F.map_comp, Mat_.embedding_braiding, F.map_comp]
      exact Functor.LaxBraided.braided_assoc _ _ _
    show (μ H ⟨X.1, X.2⟩ ⟨Y.1, Y.2⟩ ≫ H.map (𝟙 _)) ≫
        H.map (β_ (LinearTensor.mk X.1 X.2 : LinearTensor k C D) ⟨Y.1, Y.2⟩).hom =
      (β_ (K.obj X) (K.obj Y)).hom ≫ μ H _ _ ≫ H.map (𝟙 _)
    simp only [CategoryTheory.Functor.map_id, Category.comp_id]
    exact hHb _ _
  · rw [hR]
    exact (hKtw X).symm

/-- Two ribbon fusion categories over an algebraically closed field have a ribbon Deligne product
with objects in any universe and morphisms in any universe at least that of the field, which is a
ribbon fusion category. -/
theorem exists_isRibbonDeligneProduct :
    ∃ (Q : Type u) (_ : Category.{max v w} Q) (_ : Abelian Q) (_ : Linear k Q)
      (_ : MonoidalCategory Q)
      (_ : MonoidalPreadditive Q) (_ : MonoidalLinear k Q) (_ : RigidCategory Q)
      (_ : IsFusionCategory k Q) (_ : BraidedCategory Q) (_ : RibbonCategory Q)
      (G : C × D ⥤ Q) (_ : G.Monoidal), IsRibbonDeligneProduct k G := by
  obtain ⟨m, s, i₀, hs, ⟨ei⟩⟩ := IsFusionCategory.exists_fin_splittingFamily k C
  obtain ⟨n, t, j₀, ht, ⟨ej⟩⟩ := IsFusionCategory.exists_fin_splittingFamily k D
  let Φ : GradedVect k (Fin m × Fin n) ⥤ Mat_ (LinearTensor k C D) :=
    gradedLines fun l : Fin m × Fin n => ⟨s l.1, t l.2⟩
  have : Φ.IsEquivalence := gradedLines_isEquivalence (LinearTensor.isSplittingFamily hs ht)
  let T := GradedVect.SmallModel.toGradedVect.{u, w, v} k (Fin m × Fin n) ⋙ Φ
  have : T.IsEquivalence := inferInstanceAs
    (GradedVect.SmallModel.toGradedVect.{u, w, v} k (Fin m × Fin n) ⋙ Φ).IsEquivalence
  have : T.asEquivalence.symm.inverse.Additive := inferInstanceAs T.Additive
  have : T.asEquivalence.symm.inverse.Linear k := inferInstanceAs (T.Linear k)
  obtain ⟨Q, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, G, iG, -, -, -, -, -, -, hG, -⟩ :=
    exists_isRibbonDeligneProduct_of_equivalence.{u, v, w} hs ht ei ej T.asEquivalence.symm
  exact ⟨Q, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, G, iG, hG⟩

end Canon

end
