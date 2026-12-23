/-
Non-degeneracy of the pairing of the coend and factorizability, proved with the limits and colimits
that the forgetful functor of the centre creates.
-/
import Canon.Lemmas.SharedLemmas.Switch.Factorizable.FactorizationFunctor
import Canon.Lemmas.TensorCat.DeligneFlip
import Canon.Lemmas.TensorCat.RadfordFourth.TensorCategory
import Canon.Lemmas.TensorCat.Shimizu.CentrePairing
import Canon.Lemmas.TensorCat.Shimizu.DeligneCoend
import Canon.Lemmas.TensorCat.Shimizu.DualTranslation
import Canon.Lemmas.TensorCat.Shimizu.PairFullness
import Canon.Lemmas.TensorCat.Shimizu.TransparentTrivial
import Canon.TensorCat.CoendHopfPairing
import Canon.TensorCat.FiniteTensorCategory

/-!
# Non-degeneracy of the pairing of the coend

Let `C` be a braided finite tensor category over an algebraically closed field, `F` the coend
with pairing `ω`, and `G : C ⊠ C^rev ⥤ Z(C)` the canonical functor. The lemmas are those of
`Canon.Lemmas.TensorCat.Shimizu.Nondegenerate`.

* `SharedLemmas.Factorizable.isIso_of_mono_rightDual`: a monomorphism from an object to its dual is
  invertible.
* `SharedLemmas.Factorizable.isNondegeneratePairing_of_hasTrivialMugerCenter`.
* `SharedLemmas.Factorizable.isEquivalence_of_isNondegeneratePairing`.
* `TensorCat.isNondegeneratePairing_iff_isFactorizable_switched`: the pairing is non-degenerate
  exactly when the category is factorizable.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe v u

namespace SharedLemmas.Factorizable

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The transpose of a pairing gives the pairing back through the evaluation. -/
theorem pairingTranspose_whiskerRight_comp_evaluation {F : C} [HasRightDual F]
    (ω : F ⊗ F ⟶ 𝟙_ C) : pairingTranspose ω ▷ F ≫ ε_ F (Fᘁ : C) = ω := by
  have h : pairingTranspose ω = tensorRightHomEquiv F F (Fᘁ : C) (𝟙_ C) ω ≫ (λ_ _).hom := by
    simp [pairingTranspose, tensorRightHomEquiv]
  calc pairingTranspose ω ▷ F ≫ ε_ F (Fᘁ : C)
      = (tensorRightHomEquiv F F (Fᘁ : C) (𝟙_ C)).symm
          (pairingTranspose ω ≫ (λ_ _).inv) := by
        simp [tensorRightHomEquiv]
        monoidal
    _ = ω := by rw [h, Category.assoc, Iso.hom_inv_id, Category.comp_id, Equiv.symm_apply_apply]

/-- A non-degenerate pairing gives a weakly factorizable one. -/
theorem isWeaklyFactorizablePairing_of_isNondegeneratePairing {F : C} [HasRightDual F]
    {ω : F ⊗ F ⟶ 𝟙_ C} (hω : IsNondegeneratePairing ω) : IsWeaklyFactorizablePairing ω := by
  have : IsIso (pairingTranspose ω) := hω
  let e : (𝟙_ C ⟶ F) ≃ (F ⟶ 𝟙_ C) :=
    (((asIso (pairingTranspose ω)).homToEquiv).trans
      (λ_ (Fᘁ : C)).symm.homToEquiv).trans
      ((tensorRightHomEquiv (𝟙_ C) F (Fᘁ : C) (𝟙_ C)).symm.trans (λ_ F).homFromEquiv)
  have he : ∀ f : 𝟙_ C ⟶ F, e f = (λ_ F).inv ≫ f ▷ F ≫ ω := fun f => by
    conv_rhs => rw [← pairingTranspose_whiskerRight_comp_evaluation ω]
    simp [e, tensorRightHomEquiv]
    monoidal
  rw [IsWeaklyFactorizablePairing, ← funext he]
  exact e.bijective

/-- Transposing a pairing composed with a morphism in its first variable. -/
theorem comp_pairingTranspose {F V : C} [HasRightDual F] (ω : F ⊗ F ⟶ 𝟙_ C) (a : V ⟶ F)
    {Ω : V ⊗ F ⟶ 𝟙_ C} (hΩ : Ω = a ▷ F ≫ ω) :
    (ρ_ V).inv ≫ V ◁ η_ F (Fᘁ : C) ≫ (α_ V F (Fᘁ : C)).inv ≫ Ω ▷ (Fᘁ : C) ≫
        (λ_ (Fᘁ : C)).hom =
      a ≫ pairingTranspose ω := by
  rw [hΩ, pairingTranspose, comp_whiskerRight, Category.assoc,
    ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    rightUnitor_inv_naturality_assoc]

open DrinfeldCenter in
/-- A morphism of the centre over a pairing has a transpose into the dual in the centre. -/
theorem exists_centre_transpose [RigidCategory C] {L V : DrinfeldCenter C}
    (e : (forget C).obj V ≅ (forget C).obj L)
    (ω : (forget C).obj L ⊗ (forget C).obj L ⟶ 𝟙_ C) (Ω : V ⊗ L ⟶ 𝟙_ (DrinfeldCenter C))
    (hΩ : (forget C).map Ω = e.hom ▷ (forget C).obj L ≫ ω) :
    ∃ α : V ⟶ (Lᘁ : DrinfeldCenter C), (forget C).map α = e.hom ≫ pairingTranspose ω := by
  refine ⟨(ρ_ _).inv ≫ _ ◁ η_ L (Lᘁ) ≫ (α_ _ _ _).inv ≫ Ω ▷ _ ≫ (λ_ _).hom, ?_⟩
  simp only [Functor.map_comp, forget_map_rightUnitor_inv, forget_map_whiskerLeft,
    forget_map_associator_inv, forget_map_whiskerRight, forget_map_leftUnitor_hom]
  exact comp_pairingTranspose ω e.hom hΩ

end General

variable {k : Type v} [Field k] [IsAlgClosed k]
variable {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [IsFiniteAbelian k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C]

include k in
omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A monomorphism from an object to its right dual is an isomorphism: on morphisms out of a
projective object it is bijective, as its dual is an epimorphism onto the same object. -/
theorem isIso_of_mono_rightDual {F : C} (f : F ⟶ (Fᘁ : C)) [Mono f] : IsIso f := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := C)
  let c : ((Fᘁ : C)ᘁ : C) ≅ F :=
    rightDualIso HasRightDual.exact (BraidedCategory.exactPairing_swap F (Fᘁ : C))
  have := epi_rightAdjointMate_of_mono f
  let g : F ⟶ (Fᘁ : C) := c.inv ≫ fᘁ
  let P := Projective.over (cokernel f)
  obtain ⟨b, hb⟩ : ∃ b : P ⟶ F, b ≫ f =
      Projective.factorThru (Projective.π (cokernel f)) (cokernel.π f) := by
    have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom (k := k)
    have : Module.Finite k (P ⟶ F) := hfin _ _
    have : Module.Finite k (P ⟶ (Fᘁ : C)) := hfin _ _
    have hinj : Function.Injective (Linear.rightComp k P f) :=
      fun x y hxy => (cancel_mono f).1 hxy
    have hsurj : Function.Surjective (Linear.rightComp k P g) :=
      fun x => ⟨Projective.factorThru x g, Projective.factorThru_comp x g⟩
    have hdim : Module.finrank k (P ⟶ F) = Module.finrank k (P ⟶ (Fᘁ : C)) :=
      le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj)
        (LinearMap.finrank_le_finrank_of_surjective hsurj)
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj _
  have h0 : Projective.π (cokernel f) = 0 := by
    rw [← Projective.factorThru_comp (Projective.π (cokernel f)) (cokernel.π f), ← hb,
      Category.assoc, cokernel.condition, comp_zero]
  have hid : 𝟙 (cokernel f) = 0 := by
    rw [← cancel_epi (Projective.π (cokernel f)), Category.comp_id, comp_zero, h0]
  have : Epi f := Abelian.epi_of_cokernel_π_eq_zero _ (by
    rw [← Category.comp_id (cokernel.π f), hid, comp_zero])
  exact isIso_of_mono_of_epi f

variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]
variable {T : C ⥤ C ⥤ P} {G : P ⥤ DrinfeldCenter C}
variable [Simple (𝟙_ C)]

omit [IsAlgClosed k] in
open DrinfeldCenter in
/-- The coend on the Deligne square lies under the coend of `C`, and the pairing underlies a
morphism of the centre that no nonzero morphism into the coend on the square kills. -/
theorem exists_pairing_data (hG : IsFactorizationFunctor k T G) {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (h : IsDualCoend (𝟭 C) F i) {ω : F ⊗ F ⟶ 𝟙_ C}
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y) :
    ∃ (A : P) (e : (forget C).obj (G.obj A) ≅ F)
      (Ω : G.obj A ⊗ h.centre ⟶ 𝟙_ (DrinfeldCenter C)),
      (forget C).map Ω = e.hom ▷ F ≫ ω ∧
        ∀ (N : P) (ι : N ⟶ A), ((forget C).map (G.map ι) ≫ e.hom) ▷ F ≫ ω = 0 → ι = 0 := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  obtain ⟨φ⟩ := hG.nonempty_iso
  obtain ⟨-, -, hfc⟩ := exists_abelian_and_exact_forget C
  have := hG.additive
  have := hG.linear
  have := hG.preservesFiniteColimits
  have : (forget C).Additive := ⟨fun {X Y} {f g} => rfl⟩
  have : (forget C).Linear k := ⟨fun {X Y} f r => rfl⟩
  have := comp_preservesFiniteColimits G (forget C)
  let ζ : ∀ X Y : C, (forget C).obj (G.obj ((T.obj X).obj Y)) ≅ X ⊗ Y := fun X Y =>
    (forget C).mapIso ((φ.app X).app Y)
  have hζl : ∀ {X X' : C} (f : X ⟶ X') (Y : C),
      (forget C).map (G.map ((T.map f).app Y)) ≫ (ζ X' Y).hom = (ζ X Y).hom ≫ f ▷ Y := by
    intro X X' f Y
    have h1 : G.map ((T.map f).app Y) ≫ (φ.hom.app X').app Y =
        (φ.hom.app X).app Y ≫ ((factorizationBifunctor C).map f).app Y :=
      congrArg (fun t => t.app Y) (φ.hom.naturality f)
    have h' := congrArg (forget C).map h1
    simp only [Functor.map_comp] at h'
    exact h'
  have hζr : ∀ (X : C) {Y Y' : C} (g : Y ⟶ Y'),
      (forget C).map (G.map ((T.obj X).map g)) ≫ (ζ X Y').hom = (ζ X Y).hom ≫ X ◁ g := by
    intro X Y Y' g
    have h1 : G.map ((T.obj X).map g) ≫ (φ.hom.app X).app Y' =
        (φ.hom.app X).app Y ≫ ((factorizationBifunctor C).obj X).map g :=
      (φ.hom.app X).naturality g
    have h' := congrArg (forget C).map h1
    simp only [Functor.map_comp] at h'
    exact h'
  let ψ : T.flip ⋙ (Functor.whiskeringRight C P C).obj (G ⋙ forget C) ≅ curriedTensor C :=
    NatIso.ofComponents
      (fun X => NatIso.ofComponents (fun Y => ζ Y X ≪≫ β_ Y X) (fun {Y Y'} g => by
        change (forget C).map (G.map ((T.map g).app X)) ≫ (ζ Y' X).hom ≫ (β_ Y' X).hom =
          ((ζ Y X).hom ≫ (β_ Y X).hom) ≫ X ◁ g
        rw [reassoc_of% hζl, Category.assoc, BraidedCategory.braiding_naturality_left]))
      (fun {X X'} f => by
        ext Y
        change (forget C).map (G.map ((T.obj Y).map f)) ≫ (ζ Y X').hom ≫ (β_ Y X').hom =
          ((ζ Y X).hom ≫ (β_ Y X).hom) ≫ f ▷ Y
        rw [reassoc_of% hζr, Category.assoc, BraidedCategory.braiding_naturality_right])
  obtain ⟨A, ev, j, hbij, hjev, -, hA⟩ := exists_coend_on_deligneSquare
    hG.isDeligneTensorProduct.flip ⟨inferInstance, inferInstance, inferInstance⟩ ψ
  let i' : ∀ X : C, X ⊗ (ᘁX : C) ⟶ (forget C).obj (G.obj A) := fun X =>
    (ψ.inv.app X).app (ᘁX : C) ≫ (G ⋙ forget C).map (j X)
  obtain ⟨θ, hθ, -⟩ := hA.2 i h.1
  obtain ⟨θ', hθ', -⟩ := h.2 i' hA.1
  let e : (forget C).obj (G.obj A) ≅ F :=
    ⟨θ, θ', (hA.2 i' hA.1).unique (fun X => by rw [← Category.assoc, hθ, hθ'])
      (fun X => Category.comp_id _),
    (h.2 i h.1).unique (fun X => by rw [← Category.assoc, hθ', hθ])
      (fun X => Category.comp_id _)⟩
  let q : ∀ X : C, (ofReverseBraided C).obj X ⊗ (ofBraided C).obj (ᘁX : C) ⟶ G.obj A := fun X =>
    (β_ ((ofBraided C).obj (ᘁX : C)) ((ofReverseBraided C).obj X)).inv ≫
      (φ.inv.app (ᘁX : C)).app X ≫ G.map (j X)
  have hq : ∀ X : C, (forget C).map (q X) = i' X := fun X => by
    have h1 : i' X = ((β_ (ᘁX : C) X).inv ≫ (ζ (ᘁX : C) X).inv) ≫
        (forget C).map (G.map (j X)) := rfl
    rw [h1, Category.assoc]
    refine ((forget C).map_comp _ _).trans ?_
    refine (congrArg (fun t => _ ≫ t) ((forget C).map_comp _ _)).trans ?_
    rw [forget_map_braiding_inv]
    rfl
  obtain ⟨Ω, hΩ⟩ := h.exists_pairing_centre (G.obj A) e q
    (fun X => by rw [hq]; exact hθ X) ω hω
  refine ⟨A, e, Ω, hΩ, fun N ι hι => (hbij N).1 ?_⟩
  obtain ⟨cu, hcu, -⟩ := h.2 (fun X : C => ε_ (ᘁX : C) X) fun A B f =>
    (leftAdjointMate_comp_evaluation f).symm
  have hev : e.hom ≫ cu = ev := (hA.2 (fun X : C => ε_ (ᘁX : C) X) fun A B f =>
    (leftAdjointMate_comp_evaluation f).symm).unique
      (fun X => by rw [← Category.assoc]; exact (congrArg (· ≫ cu) (hθ X)).trans (hcu X))
      (fun X => by rw [Category.assoc]; exact hjev X)
  -- the pairing with the component at a unit object is the counit
  obtain ⟨O, ⟨eO⟩⟩ : ∃ O : C, Nonempty (O ≅ 𝟙_ C) := ⟨_, ⟨Iso.refl _⟩⟩
  have : Simple O := Simple.of_iso eO
  have hO : ∀ Z : C, (β_ Z O).hom ≫ (β_ O Z).hom = 𝟙 _ := fun Z => by
    have h1 : (β_ O Z).hom ≫ (β_ Z O).hom = 𝟙 _ :=
      (centralize_unit_left Z).of_iso_left eO.symm
    rw [← cancel_epi (β_ O Z).hom, reassoc_of% h1, Category.comp_id]
  have : Epi (ε_ (ᘁO : C) O) := by
    refine epi_of_nonzero_to_simple fun h0 => id_nonzero O ?_
    have h1 := ExactPairing.coevaluation_evaluation (ᘁO : C) O
    rw [h0, MonoidalPreadditive.zero_whiskerRight, comp_zero, comp_zero] at h1
    have h2 := congrArg (fun t => (ρ_ O).inv ≫ t ≫ (λ_ O).hom) h1
    simpa using h2.symm
  have hu : F ◁ i O ≫ ω = cu ▷ (O ⊗ (ᘁO : C)) ≫ (λ_ _).hom ≫ ε_ (ᘁO : C) O := by
    refine h.whiskerRight_ext fun X => ?_
    rw [← tensorHom_def_assoc, hω, ← comp_whiskerRight_assoc, hcu]
    simp only [coendPairingTangle, hO, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, Category.id_comp,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, Iso.hom_inv_id_assoc]
    rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality]
  let x : (forget C).obj (G.obj N) ⟶ 𝟙_ C := (forget C).map (G.map ι) ≫ ev
  have h0 : x ▷ (O ⊗ (ᘁO : C)) ≫ 𝟙_ C ◁ ε_ (ᘁO : C) O ≫ (λ_ (𝟙_ C)).hom = 0 := by
    have h1 : ((forget C).map (G.map ι) ≫ e.hom) ▷ (O ⊗ (ᘁO : C)) ≫ F ◁ i O ≫ ω = 0 := by
      rw [← whisker_exchange_assoc, hι, comp_zero]
    rw [hu, ← comp_whiskerRight_assoc, Category.assoc, hev] at h1
    rwa [leftUnitor_naturality]
  have h2 : x ▷ 𝟙_ C = 0 := by
    have := (tensorLeftAdjunction (ᘁ((forget C).obj (G.obj N)) : C)
      ((forget C).obj (G.obj N))).isLeftAdjoint
    have : Epi ((forget C).obj (G.obj N) ◁ ε_ (ᘁO : C) O) := (tensorLeft _).map_epi _
    rw [← cancel_epi ((forget C).obj (G.obj N) ◁ ε_ (ᘁO : C) O), whisker_exchange, comp_zero,
      ← cancel_mono (λ_ (𝟙_ C)).hom, zero_comp, Category.assoc, h0]
  change x = (forget C).map (G.map 0) ≫ ev
  rw [G.map_zero, (forget C).map_zero, zero_comp]
  exact (whiskerRight_iff _ _).1 (h2.trans MonoidalPreadditive.zero_whiskerRight.symm)

/-- The functor to the centre is full when the Müger centre is trivial. -/
theorem full_of_hasTrivialMugerCenter (hG : IsFactorizationFunctor k T G)
    (hC : HasTrivialMugerCenter C) : G.Full := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  refine (full_of_pairs hG) fun X Y X' Y' f => ?_
  obtain ⟨n, a, b, hf, -⟩ := exists_sum_tensorHom_ofBraided_ofReverseBraided hC f
  have h : (∑ t, a t ⊗ₘ b t) ∈ Submodule.span k
      {u : X ⊗ Y ⟶ X' ⊗ Y' | ∃ (a : X ⟶ X') (b : Y ⟶ Y'), u = a ⊗ₘ b} :=
    Submodule.sum_mem _ fun t _ => Submodule.subset_span ⟨a t, b t, rfl⟩
  rw [← hf] at h
  exact h

/-- When `G` is full, the subquotients of its values are values, and if these are all objects of
the centre then `G` is an equivalence. -/
theorem essImage_and_isEquivalence_of_full (hG : IsFactorizationFunctor k T G) [G.Full] :
    (∀ V : DrinfeldCenter C, IsImageSubquotient G V → G.essImage V) ∧
      ((∀ V : DrinfeldCenter C, IsImageSubquotient G V) → G.IsEquivalence) := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  obtain ⟨b, hb⟩ := hG.isDeligneTensorProduct.abelian
  subst hb
  obtain ⟨hlim, hfaith⟩ := (exact_and_faithful hG)
  have := hG.preservesFiniteColimits
  obtain ⟨⟨az, haz⟩, hfl, hfc⟩ := exists_abelian_and_exact_forget C
  let : Abelian (DrinfeldCenter C) := az
  have : @MonoidalPreadditive (DrinfeldCenter C) _ az.toPreadditive _ := haz ▸ inferInstance
  -- the unit of the centre is simple
  have hsimple : @Simple _ _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ DrinfeldCenter.instPreadditive)
      (𝟙_ (DrinfeldCenter C)) := ⟨fun {Y} f _ => by
    have : Mono ((DrinfeldCenter.forget C).map f) := inferInstance
    refine ⟨fun hf h0 => ?_, fun hf => ?_⟩
    · have h1 : 𝟙 (𝟙_ (DrinfeldCenter C)) = 0 := by
        rw [← IsIso.inv_hom_id f]
        exact (congrArg (inv f ≫ ·) h0).trans comp_zero
      refine id_nonzero (𝟙_ C) ?_
      exact ((DrinfeldCenter.forget C).map_id _).symm.trans
        ((congrArg (DrinfeldCenter.forget C).map h1).trans
          (Functor.map_zero (DrinfeldCenter.forget C) _ _))
    · have : Simple ((DrinfeldCenter.forget C).obj (𝟙_ (DrinfeldCenter C))) :=
        inferInstanceAs (Simple (𝟙_ C))
      have : IsIso ((DrinfeldCenter.forget C).map f) := isIso_of_mono_of_nonzero fun h0 =>
        hf ((DrinfeldCenter.forget C).map_injective
          (h0.trans (Functor.map_zero (DrinfeldCenter.forget C) _ _).symm))
      exact isIso_of_reflects_iso f (DrinfeldCenter.forget C)⟩
  have : @Simple _ _ (@Preadditive.preadditiveHasZeroMorphisms _ _ az.toPreadditive)
      (𝟙_ (DrinfeldCenter C)) := haz.symm ▸ hsimple
  -- a projective Artinian object with an epimorphism onto the unit
  obtain ⟨F, i, hF⟩ : ∃ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F), IsDualCoend (𝟭 C) F i := by
    obtain ⟨M, hM, -, -, ⟨ψ⟩⟩ := hG.isDeligneTensorProduct.exists_multiplication ⟨inferInstance⟩
    obtain ⟨A, ev, j, -, -, -, hA⟩ :=
      exists_coend_on_deligneSquare hG.isDeligneTensorProduct hM ψ
    exact ⟨_, _, hA⟩
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := C)
  let Y : DrinfeldCenter C := (DrinfeldCenter.ofBraided C).obj (Projective.over (𝟙_ C))
  have : Projective ((DrinfeldCenter.forget C).obj Y) := Projective.projective_over _
  have := hF.projective_centre_tensor Y
  have : ∀ X : C, IsArtinianObject X := fun X =>
    ((hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).1
      (IsLocallyFinite.hasFiniteLength (k := k) X)).1
  have : ∀ X : DrinfeldCenter C, IsArtinianObject X := fun X =>
    isArtinianObject_of_map (DrinfeldCenter.forget C) X
  obtain ⟨p, hp⟩ :=
    hF.exists_epi_centre_tensor (𝟙_ (DrinfeldCenter C)) (𝟙_ (DrinfeldCenter C)) (Iso.refl _)
  let q : Y ⟶ 𝟙_ (DrinfeldCenter C) :=
    (DrinfeldCenter.ofBraided C).map (Projective.π (𝟙_ C)) ≫
      (Functor.Monoidal.εIso (DrinfeldCenter.ofBraided C)).inv
  have : Epi ((DrinfeldCenter.ofBraided C).map (Projective.π (𝟙_ C))) :=
    (DrinfeldCenter.forget C).epi_of_epi_map (Projective.π_epi (𝟙_ C))
  have := epi_whiskerLeft_of_rightRigid hF.centre q
  have hunit := (mem_essImage_unit hG)
  exact
    ⟨fun V hV => (isImageSubquotient_iff_mem_essImage hunit (isImageSubquotient_tensor hG)
        (isImageSubquotient_rightDual hG) (hF.centre ◁ q ≫ p) V).1 hV,
      fun hall => isEquivalence_of_forall_isImageSubquotient hunit (isImageSubquotient_tensor hG)
        (isImageSubquotient_rightDual hG) (hF.centre ◁ q ≫ p) hall⟩

open DrinfeldCenter in
/-- When the Müger centre is trivial the pairing is non-degenerate. -/
theorem isNondegeneratePairing_of_hasTrivialMugerCenter (hG : IsFactorizationFunctor k T G)
    (hC : HasTrivialMugerCenter C) {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    (h : IsDualCoend (𝟭 C) F i) {ω : F ⊗ F ⟶ 𝟙_ C}
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y) :
    IsNondegeneratePairing ω := by
  obtain ⟨A, e, Ω, hΩ, hker⟩ := (exists_pairing_data hG) h hω
  have := (full_of_hasTrivialMugerCenter hG) hC
  obtain ⟨hess, -⟩ := (essImage_and_isEquivalence_of_full hG)
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have := hG.additive
  obtain ⟨⟨az, -⟩, hfl, -⟩ := exists_abelian_and_exact_forget C
  let : Abelian (DrinfeldCenter C) := az
  obtain ⟨α, hα⟩ := exists_centre_transpose (L := h.centre) e ω Ω hΩ
  obtain ⟨N, ⟨n⟩⟩ := hess (kernel α) ((IsImageSubquotient.obj A).of_mono (kernel.ι α))
  obtain ⟨ι, hι⟩ := G.map_surjective (n.hom ≫ kernel.ι α)
  have h0 : ι = 0 := hker N ι (by
    have hκ : (forget C).map (G.map ι) ≫ e.hom ≫ pairingTranspose ω = 0 := by
      refine (congrArg (fun t => (forget C).map (G.map ι) ≫ t) hα.symm).trans ?_
      refine ((forget C).map_comp _ _).symm.trans ?_
      rw [hι, Category.assoc, kernel.condition, comp_zero]
      exact Functor.map_zero (forget C) _ _
    conv_lhs => rw [← pairingTranspose_whiskerRight_comp_evaluation ω]
    rw [← comp_whiskerRight_assoc, Category.assoc, hκ,
      MonoidalPreadditive.zero_whiskerRight, zero_comp])
  have hκ0 : kernel.ι α = 0 := by
    rw [← cancel_epi n.hom, ← hι, h0, comp_zero]
    exact Functor.map_zero G _ _
  have : Mono α := Preadditive.mono_of_kernel_zero hκ0
  have : Mono (e.hom ≫ pairingTranspose ω) := hα ▸ (forget C).map_mono α
  have : Mono (pairingTranspose ω) := by
    have := mono_comp e.inv (e.hom ≫ pairingTranspose ω)
    rwa [Iso.inv_hom_id_assoc] at this
  exact isIso_of_mono_rightDual (k := k) _

open DrinfeldCenter in
/-- When the pairing is non-degenerate the functor to the centre is an equivalence. -/
theorem isEquivalence_of_isNondegeneratePairing (hG : IsFactorizationFunctor k T G) {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (h : IsDualCoend (𝟭 C) F i) {ω : F ⊗ F ⟶ 𝟙_ C}
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hnd : IsNondegeneratePairing ω) : G.IsEquivalence := by
  have hC : HasTrivialMugerCenter C := hasTrivialMugerCenter_of_injective_pairing (k := k) h hω
    (isWeaklyFactorizablePairing_of_isNondegeneratePairing hnd).1
  obtain ⟨A, e, Ω, hΩ, -⟩ := (exists_pairing_data hG) h hω
  have := (full_of_hasTrivialMugerCenter hG) hC
  obtain ⟨-, hequiv⟩ := (essImage_and_isEquivalence_of_full hG)
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  obtain ⟨⟨az, -⟩, -, -⟩ := exists_abelian_and_exact_forget C
  let : Abelian (DrinfeldCenter C) := az
  obtain ⟨φ⟩ := hG.nonempty_iso
  obtain ⟨α, hα⟩ := exists_centre_transpose (L := h.centre) e ω Ω hΩ
  have : IsIso (pairingTranspose ω) := hnd
  have : IsIso ((forget C).map α) := by
    rw [hα]
    exact IsIso.comp_isIso' (Iso.isIso_hom e) hnd
  have : IsIso α := isIso_of_reflects_iso α (forget C)
  have hL : IsImageSubquotient G h.centre :=
    (((IsImageSubquotient.obj A).of_iso (asIso α)).rightDual
      (isImageSubquotient_rightDual hG)).of_iso
      (rightDualIso HasRightDual.exact
        (BraidedCategory.exactPairing_swap h.centre (h.centreᘁ : DrinfeldCenter C)))
  refine hequiv fun V => ?_
  let Y : DrinfeldCenter C := G.obj ((T.obj ((forget C).obj V)).obj (𝟙_ C))
  obtain ⟨p, hp⟩ := h.exists_epi_centre_tensor V Y
    ((forget C).mapIso ((φ.app _).app _) ≪≫ ρ_ ((forget C).obj V))
  exact (hL.tensor (isImageSubquotient_tensor hG) (IsImageSubquotient.obj _)).of_epi p

variable (k C) in
include k in
/-- The coend of `Xᘁ ⊗ X` exists and has exactly one pairing. -/
theorem exists_rightCoend_pairing :
    ∃ (F : C) (i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F),
      IsRightDualCoend F i ∧ ∃! ω : F ⊗ F ⟶ 𝟙_ C, IsRightCoendPairing F i ω := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  obtain ⟨P, _, _, _, T, -, hT⟩ := IsFiniteAbelian.exists_isDeligneTensorProduct k C C
  obtain ⟨M, hM, -, -, ⟨ψ⟩⟩ := hT.exists_multiplication ⟨inferInstance⟩
  obtain ⟨A, ev, j, -, -, -, hA⟩ := exists_coend_on_deligneSquare hT hM ψ
  exact ⟨_, _, isRightDualCoend_toRightCoendLeg hA,
    existsUnique_isRightCoendPairing (isRightDualCoend_toRightCoendLeg hA)⟩

/-- The pairing is non-degenerate exactly when the functor from the Deligne square to the centre
is an equivalence. -/
theorem isNondegeneratePairing_iff_isEquivalence (hG : IsFactorizationFunctor k T G) {F : C}
    {i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ C} (hω : IsRightCoendPairing F i ω) :
    IsNondegeneratePairing ω ↔ G.IsEquivalence := by
  obtain ⟨hF, hl⟩ := (isRightCoendPairing_iff_isLeftCoendPairing hω.1 ω).1 hω
  refine ⟨isEquivalence_of_isNondegeneratePairing hG hF hl, fun h =>
    isNondegeneratePairing_of_hasTrivialMugerCenter hG
      (hasTrivialMugerCenter_of_full hG fun e => ?_) hF hl⟩
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have : Module.Finite k (𝟙_ C ⟶ 𝟙_ C) := IsLocallyFinite.finite_hom _ _
  exact (endomorphism_simple_eq_smul_id k e).imp fun c h => h.symm

end SharedLemmas.Factorizable

/-- **Shimizu, non-degeneracy and factorizability.** Let `k` be an algebraically closed field and
`C` a braided finite tensor category over `k` with simple unit object. The functor
`G : C ⊠ C^rev ⥤ Z(C)` and the coend with its pairing exist, and the pairing is non-degenerate
exactly when `G` is an equivalence, that is, when `C` is factorizable. -/
theorem TensorCat.isNondegeneratePairing_iff_isFactorizable_switched {k : Type v} [Field k]
    [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
    [RightRigidCategory C] (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C)) :
    (∃ (P : Type (v + 1)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P)
        (T : C ⥤ C ⥤ P) (G : P ⥤ DrinfeldCenter C), IsFactorizationFunctor k T G) ∧
      (∃ (F : C) (i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F),
        IsRightDualCoend F i ∧ ∃! ω : F ⊗ F ⟶ 𝟙_ C, IsRightCoendPairing F i ω) ∧
      ∀ (F : C) (i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (ω : F ⊗ F ⟶ 𝟙_ C),
        IsRightCoendPairing F i ω →
          (∀ (P : Type (v + 1)) [Category.{v} P] [Preadditive P] [Linear k P]
              (T : C ⥤ C ⥤ P) (G : P ⥤ DrinfeldCenter C), IsFactorizationFunctor k T G →
              (IsNondegeneratePairing ω ↔ G.IsEquivalence)) ∧
            (IsNondegeneratePairing ω ↔ IsFactorizable k C) := by
  have := hC.2
  let : RigidCategory C := BraidedCategory.rigidCategoryOfRightRigidCategory
  have hG := SharedLemmas.Factorizable.exists_isFactorizationFunctor (k := k) (C := C)
  refine ⟨hG, SharedLemmas.Factorizable.exists_rightCoend_pairing k C, fun F i ω hω => ?_⟩
  have key := fun (P : Type (v + 1)) [Category.{v} P] [Preadditive P] [Linear k P]
    (T : C ⥤ C ⥤ P) (G : P ⥤ DrinfeldCenter C) (hG : IsFactorizationFunctor k T G) =>
    SharedLemmas.Factorizable.isNondegeneratePairing_iff_isEquivalence hG hω
  refine ⟨key, fun h => ?_, fun ⟨P, _, _, _, T, G, h, h'⟩ => (key P T G h).2 h'⟩
  obtain ⟨P, _, _, _, T, G, hG⟩ := hG
  exact ⟨P, _, _, _, T, G, hG, (key P T G hG).1 h⟩
