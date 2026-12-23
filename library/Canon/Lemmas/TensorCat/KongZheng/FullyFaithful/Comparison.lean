/-
Comparison of two Deligne products of the same pair of categories.
-/
import Canon.Lemmas.DeligneProduct.BraidedExtension
import Canon.Lemmas.TensorCat.KongZheng.RelativeUnique.Descent
import Canon.Lemmas.TensorCat.WittRelation.ProductExtension

/-!
# Comparison of Deligne products

Let `T : C × D ⥤ E` and `T' : C × D ⥤ E'` exhibit two Deligne products of the same categories.

* `TensorCat.IsDeligneProduct.exists_functor_isEquivalence`: a linear equivalence `G : E ⥤ E'`
  carries `T` to `T'`;
* `TensorCat.IsDeligneProduct.exists_monoidal_equivalence`: monoidally, and with the braidings,
  when `T` and `T'` are monoidal and braided;
* `TensorCat.IsDeligneProduct.exists_monoidal_iso`: a monoidal isomorphism of two monoidal
  functors out of `E` is determined by, and extends from, one on the objects `T p`.
-/

universe w v v' u₁ u₂ u₃ u₄

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

attribute [local instance] TensorCat.matCompletionLinear

noncomputable section

namespace TensorCat.IsDeligneProduct

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] {T : C × D ⥤ E}

section Equivalence

variable {E' : Type u₄} [Category.{v} E'] [Preadditive E'] [Linear k E'] {T' : C × D ⥤ E'}

/-- Two Deligne products of the same categories are equivalent by a functor carrying one
functor of two variables to the other. -/
theorem exists_functor_isEquivalence (h : IsDeligneProduct k T) (h' : IsDeligneProduct k T') :
    ∃ G : E ⥤ E', G.IsEquivalence ∧ G.Additive ∧ G.Linear k ∧ Nonempty (T ⋙ G ≅ T') := by
  have := h.hasFiniteBiproducts
  have := h'.hasFiniteBiproducts
  let J := h.linearLift
  let J' := h'.linearLift
  have := isEquivalence_embedding E
  have := isEquivalence_embedding E'
  have := isEquivalence_mapMat J h.exists_bicone_linearLift
  have := isEquivalence_mapMat J' h'.exists_bicone_linearLift
  have := Mat_.embedding_linear (C := E) k
  have := Mat_.embedding_linear (C := E') k
  let eJ := J.mapMat_.asEquivalence
  let eM := (Mat_.embedding E').asEquivalence
  have : eJ.functor.Additive := inferInstanceAs J.mapMat_.Additive
  have : eM.functor.Additive := inferInstanceAs (Mat_.embedding E').Additive
  have : eJ.functor.Linear k := inferInstanceAs (J.mapMat_.Linear k)
  have : eM.functor.Linear k := inferInstanceAs ((Mat_.embedding E').Linear k)
  refine ⟨Mat_.embedding E ⋙ eJ.inverse ⋙ J'.mapMat_ ⋙ eM.inverse, inferInstance,
    inferInstance, inferInstance, ?_⟩
  let i₁ : Mat_.embedding (LinearProduct k C D) ⋙ J.mapMat_ ≅ J ⋙ Mat_.embedding E :=
    NatIso.ofComponents (fun _ => Iso.refl _)
      (fun {_ _} f => (Category.comp_id _).trans (Category.id_comp _).symm)
  let i₂ : Mat_.embedding (LinearProduct k C D) ⋙ J'.mapMat_ ≅ J' ⋙ Mat_.embedding E' :=
    NatIso.ofComponents (fun _ => Iso.refl _)
      (fun {_ _} f => (Category.comp_id _).trans (Category.id_comp _).symm)
  let ψ : J ⋙ (Mat_.embedding E ⋙ eJ.inverse ⋙ J'.mapMat_ ⋙ eM.inverse) ≅ J' :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i₁.symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (Mat_.embedding (LinearProduct k C D))
        ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eJ.unitIso.symm _ ≪≫
          Functor.leftUnitor _) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i₂ _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft J' eM.unitIso.symm ≪≫
      Functor.rightUnitor _
  refine ⟨NatIso.ofComponents
    (fun p => ψ.app (show LinearProduct k C D from (p.1, p.2))) fun {p q} f => ?_⟩
  let p' : LinearProduct k C D := (p.1, p.2)
  let q' : LinearProduct k C D := (q.1, q.2)
  have hn := ψ.hom.naturality (X := p') (Y := q') (LinearProduct.homMk f.1 f.2)
  have hJ : J.map (LinearProduct.homMk (p := p') (q := q') f.1 f.2) = T.map f :=
    bilinearLift_map_homMk _ _ _
  have hJ' : J'.map (LinearProduct.homMk (p := p') (q := q') f.1 f.2) = T'.map f :=
    bilinearLift_map_homMk _ _ _
  rw [Functor.comp_map, hJ, hJ'] at hn
  exact hn

end Equivalence

section Monoidal

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalPreadditive E]
  [T.Monoidal]

variable {X : Type u₄} [Category.{v'} X] [Preadditive X] [MonoidalCategory X]
  [MonoidalPreadditive X] {G G' : E ⥤ X} [G.Monoidal] [G'.Monoidal] [G.Additive] [G'.Additive]

omit [MonoidalPreadditive E] in
/-- A monoidal isomorphism between the restrictions of two monoidal functors to the objects
`T p` extends to a monoidal isomorphism. -/
theorem exists_monoidal_iso (hT : IsDeligneProduct k T) (τ : T ⋙ G ≅ T ⋙ G')
    [NatTrans.IsMonoidal τ.hom] :
    ∃ ψ : G ≅ G', NatTrans.IsMonoidal ψ.hom ∧ ∀ p, ψ.hom.app (T.obj p) = τ.hom.app p := by
  let ψ : G ≅ G' := extendIso G G' hT (fun p => τ.app p) fun f => τ.hom.naturality f
  have hψ : ∀ p, ψ.hom.app (T.obj p) = τ.hom.app p := fun p =>
    extend_app_obj G G' _ hT (fun f => τ.hom.naturality f) p
  refine ⟨ψ, ⟨?_, ?_⟩, hψ⟩
  · have hu := NatTrans.IsMonoidal.unit (τ := τ.hom)
    simp only [Functor.LaxMonoidal.comp_ε, Category.assoc, ← hψ] at hu
    rw [ψ.hom.naturality (ε T)] at hu
    rw [← cancel_mono (G'.map (ε T)), Category.assoc]
    exact hu
  · have h0 : ∀ p q, μ G (T.obj p) (T.obj q) ≫ ψ.hom.app (T.obj p ⊗ T.obj q) =
        (ψ.hom.app (T.obj p) ⊗ₘ ψ.hom.app (T.obj q)) ≫ μ G' (T.obj p) (T.obj q) := by
      intro p q
      have ht := NatTrans.IsMonoidal.tensor (τ := τ.hom) p q
      simp only [Functor.LaxMonoidal.comp_μ, Category.assoc, ← hψ] at ht
      rw [ψ.hom.naturality (μ T p q)] at ht
      rw [← cancel_mono (G'.map (μ T p q)), Category.assoc, Category.assoc]
      exact ht
    let a : ∀ Z : E, G ⋙ tensorLeft (G.obj Z) ⟶ tensorLeft Z ⋙ G' := fun Z =>
      { app := fun W => μ G Z W ≫ ψ.hom.app (Z ⊗ W)
        naturality := fun W W' g => by
          dsimp
          rw [μ_natural_right_assoc, Category.assoc, ψ.hom.naturality] }
    let b : ∀ Z : E, G ⋙ tensorLeft (G.obj Z) ⟶ tensorLeft Z ⋙ G' := fun Z =>
      { app := fun W => (ψ.hom.app Z ⊗ₘ ψ.hom.app W) ≫ μ G' Z W
        naturality := fun W W' g => by
          dsimp
          rw [Category.assoc, ← μ_natural_right, tensorHom_def_assoc, tensorHom_def_assoc,
            whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
            ← MonoidalCategory.whiskerLeft_comp_assoc, ψ.hom.naturality] }
    let a' : ∀ W : E, G ⋙ tensorRight (G.obj W) ⟶ tensorRight W ⋙ G' := fun W =>
      { app := fun Z => μ G Z W ≫ ψ.hom.app (Z ⊗ W)
        naturality := fun Z Z' g => by
          dsimp
          rw [μ_natural_left_assoc, Category.assoc, ψ.hom.naturality] }
    let b' : ∀ W : E, G ⋙ tensorRight (G.obj W) ⟶ tensorRight W ⋙ G' := fun W =>
      { app := fun Z => (ψ.hom.app Z ⊗ₘ ψ.hom.app W) ≫ μ G' Z W
        naturality := fun Z Z' g => by
          dsimp
          rw [Category.assoc, ← μ_natural_left, ← tensorHom_id, ← tensorHom_id,
            tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, ψ.hom.naturality,
            Category.id_comp, Category.comp_id] }
    intro Z W
    have h1 : ∀ q, (a' (T.obj q)).app Z = (b' (T.obj q)).app Z := fun q =>
      congrArg (fun t => t.app Z)
        (hT.app_ext _ _ (θ := a' (T.obj q)) (θ' := b' (T.obj q)) fun p => h0 p q)
    exact congrArg (fun t => t.app W) (hT.app_ext _ _ (θ := a Z) (θ' := b Z) h1)

end Monoidal

section Braided

variable [MonoidalCategory C] [BraidedCategory C] [MonoidalCategory D] [BraidedCategory D]
  [MonoidalCategory E] [MonoidalPreadditive E] [BraidedCategory E] [T.Monoidal]
  {E' : Type u₄} [Category.{v} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [MonoidalPreadditive E'] [BraidedCategory E'] {T' : C × D ⥤ E'} [T'.Monoidal]

/-- **Two braided Deligne products of the same braided categories are equivalent compatibly with
their functors.** -/
theorem exists_monoidal_equivalence (h : IsDeligneProduct k T) (hb : IsProdBraided T)
    (h' : IsDeligneProduct k T') (hb' : IsProdBraided T') :
    ∃ (G : E ⥤ E') (_ : G.Braided) (e : T ⋙ G ≅ T'),
      G.IsEquivalence ∧ G.Additive ∧ G.Linear k ∧ NatTrans.IsMonoidal e.hom := by
  obtain ⟨G, hG, hGa, hGl, ⟨e⟩⟩ := h.exists_functor_isEquivalence h'
  obtain ⟨hm, he⟩ := MonoidalDescent.exists_monoidal (U := T) (U' := T') e
    (fun H : E ⥤ E' => H.Additive) hGa
    (fun hH z => haveI := hH; inferInstance) (fun hH z => haveI := hH; inferInstance)
    (fun hH z => haveI := hH; inferInstance) (fun hH z => haveI := hH; inferInstance)
    (fun hH hH' α β hαβ => haveI := hH; haveI := hH'; h.app_ext _ _ hαβ)
    (fun {H H'} hH hH' θ hθ => by
      have := hH
      have := hH'
      exact ⟨extendIso H H' h θ fun f => hθ _ (MonoidalDescent.isRespected_map e f),
        fun a => extend_app_obj H H' _ h
          (fun f => hθ _ (MonoidalDescent.isRespected_map e f)) a⟩)
  refine ⟨G, { hm with braided := ?_ }, e, hG, hGa, hGl, he⟩
  let a : ∀ Z : E, G ⋙ tensorLeft (G.obj Z) ⟶ tensorRight Z ⋙ G := fun Z =>
    { app := fun W => μ G Z W ≫ G.map (β_ Z W).hom
      naturality := fun W W' g => by
        dsimp
        rw [μ_natural_right_assoc, ← G.map_comp, BraidedCategory.braiding_naturality_right,
          G.map_comp, Category.assoc] }
  let b : ∀ Z : E, G ⋙ tensorLeft (G.obj Z) ⟶ tensorRight Z ⋙ G := fun Z =>
    { app := fun W => (β_ (G.obj Z) (G.obj W)).hom ≫ μ G W Z
      naturality := fun W W' g => by
        dsimp
        rw [BraidedCategory.braiding_naturality_right_assoc, μ_natural_left, Category.assoc] }
  let a' : ∀ W : E, G ⋙ tensorRight (G.obj W) ⟶ tensorLeft W ⋙ G := fun W =>
    { app := fun Z => μ G Z W ≫ G.map (β_ Z W).hom
      naturality := fun Z Z' g => by
        dsimp
        rw [μ_natural_left_assoc, ← G.map_comp, BraidedCategory.braiding_naturality_left,
          G.map_comp, Category.assoc] }
  let b' : ∀ W : E, G ⋙ tensorRight (G.obj W) ⟶ tensorLeft W ⋙ G := fun W =>
    { app := fun Z => (β_ (G.obj Z) (G.obj W)).hom ≫ μ G W Z
      naturality := fun Z Z' g => by
        dsimp
        rw [BraidedCategory.braiding_naturality_left_assoc, μ_natural_right, Category.assoc] }
  suffices h0 : ∀ p q, (a (T.obj p)).app (T.obj q) = (b (T.obj p)).app (T.obj q) by
    intro Z W
    have h1 : ∀ q, (a' (T.obj q)).app Z = (b' (T.obj q)).app Z := fun q =>
      congrArg (fun t => t.app Z)
        (h.app_ext _ _ (θ := a' (T.obj q)) (θ' := b' (T.obj q)) fun p => h0 p q)
    exact congrArg (fun t => t.app W) (h.app_ext _ _ (θ := a Z) (θ' := b Z) h1)
  intro p q
  have hpq := NatTrans.IsMonoidal.tensor (τ := e.hom) p q
  have hqp := NatTrans.IsMonoidal.tensor (τ := e.hom) q p
  simp only [Functor.LaxMonoidal.comp_μ, Category.assoc] at hpq hqp
  change μ G (T.obj p) (T.obj q) ≫ G.map (β_ (T.obj p) (T.obj q)).hom =
    (β_ (G.obj (T.obj p)) (G.obj (T.obj q))).hom ≫ μ G (T.obj q) (T.obj p)
  have hT0 : μ T p q ≫ T.map (Prod.mkHom (β_ p.1 q.1).hom (β_ p.2 q.2).hom) =
      (β_ (T.obj p) (T.obj q)).hom ≫ μ T q p := hb p.1 q.1 p.2 q.2
  have hT0' : μ T' p q ≫ T'.map (Prod.mkHom (β_ p.1 q.1).hom (β_ p.2 q.2).hom) =
      (β_ (T'.obj p) (T'.obj q)).hom ≫ μ T' q p := hb' p.1 q.1 p.2 q.2
  rw [← cancel_mono (G.map (μ T q p) ≫ e.hom.app (q ⊗ p))]
  simp only [Category.assoc]
  rw [← G.map_comp_assoc, ← hT0, G.map_comp_assoc]
  have hn := e.hom.naturality
    (X := p ⊗ q) (Y := q ⊗ p) (Prod.mkHom (β_ p.1 q.1).hom (β_ p.2 q.2).hom)
  rw [Functor.comp_map] at hn
  erw [hn]
  rw [reassoc_of% hpq, hT0']
  erw [hqp]
  rw [← BraidedCategory.braiding_naturality_assoc]

end Braided

end TensorCat.IsDeligneProduct
