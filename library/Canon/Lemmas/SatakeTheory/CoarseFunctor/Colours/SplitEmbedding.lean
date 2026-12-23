import Canon.Lemmas.SatakeTheory.Tori.Characters.Couniversal
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Coreflective embeddings with split counits

An arrow `a : Φ E ⟶ M` is couniversal for a functor `Φ` when every arrow from a value of `Φ` to `M`
factors through it in one way, as the counit of a right adjoint.  A split embedding is a fully
faithful functor with a right adjoint for which the couniversal arrows are split monomorphisms.  So
is the functor of trivial representations of a linearly reductive group: the invariants of a
representation are a direct summand.

A functor with a right adjoint is a split embedding as soon as it has a retraction with a right
adjoint all of whose units split, as the underlying vector space of a representation.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.IsSplitEmbedding`: split embeddings.
* `SatakeTheory.CoarseFunctor.isSplitEmbedding_of_retraction`: functors with a retraction.
* `SatakeTheory.CoarseFunctor.IsSplitEmbedding.comp`: composites.
* `SatakeTheory.CoarseFunctor.IsSplitEmbedding.of_equivalences`: equivalent functors.
-/

open CategoryTheory

namespace SatakeTheory.CoarseFunctor

variable {A C D : Type*} [Category* A] [Category* C] [Category* D]

/-- A fully faithful functor with a right adjoint such that every arrow `a : Φ E ⟶ M` through which
all arrows from values of `Φ` factor in one way is a split monomorphism. -/
structure IsSplitEmbedding (Φ : A ⥤ C) : Prop where
  /-- The functor is full. -/
  full : Φ.Full
  /-- The functor is faithful. -/
  faithful : Φ.Faithful
  /-- The functor has a right adjoint. -/
  isLeftAdjoint : Φ.IsLeftAdjoint
  /-- The couniversal arrows split. -/
  isSplitMono : ∀ ⦃E : A⦄ ⦃M : C⦄ (a : Φ.obj E ⟶ M),
    (∀ N, Function.Bijective fun f : N ⟶ E => Φ.map f ≫ a) → IsSplitMono a

/-- **Functors with a retraction** whose right adjoint has split units. -/
theorem isSplitEmbedding_of_retraction {Φ : A ⥤ C} [Φ.IsLeftAdjoint] {s : C ⥤ A} (i : Φ ⋙ s ≅ 𝟭 A)
    {R : A ⥤ C} (adj : s ⊣ R) (h : ∀ N, IsSplitMono (adj.unit.app N)) : IsSplitEmbedding Φ := by
  have : s.Faithful := adj.faithful_L_of_mono_unit_app
  have : (Φ ⋙ s).Faithful := .of_iso i.symm
  refine ⟨⟨fun {N N'} f => ⟨i.inv.app N ≫ s.map f ≫ i.hom.app N', s.map_injective ?_⟩⟩,
    .of_comp Φ s, inferInstance, fun E M a ha => ?_⟩
  · rw [← cancel_mono (i.hom.app N')]
    exact (i.hom.naturality _).trans (by simp)
  have := h M
  have := h (Φ.obj (s.obj M))
  let b : Φ.obj (s.obj M) ⟶ R.obj (s.obj M) := adj.unit.app _ ≫ R.map (i.hom.app (s.obj M))
  have hb : IsSplitMono b := inferInstance
  obtain ⟨g, hg⟩ := (ha _).2 (b ≫ retraction (adj.unit.app M))
  let f : E ⟶ s.obj M := i.inv.app E ≫ s.map a
  have hf : Φ.map f ≫ b = a ≫ adj.unit.app M := by
    have h₁ : Φ.map f ≫ b = adj.unit.app _ ≫ R.map (s.map (Φ.map f) ≫ i.hom.app (s.obj M)) := by
      simp [b]
    have h₂ : s.map (Φ.map f) ≫ i.hom.app (s.obj M) = i.hom.app E ≫ f := i.hom.naturality f
    rw [h₁, h₂, Iso.hom_inv_id_app_assoc]
    exact (adj.unit.naturality a).symm
  have hfg : f ≫ g = 𝟙 E := (ha E).1 (by
    dsimp only at hg ⊢
    rw [Functor.map_comp, Category.assoc, hg, reassoc_of% hf, IsSplitMono.id]
    simp)
  exact ⟨⟨adj.unit.app M ≫ retraction b ≫ Φ.map g, by
    rw [← reassoc_of% hf, IsSplitMono.id_assoc, ← Functor.map_comp, hfg, Functor.map_id]⟩⟩

/-- Equivalences are split embeddings. -/
theorem isSplitEmbedding_of_isEquivalence (L : A ⥤ C) [L.IsEquivalence] : IsSplitEmbedding L :=
  isSplitEmbedding_of_retraction L.asEquivalence.unitIso.symm L.asEquivalence.symm.toAdjunction
    fun _ => inferInstance

namespace IsSplitEmbedding

/-- **Composites** of split embeddings. -/
theorem comp {Φ : A ⥤ C} {Ψ : C ⥤ D} (hΦ : IsSplitEmbedding Φ) (hΨ : IsSplitEmbedding Ψ) :
    IsSplitEmbedding (Φ ⋙ Ψ) := by
  obtain ⟨_, _, _, hΦ⟩ := hΦ
  obtain ⟨_, _, _, hΨ⟩ := hΨ
  refine ⟨inferInstance, inferInstance, inferInstance, fun E M a ha => ?_⟩
  let adj := Adjunction.ofIsLeftAdjoint Ψ
  have hc : ∀ Z, Function.Bijective fun f : Z ⟶ Ψ.rightAdjoint.obj M =>
      Ψ.map f ≫ adj.counit.app M := fun Z => (adj.homEquiv Z M).symm.bijective
  obtain ⟨b, rfl⟩ := (hc _).2 a
  have := hΨ _ hc
  have := hΦ b ((Tori.bijective_map_comp_iff Φ hc b).1 ha)
  exact inferInstanceAs (IsSplitMono (Ψ.map b ≫ adj.counit.app M))

/-- **Equivalent functors** of split embeddings. -/
theorem of_equivalences {A' C' : Type*} [Category* A'] [Category* C'] {Φ : A ⥤ C} {Φ' : A' ⥤ C'}
    {K : A ⥤ A'} {L : C ⥤ C'} [K.IsEquivalence] [L.IsEquivalence] (κ : K ⋙ Φ' ≅ Φ ⋙ L)
    (h : IsSplitEmbedding Φ') : IsSplitEmbedding Φ := by
  obtain ⟨_, _, _, h⟩ := h
  let j : (K ⋙ Φ') ⋙ L.inv ≅ Φ := Functor.isoWhiskerRight κ L.inv ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft Φ L.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _
  refine ⟨.of_iso j, .of_iso j, Functor.isLeftAdjoint_of_iso j, fun E M a ha => ?_⟩
  have : IsSplitMono (κ.hom.app E ≫ L.map a) := h _ fun N => by
    let i := K.objObjPreimageIso N
    let e := Equiv.ofBijective _ (ha (K.objPreimage N))
    let e' : (N ⟶ K.obj E) ≃ (Φ'.obj N ⟶ L.obj M) :=
      i.symm.homFromEquiv.trans <| (Functor.FullyFaithful.ofFullyFaithful K).homEquiv.symm.trans <|
        e.trans <| (Functor.FullyFaithful.ofFullyFaithful L).homEquiv.trans
          ((κ.app (K.objPreimage N)).symm.homFromEquiv.trans (Φ'.mapIso i).homFromEquiv)
    suffices h' : (fun f : N ⟶ K.obj E => Φ'.map f ≫ κ.hom.app E ≫ L.map a) = e' from
      h' ▸ e'.bijective
    funext f
    obtain ⟨g, hg⟩ := K.map_surjective (i.hom ≫ f)
    have hn := κ.hom.naturality_assoc g (L.map a)
    obtain rfl : f = i.inv ≫ K.map g := by rw [hg, Iso.inv_hom_id_assoc]
    simp only [Functor.comp_map] at hn
    simp [e, e', hn]
  have : IsSplitMono (L.map a) := by
    rw [← (κ.app E).inv_hom_id_assoc (L.map a)]
    exact inferInstanceAs (IsSplitMono ((κ.app E).inv ≫ κ.hom.app E ≫ L.map a))
  exact ⟨⟨L.preimage (retraction (L.map a)), L.map_injective (by simp)⟩⟩

/-- Isomorphic functors of split embeddings. -/
theorem of_iso {Φ Φ' : A ⥤ C} (κ : Φ' ≅ Φ) (h : IsSplitEmbedding Φ') : IsSplitEmbedding Φ :=
  h.of_equivalences (K := 𝟭 A) (L := 𝟭 C)
    (Functor.leftUnitor _ ≪≫ κ ≪≫ (Functor.rightUnitor _).symm)

end IsSplitEmbedding

end SatakeTheory.CoarseFunctor
