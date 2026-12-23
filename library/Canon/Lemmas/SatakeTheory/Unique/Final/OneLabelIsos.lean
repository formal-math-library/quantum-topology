import Canon.Lemmas.SatakeTheory.Unique.OneLabelUnique

/-!
# Isomorphisms of functors of one label that respect products

Two functors of one label that are isomorphic to a third one, with their products, are isomorphic
with their products.  A functor whose values are values of a functor with rigid joins of pairs has
rigid joins of pairs as well.  So a commutative functor on the representations of a connected
reductive group is isomorphic, with its products, to a commutative fully faithful one with rigid
joins of pairs that has isomorphic values on irreducible representations.

## Main results

* `SatakeTheory.OneLabelFunctor.exists_iso_of_isos`
* `SatakeTheory.OneLabelFunctor.IsRigid.of_isos`
* `SatakeTheory.OneLabelFunctor.exists_iso_of_isRigid`
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Functor Limits MonoidalCategory InfinityCat LanglandsStatement
  FactorisationOperad HopfAlgebra
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {F G G' : OneLabelFunctor C P}

/-- **Functors of one label isomorphic to a third one** are isomorphic, with their products. -/
theorem exists_iso_of_isos (hP : HasTuples P) (e : F.toFunctor ≅ G.toFunctor)
    (he : ∀ V, P.IsHomLift (𝟙 (steps 1)) (e.hom.app V))
    (hmul : ∀ (V W : C) (h : F.pair V W ⟶ G.pair V W) [P.IsHomLift (𝟙 (steps 2)) h],
      h ≫ G.fst V W = F.fst V W ≫ e.hom.app V → h ≫ G.snd V W = F.snd V W ≫ e.hom.app W →
        h ≫ G.mul V W = F.mul V W ≫ e.hom.app (V ⊗ W)) (e' : F.toFunctor ≅ G'.toFunctor)
    (he' : ∀ V, P.IsHomLift (𝟙 (steps 1)) (e'.hom.app V))
    (hmul' : ∀ (V W : C) (h : F.pair V W ⟶ G'.pair V W) [P.IsHomLift (𝟙 (steps 2)) h],
      h ≫ G'.fst V W = F.fst V W ≫ e'.hom.app V → h ≫ G'.snd V W = F.snd V W ≫ e'.hom.app W →
        h ≫ G'.mul V W = F.mul V W ≫ e'.hom.app (V ⊗ W)) :
    ∃ i : G.toFunctor ≅ G'.toFunctor, (∀ V, P.IsHomLift (𝟙 (steps 1)) (i.hom.app V)) ∧
      ∀ (V W : C) (h : G.pair V W ⟶ G'.pair V W) [P.IsHomLift (𝟙 (steps 2)) h],
        h ≫ G'.fst V W = G.fst V W ≫ i.hom.app V → h ≫ G'.snd V W = G.snd V W ≫ i.hom.app W →
          h ≫ G'.mul V W = G.mul V W ≫ i.hom.app (V ⊗ W) := by
  have hi : ∀ V, P.IsHomLift (𝟙 (steps 1)) (e.inv.app V) := fun V =>
    have : P.IsHomLift (𝟙 (steps 1)) (e.app V).hom := he V
    IsHomLift.lift_id_inv P (steps 1) (e.app V)
  refine ⟨e.symm ≪≫ e', fun V => ?_, fun V W h _ h₁ h₂ => ?_⟩
  · have := hi V
    have := he' V
    exact (inferInstance : P.IsHomLift (𝟙 (steps 1)) (e.inv.app V ≫ e'.hom.app V))
  · obtain ⟨x, _, x₁, x₂⟩ := F.exists_pairMap G hP (e.hom.app V) (e.hom.app W)
    obtain ⟨y, _, y₁, y₂⟩ := G.exists_pairMap F hP (e.inv.app V) (e.inv.app W)
    have hyx : y ≫ x = 𝟙 _ := pair_ext hP (by simp [x₁, reassoc_of% y₁])
      (by simp [x₂, reassoc_of% y₂])
    have h₃ := hmul' V W (x ≫ h) (by simp [h₁, reassoc_of% x₁]) (by simp [h₂, reassoc_of% x₂])
    have h₄ := hmul V W x x₁ x₂
    have h₅ : y ≫ F.mul V W = G.mul V W ≫ e.inv.app (V ⊗ W) := by
      rw [← cancel_mono (e.hom.app (V ⊗ W)), Category.assoc, ← h₄, reassoc_of% hyx]
      simp
    rw [← Category.id_comp h, ← hyx, Category.assoc, Category.assoc, ← Category.assoc x, h₃,
      reassoc_of% h₅]
    rfl

/-- **Rigidity of joins of pairs depends on the values only.** -/
theorem IsRigid.of_isos (hP : HasTuples P) (hF : F.IsRigid)
    (h : ∀ V, ∃ (V' : C) (x : F.toFunctor.obj V' ⟶ G.toFunctor.obj V),
      P.IsHomLift (𝟙 (steps 1)) x ∧ IsIso x) : G.IsRigid := by
  intro V W V' W' o o' J K K' a b ρ ha hb hρ g hg
  obtain ⟨V₁, x, _, _⟩ := h V
  obtain ⟨W₁, y, _, _⟩ := h W
  obtain ⟨V₂, x', _, _⟩ := h V'
  obtain ⟨W₂, y', _, _⟩ := h W'
  obtain ⟨s, _, s₁, s₂⟩ := F.exists_pairMap G hP x y
  obtain ⟨t, _, t₁, t₂⟩ := F.exists_pairMap G hP x' y'
  exact hF (s ≫ a) (t ≫ b) ρ (isStronglyCocartesian_pairMap_comp hP s₁ s₂ (joinSteps 1 o) a)
    (isStronglyCocartesian_pairMap_comp hP t₁ t₂ (joinSteps 1 o') b) hρ g hg

section Representations

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

omit [Algebra.FiniteType k H] in
/-- Two functors on representations of a reductive group that keep finite sums have isomorphic
values when those on irreducible representations are isomorphic. -/
theorem nonempty_iso_of_simple (hH : IsReductive k H) {𝒟 : Type*} [Category* 𝒟]
    {F G : FDComod k H ⥤ 𝒟} [PreservesFiniteCoproducts F] [PreservesFiniteCoproducts G]
    (h : ∀ V : FDComod k H, Simple V → Nonempty (F.obj V ≅ G.obj V)) (V : FDComod k H) :
    Nonempty (F.obj V ≅ G.obj V) := by
  have := hH.isSemisimple_comod
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨i⟩⟩ := TensorCat.IsSemisimple.isSemisimpleObject V
  exact ⟨F.mapIso i ≪≫ (isColimitOfPreserves F hb.isColimit).coconePointsIsoOfNatIso
    (isColimitOfPreserves G hb.isColimit)
      (Discrete.natIso fun l => (h (S l.as) (hS l.as)).some) ≪≫ (G.mapIso i).symm⟩

variable {F G : OneLabelFunctor (FDComod k H) P}

/-- **A commutative functor of one label on the representations of a reductive group** is
isomorphic, with its products, to a commutative fully faithful one with rigid joins of pairs that
has isomorphic values on irreducible representations. -/
theorem exists_iso_of_isRigid (hH : IsReductive k H) (hP : HasTuples P) (hF : F.IsFullyFaithful)
    (hFe : F.IsExchanged) (hFR : F.IsRigid) (hGe : G.IsExchanged)
    [PreservesFiniteCoproducts F.toFiber] [PreservesFiniteCoproducts G.toFiber]
    (hk : ∀ (c : k) ⦃V W : FDComod k H⦄ (x : F.toFunctor.obj V ⟶ G.toFunctor.obj W)
      [P.IsHomLift (𝟙 (steps 1)) x],
      F.toFunctor.map (c • 𝟙 V) ≫ x = x ≫ G.toFunctor.map (c • 𝟙 W))
    (hs : ∀ V : FDComod k H, Simple V → Nonempty (F.toFiber.obj V ≅ G.toFiber.obj V)) :
    ∃ e : F.toFunctor ≅ G.toFunctor, (∀ V, P.IsHomLift (𝟙 (steps 1)) (e.hom.app V)) ∧
      ∀ (V W : FDComod k H) (h : F.pair V W ⟶ G.pair V W) [P.IsHomLift (𝟙 (steps 2)) h],
        h ≫ G.fst V W = F.fst V W ≫ e.hom.app V → h ≫ G.snd V W = F.snd V W ≫ e.hom.app W →
        h ≫ G.mul V W = F.mul V W ≫ e.hom.app (V ⊗ W) :=
  exists_iso_of_simple hH hP hF hFe hGe (hFR.of_isos hP fun V => by
    obtain ⟨j⟩ := nonempty_iso_of_simple hH hs V
    exact ⟨V, j.hom.1, j.hom.2,
      ((Fiber.fiberInclusion (p := P) (S := steps 1)).mapIso j).isIso_hom⟩) hk hs

end Representations

end SatakeTheory.OneLabelFunctor
