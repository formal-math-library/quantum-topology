import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.SatakeTheory.Tori.Characters.Couniversal

/-!
# Squares that keep couniversal arrows

An arrow `a : F M ⟶ V` is couniversal for a functor `F` when every arrow from a value of `F` to `V`
factors through it in one way, as the counit of a right adjoint.  A square of functors keeps these
arrows when it carries them to couniversal ones.  So does a monoidal functor for tensor products
with an object that has a dual.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.KeepsCounits`: squares that keep couniversal arrows.
* `SatakeTheory.CoarseFunctor.keepsCouniversal_commTensorRight`: monoidal functors.
* `SatakeTheory.CoarseFunctor.exists_couniversal_of_square`: objects with a couniversal arrow.
-/

open CategoryTheory MonoidalCategory

namespace SatakeTheory.CoarseFunctor

variable {C D E C' D' E' : Type*} [Category* C] [Category* D] [Category* E] [Category* C']
  [Category* D'] [Category* E']

/-- A square of functors **keeps the couniversal arrows** to `V`. -/
def KeepsCounits {F : C ⥤ D} {F' : C' ⥤ D'} {s : C ⥤ C'} {t : D ⥤ D'} (θ : F ⋙ t ≅ s ⋙ F')
    (V : D) : Prop :=
  ∀ ⦃M : C⦄ (a : F.obj M ⟶ V), (∀ N, Function.Bijective fun f : N ⟶ M => F.map f ≫ a) →
    ∀ N, Function.Bijective fun f : N ⟶ s.obj M => F'.map f ≫ θ.inv.app M ≫ t.map a

/-- It is enough to keep one couniversal arrow to `V`. -/
theorem keepsCouniversal_of_one {F : C ⥤ D} {F' : C' ⥤ D'} {s : C ⥤ C'} {t : D ⥤ D'}
    {θ : F ⋙ t ≅ s ⋙ F'} {V : D} {M : C} {ε : F.obj M ⟶ V}
    (hε : ∀ N, Function.Bijective fun f : N ⟶ M => F.map f ≫ ε)
    (h : ∀ N, Function.Bijective fun f : N ⟶ s.obj M => F'.map f ≫ θ.inv.app M ≫ t.map ε) :
    KeepsCounits θ V := fun M' a ha N => by
  obtain ⟨φ, hφ⟩ := (hε M').2 a
  obtain ⟨ψ, hψ⟩ := (ha M).2 ε
  simp only at hφ hψ
  let i : M' ≅ M := ⟨φ, ψ, (ha M').1 (by simp [hψ, hφ]), (hε M).1 (by simp [hφ, hψ])⟩
  refine Eq.mp (congrArg Function.Bijective (funext fun f => ?_))
    ((h N).comp (s.mapIso i).homToEquiv.bijective)
  have hn := θ.inv.naturality φ
  simp only [Functor.comp_map] at hn
  simp [i, ← hφ, reassoc_of% hn]

/-- Strict squares that keep couniversal arrows. -/
theorem keepsCouniversal_eqToIso {F : C ⥤ D} {F' : C' ⥤ D'} {s : C ⥤ C'} {t : D ⥤ D'}
    (e : F ⋙ t = s ⋙ F') {V : D} (h : ∀ ⦃M : C⦄ (a : F.obj M ⟶ V),
      (∀ N, Function.Bijective fun f : N ⟶ M => F.map f ≫ a) → ∀ N, Function.Bijective
        fun f : N ⟶ s.obj M => F'.map f ≫ eqToHom (Functor.congr_obj e M).symm ≫ t.map a) :
    KeepsCounits (eqToIso e) V := by
  simpa [KeepsCounits, eqToHom_app] using h

/-- **Composites of squares** that keep couniversal arrows. -/
theorem KeepsCounits.comp {P : C ⥤ D} {K : D ⥤ E} {P' : C' ⥤ D'} {K' : D' ⥤ E'} {s : C ⥤ C'}
    {t : D ⥤ D'} {r : E ⥤ E'} {θ : P ⋙ t ≅ s ⋙ P'} {κ : K ⋙ r ≅ t ⋙ K'} {V : E} {N : D}
    {ε : K.obj N ⟶ V} (hε : ∀ Z, Function.Bijective fun f : Z ⟶ N => K.map f ≫ ε)
    (hκ : KeepsCounits κ V) (hθ : KeepsCounits θ N) :
    KeepsCounits (Functor.associator P K r ≪≫ Functor.isoWhiskerLeft P κ ≪≫
      (Functor.associator P t K').symm ≪≫ Functor.isoWhiskerRight θ K' ≪≫
        Functor.associator s P' K' : (P ⋙ K) ⋙ r ≅ s ⋙ P' ⋙ K') V := fun M a ha => by
  obtain ⟨η, rfl⟩ := (hε _).2 a
  have key := (Tori.bijective_map_comp_iff P' (hκ ε hε) _).2
    (hθ η ((Tori.bijective_map_comp_iff P hε η).1 ha))
  refine fun Z => Eq.mp (congrArg Function.Bijective (funext fun φ => ?_)) (key Z)
  have hn := κ.inv.naturality η
  simp only [Functor.comp_map] at hn
  simp [reassoc_of% hn]

/-- **Objects with a couniversal arrow** for a functor `S`, when a square relates `S` to functors
with couniversal arrows, as tensor products with an object that has a dual. -/
theorem exists_couniversal_of_square {S : D ⥤ E} {K : D ⥤ D} {K₁ : E ⥤ E} (κ : K ⋙ S ≅ S ⋙ K₁)
    {V N : D} {ε : K.obj N ⟶ V} (hε : ∀ Z, Function.Bijective fun f : Z ⟶ N => K.map f ≫ ε)
    {y y' : E} {v : S.obj V ⟶ y} (hv : ∀ Z, Function.Bijective fun f : Z ⟶ V => S.map f ≫ v)
    {ε₁ : K₁.obj y' ⟶ y} (hε₁ : ∀ Z, Function.Bijective fun f : Z ⟶ y' => K₁.map f ≫ ε₁) :
    ∃ v' : S.obj N ⟶ y', ∀ Z, Function.Bijective fun f : Z ⟶ N => S.map f ≫ v' := by
  obtain ⟨v', hv'⟩ := (hε₁ _).2 (κ.inv.app N ≫ S.map ε ≫ v)
  refine ⟨v', (Tori.bijective_map_comp_iff S hε₁ v').1 fun Z => ?_⟩
  refine Eq.mp (congrArg Function.Bijective (funext fun φ => ?_))
    ((κ.app Z).homFromEquiv.bijective.comp ((hv _).comp (hε Z)))
  have hn := κ.inv.naturality φ
  simp only [Functor.comp_map] at hn
  simp only at hv'
  simp [hv', reassoc_of% hn]

section Monoidal

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable [MonoidalCategory C] [MonoidalCategory D]

/-- Tensor products with an object that has a dual have couniversal arrows. -/
theorem couniversal_tensorRight (Y Y' V : C) [ExactPairing Y Y'] :
    ∀ N, Function.Bijective fun f : N ⟶ V ⊗ Y' => (tensorRight Y).map f ≫
      (α_ V Y' Y).hom ≫ V ◁ ε_ Y Y' ≫ (ρ_ V).hom :=
  fun N => (tensorRightHomEquiv N Y Y' V).symm.bijective

/-- **Monoidal functors keep the couniversal arrows** of tensor products with an object that has a
dual. -/
theorem keepsCouniversal_commTensorRight (F : C ⥤ D) [F.Monoidal] (Y Y' V : C)
    [ExactPairing Y Y'] : KeepsCounits (Functor.Monoidal.commTensorRight F Y).symm V := by
  let _ := mapExactPairing F Y Y'
  refine keepsCouniversal_of_one (couniversal_tensorRight Y Y' V) fun N => ?_
  refine Eq.mp (congrArg Function.Bijective (funext fun f => ?_))
    ((couniversal_tensorRight (F.obj Y) (F.obj Y') (F.obj V) N).comp
      (μIso F V Y').symm.homToEquiv.bijective)
  have h : ε_ (F.obj Y) (F.obj Y') = μ F Y' Y ≫ F.map (ε_ Y Y') ≫ η F := rfl
  have h' : (commTensorRight F Y).symm.inv.app (V ⊗ Y') = μ F (V ⊗ Y') Y := rfl
  simp only [h, h', Function.comp_apply, Iso.homToEquiv_apply, Iso.symm_hom, μIso_inv,
    Functor.map_comp, map_associator, map_whiskerLeft, map_rightUnitor, Category.assoc,
    MonoidalCategory.whiskerLeft_comp, μ_δ_assoc]
  rfl

end Monoidal

/-- **Couniversal arrows along equivalences.** -/
theorem couniversal_iff_of_equivalences {Φ : C ⥤ D} {Φ' : C' ⥤ D'} {K : C ⥤ C'} {L : D ⥤ D'}
    [K.IsEquivalence] [L.Full] [L.Faithful] (κ : K ⋙ Φ' ≅ Φ ⋙ L) {M : C} {V : D}
    (a : Φ.obj M ⟶ V) :
    (∀ N, Function.Bijective fun f : N ⟶ K.obj M => Φ'.map f ≫ κ.hom.app M ≫ L.map a) ↔
      ∀ N, Function.Bijective fun f : N ⟶ M => Φ.map f ≫ a := by
  have key (N : C) : (fun f : K.obj N ⟶ K.obj M => Φ'.map f ≫ κ.hom.app M ≫ L.map a) ∘
      (fun f : N ⟶ M => K.map f) =
        ((κ.app N).symm.homFromEquiv ∘ fun f : Φ.obj N ⟶ V => L.map f) ∘
          fun f : N ⟶ M => Φ.map f ≫ a := by
    funext f
    have hn := κ.hom.naturality f
    simp only [Functor.comp_map] at hn
    simp [reassoc_of% hn]
  have h (N : C) : Function.Bijective (fun f : K.obj N ⟶ K.obj M =>
      Φ'.map f ≫ κ.hom.app M ≫ L.map a) ↔ Function.Bijective fun f : N ⟶ M => Φ.map f ≫ a := by
    rw [← Function.Bijective.of_comp_iff _ (⟨K.map_injective, K.map_surjective⟩ :
      Function.Bijective fun f : N ⟶ M => K.map f), key]
    exact Function.Bijective.of_comp_iff' ((Equiv.bijective _).comp
      ⟨L.map_injective, L.map_surjective⟩) _
  refine ⟨fun h' N => (h N).1 (h' _), fun h' N => ?_⟩
  let i := K.objObjPreimageIso N
  refine (Function.Bijective.of_comp_iff' (Φ'.mapIso i).symm.homFromEquiv.bijective _).1 ?_
  refine Eq.mp (congrArg Function.Bijective (funext fun f => ?_))
    (((h _).2 (h' (K.objPreimage N))).comp i.symm.homFromEquiv.bijective)
  simp

/-- **Squares that keep couniversal arrows, along equivalences.** -/
theorem exists_keepsCouniversal_of_equivalences {L : C ⥤ D} [L.IsEquivalence] {L' : C' ⥤ D'}
    [L'.IsEquivalence] {t : C ⥤ C'} {t' : D ⥤ D'} (τ : L ⋙ t' ≅ t ⋙ L') {O : D ⥤ D} {O' : D' ⥤ D'}
    {θ : O ⋙ t' ≅ t' ⋙ O'} (hθ : ∀ V, KeepsCounits θ V) {K : C ⥤ C} (i : L ⋙ O ≅ K ⋙ L)
    {K' : C' ⥤ C'} (i' : L' ⋙ O' ≅ K' ⋙ L') :
    ∃ κ : K ⋙ t ≅ t ⋙ K', ∀ V, KeepsCounits κ V := by
  let κ : K ⋙ t ≅ t ⋙ K' := Functor.fullyFaithfulCancelRight L' <|
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft K τ.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i.symm t' ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft L θ ≪≫ (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight τ O' ≪≫ Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft t i' ≪≫ (Functor.associator _ _ _).symm
  refine ⟨κ, fun V M a ha => (couniversal_iff_of_equivalences i' _).1 fun N => ?_⟩
  have hκ : L'.map (κ.inv.app M) = i'.inv.app (t.obj M) ≫ O'.map (τ.inv.app M) ≫
      θ.inv.app (L.obj M) ≫ t'.map (i.hom.app M) ≫ τ.hom.app (K.obj M) := by
    simp [κ]
  refine Eq.mp (congrArg Function.Bijective (funext fun f => ?_))
    ((τ.app V).homToEquiv.bijective.comp
      ((hθ _ _ ((couniversal_iff_of_equivalences i a).2 ha) N).comp
        (τ.app M).symm.homToEquiv.bijective))
  have hn := τ.hom.naturality a
  simp only [Functor.comp_map] at hn
  simp [hκ, hn]

end SatakeTheory.CoarseFunctor
