import Canon.Lemmas.CategoryTheory.FiberedCategory.UniversalAlongAdjunction
import Canon.Lemmas.SatakeTheory.Existence.Duals.FullFunctor
import Canon.Lemmas.SatakeTheory.Existence.Duals.PureJoins
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.TransportedFinal

/-!
# Purity of joins of values, seen through a functor

Let the values of a functor of one label belong to a class of objects in which joined units can be
dropped, and let the objects over a colour be those of a model of the fibre there.  Joins of values
are pure in a category in which the objects of the model are seen, along a class on which this
functor is fully faithful, as soon as joins of units are.

## Main results

* `SatakeTheory.exists_fiberFunctor`: a model of a fibre and the objects of a class.
* `SatakeTheory.OneLabelFunctor.IsValueJoin.isPure_map`: joins of values.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

/-- **The objects of a class over an object of the base** are objects of a model of the fibre. -/
theorem exists_fiberFunctor {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
    {A : Type u₃} [Category.{v₃} A] {R : FactorisationOperad.{w}} {ι : A ⥤ 𝒳}
    (h : P.IsFibreModel R ι) (𝒬 : ObjectProperty 𝒳) :
    ∃ κ : (𝒬.ι ⋙ P).Fiber R ⥤ A, κ.Full ∧ κ.Faithful ∧ ∀ x, x.1.obj = ι.obj (κ.obj x) := by
  choose κ hκ using fun x : (𝒬.ι ⋙ P).Fiber R => h.exists_obj_eq x.1.obj x.2
  have hl {a a' b b' : 𝒳} (ha : a' = a) (hb : b = b') (g : a ⟶ b) (hg : P.IsHomLift (𝟙 R) g) :
      P.IsHomLift (𝟙 R) (eqToHom ha ≫ g ≫ eqToHom hb) := by
    subst ha hb
    simpa using hg
  choose m hm using fun {x y : (𝒬.ι ⋙ P).Fiber R} (f : x ⟶ y) =>
    h.exists_map_eq _ (hl (hκ x).symm (hκ y) f.1.hom (isHomLift_ι_comp_iff.1 f.2))
  refine ⟨{ obj := κ, map := m, map_id := fun x => h.map_injective ?_,
            map_comp := fun f g => h.map_injective ?_ }, ⟨fun {x y} f => ?_⟩,
    ⟨fun {x y f g} e => ?_⟩, hκ⟩
  · rw [hm, CategoryTheory.Functor.map_id]
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (by simp)
  · rw [hm, Functor.map_comp, hm, hm]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact congrArg (_ ≫ ·) (Category.assoc f.1.hom g.1.hom _)
  · have hf := hl (hκ x) (hκ y).symm (ι.map f) (h.isHomLift f)
    refine ⟨⟨𝒬.homMk (eqToHom (hκ x) ≫ ι.map f ≫ eqToHom (hκ y).symm), isHomLift_ι_comp_iff.2 hf⟩,
      h.map_injective ?_⟩
    rw [hm]
    simp
  · have h' := (hm f).symm.trans ((congrArg ι.map e).trans (hm g))
    exact Subtype.ext (𝒬.hom_ext ((cancel_mono _).1 ((cancel_epi _).1 h')))

namespace OneLabelFunctor

variable {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}} {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] {F : OneLabelFunctor C P} {hP : HasTuples P}
  {c : FactorisationColour.{w}} (hc : c.isHecke = true) {A : Type u₃} [Category.{v₃} A] {ι : A ⥤ 𝒳}
  (hι : P.IsFibreModel (single c) ι) {𝒬 : ObjectProperty 𝒳} {𝒵 : ObjectProperty A}
  [𝒵.IsClosedUnderIsomorphisms] {R : A → A → Prop} {B : Type u₄} [Category.{v₄} B] (Ψ : A ⥤ B)
  {𝒵' : ObjectProperty B} {R' : B → B → Prop}

include hc hι in
/-- **Purity of joins of values, seen through a functor** `Ψ` on a model of the fibre: joins of
values are seen as pure objects when joins of units are. -/
theorem IsValueJoin.isPure_map [RightRigidCategory C] [LeftRigidCategory C]
    (h𝒬 : IsTupleClass P 𝒬) (hF : ∀ V, 𝒬 (F.toFunctor.obj V)) (hu : F.KeepsUnitsIn 𝒬 hP)
    (hu' : F.KeepsUnitsFirst hP)
    (hmem : ∀ {N J : A} {V : C} {j : c.Label} {i : F.add hP (ι.obj N) V ⟶ ι.obj J},
      P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) i → 𝒵 N → 𝒵 J)
    (hrel : ∀ {N N' J J' : A} {V : C} {j : c.Label} {i : F.add hP (ι.obj N) V ⟶ ι.obj J}
      {i' : F.add hP (ι.obj N') V ⟶ ι.obj J'},
      P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) i →
        P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) i' → R N N' → R J J')
    (hΨ : ∀ M, 𝒵 M → 𝒬 (ι.obj M) → 𝒵' (Ψ.obj M))
    (hΨ' : ∀ M', 𝒵' M' → ∃ M, 𝒵 M ∧ 𝒬 (ι.obj M) ∧ Nonempty (Ψ.obj M ≅ M'))
    (hR : ∀ {G G' : A} {H H' : B}, 𝒵 G → 𝒵 G' → (Ψ.obj G ≅ H) → (Ψ.obj G' ≅ H') →
      (R' H H' ↔ R G G'))
    (hin : ∀ {M : A} (X : A), 𝒵 M → Function.Bijective (Ψ.map : (M ⟶ X) → _))
    (hout : ∀ {M : A} (X : A), 𝒵 M → Function.Bijective (Ψ.map : (X ⟶ M) → _))
    (h₀ : ∀ {m : ℕ} {f : steps m ⟶ single c} {J : A},
      F.IsValueJoin (fun _ => 𝟙_ C) f (ι.obj J) → IsPure 𝒵' R' (Ψ.obj J))
    {p : ℕ} {V : Fin p → C} {f : steps p ⟶ single c} {J : A}
    (hJ : F.IsValueJoin V f (ι.obj J)) : IsPure 𝒵' R' (Ψ.obj J) := by
  obtain ⟨κ, _, _, hκ⟩ := exists_fiberFunctor hι 𝒬
  let F' := F.full h𝒬 hF
  have hP' := h𝒬.hasTuples hP
  have h𝒬κ (x : (𝒬.ι ⋙ P).Fiber (single c)) : 𝒬 (ι.obj (κ.obj x)) := hκ x ▸ x.1.property
  -- every object of the class comes from the full subcategory
  have hex (M : A) (hM : 𝒬 (ι.obj M)) :
      ∃ x : (𝒬.ι ⋙ P).Fiber (single c), x.1.obj = ι.obj M ∧ Nonempty (κ.obj x ≅ M) := by
    have := hι.isHomLift (𝟙 M)
    let x : (𝒬.ι ⋙ P).Fiber (single c) :=
      ⟨⟨ι.obj M, hM⟩, IsHomLift.domain_eq P (𝟙 (single c)) (ι.map (𝟙 M))⟩
    obtain ⟨i, -⟩ := exists_iso_of_isFibreModel hι (eqToIso (hκ x).symm)
      (IsHomLift.eqToHom_codomain_lift_id (hκ x).symm x.2)
    exact ⟨x, rfl, ⟨i⟩⟩
  have hadd {N J : (𝒬.ι ⋙ P).Fiber (single c)} {V : C} {j : c.Label}
      {i : F'.add hP' N.1 V ⟶ J.1}
      (hi : (𝒬.ι ⋙ P).IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) i) :
      ∃ i' : F.add hP (ι.obj (κ.obj N)) V ⟶ ι.obj (κ.obj J),
        P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) i' := by
    rw [← hκ N, ← hκ J]
    obtain ⟨θ, hθ, -⟩ := exists_fullAdd (h𝒬 := h𝒬) (hF := hF) (hP := hP) hP' N.2 V
    have : IsIso θ :=
      Functor.IsStronglyCocartesian.isIso_of_base_isIso P (𝟙 (addStep (single c))) θ
    exact ⟨inv θ ≫ i.hom, isStronglyCocartesian_comp
      (.of_isIso P (𝟙 (addStep (single c))) (inv θ))
      ((h𝒬.isStronglyCocartesian_iff hP.hasImages).1 hi) (Category.id_comp _).symm⟩
  have hZ : KeepsPurity F' hP' hc (fun x => 𝒵 (κ.obj x)) fun x y => R (κ.obj x) (κ.obj y) :=
    ⟨fun hi => hmem (hadd hi).choose_spec,
      fun hi hi' => hrel (hadd hi).choose_spec (hadd hi').choose_spec⟩
  have hΦ (N : (𝒬.ι ⋙ P).Fiber (single c)) : IsPure 𝒵' R' ((κ ⋙ Ψ).obj N) ↔
      IsPure (fun x => 𝒵 (κ.obj x)) (fun x y => R (κ.obj x) (κ.obj y)) N := by
    refine isPure_map_iff (fun M hM => hΨ _ hM (h𝒬κ M)) (fun M' hM' => ?_) (fun hG hG' => hR hG hG')
      (fun hM _ => (hin _ hM).comp ((Functor.FullyFaithful.ofFullyFaithful κ).map_bijective _ _))
      fun hM => (hout _ hM).comp ((Functor.FullyFaithful.ofFullyFaithful κ).map_bijective _ _)
    obtain ⟨M, hM, hQ, ⟨e⟩⟩ := hΨ' M' hM'
    obtain ⟨x, -, ⟨i⟩⟩ := hex M hQ
    exact ⟨x, 𝒵.prop_of_iso i.symm hM, ⟨Ψ.mapIso i ≪≫ e⟩⟩
  obtain ⟨x, hx, ⟨i⟩⟩ := hex J (hJ.mem h𝒬 hF)
  refine IsPure.of_iso (Ψ.mapIso i) ((hΦ x).2 ?_)
  refine IsValueJoin.isPure hZ (KeepsUnitsIn.full hP' hu) (KeepsUnitsFirst.full hP' hu')
    (fun {m f J} hJ => (hΦ J).1 (h₀ (f := f) ?_)) (V := V) (f := f)
      ((isValueJoin_full_iff hP.hasImages).2 (hx ▸ hJ))
  exact hκ J ▸ (isValueJoin_full_iff hP.hasImages).1 hJ

end OneLabelFunctor

end SatakeTheory
