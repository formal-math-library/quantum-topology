import Canon.Lemmas.SatakeTheory.Unique.OneLabelTransport
import Canon.Lemmas.SatakeTheory.Unique.StepSections

/-!
# The regular object of a one-label functor

A one-label functor has a regular object: the universal object over one label with maps from the
values of the functor at representations, one for each element of the dual, whose products are such
maps.  A map of one-label functors gives one of their regular objects, over all tuples.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main definitions and results

* `SatakeTheory.OneLabelFunctor.IsCone`: maps from the values of a functor to an algebra.
* `SatakeTheory.OneLabelFunctor.IsRegularCone`: the universal ones.
* `SatakeTheory.OneLabelFunctor.IsRegularCone.existsUnique_natTrans` and
  `SatakeTheory.OneLabelFunctor.IsRegularCone.exists_iso`: the maps over all tuples.
-/

universe w v v' u u' v₁ u₁ t

open CategoryTheory MonoidalCategory Opposite InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u} [Category.{v} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} (F : OneLabelFunctor C P) {D : Cᵒᵖ ⥤ Type t}
  (m : ∀ {V W : C}, D.obj (op V) → D.obj (op W) → D.obj (op (V ⊗ W)))
  (H : FactorisationOperad.{w} ⥤ 𝒳)

/-- Maps from the values of a one-label functor to the value of a section at one label, one for each
element of a presheaf, natural and multiplicative. -/
structure IsCone (κ : ∀ {V : C}, D.obj (op V) → (F.toFunctor.obj V ⟶ H.obj (steps 1))) : Prop where
  isHomLift {V : C} (ξ : D.obj (op V)) : P.IsHomLift (𝟙 (steps 1)) (κ ξ)
  map_comp {V W : C} (f : V ⟶ W) (ξ : D.obj (op W)) :
    F.toFunctor.map f ≫ κ ξ = κ (D.map f.op ξ)
  pair_comp {V W : C} (ξ : D.obj (op V)) (η : D.obj (op W)) (s : F.pair V W ⟶ H.obj (steps 2))
    [P.IsHomLift (𝟙 (steps 2)) s] (h₀ : s ≫ H.map (singleStep 0) = F.fst V W ≫ κ ξ)
    (h₁ : s ≫ H.map (singleStep 1) = F.snd V W ≫ κ η) :
    s ≫ H.map convolvePair = F.mul V W ≫ κ (m ξ η)

/-- The value of a section at one label is the regular object of a one-label functor when natural
families of maps from its values are maps from this object, and maps from products of this object
are known from the pairs of values. -/
structure IsRegularCone (κ : ∀ {V : C}, D.obj (op V) → (F.toFunctor.obj V ⟶ H.obj (steps 1))) :
    Prop extends F.IsCone m H κ where
  existsUnique_desc {z : 𝒳} (hz : P.obj z = steps 1)
    (d : ∀ {V : C}, D.obj (op V) → (F.toFunctor.obj V ⟶ z))
    (hd : ∀ {V : C} (ξ : D.obj (op V)), P.IsHomLift (𝟙 (steps 1)) (d ξ))
    (hn : ∀ {V W : C} (f : V ⟶ W) (ξ : D.obj (op W)),
      F.toFunctor.map f ≫ d ξ = d (D.map f.op ξ)) :
    ∃! χ : H.obj (steps 1) ⟶ z, P.IsHomLift (𝟙 (steps 1)) χ ∧
      ∀ {V : C} (ξ : D.obj (op V)), κ ξ ≫ χ = d ξ
  pair_ext {z : 𝒳} {χ χ' : H.obj (steps 2) ⟶ z} (hχ : P.IsHomLift convolvePair χ)
    (hχ' : P.IsHomLift convolvePair χ') (h : ∀ {V W : C} (ξ : D.obj (op V)) (η : D.obj (op W))
      (s : F.pair V W ⟶ H.obj (steps 2)), P.IsHomLift (𝟙 (steps 2)) s →
        s ≫ H.map (singleStep 0) = F.fst V W ≫ κ ξ →
          s ≫ H.map (singleStep 1) = F.snd V W ≫ κ η → s ≫ χ = s ≫ χ') : χ = χ'

variable {F} {G : OneLabelFunctor C P} {m} {H} {H' : FactorisationOperad.{w} ⥤ 𝒳}
  {κ : ∀ {V : C}, D.obj (op V) → (F.toFunctor.obj V ⟶ H.obj (steps 1))}
  {κ' : ∀ {V : C}, D.obj (op V) → (G.toFunctor.obj V ⟶ H'.obj (steps 1))}
  (hP : HasTuples P) (hH : IsExteriorSection P H) (hH' : IsExteriorSection P H')
  (hκ : F.IsRegularCone m H κ) (hκ' : G.IsCone m H' κ') {e : F.toFunctor ⟶ G.toFunctor}
  (he : ∀ V, P.IsHomLift (𝟙 (steps 1)) (e.app V))
  (hmul : ∀ (V W : C) (h : F.pair V W ⟶ G.pair V W) [P.IsHomLift (𝟙 (steps 2)) h],
    h ≫ G.fst V W = F.fst V W ≫ e.app V → h ≫ G.snd V W = F.snd V W ≫ e.app W →
      h ≫ G.mul V W = F.mul V W ≫ e.app (V ⊗ W))

include hP hH hH' hκ hκ' he hmul

/-- **A map of one-label functors gives one of their regular objects**, which respects products. -/
theorem IsRegularCone.exists_map : ∃ e₁ : H.obj (steps 1) ⟶ H'.obj (steps 1),
    P.IsHomLift (𝟙 (steps 1)) e₁ ∧ (∀ {V : C} (ξ : D.obj (op V)), κ ξ ≫ e₁ = e.app V ≫ κ' ξ) ∧
      ∀ t : H.obj (steps 2) ⟶ H'.obj (steps 2), P.IsHomLift (𝟙 (steps 2)) t →
        (∀ i, t ≫ H'.map (singleStep i) = H.map (singleStep i) ≫ e₁) →
          t ≫ H'.map convolvePair = H.map convolvePair ≫ e₁ := by
  have hκl := fun {V : C} (ξ : D.obj (op V)) => hκ.isHomLift ξ
  have hκl' := fun {V : C} (ξ : D.obj (op V)) => hκ'.isHomLift ξ
  have h₁ := hH'.isHomLift_map (𝟙 (steps 1))
  obtain ⟨e₁, ⟨he₁, hκe⟩, -⟩ := hκ.existsUnique_desc (IsHomLift.domain_eq P (𝟙 (steps 1))
    (H'.map (𝟙 (steps 1)))) (fun {V} ξ => e.app V ≫ κ' ξ) (fun ξ => inferInstance) fun f ξ => by
      rw [e.naturality_assoc, hκ'.map_comp]
  refine ⟨e₁, he₁, hκe, fun t ht hte => ?_⟩
  have hc := hH.isHomLift_map convolvePair
  have hc' := hH'.isHomLift_map convolvePair
  refine hκ.pair_ext inferInstance inferInstance fun {V W} ξ η s hs h₀ h₁ => ?_
  obtain ⟨h, hh, hh₀, hh₁⟩ := F.exists_pairMap G hP (e.app V) (e.app W)
  have hl₀ : P.IsHomLift (singleStep 0) (G.fst V W) :=
    firstSteps_one ▸ (G.isStronglyCocartesian_fst V W).toIsHomLift
  have hl₁ : P.IsHomLift (singleStep 1) (G.snd V W) :=
    lastSteps_one ▸ (G.isStronglyCocartesian_snd V W).toIsHomLift
  obtain ⟨t', ⟨ht', ht⟩, -⟩ := hH'.existsUnique_steps hP.hasMembers (𝟙 (steps 2))
    (IsHomLift.domain_eq P (singleStep 0) (G.fst V W))
    (Fin.cons (G.fst V W ≫ κ' ξ) (Fin.cons (G.snd V W ≫ κ' η) finZeroElim))
    (Fin.forall_fin_two.2 ⟨inferInstanceAs (P.IsHomLift (𝟙 _ ≫ singleStep 0) (G.fst V W ≫ κ' ξ)),
      inferInstanceAs (P.IsHomLift (𝟙 _ ≫ singleStep 1) (G.snd V W ≫ κ' η))⟩)
  have ht₀ : t' ≫ H'.map (singleStep 0) = G.fst V W ≫ κ' ξ := ht 0
  have ht₁ : t' ≫ H'.map (singleStep 1) = G.snd V W ≫ κ' η := ht 1
  have est : s ≫ t = h ≫ t' := by
    have hs' := fun i : Fin 2 => hH'.isHomLift_map (singleStep i)
    refine (hH'.existsUnique_steps hP.hasMembers (𝟙 (steps 2)) (IsHomLift.domain_eq P (𝟙 _) s)
      (fun i => h ≫ t' ≫ H'.map (singleStep i)) fun i => inferInstance).unique
        ⟨inferInstance, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
          ⟨inferInstance, fun i => Category.assoc _ _ _⟩
    · rw [Category.assoc, hte, reassoc_of% h₀, hκe, ht₀, reassoc_of% hh₀]
    · rw [Category.assoc, hte, reassoc_of% h₁, hκe, ht₁, reassoc_of% hh₁]
  rw [reassoc_of% est, hκ'.pair_comp ξ η t' ht₀ ht₁, reassoc_of% hmul V W h hh₀ hh₁, ← hκe,
    reassoc_of% hκ.pair_comp ξ η s h₀ h₁]

omit hP hH hH' hκ' he hmul in
/-- Maps from the regular object are known on the values of the functor. -/
theorem IsRegularCone.hom_ext {z : 𝒳} {χ χ' : H.obj (steps 1) ⟶ z}
    (hχ : P.IsHomLift (𝟙 (steps 1)) χ) (hχ' : P.IsHomLift (𝟙 (steps 1)) χ')
    (h : ∀ {V : C} (ξ : D.obj (op V)), κ ξ ≫ χ = κ ξ ≫ χ') : χ = χ' := by
  have hκl := fun {V : C} (ξ : D.obj (op V)) => hκ.isHomLift ξ
  exact (hκ.existsUnique_desc (IsHomLift.codomain_eq P (𝟙 (steps 1)) χ) (fun {V} ξ => κ ξ ≫ χ')
    (fun ξ => inferInstance) fun f ξ => by rw [← Category.assoc, hκ.map_comp]).unique ⟨hχ, h⟩
      ⟨hχ', fun _ => rfl⟩

section Strata

open Limits Pretriangulated

variable {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {S : Stratification 𝒯} {M : S.Realisation P} {𝒥 𝒩 : ∀ X, ObjectProperty (𝒯 X)}
  (h : S.IsSeparated 𝒥 𝒩 IsSeparate) (hc : M.IsCovered H joinLabels 𝒥 𝒩 IsSeparate)

include h hc

/-- **A map of one-label functors gives one of their regular objects over all tuples.** -/
theorem IsRegularCone.existsUnique_natTrans (hc' : M.IsLocal H' 𝒩 IsSeparate) :
    ∃! β : H ⟶ H', (∀ X, P.IsHomLift (𝟙 X) (β.app X)) ∧
      ∀ {V : C} (ξ : D.obj (op V)), κ ξ ≫ β.app (steps 1) = e.app V ≫ κ' ξ := by
  obtain ⟨e₁, he₁, hκe, hmul₁⟩ := hκ.exists_map hP hH hH' hκ' he hmul
  obtain ⟨β, ⟨hβ, rfl⟩, hu⟩ := hH.existsUnique_natTrans hP.hasMembers hH' he₁ hmul₁ h hc hc'
  exact ⟨β, ⟨hβ, hκe⟩, fun β' ⟨hβ', h'⟩ => hu β' ⟨hβ', hκ.hom_ext (hβ' _) he₁ fun ξ =>
    (h' ξ).trans (hκe ξ).symm⟩⟩

omit hH' hκ' he hmul in
/-- A transformation of the regular object that keeps the values of the functor is the identity. -/
theorem IsRegularCone.eq_id {β : H ⟶ H} (hβ : ∀ X, P.IsHomLift (𝟙 X) (β.app X))
    (hβκ : ∀ {V : C} (ξ : D.obj (op V)), κ ξ ≫ β.app (steps 1) = κ ξ) : β = 𝟙 H := by
  have hid := fun X => IsHomLift.id (IsHomLift.domain_eq P (𝟙 X) (β.app X))
  exact hH.natTrans_ext hP.hasMembers hH h hc hc.toIsLocal hβ hid
    (hκ.hom_ext (hβ _) (hid _) fun ξ => (hβκ ξ).trans (Category.comp_id _).symm)

omit he hmul hκ' in
/-- **Isomorphic one-label functors have isomorphic regular objects over all tuples.** -/
theorem IsRegularCone.exists_iso (hκ' : G.IsRegularCone m H' κ')
    (hc' : M.IsCovered H' joinLabels 𝒥 𝒩 IsSeparate) (e : F.toFunctor ≅ G.toFunctor)
    (he : ∀ V, P.IsHomLift (𝟙 (steps 1)) (e.hom.app V))
    (hmul : ∀ (V W : C) (h : F.pair V W ⟶ G.pair V W) [P.IsHomLift (𝟙 (steps 2)) h],
      h ≫ G.fst V W = F.fst V W ≫ e.hom.app V → h ≫ G.snd V W = F.snd V W ≫ e.hom.app W →
        h ≫ G.mul V W = F.mul V W ≫ e.hom.app (V ⊗ W)) :
    ∃ β : H ≅ H', (∀ X, P.IsHomLift (𝟙 X) (β.hom.app X)) ∧
      ∀ {V : C} (ξ : D.obj (op V)), κ ξ ≫ β.hom.app (steps 1) = e.hom.app V ≫ κ' ξ := by
  have he' : ∀ V, P.IsHomLift (𝟙 (steps 1)) (e.inv.app V) := fun V =>
    have : P.IsHomLift (𝟙 (steps 1)) (e.app V).hom := he V
    IsHomLift.lift_id_inv P (steps 1) (e.app V)
  obtain ⟨β, ⟨hβ, hβκ⟩, -⟩ := hκ.existsUnique_natTrans hP hH hH' hκ'.toIsCone he hmul h hc
    hc'.toIsLocal
  obtain ⟨γ, ⟨hγ, hγκ⟩, -⟩ := hκ'.existsUnique_natTrans hP hH' hH hκ.toIsCone he'
    (fun V W x _ h₀ h₁ => by
      obtain ⟨y, hy, hy₀, hy₁⟩ := F.exists_pairMap G hP (e.hom.app V) (e.hom.app W)
      have hxy : x ≫ y = 𝟙 _ := OneLabelFunctor.pair_ext hP (by simp [hy₀, reassoc_of% h₀])
        (by simp [hy₁, reassoc_of% h₁])
      rw [← cancel_mono (e.hom.app (V ⊗ W)), Category.assoc, ← hmul V W y hy₀ hy₁,
        reassoc_of% hxy]
      simp) h hc' hc.toIsLocal
  exact ⟨⟨β, γ,
    hκ.eq_id hP hH h hc (β := β ≫ γ) (fun X => by dsimp; infer_instance) fun ξ => by
      simp [reassoc_of% hβκ, hγκ],
    hκ'.eq_id hP hH' h hc' (β := γ ≫ β) (fun X => by dsimp; infer_instance) fun ξ => by
      simp [reassoc_of% hγκ, hβκ]⟩, hβ, hβκ⟩

end Strata

end SatakeTheory.OneLabelFunctor
