import Canon.Lemmas.MainEquivalence.Local.DiagonalObjects

/-!
# Universal arrows and exact functors

Let all maps from an object `O` to an object `T` and to its inverse shift go through one map, in the
first case uniquely.  An exact functor that agrees on objects with a fully faithful one does not
kill this map: else the target would be a retract of the cone, which has no maps to it.

## Main results

* `SatakeTheory.MainEquivalence.exists_iso_comp_eq`: universal arrows are unique.
* `SatakeTheory.MainEquivalence.map_ne_zero_of_universal`: exact functors.
* `SatakeTheory.MainEquivalence.isDiagonal_of_bijective_map`: objects over two labels whose maps are
  seen on the diagonal.
-/

universe w v v' u u'

open CategoryTheory Limits Pretriangulated LanglandsStatement FactorisationOperad

namespace SatakeTheory.MainEquivalence

/-- Nonzero endomorphisms are invertible if they are so before a full functor. -/
theorem isIso_of_iso_obj {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C]
    [HasZeroMorphisms D] {E : C ⥤ D} [E.Full] {B : C}
    (hB : ∀ f : B ⟶ B, f ≠ 0 → IsIso f) {A : D} (i : A ≅ E.obj B) {f : A ⟶ A} (hf : f ≠ 0) :
    IsIso f := by
  obtain ⟨g, hg⟩ := E.map_surjective (i.inv ≫ f ≫ i.hom)
  have h : f = i.hom ≫ E.map g ≫ i.inv := by simp [hg]
  have := hB g fun h₀ => hf (by simp [h, h₀])
  exact h ▸ inferInstance

section

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {T T' : C}
  (hT : ∀ G, Function.Bijective (F.map : (T ⟶ G) → _))
  (hT' : ∀ G, Function.Bijective (F.map : (T' ⟶ G) → _))

include hT hT'

/-- Objects whose maps are seen by a functor are isomorphic if their images are. -/
theorem exists_iso_map_eq (i : F.obj T ≅ F.obj T') : ∃ j : T ≅ T', F.map j.hom = i.hom := by
  obtain ⟨a, ha⟩ := (hT T').2 i.hom
  obtain ⟨b, hb⟩ := (hT' T).2 i.inv
  exact ⟨⟨a, b, (hT T).1 (by simp [ha, hb]), (hT' T').1 (by simp [ha, hb])⟩, ha⟩

/-- **Universal arrows are unique**: let the maps out of `T` and `T'` be seen by a functor, with
isomorphic images whose nonzero endomorphisms are invertible.  If all maps from `O` to `T` go
through `τ`, each nonzero map from `O` to `T'` is isomorphic to `τ`. -/
theorem exists_iso_comp_eq [HasZeroMorphisms C] [HasZeroMorphisms D] [F.PreservesZeroMorphisms]
    (i : F.obj T ≅ F.obj T') (hi : ∀ f : F.obj T ⟶ F.obj T, f ≠ 0 → IsIso f) {O : C} {τ : O ⟶ T}
    (hτ : Function.Surjective fun f : T ⟶ T => τ ≫ f) {τ' : O ⟶ T'} (h : τ' ≠ 0) :
    ∃ w : T ≅ T', τ ≫ w.hom = τ' := by
  obtain ⟨v, -⟩ := exists_iso_map_eq hT hT' i
  obtain ⟨a, ha⟩ := hτ (τ' ≫ v.inv)
  have ha' : τ ≫ a ≫ v.hom = τ' := by simp [reassoc_of% (show τ ≫ a = τ' ≫ v.inv from ha)]
  have := hi (F.map a) fun h₀ => h (by
    rw [← ha', (hT _).1 (h₀.trans (F.map_zero _ _).symm), zero_comp, comp_zero])
  obtain ⟨b, hb⟩ := exists_iso_map_eq hT hT (asIso (F.map a))
  exact ⟨b ≪≫ v, by rw [Iso.trans_hom, (hT _).1 hb, ha']⟩

end

section

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- **Universal arrows are not killed** by an exact functor that agrees on objects with a fully
faithful one. -/
theorem map_ne_zero_of_universal {Ψ E : C ⥤ D} (hΨ : IsExactFunctor Ψ) [E.Full] [E.Faithful]
    (e : ∀ M, Nonempty (Ψ.obj M ≅ E.obj M)) {O T : C} {τ : O ⟶ T} (hT : ¬ IsZero T)
    (h₀ : ∀ f : T ⟶ T, τ ≫ f = 0 → f = 0)
    (h₁ : Function.Surjective fun g : T ⟶ T⟦(-1 : ℤ)⟧ => τ ≫ g) : Ψ.map τ ≠ 0 := fun h => by
  obtain ⟨Q, c, δ, hQ⟩ := distinguished_cocone_triangle τ
  -- the target is a retract of the cone
  obtain ⟨δ', hQ'⟩ := hΨ _ hQ
  obtain ⟨r, hr⟩ : ∃ r : Ψ.obj Q ⟶ Ψ.obj T, 𝟙 _ = Ψ.map c ≫ r :=
    Triangle.yoneda_exact₂ _ hQ' _ ((Category.comp_id _).trans h)
  obtain ⟨a⟩ := e T
  obtain ⟨b⟩ := e Q
  have hir : E.preimage (a.inv ≫ Ψ.map c ≫ b.hom) ≫ E.preimage (b.inv ≫ r ≫ a.hom) = 𝟙 T :=
    E.map_injective (by simp [← reassoc_of% hr])
  -- but it receives no maps from there
  suffices hz : ∀ ρ : Q ⟶ T, ρ = 0 from
    hT ((IsZero.iff_id_eq_zero _).2 (by rw [← hir, hz (E.preimage (b.inv ≫ _)), comp_zero]))
  intro ρ
  have hc : τ ≫ c = 0 := comp_distTriang_mor_zero₁₂ _ hQ
  have hδ : δ ≫ τ⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hQ
  obtain ⟨s, rfl⟩ : ∃ s : O⟦(1 : ℤ)⟧ ⟶ T, ρ = δ ≫ s :=
    Triangle.yoneda_exact₃ _ hQ ρ (h₀ (c ≫ ρ) (by rw [reassoc_of% hc, zero_comp]))
  let adj : shiftFunctor C (1 : ℤ) ⊣ shiftFunctor C (-1 : ℤ) := (shiftEquiv C (1 : ℤ)).toAdjunction
  obtain ⟨g, hg⟩ := h₁ (adj.homEquiv _ _ s)
  have hs : s = τ⟦(1 : ℤ)⟧' ≫ (adj.homEquiv _ _).symm g :=
    ((adj.homEquiv _ _).symm_apply_apply s).symm.trans
      ((congrArg _ hg.symm).trans (adj.homEquiv_naturality_left_symm τ g))
  rw [hs, reassoc_of% hδ, zero_comp]

end

variable {𝒯 : FactorisationOperad.{w} → Type u} [∀ X, Category.{v} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y}

/-- **Objects whose maps are seen on the diagonal** are supported there. -/
theorem isDiagonal_of_bijective_map (h : HasColourStrata T) {G : 𝒯 (single twoLabels)}
    (hG : ∀ N, Function.Bijective ((T (mergeLabels 1)).map : (G ⟶ N) → _)) : IsDiagonal T G := by
  obtain ⟨L, adj, -, -, hL⟩ := exists_diagonalFunctor h
  have : IsIso (adj.counit.app G) := isIso_of_coyoneda_map_bijective _ fun N => by
    have e : (fun f : G ⟶ N => adj.counit.app G ≫ f) =
        (adj.homEquiv _ _).symm ∘ (T (mergeLabels 1)).map :=
      funext fun f => by simp [adj.homEquiv_counit]
    exact e ▸ (adj.homEquiv _ _).symm.bijective.comp (hG N)
  exact fun _ _ _ _ hr hC => (hL _ hr hC).of_iso ((T _).mapIso (asIso (adj.counit.app G)).symm)

end SatakeTheory.MainEquivalence
