import Canon.Lemmas.MainEquivalence.Reducible.MapsFromWords
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Words as multiples of one object

A functor `S` with adjoints on both sides reads the objects of a category as sheaves, and words have
sheaves.  Suppose that the maps from words to an object, as maps from multiples of one sheaf, are
maps of sheaves in two ways: from the sheaf of the word to the reading of the object, and, for the
values of the right adjoint, from the multiple of the reading.  Then the readings of the objects
of words are multiples of one sheaf, compatibly with maps and further factors of words.

## Main results

* `SatakeTheory.MainEquivalence.exists_wordMultiples`: the readings are multiples of one sheaf.
* `SatakeTheory.MainEquivalence.exists_wordMultiples_of_iso`: the case where the reading of `e D` is
  a product of `D`.
-/

open CategoryTheory Function MonoidalCategory

namespace SatakeTheory.MainEquivalence

open WordMaps

variable {𝔚 𝒞 𝒮 : Type*} [Quiver 𝔚] [Category* 𝒞] [Category* 𝒮] [MonoidalCategory 𝒮] {e : 𝒮 ⥤ 𝒞}
  {S : 𝒞 ⥤ 𝒮} (adj : e ⊣ S) {R : 𝒮 ⥤ 𝒞} (adjR : S ⊣ R) {K : 𝔚 ⥤q 𝒮} {D : 𝒮}
  -- products with `V`
  {v : 𝔚 → 𝔚} {V : 𝒮} {V' : 𝒮 ⥤ 𝒮} (adjV : tensorLeft V ⊣ V') {W W' : 𝒞 ⥤ 𝒞} (adjW : W ⊣ W')
  (w : W ⋙ S ≅ S ⋙ tensorLeft V) {σ : S ⋙ V' ⟶ W' ⋙ S} [∀ T, Mono (σ.app T)]
  (hσ : ∀ {Y T : 𝒞} (g : W.obj Y ⟶ T), S.map (adjW.homEquiv _ _ g) =
    adjV.homEquiv _ _ (w.inv.app Y ≫ S.map g) ≫ σ.app T)
  {τ : ∀ a, V ⊗ K.obj a ⟶ K.obj (v a)}
  {μ : ∀ a, W.obj (e.obj (K.obj a ⊗ D)) ⟶ e.obj (K.obj (v a) ⊗ D)}
  (hμ : ∀ a, V ◁ adj.unit.app (K.obj a ⊗ D) ≫ w.inv.app _ ≫ S.map (μ a) =
    (α_ _ _ _).inv ≫ τ a ▷ D ≫ adj.unit.app (K.obj (v a) ⊗ D))
  -- the maps from words
  {A : WordMaps 𝔚 v W'} (φ : A.Map ((ofSheaves (𝟭 𝒮) (K ⋙q
    (tensorRight (S.obj (e.obj D))).toPrefunctor) adjV
      fun _ => (α_ _ _ _).inv ≫ τ _ ▷ _).comap S σ))
  (hφ : ∀ (a : 𝔚) (T : 𝒞), Bijective fun r : A.Hom a T => K.obj a ◁ adj.unit.app D ≫ φ.app r)
  (hφ' : ∀ (a : 𝔚) (Q : 𝒮), Bijective fun r : A.Hom a (R.obj Q) => φ.app r ≫ adjR.counit.app Q)

include hσ hμ hφ hφ' in
/-- **Words as multiples of one object**: the readings of the objects `e (K a ⊗ D)` are the products
of `K a` with the reading of `e D`. -/
theorem exists_wordMultiples : ∃ ω : ∀ a, S.obj (e.obj (K.obj a ⊗ D)) ≅ K.obj a ⊗ S.obj (e.obj D),
    (∀ {a b : 𝔚} (i : a ⟶ b),
      S.map (e.map (K.map i ▷ D)) ≫ (ω b).hom = (ω a).hom ≫ K.map i ▷ S.obj (e.obj D)) ∧
    ∀ a, S.map (μ a) ≫ (ω (v a)).hom = w.hom.app _ ≫ V ◁ (ω a).hom ≫ (α_ _ _ _).inv ≫
      τ a ▷ S.obj (e.obj D) := by
  let η (B : 𝒮) : B ⟶ S.obj (e.obj B) := adj.unit.app B
  have hη {B : 𝒮} {T : 𝒞} (f f' : e.obj B ⟶ T) (h : η B ≫ S.map f = η B ≫ S.map f') : f = f' := by
    rw [← (adj.homEquiv _ _).apply_eq_iff_eq, adj.homEquiv_unit, adj.homEquiv_unit]
    exact h
  have hη' {B B' : 𝒮} (f : B ⟶ B') : η B ≫ S.map (e.map f) = f ≫ η B' := adj.unit_naturality f
  -- the maps of sheaves
  let s {a : 𝔚} {T : 𝒞} (r : A.Hom a T) : K.obj a ⊗ S.obj (e.obj D) ⟶ S.obj T := φ.app r
  have hs {a : 𝔚} {T T' : 𝒞} (r : A.Hom a T) (f : T ⟶ T') : s (A.comp r f) = s r ≫ S.map f :=
    φ.app_comp r f
  have hs' {a b : 𝔚} (i : a ⟶ b) {T : 𝒞} (r : A.Hom b T) : s (A.map i r) = K.map i ▷ _ ≫ s r :=
    φ.app_map i r
  have hs'' {a : 𝔚} {T : 𝒞} (r : A.Hom (v a) T) : s (A.step r) =
      adjV.homEquiv _ _ (((α_ _ _ _).inv ≫ τ a ▷ _) ≫ s r) ≫ σ.app T := φ.app_step r
  -- the universal maps
  choose r hr using fun a => (hφ a (e.obj (K.obj a ⊗ D))).2 (η _)
  replace hr a : K.obj a ◁ η D ≫ s (r a) = η _ := hr a
  have inj {a T} {x x' : A.Hom a T} (h : K.obj a ◁ η D ≫ s x = K.obj a ◁ η D ≫ s x') : x = x' :=
    (hφ a T).1 h
  have key {a T} (x : A.Hom a T) : ∃ f : e.obj (K.obj a ⊗ D) ⟶ T, x = A.comp (r a) f := by
    refine ⟨(adj.homEquiv _ _).symm (K.obj a ◁ η D ≫ s x), inj ?_⟩
    rw [hs, reassoc_of% hr a]
    exact ((adj.homEquiv_unit ..).symm.trans ((adj.homEquiv _ _).apply_symm_apply _)).symm
  have hiso (a) : IsIso (s (r a)) := by
    refine isIso_of_coyoneda_map_bijective _ fun Q => ⟨fun ψ ψ' h => ?_, fun ψ => ?_⟩
    · obtain ⟨f, rfl⟩ := (adjR.homEquiv _ _).symm.surjective ψ
      obtain ⟨f', rfl⟩ := (adjR.homEquiv _ _).symm.surjective ψ'
      have h₁ : A.comp (r a) f = A.comp (r a) f' := (hφ' a Q).1 (by
        change s (A.comp (r a) f) ≫ _ = s (A.comp (r a) f') ≫ _
        rw [hs, hs, Category.assoc, Category.assoc]
        exact (congrArg (s (r a) ≫ ·) (adjR.homEquiv_counit ..)).symm.trans
          (h.trans (congrArg (s (r a) ≫ ·) (adjR.homEquiv_counit ..))))
      refine congrArg _ (hη f f' ?_)
      have h₂ := K.obj a ◁ η _ ≫= congrArg s h₁
      rwa [hs, hs, reassoc_of% hr a, reassoc_of% hr a] at h₂
    · obtain ⟨x, rfl⟩ := (hφ' a Q).2 ψ
      obtain ⟨f, rfl⟩ := key x
      exact ⟨S.map f ≫ adjR.counit.app Q,
        ((congrArg (· ≫ _) (hs (r a) f)).trans (Category.assoc _ _ _)).symm⟩
  refine ⟨fun a => (asIso (s (r a))).symm, fun {a b} i => ?_, fun a => ?_⟩
  · change S.map (e.map (K.map i ▷ D)) ≫ inv (s (r b)) = inv (s (r a)) ≫ _
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ← hs', ← hs]
    refine congrArg s (inj ?_)
    rw [hs, hs', reassoc_of% hr a, hη', whisker_exchange_assoc, hr b]
  · have hV {B B' : 𝒮} {T : 𝒞} (f : B ⟶ B') (g : V ⊗ B' ⟶ S.obj T) : f ≫ adjV.homEquiv _ _ g ≫
        σ.app T = adjV.homEquiv _ _ (V ◁ f ≫ g) ≫ σ.app T := by
      rw [← Category.assoc, ← adjV.homEquiv_naturality_left]
      rfl
    have h : A.step (r (v a)) = A.comp (r a) (adjW.homEquiv _ _ (μ a)) := by
      refine inj ?_
      rw [hs, hs'', reassoc_of% hr a, hσ, hV, hV, hμ, Category.assoc,
        associator_inv_naturality_right_assoc, whisker_exchange_assoc, hr (v a)]
    have h' := congrArg s h
    rw [hs, hs'', hσ, hV, cancel_mono, (adjV.homEquiv _ _).apply_eq_iff_eq, Category.assoc] at h'
    change S.map (μ a) ≫ inv (s (r _)) = w.hom.app _ ≫ V ◁ inv (s (r a)) ≫ _
    rw [IsIso.comp_inv_eq, Category.assoc, Category.assoc, Category.assoc, h']
    simp [← MonoidalCategory.whiskerLeft_comp_assoc]

include hσ hμ hφ hφ' in
/-- If the reading of `e D` is the product of `D` with `B`, then the readings of the objects
`e (K a ⊗ D)` are products with `B`, compatibly with maps and further factors of words. -/
theorem exists_wordMultiples_of_iso {B : 𝒮} (i : S.obj (e.obj D) ≅ D ⊗ B) :
    ∃ ω : ∀ a, S.obj (e.obj (K.obj a ⊗ D)) ≅ (K.obj a ⊗ D) ⊗ B,
      (∀ {a b : 𝔚} (j : a ⟶ b),
        S.map (e.map (K.map j ▷ D)) ≫ (ω b).hom = (ω a).hom ≫ (K.map j ▷ D) ▷ B) ∧
      ∀ a, S.map (μ a) ≫ (ω (v a)).hom = w.hom.app _ ≫ V ◁ (ω a).hom ≫ (α_ _ _ _).inv ≫
        ((α_ _ _ _).inv ≫ τ a ▷ D) ▷ B := by
  obtain ⟨ω, h₁, h₂⟩ := exists_wordMultiples adj adjR adjV adjW w hσ hμ φ hφ hφ'
  refine ⟨fun a => ω a ≪≫ whiskerLeftIso (K.obj a) i ≪≫ (α_ _ _ _).symm, fun {a b} f => ?_,
    fun a => ?_⟩
  · simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, reassoc_of% h₁ f, Category.assoc]
    simp [← whisker_exchange_assoc]
  · simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, reassoc_of% h₂ a,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← whisker_exchange_assoc]
    simp

end SatakeTheory.MainEquivalence
