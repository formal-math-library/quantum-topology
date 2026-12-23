import Canon.Lemmas.MainEquivalence.LinearFunctions.TensoredArrows
import Canon.Lemmas.MainEquivalence.Reducible.ExchangedFactors
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.TensorCat.ProdBraided

/-!
# Products of arrows between the values of two functors

Let `F : 𝒟 ⥤ 𝒵` and `Φ : 𝒯 ⥤ 𝒵` be monoidal functors.  Arrows `F a ⟶ Φ c` have products, and the
product of a tuple of them is an arrow from the value of `F` at a tensor product to the value of `Φ`
at a power.  Two neighbouring factors may change places, and a factor may be split off.  Along maps
of the functors the arrows restrict.

For an exterior product `G a ⊗ H b` the product of an arrow with a tuple of arrows is a *word*.

## Main definitions

* `SatakeTheory.MainEquivalence.joinArrows`: products of arrows.
* `SatakeTheory.MainEquivalence.joinPow`: the product of a tuple of arrows.
* `SatakeTheory.MainEquivalence.restrictValue`, `SatakeTheory.MainEquivalence.restrictExterior`:
  restrictions.
* `SatakeTheory.MainEquivalence.exteriorWord`: words of arrows from exterior products.

## Main results

* `SatakeTheory.MainEquivalence.exteriorWord_exchange`: two neighbouring labels change places.
* `SatakeTheory.MainEquivalence.exteriorWord_move`: a label moves.
* `SatakeTheory.MainEquivalence.isTensorUniversal_exteriorWord`: words of universal arrows.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal BraidRep
  _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

section Join

variable {𝒟 𝒵 𝒯 : Type*} [Category* 𝒟] [Category* 𝒵] [Category* 𝒯] [MonoidalCategory 𝒟]
  [MonoidalCategory 𝒵] [MonoidalCategory 𝒯] {F : 𝒟 ⥤ 𝒵} [F.OplaxMonoidal] {Φ : 𝒯 ⥤ 𝒵}
  [Φ.LaxMonoidal] {a a' a'' : 𝒟} {c c' c'' : 𝒯}

/-- The tensor product of arrows between the values of two functors. -/
def joinArrows (e : F.obj a ⟶ Φ.obj c) (e' : F.obj a' ⟶ Φ.obj c') :
    F.obj (a ⊗ a') ⟶ Φ.obj (c ⊗ c') :=
  δ F a a' ≫ arrowMul Φ e e'

variable (e : F.obj a ⟶ Φ.obj c) (e' : F.obj a' ⟶ Φ.obj c') (e'' : F.obj a'' ⟶ Φ.obj c'')

theorem map_comp_joinArrows {b b' : 𝒟} (x : b ⟶ a) (x' : b' ⟶ a') :
    F.map (x ⊗ₘ x') ≫ joinArrows e e' = joinArrows (F.map x ≫ e) (F.map x' ≫ e') := by
  rw [joinArrows, joinArrows, comp_arrowMul, ← δ_natural_assoc]

theorem joinArrows_comp_map {d d' : 𝒯} (y : c ⟶ d) (y' : c' ⟶ d') :
    joinArrows e e' ≫ Φ.map (y ⊗ₘ y') = joinArrows (e ≫ Φ.map y) (e' ≫ Φ.map y') := by
  rw [joinArrows, joinArrows, arrowMul_comp_map, Category.assoc]

@[reassoc]
theorem map_associator_comp_joinArrows : F.map (α_ a a' a'').hom ≫
    joinArrows e (joinArrows e' e'') = joinArrows (joinArrows e e') e'' ≫ Φ.map (α_ _ _ _).hom := by
  have h₁ := comp_arrowMul (a := e) (b := arrowMul Φ e' e'') (𝟙 _) (δ F a' a'')
  have h₂ := comp_arrowMul (a := arrowMul Φ e e') (b := e'') (δ F a a') (𝟙 _)
  rw [Category.id_comp, id_tensorHom] at h₁
  rw [Category.id_comp, tensorHom_id] at h₂
  simp only [joinArrows, h₁, h₂, Category.assoc]
  rw [← associator_comp_arrowMul, ← Functor.OplaxMonoidal.associativity_assoc]

/-- **Two neighbouring factors change places.** -/
theorem map_exchange_comp_joinArrows [BraidedCategory 𝒵] [BraidedCategory 𝒯] {Φ : 𝒯 ⥤ 𝒵}
    [Φ.LaxBraided] (e : F.obj a ⟶ Φ.obj c) (e' : F.obj a' ⟶ Φ.obj c') (e'' : F.obj a'' ⟶ Φ.obj c'')
    {b : a ⊗ a' ⟶ a' ⊗ a} (hb : F.map b ≫ δ F a' a = δ F a a' ≫ (β_ _ _).hom) :
    F.map ((α_ a a' a'').inv ≫ b ▷ a'' ≫ (α_ a' a a'').hom) ≫ joinArrows e' (joinArrows e e'') =
      joinArrows e (joinArrows e' e'') ≫
        Φ.map ((α_ c c' c'').inv ≫ (β_ c c').hom ▷ c'' ≫ (α_ c' c c'').hom) := by
  have h : F.map b ≫ joinArrows e' e = joinArrows e e' ≫ Φ.map (β_ c c').hom := by
    rw [joinArrows, joinArrows, reassoc_of% hb, arrowMul, arrowMul, Category.assoc, Category.assoc,
      Functor.LaxBraided.braided, BraidedCategory.braiding_naturality_assoc]
  have h₁ := map_comp_joinArrows (joinArrows e' e) e'' b (𝟙 a'')
  have h₂ := joinArrows_comp_map (joinArrows e e') e'' (β_ c c').hom (𝟙 c'')
  rw [F.map_id, Category.id_comp, tensorHom_id] at h₁
  rw [Φ.map_id, Category.comp_id, tensorHom_id, ← h, ← h₁] at h₂
  rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, map_associator_comp_joinArrows,
    ← reassoc_of% h₂, ← cancel_epi (F.map (α_ a a' a'').hom),
    map_associator_comp_joinArrows_assoc, ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id,
    Category.id_comp, ← Φ.map_comp, ← Φ.map_comp, Iso.hom_inv_id_assoc]

end Join

section Pair

variable {𝒜 ℬ 𝒵 𝒜' ℬ' 𝒵' : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒵] [Category* 𝒜']
  [Category* ℬ'] [Category* 𝒵'] [MonoidalCategory 𝒵] [MonoidalCategory 𝒵'] {l : 𝒜 ⥤ 𝒜'}
  {s : ℬ ⥤ ℬ'} {G : 𝒜 ⥤ 𝒵} {H : ℬ ⥤ 𝒵} {G' : 𝒜' ⥤ 𝒵'} {H' : ℬ' ⥤ 𝒵'} {t : 𝒵 ⥤ 𝒵'}
  [t.LaxMonoidal] (i : l ⋙ G' ⟶ G ⋙ t) (j : s ⋙ H' ⟶ H ⋙ t)

/-- Maps of the factors of an exterior product. -/
@[simps]
def exteriorMap : l.prod s ⋙ G'.prod H' ⋙ tensor 𝒵' ⟶ (G.prod H ⋙ tensor 𝒵) ⋙ t where
  app X := arrowMul t (i.app X.1) (j.app X.2)
  naturality X Y f := by
    have h₁ := comp_arrowMul (F := t) (a := i.app Y.1) (b := j.app Y.2) (G'.map (l.map f.1))
      (H'.map (s.map f.2))
    have h₂ := arrowMul_comp_map (F := t) (a := i.app X.1) (b := j.app X.2) (G.map f.1) (H.map f.2)
    have n₁ := i.naturality f.1
    have n₂ := j.naturality f.2
    dsimp only [Functor.comp_map] at n₁ n₂
    rw [n₁, n₂] at h₁
    exact h₁.symm.trans h₂

variable [MonoidalCategory 𝒜] [MonoidalCategory ℬ] [MonoidalCategory 𝒜'] [MonoidalCategory ℬ']
  [BraidedCategory 𝒵] [BraidedCategory 𝒵'] {t : 𝒵 ⥤ 𝒵'} [l.Monoidal] [s.Monoidal] [G.Monoidal]
  [H.Monoidal] [G'.Monoidal] [H'.Monoidal] [t.Braided] (i : l ⋙ G' ⟶ G ⋙ t) (j : s ⋙ H' ⟶ H ⋙ t)

instance [NatTrans.IsMonoidal i] [NatTrans.IsMonoidal j] :
    NatTrans.IsMonoidal (exteriorMap i j) where
  unit := by
    have h₁ := NatTrans.IsMonoidal.unit (τ := i)
    have h₂ := NatTrans.IsMonoidal.unit (τ := j)
    rw [comp_ε, comp_ε, Category.assoc] at h₁ h₂
    have h₃ := left_unitality_inv t (𝟙_ 𝒵)
    simp only [Functor.comp_obj, Functor.prod_obj, tensor_obj, comp_ε, tensor_ε, tensor_map,
      Functor.prod_ε_fst, Functor.prod_ε_snd, Functor.comp_map, Functor.prod_map, Category.assoc,
      tensorHom_comp_tensorHom_assoc, exteriorMap_app, arrowMul, Functor.map_comp,
      prodMonoidal_tensorUnit, h₁, h₂]
    rw [← tensorHom_comp_tensorHom_assoc, μ_natural, tensorHom_def', Category.assoc, ← h₃,
      Category.assoc, leftUnitor_inv_naturality_assoc, Category.assoc]
  tensor X Y := by
    have h₁ := NatTrans.IsMonoidal.tensor (τ := i) X.1 Y.1
    have h₂ := NatTrans.IsMonoidal.tensor (τ := j) X.2 Y.2
    rw [comp_μ, comp_μ, Category.assoc] at h₁ h₂
    have h₃ := tensorμ_comp_μ_tensorHom_μ_comp_μ t (G.obj X.1) (H.obj X.2) (G.obj Y.1) (H.obj Y.2)
    simp only [Functor.comp_obj, Functor.prod_obj, tensor_obj, prodMonoidal_tensorObj, comp_μ,
      tensor_μ, tensor_map, Functor.prod_μ_fst, Functor.prod_μ_snd, Functor.comp_map,
      Functor.prod_map, Category.assoc, tensorHom_comp_tensorHom, exteriorMap_app, arrowMul,
      tensorHom_comp_tensorHom_assoc, Functor.map_comp, h₁, h₂]
    rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
      ← tensorHom_comp_tensorHom_assoc, μ_natural, ← reassoc_of% h₃, tensorμ_natural_assoc]

end Pair

section Powers

variable {𝒜 ℬ 𝒵 𝒯 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒵] [Category* 𝒯]
  [MonoidalCategory 𝒜] [MonoidalCategory ℬ] [MonoidalCategory 𝒵] [MonoidalCategory 𝒯]
  {F : 𝒜 × ℬ ⥤ 𝒵} [F.OplaxMonoidal] {Φ : 𝒯 ⥤ 𝒵} [Φ.LaxMonoidal] {c : 𝒯}

/-- The tensor product of a tuple of arrows. -/
def joinPow : {n : ℕ} → {a : Fin n → 𝒜} → {b : Fin n → ℬ} →
    (∀ j, F.obj (a j, b j) ⟶ Φ.obj c) → (F.obj (tensorTuple a, tensorTuple b) ⟶
      Φ.obj (tensorPow c n))
  | 0, _, _, _ => η F ≫ ε Φ
  | _ + 1, _, _, e => joinArrows (e 0) (joinPow fun j => e j.succ)

theorem map_exchange_comp_joinPow [BraidedCategory 𝒜] [BraidedCategory ℬ] [BraidedCategory 𝒵]
    [BraidedCategory 𝒯] {Φ : 𝒯 ⥤ 𝒵} [Φ.LaxBraided] {c : 𝒯}
    (hF : ∀ (a a' : 𝒜) (b b' : ℬ), F.map (Prod.mkHom (β_ a a').hom (β_ b b').hom) ≫
      δ F (a', b') (a, b) = δ F (a, b) (a', b') ≫ (β_ _ _).hom) {n : ℕ} (i : Fin n)
    {a : Fin (n + 1) → 𝒜} {b : Fin (n + 1) → ℬ} (e : ∀ j, F.obj (a j, b j) ⟶ Φ.obj c) :
    F.map (Prod.mkHom (exchangeFactors i a) (exchangeFactors i b)) ≫
      joinPow (fun j => e (exchangeIndex i j)) = joinPow e ≫ Φ.map (gen c n i).hom := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine i.cases ?_ fun i => ?_
    · exact map_exchange_comp_joinArrows (e 0) (e 1) (joinPow fun j => e j.succ.succ)
        (hF (a 0) (a 1) (b 0) (b 1))
    · have h₁ := map_comp_joinArrows (e 0) (joinPow fun j => e (exchangeIndex i j).succ)
        (𝟙 (a 0, b 0)) (Prod.mkHom (exchangeFactors i fun j => a j.succ)
          (exchangeFactors i fun j => b j.succ))
      have h₂ := joinArrows_comp_map (e 0) (joinPow fun j => e j.succ) (𝟙 c) (gen c n i).hom
      rw [F.map_id, Category.id_comp, ih i fun j => e j.succ] at h₁
      rw [Φ.map_id, Category.comp_id, ← h₁, id_tensorHom, id_tensorHom] at h₂
      exact h₂.symm

/-- Products of tuples of arrows, as arrows from tensor products of tuples. -/
theorem exists_joinPow_eq {F : 𝒜 × ℬ ⥤ 𝒵} [F.Monoidal] {n : ℕ} {a : Fin n → 𝒜} {b : Fin n → ℬ}
    (e : ∀ j, F.obj (a j, b j) ⟶ Φ.obj c) :
    ∃ (i : F.obj (tensorTuple a, tensorTuple b) ≅ tensorTuple fun j => F.obj (a j, b j))
      (j : (tensorTuple fun _ : Fin n => c) ≅ tensorPow c n),
      joinPow e = i.hom ≫ tupleMap Φ e ≫ Φ.map j.hom := by
  induction n with
  | zero =>
    exact ⟨(Functor.Monoidal.εIso F).symm, Iso.refl _, congrArg (η F ≫ ·)
      ((Category.comp_id _).symm.trans (congrArg (ε Φ ≫ ·) (Φ.map_id _).symm))⟩
  | succ n ih =>
    obtain ⟨i, j, h⟩ := ih fun j => e j.succ
    refine ⟨(Functor.Monoidal.μIso F (a 0, b 0) (tensorTuple fun j => a j.succ,
      tensorTuple fun j => b j.succ)).symm ≪≫ (Iso.refl _ ⊗ᵢ i), Iso.refl _ ⊗ᵢ j, ?_⟩
    have h₁ := comp_arrowMul (F := Φ) (a := e 0) (b := (tupleMap Φ fun j => e j.succ) ≫ Φ.map j.hom)
      (𝟙 _) i.hom
    have h₂ := arrowMul_comp_map (F := Φ) (a := e 0) (b := tupleMap Φ fun j => e j.succ) (𝟙 _) j.hom
    rw [Φ.map_id, Category.comp_id] at h₂
    rw [Category.id_comp, ← h, h₂] at h₁
    exact (congrArg (δ F _ _ ≫ ·) h₁).trans (Category.assoc _ _ _).symm

end Powers

section Restriction

variable {𝒟 𝒵 𝒯 𝒟' 𝒵' : Type*} [Category* 𝒟] [Category* 𝒵] [Category* 𝒯] [Category* 𝒟']
  [Category* 𝒵'] {F : 𝒟 ⥤ 𝒵} {Φ : 𝒯 ⥤ 𝒵} {D : 𝒟 ⥤ 𝒟'} {F' : 𝒟' ⥤ 𝒵'} {t : 𝒵 ⥤ 𝒵'} {Φ' : 𝒯 ⥤ 𝒵'}
  (κ : D ⋙ F' ⟶ F ⋙ t) (κ' : Φ ⋙ t ⟶ Φ')

/-- The restriction of an arrow between the values of two functors. -/
def restrictValue {a : 𝒟} {c : 𝒯} {a' : 𝒟'} (x : a' ⟶ D.obj a) (e : F.obj a ⟶ Φ.obj c) :
    F'.obj a' ⟶ Φ'.obj c :=
  F'.map x ≫ κ.app a ≫ t.map e ≫ κ'.app c

theorem restrictValue_comp {a : 𝒟} {c : 𝒯} {a' a'' : 𝒟'} (x : a'' ⟶ a') (y : a' ⟶ D.obj a)
    (e : F.obj a ⟶ Φ.obj c) :
    restrictValue κ κ' (x ≫ y) e = F'.map x ≫ restrictValue κ κ' y e := by
  rw [restrictValue, restrictValue, F'.map_comp, Category.assoc]

variable [MonoidalCategory 𝒟] [MonoidalCategory 𝒵] [MonoidalCategory 𝒯] [MonoidalCategory 𝒟']
  [MonoidalCategory 𝒵'] [F.Monoidal] [Φ.LaxMonoidal] [D.Monoidal] [F'.Monoidal] [t.LaxMonoidal]
  [Φ'.LaxMonoidal]

/-- Restrictions of tensor products. -/
theorem restrictValue_joinArrows [NatTrans.IsMonoidal κ] [NatTrans.IsMonoidal κ'] {a₁ a₂ : 𝒟}
    {c₁ c₂ : 𝒯} {a₁' a₂' : 𝒟'} (x₁ : a₁' ⟶ D.obj a₁) (x₂ : a₂' ⟶ D.obj a₂)
    (e₁ : F.obj a₁ ⟶ Φ.obj c₁) (e₂ : F.obj a₂ ⟶ Φ.obj c₂) :
    restrictValue κ κ' (arrowMul D x₁ x₂) (joinArrows e₁ e₂) =
      joinArrows (restrictValue κ κ' x₁ e₁) (restrictValue κ κ' x₂ e₂) := by
  have h₁ := NatTrans.IsMonoidal.tensor (τ := κ) a₁ a₂
  have h₂ := arrowMul_comp (F := t) (a := F'.map x₁ ≫ κ.app a₁) (b := F'.map x₂ ≫ κ.app a₂) e₁ e₂
  have h₃ := arrowMul_comp_app (F := Φ ⋙ t) (a := (F'.map x₁ ≫ κ.app a₁) ≫ t.map e₁)
    (b := (F'.map x₂ ≫ κ.app a₂) ≫ t.map e₂) κ'
  rw [comp_μ, comp_μ, Category.assoc] at h₁
  have h₄ : F'.map (arrowMul D x₁ x₂) ≫ κ.app (a₁ ⊗ a₂) ≫ t.map (δ F a₁ a₂) =
      δ F' a₁' a₂' ≫ arrowMul t (F'.map x₁ ≫ κ.app a₁) (F'.map x₂ ≫ κ.app a₂) := by
    rw [← cancel_epi (μ F' a₁' a₂'), Functor.Monoidal.μ_δ_assoc, arrowMul, arrowMul, F'.map_comp,
      Category.assoc, ← μ_natural_assoc, reassoc_of% h₁, ← t.map_comp, Functor.Monoidal.μ_δ,
      t.map_id, Category.comp_id, tensorHom_comp_tensorHom_assoc]
  simp only [restrictValue, joinArrows, t.map_comp, Category.assoc] at h₂ h₃ ⊢
  rw [h₃, h₂, reassoc_of% h₄, Category.assoc]

/-- The restriction of the unit. -/
theorem restrictValue_unit [NatTrans.IsMonoidal κ] [NatTrans.IsMonoidal κ'] :
    restrictValue κ κ' (ε D) (η F ≫ ε Φ) = η F' ≫ ε Φ' := by
  have h₁ := NatTrans.IsMonoidal.unit (τ := κ)
  have h₂ := NatTrans.IsMonoidal.unit (τ := κ')
  rw [comp_ε, comp_ε, Category.assoc] at h₁
  rw [comp_ε, Category.assoc] at h₂
  rw [restrictValue, ← cancel_epi (ε F'), reassoc_of% h₁, ← t.map_comp_assoc,
    Functor.Monoidal.ε_η_assoc, h₂, Functor.Monoidal.ε_η_assoc]

end Restriction

section Tuples

variable {𝒜 ℬ 𝒵 𝒯 𝒜' ℬ' 𝒵' : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒵] [Category* 𝒯]
  [Category* 𝒜'] [Category* ℬ'] [Category* 𝒵'] [MonoidalCategory 𝒜] [MonoidalCategory ℬ]
  [MonoidalCategory 𝒵] [MonoidalCategory 𝒯] [MonoidalCategory 𝒜'] [MonoidalCategory ℬ']
  [MonoidalCategory 𝒵'] {F : 𝒜 × ℬ ⥤ 𝒵} [F.Monoidal] {Φ : 𝒯 ⥤ 𝒵} [Φ.LaxMonoidal] {l : 𝒜 ⥤ 𝒜'}
  [l.Monoidal] {s : ℬ ⥤ ℬ'} [s.Monoidal] {F' : 𝒜' × ℬ' ⥤ 𝒵'} [F'.Monoidal] {t : 𝒵 ⥤ 𝒵'}
  [t.LaxMonoidal] {Φ' : 𝒯 ⥤ 𝒵'} [Φ'.LaxMonoidal] (κ : l.prod s ⋙ F' ⟶ F ⋙ t) (κ' : Φ ⋙ t ⟶ Φ')

/-- Restrictions of powers. -/
theorem restrictValue_joinPow [NatTrans.IsMonoidal κ] [NatTrans.IsMonoidal κ'] {c : 𝒯} {n : ℕ}
    {a : Fin n → 𝒜} {b : Fin n → ℬ} {a' : Fin n → 𝒜'} {b' : Fin n → ℬ'}
    (x : ∀ j, a' j ⟶ l.obj (a j))
    (y : ∀ j, b' j ⟶ s.obj (b j)) (e : ∀ j, F.obj (a j, b j) ⟶ Φ.obj c) :
    restrictValue (D := l.prod s) κ κ' (Prod.mkHom (tupleMap l x) (tupleMap s y)) (joinPow e) =
      joinPow fun j => restrictValue (D := l.prod s) κ κ' (Prod.mkHom (x j) (y j)) (e j) := by
  induction n with
  | zero => exact restrictValue_unit (D := l.prod s) κ κ'
  | succ n ih =>
    refine (restrictValue_joinArrows (D := l.prod s) κ κ' (Prod.mkHom (x 0) (y 0))
      (Prod.mkHom (tupleMap l fun j => x j.succ) (tupleMap s fun j => y j.succ)) (e 0)
        (joinPow fun j => e j.succ)).trans ?_
    rw [ih]
    rfl

variable [NatTrans.IsMonoidal κ] [NatTrans.IsMonoidal κ'] {n : ℕ} {A : 𝒜} {B : ℬ} {M c : 𝒯}

/-- **A label moves.** -/
theorem restrictValue_move {a : Fin (n + 1) → 𝒜} {b : Fin (n + 1) → ℬ} {a' : Fin n → 𝒜'}
    {b' : Fin n → ℬ'} {A₀ A₁ A₂ : 𝒜'} {B₀ B₁ B₂ : ℬ'} {M₀ M₂ : 𝒯} {e₀ : F'.obj (A₀, B₀) ⟶ Φ'.obj M₀}
    {e₁ : F'.obj (A₁, B₁) ⟶ Φ'.obj M} {e₂ : F'.obj (A₂, B₂) ⟶ Φ'.obj M₂}
    {d : A₀ ⟶ A₁ ⊗ A₂} {d' : B₀ ⟶ B₁ ⊗ B₂} {m : M₀ ⟶ M ⊗ M₂}
    (h₀ : e₀ ≫ Φ'.map m = F'.map (Prod.mkHom d d') ≫
      joinArrows (a := (A₁, B₁)) (a' := (A₂, B₂)) e₁ e₂)
    {e : F.obj (A, B) ⟶ Φ.obj M} {f : ∀ j, F.obj (a j, b j) ⟶ Φ.obj c}
    {f' : ∀ j, F'.obj (a' j, b' j) ⟶ Φ'.obj c} {p : A₁ ⟶ l.obj A} {p' : B₁ ⟶ s.obj B}
    (hp : restrictValue (D := l.prod s) κ κ' (Prod.mkHom p p') e = e₁) {q : A₂ ⟶ l.obj (a 0)}
    {q' : B₂ ⟶ s.obj (b 0)} {i : M₂ ⟶ c}
    (hq : restrictValue (D := l.prod s) κ κ' (Prod.mkHom q q') (f 0) = e₂ ≫ Φ'.map i)
    {x : ∀ j, a' j ⟶ l.obj (a j.succ)} {y : ∀ j, b' j ⟶ s.obj (b j.succ)}
    (hx : ∀ j, restrictValue (D := l.prod s) κ κ' (Prod.mkHom (x j) (y j)) (f j.succ) = f' j) :
    restrictValue (D := l.prod s) κ κ'
        (Prod.mkHom (d ▷ _ ≫ (α_ _ _ _).hom ≫ arrowMul l p (arrowMul l q (tupleMap l x)))
          (d' ▷ _ ≫ (α_ _ _ _).hom ≫ arrowMul s p' (arrowMul s q' (tupleMap s y))))
        (joinArrows (a := (A, B)) (a' := (tensorTuple a, tensorTuple b)) e (joinPow f)) =
      joinArrows (a := (A₀, B₀)) (a' := (tensorTuple a', tensorTuple b')) e₀ (joinPow f') ≫
        Φ'.map ((m ≫ M ◁ i) ▷ _ ≫ (α_ _ _ _).hom) := by
  let r : F'.obj (tensorTuple a', tensorTuple b') ⟶ Φ'.obj (tensorPow c n) := joinPow f'
  have h₁ := restrictValue_joinArrows (D := l.prod s) κ κ' (Prod.mkHom p p')
    (Prod.mkHom (arrowMul l q (tupleMap l x)) (arrowMul s q' (tupleMap s y))) e (joinPow f)
  have h₂ : restrictValue (D := l.prod s) κ κ' (Prod.mkHom (arrowMul l q (tupleMap l x))
      (arrowMul s q' (tupleMap s y))) (joinPow f) = joinArrows (e₂ ≫ Φ'.map i) r := by
    refine (restrictValue_joinArrows (D := l.prod s) κ κ' (Prod.mkHom q q')
      (Prod.mkHom (tupleMap l x) (tupleMap s y)) (f 0) (joinPow fun j => f j.succ)).trans ?_
    rw [hq, restrictValue_joinPow, funext hx]
  rw [hp, h₂] at h₁
  have h₃ := map_associator_comp_joinArrows e₁ (e₂ ≫ Φ'.map i) r
  have h₄ := map_comp_joinArrows (joinArrows e₁ (e₂ ≫ Φ'.map i)) r (Prod.mkHom d d') (𝟙 _)
  have h₅ := joinArrows_comp_map e₁ e₂ (𝟙 M) i
  have h₆ := joinArrows_comp_map e₀ r (m ≫ M ◁ i) (𝟙 _)
  rw [Φ'.map_id, Category.comp_id, id_tensorHom] at h₅
  rw [F'.map_id, Category.id_comp, ← h₅, ← reassoc_of% h₀, ← Φ'.map_comp] at h₄
  rw [Φ'.map_id, Category.comp_id, ← h₄, tensorHom_id, tensorHom_id] at h₆
  refine (restrictValue_comp κ κ' (Prod.mkHom (d ▷ _) (d' ▷ _)) (Prod.mkHom _ _) _).trans ?_
  refine (congrArg (F'.map _ ≫ ·) ((restrictValue_comp κ κ'
    (Prod.mkHom (α_ _ _ _).hom (α_ _ _ _).hom) (Prod.mkHom _ _) _).trans
      ((congrArg (F'.map _ ≫ ·) h₁).trans h₃))).trans ?_
  rw [h₅] at h₆
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Φ'.map (α_ _ _ _).hom) h₆.symm).trans
    ((Category.assoc _ _ _).trans (congrArg _ (Φ'.map_comp _ _).symm)))

/-- **Two labels change places.** -/
theorem restrictValue_exchange [BraidedCategory 𝒜'] [BraidedCategory ℬ'] [BraidedCategory 𝒵']
    [BraidedCategory 𝒯] {Φ' : 𝒯 ⥤ 𝒵'} [Φ'.LaxBraided] (κ' : Φ ⋙ t ⟶ Φ') [NatTrans.IsMonoidal κ']
    (hF : ∀ (a a' : 𝒜') (b b' : ℬ'), F'.map (Prod.mkHom (β_ a a').hom (β_ b b').hom) ≫
      δ F' (a', b') (a, b) = δ F' (a, b) (a', b') ≫ (β_ _ _).hom) (i : Fin n)
    {a : Fin (n + 1) → 𝒜} {b : Fin (n + 1) → ℬ} {a' : Fin (n + 1) → 𝒜'} {b' : Fin (n + 1) → ℬ'}
    {A₁ : 𝒜'} {B₁ : ℬ'} {e : F.obj (A, B) ⟶ Φ.obj M} {e₁ : F'.obj (A₁, B₁) ⟶ Φ'.obj M}
    {f : ∀ j, F.obj (a j, b j) ⟶ Φ.obj c} {f' : ∀ j, F'.obj (a' j, b' j) ⟶ Φ'.obj c}
    {p : A₁ ⟶ l.obj A} {p' : B₁ ⟶ s.obj B}
    (hp : restrictValue (D := l.prod s) κ κ' (Prod.mkHom p p') e = e₁)
    {x : ∀ j, a' (exchangeIndex i j) ⟶ l.obj (a j)} {y : ∀ j, b' (exchangeIndex i j) ⟶ s.obj (b j)}
    (hx : ∀ j, restrictValue (D := l.prod s) κ κ' (Prod.mkHom (x j) (y j)) (f j) =
      f' (exchangeIndex i j)) :
    restrictValue (D := l.prod s) κ κ' (Prod.mkHom
          (arrowMul l p (exchangeFactors i a' ≫ tupleMap l x))
          (arrowMul s p' (exchangeFactors i b' ≫ tupleMap s y)))
        (joinArrows (a := (A, B)) (a' := (tensorTuple a, tensorTuple b)) e (joinPow f)) =
      joinArrows (a := (A₁, B₁)) (a' := (tensorTuple a', tensorTuple b')) e₁ (joinPow f') ≫
        Φ'.map (M ◁ (gen c n i).hom) := by
  refine (restrictValue_joinArrows (D := l.prod s) κ κ' (Prod.mkHom p p')
    (Prod.mkHom (exchangeFactors i a' ≫ tupleMap l x) (exchangeFactors i b' ≫ tupleMap s y)) e
      (joinPow f)).trans ?_
  have h₁ : restrictValue (D := l.prod s) κ κ' (Prod.mkHom (exchangeFactors i a' ≫ tupleMap l x)
      (exchangeFactors i b' ≫ tupleMap s y)) (joinPow f) = _ :=
    restrictValue_comp κ κ' (Prod.mkHom (exchangeFactors i a') (exchangeFactors i b'))
      (Prod.mkHom (tupleMap l x) (tupleMap s y)) (joinPow f)
  have h₂ := joinArrows_comp_map e₁ (joinPow f') (𝟙 M) (gen c n i).hom
  rw [Φ'.map_id, Category.comp_id, id_tensorHom] at h₂
  rw [hp, h₁, restrictValue_joinPow, funext hx, map_exchange_comp_joinPow hF, h₂]

end Tuples

section Exterior

/-- Exterior products and the braidings. -/
theorem map_braiding_comp_δ {𝒜 ℬ 𝒵 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒵]
    [MonoidalCategory 𝒜] [MonoidalCategory ℬ] [MonoidalCategory 𝒵] [BraidedCategory 𝒜]
    [BraidedCategory ℬ] [SymmetricCategory 𝒵] (G : 𝒜 ⥤ 𝒵) (H : ℬ ⥤ 𝒵) [G.Braided] [H.Braided]
    (a a' : 𝒜) (b b' : ℬ) :
    (G.prod H ⋙ tensor 𝒵).map (Prod.mkHom (β_ a a').hom (β_ b b').hom) ≫
        δ (G.prod H ⋙ tensor 𝒵) (a', b') (a, b) =
      δ (G.prod H ⋙ tensor 𝒵) (a, b) (a', b') ≫ (β_ _ _).hom := by
  have h := (TensorCat.prod_comp_tensor_braiding_iff G H).2
    (fun _ _ => SymmetricCategory.symmetry _ _) a a' b b'
  rw [← cancel_epi (μ (G.prod H ⋙ tensor 𝒵) (a, b) (a', b')), ← Category.assoc, h, Category.assoc,
    Functor.Monoidal.μ_δ, Category.comp_id, Functor.Monoidal.μ_δ_assoc]

variable {𝒜 ℬ 𝒵 𝒯 𝒜' ℬ' 𝒵' : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒵] [Category* 𝒯]
  [Category* 𝒜'] [Category* ℬ'] [Category* 𝒵'] [MonoidalCategory 𝒵] [MonoidalCategory 𝒵']
  {l : 𝒜 ⥤ 𝒜'} {s : ℬ ⥤ ℬ'} {G : 𝒜 ⥤ 𝒵} {H : ℬ ⥤ 𝒵} {G' : 𝒜' ⥤ 𝒵'} {H' : ℬ' ⥤ 𝒵'} {t : 𝒵 ⥤ 𝒵'}
  [t.LaxMonoidal] {Φ : 𝒯 ⥤ 𝒵} {Φ' : 𝒯 ⥤ 𝒵'} (i : l ⋙ G' ⟶ G ⋙ t) (j : s ⋙ H' ⟶ H ⋙ t)
  (κ : Φ ⋙ t ⟶ Φ')

/-- The restriction of an arrow from an exterior product. -/
def restrictExterior {a : 𝒜} {b : ℬ} {c : 𝒯} (β : G.obj a ⊗ H.obj b ⟶ Φ.obj c) :
    G'.obj (l.obj a) ⊗ H'.obj (s.obj b) ⟶ Φ'.obj c :=
  (i.app a ⊗ₘ j.app b) ≫ μ t _ _ ≫ t.map β ≫ κ.app c

theorem restrictValue_exteriorMap {a : 𝒜} {b : ℬ} {c : 𝒯} {a' : 𝒜'} {b' : ℬ'}
    (φ : a' ⟶ l.obj a) (ψ : b' ⟶ s.obj b) (β : G.obj a ⊗ H.obj b ⟶ Φ.obj c) :
    restrictValue (D := l.prod s) (F := G.prod H ⋙ tensor _) (F' := G'.prod H' ⋙ tensor _)
        (exteriorMap i j) κ (a := (a, b)) (a' := (a', b')) (Prod.mkHom φ ψ) β =
      (G'.map φ ⊗ₘ H'.map ψ) ≫ restrictExterior i j κ β := by
  simp [restrictValue, restrictExterior, arrowMul]

/-- **Words**: the product of an arrow with a tuple of arrows. -/
def exteriorWord [MonoidalCategory 𝒜] [MonoidalCategory ℬ] [MonoidalCategory 𝒯]
    [BraidedCategory 𝒵] [G.Monoidal] [H.Monoidal] [Φ.LaxMonoidal] {a : 𝒜} {b : ℬ} {m c : 𝒯}
    (e : G.obj a ⊗ H.obj b ⟶ Φ.obj m) {n : ℕ} {a' : Fin n → 𝒜} {b' : Fin n → ℬ}
    (f : ∀ j, G.obj (a' j) ⊗ H.obj (b' j) ⟶ Φ.obj c) :
    G.obj (a ⊗ tensorTuple a') ⊗ H.obj (b ⊗ tensorTuple b') ⟶ Φ.obj (m ⊗ tensorPow c n) :=
  joinArrows (F := G.prod H ⋙ tensor _) (a := (a, b)) (a' := (tensorTuple a', tensorTuple b')) e
    (joinPow (F := G.prod H ⋙ tensor _) f)

section Monoidal

variable [MonoidalCategory 𝒜] [MonoidalCategory ℬ] [MonoidalCategory 𝒯] [MonoidalCategory 𝒜']
  [MonoidalCategory ℬ'] [BraidedCategory 𝒵] [SymmetricCategory 𝒵'] {t : 𝒵 ⥤ 𝒵'} [l.Monoidal]
  [s.Monoidal] [G.Monoidal] [H.Monoidal] [t.Braided] [Φ.LaxMonoidal] {i : l ⋙ G' ⟶ G ⋙ t}
  {j : s ⋙ H' ⟶ H ⋙ t} {a : 𝒜} {b : ℬ} {m c : 𝒯} {e : G.obj a ⊗ H.obj b ⟶ Φ.obj m} {n : ℕ}

/-- Words are natural. -/
theorem exteriorWord_naturality {a₀ : 𝒜} {b₀ : ℬ} {m₀ : 𝒯} {e₀ : G.obj a₀ ⊗ H.obj b₀ ⟶ Φ.obj m₀}
    {p : a₀ ⟶ a} {q : b₀ ⟶ b} {θ : m₀ ⟶ m} (h : (G.map p ⊗ₘ H.map q) ≫ e = e₀ ≫ Φ.map θ)
    {a' : Fin n → 𝒜} {b' : Fin n → ℬ} (f : ∀ r, G.obj (a' r) ⊗ H.obj (b' r) ⟶ Φ.obj c) :
    (G.map (p ▷ _) ⊗ₘ H.map (q ▷ _)) ≫ exteriorWord e f =
      exteriorWord e₀ f ≫ Φ.map (θ ▷ _) := by
  have h₁ := map_comp_joinArrows (F := G.prod H ⋙ tensor _) (a := (a, b))
    (a' := (tensorTuple a', tensorTuple b')) e (joinPow (F := G.prod H ⋙ tensor _) f)
    (Prod.mkHom p q) (𝟙 _)
  have h₂ := joinArrows_comp_map (F := G.prod H ⋙ tensor _) (a := (a₀, b₀))
    (a' := (tensorTuple a', tensorTuple b')) e₀ (joinPow (F := G.prod H ⋙ tensor _) f) θ (𝟙 _)
  rw [(G.prod H ⋙ tensor 𝒵).map_id, Category.id_comp, tensorHom_id] at h₁
  rw [Φ.map_id, Category.comp_id, tensorHom_id] at h₂
  exact h₁.trans ((congrArg (joinArrows (F := G.prod H ⋙ tensor _) (a := (a₀, b₀))
    (a' := (tensorTuple a', tensorTuple b')) · _) h).trans h₂.symm)

/-- **Two neighbouring labels of a word change places.** -/
theorem exteriorWord_exchange [BraidedCategory 𝒜'] [BraidedCategory ℬ'] [BraidedCategory 𝒯]
    [G'.Braided] [H'.Braided] {Φ' : 𝒯 ⥤ 𝒵'} [Φ'.LaxBraided] {κ : Φ ⋙ t ⟶ Φ'}
    [NatTrans.IsMonoidal i] [NatTrans.IsMonoidal j] [NatTrans.IsMonoidal κ] (r : Fin n)
    {a' : Fin (n + 1) → 𝒜} {b' : Fin (n + 1) → ℬ}
    {f : ∀ r, G.obj (a' r) ⊗ H.obj (b' r) ⟶ Φ.obj c} {a₁ : 𝒜'} {b₁ : ℬ'}
    {e₁ : G'.obj a₁ ⊗ H'.obj b₁ ⟶ Φ'.obj m} {a₁' : Fin (n + 1) → 𝒜'} {b₁' : Fin (n + 1) → ℬ'}
    {f₁ : ∀ r, G'.obj (a₁' r) ⊗ H'.obj (b₁' r) ⟶ Φ'.obj c} {p : a₁ ⟶ l.obj a} {q : b₁ ⟶ s.obj b}
    (hp : (G'.map p ⊗ₘ H'.map q) ≫ restrictExterior i j κ e = e₁)
    {x : ∀ u, a₁' (exchangeIndex r u) ⟶ l.obj (a' u)}
    {y : ∀ u, b₁' (exchangeIndex r u) ⟶ s.obj (b' u)}
    (hx : ∀ u, (G'.map (x u) ⊗ₘ H'.map (y u)) ≫ restrictExterior i j κ (f u) =
      f₁ (exchangeIndex r u)) :
    (G'.map (arrowMul l p (exchangeFactors r a₁' ≫ tupleMap l x)) ⊗ₘ
        H'.map (arrowMul s q (exchangeFactors r b₁' ≫ tupleMap s y))) ≫
          restrictExterior i j κ (exteriorWord e f) =
      exteriorWord e₁ f₁ ≫ Φ'.map (m ◁ (gen c n r).hom) := by
  have h := restrictValue_exchange (F := G.prod H ⋙ tensor _) (F' := G'.prod H' ⋙ tensor _)
    (exteriorMap i j) κ (map_braiding_comp_δ G' H') r (A := a) (B := b) (e := e)
    ((restrictValue_exteriorMap i j κ p q e).trans hp) (f := f) (f' := f₁) (x := x) (y := y)
    fun u => (restrictValue_exteriorMap i j κ (x u) (y u) (f u)).trans (hx u)
  exact (restrictValue_exteriorMap i j κ _ _ _).symm.trans h

/-- **A label of a word moves.** -/
theorem exteriorWord_move [G'.Monoidal] [H'.Monoidal] {Φ' : 𝒯 ⥤ 𝒵'} [Φ'.LaxMonoidal]
    {κ : Φ ⋙ t ⟶ Φ'} [NatTrans.IsMonoidal i] [NatTrans.IsMonoidal j] [NatTrans.IsMonoidal κ]
    {a' : Fin (n + 1) → 𝒜} {b' : Fin (n + 1) → ℬ}
    {f : ∀ r, G.obj (a' r) ⊗ H.obj (b' r) ⟶ Φ.obj c} {a₀ a₁ a₂ : 𝒜'} {b₀ b₁ b₂ : ℬ'} {m₀ m₂ : 𝒯}
    {e₀ : G'.obj a₀ ⊗ H'.obj b₀ ⟶ Φ'.obj m₀} {e₁ : G'.obj a₁ ⊗ H'.obj b₁ ⟶ Φ'.obj m}
    {e₂ : G'.obj a₂ ⊗ H'.obj b₂ ⟶ Φ'.obj m₂} {d : a₀ ⟶ a₁ ⊗ a₂} {d' : b₀ ⟶ b₁ ⊗ b₂}
    {θ : m₀ ⟶ m ⊗ m₂} (h₀ : e₀ ≫ Φ'.map θ = (G'.prod H' ⋙ tensor _).map (Prod.mkHom d d') ≫
      joinArrows (F := G'.prod H' ⋙ tensor _) (a := (a₁, b₁)) (a' := (a₂, b₂)) e₁ e₂)
    {a₁' : Fin n → 𝒜'} {b₁' : Fin n → ℬ'} {f₁ : ∀ r, G'.obj (a₁' r) ⊗ H'.obj (b₁' r) ⟶ Φ'.obj c}
    {p : a₁ ⟶ l.obj a} {p' : b₁ ⟶ s.obj b}
    (hp : (G'.map p ⊗ₘ H'.map p') ≫ restrictExterior i j κ e = e₁) {q : a₂ ⟶ l.obj (a' 0)}
    {q' : b₂ ⟶ s.obj (b' 0)} {ι : m₂ ⟶ c}
    (hq : (G'.map q ⊗ₘ H'.map q') ≫ restrictExterior i j κ (f 0) = e₂ ≫ Φ'.map ι)
    {x : ∀ r, a₁' r ⟶ l.obj (a' r.succ)} {y : ∀ r, b₁' r ⟶ s.obj (b' r.succ)}
    (hx : ∀ r, (G'.map (x r) ⊗ₘ H'.map (y r)) ≫ restrictExterior i j κ (f r.succ) = f₁ r) :
    (G'.map (d ▷ _ ≫ (α_ _ _ _).hom ≫ arrowMul l p (arrowMul l q (tupleMap l x))) ⊗ₘ
        H'.map (d' ▷ _ ≫ (α_ _ _ _).hom ≫ arrowMul s p' (arrowMul s q' (tupleMap s y)))) ≫
          restrictExterior i j κ (exteriorWord e f) =
      exteriorWord e₀ f₁ ≫ Φ'.map ((θ ≫ m ◁ ι) ▷ _ ≫ (α_ _ _ _).hom) := by
  have h := restrictValue_move (F := G.prod H ⋙ tensor _) (F' := G'.prod H' ⋙ tensor _)
    (exteriorMap i j) κ (A := a) (B := b) (A₀ := a₀) (B₀ := b₀) (A₁ := a₁) (B₁ := b₁) (A₂ := a₂)
    (B₂ := b₂) (e₀ := e₀) (e₁ := e₁) (e₂ := e₂) h₀ (e := e) (f := f) (f' := f₁) (p := p) (p' := p')
    ((restrictValue_exteriorMap i j κ p p' e).trans hp) (q := q) (q' := q')
    ((restrictValue_exteriorMap i j κ q q' (f 0)).trans hq) (x := x) (y := y)
    fun r => (restrictValue_exteriorMap i j κ (x r) (y r) (f r.succ)).trans (hx r)
  exact (restrictValue_exteriorMap i j κ _ _ _).symm.trans h

/-- **Words of universal arrows are universal.** -/
theorem isTensorUniversal_exteriorWord [BraidedCategory 𝒯] {Φ : 𝒯 ⥤ 𝒵} [Φ.Braided]
    (e : G.obj a ⊗ H.obj b ⟶ Φ.obj m) [IsIso e] {a' : Fin n → 𝒜} {b' : Fin n → ℬ}
    {f : ∀ r, G.obj (a' r) ⊗ H.obj (b' r) ⟶ Φ.obj c} (hf : IsTensorUniversal Φ (tupleMap Φ f)) :
    IsTensorUniversal Φ (exteriorWord e f) := by
  have h₁ : IsTensorUniversal Φ (joinPow (F := G.prod H ⋙ tensor _) f) := by
    obtain ⟨i, j, h⟩ := exists_joinPow_eq (F := G.prod H ⋙ tensor _) (Φ := Φ) f
    exact hf.of_iso i j h
  refine (h₁.tensorLeft m).of_iso ((Functor.Monoidal.μIso (G.prod H ⋙ tensor _) (a, b)
    (tensorTuple a', tensorTuple b')).symm ≪≫ (asIso e ⊗ᵢ Iso.refl _)) (Iso.refl _) ?_
  have h₂ := comp_arrowMul (F := Φ) (a := 𝟙 _) (b := joinPow (F := G.prod H ⋙ tensor _) f) e (𝟙 _)
  rw [Category.comp_id, Category.id_comp] at h₂
  rw [Iso.refl_hom, Φ.map_id, Category.comp_id]
  exact (congrArg (δ (G.prod H ⋙ tensor _) _ _ ≫ ·) h₂).trans (Category.assoc _ _ _).symm

end Monoidal

end Exterior

end SatakeTheory.MainEquivalence
end
