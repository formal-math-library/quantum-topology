/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SmallIndexSubfactors.ExtendedHaagerup.Objects
import Canon.Lemmas.SmallIndexSubfactors.Foundations.FlatWhisker

/-!
# The eight objects from three connections

Let `a` be a self-conjugate connection of a graph to itself with the unit and a connection `d₁` in
it, and let `d₂` and `P` be two more connections. The eight even objects of the extended Haagerup
table are `1`, `d₁`, `d₂`, `P P`, `P d₁`, `P`, `P̄ d₁` and `P̄`, once their rows at one vertex are
those of the table, the five isomorphisms with conjugates hold and seven spaces of morphisms are
non-zero: multiplication on the left and the two summands `1`, `d₁` of `a` give the other
entries.

## Main definitions

* `SmallIndexSubfactors.ExtendedHaagerup.subObjects`: the eight connections.

## Main statement

* `SmallIndexSubfactors.ExtendedHaagerup.exists_evenObjects_of_sub`
-/

open CategoryTheory Limits MonoidalCategory Module Subfactor
open CategoryTheory.ObjectProperty.IsSchurClass (finrank_hom_congr)

namespace SmallIndexSubfactors

namespace ExtendedHaagerup

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [HasBinaryBiproducts C] {K' : ObjectProperty C} {G : C} {K : StringGraph}

/-- The eight connections made of three. -/
noncomputable def subObjects (d₁ d₂ P : ConnCat K) : Fin 8 → ConnCat K :=
  ![𝟙_ _, d₁, d₂, P ⊗ P, P ⊗ d₁, P, connDual P ⊗ d₁, connDual P]

/-- The row of a product whose left factor has a unit row is a row of the right factor. -/
theorem rowAt_tensor_of_row {γ δ : ConnCat K} {o y : K.V}
    (h : ∀ x, rowAt γ o x = if y = x then 1 else 0) (x : K.V) :
    rowAt (γ ⊗ δ) o x = rowAt δ y x :=
  (Connection.count_comp (K := K) (L := K) (M := K) γ δ o x).trans
    ((Finset.sum_congr rfl fun z _ => congrArg (· * rowAt δ z x) (h z)).trans (by simp))

/-- A connection with a unit row has at most one pair of parallel edges there. -/
theorem sum_rowAt_mul_self_le_one {γ : ConnCat K} {o y : K.V}
    (h : ∀ x, rowAt γ o x = if y = x then 1 else 0) : ∑ x, rowAt γ o x * rowAt γ o x ≤ 1 := by
  simp [h]

/-- **The eight objects from three connections.** -/
theorem exists_evenObjects_of_sub (hK : K.IsConnected) (a d₁ d₂ P : ConnCat K) (o : K.V)
    (w : Fin 8 → K.V) (hw : Function.Injective w) (hw₀ : w 0 = o)
    (hd₁ : ∀ x, rowAt d₁ o x = if w 1 = x then 1 else 0)
    (hd₂ : ∀ x, rowAt d₂ o x = if w 2 = x then 1 else 0)
    (hP : ∀ x, rowAt P o x = if w 5 = x then 1 else 0)
    (hP' : ∀ x, rowAt P x o = if w 7 = x then 1 else 0)
    (hPP : ∀ x, rowAt P (w 5) x = if w 3 = x then 1 else 0)
    (hPd₁ : ∀ x, rowAt d₁ (w 5) x = if w 4 = x then 1 else 0)
    (hP'd₁ : ∀ x, rowAt d₁ (w 7) x = if w 6 = x then 1 else 0)
    (ha : ∀ i x, rowAt a (w i) x = ∑ j, evenTable i j * if w j = x then 1 else 0)
    (hconj : Nonempty (connDual a ≅ a)) (hau : 0 < finrank ℂ (𝟙_ _ ⟶ a))
    (hav : 0 < finrank ℂ (d₁ ⟶ a))
    (e₁ : Nonempty (d₁ ≅ connDual d₁)) (e₂ : Nonempty (d₂ ≅ connDual d₂))
    (e₅₅ : Nonempty (P ⊗ P ≅ connDual P ⊗ connDual P))
    (e₁₇ : Nonempty (d₁ ⊗ connDual P ≅ P ⊗ d₁))
    (e₁₅ : Nonempty (d₁ ⊗ P ≅ connDual P ⊗ d₁))
    (f₁₁ : 0 < finrank ℂ (d₁ ⟶ d₁ ⊗ d₁)) (f₁₂ : 0 < finrank ℂ (d₂ ⟶ d₁ ⊗ d₁))
    (f₂₂ : 0 < finrank ℂ (d₂ ⟶ d₂ ⊗ d₁)) (f₂₃ : 0 < finrank ℂ (P ⊗ P ⟶ d₂ ⊗ d₁))
    (f₃₃ : 0 < finrank ℂ (P ⊗ P ⟶ (P ⊗ P) ⊗ d₁)) (f₄₃ : 0 < finrank ℂ (P ⊗ P ⟶ P ⊗ d₂))
    (f₄₆ : 0 < finrank ℂ (connDual P ⊗ d₁ ⟶ P ⊗ d₂))
    (Φ : ConnCat K ⥤ C) [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ] [Φ.Full] [Φ.Faithful]
    (hK' : K'.IsFrobeniusClass ℂ G) (hΦ : ∀ γ, K' (Φ.obj γ)) (e : Φ.obj a ≅ G) :
    ∃ T : Fin 8 → C, IsEvenObjects K' G T := by
  -- the rows
  have hP₇ : ∀ x, rowAt (connDual P) o x = if w 7 = x then 1 else 0 := fun x =>
    (Connection.count_dual (K := K) (L := K) P o x).trans (hP' x)
  have hone : ∀ x, rowAt (𝟙_ (ConnCat K)) o x = if w 0 = x then 1 else 0 := fun x =>
    (Connection.count_ofAut (K := K) (Equiv.refl K.V) (fun _ _ => Iff.rfl) (fun _ => Iff.rfl)
      (fun _ => rfl) o x).trans (by rw [hw₀]; rfl)
  have hrow : ∀ i x, rowAt (subObjects d₁ d₂ P i) o x = if w i = x then 1 else 0 := fun i x =>
    match i with
    | 0 => hone x
    | 1 => hd₁ x
    | 2 => hd₂ x
    | 3 => (rowAt_tensor_of_row hP x).trans (hPP x)
    | 4 => (rowAt_tensor_of_row hP x).trans (hPd₁ x)
    | 5 => hP x
    | 6 => (rowAt_tensor_of_row hP₇ x).trans (hP'd₁ x)
    | 7 => hP₇ x
  have hid : ∀ i, 0 < finrank ℂ (subObjects d₁ d₂ P i ⟶ subObjects d₁ d₂ P i) := fun i =>
    finrank_end_pos hK _ (a := o) (b := w i) (ne_of_eq_of_ne (hrow i (w i)) (by simp))
  -- the two summands of `a`
  have h₁ := sum_rowAt_mul_self_le_one hd₁
  have hsplit : ∀ X Y : ConnCat K,
      finrank ℂ (X ⟶ Y) + finrank ℂ (X ⟶ Y ⊗ d₁) ≤ finrank ℂ (X ⟶ Y ⊗ a) := by
    intro X Y
    have := Connection.finite_hom hK (𝟙_ _) a
    have := Connection.finite_hom hK d₁ a
    obtain ⟨u, hu⟩ := finrank_pos_iff_exists_ne_zero.1 hau
    obtain ⟨v, hv⟩ := finrank_pos_iff_exists_ne_zero.1 hav
    rw [finrank_hom_congr (Iso.refl X) (ρ_ Y).symm]
    exact finrank_hom_add_le_tensor hK o X Y a _ d₁ (sum_rowAt_mul_self_le_one hone) h₁
      (Finset.sum_eq_zero fun x _ => (congrArg₂ (· * ·) (hone x) (hd₁ x)).trans (by
        split_ifs with h h'
        · exact absurd (hw (h.trans h'.symm)) (by decide)
        all_goals rfl))
      _ ((homEquivFlat hK _ a).map_ne_zero_iff.2 hu) _
      ((homEquivFlat hK d₁ a).map_ne_zero_iff.2 hv)
  have hsub : ∀ {X Y : ConnCat K}, 0 < finrank ℂ (X ⟶ Y ⊗ d₁) → 1 ≤ finrank ℂ (X ⟶ Y ⊗ a) :=
    fun {X Y} h => le_trans h ((Nat.le_add_left _ _).trans (hsplit X Y))
  have hdiag : ∀ {X : ConnCat K}, 0 < finrank ℂ (X ⟶ X) → 1 ≤ finrank ℂ (X ⟶ X ⊗ a) :=
    fun {X} h => le_trans h ((Nat.le_add_right _ _).trans (hsplit X X))
  have htwo : ∀ {X : ConnCat K}, 0 < finrank ℂ (X ⟶ X) → 0 < finrank ℂ (X ⟶ X ⊗ d₁) →
      2 ≤ finrank ℂ (X ⟶ X ⊗ a) :=
    fun {X} h h' => le_trans (Nat.add_le_add h h') (hsplit X X)
  -- multiplication on the left by `P` and by its conjugate
  have hwhisker : ∀ Y : ConnCat K, 0 < finrank ℂ (Y ⊗ d₁ ⟶ (Y ⊗ d₁) ⊗ d₁) := fun Y => by
    rw [finrank_hom_congr (Iso.refl _) (α_ Y d₁ d₁)]
    exact lt_of_lt_of_le f₁₁ (finrank_hom_le_whiskerLeft hK Y d₁ (d₁ ⊗ d₁))
  have hd₁₁ : ∀ {X : ConnCat K}, 0 < finrank ℂ (X ⟶ P ⊗ d₂) →
      0 < finrank ℂ (X ⟶ (P ⊗ d₁) ⊗ d₁) := fun {X} h => by
    rw [finrank_hom_congr (Iso.refl X) (α_ P d₁ d₁)]
    exact lt_of_lt_of_le h
      (finrank_hom_le_tensor hK o X P (d₁ ⊗ d₁) d₂ (sum_rowAt_mul_self_le_one hd₂) f₁₂)
  -- the conjugates
  obtain ⟨i₁⟩ := e₁
  obtain ⟨i₂⟩ := e₂
  obtain ⟨i₅₅⟩ := e₅₅
  obtain ⟨i₁₇⟩ := e₁₇
  obtain ⟨i₁₅⟩ := e₁₅
  obtain ⟨j₅₅⟩ := nonempty_connDual_tensor_iso P P
  obtain ⟨j₅₁⟩ := nonempty_connDual_tensor_iso P d₁
  obtain ⟨j₇₁⟩ := nonempty_connDual_tensor_iso (connDual P) d₁
  obtain ⟨j₀⟩ := nonempty_connDual_unit_iso K
  have i₄ : P ⊗ d₁ ≅ connDual (P ⊗ d₁) :=
    i₁₇.symm ≪≫ whiskerRightIso i₁ (connDual P) ≪≫ j₅₁.symm
  have i₆ : connDual P ⊗ d₁ ≅ connDual (connDual P ⊗ d₁) :=
    i₁₅.symm ≪≫ whiskerRightIso i₁ P ≪≫ j₇₁.symm
  have hdual : ∀ i, Nonempty (subObjects d₁ d₂ P (swap i) ≅ connDual (subObjects d₁ d₂ P i)) :=
    fun i => match i with
    | 0 => ⟨j₀.symm⟩
    | 1 => ⟨i₁⟩
    | 2 => ⟨i₂⟩
    | 3 => ⟨i₅₅ ≪≫ j₅₅.symm⟩
    | 4 => ⟨i₄⟩
    | 5 => ⟨Iso.refl _⟩
    | 6 => ⟨i₆⟩
    | 7 => ⟨Iso.refl _⟩
  -- conjugation carries the entry `(4, 3)` to the entry `(6, 3)`
  have h₆₃ : 0 < finrank ℂ (P ⊗ P ⟶ (connDual P ⊗ d₁) ⊗ d₁) := by
    obtain ⟨j⟩ := nonempty_connDual_tensor_iso (connDual P ⊗ d₁) d₁
    rw [← finrank_hom_connDual hK]
    have hi : (P ⊗ d₁) ⊗ d₁ ≅ connDual ((connDual P ⊗ d₁) ⊗ d₁) :=
      whiskerRightIso i₁₇.symm d₁ ≪≫ α_ d₁ (connDual P) d₁ ≪≫
        MonoidalCategory.tensorIso i₁ i₆ ≪≫ j.symm
    rw [finrank_hom_congr hi.symm (j₅₅ ≪≫ i₅₅.symm), finrank_hom_comm hK]
    exact hd₁₁ f₄₃
  refine exists_evenObjects_of_rows hK a (subObjects d₁ d₂ P) o w hw ⟨Iso.refl _⟩
    (fun i h => (hid i).ne' ?_) hrow (fun i x => (rowAt_tensor_of_row (hrow i) x).trans (ha i x))
    (fun i j => ?_) hconj hdual Φ hK' hΦ e
  · have : Subsingleton (subObjects d₁ d₂ P i ⟶ subObjects d₁ d₂ P i) :=
      ⟨fun f g => by rw [← Category.comp_id f, ← Category.comp_id g, h, comp_zero, comp_zero]⟩
    exact Module.finrank_zero_of_subsingleton
  · by_cases h0 : evenTable i j = 0
    · exact .inl (h0 ▸ Nat.zero_le _)
    let S : List (Fin 8 × Fin 8) := [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6),
      (7, 7), (0, 1), (1, 2), (2, 3), (4, 3), (6, 3), (4, 6), (5, 4), (7, 6)]
    have hmain : ∀ p ∈ S, evenTable p.1 p.2 ≤
        finrank ℂ (subObjects d₁ d₂ P p.2 ⟶ subObjects d₁ d₂ P p.1 ⊗ a) := by
      simp only [S, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨hdiag (hid 0), htwo (hid 1) f₁₁, htwo (hid 2) f₂₂, htwo (hid 3) f₃₃,
        htwo (hid 4) (hwhisker P), hdiag (hid 5), htwo (hid 6) (hwhisker (connDual P)),
        hdiag (hid 7), hsub ?_, hsub f₁₂, hsub f₂₃, hsub (hd₁₁ f₄₃), hsub h₆₃, hsub (hd₁₁ f₄₆),
        hsub (hid 4), hsub (hid 6)⟩
      exact (hid 1).trans_eq (finrank_hom_congr (Iso.refl d₁) (λ_ d₁).symm)
    have hmem : (i, j) ∈ S ∨ (j, i) ∈ S := by
      revert i j
      decide +kernel
    exact hmem.imp (hmain (i, j)) (hmain (j, i))

end ExtendedHaagerup

end SmallIndexSubfactors
