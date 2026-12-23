/-
A functor with corresponding functionals between categories of the same rank is an equivalence.
-/
import Canon.Lemmas.Semisimple.SchurFamily
import Canon.Lemmas.StatementNotions.Functional.Tensorator
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SimpleClassDecomposition
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# Letters and simple objects

Let a functor `G : B ⥤ A` between multifusion categories carry a family of isomorphisms between the
functionals of words.  The pairings of the letters of `B` show that different simple letters have
different simple objects of `A` as summands.  So if `A` has no more simple objects than `B`, then
every simple object is a summand of a letter, and `G` is an equivalence.

## Main results

* `StatementNotions.Functional.HasSimples.eq_of_functionals`: functionals of products with letters
  detect morphisms if every simple object is a summand of a letter.
* `StatementNotions.Functional.Family.isEquivalence`: the functor of letters is an equivalence.
-/

open CategoryTheory MonoidalCategory Limits TensorCat

universe v v₀ u u₀ w t

namespace StatementNotions.Functional

section

variable {B : Type u₀} [Category.{v₀} B] {A : Type u} [Category.{v} A] [Preadditive A]

/-- Every simple object is a summand of a value of the functor. -/
def HasSimples (G : B ⥤ A) : Prop :=
  ∀ s : SimpleClass A, ∃ (X : B) (i : s.out ⟶ G.obj X) (p : G.obj X ⟶ s.out), i ≫ p = 𝟙 _

/-- Functionals of products with letters detect the first factor. -/
theorem HasSimples.eq_of_functionals [MonoidalCategory A] [BraidedCategory A]
    [RightRigidCategory A] [MonoidalPreadditive A] [IsSemisimple A] {G : B ⥤ A} (hG : HasSimples G)
    {a a' : A} {j j' : a' ⟶ a}
    (h : ∀ (W : B) (φ : a ⊗ G.obj W ⟶ 𝟙_ A), j ▷ G.obj W ≫ φ = j' ▷ G.obj W ≫ φ) : j = j' := by
  let _ : ExactPairing aᘁ a := BraidedCategory.exactPairing_swap _ _
  obtain ⟨D⟩ := IsSemisimpleObject.nonempty_decomposition (IsSemisimple.isSemisimpleObject aᘁ)
  suffices h₁ : j ▷ aᘁ ≫ ε_ aᘁ a = j' ▷ aᘁ ≫ ε_ aᘁ a by
    rw [← eq_of_evaluation (d := aᘁ) j, ← eq_of_evaluation (d := aᘁ) j', h₁]
  have h₂ : ∑ n, a ◁ (D.π n ≫ D.ι n) = 𝟙 _ := by
    rw [← whiskerLeft_sum, D.total, whiskerLeft_id]
  rw [← Category.id_comp (ε_ aᘁ a), ← h₂, Preadditive.sum_comp, Preadditive.comp_sum,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  obtain ⟨X, i, p, hip⟩ := hG (D.idx n)
  have h₃ : D.π n ≫ D.ι n = (D.π n ≫ i) ≫ p ≫ D.ι n := by
    rw [Category.assoc, reassoc_of% hip]
  rw [h₃, whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc j (D.π n ≫ i),
    ← whisker_exchange_assoc j' (D.π n ≫ i), h]

end

namespace Family

variable {k : Type w} [Field k]
  {B : Type u₀} [Category.{v₀} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B]
  {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A]
  {G : B ⥤ A} {e₀ : 𝟭 B ⟶ 𝟭 B} {e : 𝟭 A ⟶ 𝟭 A} (T : Family.{v, v₀, u, u₀, w, t} k G e₀ e)

theorem map_letter_right (X : B) {Y Y' : B} (g : Y ⟶ Y') (φ : G.obj X ⊗ G.obj Y' ⟶ 𝟙_ A) :
    T.map (T.mul (T.of X) (T.of Y)) (G.obj X ◁ G.map g ≫ φ) =
      X ◁ g ≫ T.map (T.mul (T.of X) (T.of Y')) φ :=
  ((T.corr_letter g).whiskerLeft (T.of X)).map_comp φ

variable [RightRigidCategory B]

include T in
/-- The functor of letters is faithful. -/
theorem faithful : G.Faithful where
  map_injective {X X'} f f' h := by
    let _ : ExactPairing (X')ᘁ X' := BraidedCategory.exactPairing_swap _ _
    refine eq_of_functionals (𝟭 B) (d := (X')ᘁ) fun Y ψ => ?_
    obtain ⟨φ, rfl⟩ := (T.map (T.mul (T.of X') (T.of Y))).surjective ψ
    exact (T.map_letter f _ φ).symm.trans ((congrArg _ (by rw [h])).trans (T.map_letter f' _ φ))

variable [RightRigidCategory A] [MonoidalPreadditive A] [IsSemisimple A]

include T in
/-- The functor of letters is full if every simple object is a summand of a letter. -/
theorem full (hG : HasSimples G) : G.Full where
  map_surjective {X X'} h := by
    let _ : ExactPairing (X')ᘁ X' := BraidedCategory.exactPairing_swap _ _
    let N (Y : B) (ψ : X' ⊗ Y ⟶ 𝟙_ B) : X ⊗ Y ⟶ 𝟙_ B := T.map (T.mul (T.of X) (T.of Y))
      (h ▷ G.obj Y ≫ (T.map (T.mul (T.of X') (T.of Y))).symm ψ)
    obtain ⟨f, hf⟩ := exists_of_functionals (𝟭 B) (d := (X')ᘁ) N fun {Y Y'} g ψ => by
      obtain ⟨φ, rfl⟩ := (T.map (T.mul (T.of X') (T.of Y'))).surjective ψ
      change N Y (X' ◁ g ≫ _) = X ◁ g ≫ N Y' _
      simp only [N]
      rw [← map_letter_right, ← map_letter_right, LinearEquiv.symm_apply_apply,
        LinearEquiv.symm_apply_apply, whisker_exchange_assoc]
    refine ⟨f, hG.eq_of_functionals fun Y φ => (T.map (T.mul (T.of X) (T.of Y))).injective ?_⟩
    refine (T.map_letter f _ φ).trans ((hf Y _).symm.trans ?_)
    simp only [N]
    rw [LinearEquiv.symm_apply_apply]

variable [MonoidalPreadditive B]

omit [RightRigidCategory B] in
include T in
/-- The functor of letters is additive if every simple object is a summand of a letter. -/
theorem additive (hG : HasSimples G) : G.Additive where
  map_add {X X' f g} := hG.eq_of_functionals fun Y φ =>
    (T.map (T.mul (T.of X) (T.of Y))).injective <| by
      rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, map_add]
      refine (T.map_letter (f + g) _ φ).trans ?_
      rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, T.map_letter, T.map_letter]

omit [RightRigidCategory B] in
include T in
/-- The functor of letters is linear if every simple object is a summand of a letter. -/
theorem linear [MonoidalLinear k B] [MonoidalLinear k A] (hG : HasSimples G) : G.Linear k where
  map_smul {X X'} f r := hG.eq_of_functionals fun Y φ =>
    (T.map (T.mul (T.of X) (T.of Y))).injective <| by
      rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, map_smul]
      refine (T.map_letter (r • f) _ φ).trans ?_
      rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, T.map_letter]

variable [IsLocallyFinite k B] [Finite (SimpleClass A)]

omit [RightRigidCategory A] in
include T in
/-- If there are no more simple objects than simple letters, each is a summand of a simple
letter. -/
theorem exists_simple_letter (h : rank A ≤ rank B) (x : SimpleClass A) :
    ∃ (s : SimpleClass B) (i : x.out ⟶ G.obj s.out) (p : G.obj s.out ⟶ x.out), i ≫ p = 𝟙 _ := by
  let φ (s : SimpleClass B) : G.obj s.out ⊗ G.obj s.outᘁ ⟶ 𝟙_ A :=
    (T.map (T.mul (T.of s.out) (T.of s.outᘁ))).symm ((β_ _ _).hom ≫ ε_ s.out s.outᘁ)
  have h₁ (s : SimpleClass B) : ∃ (x : SimpleClass A) (i : x.out ⟶ G.obj s.out)
      (p : G.obj s.out ⟶ x.out), i ≫ p = 𝟙 _ ∧ i ▷ G.obj s.outᘁ ≫ φ s ≠ 0 := by
    obtain ⟨D⟩ := IsSemisimpleObject.nonempty_decomposition
      (IsSemisimple.isSemisimpleObject (G.obj s.out))
    by_contra! H
    have h₂ : φ s = 0 := by
      rw [← Category.id_comp (φ s), ← id_whiskerRight, ← D.total, sum_whiskerRight,
        Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun n _ => ?_
      rw [comp_whiskerRight, Category.assoc, H _ _ _ (D.ι_π n), comp_zero]
    rw [LinearEquiv.map_eq_zero_iff] at h₂
    have h₃ := ExactPairing.evaluation_coevaluation s.out s.outᘁ
    rw [(cancel_epi (β_ s.out s.outᘁ).hom).1 (h₂.trans comp_zero.symm),
      MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero] at h₃
    refine s.id_out_ne_zero ?_
    rw [← cancel_epi (λ_ s.out).hom, ← cancel_mono (ρ_ s.out).inv]
    simpa using h₃.symm
  choose a ha using h₁
  have ha' : Function.Injective a := fun s s' hs => by
    obtain ⟨i, p, hip, -⟩ := ha s
    have h' := ha s'
    rw [← hs] at h'
    obtain ⟨i', -, -, h'⟩ := h'
    by_contra hne
    have h₂ (f : s'.outᘁ ⊗ s.out ⟶ 𝟙_ B) : f = 0 :=
      (tensorLeftHomEquiv s.out s'.out s'.outᘁ (𝟙_ B)).injective <| by
        rw [← cancel_mono (ρ_ s'.out).hom, hom_eq_zero_of_ne k hne (_ ≫ _)]
        exact (hom_eq_zero_of_ne k hne _).symm
    have h₃ : p ▷ G.obj s'.outᘁ ≫ i' ▷ G.obj s'.outᘁ ≫ φ s' = 0 :=
      (T.map (T.mul (T.of s.out) (T.of s'.outᘁ))).injective <| by
        rw [map_zero]
        exact (cancel_epi (β_ s.out s'.outᘁ).inv).1 ((h₂ _).trans comp_zero.symm)
    refine h' ?_
    have h₄ := congrArg (i ▷ G.obj s'.outᘁ ≫ ·) h₃
    rwa [← comp_whiskerRight_assoc, hip, id_whiskerRight, Category.id_comp, comp_zero] at h₄
  obtain ⟨s, rfl⟩ := (ha'.bijective_of_nat_card_le h).surjective x
  obtain ⟨i, p, h₂, -⟩ := ha s
  exact ⟨s, i, p, h₂⟩

include T in
/-- **The functor of letters is an equivalence** if there are no more simple objects than simple
letters. -/
theorem isEquivalence [IsAlgClosed k] [MonoidalLinear k B] [MonoidalLinear k A]
    (h : rank A ≤ rank B) : G.Additive ∧ G.Linear k ∧ G.IsEquivalence := by
  have hx := T.exists_simple_letter h
  have hG : HasSimples G := fun x => by
    obtain ⟨s, h⟩ := hx x
    exact ⟨s.out, h⟩
  have := T.faithful
  have := T.full hG
  have := T.additive hG
  have := T.linear hG
  have := IsLocallyFinite.hasFiniteBiproducts k B
  refine ⟨‹_›, ‹_›, { essSurj := ⟨fun R => ?_⟩ }⟩
  have hi (x : SimpleClass A) : ∃ X : B, Nonempty (G.obj X ≅ x.out) := by
    obtain ⟨s, i, p, hip⟩ := hx x
    obtain ⟨t, ht⟩ := exists_eq_smul_id_out k s (G.preimage (p ≫ i))
    have h₁ : p ≫ i = t • 𝟙 _ := by
      rw [← G.map_preimage (p ≫ i), ht, G.map_smul, G.map_id]
    have h₂ : t • i = i := by
      have := congrArg (i ≫ ·) h₁
      simpa [reassoc_of% hip] using this.symm
    have h₃ : t = 1 := by
      by_contra hne
      have h₄ : (t - 1) • i = 0 := by
        rw [sub_smul, one_smul, h₂, sub_self]
      have h₅ : i = 0 := (smul_eq_zero.1 h₄).resolve_left (sub_ne_zero.2 hne)
      exact x.id_out_ne_zero (by rw [← hip, h₅, zero_comp])
    exact ⟨s.out, ⟨⟨p, i, by rw [h₁, h₃, one_smul], hip⟩⟩⟩
  choose X u using hi
  obtain ⟨D⟩ := IsSemisimpleObject.nonempty_decomposition (IsSemisimple.isSemisimpleObject R)
  obtain ⟨b, hb', ⟨hb⟩⟩ := D.exists_bicone
  have : HasBiproduct fun n => (D.idx n).out := HasBiproduct.mk ⟨b, hb⟩
  exact ⟨⨁ fun n => X (D.idx n), ⟨G.mapBiproduct _ ≪≫
    biproduct.mapIso (fun n => (u (D.idx n)).some) ≪≫
      (biproduct.uniqueUpToIso _ hb).symm ≪≫ eqToIso hb'⟩⟩

end Family

end StatementNotions.Functional
