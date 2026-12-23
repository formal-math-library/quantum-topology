/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesAssociator
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.PulledProducts

/-!
# Products of values on spaces that compose

Let spaces `Y a b` for pairs of levels compose, and let some objects of a monoidal category have
values in monoidal categories over the spaces.  Maps `s i ⊗ s j ⟶ s l` may have products of the
values over the composites.

## Main definitions

* `SatakeTheory.SystemProducts`: such products, associative up to constants.
* `SatakeTheory.SystemProducts.ofIso`: products of isomorphic values.
-/

noncomputable section

universe t v v' u u' v₂ u₂

open CategoryTheory LanglandsSatake MonoidalCategory

namespace SatakeTheory

section Tensor

variable {ℋ : Type*} [Category* ℋ] [MonoidalCategory ℋ] {A A' B B' C C' T T' D D' : ℋ}
  (a : A' ⟶ A) (b : B' ⟶ B) (c : C' ⟶ C) (t : T ≅ T') (d : D ⟶ D')

/-- Products of three isomorphic objects that begin with the first two. -/
theorem tensorHom_whiskerRight_comp (x : A ⊗ B ⟶ T) (y : T ⊗ C ⟶ D) :
    ((a ⊗ₘ b) ≫ x ≫ t.hom) ▷ C' ≫ (t.inv ⊗ₘ c) ≫ y ≫ d = ((a ⊗ₘ b) ⊗ₘ c) ≫ (x ▷ C ≫ y) ≫ d := by
  simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Category.id_comp]

/-- Products of three isomorphic objects that begin with the last two. -/
theorem associator_whiskerLeft_comp (x : B ⊗ C ⟶ T) (y : A ⊗ T ⟶ D) :
    (α_ _ _ _).hom ≫ A' ◁ ((b ⊗ₘ c) ≫ x ≫ t.hom) ≫ (a ⊗ₘ t.inv) ≫ y ≫ d =
      ((a ⊗ₘ b) ⊗ₘ c) ≫ ((α_ _ _ _).hom ≫ A ◁ x ≫ y) ≫ d := by
  simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Category.id_comp, associator_naturality_assoc]

end Tensor

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ} {𝒞 : V → Type u₂}
  [∀ P, Category.{v₂} (𝒞 P)] [∀ P, MonoidalCategory (𝒞 P)] [∀ P, Preadditive (𝒞 P)]
  {pull : ∀ {P Q : V}, (P ⟶ Q) → 𝒞 Q ⥤ 𝒞 P} [∀ {P Q : V} (f : P ⟶ Q), (pull f).Monoidal]
  (κ : PullbackComp pull) (N : AssociatorSystem E)
  (fst : ∀ P Q : V, (E.tensor.obj P).obj Q ⟶ P) (snd : ∀ P Q : V, (E.tensor.obj P).obj Q ⟶ Q)
  {k : Type t} [Field k] {Y : ℕ → ℕ → V}
  (μ : ∀ {a b c}, a ≤ b → b ≤ c → ((E.tensor.obj (Y b c)).obj (Y a b) ⟶ Y a c))
  {𝒮 : Type*} [Category* 𝒮] [MonoidalCategory 𝒮] [Preadditive 𝒮] [Linear k 𝒮] {I : Type*}
  (s : I → 𝒮) {n : I → ℕ} {K K' : ∀ (i : I) {a b : ℕ}, a + n i ≤ b → 𝒞 (Y a b)}
  (z : ∀ (i : I) {a b : ℕ} (h : a + n i ≤ b), k → (K i h ⟶ K i h))
  {z' : ∀ (i : I) {a b : ℕ} (h : a + n i ≤ b), k → (K' i h ⟶ K' i h)}

omit [∀ P, Preadditive (𝒞 P)] in
/-- Pulled back products of isomorphic values. -/
theorem PullbackComp.pullMul_map {X' X Y₁ Y₂ Y₃ : V} {φ : X' ⟶ X} {f : X ⟶ Y₁} {g : X ⟶ Y₂}
    {h : X ⟶ Y₃} {f' : X' ⟶ Y₁} {g' : X' ⟶ Y₂} {h' : X' ⟶ Y₃} {A A' : 𝒞 Y₁} {B B' : 𝒞 Y₂}
    {C C' : 𝒞 Y₃} (w₁ : φ ≫ f = f') (w₂ : φ ≫ g = g') (w₃ : φ ≫ h = h') (a : A' ⟶ A) (b : B' ⟶ B)
    (c : C ⟶ C') (x : (pull f).obj A ⊗ (pull g).obj B ⟶ (pull h).obj C) :
    κ.pullMul w₁ w₂ w₃ (((pull f).map a ⊗ₘ (pull g).map b) ≫ x ≫ (pull h).map c) =
      ((pull f').map a ⊗ₘ (pull g').map b) ≫ κ.pullMul w₁ w₂ w₃ x ≫ (pull h').map c := by
  rw [κ.pullHom_comp_pullMul w₁ w₂ w₃ w₁ w₂ w₃, κ.pullHom_map, κ.pullHom_map, κ.pullHom_map]

/-- **Products of values on spaces that compose.** -/
structure SystemProducts where
  /-- The product that belongs to a map. -/
  toHom (i j l : I) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hi : b + n i ≤ c) (hj : a + n j ≤ b)
    (hl : a + n l ≤ c) : (s i ⊗ s j ⟶ s l) →+ ((pull (fst (Y b c) (Y a b))).obj (K i hi) ⊗
      (pull (snd (Y b c) (Y a b))).obj (K j hj) ⟶ (pull (μ hab hbc)).obj (K l hl))
  toHom_smul {i j l : I} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hi : b + n i ≤ c)
    (hj : a + n j ≤ b) (hl : a + n l ≤ c) (r : k) (p : s i ⊗ s j ⟶ s l) :
    toHom i j l hab hbc hi hj hl (r • p) =
      toHom i j l hab hbc hi hj hl p ≫ (pull _).map (z l hl r)
  injective (i j l : I) : ∃ N, ∀ {a b c : ℕ} (hab : a + N ≤ b) (hbc : b + N ≤ c) (hi : b + n i ≤ c)
    (hj : a + n j ≤ b) (hl : a + n l ≤ c), Function.Injective
      (toHom i j l (by omega : a ≤ b) (by omega : b ≤ c) hi hj hl)
  /-- The constants. -/
  unit : ℕ → ℕ → ℕ → ℕ → kˣ
  assoc {i j g l : I} {J J' : Type} [Fintype J] [Fintype J'] (m : J → I)
    (p : ∀ x, s i ⊗ s j ⟶ s (m x)) (q : ∀ x, s (m x) ⊗ s g ⟶ s l) (m' : J' → I)
    (p' : ∀ x, s j ⊗ s g ⟶ s (m' x)) (q' : ∀ x, s i ⊗ s (m' x) ⟶ s l)
    (_ : ∑ x, p x ▷ s g ≫ q x = (α_ _ _ _).hom ≫ ∑ x, s i ◁ p' x ≫ q' x) :
    ∃ N₀, ∀ {a b c e : ℕ} (hab : a + N₀ ≤ b) (hbc : b + N₀ ≤ c) (hce : c + N₀ ≤ e)
      (hi : c + n i ≤ e) (hj : b + n j ≤ c) (hg : a + n g ≤ b) (hl : a + n l ≤ e)
      (hm : ∀ x, b + n (m x) ≤ e) (hm' : ∀ x, a + n (m' x) ≤ c)
      {q₁₂ : (E.tensor.obj ((E.tensor.obj (Y c e)).obj (Y b c))).obj (Y a b) ⟶ Y b e}
      {q₂₃ : (E.tensor.obj ((E.tensor.obj (Y c e)).obj (Y b c))).obj (Y a b) ⟶ Y a c}
      {q₁₃ : (E.tensor.obj ((E.tensor.obj (Y c e)).obj (Y b c))).obj (Y a b) ⟶ Y a e}
      {d₀ : (E.tensor.obj ((E.tensor.obj (Y c e)).obj (Y b c))).obj (Y a b) ⟶ _}
      {d₁ : (E.tensor.obj ((E.tensor.obj (Y c e)).obj (Y b c))).obj (Y a b) ⟶ _}
      {d₂ : (E.tensor.obj ((E.tensor.obj (Y c e)).obj (Y b c))).obj (Y a b) ⟶ _}
      (_ : N.assocV _ _ _ ≫ snd _ _ = d₀) (_ : E.tmap (μ (by omega) (by omega)) (𝟙 _) = d₁)
      (_ : N.assocV _ _ _ ≫ E.tmap (𝟙 _) (μ (by omega) (by omega)) = d₂)
      (s₃ : fst _ _ ≫ μ (by omega) (by omega) = q₁₂) (t₁ : d₁ ≫ fst _ _ = q₁₂)
      (t₂ : d₁ ≫ snd _ _ = snd _ _) (t₃ : d₁ ≫ μ (by omega) (by omega) = q₁₃)
      (u₁ : d₀ ≫ fst _ _ = fst _ _ ≫ snd _ _) (u₂ : d₀ ≫ snd _ _ = snd _ _)
      (u₃ : d₀ ≫ μ (by omega) (by omega) = q₂₃) (v₁ : d₂ ≫ fst _ _ = fst _ _ ≫ fst _ _)
      (v₂ : d₂ ≫ snd _ _ = q₂₃) (v₃ : d₂ ≫ μ (by omega) (by omega) = q₁₃),
      ∑ x, κ.pullMul rfl rfl s₃ (toHom i j (m x) _ _ hi hj (hm x) (p x)) ▷ _ ≫
          κ.pullMul t₁ t₂ t₃ (toHom (m x) g l _ _ (hm x) hg hl ((unit a b c e : k) • q x)) =
        ∑ x, (α_ _ _ _).hom ≫ _ ◁ κ.pullMul u₁ u₂ u₃ (toHom j g (m' x) _ _ hj hg (hm' x) (p' x)) ≫
          κ.pullMul v₁ v₂ v₃ (toHom i (m' x) l _ _ hi (hm' x) hl (q' x))

section

variable {κ N fst snd μ s z} (P : SystemProducts κ N fst snd μ s z)
  (ε : ∀ (i : I) {a b : ℕ} (h : a + n i ≤ b), K i h ≅ K' i h)
  (hε : ∀ (i : I) {a b : ℕ} (h : a + n i ≤ b) (r : k), z i h r ≫ (ε i h).hom =
    (ε i h).hom ≫ z' i h r)

/-- Products of isomorphic values. -/
def SystemProducts.ofIso : SystemProducts κ N fst snd μ s z' where
  toHom i j l {a b c} hab hbc hi hj hl := AddMonoidHom.mk' (fun p =>
    ((pull (fst (Y b c) (Y a b))).map (ε i hi).inv ⊗ₘ (pull (snd (Y b c) (Y a b))).map
      (ε j hj).inv) ≫ P.toHom i j l hab hbc hi hj hl p ≫ (pull (μ hab hbc)).map (ε l hl).hom)
        fun p q => by simp
  toHom_smul {i j l a b c} hab hbc hi hj hl r p := by
    simp [P.toHom_smul, ← Functor.map_comp, hε]
  injective i j l := by
    obtain ⟨n₀, h⟩ := P.injective i j l
    refine ⟨n₀, fun {a b c} hab hbc hi hj hl x y hxy => h hab hbc hi hj hl ?_⟩
    simpa [cancel_epi, cancel_mono] using hxy
  unit := P.unit
  assoc {i j g l J J' _ _} m p q m' p' q' h := by
    obtain ⟨n₀, hn⟩ := P.assoc m p q m' p' q' h
    refine ⟨n₀, fun {a b c e} hab hbc hce hi hj hg hl hm hm' q₁₂ q₂₃ q₁₃ d₀ d₁ d₂ e₀ e₁ e₂ s₃
      t₁ t₂ t₃ u₁ u₂ u₃ v₁ v₂ v₃ => ?_⟩
    have key := hn hab hbc hce hi hj hg hl hm hm' e₀ e₁ e₂ s₃ t₁ t₂ t₃ u₁ u₂ u₃ v₁ v₂ v₃
    have h₁ := congrArg (fun x => (((pull (fst _ _ ≫ fst _ _)).map (ε i hi).inv ⊗ₘ
      (pull (fst _ _ ≫ snd _ _)).map (ε j hj).inv) ⊗ₘ (pull (snd _ _)).map (ε g hg).inv) ≫ x ≫
        (pull q₁₃).map (ε l hl).hom) key
    simp only [Preadditive.comp_sum, Preadditive.sum_comp] at h₁
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (h₁.trans
      (Finset.sum_congr rfl fun x _ => ?_))
    · exact (congrArg₂ (fun x y => x ▷ _ ≫ y) (κ.pullMul_map _ _ _ _ _ _ _)
        (κ.pullMul_map _ _ _ _ _ _ _)).trans (tensorHom_whiskerRight_comp _ _ _
          ((pull q₁₂).mapIso (ε (m x) (hm x))) _ _ _)
    · exact (associator_whiskerLeft_comp _ _ _ ((pull q₂₃).mapIso (ε (m' x) (hm' x))) _ _ _).symm
        |>.trans (congrArg₂ (fun x y => (α_ _ _ _).hom ≫ _ ◁ x ≫ y)
          (κ.pullMul_map _ _ _ _ _ _ _).symm (κ.pullMul_map _ _ _ _ _ _ _).symm)

end

end SatakeTheory

end
