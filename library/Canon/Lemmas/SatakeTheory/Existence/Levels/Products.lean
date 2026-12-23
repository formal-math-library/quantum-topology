import Canon.Lemmas.SatakeTheory.Existence.Levels.Quotients
import Canon.Lemmas.SatakeTheory.Existence.Levels.Ratios

/-!
# Products that do not depend on levels

Let `C` be a semisimple monoidal category over an algebraically closed field, let `M₂ A B X` be sets
of bilinear maps from two objects of `C` to a third and `M₃ A B D X` sets of trilinear maps. Suppose
that for each triple of levels `t = (a, b, c)` with large gaps there is a universal bilinear map
`μ t A B` to `A ⊗ B`, natural in `A` and `B`, and that these maps are associative in the form
`μ (a, b, e) ∘ (μ (b, c, e), 1) = μ (a, c, e) ∘ (1, μ (a, b, c))`. Then there are universal bilinear
maps `m A B` to `A ⊗ B` without levels that are natural and associative.

## Main results

* `SatakeTheory.exists_levelFree`: the same in terms of ratios
* `SatakeTheory.exists_levelFree_product`: the products `m A B`
-/

universe w v u t

open CategoryTheory MonoidalCategory TensorCat

namespace SatakeTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Ratios

variable {u : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ → ∀ A B : C, A ⊗ B ⟶ A ⊗ B}
  (hcomp : ∀ A B, ∃ n, ∀ t ∈ wideTriples n, u t t A B = 𝟙 _ ∧ ∀ t' ∈ wideTriples n,
    ∀ t'' ∈ wideTriples n, u t t' A B ≫ u t' t'' A B = u t t'' A B)
  (hnat : ∀ A A' B B' : C, ∃ n, ∀ (f : A ⟶ A') (g : B ⟶ B'), ∀ t ∈ wideTriples n,
    ∀ t' ∈ wideTriples n, (f ⊗ₘ g) ≫ u t t' A' B' = u t t' A B ≫ (f ⊗ₘ g))
  (hassoc : ∀ A B D : C, ∃ n, ∀ a b c e a' b' c' e' : ℕ,
    a + n ≤ b ∧ b + n ≤ c ∧ c + n ≤ e → a' + n ≤ b' ∧ b' + n ≤ c' ∧ c' + n ≤ e' →
    u (b, c, e) (b', c', e') A B ▷ D ≫ u (a, b, e) (a', b', e') (A ⊗ B) D ≫ (α_ A B D).hom =
      (α_ A B D).hom ≫ A ◁ u (a, b, c) (a', b', c') B D ≫ u (a, c, e) (a', c', e') A (B ⊗ D))

include hcomp hnat hassoc in
/-- **Ratios between levels are removed** by automorphisms of the products, one for each triple of
levels, that are natural and compatible with associativity for all objects and levels. -/
theorem exists_levelFree (k : Type w) [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsLocallyFinite k C] [IsSemisimple C]
    [Simple (𝟙_ C)] :
    ∃ v : ℕ × ℕ × ℕ → ∀ A B : C, A ⊗ B ≅ A ⊗ B,
      (∀ t {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'),
        (f ⊗ₘ g) ≫ (v t A' B').hom = (v t A B).hom ≫ (f ⊗ₘ g)) ∧
      (∀ (a b c e : ℕ) (A B D : C), (v (b, c, e) A B).hom ▷ D ≫ (v (a, b, e) (A ⊗ B) D).hom ≫
        (α_ A B D).hom = (α_ A B D).hom ≫ A ◁ (v (a, b, c) B D).hom ≫
          (v (a, c, e) A (B ⊗ D)).hom) ∧
      ∀ A B, ∃ n, ∀ a b c a' b' c' : ℕ, n ≤ a ∧ a + n ≤ b ∧ b + n ≤ c →
        n ≤ a' ∧ a' + n ≤ b' ∧ b' + n ≤ c' →
          (v (a, b, c) A B).hom = u (a, b, c) (a', b', c') A B ≫ (v (a', b', c') A B).hom := by
  have hfin := IsLocallyFinite.finite_hom (k := k) (C := C)
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  choose σ hσ using fun t t' => endomorphism_simple_eq_smul_id k (leftRatio u t t' (𝟙_ C))
  obtain ⟨w, h₁, h₂, h₃⟩ := exists_ratio hcomp hnat hassoc (fun t t' => (hσ t t').symm)
    (id_nonzero _)
  obtain ⟨f, hn, hf⟩ := exists_naturalQuotient k antitone_widePairs
    (fun n => ⟨(n, n + n), mem_widePairs.2 (by omega)⟩) w h₁ h₂
  have hi : ∀ p {X Y : C} (h : X ⟶ Y), h ≫ (f p Y).inv = (f p X).inv ≫ h := fun p X Y h => by
    rw [Iso.comp_inv_eq, Category.assoc, hn, Iso.inv_hom_id_assoc]
  have hf' : ∀ X, ∃ n, ∀ p ∈ widePairs n, ∀ p' ∈ widePairs n,
      (f p' X).inv ≫ w p p' X = (f p X).inv := fun X => by
    obtain ⟨n, h⟩ := hf X
    refine ⟨n, fun p hp p' hp' => ?_⟩
    rw [Iso.inv_comp_eq, h p hp p' hp', ← hn, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨fun t A B => ((f t.2 A).symm ⊗ᵢ (f (t.1, t.2.1) B).symm) ≪≫ f (t.1, t.2.2) (A ⊗ B),
    fun t A A' B B' g g' => ?_, fun a b c e A B D => ?_, fun A B => ?_⟩
  · simp only [Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Category.assoc]
    rw [tensorHom_comp_tensorHom_assoc, hi, hi, ← tensorHom_comp_tensorHom_assoc, hn]
  · simp only [Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Category.assoc]
    rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Iso.hom_inv_id, Category.comp_id, Category.comp_id, Category.id_comp, Category.id_comp, ← hn,
      associator_naturality_assoc]
  · obtain ⟨n₁, e₁⟩ := hf' A
    obtain ⟨n₂, e₂⟩ := hf' B
    obtain ⟨n₃, e₃⟩ := hf (A ⊗ B)
    obtain ⟨n₄, e₄⟩ := h₃ A B
    obtain ⟨n₅, e₅⟩ := hnat A A B B
    refine ⟨n₁ + n₂ + n₃ + n₄ + n₅, fun b c e b' c' e' h h' => ?_⟩
    simp only [Iso.trans_hom, tensorIso_hom, Iso.symm_hom]
    rw [e₃ (b, e) (mem_widePairs.2 (by omega)) (b', e') (mem_widePairs.2 (by omega)),
      ← reassoc_of% e₅ (f (c', e') A).inv (f (b', c') B).inv (b, c, e)
        (mem_wideTriples.2 (by omega)) (b', c', e') (mem_wideTriples.2 (by omega)),
      reassoc_of% hn (b, e) (u (b, c, e) (b', c', e') A B), e₄ b c e b' c' e' (by omega) (by omega),
      ← hn, tensorHom_comp_tensorHom_assoc,
      e₁ (c, e) (mem_widePairs.2 (by omega)) (c', e') (mem_widePairs.2 (by omega)),
      e₂ (b, c) (mem_widePairs.2 (by omega)) (b', c') (mem_widePairs.2 (by omega))]

end Ratios

section Products

variable {M₂ : C → C → C ⥤ Type w} {M₃ : C → C → C → C ⥤ Type t}
  (pre : ∀ {A A' B B' : C}, (A ⟶ A') → (B ⟶ B') → (M₂ A' B' ⟶ M₂ A B))
  (first : ∀ {A B D Y X : C}, (M₂ A B).obj Y → (M₂ Y D).obj X → (M₃ A B D).obj X)
  (last : ∀ {A B D Y X : C}, (M₂ B D).obj Y → (M₂ A Y).obj X → (M₃ A B D).obj X)
  (first_map : ∀ {A B D Y X X' : C} (x : (M₂ A B).obj Y) (y : (M₂ Y D).obj X) (f : X ⟶ X'),
    first x ((M₂ Y D).map f y) = (M₃ A B D).map f (first x y))
  (map_first : ∀ {A B D Y Y' X : C} (x : (M₂ A B).obj Y) (f : Y ⟶ Y') (y : (M₂ Y' D).obj X),
    first ((M₂ A B).map f x) y = first x ((pre f (𝟙 D)).app X y))
  (last_map : ∀ {A B D Y X X' : C} (x : (M₂ B D).obj Y) (y : (M₂ A Y).obj X) (f : X ⟶ X'),
    last x ((M₂ A Y).map f y) = (M₃ A B D).map f (last x y))
  (map_last : ∀ {A B D Y Y' X : C} (x : (M₂ B D).obj Y) (f : Y ⟶ Y') (y : (M₂ A Y').obj X),
    last ((M₂ B D).map f x) y = last x ((pre (𝟙 A) f).app X y))
  (μ : ℕ × ℕ × ℕ → ∀ A B : C, (M₂ A B).obj (A ⊗ B))
  (hμ : ∀ A A' B B' : C, ∃ n, ∀ (f : A ⟶ A') (g : B ⟶ B'), ∀ t ∈ wideTriples n,
    (pre f g).app _ (μ t A' B') = (M₂ A B).map (f ⊗ₘ g) (μ t A B))
  (huniv : ∀ A B X : C, ∃ n, ∀ t ∈ wideTriples n,
    Function.Bijective fun f : A ⊗ B ⟶ X => (M₂ A B).map f (μ t A B))
  (hμ' : ∀ A B D : C, ∃ n, ∀ a b c e : ℕ, a + n ≤ b ∧ b + n ≤ c ∧ c + n ≤ e →
    (M₃ A B D).map (α_ A B D).hom (first (μ (b, c, e) A B) (μ (a, b, e) (A ⊗ B) D)) =
      last (μ (a, b, c) B D) (μ (a, c, e) A (B ⊗ D)))
  (hinj : ∀ A B D X : C, ∃ n, ∀ a b c e : ℕ, a + n ≤ b ∧ b + n ≤ c ∧ c + n ≤ e →
    Function.Injective fun f : (A ⊗ B) ⊗ D ⟶ X =>
      (M₃ A B D).map f (first (μ (b, c, e) A B) (μ (a, b, e) (A ⊗ B) D)))

include first_map map_first last_map map_last hμ huniv hμ' hinj in
/-- **Products without levels.** From products `μ t A B` for triples of levels with large gaps one
obtains products that are natural and associative and do not depend on levels: they differ from
`μ t A B` by an automorphism of `A ⊗ B` for all `t` with large gaps. -/
theorem exists_levelFree_product (k : Type*) [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsLocallyFinite k C] [IsSemisimple C]
    [Simple (𝟙_ C)] :
    ∃ m : ∀ A B : C, (M₂ A B).obj (A ⊗ B),
      (∀ {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B'),
        (pre f g).app _ (m A' B') = (M₂ A B).map (f ⊗ₘ g) (m A B)) ∧
      (∀ A B D : C, (M₃ A B D).map (α_ A B D).hom (first (m A B) (m (A ⊗ B) D)) =
        last (m B D) (m A (B ⊗ D))) ∧
      ∀ A B, ∃ n, ∀ a b c : ℕ, n ≤ a ∧ a + n ≤ b ∧ b + n ≤ c → ∃ e : A ⊗ B ≅ A ⊗ B,
        m A B = (M₂ A B).map e.hom (μ (a, b, c) A B) := by
  classical
  have hu : ∀ t t' (A B : C), ∃ u : A ⊗ B ⟶ A ⊗ B,
      (Function.Bijective fun f : A ⊗ B ⟶ A ⊗ B => (M₂ A B).map f (μ t A B)) →
        (M₂ A B).map u (μ t A B) = μ t' A B := fun t t' A B => by
    by_cases h : Function.Bijective fun f : A ⊗ B ⟶ A ⊗ B => (M₂ A B).map f (μ t A B)
    · exact ⟨_, fun _ => (h.2 (μ t' A B)).choose_spec⟩
    · exact ⟨𝟙 _, fun h' => absurd h' h⟩
  choose u hu using hu
  have hcomp : ∀ A B, ∃ n, ∀ t ∈ wideTriples n, u t t A B = 𝟙 _ ∧ ∀ t' ∈ wideTriples n,
      ∀ t'' ∈ wideTriples n, u t t' A B ≫ u t' t'' A B = u t t'' A B := fun A B => by
    obtain ⟨n, h⟩ := huniv A B (A ⊗ B)
    refine ⟨n, fun t ht => ⟨(h t ht).1 ?_, fun t' ht' t'' ht'' => (h t ht).1 ?_⟩⟩
    · simp [hu t t A B (h t ht)]
    · simp [hu t _ A B (h t ht), hu t' _ A B (h t' ht')]
  have hnat : ∀ A A' B B' : C, ∃ n, ∀ (f : A ⟶ A') (g : B ⟶ B'), ∀ t ∈ wideTriples n,
      ∀ t' ∈ wideTriples n, (f ⊗ₘ g) ≫ u t t' A' B' = u t t' A B ≫ (f ⊗ₘ g) :=
    fun A A' B B' => by
    obtain ⟨n₁, h₁⟩ := huniv A B (A ⊗ B)
    obtain ⟨n₂, h₂⟩ := huniv A' B' (A' ⊗ B')
    obtain ⟨n₃, h₃⟩ := huniv A B (A' ⊗ B')
    obtain ⟨n₄, h₄⟩ := hμ A A' B B'
    refine ⟨n₁ + n₂ + n₃ + n₄, fun f g t ht t' ht' => ?_⟩
    refine (h₃ t (antitone_wideTriples (by omega) ht)).1 ?_
    have e := hu t t' A B (h₁ t (antitone_wideTriples (by omega) ht))
    have e' := hu t t' A' B' (h₂ t (antitone_wideTriples (by omega) ht))
    simp only [Functor.map_comp, types_comp_apply, e,
      ← h₄ f g t (antitone_wideTriples (by omega) ht),
      ← h₄ f g t' (antitone_wideTriples (by omega) ht')]
    rw [← e']
    exact (NatTrans.naturality_apply (pre f g) (u t t' A' B') (μ t A' B')).symm
  have hassoc : ∀ A B D : C, ∃ n, ∀ a b c e a' b' c' e' : ℕ,
    a + n ≤ b ∧ b + n ≤ c ∧ c + n ≤ e → a' + n ≤ b' ∧ b' + n ≤ c' ∧ c' + n ≤ e' →
    u (b, c, e) (b', c', e') A B ▷ D ≫ u (a, b, e) (a', b', e') (A ⊗ B) D ≫ (α_ A B D).hom =
      (α_ A B D).hom ≫ A ◁ u (a, b, c) (a', b', c') B D ≫ u (a, c, e) (a', c', e') A (B ⊗ D) :=
    fun A B D => by
    obtain ⟨n₁, h₁⟩ := huniv A B (A ⊗ B)
    obtain ⟨n₂, h₂⟩ := huniv (A ⊗ B) D ((A ⊗ B) ⊗ D)
    obtain ⟨n₃, h₃⟩ := huniv B D (B ⊗ D)
    obtain ⟨n₄, h₄⟩ := huniv A (B ⊗ D) (A ⊗ B ⊗ D)
    obtain ⟨n₅, h₅⟩ := hμ (A ⊗ B) (A ⊗ B) D D
    obtain ⟨n₆, h₆⟩ := hμ A A (B ⊗ D) (B ⊗ D)
    obtain ⟨n₇, h₇⟩ := hμ' A B D
    obtain ⟨n₈, h₈⟩ := hinj A B D (A ⊗ B ⊗ D)
    refine ⟨n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ + n₈,
      fun a b c e a' b' c' e' hq hq' => h₈ a b c e (by omega) ?_⟩
    have e₁ := hu (b, c, e) (b', c', e') A B (h₁ _ (mem_wideTriples.2 (by omega)))
    have e₂ := hu (a, b, e) (a', b', e') (A ⊗ B) D (h₂ _ (mem_wideTriples.2 (by omega)))
    have e₃ := hu (a, b, c) (a', b', c') B D (h₃ _ (mem_wideTriples.2 (by omega)))
    have e₄ := hu (a, c, e) (a', c', e') A (B ⊗ D) (h₄ _ (mem_wideTriples.2 (by omega)))
    have e₇ := h₇ a' b' c' e' (by omega)
    rw [← e₁, ← e₂, ← e₃, ← e₄, map_first, map_last, NatTrans.naturality_apply,
      NatTrans.naturality_apply, h₅ _ _ _ (mem_wideTriples.2 (by omega)),
      h₆ _ _ _ (mem_wideTriples.2 (by omega)), first_map, first_map, last_map, last_map,
      ← h₇ a b c e (by omega)] at e₇
    simpa using e₇
  obtain ⟨v, hv, hv', hv''⟩ := exists_levelFree hcomp hnat hassoc k
  have hm : ∀ A B, ∃ n, ∀ a b c a' b' c' : ℕ, n ≤ a ∧ a + n ≤ b ∧ b + n ≤ c →
      n ≤ a' ∧ a' + n ≤ b' ∧ b' + n ≤ c' →
        (M₂ A B).map (v (a, b, c) A B).hom (μ (a, b, c) A B) =
          (M₂ A B).map (v (a', b', c') A B).hom (μ (a', b', c') A B) := fun A B => by
    obtain ⟨n₁, h₁⟩ := huniv A B (A ⊗ B)
    obtain ⟨n₂, h₂⟩ := hv'' A B
    refine ⟨n₁ + n₂, fun a b c a' b' c' h h' => ?_⟩
    rw [h₂ a b c a' b' c' (by omega) (by omega), Functor.map_comp, types_comp_apply,
      hu _ _ A B (h₁ _ (mem_wideTriples.2 (by omega)))]
  choose N hN using hm
  have hm : ∀ A B, ∃ m : (M₂ A B).obj (A ⊗ B), ∀ a b c : ℕ, N A B ≤ a ∧ a + N A B ≤ b ∧
      b + N A B ≤ c → m = (M₂ A B).map (v (a, b, c) A B).hom (μ (a, b, c) A B) := fun A B =>
    ⟨_, fun a b c h => hN A B (N A B) (N A B + N A B) (N A B + N A B + N A B) a b c (by omega) h⟩
  choose m hm using hm
  refine ⟨m, fun {A A' B B'} f g => ?_, fun A B D => ?_,
    fun A B => ⟨N A B, fun a b c h => ⟨v (a, b, c) A B, hm A B a b c h⟩⟩⟩
  · obtain ⟨n, h⟩ := hμ A A' B B'
    let l := n + N A B + N A' B'
    rw [hm A B l (l + l) (l + l + l) (by omega), hm A' B' l (l + l) (l + l + l) (by omega),
      NatTrans.naturality_apply, h f g _ (mem_wideTriples.2 (by omega)), ← types_comp_apply,
      ← types_comp_apply, ← Functor.map_comp, ← Functor.map_comp, hv]
  · obtain ⟨n₁, h₁⟩ := hμ (A ⊗ B) (A ⊗ B) D D
    obtain ⟨n₂, h₂⟩ := hμ A A (B ⊗ D) (B ⊗ D)
    obtain ⟨n₃, h₃⟩ := hμ' A B D
    let n := N A B + N (A ⊗ B) D + N B D + N A (B ⊗ D)
    let l := n + n₁ + n₂ + n₃
    rw [hm A B (l + l) (l + l + l) (l + l + l + l) (by omega),
      hm (A ⊗ B) D l (l + l) (l + l + l + l) (by omega),
      hm B D l (l + l) (l + l + l) (by omega),
      hm A (B ⊗ D) l (l + l + l) (l + l + l + l) (by omega), map_first, map_last,
      NatTrans.naturality_apply, NatTrans.naturality_apply,
      h₁ _ _ _ (mem_wideTriples.2 (by omega)), h₂ _ _ _ (mem_wideTriples.2 (by omega)), first_map,
      first_map, last_map, last_map, ← h₃ l (l + l) (l + l + l) (l + l + l + l) (by omega)]
    simpa using congrArg (fun f => (M₃ A B D).map f (first
      (μ (l + l, l + l + l, l + l + l + l) A B) (μ (l, l + l, l + l + l + l) (A ⊗ B) D)))
      (hv' l (l + l) (l + l + l) (l + l + l + l) A B D)

end Products

end SatakeTheory
