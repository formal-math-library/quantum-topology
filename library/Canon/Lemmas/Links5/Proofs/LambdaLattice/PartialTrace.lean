import Canon.Lemmas.Links5.Proofs.LambdaLattice.FirstFactor

/-!
# Partial traces of endomorphisms of alternating products
-/

universe v v' u u'

namespace Links5

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {N₀ N N' : Type u'}
  [Category.{v'} N₀] [MonoidalLeftAction C N₀] [Category.{v'} N] [MonoidalLeftAction C N]
  [Category.{v'} N'] [MonoidalLeftAction C N']

/-- The partial trace of a module endomorphism of `T ⋙ F` over `F`, for families `cup` and `cap` of
morphisms between `y` and `G (F y)` that are compatible with the module structures. -/
theorem exists_partialTrace {T : N₀ ⥤ N} {F : N ⥤ N'} {G : N' ⥤ N}
    {δT : ∀ (c : C) (y : N₀), T.obj (c ⊙ₗ y) ⟶ c ⊙ₗ T.obj y}
    {δF : ∀ (c : C) (y : N), F.obj (c ⊙ₗ y) ⟶ c ⊙ₗ F.obj y}
    {δG : ∀ (c : C) (y : N'), G.obj (c ⊙ₗ y) ⟶ c ⊙ₗ G.obj y}
    (hG : ∀ (c : C) {y y' : N'} (g : y ⟶ y'),
      G.map (c ⊴ₗ g) ≫ δG c y' = δG c y ≫ c ⊴ₗ G.map g)
    {cup : ∀ y : N, y ⟶ G.obj (F.obj y)} {cap : ∀ y : N, G.obj (F.obj y) ⟶ y}
    (cup_nat : ∀ {y y' : N} (f : y ⟶ y'), f ≫ cup y' = cup y ≫ G.map (F.map f))
    (cap_nat : ∀ {y y' : N} (f : y ⟶ y'), G.map (F.map f) ≫ cap y' = cap y ≫ f)
    (cup_mod : ∀ (c : C) (y : N),
      cup (c ⊙ₗ y) ≫ G.map (δF c y) ≫ δG c (F.obj y) = c ⊴ₗ cup y)
    (cap_mod : ∀ (c : C) (y : N),
      G.map (δF c y) ≫ δG c (F.obj y) ≫ c ⊴ₗ cap y = cap (c ⊙ₗ y))
    (η : T ⋙ F ⟶ T ⋙ F) (hη : ∀ (c : C) (y : N₀),
      (F.map (δT c y) ≫ δF c (T.obj y)) ≫ c ⊴ₗ η.app y =
        η.app (c ⊙ₗ y) ≫ F.map (δT c y) ≫ δF c (T.obj y)) :
    ∃ θ : T ⟶ T, (∀ (c : C) (y : N₀), δT c y ≫ c ⊴ₗ θ.app y = θ.app (c ⊙ₗ y) ≫ δT c y) ∧
      ∀ y, θ.app y = cup (T.obj y) ≫ G.map (η.app y) ≫ cap (T.obj y) := by
  refine ⟨{ app := fun y => cup (T.obj y) ≫ G.map (η.app y) ≫ cap (T.obj y),
            naturality := fun y y' g => ?_ }, fun c y => ?_, fun y => rfl⟩
  · have h1 := η.naturality g
    have h2 : F.map (T.map g) ≫ η.app y' = η.app y ≫ F.map (T.map g) := h1
    rw [reassoc_of% (cup_nat (T.map g)), ← G.map_comp_assoc, h2, G.map_comp_assoc, cap_nat,
      Category.assoc, Category.assoc]
  · dsimp only
    have h1 := hη c y
    rw [Category.assoc] at h1
    have h2 : G.map (F.map (δT c y)) ≫ G.map (δF c (T.obj y)) ≫ δG c (F.obj (T.obj y)) ≫
        c ⊴ₗ G.map (η.app y) = G.map (η.app (c ⊙ₗ y)) ≫ G.map (F.map (δT c y)) ≫
          G.map (δF c (T.obj y)) ≫ δG c (F.obj (T.obj y)) := by
      have h3 := hG c (η.app y)
      change G.map (c ⊴ₗ η.app y) ≫ δG c (F.obj (T.obj y)) =
        δG c (F.obj (T.obj y)) ≫ c ⊴ₗ G.map (η.app y) at h3
      rw [← h3]
      have h4 := congrArg G.map h1
      simp only [Functor.map_comp] at h4
      exact (by simpa only [Category.assoc] using
        congrArg (· ≫ δG c (F.obj (T.obj y))) h4)
    rw [actionHomRight_comp, actionHomRight_comp, ← cup_mod, Category.assoc, Category.assoc,
      reassoc_of% (cup_nat (δT c y)), reassoc_of% h2, cap_mod, cap_nat, Category.assoc,
      Category.assoc]

/-- The partial trace of `F f` is `f`. -/
theorem eq_partialTrace {D D' : Type*} [Category* D] [Category* D'] {F : D ⥤ D'} {G : D' ⥤ D}
    {T Y : D} (e : T ≅ Y) {f : Y ⟶ Y} {η : F.obj T ⟶ F.obj T} {cup : T ⟶ G.obj (F.obj T)}
    {cap : G.obj (F.obj T) ⟶ T}
    (cup_nat : (e.hom ≫ f ≫ e.inv) ≫ cup = cup ≫ G.map (F.map (e.hom ≫ f ≫ e.inv)))
    (h : cup ≫ cap = 𝟙 T) (hf : F.map f = F.map e.inv ≫ η ≫ F.map e.hom) :
    f = e.inv ≫ (cup ≫ G.map η ≫ cap) ≫ e.hom := by
  have h1 : η = F.map (e.hom ≫ f ≫ e.inv) := by
    simp [hf]
  rw [h1, ← reassoc_of% cup_nat, h, Category.comp_id]
  simp

end General

section Factor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u} [Category.{v} M]
  [MonoidalLeftAction C M] {X : M} {conj : M ⥤ C} [conj.LeftLinear C]

variable (X conj) in
/-- Families of morphisms that create and remove the factors in positions `n + 1` and `n + 2` of the
alternating product, compatible with the module structures, the second undoing the first. -/
structure IsSplitCup (n : ℕ)
    (cup : ∀ y : Side C M (altSide n),
      y ⟶ (altFactor C X conj (n + 1)).obj ((altFactor C X conj n).obj y))
    (cap : ∀ y : Side C M (altSide n),
      (altFactor C X conj (n + 1)).obj ((altFactor C X conj n).obj y) ⟶ y) : Prop where
  comp (y : Side C M (altSide n)) : cup y ≫ cap y = 𝟙 y
  cup_naturality {y y' : Side C M (altSide n)} (f : y ⟶ y') :
    f ≫ cup y' = cup y ≫ (altFactor C X conj (n + 1)).map ((altFactor C X conj n).map f)
  cap_naturality {y y' : Side C M (altSide n)} (f : y ⟶ y') :
    (altFactor C X conj (n + 1)).map ((altFactor C X conj n).map f) ≫ cap y' = cap y ≫ f
  cup_action (c : C) (y : Side C M (altSide n)) : cup (c ⊙ₗ y) ≫
    (altFactor C X conj (n + 1)).map (altFactorDelta C X conj n c y) ≫
      altFactorDelta C X conj (n + 1) c ((altFactor C X conj n).obj y) = c ⊴ₗ cup y
  cap_action (c : C) (y : Side C M (altSide n)) :
    (altFactor C X conj (n + 1)).map (altFactorDelta C X conj n c y) ≫
      altFactorDelta C X conj (n + 1) c ((altFactor C X conj n).obj y) ≫ c ⊴ₗ cap y =
        cap (c ⊙ₗ y)

/-- The module structure of the first family of a split pair. -/
theorem IsSplitPair.comp_delta {r : ∀ m, m ⟶ conj.obj m ⊙ₗ X} {s : ∀ m, conj.obj m ⊙ₗ X ⟶ m}
    (h : IsSplitPair X conj r s) (c : C) (m : M) :
    r (c ⊙ₗ m) ≫ δₗ conj c m ⊵ₗ X ≫ (αₗ c (conj.obj m) X).hom = c ⊴ₗ r m := by
  refine (congrArg (· ≫ δₗ conj c m ⊵ₗ X ≫ (αₗ c (conj.obj m) X).hom) (h.linear_left c m)).trans ?_
  change (c ⊴ₗ r m ≫ (αₗ c (conj.obj m) X).inv ≫ (conjMul conj c m).hom ⊵ₗ X) ≫
    (conjMul conj c m).inv ⊵ₗ X ≫ (αₗ c (conj.obj m) X).hom = c ⊴ₗ r m
  rw [Category.assoc, Category.assoc, hom_inv_actionHomLeft_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The families of a dual of `X`, at the factors `X̄` and `X` in positions `2 k + 2` and
`2 k + 3`. -/
theorem IsSplitPair.exists_isSplitCup {r : ∀ m, m ⟶ conj.obj m ⊙ₗ X}
    {s : ∀ m, conj.obj m ⊙ₗ X ⟶ m} (h : IsSplitPair X conj r s) (k : ℕ) :
    ∃ cup cap, IsSplitCup X conj (2 * k + 1) cup cap := by
  induction k with
  | succ k ih =>
    obtain ⟨cup, cap, hc⟩ := ih
    exact ⟨cup, cap, hc.comp, hc.cup_naturality, hc.cap_naturality, hc.cup_action, hc.cap_action⟩
  | zero =>
    refine ⟨r, s, h.comp, h.naturality_left, h.naturality_right, fun c m => ?_, fun c m => ?_⟩
    · exact h.comp_delta c m
    · exact (h.linear_right c m).symm

/-- An endomorphism of `X^(i + m)` which is of the form `1 ⊗ g` with one more factor on the right is
of this form. -/
theorem IsSplitCup.mem_altTailEnd {i m : ℕ}
    {cup : ∀ y : Side C M (altSide (i + m)),
      y ⟶ (altFactor C X conj (i + m + 1)).obj ((altFactor C X conj (i + m)).obj y)}
    {cap : ∀ y : Side C M (altSide (i + m)),
      (altFactor C X conj (i + m + 1)).obj ((altFactor C X conj (i + m)).obj y) ⟶ y}
    (h : IsSplitCup X conj (i + m) cup cap) {f : End (altObj C X conj (i + m))}
    (hf : (altFactor C X conj (i + m)).map f ∈ altTailEnd C X conj i (m + 1)) :
    f ∈ altTailEnd C X conj i m := by
  obtain ⟨η, hη, hfη⟩ := hf
  obtain ⟨θ, hθ, hθ'⟩ := exists_partialTrace
    (fun c _ _ g => altFactorDelta_naturality_right C X conj (i + m + 1) c g)
    h.cup_naturality h.cap_naturality h.cup_action h.cap_action η hη
  refine ⟨θ, hθ, ?_⟩
  rw [hθ']
  exact eq_partialTrace (altTailIso C X conj i m) (h.cup_naturality _) (h.comp _) hfη

/-- An endomorphism of `X^(i + m)` of the form `1 ⊗ g` is of this form with one more factor on the
right. -/
theorem map_mem_altTailEnd {i m : ℕ} {f : End (altObj C X conj (i + m))}
    (hf : f ∈ altTailEnd C X conj i m) :
    (altFactor C X conj (i + m)).map f ∈ altTailEnd C X conj i (m + 1) := by
  obtain ⟨η, hη, rfl⟩ := hf
  refine ⟨Functor.whiskerRight η (altFactor C X conj (i + m)), fun c y => ?_, ?_⟩
  · change ((altFactor C X conj (i + m)).map (altTailDelta C X conj i m c y) ≫
        altFactorDelta C X conj (i + m) c ((altTail C X conj i m).obj y)) ≫
        c ⊴ₗ (altFactor C X conj (i + m)).map (η.app y) =
      (altFactor C X conj (i + m)).map (η.app (c ⊙ₗ y)) ≫
        (altFactor C X conj (i + m)).map (altTailDelta C X conj i m c y) ≫
          altFactorDelta C X conj (i + m) c ((altTail C X conj i m).obj y)
    rw [Category.assoc, ← altFactorDelta_naturality_right, ← Functor.map_comp_assoc, hη,
      Functor.map_comp_assoc]
  · exact ((altFactor C X conj (i + m)).map_comp _ _).trans
      (congrArg ((altFactor C X conj (i + m)).map (altTailIso C X conj i m).inv ≫ ·)
        ((altFactor C X conj (i + m)).map_comp _ _))

end Factor

end Links5
