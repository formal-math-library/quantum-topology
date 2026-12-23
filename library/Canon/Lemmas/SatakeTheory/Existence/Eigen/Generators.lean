import Canon.Lemmas.SatakeTheory.Existence.OneLabelMap

/-!
# Generators of the values of an algebra

Let `r` be a monoidal functor to the objects over one label, and let a functor `T` over the
operators keep tuples, such as the tensor product with an algebra.  Then the values `T (r A)` have
associative products, which need not be universal.  An arrow `x ⟶ T (r B)` generates if
multiplication with it gives `T (r (A ⊗ B))` as the universal image of the pair of `T (r A)` and
`x`, and `x` as the universal image of the pair of a given unit and `x`.  Products of generators
generate.

See more: Lurie, *Higher algebra*, Section 4.2.4.

## Main definitions and results

* `SatakeTheory.OneLabelFunctor.map_mul_assoc`: the products of the values of `T` are associative.
* `SatakeTheory.OneLabelFunctor.IsGenerator`: arrows that generate.
* `SatakeTheory.OneLabelFunctor.IsGenerator.mul`: products of generators generate.
-/

universe w v₁ u₁ v₂ u₂ v u

open CategoryTheory Functor MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps stepsMap stepsMap_comp all surjective_all joinFirst
  joinLast surjective_joinFirst surjective_joinLast)

noncomputable section

namespace SatakeTheory

/-- The two ways to convolve three steps agree. -/
theorem joinFirst_convolveSteps : stepsMap.{w} joinFirst surjective_joinFirst ≫ convolveSteps 1 =
    stepsMap joinLast surjective_joinLast ≫ convolveSteps 1 :=
  (stepsMap_comp joinFirst surjective_joinFirst (all 2) (surjective_all 1)).trans
    (stepsMap_comp joinLast surjective_joinLast (all 2) (surjective_all 1)).symm

/-- Two objects over one step have a pair. -/
theorem HasStepTuples.exists_pair {ℳ : Type u} [Category.{v} ℳ] {M : ℳ ⥤ FactorisationOperad.{w}}
    (hM : HasStepTuples M) {A B : ℳ} (hA : M.obj A = steps 1) (hB : M.obj B = steps 1) :
    ∃ (Z : ℳ) (a : Z ⟶ A) (b : Z ⟶ B), M.IsStronglyCocartesian (firstSteps 1) a ∧
      M.IsStronglyCocartesian (lastSteps 1) b := by
  obtain ⟨Z, a, -, ha⟩ := hM.exists_tuple ![A, B] (Fin.forall_fin_two.2 ⟨hA, hB⟩)
  exact ⟨Z, a 0, a 1, firstSteps_one ▸ ha 0, lastSteps_one ▸ ha 1⟩

/-- **Three steps are convolved in two ways**: the pair of the universal image of the first two
members and the last one, and that of the first one and the universal image of the last two, are
universal images of one triple. -/
theorem HasStepTuples.exists_bracketings {ℳ : Type u} [Category.{v} ℳ]
    {M : ℳ ⥤ FactorisationOperad.{w}} (hM : HasStepTuples M) {A x y A' z Y Z L R : ℳ} (a : Y ⟶ A)
    (b : Y ⟶ x) (a' : Z ⟶ x) (b' : Z ⟶ y) (m : Y ⟶ A') (m' : Z ⟶ z) (p : L ⟶ A') (q : L ⟶ y)
    (p' : R ⟶ A) (q' : R ⟶ z) [M.IsStronglyCocartesian (firstSteps 1) a]
    [M.IsStronglyCocartesian (lastSteps 1) b] [M.IsStronglyCocartesian (firstSteps 1) a']
    [M.IsStronglyCocartesian (lastSteps 1) b'] [M.IsStronglyCocartesian (convolveSteps 1) m]
    [M.IsStronglyCocartesian (convolveSteps 1) m'] [M.IsStronglyCocartesian (firstSteps 1) p]
    [M.IsStronglyCocartesian (lastSteps 1) q] [M.IsStronglyCocartesian (firstSteps 1) p']
    [M.IsStronglyCocartesian (lastSteps 1) q'] :
    ∃ (D : ℳ) (s : D ⟶ Y) (t : D ⟶ Z) (l : D ⟶ L) (l' : D ⟶ R),
      M.IsStronglyCocartesian (firstSteps 2) s ∧ M.IsStronglyCocartesian (lastSteps 2) t ∧
      M.IsStronglyCocartesian (stepsMap joinFirst surjective_joinFirst) l ∧
      M.IsStronglyCocartesian (stepsMap joinLast surjective_joinLast) l' ∧ s ≫ b = t ≫ a' ∧
      (l ≫ p = s ≫ m ∧ l ≫ q = t ≫ b') ∧ l' ≫ p' = s ≫ a ∧ l' ≫ q' = t ≫ m' := by
  obtain ⟨D, s, t, hs, ht, hst⟩ := hM.exists_triple a b a' b'
  have h₁ : M.IsStronglyCocartesian (stepsMap joinFirst surjective_joinFirst ≫ firstSteps 1)
    (s ≫ m) := joinFirst_firstSteps ▸ inferInstance
  have h₂ : M.IsStronglyCocartesian (stepsMap joinFirst surjective_joinFirst ≫ lastSteps 1)
    (t ≫ b') := joinFirst_lastSteps ▸ inferInstance
  have h₃ : M.IsStronglyCocartesian (stepsMap joinLast surjective_joinLast ≫ firstSteps 1)
    (s ≫ a) := joinLast_firstSteps ▸ inferInstance
  have h₄ : M.IsStronglyCocartesian (stepsMap joinLast surjective_joinLast ≫ lastSteps 1)
    (t ≫ m') := joinLast_lastSteps ▸ inferInstance
  obtain ⟨l, ⟨hl, l₁, l₂⟩, -⟩ := hM.existsUnique_pair p q (stepsMap joinFirst surjective_joinFirst)
    (s ≫ m) (t ≫ b')
  obtain ⟨l', ⟨hl', l₁', l₂'⟩, -⟩ := hM.existsUnique_pair p' q'
    (stepsMap joinLast surjective_joinLast) (s ≫ a) (t ≫ m')
  rw [← l₁] at h₁
  rw [← l₂] at h₂
  rw [← l₁'] at h₃
  rw [← l₂'] at h₄
  exact ⟨D, s, t, l, l', hs, ht, hM.isStronglyCocartesian_pair p q _ l,
    hM.isStronglyCocartesian_pair p' q' _ l', hst, ⟨l₁, l₂⟩, l₁', l₂'⟩

namespace OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {ℳ : Type u} [Category.{v} ℳ] {M : ℳ ⥤ FactorisationOperad.{w}} (r : OneLabelFunctor C P)
  {T : 𝒳 ⥤ ℳ} (hT : T ⋙ M = P)
  (hk : ∀ {n : ℕ} (i : Fin n) (x : 𝒳), KeepsAt P M T (singleStep i) x)
  (hP : HasStepTuples P) (hM : HasStepTuples M)

attribute [local instance] isHomLift_map isStronglyCocartesian_fst isStronglyCocartesian_snd
  isStronglyCocartesian_mul

include hk in
theorem isStronglyCocartesian_map_fst (A B : C) :
    M.IsStronglyCocartesian (firstSteps 1) (T.map (r.fst A B)) :=
  firstSteps_one ▸ hk 0 _ _ (firstSteps_one ▸ r.isStronglyCocartesian_fst A B)

include hk in
theorem isStronglyCocartesian_map_snd (A B : C) :
    M.IsStronglyCocartesian (lastSteps 1) (T.map (r.snd A B)) :=
  lastSteps_one ▸ hk 1 _ _ (lastSteps_one ▸ r.isStronglyCocartesian_snd A B)

include hT hk hM in
theorem isStronglyCocartesian_map_pair {p : ℕ} (g : Fin 2 ↪ Fin p) {U V : C} {Z : 𝒳}
    (x : Z ⟶ r.pair U V) (hx : P.IsStronglyCocartesian (selectSteps g) x) :
    M.IsStronglyCocartesian (selectSteps g) (T.map x) := by
  have hf := r.isStronglyCocartesian_map_fst hk
  have hs := r.isStronglyCocartesian_map_snd hk
  subst hT
  have h₀ : (T ⋙ M).IsStronglyCocartesian (selectSteps g ≫ firstSteps 1) (x ≫ r.fst U V) :=
    inferInstance
  have h₁ : (T ⋙ M).IsStronglyCocartesian (selectSteps g ≫ lastSteps 1) (x ≫ r.snd U V) :=
    inferInstance
  have e₀ : selectSteps.{w} g ≫ firstSteps 1 = singleStep (g 0) :=
    firstSteps_one ▸ selectSteps_singleStep g 0
  have e₁ : selectSteps.{w} g ≫ lastSteps 1 = singleStep (g 1) :=
    lastSteps_one ▸ selectSteps_singleStep g 1
  have := isHomLift_map_of_comp T M (selectSteps g) x
  have : M.IsStronglyCocartesian (selectSteps g ≫ firstSteps 1) (T.map x ≫ T.map (r.fst U V)) := by
    rw [e₀] at h₀ ⊢
    exact T.map_comp x _ ▸ hk _ _ _ h₀
  have : M.IsStronglyCocartesian (selectSteps g ≫ lastSteps 1) (T.map x ≫ T.map (r.snd U V)) := by
    rw [e₁] at h₁ ⊢
    exact T.map_comp x _ ▸ hk _ _ _ h₁
  exact hM.isStronglyCocartesian_pair (T.map (r.fst U V)) (T.map (r.snd U V)) _ _

include hT hk hP hM in
/-- **The products of the values of a functor that keeps tuples are associative.** -/
theorem map_mul_assoc {U V W : C} {D : ℳ} (a : D ⟶ T.obj (r.pair U V)) (b : D ⟶ T.obj (r.pair V W))
    (l : D ⟶ T.obj (r.pair (U ⊗ V) W)) (l' : D ⟶ T.obj (r.pair U (V ⊗ W)))
    [M.IsHomLift (firstSteps 2) a] [M.IsHomLift (lastSteps 2) b]
    [M.IsHomLift (stepsMap joinFirst surjective_joinFirst) l]
    [M.IsHomLift (stepsMap joinLast surjective_joinLast) l']
    (hab : a ≫ T.map (r.snd U V) = b ≫ T.map (r.fst V W))
    (l₁ : l ≫ T.map (r.fst (U ⊗ V) W) = a ≫ T.map (r.mul U V))
    (l₂ : l ≫ T.map (r.snd (U ⊗ V) W) = b ≫ T.map (r.snd V W))
    (l₁' : l' ≫ T.map (r.fst U (V ⊗ W)) = a ≫ T.map (r.fst U V))
    (l₂' : l' ≫ T.map (r.snd U (V ⊗ W)) = b ≫ T.map (r.mul V W)) :
    l ≫ T.map (r.mul (U ⊗ V) W) ≫ T.map (r.toFunctor.map (α_ U V W).hom) =
      l' ≫ T.map (r.mul U (V ⊗ W)) := by
  have hf := r.isStronglyCocartesian_map_fst hk
  have hs := r.isStronglyCocartesian_map_snd hk
  subst hT
  obtain ⟨Z, x, y, hx, hy, hxy⟩ :=
    hP.exists_triple (r.fst U V) (r.snd U V) (r.fst V W) (r.snd V W)
  have h₁ : (T ⋙ M).IsHomLift (stepsMap joinFirst surjective_joinFirst ≫ firstSteps 1)
    (x ≫ r.mul U V) := joinFirst_firstSteps ▸ inferInstance
  have h₂ : (T ⋙ M).IsHomLift (stepsMap joinFirst surjective_joinFirst ≫ lastSteps 1)
    (y ≫ r.snd V W) := joinFirst_lastSteps ▸ inferInstance
  have h₃ : (T ⋙ M).IsHomLift (stepsMap joinLast surjective_joinLast ≫ firstSteps 1)
    (x ≫ r.fst U V) := joinLast_firstSteps ▸ inferInstance
  have h₄ : (T ⋙ M).IsHomLift (stepsMap joinLast surjective_joinLast ≫ lastSteps 1)
    (y ≫ r.mul V W) := joinLast_lastSteps ▸ inferInstance
  obtain ⟨m, ⟨hm, m₁, m₂⟩, -⟩ := hP.existsUnique_pair (r.fst (U ⊗ V) W) (r.snd (U ⊗ V) W)
    (stepsMap joinFirst surjective_joinFirst) (x ≫ r.mul U V) (y ≫ r.snd V W)
  obtain ⟨m', ⟨hm', m₁', m₂'⟩, -⟩ := hP.existsUnique_pair (r.fst U (V ⊗ W)) (r.snd U (V ⊗ W))
    (stepsMap joinLast surjective_joinLast) (x ≫ r.fst U V) (y ≫ r.mul V W)
  have := r.isStronglyCocartesian_map_pair rfl hk hM Fin.castSuccEmb x hx
  have := r.isStronglyCocartesian_map_pair rfl hk hM (Fin.succEmb 2) y hy
  obtain ⟨t, ht, rfl, rfl⟩ := hM.exists_tripleMap (T.map (r.fst U V)) (T.map (r.snd U V))
    (T.map (r.fst V W)) (T.map (r.snd V W)) (T.map x) (T.map y)
    (by rw [← T.map_comp, hxy, T.map_comp]) a b hab
  have := isHomLift_map_of_comp T M (stepsMap joinFirst surjective_joinFirst) m
  have := isHomLift_map_of_comp T M (stepsMap joinLast surjective_joinLast) m'
  have hl : l = t ≫ T.map m := hM.pair_ext (T.map (r.fst _ _)) (T.map (r.snd _ _))
    (stepsMap joinFirst surjective_joinFirst)
    (by rw [l₁, Category.assoc, Category.assoc, ← T.map_comp, ← T.map_comp, m₁])
    (by rw [l₂, Category.assoc, Category.assoc, ← T.map_comp, ← T.map_comp, m₂])
  have hl' : l' = t ≫ T.map m' := hM.pair_ext (T.map (r.fst _ _)) (T.map (r.snd _ _))
    (stepsMap joinLast surjective_joinLast)
    (by rw [l₁', Category.assoc, Category.assoc, ← T.map_comp, ← T.map_comp, m₁'])
    (by rw [l₂', Category.assoc, Category.assoc, ← T.map_comp, ← T.map_comp, m₂'])
  rw [hl, hl', Category.assoc, Category.assoc, ← T.map_comp, ← T.map_comp, ← T.map_comp,
    r.mul_assoc x y m m' hxy m₁ m₂ m₁' m₂']

variable (M T) in
/-- An arrow to a value generates: products with it give all values as universal images, and the
unit gives its source. -/
structure IsGenerator {u : ℳ} (η : u ⟶ T.obj (r.toFunctor.obj (𝟙_ C))) {B : C} {x : ℳ}
    (c : x ⟶ T.obj (r.toFunctor.obj B)) : Prop where
  isHomLift : M.IsHomLift (𝟙 (steps 1)) c
  /-- Products with it are universal. -/
  isStronglyCocartesian_mul (A : C) {Z : ℳ} (h : Z ⟶ T.obj (r.pair A B)) (b : Z ⟶ x) :
    M.IsHomLift (𝟙 (steps 2)) h →
      M.IsStronglyCocartesian (firstSteps 1) (h ≫ T.map (r.fst A B)) →
        M.IsStronglyCocartesian (lastSteps 1) b → h ≫ T.map (r.snd A B) = b ≫ c →
          M.IsStronglyCocartesian (convolveSteps 1) (h ≫ T.map (r.mul A B))
  /-- The product with the unit. -/
  exists_unit : ∃ (Z : ℳ) (p : Z ⟶ u) (q e : Z ⟶ x) (h : Z ⟶ T.obj (r.pair (𝟙_ C) B)),
    M.IsStronglyCocartesian (firstSteps 1) p ∧ M.IsStronglyCocartesian (lastSteps 1) q ∧
      M.IsStronglyCocartesian (convolveSteps 1) e ∧ M.IsHomLift (𝟙 (steps 2)) h ∧
        h ≫ T.map (r.fst (𝟙_ C) B) = p ≫ η ∧ h ≫ T.map (r.snd (𝟙_ C) B) = q ≫ c ∧
          h ≫ T.map (r.mul (𝟙_ C) B) ≫ T.map (r.toFunctor.map (λ_ B).hom) = e ≫ c

variable {r} in
include hT hk hP hM in
/-- **Products of generators generate.** -/
theorem IsGenerator.mul {u : ℳ} {η : u ⟶ T.obj (r.toFunctor.obj (𝟙_ C))}
    (hη : M.IsHomLift (𝟙 (steps 1)) η) {B B' : C}
    {x y z Z : ℳ} {c : x ⟶ T.obj (r.toFunctor.obj B)} {c' : y ⟶ T.obj (r.toFunctor.obj B')}
    (hc : r.IsGenerator M T η c) (hc' : r.IsGenerator M T η c') (a : Z ⟶ x) (b : Z ⟶ y) (m : Z ⟶ z)
    (ha : M.IsStronglyCocartesian (firstSteps 1) a) (hb : M.IsStronglyCocartesian (lastSteps 1) b)
    (hm : M.IsStronglyCocartesian (convolveSteps 1) m) (h : Z ⟶ T.obj (r.pair B B'))
    (hh : M.IsHomLift (𝟙 (steps 2)) h) (h₁ : h ≫ T.map (r.fst B B') = a ≫ c)
    (h₂ : h ≫ T.map (r.snd B B') = b ≫ c') (d : z ⟶ T.obj (r.toFunctor.obj (B ⊗ B')))
    (hd : M.IsHomLift (𝟙 (steps 1)) d) (hmd : m ≫ d = h ≫ T.map (r.mul B B')) :
    r.IsGenerator M T η d := by
  have hf := r.isStronglyCocartesian_map_fst hk
  have hs := r.isStronglyCocartesian_map_snd hk
  have hcl := hc.isHomLift
  have hcl' := hc'.isHomLift
  have hy := IsHomLift.domain_eq M (𝟙 (steps 1)) c'
  have hz := IsHomLift.domain_eq M (𝟙 (steps 1)) d
  have hrm : ∀ {A A' : C} (f : A ⟶ A'), M.IsHomLift (𝟙 (steps 1)) (T.map (r.toFunctor.map f)) := by
    subst hT
    exact fun f => isHomLift_map_of_comp T M _ _
  have hml : ∀ A A' : C, M.IsHomLift (convolveSteps 1) (T.map (r.mul A A')) := by
    subst hT
    exact fun A A' => isHomLift_map_of_comp T M _ _
  refine ⟨hd, fun A W n b' hn hnf hb' hns => ?_, ?_⟩
  · -- products with the product
    have hA := IsHomLift.codomain_eq M (firstSteps 1) (n ≫ T.map (r.fst A (B ⊗ B')))
    obtain ⟨Y, p, q, hp, hq⟩ := hM.exists_pair hA (IsHomLift.domain_eq M (𝟙 (steps 1)) c)
    obtain ⟨n₁, ⟨hn₁, rfl, e₁⟩, -⟩ := hM.existsUnique_pair (T.map (r.fst A B)) (T.map (r.snd A B))
      (𝟙 (steps 2)) p (q ≫ c)
    have hu₁ := hc.isStronglyCocartesian_mul A n₁ q hn₁ hp hq e₁
    obtain ⟨Y', p', q', hp', hq'⟩ := hM.exists_pair
      (IsHomLift.codomain_eq M (convolveSteps 1) (n₁ ≫ T.map (r.mul A B))) hy
    obtain ⟨n₂, ⟨hn₂, rfl, e₂⟩, -⟩ := hM.existsUnique_pair (T.map (r.fst (A ⊗ B) B'))
      (T.map (r.snd (A ⊗ B) B')) (𝟙 (steps 2)) p' (q' ≫ c')
    have hu₂ := hc'.isStronglyCocartesian_mul (A ⊗ B) n₂ q' hn₂ hp' hq' e₂
    obtain ⟨D, s, t, l, l', hs, ht, hl, hl', hst, ⟨l₁, l₂⟩, l₁', l₂'⟩ := hM.exists_bracketings
      (n₁ ≫ T.map (r.fst A B)) q a b (n₁ ≫ T.map (r.mul A B)) m (n₂ ≫ T.map (r.fst (A ⊗ B) B')) q'
      (n ≫ T.map (r.fst A (B ⊗ B'))) b'
    have e := r.map_mul_assoc hT hk hP hM (s ≫ n₁) (t ≫ h) (l ≫ n₂) (l' ≫ n)
      (by rw [Category.assoc, Category.assoc, e₁, h₁, reassoc_of% hst])
      (by rw [Category.assoc, l₁, Category.assoc])
      (by rw [Category.assoc, e₂, reassoc_of% l₂, Category.assoc, h₂])
      (by rw [Category.assoc, l₁', Category.assoc])
      (by rw [Category.assoc, hns, reassoc_of% l₂', hmd, Category.assoc])
    have := hrm (α_ A B B').hom
    have k : M.IsStronglyCocartesian
      ((stepsMap joinFirst surjective_joinFirst ≫ convolveSteps 1) ≫ 𝟙 (steps 1))
      ((l ≫ n₂ ≫ T.map (r.mul (A ⊗ B) B')) ≫ T.map (r.toFunctor.map (α_ A B B').hom)) :=
      inferInstance
    rw [Category.comp_id, joinFirst_convolveSteps, Category.assoc, Category.assoc,
      ← Category.assoc l, e, Category.assoc] at k
    exact .of_comp M (f := stepsMap joinLast surjective_joinLast) (φ := l')
  · -- the product with the unit
    obtain ⟨Y, p, q, i, n₁, hp, hq, hi, hn₁, e₁, e₂, e₃⟩ := hc.exists_unit
    obtain ⟨W, p', q', hp', hq'⟩ := hM.exists_pair (IsHomLift.codomain_eq M (firstSteps 1) p) hz
    obtain ⟨n, ⟨hn, f₁, f₂⟩, -⟩ := hM.existsUnique_pair (T.map (r.fst (𝟙_ C) (B ⊗ B')))
      (T.map (r.snd (𝟙_ C) (B ⊗ B'))) (𝟙 (steps 2)) (p' ≫ η) (q' ≫ d)
    obtain ⟨D, s, t, l, l', hs, ht, hl, hl', hst, ⟨l₁, l₂⟩, l₁', l₂'⟩ := hM.exists_bracketings
      p q a b i m a b p' q'
    have hlm : M.IsStronglyCocartesian (stepsMap joinLast surjective_joinLast ≫ convolveSteps 1)
      (l ≫ m) := joinFirst_convolveSteps ▸ inferInstance
    obtain ⟨j, hj, hlj⟩ := exists_fac (g := convolveSteps 1) hl' hlm.toIsHomLift rfl
    have hju : M.IsStronglyCocartesian (convolveSteps 1) j := by
      rw [← hlj] at hlm
      exact .of_comp M (f := stepsMap joinLast surjective_joinLast) (φ := l')
    refine ⟨W, p', q', j, n, hp', hq', hju, hn, f₁, f₂, ?_⟩
    refine eq_of_fac (g := convolveSteps 1) hl' inferInstance inferInstance ?_
    have k₁ : M.IsHomLift (stepsMap joinFirst surjective_joinFirst ≫ firstSteps 1)
      (s ≫ n₁ ≫ T.map (r.mul (𝟙_ C) B)) := joinFirst_firstSteps ▸ inferInstance
    have k₂ : M.IsHomLift (stepsMap joinFirst surjective_joinFirst ≫ lastSteps 1)
      (t ≫ b ≫ c') := joinFirst_lastSteps ▸ inferInstance
    obtain ⟨o, ⟨ho, o₁, o₂⟩, -⟩ := hM.existsUnique_pair (T.map (r.fst (𝟙_ C ⊗ B) B'))
      (T.map (r.snd (𝟙_ C ⊗ B) B')) (stepsMap joinFirst surjective_joinFirst)
      (s ≫ n₁ ≫ T.map (r.mul (𝟙_ C) B)) (t ≫ b ≫ c')
    have e := r.map_mul_assoc hT hk hP hM (s ≫ n₁) (t ≫ h) o (l' ≫ n)
      (by rw [Category.assoc, Category.assoc, e₂, h₁, reassoc_of% hst])
      (by rw [o₁, Category.assoc]) (by rw [o₂, Category.assoc, h₂])
      (by rw [Category.assoc, Category.assoc, f₁, e₁, reassoc_of% l₁'])
      (by rw [Category.assoc, f₂, reassoc_of% l₂', hmd, Category.assoc])
    -- the left unit
    obtain ⟨ν, ⟨hν, ν₁, ν₂⟩, -⟩ := hP.existsUnique_pair (r.fst B B') (r.snd B B') (𝟙 (steps 2))
      (r.fst (𝟙_ C ⊗ B) B' ≫ r.toFunctor.map (λ_ B).hom) (r.snd _ _ ≫ r.toFunctor.map (𝟙 B'))
    have hνl : M.IsHomLift (𝟙 (steps 2)) (T.map ν) := by
      subst hT
      exact isHomLift_map_of_comp T M _ _
    have hoν : o ≫ T.map ν = l ≫ h := by
      refine hM.pair_ext (T.map (r.fst B B')) (T.map (r.snd B B'))
        (stepsMap joinFirst surjective_joinFirst) ?_ ?_
      · rw [Category.assoc, Category.assoc, h₁, reassoc_of% l₁, ← e₃, ← T.map_comp, ν₁, T.map_comp,
          reassoc_of% o₁]
      · rw [Category.assoc, Category.assoc, h₂, reassoc_of% l₂, ← T.map_comp, ν₂,
          r.toFunctor.map_id, Category.comp_id, o₂]
    have hα : (α_ (𝟙_ C) B B').hom ≫ (λ_ (B ⊗ B')).hom = (λ_ B).hom ⊗ₘ 𝟙 B' := by simp
    rw [reassoc_of% hlj, hmd, ← reassoc_of% hoν, ← T.map_comp ν, r.mul_natural _ _ ν ν₁ ν₂, ← hα,
      r.toFunctor.map_comp, T.map_comp, T.map_comp, reassoc_of% e]

end OneLabelFunctor

end SatakeTheory
