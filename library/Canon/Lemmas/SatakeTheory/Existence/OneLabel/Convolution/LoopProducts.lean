import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.LoopMultiplication
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.LoopRoofs
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.SchemeProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.ValueProducts

/-!
# Products of values on chains of loops from products on graphs

Values on single loops and on graphs may agree on the zigzag that joins loops with their graphs.
Then products of the values on graphs over the composition of graphs give products on chains of
loops, if the pullbacks to the roofs of the zigzag are bijective on the maps of products.

## Main definitions and results

* `SatakeTheory.OneLabel.IsProductOf`: products on chains of loops that belong to maps.
* `SatakeTheory.OneLabel.DetectsPairs`, `SatakeTheory.OneLabel.DetectsTriples`: the conditions on
  pullbacks.
* `SatakeTheory.OneLabel.nonempty_loopMultiplication`: the products on chains of loops.
-/

noncomputable section

universe u v₂ u₂

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry MonoidalCategory LanglandsStatement
  LanglandsSatake
open DerivedGeometry.Prestack (schemeDeRham)
open DerivedGeometry.ClassicalPrestack (deRhamMap)

namespace SatakeTheory.OneLabel

section Graphs

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (a b c e : ℕ)

/-- The composites of three graphs. -/
theorem exists_graphComposites :
    ∃ (q₁₂ : (graphAmbient ρ c e ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b ⟶ graphAmbient ρ b e)
      (q₂₃ : (graphAmbient ρ c e ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b ⟶ graphAmbient ρ a c)
      (q₁₃ : (graphAmbient ρ c e ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b ⟶ graphAmbient ρ a e)
      (d₀ : (graphAmbient ρ c e ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b ⟶
        graphAmbient ρ b c ⨯ graphAmbient ρ a b)
      (d₁ : (graphAmbient ρ c e ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b ⟶
        graphAmbient ρ b e ⨯ graphAmbient ρ a b)
      (d₂ : (graphAmbient ρ c e ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b ⟶
        graphAmbient ρ c e ⨯ graphAmbient ρ a c),
      (prod.fst ≫ graphComp ρ b c e = q₁₂) ∧
      (d₁ ≫ prod.fst = q₁₂ ∧ d₁ ≫ prod.snd = prod.snd ∧ d₁ ≫ graphComp ρ a b e = q₁₃) ∧
      (d₀ ≫ prod.fst = prod.fst ≫ prod.snd ∧ d₀ ≫ prod.snd = prod.snd ∧
        d₀ ≫ graphComp ρ a b c = q₂₃) ∧
      (d₂ ≫ prod.fst = prod.fst ≫ prod.fst ∧ d₂ ≫ prod.snd = q₂₃ ∧
        d₂ ≫ graphComp ρ a c e = q₁₃) := by
  refine ⟨graphMul (prod.fst ≫ prod.fst) (prod.fst ≫ prod.snd), _, _,
    prod.lift (prod.fst ≫ prod.snd) prod.snd, prod.lift _ prod.snd, prod.lift _ _, ?_,
    ⟨prod.lift_fst _ _, prod.lift_snd _ _, rfl⟩, ⟨prod.lift_fst _ _, prod.lift_snd _ _, rfl⟩,
    prod.lift_fst _ _, prod.lift_snd _ _, (graphMul_assoc _ _ _).symm⟩
  rw [graphMul, ← prod.comp_lift, prod.lift_fst_snd, Category.comp_id]

end Graphs

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [IsDomain H] {ρ : MatrixRealisation k H}
  (hρ : ∀ {R : CommAlgCat.{u} k} {a b N : ℕ} {g : LoopGroup k H R} (hg : HasLevel ρ N g)
    (hab : a + N ≤ b), Set.range (graphPointOver hg hab).left ⊆ graphLocus ρ a b)

section Edges

variable {l : Fin 3 → ℕ} (hl : Antitone l)

/-- The first loop of a pair and its graph. -/
@[reducible] def pairFirst : (loopZigzag hl hρ (familyPair ρ hl)).Hom (edgeZigzag ρ (l 1) (l 0))
    (deRhamMap (bundlePair k H (0 : Fin 3) 1)) ((schemeDeRham k).map prod.fst) :=
  loopEdge hl hρ (by decide) prod.fst (liftPoints_fst _ _)

/-- The second loop of a pair and its graph. -/
@[reducible] def pairSecond : (loopZigzag hl hρ (familyPair ρ hl)).Hom (edgeZigzag ρ (l 2) (l 1))
    (deRhamMap (bundlePair k H (1 : Fin 3) 2)) ((schemeDeRham k).map prod.snd) :=
  loopEdge hl hρ (by decide) prod.snd (liftPoints_snd _ _)

/-- The composite of a pair of loops and its graph. -/
@[reducible] def pairWhole : (loopZigzag hl hρ (familyPair ρ hl)).Hom (edgeZigzag ρ (l 2) (l 0))
    (deRhamMap (bundlePair k H (0 : Fin 3) 2)) ((schemeDeRham k).map (graphComp ρ _ _ _)) :=
  loopEdge hl hρ (by decide) _ (liftPoints_graphComp ρ hl _ _)

end Edges

variable {𝒞 : Prestack k → Type u₂} [∀ X, Category.{v₂} (𝒞 X)]
  [∀ X, MonoidalCategory (𝒞 X)] [∀ X, Preadditive (𝒞 X)]
  {pull : ∀ {X Y : Prestack k}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X}
  [∀ {X Y : Prestack k} (f : X ⟶ Y), (pull f).Monoidal] {κ : PullbackComp pull}
  {𝒮 : Type*} [Category* 𝒮] [MonoidalCategory 𝒮] [Preadditive 𝒮] [Linear k 𝒮] {I : Type*}
  {s : I → 𝒮} {n : I → ℕ}
  {K : ∀ (i : I) {a b : ℕ}, a + n i ≤ b → 𝒞 ((schemeDeRham k).obj (graphAmbient ρ a b))}
  {z : ∀ (i : I) {a b : ℕ} (h : a + n i ≤ b), k → (K i h ⟶ K i h)}
  (G : SchemeProducts κ (fun {a b c} _ _ => graphComp ρ a b c) s z)
  {A : I → 𝒞 (loopPrestack k H (Fin 2)).deRham}
  (X : ∀ (i : I) {a b : ℕ} (h : a + n i ≤ b), (edgeZigzag ρ a b).Link pull (A i) (K i h))

section Three

variable {l : Fin 3 → ℕ} (hl : Antitone l) {i j m : I} (hi : l 1 + n i ≤ l 0) (hj : l 2 + n j ≤ l 1)
  (hm : l 2 + n m ≤ l 0) (p : s i ⊗ s j ⟶ s m)
  (x : (pull (deRhamMap (bundlePair k H (0 : Fin 3) 1))).obj (A i) ⊗
    (pull (deRhamMap (bundlePair k H (1 : Fin 3) 2))).obj (A j) ⟶
      (pull (deRhamMap (bundlePair k H (0 : Fin 3) 2))).obj (A m))

/-- **Products on chains of loops that belong to maps.** -/
def IsProductOf : Prop :=
  Zigzag.Linked κ (X i hi) (X j hj) (X m hm) (pairFirst hρ hl) (pairSecond hρ hl) (pairWhole hρ hl)
    x (G.toHom i j m (hl (by decide)) (hl (by decide)) hi hj hm p)

variable {hl hi hj hm p x}

/-- Products that belong to multiples. -/
theorem IsProductOf.smul (h : IsProductOf hρ G X hl hi hj hm p x) {c : k} {a : A m ⟶ A m}
    (hc : (X m hm).Map (X m hm) a (z m hm c)) :
    IsProductOf hρ G X hl hi hj hm (c • p) (x ≫ (pull _).map a) := by
  have h' := Zigzag.Linked.comp_last h hc
  rw [← G.toHom_smul] at h'
  exact h'

/-- Only the zero map has the product zero, if the products of values on graphs are those of one
map. -/
theorem IsProductOf.eq_zero [∀ {X Y : Prestack k} (f : X ⟶ Y), (pull f).Additive]
    (h : IsProductOf hρ G X hl hi hj hm p 0)
    (hG : Function.Injective (G.toHom i j m (hl (by decide)) (hl (by decide)) hi hj hm))
    (hV : Function.Injective ((pull (deRhamMap (loopFamilies hl hρ) ≫
      (loopZigzag hl hρ (familyPair ρ hl)).snd')).map :
        ((pull ((schemeDeRham k).map prod.fst)).obj (K i hi) ⊗
          (pull ((schemeDeRham k).map prod.snd)).obj (K j hj) ⟶
            (pull ((schemeDeRham k).map (graphComp ρ _ _ _))).obj (K m hm)) → _)) : p = 0 :=
  (injective_iff_map_eq_zero _).1 hG _ (Zigzag.Linked.eq_zero h (v := deRhamMap (loopLevels hl))
    ((LanglandsTheory.deRhamMap_comp_eq _ _).trans ((congrArg deRhamMap
      (loopFamilies_actedAtlas hl hρ).symm).trans (LanglandsTheory.deRhamMap_comp_eq _ _).symm)) hV)

end Three

section Faces

variable {B : Type} [Preorder B] {l : B → ℕ} {hl : Antitone l} {Y : Over (Spec (CommRingCat.of k))}
  {N : (graphFamilies ρ hl).space ⟶ (Scheme.schemePoints (.of k)).obj Y} {φ : Fin 3 ↪o B}
  {i j m : I} {hi : (l ∘ φ) 1 + n i ≤ (l ∘ φ) 0} {hj : (l ∘ φ) 2 + n j ≤ (l ∘ φ) 1}
  {hm : (l ∘ φ) 2 + n m ≤ (l ∘ φ) 0} {p : s i ⊗ s j ⟶ s m}
  {x : (pull (deRhamMap (bundlePair k H (0 : Fin 3) 1))).obj (A i) ⊗
      (pull (deRhamMap (bundlePair k H (1 : Fin 3) 2))).obj (A j) ⟶
        (pull (deRhamMap (bundlePair k H (0 : Fin 3) 2))).obj (A m)}
  {b₀ b₁ b₂ : B} {h₀₁ : b₀ < b₁} {h₁₂ : b₁ < b₂}
  {q₁ : Y ⟶ graphAmbient ρ (l b₁) (l b₀)} {q₂ : Y ⟶ graphAmbient ρ (l b₂) (l b₁)}
  {q₃ : Y ⟶ graphAmbient ρ (l b₂) (l b₀)}
  (hq₁ : N ≫ (Scheme.schemePoints (.of k)).map q₁ = familyMember ρ hl h₀₁)
  (hq₂ : N ≫ (Scheme.schemePoints (.of k)).map q₂ = familyMember ρ hl h₁₂)
  {d : Y ⟶ graphAmbient ρ (l b₁) (l b₀) ⨯ graphAmbient ρ (l b₂) (l b₁)}
  (c₁ : d ≫ prod.fst = q₁) (c₂ : d ≫ prod.snd = q₂) (c₃ : d ≫ graphComp ρ _ _ _ = q₃)

include hq₁ hq₂ c₁ c₂

/-- Points of families whose images are two graphs. -/
theorem map_eq_liftPoints : N ≫ (Scheme.schemePoints (.of k)).map d =
    liftPoints (familyMember ρ hl h₀₁) (familyMember ρ hl h₁₂) := by
  obtain rfl : d = prod.lift q₁ q₂ := prod.hom_ext (by rw [c₁, prod.lift_fst])
    (by rw [c₂, prod.lift_snd])
  exact map_lift_eq_liftPoints hq₁ hq₂

include c₃

/-- Points of families whose images are the composite of two graphs. -/
theorem map_eq_familyMember :
    N ≫ (Scheme.schemePoints (.of k)).map q₃ = familyMember ρ hl (h₀₁.trans h₁₂) := by
  subst c₃
  exact comp_map_comp (map_eq_liftPoints hq₁ hq₂ c₁ c₂) (liftPoints_graphComp ρ hl h₀₁ h₁₂)

/-- Products on three of the bundles. -/
theorem IsProductOf.face (h : IsProductOf hρ G X (hl.comp_monotone φ.monotone) hi hj hm p x)
    (e₀ : φ 0 = b₀) (e₁ : φ 1 = b₁) (e₂ : φ 2 = b₂) (hi' : l b₁ + n i ≤ l b₀)
    (hj' : l b₂ + n j ≤ l b₁) (hm' : l b₂ + n m ≤ l b₀)
    (hq₃ : N ≫ (Scheme.schemePoints (.of k)).map q₃ = familyMember ρ hl (h₀₁.trans h₁₂)) :
    Zigzag.Linked κ (X i hi') (X j hj') (X m hm') (loopEdge (N := N) hl hρ h₀₁ q₁ hq₁)
      (loopEdge hl hρ h₁₂ q₂ hq₂) (loopEdge hl hρ (h₀₁.trans h₁₂) q₃ hq₃)
      (κ.pullMul (deRhamMap_restrict_bundlePair φ 0 1 e₀ e₁)
        (deRhamMap_restrict_bundlePair φ 1 2 e₁ e₂) (deRhamMap_restrict_bundlePair φ 0 2 e₀ e₂) x)
      (κ.pullMul (map_comp_map (schemeDeRham k) c₁) (map_comp_map (schemeDeRham k) c₂)
        (map_comp_map (schemeDeRham k) c₃)
        (G.toHom i j m (hl h₁₂.le) (hl h₀₁.le) hi' hj' hm' p)) := by
  subst e₀ e₁ e₂
  have hd := (map_eq_liftPoints hq₁ hq₂ c₁ c₂).trans (familyRestriction_familyPair ρ hl φ).symm
  exact Zigzag.Linked.pullMul h (loopFace_loopEdge hl hρ φ hd _ _ _ c₁)
    (loopFace_loopEdge hl hρ φ hd _ _ _ c₂) (loopFace_loopEdge hl hρ φ hd _ _ _ c₃)

end Faces

variable [∀ {X Y : Prestack k} (f : X ⟶ Y), (pull f).Additive]

/-- **Pullbacks that are bijective, or injective, on the maps of products of two values.** -/
structure DetectsPairs : Prop where
  loops {l : Fin 3 → ℕ} (hl : Antitone l) {i j m : I} (hi : l 1 + n i ≤ l 0) (hj : l 2 + n j ≤ l 1)
    (hm : l 2 + n m ≤ l 0) : Function.Bijective
      ((pull (loopZigzag hl hρ (familyPair ρ hl)).fst).map :
        ((pull (deRhamMap (bundlePair k H (0 : Fin 3) 1))).obj (A i) ⊗
          (pull (deRhamMap (bundlePair k H (1 : Fin 3) 2))).obj (A j) ⟶
            (pull (deRhamMap (bundlePair k H (0 : Fin 3) 2))).obj (A m)) → _)
  families {l : Fin 3 → ℕ} (hl : Antitone l) {i j m : I} (hi : l 1 + n i ≤ l 0)
    (hj : l 2 + n j ≤ l 1) (hm : l 2 + n m ≤ l 0) : Function.Bijective
      ((pull (loopZigzag hl hρ (familyPair ρ hl)).fst').map :
        ((pull (pairFirst hρ hl).mid).obj (X i hi).mid ⊗
          (pull (pairSecond hρ hl).mid).obj (X j hj).mid ⟶
            (pull (pairWhole hρ hl).mid).obj (X m hm).mid) → _)
  graphs {l : Fin 3 → ℕ} (hl : Antitone l) {i j m : I} (hi : l 1 + n i ≤ l 0) (hj : l 2 + n j ≤ l 1)
    (hm : l 2 + n m ≤ l 0) : Function.Injective ((pull (deRhamMap (loopFamilies hl hρ) ≫
      (loopZigzag hl hρ (familyPair ρ hl)).snd')).map :
        ((pull ((schemeDeRham k).map prod.fst)).obj (K i hi) ⊗
          (pull ((schemeDeRham k).map prod.snd)).obj (K j hj) ⟶
            (pull ((schemeDeRham k).map (graphComp ρ _ _ _))).obj (K m hm)) → _)

/-- **Pullbacks that are injective on the maps of products of three values.** -/
structure DetectsTriples : Prop where
  loops {l : Fin 4 → ℕ} (hl : Antitone l) {i j g f : I} (hi : l 1 + n i ≤ l 0)
    (hj : l 2 + n j ≤ l 1) (hg : l 3 + n g ≤ l 2) (hf : l 3 + n f ≤ l 0) : Function.Injective
      ((pull (loopZigzag hl hρ (familyTriple ρ hl)).fst).map :
        (((pull (deRhamMap (bundlePair k H (0 : Fin 4) 1))).obj (A i) ⊗
          (pull (deRhamMap (bundlePair k H (1 : Fin 4) 2))).obj (A j)) ⊗
            (pull (deRhamMap (bundlePair k H (2 : Fin 4) 3))).obj (A g) ⟶
              (pull (deRhamMap (bundlePair k H (0 : Fin 4) 3))).obj (A f)) → _)
  families {l : Fin 4 → ℕ} (hl : Antitone l) {i j g f : I} (hi : l 1 + n i ≤ l 0)
    (hj : l 2 + n j ≤ l 1) (hg : l 3 + n g ≤ l 2) (hf : l 3 + n f ≤ l 0) : Function.Injective
      ((pull (loopZigzag hl hρ (familyTriple ρ hl)).fst').map :
        (((pull (deRhamMap (familyWindow ρ hl (show (0 : Fin 4) < 1 by decide)))).obj (X i hi).mid ⊗
          (pull (deRhamMap (familyWindow ρ hl (show (1 : Fin 4) < 2 by decide)))).obj
            (X j hj).mid) ⊗
            (pull (deRhamMap (familyWindow ρ hl (show (2 : Fin 4) < 3 by decide)))).obj
              (X g hg).mid ⟶
              (pull (deRhamMap (familyWindow ρ hl (show (0 : Fin 4) < 3 by decide)))).obj
                (X f hf).mid) → _)

/-- Levels that decrease. -/
theorem antitone_three {a b c i j : ℕ} (h : b + i ≤ c) (h' : a + j ≤ b) : Antitone ![c, b, a] :=
  Fin.antitone_iff_succ_le.2 (Fin.forall_fin_two.2
    ⟨(Nat.le_add_right _ _).trans h, (Nat.le_add_right _ _).trans h'⟩)

/-- **Each map has a product on chains of loops**, additively. -/
theorem exists_isProductOf (hD : DetectsPairs hρ X) :
    ∃ Φ : ℕ → ℕ → ℕ → ∀ i j m : I, (s i ⊗ s j ⟶ s m) →+
      ((pull (deRhamMap (bundlePair k H (0 : Fin 3) 1))).obj (A i) ⊗
        (pull (deRhamMap (bundlePair k H (1 : Fin 3) 2))).obj (A j) ⟶
          (pull (deRhamMap (bundlePair k H (0 : Fin 3) 2))).obj (A m)),
      (∀ {l : Fin 3 → ℕ} (hl : Antitone l) {i j m : I} (hi : l 1 + n i ≤ l 0)
        (hj : l 2 + n j ≤ l 1) (hm : l 2 + n m ≤ l 0) (p : s i ⊗ s j ⟶ s m),
          IsProductOf hρ G X hl hi hj hm p (Φ (l 2) (l 1) (l 0) i j m p)) ∧
      ∀ {a b c : ℕ} {i j m : I}, ¬ (b + n i ≤ c ∧ a + n j ≤ b ∧ a + n m ≤ c) →
        Φ a b c i j m = 0 := by
  have key (l : Fin 3 → ℕ) (i j m : I) : ∃ φ : (s i ⊗ s j ⟶ s m) →+
      ((pull (deRhamMap (bundlePair k H (0 : Fin 3) 1))).obj (A i) ⊗
        (pull (deRhamMap (bundlePair k H (1 : Fin 3) 2))).obj (A j) ⟶
          (pull (deRhamMap (bundlePair k H (0 : Fin 3) 2))).obj (A m)),
      (∀ (hl : Antitone l) (hi : l 1 + n i ≤ l 0) (hj : l 2 + n j ≤ l 1) (hm : l 2 + n m ≤ l 0)
        (p : s i ⊗ s j ⟶ s m), IsProductOf hρ G X hl hi hj hm p (φ p)) ∧
      (¬ (l 1 + n i ≤ l 0 ∧ l 2 + n j ≤ l 1 ∧ l 2 + n m ≤ l 0) → φ = 0) := by
    by_cases h : l 1 + n i ≤ l 0 ∧ l 2 + n j ≤ l 1 ∧ l 2 + n m ≤ l 0
    · have hl : Antitone l := Fin.antitone_iff_succ_le.2 (Fin.forall_fin_two.2
        ⟨(Nat.le_add_right _ _).trans h.1, (Nat.le_add_right _ _).trans h.2.1⟩)
      obtain ⟨φ, hφ⟩ := Zigzag.exists_addMonoidHom_linked κ (X₁ := X i h.1) (X₂ := X j h.2.1)
        (X₃ := X m h.2.2) (f₁ := pairFirst hρ hl) (f₂ := pairSecond hρ hl) (f₃ := pairWhole hρ hl)
        (hD.loops hl h.1 h.2.1 h.2.2) (hD.families hl h.1 h.2.1 h.2.2)
        (G.toHom i j m (hl (by decide)) (hl (by decide)) h.1 h.2.1 h.2.2)
      exact ⟨φ, fun _ _ _ _ => hφ, absurd h⟩
    · exact ⟨0, fun _ hi hj hm => absurd ⟨hi, hj, hm⟩ h, fun _ => rfl⟩
  choose φ h h' using key
  refine ⟨fun a b c => φ ![c, b, a], fun {l} hl {i j m} => ?_,
    fun {a b c i j m} => h' ![c, b, a] i j m⟩
  have e : ![l 0, l 1, l 2] = l := funext fun i => by fin_cases i <;> rfl
  simp only [e]
  exact h l i j m hl

/-- **Products on chains of loops are associative**, up to the constants. -/
theorem exists_assoc_isProductOf
    {Φ : ℕ → ℕ → ℕ → ∀ i j m : I, (s i ⊗ s j ⟶ s m) →+
      ((pull (deRhamMap (bundlePair k H (0 : Fin 3) 1))).obj (A i) ⊗
        (pull (deRhamMap (bundlePair k H (1 : Fin 3) 2))).obj (A j) ⟶
          (pull (deRhamMap (bundlePair k H (0 : Fin 3) 2))).obj (A m))}
    (hΦ : ∀ {l : Fin 3 → ℕ} (hl : Antitone l) {i j m : I} (hi : l 1 + n i ≤ l 0)
        (hj : l 2 + n j ≤ l 1) (hm : l 2 + n m ≤ l 0) (p : s i ⊗ s j ⟶ s m),
          IsProductOf hρ G X hl hi hj hm p (Φ (l 2) (l 1) (l 0) i j m p))
    {i j g f : I} {J J' : Type} [Fintype J] [Fintype J'] (m : J → I)
    (p : ∀ x, s i ⊗ s j ⟶ s (m x)) (q : ∀ x, s (m x) ⊗ s g ⟶ s f) (m' : J' → I)
    (p' : ∀ x, s j ⊗ s g ⟶ s (m' x)) (q' : ∀ x, s i ⊗ s (m' x) ⟶ s f)
    (e : ∑ x, p x ▷ s g ≫ q x = (α_ _ _ _).hom ≫ ∑ x, s i ◁ p' x ≫ q' x) :
    ∃ M, ∀ {B : Type} [Preorder B] {l : B → ℕ} (hl : Antitone l) {b₀ b₁ b₂ b₃ : B} (h₁ : b₀ < b₁)
      (h₂ : b₁ < b₂) (h₃ : b₂ < b₃) (_ : l b₁ + M ≤ l b₀) (_ : l b₂ + M ≤ l b₁)
      (_ : l b₃ + M ≤ l b₂) (hi : l b₁ + n i ≤ l b₀) (hj : l b₂ + n j ≤ l b₁)
      (hg : l b₃ + n g ≤ l b₂) (hf : l b₃ + n f ≤ l b₀)
      {N : (graphFamilies ρ hl).space ⟶ (Scheme.schemePoints (.of k)).obj ((graphAmbient ρ (l b₁)
        (l b₀) ⨯ graphAmbient ρ (l b₂) (l b₁)) ⨯ graphAmbient ρ (l b₃) (l b₂))}
      (_ : N = liftPoints (liftPoints (familyMember ρ hl h₁) (familyMember ρ hl h₂))
        (familyMember ρ hl h₃))
      (_ : Function.Injective ((pull (loopZigzag hl hρ N).fst).map :
        (((pull (deRhamMap (bundlePair k H b₀ b₁))).obj (A i) ⊗
          (pull (deRhamMap (bundlePair k H b₁ b₂))).obj (A j)) ⊗
            (pull (deRhamMap (bundlePair k H b₂ b₃))).obj (A g) ⟶
              (pull (deRhamMap (bundlePair k H b₀ b₃))).obj (A f)) → _))
      (_ : Function.Injective ((pull (loopZigzag hl hρ N).fst').map :
        (((pull (deRhamMap (familyWindow ρ hl h₁))).obj (X i hi).mid ⊗
          (pull (deRhamMap (familyWindow ρ hl h₂))).obj (X j hj).mid) ⊗
            (pull (deRhamMap (familyWindow ρ hl h₃))).obj (X g hg).mid ⟶
              (pull (deRhamMap (familyWindow ρ hl (h₁.trans (h₂.trans h₃))))).obj
                (X f hf).mid) → _)),
    ∑ r, κ.pullMul (deRhamMap_restrict_bundlePair ![b₀, b₁, b₂] 0 1 rfl rfl)
          (deRhamMap_restrict_bundlePair ![b₀, b₁, b₂] 1 2 rfl rfl)
          (deRhamMap_restrict_bundlePair ![b₀, b₁, b₂] 0 2 rfl rfl)
          (Φ (l b₂) (l b₁) (l b₀) i j (m r) (p r)) ▷ _ ≫
        κ.pullMul (deRhamMap_restrict_bundlePair ![b₀, b₂, b₃] 0 1 rfl rfl)
          (deRhamMap_restrict_bundlePair ![b₀, b₂, b₃] 1 2 rfl rfl)
          (deRhamMap_restrict_bundlePair ![b₀, b₂, b₃] 0 2 rfl rfl)
          (Φ (l b₃) (l b₂) (l b₀) (m r) g f ((G.unit (l b₃) (l b₂) (l b₁) (l b₀) : k) • q r)) =
      ∑ r, (α_ _ _ _).hom ≫
        _ ◁ κ.pullMul (deRhamMap_restrict_bundlePair ![b₁, b₂, b₃] 0 1 rfl rfl)
          (deRhamMap_restrict_bundlePair ![b₁, b₂, b₃] 1 2 rfl rfl)
          (deRhamMap_restrict_bundlePair ![b₁, b₂, b₃] 0 2 rfl rfl)
          (Φ (l b₃) (l b₂) (l b₁) j g (m' r) (p' r)) ≫
        κ.pullMul (deRhamMap_restrict_bundlePair ![b₀, b₁, b₃] 0 1 rfl rfl)
          (deRhamMap_restrict_bundlePair ![b₀, b₁, b₃] 1 2 rfl rfl)
          (deRhamMap_restrict_bundlePair ![b₀, b₁, b₃] 0 2 rfl rfl)
          (Φ (l b₃) (l b₁) (l b₀) i (m' r) f (q' r)) := by
  obtain ⟨M, hM⟩ := G.assoc m p q m' p' q' e
  refine ⟨M + ∑ x, n (m x) + ∑ x, n (m' x), fun {B} _ {l} hl {b₀ b₁ b₂ b₃} h₁ h₂ h₃ a₁ a₂ a₃ hi hj
    hg hf {N} hN hZ hZ' => ?_⟩
  have hs (x : J) := Finset.single_le_sum (f := fun x => n (m x)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ x)
  have hs' (x : J') := Finset.single_le_sum (f := fun x => n (m' x)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ x)
  have hm (x : J) : l b₂ + n (m x) ≤ l b₀ := by have := hs x; omega
  have hm' (x : J') : l b₃ + n (m' x) ≤ l b₁ := by have := hs' x; omega
  obtain ⟨q₁₂, q₂₃, q₁₃, d₀, d₁, d₂, s₃, ⟨t₁, t₂, t₃⟩, ⟨u₁, u₂, u₃⟩, v₁, v₂, v₃⟩ :=
    exists_graphComposites ρ (l b₃) (l b₂) (l b₁) (l b₀)
  have e₁ := comp_map_fst_fst hN
  have e₂ := comp_map_fst_snd hN
  have e₃ := comp_map_snd hN
  have e₁₂ := map_eq_familyMember e₁ e₂ rfl rfl s₃
  have e₂₃ := map_eq_familyMember e₂ e₃ u₁ u₂ u₃
  have e₁₃ := map_eq_familyMember e₁₂ e₃ t₁ t₂ t₃
  exact Zigzag.assoc_of_linked (X₁ := X i hi) (X₂ := X j hj) (X₃ := X g hg) (X₄ := X f hf)
    (fun r => (hΦ _ hi hj (hm r) (p r)).face hρ G X (φ := threeOf h₁ h₂) e₁ e₂ rfl rfl s₃
      rfl rfl rfl hi hj (hm r) e₁₂)
    (fun r => (hΦ _ (hm r) hg hf _).face hρ G X (φ := threeOf (h₁.trans h₂) h₃) e₁₂ e₃ t₁ t₂ t₃
      rfl rfl rfl (hm r) hg hf e₁₃)
    (fun r => (hΦ _ hj hg (hm' r) (p' r)).face hρ G X (φ := threeOf h₂ h₃) e₂ e₃ u₁ u₂ u₃
      rfl rfl rfl hj hg (hm' r) e₂₃)
    (fun r => (hΦ _ hi (hm' r) hf (q' r)).face hρ G X (φ := threeOf h₁ (h₂.trans h₃)) e₁ e₂₃ v₁
      v₂ v₃ rfl rfl rfl hi (hm' r) hf e₁₃)
    hZ hZ' (hM (by omega) (by omega) (by omega) hi hj hg hf hm hm' s₃ t₁ t₂ t₃ u₁ u₂ u₃ v₁ v₂ v₃)

section Simple

open TensorCat

variable {C : Type*} [Category* C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsLocallyFinite k C] [IsSemisimple C]
  [∀ X, MonoidalPreadditive (𝒞 X)] {U : C ⥤ 𝒞 (loopPrestack k H (Fin 2)).deRham} [U.Additive]
  {n : SimpleClass C → ℕ} {K : ∀ (i : SimpleClass C) {a b : ℕ}, a + n i ≤ b →
    𝒞 ((schemeDeRham k).obj (graphAmbient ρ a b))}
  {z : ∀ (i : SimpleClass C) {a b : ℕ} (h : a + n i ≤ b), k → (K i h ⟶ K i h)}
  {X : ∀ (i : SimpleClass C) {a b : ℕ} (h : a + n i ≤ b),
    (edgeZigzag ρ a b).Link pull (U.obj i.out) (K i h)}

/-- **Products of values on chains of loops** from products on graphs of the values of simple
objects. -/
theorem nonempty_loopMultiplication
    (G : SchemeProducts κ (fun {a b c} _ _ => graphComp ρ a b c) SimpleClass.out z)
    (hD : DetectsPairs hρ X) (hT : DetectsTriples hρ X)
    (hX : ∀ i {a b : ℕ} (h : a + n i ≤ b) (r : k),
      Nonempty ((X i h).Map (X i h) (U.map (r • 𝟙 i.out)) (z i h r)))
    (hU : ∀ (i j m : SimpleClass C) (r : k)
      (x : (pull (deRhamMap (bundlePair k H (0 : Fin 3) 1))).obj (U.obj i.out) ⊗
        (pull (deRhamMap (bundlePair k H (1 : Fin 3) 2))).obj (U.obj j.out) ⟶
          (pull (deRhamMap (bundlePair k H (0 : Fin 3) 2))).obj (U.obj m.out)),
      (pull _).map (U.map (r • 𝟙 i.out)) ▷ _ ≫ x = x ≫ (pull _).map (U.map (r • 𝟙 m.out)) ∧
        _ ◁ (pull _).map (U.map (r • 𝟙 j.out)) ≫ x = x ≫ (pull _).map (U.map (r • 𝟙 m.out))) :
    Nonempty (LoopMultiplication κ U) := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_isProductOf hρ G X hD
  have hr {a b c : ℕ} {i j m : SimpleClass C} (r : k) (p : i.out ⊗ j.out ⟶ m.out) :
      Φ a b c i j m (r • p) = Φ a b c i j m p ≫ (pull _).map (U.map (r • 𝟙 m.out)) := by
    by_cases h : b + n i ≤ c ∧ a + n j ≤ b ∧ a + n m ≤ c
    · have hl := antitone_three h.1 h.2.1
      obtain ⟨y⟩ := hX m h.2.2 r
      exact Zigzag.Linked.unique (hD.loops hl h.1 h.2.1 h.2.2) (hD.families hl h.1 h.2.1 h.2.2)
        (hΦ hl h.1 h.2.1 h.2.2 (r • p)) ((hΦ hl h.1 h.2.1 h.2.2 p).smul hρ G X y)
    · rw [hΦ' h, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, zero_comp]
  choose μ hμ hμ' using fun l : ℕ × ℕ × ℕ => exists_valueProduct k
    (fun i j m => Φ l.1 l.2.1 l.2.2 i j m) (fun i j m p r => hr r p)
    (fun i j m p r => (hU i j m r _).1.trans (hr r p).symm)
    (fun i j m p r => (hU i j m r _).2.trans (hr r p).symm)
  refine ⟨fun a b c => μ (a, b, c), fun a b c => hμ (a, b, c), G.unit,
    exists_assoc_valueProduct k κ _ _ _ _ _ _ _ _ _ _ _ _ hμ (fun a b c e => (G.unit a b c e : k))
      fun i j g f {J J'} _ _ m p q m' p' q' e => ?_, fun V W => ?_⟩
  · obtain ⟨M, hM⟩ := exists_assoc_isProductOf hρ G X hΦ m p q m' p' q' e
    refine ⟨M + n i + n j + n g + n f, fun a b c e h => ?_⟩
    have hl : Antitone ![e, c, b, a] := Fin.antitone_iff_succ_le.2 (Fin.forall_fin_succ.2
      ⟨(Nat.le_add_right _ _).trans h.2.2, Fin.forall_fin_two.2
        ⟨(Nat.le_add_right _ _).trans h.2.1, (Nat.le_add_right _ _).trans h.1⟩⟩)
    have hi : c + n i ≤ e := by omega
    have hj : b + n j ≤ c := by omega
    have hg : a + n g ≤ b := by omega
    have hf : a + n f ≤ e := by omega
    have key := hM hl (b₀ := 0) (b₁ := 1) (b₂ := 2) (b₃ := 3) (by decide) (by decide) (by decide)
      (show c + M ≤ e by omega) (show b + M ≤ c by omega) (show a + M ≤ b by omega) hi hj hg hf
      (N := familyTriple ρ hl) rfl (hT.loops hl hi hj hg hf) (hT.families hl hi hj hg hf)
    simp only [hμ', Preadditive.sum_comp, Category.assoc, ← κ.pullMul_comp_map, ← hr]
    exact key
  · obtain ⟨N, hN⟩ := exists_forall_eq_zero_of_simple k
      (Q := U ⋙ pull (deRhamMap (bundlePair k H (0 : Fin 3) 2)))
      (W := fun n => {l | l.1 + n ≤ l.2.1 ∧ l.2.1 + n ≤ l.2.2})
      (fun a b h l hl => ⟨by have := hl.1; omega, by have := hl.2; omega⟩) (μ := μ)
      (fun f g => ⟨_, fun l => hμ l f g⟩) (fun i j m => by
        obtain ⟨N, hN⟩ := G.injective i j m
        refine ⟨N + n i + n j + n m, fun ⟨a, b, c⟩ ⟨h, h'⟩ p hp => ?_⟩
        have h : a + (N + n i + n j + n m) ≤ b := h
        have h' : b + (N + n i + n j + n m) ≤ c := h'
        have hi : b + n i ≤ c := by omega
        have hj : a + n j ≤ b := by omega
        have hm : a + n m ≤ c := by omega
        have hl := antitone_three hi hj
        have h₀ := hΦ hl hi hj hm p
        rw [show Φ (![c, b, a] 2) (![c, b, a] 1) (![c, b, a] 0) i j m p = 0 from
          (hμ' _ _ _ _ _).symm.trans hp] at h₀
        exact h₀.eq_zero hρ G X (hN (by omega) (by omega) hi hj hm) (hD.graphs hl hi hj hm)) V W
    exact ⟨N, fun a b c h => hN (a, b, c) h⟩

end Simple

end SatakeTheory.OneLabel

end
