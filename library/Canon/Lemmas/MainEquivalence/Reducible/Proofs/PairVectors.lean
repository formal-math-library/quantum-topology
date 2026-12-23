import Canon.Lemmas.MainEquivalence.Reducible.ExteriorMaps
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExteriorProducts
import Canon.Lemmas.MainEquivalence.Reducible.VectorAssociativity

/-!
# Values of products of two vectors in direct images of exterior products

Let `κ n` be vectors over `Z` with values in exterior products `χ n ⊠ 𝒱 n`, the powers of `κ 1`.
For a fixed `w` the products of `κ n` and `κ w` have values at a point `x` of the curve.  These are
vectors with values in products of direct images with `𝒱 n` and `𝒱 w`, and multiplication by the
value of `κ 1` takes each of them to the next one.

## Main results

* `MainEquivalence.exists_imageVector_pairs`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack MonoidalCategory
  Functor.LaxMonoidal Functor.OplaxMonoidal LanglandsStatement LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : InfinityCat.IsCoCartesianFamily (moduleFamilyProj k)} {BG BL Z : Prestack k}
  {X : Over (Spec (CommRingCat.of k))} {x : point k ⟶ schemeDeRham X}

/-- **Values of products of two vectors** in direct images of exterior products. -/
theorem exists_imageVector_pairs {f : Z ⟶ prod BG BL}
    (hf : Tori.HasPerfectFibres (localSystemsMap X f))
    {𝓜 : ColoursQCoh hm (localSystems X (prod BG BL))}
    {α : (pullbackColourMap hm (localSystemsMap X f)).obj 𝓜 ⟶ 𝟙_ _}
    (hα : ∀ N, Function.Bijective fun φ : N ⟶ 𝓜 =>
      (pullbackColourMap hm (localSystemsMap X f)).map φ ≫ α)
    -- the vectors
    {χ : ℕ → ColoursQCoh hm BL} (c : ∀ n, χ 1 ⊗ χ n ≅ χ (n + 1)) (i : 𝟙_ _ ≅ χ 0)
    {𝒱 : ℕ → ColoursQCoh hm BG} (p : ∀ n, 𝒱 1 ⊗ 𝒱 n ⟶ 𝒱 (n + 1))
    {κ : ∀ n, 𝟙_ _ ⟶ (pullbackColourMap hm f).obj
      ((pullbackColourMap hm (prod.snd BG BL)).obj (χ n) ⊗
        (pullbackColourMap hm (prod.fst BG BL)).obj (𝒱 n))}
    (hκ : ∀ n, κ (n + 1) = ((λ_ _).inv ≫ (κ 1 ⊗ₘ κ n) ≫ μ (pullbackColourMap hm f) _ _) ≫
      (pullbackColourMap hm f).map (exteriorMul (pullbackColourMap hm (prod.snd BG BL))
        (pullbackColourMap hm (prod.fst BG BL)) (c n).hom (p n)))
    {u : 𝓜 ⟶ 𝓜 ⊗ (pullbackColourMap hm (evaluationAt x (prod BG BL))).obj
      ((pullbackColourMap hm (prod.snd BG BL)).obj (χ 1) ⊗
        (pullbackColourMap hm (prod.fst BG BL)).obj (𝒱 1))}
    (hu : (pullbackColourMap hm (localSystemsMap X f)).map u ≫ functionsMap α _ =
      α ≫ valueVector x (κ 1))
    -- direct images
    {P : ColoursQCoh hm (localSystems X (prod BG BL)) ⥤ ColoursQCoh hm (localSystems X BG)}
    (aP : pullbackColourMap hm (localSystemsMap X (prod.fst BG BL)) ⊣ P)
    [∀ M N, IsIso (aP.projectionMapRight M N)] (w : ℕ) :
    let v := pullbackColourMap hm (evaluationAt x BG)
    let v' := pullbackColourMap hm (evaluationAt x BL)
    let G := pullbackColourMap hm (localSystemsMap X (prod.snd BG BL))
    let e (n : ℕ) := exteriorIso (evaluationIso x (prod.fst BG BL))
      (evaluationIso x (prod.snd BG BL)) (χ n) (𝒱 n)
    ∃ (b : ∀ n, χ n ⊗ χ w ≅ χ (w + n))
      (z : ∀ n, 𝟙_ _ ⟶ P.obj (𝓜 ⊗ G.obj (v'.obj (χ (w + n)))) ⊗ v.obj (𝒱 n) ⊗ v.obj (𝒱 w)),
      (∀ n, z n ≫ imageStep G (u ≫ 𝓜 ◁ (e 1).hom) (μ v' _ _ ≫ v'.map (c (w + n)).hom) aP ▷ _ ≫
        (α_ _ _ _).hom ≫ _ ◁ ((α_ _ _ _).inv ≫ (μ v _ _ ≫ v.map (p n)) ▷ _) = z (n + 1)) ∧
      ∀ (n : ℕ) (π : 𝒱 n ⊗ 𝒱 w ⟶ 𝒱 (w + n)) {j : 𝟙_ _ ⟶ 𝓜 ⊗ _},
        (pullbackColourMap hm (localSystemsMap X f)).map j ≫ functionsMap α _ =
          η (pullbackColourMap hm (localSystemsMap X f)) ≫ valueVector x
            (((λ_ _).inv ≫ (κ n ⊗ₘ κ w) ≫ μ (pullbackColourMap hm f) _ _) ≫
              (pullbackColourMap hm f).map (exteriorMul (pullbackColourMap hm (prod.snd BG BL))
                (pullbackColourMap hm (prod.fst BG BL)) (b n).hom π)) →
        z n ≫ _ ◁ (μ v _ _ ≫ v.map π) = imageVector G aP (j ≫ 𝓜 ◁ (e (w + n)).hom) := by
  intro v v' G e
  let P₀ := pullbackColourMap hm f
  let G₀ := pullbackColourMap hm (prod.snd BG BL)
  let F₀ := pullbackColourMap hm (prod.fst BG BL)
  let b (n : ℕ) : χ n ⊗ χ w ≅ χ (w + n) := chainIso (𝟭 _) c i (K := fun n => χ (w + n))
    (fun n => c (w + n)) n
  have hb (n : ℕ) : (c n).hom ▷ χ w ≫ (b (n + 1)).hom =
      (α_ _ _ _).hom ≫ χ 1 ◁ (b n).hom ≫ (c (w + n)).hom := by
    have h := whiskerRight_chainIso (𝟭 _) c i (K := fun n => χ (w + n)) (fun n => c (w + n)) n
    simpa using h
  -- the products
  let l (n : ℕ) : 𝟙_ _ ⟶ P₀.obj (G₀.obj (χ (w + n)) ⊗ F₀.obj (𝒱 n ⊗ 𝒱 w)) :=
    ((λ_ _).inv ≫ (κ n ⊗ₘ κ w) ≫ μ P₀ _ _) ≫ P₀.map (exteriorMul G₀ F₀ (b n).hom (𝟙 _))
  have hl (n : ℕ) : l (n + 1) = ((λ_ _).inv ≫ (κ 1 ⊗ₘ l n) ≫ μ P₀ _ _) ≫
      P₀.map (exteriorMul G₀ F₀ (c (w + n)).hom ((α_ _ _ _).inv ≫ p n ▷ 𝒱 w)) := by
    refine (congrArg (fun q => ((λ_ _).inv ≫ (q ⊗ₘ κ w) ≫ μ P₀ _ _) ≫ P₀.map _) (hκ n)).trans
      (vector_associativity P₀ (exteriorMul_associativity G₀ F₀ (hb n) (by simp)))
  choose j hj using fun n => (existsUnique_functionsMap_eq (x := x) hf hα (l n)).exists
  let e' (n : ℕ) := exteriorIso (evaluationIso (hm := hm) x (prod.fst BG BL))
    (evaluationIso x (prod.snd BG BL)) (χ (w + n)) (𝒱 n ⊗ 𝒱 w)
  refine ⟨b, fun n => imageVector G aP (j n ≫ 𝓜 ◁ (e' n).hom) ≫ _ ◁ δ v _ _, fun n => ?_,
    fun n π j' hj' => ?_⟩
  · have h := imageVector_exteriorIso_step (evaluationIso x (prod.fst BG BL))
      (evaluationIso x (prod.snd BG BL)) aP
      (value_comp_whiskerRight hf hα (hl n) hu (hj n) (hj (n + 1)))
    refine Eq.trans ?_ (congrArg (· ≫ _ ◁ δ v _ _) h)
    rw [Category.assoc, whisker_exchange_assoc, associator_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp, δ_comp_μ_map_whiskerRight]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rfl
  · have hE {O O' : ColoursQCoh hm (prod BG BL)} (a : 𝟙_ _ ⟶ P₀.obj O) (m : O ⟶ O')
        {j₁ : 𝟙_ _ ⟶ 𝓜 ⊗ (pullbackColourMap hm (evaluationAt x (prod BG BL))).obj O}
        {j₂ : 𝟙_ _ ⟶ 𝓜 ⊗ (pullbackColourMap hm (evaluationAt x (prod BG BL))).obj O'}
        (h₁ : (pullbackColourMap hm (localSystemsMap X f)).map j₁ ≫ functionsMap α _ =
          η (pullbackColourMap hm (localSystemsMap X f)) ≫ valueVector x a)
        (h₂ : (pullbackColourMap hm (localSystemsMap X f)).map j₂ ≫ functionsMap α _ =
          η (pullbackColourMap hm (localSystemsMap X f)) ≫ valueVector x (a ≫ P₀.map m)) :
        j₁ ≫ 𝓜 ◁ (pullbackColourMap hm (evaluationAt x (prod BG BL))).map m = j₂ := by
      refine (bijective_functionsMap hf hα _ _).1 ?_
      have h₃ := (evaluationIso (hm := hm) x f).hom.naturality m
      dsimp only [Functor.comp_map] at h₃ ⊢
      rw [h₂, Functor.map_comp, Category.assoc, functionsMap_naturality, reassoc_of% h₁,
        valueVector, valueVector, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
        h₃]
    have h := hE (l n) (_ ◁ F₀.map π) (hj n) (j₂ := j') (hj'.trans (congrArg (_ ≫ valueVector x ·)
      ((congrArg (_ ≫ ·) ((congrArg P₀.map (exteriorMul_eq_comp G₀ F₀ (b n).hom π)).trans
        (P₀.map_comp _ _))).trans (Category.assoc _ _ _).symm)))
    have h' : 𝓜 ◁ (pullbackColourMap hm (evaluationAt x (prod BG BL))).map
        (G₀.obj (χ (w + n)) ◁ F₀.map π) ≫ 𝓜 ◁ (e (w + n)).hom = 𝓜 ◁ (e' n).hom ≫
          𝓜 ◁ _ ◁ (pullbackColourMap hm (localSystemsMap X (prod.fst BG BL))).map (v.map π) := by
      rw [← MonoidalCategory.whiskerLeft_comp, exteriorIso_naturality,
        MonoidalCategory.whiskerLeft_comp]
    rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.δ_μ_assoc,
      imageVector_comp_whiskerLeft, ← h, Category.assoc, Category.assoc, h']

end MainEquivalence

end
