import Canon.Lemmas.MainEquivalence.Reducible.ExteriorVectors
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.FunctionProducts

/-!
# Values of vectors in direct images of exterior products

Let `f : Z ⟶ BG × BL` be a map of prestacks and `𝓜` the functions on the local systems with values
in `Z`.  Vectors over `Z` with values in exterior products `χ n ⊠ 𝒱 n` have values at a point `x` of
the curve.  These are vectors with values in products of the direct images of `𝓜 ⊗ χ n` with `𝒱 n`,
on the local systems with values in `BG`.

## Main results

* `MainEquivalence.exists_imageVector_comp_imageStep`: they multiply as the vectors do.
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

/-- **Values of vectors in direct images of exterior products**: if `κ (n + 1)` is the product of
`κ 1` and `κ n`, then multiplication by the value of `κ 1` takes that of `κ n` to that of
`κ (n + 1)`. -/
theorem exists_imageVector_comp_imageStep {f : Z ⟶ prod BG BL}
    (hf : Tori.HasPerfectFibres (localSystemsMap X f))
    {𝓜 : ColoursQCoh hm (localSystems X (prod BG BL))}
    {α : (pullbackColourMap hm (localSystemsMap X f)).obj 𝓜 ⟶ 𝟙_ _}
    (hα : ∀ N, Function.Bijective fun φ : N ⟶ 𝓜 =>
      (pullbackColourMap hm (localSystemsMap X f)).map φ ≫ α)
    -- the vectors
    {χ : ℕ → ColoursQCoh hm BL} (c : ∀ n, χ 1 ⊗ χ n ⟶ χ (n + 1)) {𝒱 : ℕ → ColoursQCoh hm BG}
    (p : ∀ n, 𝒱 1 ⊗ 𝒱 n ⟶ 𝒱 (n + 1))
    {κ : ∀ n, 𝟙_ _ ⟶ (pullbackColourMap hm f).obj
      ((pullbackColourMap hm (prod.snd BG BL)).obj (χ n) ⊗
        (pullbackColourMap hm (prod.fst BG BL)).obj (𝒱 n))}
    (hκ : ∀ n, κ (n + 1) = ((λ_ _).inv ≫ (κ 1 ⊗ₘ κ n) ≫ μ (pullbackColourMap hm f) _ _) ≫
      (pullbackColourMap hm f).map (exteriorMul (pullbackColourMap hm (prod.snd BG BL))
        (pullbackColourMap hm (prod.fst BG BL)) (c n) (p n)))
    {u : 𝓜 ⟶ 𝓜 ⊗ (pullbackColourMap hm (evaluationAt x (prod BG BL))).obj
      ((pullbackColourMap hm (prod.snd BG BL)).obj (χ 1) ⊗
        (pullbackColourMap hm (prod.fst BG BL)).obj (𝒱 1))}
    (hu : (pullbackColourMap hm (localSystemsMap X f)).map u ≫ functionsMap α _ =
      α ≫ valueVector x (κ 1))
    -- direct images
    {P : ColoursQCoh hm (localSystems X (prod BG BL)) ⥤ ColoursQCoh hm (localSystems X BG)}
    (aP : pullbackColourMap hm (localSystemsMap X (prod.fst BG BL)) ⊣ P)
    [∀ M N, IsIso (aP.projectionMapRight M N)] :
    let v := pullbackColourMap hm (evaluationAt x BG)
    let v' := pullbackColourMap hm (evaluationAt x BL)
    let G := pullbackColourMap hm (localSystemsMap X (prod.snd BG BL))
    let e (n : ℕ) := exteriorIso (evaluationIso x (prod.fst BG BL))
      (evaluationIso x (prod.snd BG BL)) (χ n) (𝒱 n)
    ∃ j : ∀ n, 𝟙_ _ ⟶ 𝓜 ⊗ (pullbackColourMap hm (evaluationAt x (prod BG BL))).obj
        ((pullbackColourMap hm (prod.snd BG BL)).obj (χ n) ⊗
          (pullbackColourMap hm (prod.fst BG BL)).obj (𝒱 n)),
      (∀ n, (pullbackColourMap hm (localSystemsMap X f)).map (j n) ≫ functionsMap α _ =
        η (pullbackColourMap hm (localSystemsMap X f)) ≫ valueVector x (κ n)) ∧
      ∀ n, imageVector G aP (j n ≫ 𝓜 ◁ (e n).hom) ≫
          imageStep G (u ≫ 𝓜 ◁ (e 1).hom) (μ v' _ _ ≫ v'.map (c n)) aP ▷ _ ≫
            (α_ _ _ _).hom ≫ _ ◁ (μ v _ _ ≫ v.map (p n)) =
        imageVector G aP (j (n + 1) ≫ 𝓜 ◁ (e (n + 1)).hom) := by
  intro v v' G e
  choose j hj using fun n => (existsUnique_functionsMap_eq (x := x) hf hα (κ n)).exists
  exact ⟨j, hj, fun n => imageVector_exteriorIso_step _ _ aP
    (value_comp_whiskerRight hf hα (hκ n) hu (hj n) (hj (n + 1)))⟩

end MainEquivalence

end
