import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ColourTorsor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.GapCrystal

/-!
# Gaps at a point of a curve and their crystal

There is a set of degrees, bounded below, outside of which every Laurent series at a point of a
smooth projective curve agrees with the expansion of exactly one function that is regular away from
the point.  The coefficients outside this set give maps to the crystal of operators with a bound for
the poles.  Their cofibre is compact and has no maps to constant crystals.

## Main result

* `SatakeTheory.CoarseFunctor.exists_gaps_poleCrystals`: the degrees and the cofibre.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  Opposite SSet MonoidalCategory Pretriangulated LaurentSeries
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open ClassicalLanglands hiding schemePrestack
open LanglandsSpectral.RankOne LanglandsSpectral
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap linearColours monoidalLinearColours linear_pullbackColourMap
  commShiftToColours isTriangulated_toColours
  smooth_of_fullSubcategory isSeparated_of_fullSubcategory
attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [hD : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}
  [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))
  {X : (smoothSeparatedFiniteType k).FullSubcategory} {x : smoothPoint k ⟶ X}
  {z : point k ⟶ (schemePrestack X.obj).deRham} (hR : ExtendsReductionPoints E)
  (hz : toPoint _ ≫ z = (schemeDeRham k).map x.hom) [X.obj.left.IsSeparated]
  [IsSmoothProjectiveCurve X.obj.hom] [AlgebraicGeometry.IsIntegral X.obj.left]
  [IsDiscreteValuationRing (X.obj.left.presheaf.stalk (ratPointImage x.hom))]
  {W₀ W₁ : X.obj.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁) (hW : W₀ ⊔ W₁ = ⊤)
  [hne : Nonempty (W₀ ⊓ W₁ : X.obj.left.Opens)]
  (hx : ratPointImage x.hom ∈ W₁) {s : Γ(X.obj.left, W₁)}
  (hs : X.obj.left.basicOpen s = W₀ ⊓ W₁)
  (hs' : IsUniformizerAt x.hom (X.obj.left.presheaf.germ W₁ _ hx s))
  {δ : ℕ → (𝟙_ _ ⟶ (colourOf hm E X ⋙ pullbackColourMap hm z).obj (extendOperators h₁))}
  (hδ : IsPowerBasis h₁ _ (seriesAt hs') s δ)
  (hW₀ : (W₀ : Set X.obj.left) = {ratPointImage x.hom}ᶜ) (hE : IsCrystalComparison X (E X))

include hE hW₀ in
/-- **Gaps and their crystal**: outside a set of degrees every Laurent series agrees with the
expansion of a function that is regular away from the point.  The cofibre of the coefficients
outside the set is compact and has no maps to constant crystals. -/
theorem exists_gaps_poleCrystals :
    ∃ (n : ℕ) (J : Finset (Set.Ico (-n : ℤ) n)) (I : Finset (Fin 1 × Set.Ico (-n : ℤ) n)),
      (∀ i, i ∈ I ↔ i.2 ∈ J) ∧
      (∀ w : k⸨X⸩, ∃ f ∈ regularExpansions hs' {ratPointImage x.hom}ᶜ,
        ∀ m ∉ chartDegrees I 0, f.coeff m = w.coeff m) ∧
      (∀ l : k⸨X⸩, (∀ m ∉ chartDegrees I 0, l.coeff m = 0) →
        (∀ b ∈ regularExpansions hs' {ratPointImage x.hom}ᶜ,
          ∀ f ∈ regularExpansions hs' {ratPointImage x.hom}ᶜ,
            (l * (b * derivative k f)).coeff (-1) = 0) → l = 0) ∧
      ∀ {t} {u : 𝟙_ _ ⟶ (pullbackColourMap hm z).obj t},
        (pullbackColourMap hm z).IsUniversalArrowTo u →
        ∃ (v : {j // j ∉ J} →
            (t ⟶ (poleCrystals hm hR hz h₀ h₁ hW hx hs hδ hs'.expansion_self).obj n))
          (K : StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham))
          (q : (poleCrystals hm hR hz h₀ h₁ hW hx hs hδ hs'.expansion_self).obj n ⟶
            (toColours hm _).obj K) (ε : _),
          (∀ j, u ≫ (pullbackColourMap hm z).map (v j) =
            (poleCrystals hm hR hz h₀ h₁ hW hx hs hδ hs'.expansion_self).coef n j.1) ∧
          Triangle.mk (biproduct.desc v) q ε ∈ distTriang _ ∧
          factorsFiniteSums.{u} _ K ∧ ∀ V, Subsingleton (K ⟶ (hoPull (toPoint _)).obj V) := by
  classical
  have : Nonempty W₀ := hne.map fun y => ⟨y.1, y.2.1⟩
  have : Nonempty W₁ := ⟨_, hx⟩
  have hU (y) : y ∈ W₀ ↔ y ≠ ratPointImage x.hom := Set.ext_iff.1 hW₀ y
  obtain ⟨J, M, hJ₁, hJ₂, h, h', h''⟩ := exists_gaps hs' hU fun _ => rfl
  obtain ⟨n, hn⟩ : ∃ n : ℕ, M ≤ n := ⟨M.toNat, Int.self_le_toNat M⟩
  have hJ₁ (m) (hm : (n : ℤ) ≤ m) : m ∈ J := hJ₁ m (hn.trans hm)
  have hJ₂ (m) (hm : m ∈ J) : -(n : ℤ) ≤ m := (neg_le_neg hn).trans (hJ₂ m hm)
  obtain ⟨I, hI⟩ := exists_chartDegrees_eq hJ₁ hJ₂ 1
  have hmem (a) : hs'.laurentExpansion (X.obj.left.germToFunctionField W₀ a) ∈
      regularExpansions hs' {ratPointImage x.hom}ᶜ :=
    (mem_regularExpansions hs').2 ⟨_, fun p hp =>
      germToFunctionField_mem_range (hW₀ ▸ hp : p ∈ (W₀ : Set X.obj.left)) a, rfl⟩
  let J' : Finset (Set.Ico (-n : ℤ) n) := Finset.univ.filter fun j => (j : ℤ) ∈ J
  have hJ' (j) : j ∈ J' ↔ (j : ℤ) ∈ J := by simp [J']
  refine ⟨n, J', I, fun i => ?_, fun w => ?_, fun l hl hl' => ?_, fun hu => ?_⟩
  · rw [hJ', ← hI i.1]
    exact ⟨fun h => .inr ⟨i.2.2, h⟩,
      fun h => h.elim (fun h => absurd h i.2.2.2.not_ge) fun h => h.2⟩
  · obtain ⟨a, ha⟩ := h w
    exact ⟨_, hmem a, (hI 0).symm ▸ ha⟩
  · exact h'' l ((hI 0) ▸ hl) fun a b => hl' _ (hmem a) _ (hmem b)
  · let e : {j // j ∉ J'} ≃ {i : ℤ // -(n : ℤ) ≤ i ∧ i ∉ J} :=
      { toFun j := ⟨j.1, j.1.2.1, fun h => j.2 ((hJ' _).2 h)⟩
        invFun i := ⟨⟨i, i.2.1, not_le.1 fun h => i.2.2 (hJ₁ _ h)⟩, fun h => i.2.2 ((hJ' _).1 h)⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    exact exists_gapCrystal hm hR hz hs' h₀ h₁ hU hW hx hs rfl hδ hs'.expansion_self
      (laurentExpansion_germToFunctionField hs' hx) hE hJ₂ le_rfl h h' hu e

end SatakeTheory.CoarseFunctor

end
