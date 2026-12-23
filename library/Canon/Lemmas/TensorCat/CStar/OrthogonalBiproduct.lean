/-
Orthogonal direct sums of two objects of a C*-category.
-/
import Canon.Lemmas.TensorCat.CStar.Polar

/-!
# C*-categories: the orthogonal sum of two objects

In a semisimple locally finite `ℂ`-linear category with a dagger that satisfies the two
positivity laws (`TensorCat.IsCStarCat`), any two objects `Y` and `Z` have an orthogonal sum: an
object `W` with isometries `u : Y ⟶ W` and `w : Z ⟶ W` whose ranges are orthogonal and add up
to the identity of `W` (`TensorCat.exists_isometries_binary`).

The inclusions `i`, `j` and projections `p`, `q` of any direct sum of `Y` and `Z` give the
self-adjoint isomorphism `k = p ≫ p† + q ≫ q†`, which is positive on the morphisms out of simple
objects; it is of the form `g ≫ g†` for an isomorphism `g`
(`TensorCat.exists_isIso_eq_comp_dagger_of_forall_simple`), and `i ≫ g` and `j ≫ g` are the
isometries.
-/

universe v u

open CategoryTheory CategoryTheory.Limits
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [IsLocallyFinite ℂ D]
  [IsSemisimple D] [DaggerCategory D] [IsCStarCat D]

omit [IsSemisimple D] in
/-- For a morphism `x` out of a simple object `S`, `x ≫ x†` is a non-negative multiple of the
identity of `S`. -/
theorem exists_nonneg_comp_dagger_self_eq_smul {S Y : D} [Simple S] (x : S ⟶ Y) :
    ∃ r : ℝ, 0 ≤ r ∧ x ≫ dagger x = (r : ℂ) • 𝟙 S := by
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp (daggerInner_self_nonneg x)
  refine ⟨(daggerInner x x).re, hre, ?_⟩
  rw [comp_dagger_eq_daggerInner_smul]
  congr 1
  exact Complex.ext rfl (by simpa using him.symm)

/-- Orthogonal sums of two objects exist: for objects `Y` and `Z` there are an object `W` and
isometries `u : Y ⟶ W` and `w : Z ⟶ W` with orthogonal ranges that add up to the identity of
`W`. -/
theorem exists_isometries_binary (Y Z : D) :
    ∃ (W : D) (u : Y ⟶ W) (w : Z ⟶ W), u ≫ dagger u = 𝟙 Y ∧ w ≫ dagger w = 𝟙 Z ∧
      u ≫ dagger w = 0 ∧ dagger u ≫ u + dagger w ≫ w = 𝟙 W := by
  have := IsLocallyFinite.hasFiniteBiproducts ℂ D
  have : HasBinaryBiproducts D := hasBinaryBiproducts_of_finite_biproducts D
  let i : Y ⟶ Y ⊞ Z := biprod.inl
  let j : Z ⟶ Y ⊞ Z := biprod.inr
  let p : Y ⊞ Z ⟶ Y := biprod.fst
  let q : Y ⊞ Z ⟶ Z := biprod.snd
  have hip : i ≫ p = 𝟙 Y := biprod.inl_fst
  have hjq : j ≫ q = 𝟙 Z := biprod.inr_snd
  have hiq : i ≫ q = 0 := biprod.inl_snd
  have hjp : j ≫ p = 0 := biprod.inr_fst
  have htot : p ≫ i + q ≫ j = 𝟙 (Y ⊞ Z) := biprod.total
  -- the daggers of these relations
  have hip' : dagger p ≫ dagger i = 𝟙 Y := by rw [← dagger_comp, hip, dagger_id]
  have hjq' : dagger q ≫ dagger j = 𝟙 Z := by rw [← dagger_comp, hjq, dagger_id]
  have hiq' : dagger q ≫ dagger i = 0 := by rw [← dagger_comp, hiq, map_zero]
  have hjp' : dagger p ≫ dagger j = 0 := by rw [← dagger_comp, hjp, map_zero]
  have htot' : dagger i ≫ dagger p + dagger j ≫ dagger q = 𝟙 (Y ⊞ Z) := by
    rw [← dagger_comp, ← dagger_comp, ← map_add, htot, dagger_id]
  let k : Y ⊞ Z ⟶ Y ⊞ Z := p ≫ dagger p + q ≫ dagger q
  let k' : Y ⊞ Z ⟶ Y ⊞ Z := dagger i ≫ i + dagger j ≫ j
  have hkk' : k ≫ k' = 𝟙 _ := by
    change (p ≫ dagger p + q ≫ dagger q) ≫ (dagger i ≫ i + dagger j ≫ j) = 𝟙 _
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
    rw [reassoc_of% hip', reassoc_of% hjp', reassoc_of% hiq', reassoc_of% hjq']
    simp only [zero_comp, comp_zero, add_zero, zero_add]
    exact htot
  have hk'k : k' ≫ k = 𝟙 _ := by
    change (dagger i ≫ i + dagger j ≫ j) ≫ (p ≫ dagger p + q ≫ dagger q) = 𝟙 _
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
    rw [reassoc_of% hip, reassoc_of% hjp, reassoc_of% hiq, reassoc_of% hjq]
    simp only [zero_comp, comp_zero, add_zero, zero_add]
    exact htot'
  have : IsIso k := ⟨⟨k', hkk', hk'k⟩⟩
  have hk : dagger k = k := by
    change dagger (p ≫ dagger p + q ≫ dagger q) = p ≫ dagger p + q ≫ dagger q
    rw [map_add, dagger_comp, dagger_comp, dagger_dagger, dagger_dagger]
  have hpos : ∀ (S : D) [Simple S] (x : S ⟶ Y ⊞ Z),
      ∃ r : ℝ, 0 ≤ r ∧ x ≫ k ≫ dagger x = (r : ℂ) • 𝟙 S := by
    intro S _ x
    obtain ⟨r₁, hr₁, h₁⟩ := exists_nonneg_comp_dagger_self_eq_smul (x ≫ p)
    obtain ⟨r₂, hr₂, h₂⟩ := exists_nonneg_comp_dagger_self_eq_smul (x ≫ q)
    refine ⟨r₁ + r₂, add_nonneg hr₁ hr₂, ?_⟩
    change x ≫ (p ≫ dagger p + q ≫ dagger q) ≫ dagger x = _
    rw [Complex.ofReal_add, add_smul, ← h₁, ← h₂, dagger_comp, dagger_comp]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
  obtain ⟨g, hg, hkg⟩ := exists_isIso_eq_comp_dagger_of_forall_simple k hk hpos
  have hik : i ≫ k = dagger p := by
    change i ≫ (p ≫ dagger p + q ≫ dagger q) = dagger p
    rw [Preadditive.comp_add, reassoc_of% hip, reassoc_of% hiq, zero_comp, add_zero]
  have hjk : j ≫ k = dagger q := by
    change j ≫ (p ≫ dagger p + q ≫ dagger q) = dagger q
    rw [Preadditive.comp_add, reassoc_of% hjp, reassoc_of% hjq, zero_comp, zero_add]
  refine ⟨Y ⊞ Z, i ≫ g, j ≫ g, ?_, ?_, ?_, ?_⟩
  · rw [dagger_comp, Category.assoc, ← Category.assoc g, ← hkg, reassoc_of% hik, hip']
  · rw [dagger_comp, Category.assoc, ← Category.assoc g, ← hkg, reassoc_of% hjk, hjq']
  · rw [dagger_comp, Category.assoc, ← Category.assoc g, ← hkg, reassoc_of% hik, hjp']
  · have h1 : dagger (i ≫ g) ≫ i ≫ g + dagger (j ≫ g) ≫ j ≫ g = dagger g ≫ k' ≫ g := by
      change _ = dagger g ≫ (dagger i ≫ i + dagger j ≫ j) ≫ g
      simp only [dagger_comp, Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
    have h2 : dagger g ≫ k' = inv g := by
      rw [← cancel_epi g, IsIso.hom_inv_id, ← Category.assoc, ← hkg, hkk']
    rw [h1, reassoc_of% h2, IsIso.inv_hom_id]

end TensorCat
