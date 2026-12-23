import Canon.Lemmas.TensorCat.Stability.Tower
import Canon.Lemmas.TensorCat.FusionTower.Assemble
import Canon.Lemmas.TensorCat.FusionTower.LevelAlg

/-!
# Stability of the tower of a fusion category, in frames

Let `A` be an object of a C*-fusion category `C` that has the unit object as a retract, with tower
`W_n` and limit category `TowerLimit A`, and let `N₀` be the algebra of endomorphisms of the unit
object of the limit category, the union of the algebras of endomorphisms of the `W_n`.

`TensorCat.exists_tower_stability` is the stability estimate for morphisms
`W_n ⊗ c ⟶ W_n ⊗ d` of a fixed level. This file restates it for matrices over `N₀` in two frames,
which is the form that the closure of `N₀` in its trace needs.

## Main results

* `TensorCat.TowerFrame.exists_stability`: for frames `F` of `c` and `G` of `d` there are a
  constant `K` and levels `m₀`, `n₀` such that, for `n ≥ n₀`, a matrix `ξ` over the level `n` of
  `N₀`, in the corner of the two sectors and intertwining them on the level `n`, is as close to
  the matrix of a morphism `c ⟶ d` of `C` as `K` times its distance to any matrix `ζ` over the
  level `n + m₀` with the same two properties on that level. Distances are squared two-norms for
  the trace of the limit category.
* `TensorCat.TowerLimit.exists_stability_unit`: an element of the centre of the level `n` of `N₀`
  is as close to a scalar as `K` times its distance to the centre of the level `n + m₀`.
* `TensorCat.TowerFrame.exists_stability_towerLevel`,
  `TensorCat.TowerLimit.exists_stability_unit_towerLevel`: the same two estimates for the level
  subalgebras `towerLevel A n` of `N₀`, with products and stars of `N₀`.
-/

universe v u

open CategoryTheory MonoidalCategory ComplexConjugate

namespace TensorCat

open DaggerCategory

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {A : C}

namespace TowerLimit

/-- The class of a difference of morphisms of level `n` is the difference of the classes. -/
theorem homMk_sub {c d : TowerLimit A} (n : ℕ) (f g : TowerHom A n c.obj d.obj) :
    homMk n (f - g) = homMk n f - homMk n g := by
  rw [eq_sub_iff_add_eq, ← homMk_add, sub_add_cancel]

end TowerLimit

section Trace

variable [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The squared two-norm of the class of a morphism `x` of level `n`, for the trace of the limit
category: the `n`-th power of the inverse of the Frobenius–Perron dimension of `A` times the
squared two-norm of `x` for the Frobenius–Perron trace. -/
theorem TowerLimit.re_tr_homMk_comp_dagger (hA : FPdim A ≠ 0) {c d : TowerLimit A} (n : ℕ)
    (x : TowerHom A n c.obj d.obj) :
    (TowerLimit.tr c (TowerLimit.homMk n x ≫ dagger (TowerLimit.homMk n x))).re =
      (FPdim A)⁻¹ ^ n * (fpTrace (towerObj A n ⊗ c.obj) (x ≫ dagger x)).re := by
  have h : ((FPdim A : ℂ)⁻¹) ^ n = (((FPdim A)⁻¹ ^ n : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [TowerLimit.dagger_homMk, TowerLimit.homMk_comp_homMk, TowerLimit.tr_homMk hA, h,
    Complex.re_ofReal_mul]

/-- The estimate of a fixed level, with the powers of the Frobenius–Perron dimension of `A` that
the trace of the limit category puts on the levels `n` and `n + m₀`. -/
theorem mul_le_mul_of_tower_stability {δ K a b : ℝ} (hδ : 0 < δ) (n m₀ : ℕ) (h : a ≤ K * b) :
    δ⁻¹ ^ n * a ≤ K * δ ^ m₀ * (δ⁻¹ ^ (n + m₀) * b) := by
  have h1 : K * δ ^ m₀ * (δ⁻¹ ^ (n + m₀) * b) = δ⁻¹ ^ n * (K * b) := by
    rw [pow_add, inv_pow, inv_pow]
    field_simp
  rw [h1]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg (inv_nonneg.2 hδ.le) n)

namespace TowerFrame

/-- A morphism of level `n` whose class is the morphism with matrix `ξ` in two frames commutes
with the endomorphisms of `W_n` when `ξ` intertwines the two sectors on the level `n`. -/
theorem whiskerRight_comp_eq_of_sector_mul_eq (r : Retract (𝟙_ C) A) {c d : C}
    (F : TowerFrame A c) (G : TowerFrame A d) (ξ : Matrix G.J F.J (towerAlg A)) {n : ℕ}
    (x : TowerHom A n c d) (hx : F.assemble G ξ = TowerLimit.homMk n x)
    (h : ∀ y : TowerHom A n (𝟙_ C) (𝟙_ C),
      G.sector (TowerLimit.homMk n y) * ξ = ξ * F.sector (TowerLimit.homMk n y))
    (y : towerObj A n ⟶ towerObj A n) : y ▷ c ≫ x = x ≫ y ▷ d := by
  have h1 := congrArg (F.assemble G)
    (h ((ρ_ (towerObj A n)).hom ≫ y ≫ (ρ_ (towerObj A n)).inv))
  rw [F.assemble_sector_mul, F.assemble_mul_sector, TowerLimit.unitWhisker_homMk,
    TowerLimit.unitWhisker_homMk, hx, TowerLimit.homMk_comp_homMk,
    TowerLimit.homMk_comp_homMk] at h1
  exact (TowerLimit.homMk_injective r n h1).symm

/-- The matrix of a morphism of `C` in two frames lies in the corner of the two sectors. -/
theorem sector_one_mul_intertwiner_mul_sector_one {c d : C} (F : TowerFrame A c)
    (G : TowerFrame A d) (g : c ⟶ d) :
    G.sector 1 * F.intertwiner G g * F.sector 1 = F.intertwiner G g := by
  rw [F.sector_one_mul_intertwiner G g, F.intertwiner_mul_sector G g 1,
    F.sector_one_mul_intertwiner G g]

/-- The squared two-norm of a matrix `ξ` in the corner of two sectors whose morphism is the
class of a morphism `x` of level `n`. -/
theorem sum_re_tr_eq_of_assemble_eq (hA : FPdim A ≠ 0) {c d : C} (F : TowerFrame A c)
    (G : TowerFrame A d) (ξ : Matrix G.J F.J (towerAlg A))
    (hξ : G.sector 1 * ξ * F.sector 1 = ξ) {n : ℕ} (x : TowerHom A n c d)
    (hx : F.assemble G ξ = TowerLimit.homMk n x) :
    ∑ j, ∑ k, (TowerLimit.tr (⟨𝟙_ C⟩ : TowerLimit A)
        ((ξ j k : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) ≫ dagger (ξ j k))).re =
      (FPdim A)⁻¹ ^ n * (fpTrace (towerObj A n ⊗ c) (x ≫ dagger x)).re := by
  have h := congrArg Complex.re (F.tr_assemble hA G ξ hξ)
  rw [hx, TowerLimit.re_tr_homMk_comp_dagger hA] at h
  rw [h]
  simp only [Complex.re_sum]

/-- **Stability in frames.** For frames `F` of `c` and `G` of `d` there are a constant `K` and
levels `m₀`, `n₀` such that, for every `n ≥ n₀`: if `ξ` is a matrix over the level `n` of `N₀`
in the corner of the two sectors that intertwines them on the level `n`, and `ζ` is a matrix over
the level `n + m₀` in the corner that intertwines them on the level `n + m₀`, then the squared
two-norm of `ξ - T_g` is at most `K` times that of `ξ - ζ`, for some morphism `g : c ⟶ d` of
`C` with matrix `T_g`. -/
theorem exists_stability (r : Retract (𝟙_ C) A) {c d : C} (F : TowerFrame A c)
    (G : TowerFrame A d) :
    ∃ (K : ℝ) (m₀ n₀ : ℕ), ∀ n ≥ n₀, ∀ ξ : Matrix G.J F.J (towerAlg A),
      (∀ j k, ∃ y : TowerHom A n (𝟙_ C) (𝟙_ C), ξ j k = TowerLimit.homMk n y) →
      G.sector 1 * ξ * F.sector 1 = ξ →
      (∀ y : TowerHom A n (𝟙_ C) (𝟙_ C),
        G.sector (TowerLimit.homMk n y) * ξ = ξ * F.sector (TowerLimit.homMk n y)) →
      ∀ ζ : Matrix G.J F.J (towerAlg A),
        (∀ j k, ∃ y : TowerHom A (n + m₀) (𝟙_ C) (𝟙_ C), ζ j k = TowerLimit.homMk (n + m₀) y) →
        G.sector 1 * ζ * F.sector 1 = ζ →
        (∀ y : TowerHom A (n + m₀) (𝟙_ C) (𝟙_ C),
          G.sector (TowerLimit.homMk (n + m₀) y) * ζ =
            ζ * F.sector (TowerLimit.homMk (n + m₀) y)) →
        ∃ g : c ⟶ d,
          ∑ j, ∑ k, (TowerLimit.tr (⟨𝟙_ C⟩ : TowerLimit A)
              (((ξ - F.intertwiner G g) j k : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) ≫
                dagger ((ξ - F.intertwiner G g) j k))).re ≤
            K * ∑ j, ∑ k, (TowerLimit.tr (⟨𝟙_ C⟩ : TowerLimit A)
              (((ξ - ζ) j k : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) ≫ dagger ((ξ - ζ) j k))).re := by
  have hδ : 0 < FPdim A := FPdim_pos_of_retract_unit r
  obtain ⟨K, m₀, -, hP⟩ := exists_tower_stability r c d
  obtain ⟨nF, hF⟩ := F.exists_level
  obtain ⟨nG, hG⟩ := G.exists_level
  refine ⟨K * FPdim A ^ m₀, m₀, max nF nG, fun n hn ξ hξl hξc hξi ζ hζl hζc hζi => ?_⟩
  have hnF : nF ≤ n := (le_max_left nF nG).trans hn
  have hnG : nG ≤ n := (le_max_right nF nG).trans hn
  obtain ⟨x, hx⟩ := F.exists_homMk_assemble G (hF n hnF) (hG n hnG) ξ hξl
  obtain ⟨z, hz⟩ := F.exists_homMk_assemble G (hF (n + m₀) (hnF.trans (Nat.le_add_right n m₀)))
    (hG (n + m₀) (hnG.trans (Nat.le_add_right n m₀))) ζ hζl
  obtain ⟨g, hg⟩ := hP n x (F.whiskerRight_comp_eq_of_sector_mul_eq r G ξ x hx hξi) z
    (F.whiskerRight_comp_eq_of_sector_mul_eq r G ζ z hz hζi)
  refine ⟨g, ?_⟩
  have hc1 : G.sector 1 * (ξ - F.intertwiner G g) * F.sector 1 = ξ - F.intertwiner G g := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hξc, F.sector_one_mul_intertwiner_mul_sector_one G g]
  have hc2 : G.sector 1 * (ξ - ζ) * F.sector 1 = ξ - ζ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hξc, hζc]
  have ha1 : F.assemble G (ξ - F.intertwiner G g) =
      TowerLimit.homMk n (x - towerObj A n ◁ g) := by
    rw [F.assemble_sub, F.assemble_intertwiner, hx, TowerLimit.ofHom_eq_homMk g n,
      TowerLimit.homMk_sub]
  have ha2 : F.assemble G (ξ - ζ) =
      TowerLimit.homMk (n + m₀) (towerAmpLE A c d (Nat.le_add_right n m₀) x - z) := by
    rw [F.assemble_sub, hx, hz, TowerLimit.homMk_sub]
    exact congrArg (· - _) (TowerLimit.homMk_towerAmpLE (c := ⟨c⟩) (d := ⟨d⟩) _ x).symm
  rw [F.sum_re_tr_eq_of_assemble_eq hδ.ne' G _ hc1 _ ha1,
    F.sum_re_tr_eq_of_assemble_eq hδ.ne' G _ hc2 _ ha2]
  exact mul_le_mul_of_tower_stability hδ n m₀ hg

end TowerFrame

/-- **Stability for the centres of the levels.** There are a constant `K` and a level `m₀` such
that an element of the centre of the level `n` of `N₀` is as close to a scalar, in squared
two-norm, as `K` times its distance to any element of the centre of the level `n + m₀`. -/
theorem TowerLimit.exists_stability_unit (r : Retract (𝟙_ C) A) :
    ∃ (K : ℝ) (m₀ : ℕ), ∀ (n : ℕ) (x : TowerHom A n (𝟙_ C) (𝟙_ C)),
      (∀ y : TowerHom A n (𝟙_ C) (𝟙_ C), y ≫ x = x ≫ y) →
      ∀ z : TowerHom A (n + m₀) (𝟙_ C) (𝟙_ C),
        (∀ y : TowerHom A (n + m₀) (𝟙_ C) (𝟙_ C), y ≫ z = z ≫ y) →
        ∃ s : ℂ,
          (TowerLimit.tr (⟨𝟙_ C⟩ : TowerLimit A)
            ((TowerLimit.homMk n x - s • 𝟙 _) ≫ dagger (TowerLimit.homMk n x - s • 𝟙 _))).re ≤
          K * (TowerLimit.tr (⟨𝟙_ C⟩ : TowerLimit A)
            ((TowerLimit.homMk n x - TowerLimit.homMk (n + m₀) z) ≫
              dagger (TowerLimit.homMk n x - TowerLimit.homMk (n + m₀) z))).re := by
  have hδ : 0 < FPdim A := FPdim_pos_of_retract_unit r
  obtain ⟨K, m₀, -, hP⟩ := exists_tower_stability r (𝟙_ C) (𝟙_ C)
  refine ⟨K * FPdim A ^ m₀, m₀, fun n x hx z hz => ?_⟩
  obtain ⟨g, hg⟩ := hP n x (fun y => hx (y ▷ 𝟙_ C)) z (fun y => hz (y ▷ 𝟙_ C))
  obtain ⟨s, hs⟩ := (IsFusion.unit_end (k := ℂ) (C := C)).2 g
  refine ⟨s, ?_⟩
  have hg' : towerObj A n ◁ g = s • 𝟙 (towerObj A n ⊗ 𝟙_ C) := by
    rw [← hs, Algebra.algebraMap_eq_smul_one, End.one_def, MonoidalLinear.whiskerLeft_smul,
      MonoidalCategory.whiskerLeft_id]
  have e1 : (TowerLimit.homMk n x - s • 𝟙 _ : (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) =
      TowerLimit.homMk n (x - towerObj A n ◁ g) := by
    rw [TowerLimit.homMk_sub, hg', TowerLimit.homMk_smul, TowerLimit.homMk_id]
  have e2 : (TowerLimit.homMk n x - TowerLimit.homMk (n + m₀) z :
        (⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨𝟙_ C⟩) =
      TowerLimit.homMk (n + m₀) (towerAmpLE A (𝟙_ C) (𝟙_ C) (Nat.le_add_right n m₀) x - z) := by
    rw [TowerLimit.homMk_sub]
    exact congrArg (· - _)
      (TowerLimit.homMk_towerAmpLE (c := ⟨𝟙_ C⟩) (d := ⟨𝟙_ C⟩) _ x).symm
  rw [e1, e2, TowerLimit.re_tr_homMk_comp_dagger hδ.ne', TowerLimit.re_tr_homMk_comp_dagger hδ.ne']
  exact mul_le_mul_of_tower_stability hδ n m₀ hg

/-! ### The same estimates for the level subalgebras

The two estimates in the words of the star-algebra `N₀` and its level subalgebras: membership in
`towerLevel A n`, products of `N₀`, and squared two-norms `tr (x⋆ x)`; in the algebra of
endomorphisms of an object, `x⋆ x` is `x ≫ x†`. -/

/-- **Stability in frames, for the level subalgebras.** The estimate of
`TensorCat.TowerFrame.exists_stability` for matrices with entries in the level subalgebras of
`N₀` that intertwine the two sectors on these subalgebras. -/
theorem TowerFrame.exists_stability_towerLevel (r : Retract (𝟙_ C) A) {c d : C}
    (F : TowerFrame A c) (G : TowerFrame A d) :
    ∃ (K : ℝ) (m₀ n₀ : ℕ), ∀ n ≥ n₀, ∀ ξ : Matrix G.J F.J (towerAlg A),
      (∀ j k, ξ j k ∈ towerLevel A n) → G.sector 1 * ξ * F.sector 1 = ξ →
      (∀ b ∈ towerLevel A n, G.sector b * ξ = ξ * F.sector b) →
      ∀ ζ : Matrix G.J F.J (towerAlg A),
        (∀ j k, ζ j k ∈ towerLevel A (n + m₀)) → G.sector 1 * ζ * F.sector 1 = ζ →
        (∀ b ∈ towerLevel A (n + m₀), G.sector b * ζ = ζ * F.sector b) →
        ∃ g : c ⟶ d,
          ∑ j, ∑ k, (TowerLimit.tr (⟨𝟙_ C⟩ : TowerLimit A)
              (star ((ξ - F.intertwiner G g) j k) * (ξ - F.intertwiner G g) j k)).re ≤
            K * ∑ j, ∑ k, (TowerLimit.tr (⟨𝟙_ C⟩ : TowerLimit A)
              (star ((ξ - ζ) j k) * (ξ - ζ) j k)).re := by
  obtain ⟨K, m₀, n₀, h⟩ := F.exists_stability r G
  refine ⟨K, m₀, n₀, fun n hn ξ hξl hξc hξi ζ hζl hζc hζi => ?_⟩
  obtain ⟨g, hg⟩ := h n hn ξ
    (fun j k => (mem_towerLevel_iff.1 (hξl j k)).imp fun _ hy => hy.symm) hξc
    (fun y => hξi _ (mem_towerLevel_iff.2 (TowerLimit.isOfLevel_homMk n y))) ζ
    (fun j k => (mem_towerLevel_iff.1 (hζl j k)).imp fun _ hy => hy.symm) hζc
    (fun y => hζi _ (mem_towerLevel_iff.2 (TowerLimit.isOfLevel_homMk (n + m₀) y)))
  exact ⟨g, hg⟩

/-- **Stability for the centres of the level subalgebras.** The estimate of
`TensorCat.TowerLimit.exists_stability_unit` for the centres of the level subalgebras of `N₀`. -/
theorem TowerLimit.exists_stability_unit_towerLevel (r : Retract (𝟙_ C) A) :
    ∃ (K : ℝ) (m₀ : ℕ), ∀ n, ∀ ξ ∈ towerLevel A n, (∀ b ∈ towerLevel A n, b * ξ = ξ * b) →
      ∀ ζ ∈ towerLevel A (n + m₀), (∀ b ∈ towerLevel A (n + m₀), b * ζ = ζ * b) →
      ∃ s : ℂ,
        (TowerLimit.tr (⟨𝟙_ C⟩ : TowerLimit A) (star (ξ - s • 1) * (ξ - s • 1))).re ≤
          K * (TowerLimit.tr (⟨𝟙_ C⟩ : TowerLimit A) (star (ξ - ζ) * (ξ - ζ))).re := by
  obtain ⟨K, m₀, h⟩ := TowerLimit.exists_stability_unit r
  refine ⟨K, m₀, fun n ξ hξ hξc ζ hζ hζc => ?_⟩
  have hcomm : ∀ (m : ℕ) (ξ' : towerAlg A) (w : TowerHom A m (𝟙_ C) (𝟙_ C)),
      TowerLimit.homMk m w = ξ' → (∀ b ∈ towerLevel A m, b * ξ' = ξ' * b) →
      ∀ y : TowerHom A m (𝟙_ C) (𝟙_ C), y ≫ w = w ≫ y := by
    rintro m _ w rfl hw y
    have h1 : TowerLimit.homMk (c := ⟨𝟙_ C⟩) (d := ⟨𝟙_ C⟩) m w ≫ TowerLimit.homMk m y =
        TowerLimit.homMk m y ≫ TowerLimit.homMk m w :=
      hw _ (mem_towerLevel_iff.2 (TowerLimit.isOfLevel_homMk m y))
    rw [TowerLimit.homMk_comp_homMk, TowerLimit.homMk_comp_homMk] at h1
    exact (TowerLimit.homMk_injective r m h1).symm
  obtain ⟨x, hx⟩ := mem_towerLevel_iff.1 hξ
  obtain ⟨z, hz⟩ := mem_towerLevel_iff.1 hζ
  obtain ⟨s, hs⟩ := h n x (hcomm n ξ x hx hξc) z (hcomm (n + m₀) ζ z hz hζc)
  subst hx hz
  exact ⟨s, hs⟩

end Trace

end TensorCat
