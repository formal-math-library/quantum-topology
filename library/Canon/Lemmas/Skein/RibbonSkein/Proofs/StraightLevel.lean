/-
Ribbon graphs made straight near a level of an oriented cube.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.BendMaps
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Straighten
import Canon.Lemmas.RibbonGraph.StackLaws
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.GermMotion
import Canon.Lemmas.Skein.RibbonSkein.Proofs.ChartCube
import Canon.Lemmas.Skein.RibbonSkein.Proofs.GraphCubeChart
import Canon.Lemmas.Skein.RibbonSkein.Proofs.LowerTop

/-!
# Straight levels of an oriented cube

Let a ribbon graph meet an oriented cube close to its axis, and let its coupons miss a slab of the
cube.  Near some level of the slab the graph is the column over a boundary, after a change of
coordinates of the cube in the slab: most levels are crossed transversally, by finitely many
ribbons, and these are turned upright with flat framings.

## Main results

* `RibbonSkein.exists_straightData`: the change of coordinates for data in space.
* `RibbonSkein.exists_straightLevel`: the change of coordinates for ribbon graphs in a manifold.
-/

open CategoryTheory MonoidalCategory Set Filter Function RibbonGraphB RibbonGraphB.Exists
open LatticeConjectures.Skein
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace RibbonSkein

/-! ### Straight data as a column -/

section Column

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Data which are vertical lines in a set `V`, read through the map `χ`, are the part of a column
there. -/
theorem exists_column_of_lines {S : Shape C} {n : ℕ} {r : Fin n → Fin S.graph.ribbons}
    {u : Fin n → Bool} {P : Fin n → ℝ × ℝ} (hP : Function.Injective P) (hPo : ∀ i, P i ∈ openSquare)
    {V : Set (ℝ × ℝ × ℝ)} {χ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hline : ∀ y ∈ V, ∀ r', ∀ s ∈ Icc (0 : ℝ) 1, S.strand r' s = χ y →
      ∃ i, r' = r i ∧ (y.1, y.2.1) = P i ∧ ∃ c > (0 : ℝ), ∃ b > (0 : ℝ), ∃ d : ℝ,
        deriv (S.strand r') s = fderiv ℝ χ y (0, 0, c * outward (u i)) ∧
        S.framing r' s = fderiv ℝ χ y (0, b, d))
    (hon : ∀ y ∈ V, ∀ i, (y.1, y.2.1) = P i → ∃ r', ∃ s ∈ Icc (0 : ℝ) 1, S.strand r' s = χ y) :
    ∃ A : Boundary C, {z | z ∈ (shapeFigure S).1 ∧ z.1 ∈ χ '' V} =
      (Figure.map χ (({z ∈ A.column | z.1 ∈ V}, ∅) : Figure C)).1 := by
  have hout (x y : Bool) : outward (x == y) = outward x * outward y := by
    cases x <;> cases y <;> simp [outward]
  have hsq (x : Bool) : outward x * outward x = 1 := by cases x <;> simp [outward]
  refine ⟨⟨range fun i => (P i, (0, 1), S.colouring.ribbon (r i), S.graph.dir (r i) == u i),
    finite_range _, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hPo i
  · rintro _ ⟨i, rfl⟩
    simp
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [hP h]
  ext z
  constructor
  · rintro ⟨⟨r', s, hs, α, hα, β, hβ, γ, rfl⟩, y, hy, hys⟩
    obtain ⟨i, rfl, hi, c, hc, b, hb, d, h1, h2⟩ := hline y hy r' s hs hys.symm
    refine ⟨(y, (0, 0, α * c * outward (S.graph.dir (r i) == u i)),
      (0, β * b, β * d + γ * (c * outward (u i))), S.colouring.ribbon (r i)),
      ⟨⟨_, ⟨i, rfl⟩, α * c, mul_pos hα hc, β * b, mul_pos hβ hb, congrArg Prod.fst hi,
        congrArg Prod.snd hi, rfl, rfl, rfl, by simp, by simp, rfl⟩, hy⟩, ?_⟩
    refine Prod.ext hys (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show fderiv ℝ χ y _ = (α * outward (S.graph.dir (r i))) • deriv (S.strand (r i)) s
      rw [h1, ← map_smul, hout]
      congr 1
      simp only [Prod.smul_mk, smul_eq_mul, mul_zero]
      ring_nf
    · show fderiv ℝ χ y _ = β • S.framing (r i) s + γ • deriv (S.strand (r i)) s
      rw [h1, h2, ← map_smul, ← map_smul, ← map_add]
      congr 1
      simp
  · rintro ⟨⟨y, v, w, col⟩,
      ⟨⟨_, ⟨i, rfl⟩, x, hx, x', hx', e1, e2, e3, e4, e5, e6, e7, e8⟩, hy⟩, rfl⟩
    dsimp only at e1 e2 e3 e4 e5 e6 e7 e8 hy
    obtain ⟨r', s, hs, hys⟩ := hon y hy i (Prod.ext e1 e2)
    obtain ⟨j, rfl, hj, c, hc, b, hb, d, h1, h2⟩ := hline y hy r' s hs hys
    obtain rfl : j = i := hP (hj.symm.trans (Prod.ext e1 e2))
    refine ⟨⟨r j, s, hs, x / c, div_pos hx hc, x' / b, div_pos hx' hb,
      (w.2.2 - x' / b * d) * outward (u j) / c, ?_⟩, y, hy, rfl⟩
    refine Prod.ext hys.symm (Prod.ext ?_ (Prod.ext ?_ e8))
    · show fderiv ℝ χ y v = (x / c * outward (S.graph.dir (r j))) • deriv (S.strand (r j)) s
      rw [h1, ← map_smul]
      congr 1
      refine Prod.ext (by simpa using e3) (Prod.ext (by simpa using e4) ?_)
      rw [e5, hout]
      simp only [Prod.smul_mk, smul_eq_mul]
      field_simp
    · show fderiv ℝ χ y w = (x' / b) • S.framing (r j) s +
        ((w.2.2 - x' / b * d) * outward (u j) / c) • deriv (S.strand (r j)) s
      rw [h1, h2, ← map_smul, ← map_smul, ← map_add]
      congr 1
      refine Prod.ext (by simpa using e6) (Prod.ext ?_ ?_)
      · rw [e7]
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        field_simp
        simp
      · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        have := hsq (u j)
        field_simp
        linear_combination (-(w.2.2 * b) + x' * d) * this

end Column

/-! ### The box of a slab -/

/-- The box of the slab of heights `a` to `a + d`: the chart of an edge, with the length first, as
a slab of the cube. -/
def levelBox (a d : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((1 + q.2.1) / 2, (1 + q.2.2) / 2, a + d * q.1)

/-- The inverse of the box of a slab. -/
def levelInv (a d : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((x.2.2 - a) / d, 2 * x.1 - 1, 2 * x.2.1 - 1)

/-- The box of a slab after its inverse. -/
theorem levelBox_levelInv {a d : ℝ} (hd : d ≠ 0) (x : ℝ × ℝ × ℝ) :
    levelBox a d (levelInv a d x) = x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [levelBox, levelInv] <;> field_simp <;> ring

/-- The inverse of the box of a slab after the box. -/
theorem levelInv_levelBox {a d : ℝ} (hd : d ≠ 0) (q : ℝ × ℝ × ℝ) :
    levelInv a d (levelBox a d q) = q := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [levelBox, levelInv] <;> field_simp <;> ring

/-- The differential of the box of a slab. -/
theorem fderiv_levelBox (a d : ℝ) (q v : ℝ × ℝ × ℝ) :
    fderiv ℝ (levelBox a d) q v = (v.2.1 / 2, v.2.2 / 2, d * v.1) := by
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    ((2⁻¹ : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (((2⁻¹ : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod (d • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))
  have h : levelBox a d = fun q => L q + (1 / 2, 1 / 2, a) := funext fun q => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [levelBox, L] <;> ring
  rw [h, fderiv_add_const, L.fderiv]
  simp [L, div_eq_inv_mul]

/-- The differential of the inverse of the box of a slab. -/
theorem fderiv_levelInv (a d : ℝ) (q v : ℝ × ℝ × ℝ) :
    fderiv ℝ (levelInv a d) q v = (v.2.2 / d, 2 * v.1, 2 * v.2.1) := by
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    (d⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  have h : levelInv a d = fun q => L q + (-(a / d), -1, -1) := funext fun q => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [levelInv, L] <;> ring
  rw [h, fderiv_add_const, L.fderiv]
  simp [L, div_eq_inv_mul]

/-- The box of a slab is a positive map. -/
theorem isPositiveMap_levelBox {a d : ℝ} (hd : 0 < d) : IsPositiveMap (levelBox a d) univ where
  contDiffOn := ContDiff.contDiffOn (by unfold levelBox; fun_prop)
  injOn := (LeftInverse.injective (levelInv_levelBox hd.ne')).injOn
  det_pos q _ := by
    simp only [fderiv_levelBox]
    simp [det3]
    positivity

/-- The inverse of the box of a slab is a positive map. -/
theorem isPositiveMap_levelInv {a d : ℝ} (hd : 0 < d) : IsPositiveMap (levelInv a d) univ where
  contDiffOn := ContDiff.contDiffOn (by unfold levelInv; fun_prop)
  injOn := (LeftInverse.injective (levelBox_levelInv hd.ne')).injOn
  det_pos q _ := by
    simp only [fderiv_levelInv]
    simp [det3]
    positivity

/-- A stage of a supported family is a positive map. -/
theorem isPositiveMap_of_isSupportedFamily {O : Set (ℝ × ℝ × ℝ)}
    {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΘ : Manifold.IsSupportedFamily O Θ) (t : ℝ) :
    IsPositiveMap (Θ t) univ where
  contDiffOn := (hΘ.contDiff t).contDiffOn
  injOn := (hΘ.bijective t).injective.injOn
  det_pos q _ := clm_det_eq_det3 (fderiv ℝ (Θ t) q) ▸ hΘ.det_fderiv_pos t q

/-! ### Straight data in a slab -/

section Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Straight data.**  Loose data in a slab of a cube, without squares there and close to its
axis, are a column over a boundary near a level, after a change of coordinates of the cube. -/
theorem exists_straightData {S : Shape C} (hS : S.IsLoose) {χ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hχ : IsPositiveMap χ univ) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hside : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, x.2.2 ∈ Icc a b → χ x ∈ shapePoints S →
      |x.1 - 1 / 2| < 1 / 8 ∧ |x.2.1 - 1 / 2| < 1 / 8)
    (hsq : ∀ c, ∀ q ∈ unitSquare, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, x.2.2 ∈ Icc a b →
      S.plaque c q ≠ χ x) :
    ∃ (R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (A : Boundary C) (t η : ℝ), IsPositiveMap R univ ∧
      Surjective R ∧ (∀ x ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo a b, R x = x) ∧
      0 < η ∧ a < t - η ∧ t + η < b ∧
      {z | z ∈ (shapeFigure S).1 ∧
          z.1 ∈ (χ ∘ R) '' {x ∈ Icc 0 1 | x.2.2 ∈ Icc (t - η) (t + η)}} =
        (Figure.map (χ ∘ R) (({z ∈ A.column |
          z.1 ∈ {x ∈ Icc (0 : ℝ × ℝ × ℝ) 1 | x.2.2 ∈ Icc (t - η) (t + η)}}, ∅) :
            Figure C)).1 := by
  have hd : 0 < b - a := sub_pos.2 hab
  set B := levelBox a (b - a) with hB
  set B' := levelInv a (b - a) with hB'
  have hBB' : ∀ x, B (B' x) = x := levelBox_levelInv hd.ne'
  have hB'B : ∀ q, B' (B q) = q := levelInv_levelBox hd.ne'
  -- the slab as the chart of an edge
  have hbox : ∀ q ∈ bandDom, B q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ∧ (B q).2.2 ∈ Icc a b := by
    rintro ⟨q1, q2, q3⟩ ⟨h1, h2, h3⟩
    simp only [mem_Ioo] at h1 h2 h3
    have h4 : (b - a) * q1 < b - a := by nlinarith [h1.2]
    have h5 : 0 < (b - a) * q1 := mul_pos hd h1.1
    exact ⟨⟨⟨(by linarith : 0 ≤ (1 + q2) / 2), (by linarith : 0 ≤ (1 + q3) / 2),
      (by linarith : 0 ≤ a + (b - a) * q1)⟩, (by linarith : (1 + q2) / 2 ≤ 1),
      (by linarith : (1 + q3) / 2 ≤ 1), (by linarith : a + (b - a) * q1 ≤ 1)⟩,
      (by linarith : a ≤ a + (b - a) * q1), (by linarith : a + (b - a) * q1 ≤ b)⟩
  have hΦ : IsPositiveMap (χ ∘ B) univ := hχ.comp_univ (isPositiveMap_levelBox hd)
  have hcross : ∀ q ∈ bandDom, (χ ∘ B) q ∈ shapePoints S → q.2 ∈ crossSection := by
    intro q hq hqS
    obtain ⟨h1, h2⟩ := hside _ (hbox q hq).1 (hbox q hq).2 hqS
    simp only [hB, levelBox, abs_lt] at h1 h2
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hΦb : IsPositiveMap (χ ∘ B) bandDom := ⟨hΦ.contDiffOn.mono (subset_univ _),
    hΦ.injOn.mono (subset_univ _), fun q _ => hΦ.det_pos q trivial⟩
  obtain ⟨t₀, hlev⟩ := exists_regularLevel hΦb hS (t₀ := 1 / 2) (by norm_num) (by
    rintro c x hx ⟨q, ⟨hq0, hq⟩, e⟩
    have hqd : q ∈ bandDom := Icc_prod_closedSection_subset (a := 1 / 4) (b := 3 / 4)
      (by norm_num) (by norm_num) ⟨by rw [show q.1 = 1 / 2 from hq0]; norm_num, hq⟩
    exact hsq c x hx _ (hbox q hqd).1 (hbox q hqd).2 e.symm)
  obtain ⟨n, r, u, g, m, δ, hδ, hδI, hgi, hdat, hnosq, -, hstrand⟩ := exists_crossings hΦb hS
    (fun q hq _ => hcross q hq) hlev
  choose hgm hm0 hgc hmc hgS using hdat
  obtain ⟨η, Θ, hη, hIδ, hΘ, hfst, huniq, hmid⟩ := exists_slide hδ hgi hgm hm0 hgc hmc hgi hgm
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  set O : Set (ℝ × ℝ × ℝ) := Ioo (t₀ - 3 * η) (t₀ + 3 * η) ×ˢ crossSection with hOdef
  have hI01 : ∀ t ∈ Ioo (t₀ - 3 * η) (t₀ + 3 * η), t ∈ Ioo (1 / 4 : ℝ) (3 / 4) := fun t ht =>
    hδI (Ioo_subset_Icc_self (hIδ ht))
  have hOd : O ⊆ bandDom := fun q hq => Icc_prod_closedSection_subset (a := 1 / 4) (b := 3 / 4)
      (by norm_num) (by norm_num)
    ⟨Ioo_subset_Icc_self (hI01 _ hq.1), crossSection_subset_closedSection hq.2⟩
  have hJ : Icc (t₀ - η / 2) (t₀ + η / 2) ⊆ Ioo (t₀ - 3 * η) (t₀ + 3 * η) :=
    Icc_subset_Ioo (by linarith) (by linarith)
  -- the heights of the level
  set V : Set (ℝ × ℝ × ℝ) := {x ∈ Icc 0 1 | x.2.2 ∈ Icc (a + (b - a) * t₀ - (b - a) * (η / 2))
    (a + (b - a) * t₀ + (b - a) * (η / 2))} with hV
  have hVI : ∀ y ∈ V, (B' y).1 ∈ Icc (t₀ - η / 2) (t₀ + η / 2) := fun y hy => by
    obtain ⟨-, h1, h2⟩ := hy
    exact ⟨(le_div_iff₀ hd).2 (by linarith), (div_le_iff₀ hd).2 (by linarith)⟩
  have hS0 := hI01 _ (hJ (left_mem_Icc.2 (by linarith : t₀ - η / 2 ≤ t₀ + η / 2)))
  have hS1 := hI01 _ (hJ (right_mem_Icc.2 (by linarith : t₀ - η / 2 ≤ t₀ + η / 2)))
  suffices h : ∃ A : Boundary C, {z | z ∈ (shapeFigure S).1 ∧
      z.1 ∈ (χ ∘ (B ∘ Θ' 1 ∘ B')) '' V} =
      (Figure.map (χ ∘ (B ∘ Θ' 1 ∘ B')) (({z ∈ A.column | z.1 ∈ V}, ∅) : Figure C)).1 by
    obtain ⟨A, hA⟩ := h
    refine ⟨B ∘ Θ' 1 ∘ B', A, a + (b - a) * t₀, (b - a) * (η / 2),
      (isPositiveMap_levelBox hd).comp_univ ((isPositiveMap_of_isSupportedFamily hΘ' 1).comp_univ
        (isPositiveMap_levelInv hd)),
      (LeftInverse.surjective hBB').comp ((hΘ'.bijective 1).surjective.comp
        (LeftInverse.surjective hB'B)), fun x hx => ?_, by positivity, ?_, ?_, hA⟩
    · have hxO : B' x ∉ O := fun h => hx (by
        obtain ⟨h1, h2, h3⟩ := hOd h
        rw [← hBB' x]
        have h4 : (b - a) * (B' x).1 < b - a := by nlinarith [h1.2]
        have h5 : 0 < (b - a) * (B' x).1 := mul_pos hd h1.1
        exact ⟨⟨(by linarith [h2.1] : 0 < (1 + (B' x).2.1) / 2),
          (by linarith [h2.2] : (1 + (B' x).2.1) / 2 < 1)⟩,
          ⟨(by linarith [h3.1] : 0 < (1 + (B' x).2.2) / 2),
          (by linarith [h3.2] : (1 + (B' x).2.2) / 2 < 1)⟩,
          (by linarith : a < a + (b - a) * (B' x).1), (by linarith : a + (b - a) * (B' x).1 < b)⟩)
      show B (Θ' 1 (B' x)) = x
      rw [hΘ'.eq_of_notMem 1 hxO, hBB']
    · nlinarith [hS0.1]
    · nlinarith [hS1.2]
  -- points of the data at the level, in the coordinates of the edge
  have hmem : ∀ y ∈ V, (χ ∘ B) (Θ' 1 (B' y)) ∈ shapePoints S → Θ' 1 (B' y) ∈ O := by
    intro y hy hyS
    by_cases hp : B' y ∈ O
    · exact hΘ'.mapsTo 1 hp
    rw [hΘ'.eq_of_notMem 1 hp, comp_apply, hBB'] at hyS
    obtain ⟨h1, h2⟩ := hside y hy.1 ⟨by nlinarith [hy.2.1, hS0.1], by nlinarith [hy.2.2, hS1.2]⟩ hyS
    rw [abs_lt] at h1 h2
    exact absurd ⟨hJ (hVI y hy), ⟨(by linarith : -(3 / 4) < 2 * y.1 - 1),
      (by linarith : 2 * y.1 - 1 < 3 / 4)⟩, (by linarith : -(1 / 4) < 2 * y.2.1 - 1),
      (by linarith : 2 * y.2.1 - 1 < 1 / 4)⟩ hp
  refine exists_column_of_lines (r := r) (u := u)
    (P := fun i => ((1 + (g i t₀).1) / 2, (1 + (g i t₀).2) / 2)) (fun i j h => hgi ?_)
    (fun i => ?_) (fun y hy r' s hs he => ?_) fun y hy i hi => ?_
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (by linarith) (by linarith)
  · obtain ⟨h1, h2⟩ := hgm i
    exact ⟨⟨(by linarith [h1.1] : 0 < (1 + (g i t₀).1) / 2),
      (by linarith [h1.2] : (1 + (g i t₀).1) / 2 < 1)⟩,
      (by linarith [h2.1] : 0 < (1 + (g i t₀).2) / 2),
      (by linarith [h2.2] : (1 + (g i t₀).2) / 2 < 1)⟩
  · have he' : S.strand r' s = (χ ∘ B) (Θ' 1 (B' y)) := he
    have hq := hmem y hy (he' ▸ strand_mem_shapePoints r' hs)
    obtain ⟨i, rfl, hi, c, d, hc, h1, h2⟩ := hstrand r' s hs _ (hOd hq) (hIδ hq.1) he'
    set q := Θ' 1 (B' y) with hqdef
    have hΘq : Θ 1 q = B' y := (hinv 1 _).2
    have hqe : q = (q.1, g i q.1) := Prod.ext rfl hi
    have hq1 : (B' y).1 = q.1 := by
      rw [← hΘq, hqe, hfst i q.1 hq.1]
    obtain ⟨-, hval, htan, b', hb', hnorm⟩ := hmid i q.1 (hq1 ▸ hVI y hy)
    rw [← hqe] at hval htan hnorm
    have hBy : B' y = (q.1, g i t₀) := hΘq.symm.trans hval
    -- the differentials
    have hback : ∀ v, fderiv ℝ (Θ' 1) (B' y) (fderiv ℝ (Θ 1) q v) = v := fun v => by
      have h := fderiv_comp q (hΘq ▸ (hΘ'.contDiff 1).differentiable (by simp) (B' y) :
        DifferentiableAt ℝ (Θ' 1) (Θ 1 q)) ((hΘ.contDiff 1).differentiable (by simp) q)
      rw [show Θ' 1 ∘ Θ 1 = id from funext fun x => (hinv 1 x).1, fderiv_id, hΘq] at h
      exact (congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => L v) h).symm
    have hchain : ∀ w, fderiv ℝ (χ ∘ (B ∘ Θ' 1 ∘ B')) y w =
        fderiv ℝ (χ ∘ B) q (fderiv ℝ (Θ' 1) (B' y) (fderiv ℝ B' y w)) := fun w => by
      have d1 : Differentiable ℝ (χ ∘ B) :=
        (contDiffOn_univ.1 hΦ.contDiffOn).differentiable (by simp)
      have d2 : Differentiable ℝ (Θ' 1) := (hΘ'.contDiff 1).differentiable (by simp)
      have d3 : Differentiable ℝ B' :=
        (contDiffOn_univ.1 (isPositiveMap_levelInv hd).contDiffOn).differentiable (by simp)
      show fderiv ℝ ((χ ∘ B) ∘ (Θ' 1 ∘ B')) y w = _
      rw [fderiv_comp y (d1 _) ((d2 _).comp y (d3 y)), fderiv_comp y (d2 _) (d3 y)]
      rfl
    refine ⟨i, rfl, Prod.ext ?_ ?_, (b - a) * c, mul_pos hd hc, b' / 2, half_pos hb',
      (b - a) * d, ?_, ?_⟩
    · have h : 2 * y.1 - 1 = (g i t₀).1 := congrArg (fun x => x.2.1) hBy
      show y.1 = (1 + (g i t₀).1) / 2
      linarith
    · have h : 2 * y.2.1 - 1 = (g i t₀).2 := congrArg (fun x => x.2.2) hBy
      show y.2.1 = (1 + (g i t₀).2) / 2
      linarith
    · rw [h1, hchain, hB', fderiv_levelInv, ← hB']
      have : (((b - a) * c * outward (u i) / (b - a), 2 * 0, 2 * 0) : ℝ × ℝ × ℝ) =
          (c * outward (u i)) • fderiv ℝ (Θ 1) q (1, deriv (g i) q.1) := by
        rw [htan]
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
        field_simp
      rw [this, ← map_smul, hback]
    · rw [h2, hchain, hB', fderiv_levelInv, ← hB']
      have : (((b - a) * d / (b - a), 2 * 0, 2 * (b' / 2)) : ℝ × ℝ × ℝ) =
          fderiv ℝ (Θ 1) q (d • (1, deriv (g i) q.1) + (0, m i q.1)) := by
        rw [map_add, map_smul, htan, hnorm]
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
        · field_simp
        · ring
      rw [this, hback]
  · have h1 := hVI y hy
    obtain ⟨hO, hval, -⟩ := hmid i (B' y).1 h1
    have hBy : B' y = ((B' y).1, g i t₀) := by
      obtain ⟨h1, h2⟩ := Prod.mk.inj hi
      exact Prod.ext rfl (Prod.ext (by show 2 * y.1 - 1 = _; linarith)
        (by show 2 * y.2.1 - 1 = _; linarith))
    have hq : Θ' 1 (B' y) = ((B' y).1, g i (B' y).1) := by
      have h := (hinv 1 ((B' y).1, g i (B' y).1)).1
      rwa [hval, ← hBy] at h
    have hS := hgS i (B' y).1 (hIδ (hJ h1))
    rw [← hq] at hS hO
    rcases hS with h | h
    · simp only [mem_iUnion, mem_image] at h
      exact h
    · simp only [mem_iUnion, mem_image] at h
      obtain ⟨c, x, hx, h⟩ := h
      exact absurd h (hnosq c x hx _ (hOd hO) (hIδ hO.1))

end Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- **A straight level.**  Let the ribbon graph `T` meet an oriented cube close to its axis, and
let no coupon of `T` meet the slab of heights `a` to `b`.  After a change of coordinates of the
cube in this slab, `T` is near some level of the slab the column over a boundary. -/
theorem exists_straightLevel {β : ℝ × ℝ × ℝ → M} (hβ : IsOrientedCube o β) {T : InManifold C o}
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hside : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, β x ∈ T.support →
      |x.1 - 1 / 2| < 1 / 8 ∧ |x.2.1 - 1 / 2| < 1 / 8)
    (hsq : ∀ w ∈ T.figure.2, ∀ q, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, x.2.2 ∈ Icc a b → w.1 q ≠ β x) :
    ∃ (R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (A : Boundary C) (t η : ℝ), IsPositiveMap R univ ∧
      Surjective R ∧ (∀ x ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo a b, R x = x) ∧
      0 < η ∧ a < t - η ∧ t + η < b ∧
      ManifoldFigure.part T.figure
        ((β ∘ R) '' {x ∈ Icc 0 1 | x.2.2 ∈ Icc (t - η) (t + η)}) =
        Figure.image I (β ∘ R)
          ({z ∈ A.column | z.1 ∈ Icc 0 1 ∧ z.1.2.2 ∈ Icc (t - η) (t + η)}, ∅) := by
  have hd : 0 < b - a := sub_pos.2 hab
  -- the slab as a cube
  let σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := levelBox a (b - a) ∘ levelInv 0 1
  let σ' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := levelBox 0 1 ∘ levelInv a (b - a)
  have hσσ' : ∀ x, σ (σ' x) = x := fun x => by
    simp only [σ, σ', comp_apply, levelInv_levelBox one_ne_zero, levelBox_levelInv hd.ne']
  have hσ : IsPositiveMap σ univ :=
    (isPositiveMap_levelBox hd).comp_univ (isPositiveMap_levelInv one_pos)
  have hσ' : IsPositiveMap σ' univ :=
    (isPositiveMap_levelBox one_pos).comp_univ (isPositiveMap_levelInv hd)
  have hσc : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, σ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ∧ (σ x).2.2 ∈ Icc a b := by
    rintro x ⟨⟨h1, h2, h3⟩, h1', h2', h3'⟩
    have e : σ x = (x.1, x.2.1, a + (b - a) * x.2.2) := by simp [σ, levelBox, levelInv]
    have h4 : 0 ≤ (b - a) * x.2.2 := mul_nonneg hd.le h3
    have h5 : (b - a) * x.2.2 ≤ b - a := mul_le_of_le_one_right hd.le h3'
    rw [e]
    exact ⟨⟨⟨h1, h2, (by linarith : 0 ≤ a + (b - a) * x.2.2)⟩, h1', h2',
      (by linarith : a + (b - a) * x.2.2 ≤ 1)⟩, (by linarith : a ≤ a + (b - a) * x.2.2),
      (by linarith : a + (b - a) * x.2.2 ≤ b)⟩
  have hσ'c : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, x.2.2 ∈ Icc a b → σ' x ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
    rintro x ⟨⟨h1, h2, h3⟩, h1', h2', h3'⟩ h
    have e : σ' x = (x.1, x.2.1, (x.2.2 - a) / (b - a)) := by simp [σ', levelBox, levelInv]
    rw [e]
    exact ⟨⟨h1, h2, div_nonneg (sub_nonneg.2 h.1) hd.le⟩, h1', h2',
      (div_le_one hd).2 (sub_le_sub_right h.2 a)⟩
  have hβσ := hβ.comp_isPositiveMap hσ fun x hx => (hσc x hx).1
  obtain ⟨ψ, N, hψ, hN⟩ := exists_isSpaceChart_cube T hβσ fun w hw => Or.inr (disjoint_left.2 (by
    rintro _ ⟨q, rfl⟩ ⟨x, hx, e⟩
    exact hsq w hw q _ (hσc x hx).1 (hσc x hx).2 e.symm))
  obtain ⟨S, hS, hSN, hT⟩ := exists_shape_of_support_subset hψ (subset_union_left.trans hN)
  obtain ⟨τ, hτ, hτi, hτd, hτN, hτβ⟩ := exists_chartCube hψ hβσ (subset_union_right.trans hN)
  have hχ : IsPositiveMap (τ ∘ σ') univ :=
    IsPositiveMap.comp_univ ⟨hτ.contDiffOn, hτi.injOn, fun x _ => hτd x⟩ hσ'
  have hev : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, x.2.2 ∈ Icc a b → ψ ∘ (τ ∘ σ') =ᶠ[𝓝 x] β := by
    intro x hx hxab
    have hc : ContinuousAt σ' x := (contDiffOn_univ.1 hσ'.contDiffOn).continuous.continuousAt
    filter_upwards [hc.eventually (eventually_nhdsSet_iff_forall.1 hτβ _ (hσ'c x hx hxab))]
      with y hy
    exact hy.trans (congrArg β (hσσ' y))
  have hev' : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, x.2.2 ∈ Icc a b → ψ (τ (σ' x)) = β x :=
    fun x hx hxab => (hev x hx hxab).self_of_nhds
  obtain ⟨R, A, t, η, hR, hRs, hRid, hη, h1, h2, hA⟩ := exists_straightData hS hχ ha hab hb
    (fun x hx hxab hxS => hside x hx (by
      rw [support_of_figure_eq hT, ← hev' x hx hxab]
      exact mem_image_of_mem ψ hxS))
    fun c q hq x hx hxab e => hsq (ψ ∘ unitSquare.domRestrict (S.plaque c), _) (by
      rw [hT]
      exact ⟨_, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩) ⟨q, hq⟩ x hx hxab
        ((congrArg ψ e).trans (hev' x hx hxab))
  refine ⟨R, A, t, η, hR, hRs, hRid, hη, h1, h2, ?_⟩
  set V : Set (ℝ × ℝ × ℝ) := {x ∈ Icc 0 1 | x.2.2 ∈ Icc (t - η) (t + η)} with hV
  have hRV : ∀ y ∈ V, R y ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ∧ (R y).2.2 ∈ Icc a b := by
    intro y hy
    by_cases hyO : y ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo a b
    · obtain ⟨h3, h4, h5⟩ : R y ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo a b := by
        by_contra h
        exact h ((hR.injOn trivial trivial (hRid _ h)).symm ▸ hyO)
      exact ⟨⟨⟨h3.1.le, h4.1.le, (ha.trans h5.1).le⟩, h3.2.le, h4.2.le, (h5.2.trans hb).le⟩,
        Ioo_subset_Icc_self h5⟩
    · rw [hRid y hyO]
      exact ⟨hy.1, h1.le.trans hy.2.1, hy.2.2.trans h2.le⟩
  have hRc : ContDiff ℝ ∞ R := contDiffOn_univ.1 hR.contDiffOn
  have hχc : ContDiff ℝ ∞ (τ ∘ σ') := contDiffOn_univ.1 hχ.contDiffOn
  refine Prod.ext ?_ ?_
  · have e : (ManifoldFigure.part T.figure ((β ∘ R) '' V)).1 = (Figure.image I ψ
        (({z | z ∈ (shapeFigure S).1 ∧ z.1 ∈ ((τ ∘ σ') ∘ R) '' V}, ∅) : Figure C)).1 := by
      rw [hT]
      ext w
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, y, hy, hyz⟩
        refine ⟨z, ⟨hz, y, hy, hψ.injOn (hτN _) (hSN (fst_mem_shapePoints hz)) ?_⟩, rfl⟩
        exact (hev' _ (hRV y hy).1 (hRV y hy).2).trans hyz
      · rintro ⟨z, ⟨hz, y, hy, hyz⟩, rfl⟩
        refine ⟨⟨z, hz, rfl⟩, y, hy, ?_⟩
        exact (hev' _ (hRV y hy).1 (hRV y hy).2).symm.trans (congrArg ψ hyz)
    have e' := congrArg Prod.fst ((image_map_of_mdifferentiableAt (I := I) (ψ := ψ)
      (σ := (τ ∘ σ') ∘ R) (({z ∈ A.column | z.1 ∈ V}, ∅) : Figure C)
      (fun z _ => hψ.mdifferentiableAt (hτN _))
      fun z _ => (hχc.comp hRc).differentiable (by simp) z.1).trans
      (image_eq_of_eventuallyEq (ψ' := β ∘ R) fun p hp => ?_))
    · exact e.trans ((congrArg (fun K => (Figure.image I ψ ((K, ∅) : Figure C)).1) hA).trans e')
    · obtain ⟨z, hz, rfl⟩ : p ∈ Prod.fst '' {z ∈ A.column | z.1 ∈ V} := by simpa using hp
      exact (hRc.continuous.continuousAt.eventually (hev _ (hRV _ hz.2).1 (hRV _ hz.2).2) :)
  · refine (eq_empty_iff_forall_notMem.2 ?_).trans (eq_empty_iff_forall_notMem.2 ?_).symm
    · rintro w ⟨hw, _, ⟨q, rfl⟩, y, hy, hyq⟩
      exact hsq w hw q _ (hRV y hy).1 (hRV y hy).2 hyq.symm
    · rintro w ⟨w₀, hw₀, -⟩
      exact hw₀

end RibbonSkein

end
