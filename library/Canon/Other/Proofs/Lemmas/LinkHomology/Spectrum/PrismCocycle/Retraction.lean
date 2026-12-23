import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.PrismCocycle.Model
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RelativeCochains
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CubeChain

/-!
# The four charts of the prism seen through a retraction

A map of the prism to itself that keeps every facet in itself sends three of the four charts into
facets, and the fourth is, facets of the cube going into facets, homotopic to a map that is affine
on the simplices of the cube. So a relative cocycle takes on the four charts together the value of
its pullback by that map.
-/

noncomputable section

open Set

namespace Canon.LinkHomology.TriangularPrism

open ModTwoCochain

variable {X : Type} [TopologicalSpace X] {n : ℕ}

theorem mem_facets {A : Set points} : A ∈ facets ↔ A = {w | w.1 0 = 0} ∨ A = {w | w.1 1 = 0} ∨
    A = {w | w.1 0 + w.1 1 = 1} ∨ A = {w | w.1 2 = 0} ∨ A = {w | w.1 2 = 1} := by
  simp [facets]

/-- The map of the prism to itself that pushes three charts into facets. -/
def retraction : C(points, points) :=
  ⟨fun w => ⟨![max 0 (2 * (w.1 0 - w.1 1)) / max 1 (max 0 (2 * (w.1 0 - w.1 1)) + 3 * w.1 1),
      3 * w.1 1 / max 1 (max 0 (2 * (w.1 0 - w.1 1)) + 3 * w.1 1), w.1 2], by
      obtain ⟨-, h1, -, h2⟩ := w.2
      refine ⟨?_, ?_, ?_, h2⟩
      · exact div_nonneg (le_max_left _ _) (le_max_of_le_left zero_le_one)
      · exact div_nonneg (by linarith) (le_max_of_le_left zero_le_one)
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← add_div, div_le_one (lt_max_of_lt_left one_pos)]
        exact le_max_right _ _⟩, by
    have hc : ∀ i, Continuous fun w : points => w.1 i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    have ha : Continuous fun w : points => max 0 (2 * (w.1 0 - w.1 1)) :=
      continuous_const.max (continuous_const.mul ((hc 0).sub (hc 1)))
    have hd : Continuous fun w : points => max 1 (max 0 (2 * (w.1 0 - w.1 1)) + 3 * w.1 1) :=
      continuous_const.max (ha.add (continuous_const.mul (hc 1)))
    have hd0 : ∀ w : points, max 1 (max 0 (2 * (w.1 0 - w.1 1)) + 3 * w.1 1) ≠ 0 := fun w =>
      (lt_max_of_lt_left one_pos).ne'
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact ha.div hd hd0
    · exact (continuous_const.mul (hc 1)).div hd hd0
    · exact hc 2⟩

theorem retraction_zero {w : points} (h : w.1 0 ≤ w.1 1) : (retraction w).1 0 = 0 := by
  show max 0 (2 * (w.1 0 - w.1 1)) / _ = 0
  rw [max_eq_left (by linarith), zero_div]

theorem retraction_sum {w : points} (h : 1 ≤ max 0 (2 * (w.1 0 - w.1 1)) + 3 * w.1 1) :
    (retraction w).1 0 + (retraction w).1 1 = 1 := by
  show max 0 (2 * (w.1 0 - w.1 1)) / _ + 3 * w.1 1 / _ = 1
  rw [max_eq_right h, ← add_div, div_self (by linarith)]

theorem retraction_mapsTo {A : Set points} (hA : A ∈ facets) : MapsTo retraction A A := by
  intro w hw
  obtain ⟨h0, h1, -, -⟩ := w.2
  rcases mem_facets.1 hA with rfl | rfl | rfl | rfl | rfl <;> simp only [mem_ofPred_eq] at hw ⊢
  · exact retraction_zero (by linarith)
  · show 3 * w.1 1 / _ = 0
    rw [hw, mul_zero, zero_div]
  · refine retraction_sum ?_
    rcases le_total (w.1 0) (w.1 1) with h | h
    · linarith [le_max_left 0 (2 * (w.1 0 - w.1 1))]
    · linarith [le_max_right 0 (2 * (w.1 0 - w.1 1))]
  · exact hw
  · exact hw

/-- The straight homotopy of two maps into the prism. -/
def lineHomotopy (φ ψ : C(X, points)) : C(X × ℝ, points) :=
  ⟨fun z => ⟨(1 - clamp z.2) • (φ z.1).1 + clamp z.2 • (ψ z.1).1,
      convex_points (φ z.1).2 (ψ z.1).2 (sub_nonneg.2 (clamp_mem z.2).2) (clamp_mem z.2).1
        (sub_add_cancel 1 _)⟩,
    Continuous.subtype_mk (((continuous_const.sub (continuous_clamp.comp continuous_snd)).smul
      (continuous_subtype_val.comp (φ.continuous.comp continuous_fst))).add
      ((continuous_clamp.comp continuous_snd).smul
      (continuous_subtype_val.comp (ψ.continuous.comp continuous_fst)))) _⟩

theorem lineHomotopy_mem (φ ψ : C(X, points)) {A : Set points} (hA : A ∈ facets) {x : X} (t : ℝ)
    (hφ : φ x ∈ A) (hψ : ψ x ∈ A) : lineHomotopy φ ψ (x, t) ∈ A := by
  rcases mem_facets.1 hA with rfl | rfl | rfl | rfl | rfl <;>
    simp only [mem_ofPred_eq] at hφ hψ ⊢ <;>
    simp only [lineHomotopy, ContinuousMap.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    linear_combination (1 - clamp t) * hφ + clamp t * hψ

theorem clamp_zero : clamp 0 = 0 := by simp [clamp]

theorem clamp_one : clamp 1 = 1 := by simp [clamp]

theorem clamp_of_mem {y : ℝ} (h : y ∈ Icc (0 : ℝ) 1) : clamp y = y :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one h)

theorem lineHomotopy_zero (φ ψ : C(X, points)) (x : X) : lineHomotopy φ ψ (x, 0) = φ x :=
  Subtype.ext (by simp [lineHomotopy, clamp_zero])

theorem lineHomotopy_one (φ ψ : C(X, points)) (x : X) : lineHomotopy φ ψ (x, 1) = ψ x :=
  Subtype.ext (by simp [lineHomotopy, clamp_one])

theorem evalChain_add (f g : Cochain X n) : evalChain (f + g) = evalChain f + evalChain g :=
  singularChains_addHom_ext fun σ => by simp

/-- A relative cochain vanishes on every chain pushed by a map into a facet. -/
theorem evalChain_pullback_eq_zero {h : Cochain points n} (hh : IsRelCochain facets h)
    {φ : C(X, points)} {A : Set points} (hA : A ∈ facets) (hφ : ∀ x, φ x ∈ A)
    (c : singularChains X n) : evalChain (pullback φ h) c = 0 := by
  have e : pullback φ h = 0 := funext fun σ => hh _ ⟨A, hA, range_subset_iff.2 fun t => hφ _⟩
  rw [e, show evalChain (0 : Cochain X n) = 0 from singularChains_addHom_ext fun σ => by simp]
  rfl

/-- The value of a coboundary on the pushed cube is the sum over the six pushed facets. -/
theorem evalChain_coboundary_cubeChain (φ : C(Fin 3 → ℝ, X)) (a : Cochain X 2) :
    evalChain (pullback φ (modTwoCoboundary X 2 a)) (cubeChain 3) =
      ∑ i : Fin 3, (evalChain (pullback (φ.comp (facetMap 2 i 1)) a) (cubeChain 2) +
        evalChain (pullback (φ.comp (facetMap 2 i 0)) a) (cubeChain 2)) := by
  rw [← coboundary_pullback, ← evalChain_singularBoundary, singularBoundary_cubeChain, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_sub, evalChain_pushChain, evalChain_pushChain, pullback_comp, pullback_comp]
  rcases neg_one_pow_eq_or ℤ (i : ℕ) with e | e <;> rw [e] <;>
    simp [ZModModule.sub_eq_add, ZModModule.neg_eq_self]

/-- The map of the cube to the prism that is affine on the simplices of the cube. -/
def collapse : C(Fin 3 → ℝ, points) :=
  ⟨fun y => ⟨![max 0 (clamp (y 1) - clamp (y 0)), min (clamp (y 0)) (clamp (y 1)), clamp (y 2)],
      by
      refine ⟨le_max_left _ _, le_min (clamp_mem _).1 (clamp_mem _).1, ?_, clamp_mem _⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases le_total (clamp (y 0)) (clamp (y 1)) with h | h
      · rw [max_eq_right (by linarith), min_eq_left h]
        linarith [(clamp_mem (y 1)).2]
      · rw [max_eq_left (by linarith), min_eq_right h]
        linarith [(clamp_mem (y 1)).2]⟩, by
    have hc : ∀ i, Continuous fun y : Fin 3 → ℝ => clamp (y i) := fun i =>
      continuous_clamp.comp (continuous_apply i)
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact continuous_const.max ((hc 1).sub (hc 0))
    · exact (hc 0).min (hc 1)
    · exact hc 2⟩

/-- The six facets of the cube, continued to the planes through them. -/
def cubeFacets : Set (Set (Fin 3 → ℝ)) :=
  range fun z : Fin 3 × Bool => {y | y z.1 = if z.2 then 1 else 0}

theorem evalChain_coboundary_eq_zero {b : Cochain (Fin 3 → ℝ) 2}
    (hb : IsRelCochain cubeFacets b) :
    evalChain (modTwoCoboundary _ 2 b) (cubeChain 3) = 0 := by
  have key : ∀ (i : Fin 3) (ε : Bool),
      evalChain (pullback (facetMap 2 i (if ε then 1 else 0)) b) (cubeChain 2) = 0 := fun i ε => by
    have e : pullback (facetMap 2 i (if ε then (1 : ℝ) else 0)) b = 0 := funext fun σ =>
      hb _ ⟨_, ⟨(i, ε), rfl⟩, range_subset_iff.2 fun t => facetMap_apply_same 2 i _ _⟩
    rw [e, show evalChain (0 : Cochain (Fin 2 → ℝ) 2) = 0 from
      singularChains_addHom_ext fun σ => by simp]
    rfl
  have h := evalChain_coboundary_cubeChain (ContinuousMap.id _) b
  rw [pullback_id] at h
  refine h.trans (Finset.sum_eq_zero fun i _ => ?_)
  have h1 := key i true
  have h0 := key i false
  simp only [if_true, Bool.false_eq_true, if_false] at h1 h0
  simp [h1, h0]

theorem retraction_chart_true (star : Bool) (y : Fin 3 → ℝ) :
    (retraction (chart true star y)).1 0 = 0 := by
  obtain ⟨a0, b0⟩ := clamp_mem (y 0)
  obtain ⟨a1, b1⟩ := clamp_mem (y 1)
  refine retraction_zero ?_
  show chartCoord true star _ _ false ≤ chartCoord true star _ _ true
  refine div_le_div_of_nonneg_right ?_
    (by nlinarith [one_le_chartDen star (clamp_mem (y 0)) (clamp_mem (y 1))])
  cases star <;> simp <;> nlinarith

theorem retraction_chart_false_true (y : Fin 3 → ℝ) :
    (retraction (chart false true y)).1 0 + (retraction (chart false true y)).1 1 = 1 := by
  obtain ⟨a0, b0⟩ := clamp_mem (y 0)
  obtain ⟨a1, b1⟩ := clamp_mem (y 1)
  refine retraction_sum ?_
  have h2 : 2 / (2 - clamp (y 1)) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hD : 0 < chartDen true (clamp (y 0)) (clamp (y 1)) := by
    nlinarith [one_le_chartDen true (clamp_mem (y 0)) (clamp_mem (y 1))]
  show 1 ≤ max 0 (2 * (chartCoord false true _ _ false - chartCoord false true _ _ true)) +
    3 * chartCoord false true _ _ true
  have e : 1 ≤ 2 * chartCoord false true (clamp (y 0)) (clamp (y 1)) false +
      chartCoord false true (clamp (y 0)) (clamp (y 1)) true := by
    simp only [chartCoord, Bool.true_eq_false, if_true, if_false]
    rw [← mul_div_assoc, ← add_div, le_div_iff₀ hD, chartDen, if_pos rfl]
    linarith
  linarith [le_max_right 0 (2 * (chartCoord false true (clamp (y 0)) (clamp (y 1)) false -
    chartCoord false true (clamp (y 0)) (clamp (y 1)) true))]

theorem retraction_chart_false_false (y : Fin 3 → ℝ) :
    (retraction (chart false false y)).1 =
      ![2 * clamp (y 1) * (1 - clamp (y 0)) / (2 + clamp (y 0) * clamp (y 1)),
        3 * clamp (y 0) * clamp (y 1) / (2 + clamp (y 0) * clamp (y 1)), clamp (y 2)] := by
  obtain ⟨a0, b0⟩ := clamp_mem (y 0)
  obtain ⟨a1, b1⟩ := clamp_mem (y 1)
  set p := clamp (y 0) with hp
  set q := clamp (y 1) with hq
  have hD : 0 < 2 + p * q := by nlinarith
  have hs : 2 * (q / (2 + p * q) - p * q / (2 + p * q)) = 2 * q * (1 - p) / (2 + p * q) := by
    field_simp
  have hnn : 0 ≤ 2 * q * (1 - p) / (2 + p * q) :=
    div_nonneg (by nlinarith) hD.le
  have hsum : 2 * q * (1 - p) / (2 + p * q) + 3 * (p * q / (2 + p * q)) ≤ 1 := by
    rw [← mul_div_assoc, ← add_div, div_le_one hD]
    nlinarith
  show ![max 0 (2 * (chartCoord false false p q false - chartCoord false false p q true)) /
      max 1 (max 0 (2 * (chartCoord false false p q false - chartCoord false false p q true)) +
        3 * chartCoord false false p q true),
    3 * chartCoord false false p q true /
      max 1 (max 0 (2 * (chartCoord false false p q false - chartCoord false false p q true)) +
        3 * chartCoord false false p q true), clamp (y 2)] = _
  simp only [chartCoord, chartDen, Bool.true_eq_false, Bool.false_eq_true, if_true, if_false, hs,
    max_eq_right hnn, max_eq_left hsum, div_one]
  rw [← mul_div_assoc, ← mul_assoc]

/-- The facet of the prism to which the collapse takes a facet of the cube. -/
def collapsedFacet : Fin 3 → Bool → Set points
  | 0, false => {w | w.1 1 = 0}
  | 0, true => {w | w.1 0 = 0}
  | 1, false => {w | w.1 0 = 0}
  | 1, true => {w | w.1 0 + w.1 1 = 1}
  | 2, false => {w | w.1 2 = 0}
  | 2, true => {w | w.1 2 = 1}

theorem collapsedFacet_mem (i : Fin 3) (ε : Bool) : collapsedFacet i ε ∈ facets := by
  fin_cases i <;> cases ε <;> simp [facets, collapsedFacet]

/-- The last chart after the retraction and the collapse agree on the facets of the cube. -/
theorem mem_collapsedFacet {i : Fin 3} {ε : Bool} {y : Fin 3 → ℝ}
    (hy : y i = if ε then 1 else 0) :
    retraction (chart false false y) ∈ collapsedFacet i ε ∧ collapse y ∈ collapsedFacet i ε := by
  obtain ⟨a0, b0⟩ := clamp_mem (y 0)
  obtain ⟨a1, b1⟩ := clamp_mem (y 1)
  have e := retraction_chart_false_false y
  have hD : (2 : ℝ) + clamp (y 0) ≠ 0 := by linarith
  fin_cases i <;> cases ε <;>
    simp only [Bool.false_eq_true, if_true, if_false, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] at hy <;>
    simp [collapsedFacet, e, collapse, hy, clamp_zero, clamp_one] <;>
    first
    | exact a1
    | exact a0
    | exact b1
    | exact b0
    | (constructor <;>
        first | (field_simp; ring1) | (rw [max_eq_right (by linarith), min_eq_left b0]; ring1))

theorem chart_apply (first star : Bool) (y : Fin 3 → ℝ) : (chart first star y).1 =
    ![chartCoord first star (clamp (y 0)) (clamp (y 1)) false,
      chartCoord first star (clamp (y 0)) (clamp (y 1)) true, clamp (y 2)] :=
  rfl

/-- Where a first time is one the two charts of the same last object agree. -/
theorem chart_facet_time (star : Bool) :
    (chart true star).comp (facetMap 2 0 1) = (chart false star).comp (facetMap 2 0 1) := by
  refine ContinuousMap.ext fun x => Subtype.ext ?_
  simp only [ContinuousMap.comp_apply, chart_apply, facetMap_apply_same, clamp_one, chartCoord]
  cases star <;> simp [chartDen]

/-- Where a last time is one the two charts of the same first object agree. -/
theorem chart_facet_last (first : Bool) :
    (chart first true).comp (facetMap 2 1 1) = (chart first false).comp (facetMap 2 1 1) := by
  refine ContinuousMap.ext fun x => Subtype.ext ?_
  simp only [ContinuousMap.comp_apply, chart_apply, facetMap_apply_same, clamp_one, chartCoord]
  cases first <;> norm_num [chartDen]

/-- The boundary of the cube goes into the facets, or cancels in pairs, under the four charts. -/
theorem sum_coboundary_charts {a : Cochain points 2} (ha : IsRelCochain facets a) :
    (∑ first : Bool, ∑ star : Bool,
      evalChain (pullback (chart first star) (modTwoCoboundary _ 2 a)) (cubeChain 3)) = 0 := by
  have hlast : ∀ (first star : Bool) (ε : Bool),
      evalChain (pullback ((chart first star).comp (facetMap 2 2 (if ε then 1 else 0))) a)
        (cubeChain 2) = 0 := fun first star ε =>
    evalChain_pullback_eq_zero ha (A := collapsedFacet 2 ε) (collapsedFacet_mem _ _) (fun x => by
      cases ε <;> simp [collapsedFacet, chart_apply, facetMap_apply_same, clamp_zero, clamp_one]) _
  have htime : ∀ first star : Bool,
      evalChain (pullback ((chart first star).comp (facetMap 2 0 0)) a) (cubeChain 2) = 0 :=
    fun first star => evalChain_pullback_eq_zero ha
      (A := if first then {w : points | w.1 0 = 0} else {w | w.1 1 = 0})
      (by cases first <;> simp [facets]) (fun x => by
        cases first <;> cases star <;>
          simp [chart_apply, facetMap_apply_same, clamp_zero, chartCoord]) _
  have hzero : ∀ first star : Bool,
      evalChain (pullback ((chart first star).comp (facetMap 2 1 0)) a) (cubeChain 2) = 0 :=
    fun first star => evalChain_pullback_eq_zero ha
      (A := if star then {w : points | w.1 0 + w.1 1 = 1} else {w | w.1 0 = 0})
      (by cases star <;> simp [facets]) (fun x => by
        have hne : (1 : ℝ) + clamp (facetMap 2 1 0 x 0) ≠ 0 := by
          linarith [(clamp_mem (facetMap 2 1 0 x 0)).1]
        cases first <;> cases star <;>
          simp [chart_apply, facetMap_apply_same, clamp_zero, chartCoord, chartDen] <;>
          first | (field_simp; ring1) | field_simp) _
  have h1 := fun first star => hlast first star true
  have h0 := fun first star => hlast first star false
  simp only [if_true, Bool.false_eq_true, if_false] at h1 h0
  simp only [evalChain_coboundary_cubeChain, Fin.sum_univ_three, htime, hzero, h1, h0, add_zero,
    Fintype.sum_bool, chart_facet_time, chart_facet_last]
  generalize evalChain (pullback ((chart false false).comp (facetMap 2 0 1)) a) (cubeChain 2) = x
  generalize evalChain (pullback ((chart false true).comp (facetMap 2 0 1)) a) (cubeChain 2) = z
  generalize evalChain (pullback ((chart false false).comp (facetMap 2 1 1)) a) (cubeChain 2) = u
  generalize evalChain (pullback ((chart true false).comp (facetMap 2 1 1)) a) (cubeChain 2) = v
  revert x z u v
  decide

/-- A relative cocycle takes on the four charts the value of its pullback by the collapse. -/
theorem evalChain_charts_eq_collapse {h : Cochain points 3} (hh : IsRelCocycle facets h) :
    (∑ first : Bool, ∑ star : Bool, evalChain (pullback (chart first star) h) (cubeChain 3)) =
      evalChain (pullback collapse h) (cubeChain 3) := by
  obtain ⟨a, ha, hda⟩ : IsRelCoboundary facets (pullback retraction h + h) :=
    isRelCoboundary_pullback_add (φ₀ := ContinuousMap.id _) (φ₁ := retraction)
      (lineHomotopy (ContinuousMap.id _) retraction) (lineHomotopy_zero _ _) (lineHomotopy_one _ _)
      (fun A hA => ⟨A, hA, fun z hz =>
        lineHomotopy_mem _ _ hA z.2 hz.1 (retraction_mapsTo hA hz.1)⟩) hh
  have hsplit : ∀ first star, evalChain (pullback (chart first star) h) (cubeChain 3) =
      evalChain (pullback (retraction.comp (chart first star)) h) (cubeChain 3) +
        evalChain (pullback (chart first star) (modTwoCoboundary _ 2 a)) (cubeChain 3) := by
    intro first star
    rw [hda, pullback_comp, pullback_add]
    rw [evalChain_add, AddMonoidHom.add_apply, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  obtain ⟨b, hb, hdb⟩ :
      IsRelCoboundary cubeFacets (pullback collapse h +
        pullback (retraction.comp (chart false false)) h) :=
    isRelCoboundary_pullback_add (lineHomotopy (retraction.comp (chart false false)) collapse)
      (lineHomotopy_zero _ _) (lineHomotopy_one _ _) (by
        rintro _ ⟨⟨i, ε⟩, rfl⟩
        refine ⟨_, collapsedFacet_mem i ε, fun z hz => ?_⟩
        obtain ⟨h1, h2⟩ := mem_collapsedFacet (i := i) (ε := ε) hz.1
        exact lineHomotopy_mem _ _ (collapsedFacet_mem i ε) z.2 h1 h2) hh
  have hcollapse : evalChain (pullback (retraction.comp (chart false false)) h) (cubeChain 3) =
      evalChain (pullback collapse h) (cubeChain 3) := by
    have h0 := evalChain_coboundary_eq_zero hb
    rw [hdb, evalChain_add, AddMonoidHom.add_apply,
      CharTwo.add_eq_zero] at h0
    exact h0.symm
  have hz : ∀ (star : Bool), evalChain (pullback (retraction.comp (chart true star)) h)
      (cubeChain 3) = 0 := fun star =>
    evalChain_pullback_eq_zero hh.1 (mem_facets.2 (.inl rfl)) (retraction_chart_true star) _
  have hft : evalChain (pullback (retraction.comp (chart false true)) h) (cubeChain 3) = 0 :=
    evalChain_pullback_eq_zero hh.1 (mem_facets.2 (.inr (.inr (.inl rfl))))
      retraction_chart_false_true _
  simp only [hsplit, Finset.sum_add_distrib]
  rw [add_eq_left.2 (sum_coboundary_charts ha)]
  simp [hz, hft, hcollapse]

end Canon.LinkHomology.TriangularPrism

end
