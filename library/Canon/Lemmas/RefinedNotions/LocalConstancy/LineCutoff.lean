/-
Contractions of complexes of fields on the line and functionals on intervals.
-/
import Canon.Lemmas.RefinedNotions.LocalConstancy.Contraction
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Functionals on intervals

A complex of fields on the line may be contracted on the fields that vanish near a point `a`,
without looking further than from `a` to the point of evaluation.  Two such contractions, joined by
a smooth step from `0` to `1` between their base points, contract all fields up to an error that
sees the fields between the base points only.  So a linear functional on an interval whose
differential lives on a smaller interval is, up to a differential, one on the smaller interval.

## Main definitions

* `BVTheory.IsLineContraction`: contractions of the fields that vanish near a point.
* `BVTheory.joinContractions`: two of them joined by a step.

## Main results

* `BVTheory.shrinksOnBalls_of_isLineContraction`: complexes with contractions shrink on balls.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BVTheory

/-- The point of the line with coordinate `t`. -/
def linePoint (t : ℝ) : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 t

/-- The coordinate of a point. -/
@[simp]
theorem linePoint_apply (t : ℝ) (i : Fin 1) : linePoint t i = t := by
  rw [Fin.fin_one_eq_zero i]
  simp [linePoint]

/-- A point is given by its coordinate. -/
theorem linePoint_self (y : EuclideanSpace ℝ (Fin 1)) : linePoint (y 0) = y := by
  ext i
  rw [Fin.fin_one_eq_zero i, linePoint_apply]

variable {E : FieldBundle 1 (EuclideanSpace ℝ (Fin 1))} {Q h h' : FieldOp E} {a b : ℝ}

/-- `h` is a **contraction with base point `a`** of the complex of fields with differential `Q` on
the line: a linear map of fields of degree `-1`, smooth in families, whose value at a point depends
on the field between `a` and the point only, with `Q h + h Q` the identity on the fields that
vanish near `a`. -/
structure IsLineContraction (Q : FieldOp E) (a : ℝ) (h : FieldOp E) : Prop where
  /-- It is additive. -/
  map_add : ∀ u v, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
    ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ v → h (u + v) = h u + h v
  /-- It commutes with scalars. -/
  map_smul : ∀ (c : ℝ) u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → h (c • u) = c • h u
  /-- It takes smooth families to smooth families. -/
  contMDiff_family : ∀ (m : ℕ) (Φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 1) →
      Fin E.size → ℝ),
    ContMDiff ((𝓡 m).prod (𝓡 1)) 𝓘(ℝ, Fin E.size → ℝ) ∞
        (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 1) => Φ q.1 q.2) →
      ContMDiff ((𝓡 m).prod (𝓡 1)) 𝓘(ℝ, Fin E.size → ℝ) ∞
        fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 1) => h (Φ q.1) q.2
  /-- It sees only the fields. -/
  apply_projectField : ∀ u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
    h (E.projectField u) = h u
  /-- Its values are fields. -/
  projectField_apply : ∀ u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
    E.projectField (h u) = h u
  /-- It has degree `-1`. -/
  isHomogeneousFieldMap : IsHomogeneousFieldMap (-1) h
  /-- Its values depend on the field between the base point and the point only. -/
  apply_eq_zero : ∀ u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ∀ x,
    (∀ t ∈ uIcc a (x 0), u =ᶠ[𝓝 (linePoint t)] 0) → h u x = 0
  /-- It contracts the fields that vanish near the base point. -/
  homotopy : ∀ u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → u =ᶠ[𝓝 (linePoint a)] 0 →
    Q (h u) + h (Q u) = E.projectField u

/-- Two contractions joined by the step `χ` and cut off by `ρ`. -/
def joinContractions (ρ χ : EuclideanSpace ℝ (Fin 1) → ℝ) (h h' : FieldOp E) : FieldOp E :=
  fun u => ρ • (h (χ • u) + h' ((1 - χ) • u))

variable {ρ χ : EuclideanSpace ℝ (Fin 1) → ℝ}

/-- The values of a contraction are smooth. -/
theorem IsLineContraction.contMDiff_apply (hh : IsLineContraction Q a h)
    {u : EuclideanSpace ℝ (Fin 1) → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ (h u) :=
  (hh.contMDiff_family 0 (fun _ => u) (hu.comp contMDiff_snd)).comp
    ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contMDiff_id)

/-- A product of a smooth map with a smooth function is smooth. -/
theorem contMDiff_fun_smul (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ)
    {u : EuclideanSpace ℝ (Fin 1) → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ (χ • u) :=
  hχ.smul hu

/-- The joined map vanishes at a point when the field vanishes between it and the base points. -/
theorem joinContractions_eq_zero (hh : IsLineContraction Q a h) (hh' : IsLineContraction Q b h')
    (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ) {u : EuclideanSpace ℝ (Fin 1) → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) {x : EuclideanSpace ℝ (Fin 1)}
    (h0 : ∀ t ∈ uIcc a (x 0) ∪ uIcc b (x 0), u =ᶠ[𝓝 (linePoint t)] 0) :
    joinContractions ρ χ h h' u x = 0 := by
  have hχ' : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (1 - χ) := contMDiff_const.sub hχ
  have key : ∀ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) t, u =ᶠ[𝓝 (linePoint t)] 0 →
      φ • u =ᶠ[𝓝 (linePoint t)] 0 := fun φ t ht => ht.mono fun y hy => by
    simp [hy]
  simp only [joinContractions, Pi.smul_apply', Pi.add_apply]
  rw [hh.apply_eq_zero _ (contMDiff_fun_smul hχ hu) x fun t ht => key _ t (h0 t (.inl ht)),
    hh'.apply_eq_zero _ (contMDiff_fun_smul hχ' hu) x fun t ht => key _ t (h0 t (.inr ht)),
    add_zero, smul_zero]

/-- In an interval that contains `a` and `b` the points between these and those of a compact subset
lie in a compact subset. -/
theorem exists_compact_uIcc {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : Convex ℝ U)
    (ha : linePoint a ∈ U) (hb : linePoint b ∈ U) {C : Set (EuclideanSpace ℝ (Fin 1))}
    (hCU : C ⊆ U) (hC : IsCompact C) :
    ∃ C' ⊆ U, IsCompact C' ∧ ∀ x ∈ C, ∀ t ∈ uIcc a (x 0) ∪ uIcc b (x 0), linePoint t ∈ C' := by
  let f : ℝ → ℝ × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun c p =>
    (1 - p.1) • linePoint c + p.1 • p.2
  have hf : ∀ c, Continuous (f c) := fun c => by fun_prop
  have hmem : ∀ c x, ∀ t ∈ uIcc c (x 0), x ∈ C → linePoint t ∈ f c '' (Icc 0 1 ×ˢ C) := by
    intro c x t ht hx
    rw [← segment_eq_uIcc, segment_eq_image] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    refine ⟨(s, x), ⟨hs, hx⟩, ?_⟩
    ext i
    rw [Fin.fin_one_eq_zero i]
    simp [f]
  have hsub : ∀ c, linePoint c ∈ U → f c '' (Icc 0 1 ×ˢ C) ⊆ U := by
    rintro c hc _ ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
    exact hU hc (hCU hx) (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)
  refine ⟨f a '' (Icc 0 1 ×ˢ C) ∪ f b '' (Icc 0 1 ×ˢ C), union_subset (hsub a ha) (hsub b hb),
    ((isCompact_Icc.prod hC).image (hf a)).union ((isCompact_Icc.prod hC).image (hf b)),
    fun x hx t ht => ?_⟩
  exact ht.imp (fun h => hmem a x t h hx) fun h => hmem b x t h hx

/-- **The joined map is proper** when the cut-off has compact support. -/
theorem isProperFieldMap_joinContractions (hh : IsLineContraction Q a h)
    (hh' : IsLineContraction Q b h') (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ)
    (hρc : HasCompactSupport ρ) (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ) :
    IsProperFieldMap (joinContractions ρ χ h h') := by
  have hχ' : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (1 - χ) := contMDiff_const.sub hχ
  have hproj : ∀ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) u,
      E.projectField (φ • u) = φ • E.projectField u := fun φ u => by
    funext x
    simp only [FieldBundle.projectField, Pi.smul_apply', Matrix.mulVec_smul]
  refine ⟨fun u v hu hv => ?_, fun c u hu => ?_, fun m Φ hΦ => ?_, fun u hu => ?_, fun u hu => ?_,
    fun C hC => ?_, fun C _ => ⟨tsupport ρ, hρc, fun u _ _ x hx => ?_⟩⟩
  · simp only [joinContractions, smul_add]
    rw [hh.map_add _ _ (contMDiff_fun_smul hχ hu) (contMDiff_fun_smul hχ hv),
      hh'.map_add _ _ (contMDiff_fun_smul hχ' hu) (contMDiff_fun_smul hχ' hv), smul_add, smul_add]
    abel
  · simp only [joinContractions]
    have e : ∀ φ : EuclideanSpace ℝ (Fin 1) → ℝ, φ • c • u = c • φ • u := fun φ => by
      funext x
      simp [smul_comm (φ x) c]
    rw [e, e, hh.map_smul _ _ (contMDiff_fun_smul hχ hu),
      hh'.map_smul _ _ (contMDiff_fun_smul hχ' hu), ← smul_add]
    funext x
    simp [smul_comm (ρ x) c]
  · exact (hρ.comp contMDiff_snd).smul ((hh.contMDiff_family m (fun t => χ • Φ t)
      ((hχ.comp contMDiff_snd).smul hΦ)).add (hh'.contMDiff_family m (fun t => (1 - χ) • Φ t)
        ((hχ'.comp contMDiff_snd).smul hΦ)))
  · simp only [joinContractions, ← hproj]
    rw [hh.apply_projectField _ (contMDiff_fun_smul hχ hu),
      hh'.apply_projectField _ (contMDiff_fun_smul hχ' hu)]
  · have hadd : ∀ v w : EuclideanSpace ℝ (Fin 1) → Fin E.size → ℝ,
        E.projectField (v + w) = E.projectField v + E.projectField w := fun v w => by
      funext x
      simp only [FieldBundle.projectField, Pi.add_apply, Matrix.mulVec_add]
    simp only [joinContractions]
    rw [hproj, hadd, hh.projectField_apply _ (contMDiff_fun_smul hχ hu),
      hh'.projectField_apply _ (contMDiff_fun_smul hχ' hu)]
  · obtain ⟨C', -, hC', hmem⟩ := exists_compact_uIcc (a := a) (b := b) convex_univ trivial trivial
      (subset_univ C) hC
    exact ⟨C', hC', fun u hu h0 x hx =>
      joinContractions_eq_zero hh hh' hχ hu fun t ht => h0 _ (hmem x hx t ht)⟩
  · simp [joinContractions, image_eq_zero_of_notMem_tsupport hx]

/-- The joined map has degree `-1`. -/
theorem isHomogeneousFieldMap_joinContractions (hh : IsLineContraction Q a h)
    (hh' : IsLineContraction Q b h') (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ) :
    IsHomogeneousFieldMap (-1) (joinContractions ρ χ h h') := fun u hu c x h0 => by
  have hχ' : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (1 - χ) := contMDiff_const.sub hχ
  simp only [joinContractions, Pi.smul_apply', Pi.add_apply, Pi.smul_apply]
  rw [hh.isHomogeneousFieldMap _ (contMDiff_fun_smul hχ hu) c x fun y d hd => by simp [h0 y d hd],
    hh'.isHomogeneousFieldMap _ (contMDiff_fun_smul hχ' hu) c x fun y d hd => by
      simp [h0 y d hd], add_zero, smul_zero]

/-- In an interval that contains the base points the joined map keeps the compact subsets. -/
theorem keepsCompactsIn_joinContractions (hh : IsLineContraction Q a h)
    (hh' : IsLineContraction Q b h') (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ)
    {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : Convex ℝ U) (ha : linePoint a ∈ U)
    (hb : linePoint b ∈ U) : KeepsCompactsIn (joinContractions ρ χ h h') U := fun C hCU hC => by
  obtain ⟨C', hC'U, hC', hmem⟩ := exists_compact_uIcc hU ha hb hCU hC
  exact ⟨C', hC'U, hC', fun u hu h0 x hx =>
    joinContractions_eq_zero hh hh' hχ hu fun t ht => h0 _ (hmem x hx t ht)⟩

/-- **The error of the joined map sees the fields between the base points only**, where the cut-off
is one. -/
theorem homotopyRemainder_joinContractions (hQ : IsFieldOperator 1 Q)
    (hh : IsLineContraction Q a h) (hh' : IsLineContraction Q b h')
    (hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ) (hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ)
    (h0 : ∀ t ≤ a, χ =ᶠ[𝓝 (linePoint t)] 0) (h1 : ∀ t, b ≤ t → χ =ᶠ[𝓝 (linePoint t)] 1)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : ρ =ᶠ[𝓝 x] 1)
    {u : EuclideanSpace ℝ (Fin 1) → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u)
    (hu0 : ∀ t ∈ Icc a b, u =ᶠ[𝓝 (linePoint t)] 0) :
    homotopyRemainder Q (joinContractions ρ χ h h') u x = 0 := by
  obtain ⟨r, hr⟩ := hQ.isDiffOp
  have hχ' : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (1 - χ) := contMDiff_const.sub hχ
  -- the operator commutes with functions that are constant where the field does not vanish
  have hcomm : ∀ φ : EuclideanSpace ℝ (Fin 1) → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ →
      (∀ y, u =ᶠ[𝓝 y] 0 ∨ ∃ c : ℝ, φ =ᶠ[𝓝 y] fun _ => c) → Q (φ • u) = φ • Q u :=
    fun φ hφ hy => funext fun y => by
    have hφu := contMDiff_fun_smul hφ hu
    rw [Pi.smul_apply']
    rcases hy y with hy | ⟨c, hy⟩
    · rw [hr.apply_congr_nhds hφu (v := 0) contMDiff_const (hy.mono fun z hz => by simp [hz]),
        hr.apply_congr_nhds hu (v := 0) contMDiff_const hy, hr.map_zero, Pi.zero_apply, smul_zero]
    · rw [hr.apply_congr_nhds hφu (v := c • u)
        ((contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := c)).smul hu) (hy.mono fun z hz => by simp [hz]),
        hr.map_smul c u hu, Pi.smul_apply, hy.eq_of_nhds]
  have hcase : ∀ y : EuclideanSpace ℝ (Fin 1),
      u =ᶠ[𝓝 y] 0 ∨ χ =ᶠ[𝓝 y] 0 ∨ χ =ᶠ[𝓝 y] 1 := fun y => by
    rcases le_total (y 0) a with ha | ha
    · exact .inr (.inl (linePoint_self y ▸ h0 _ ha))
    · rcases le_total b (y 0) with hb | hb
      · exact .inr (.inr (linePoint_self y ▸ h1 _ hb))
      · exact .inl (linePoint_self y ▸ hu0 _ ⟨ha, hb⟩)
  have e1 := hcomm χ hχ fun y => (hcase y).imp_right fun h => h.elim (fun h => ⟨0, h⟩)
    fun h => ⟨1, h⟩
  have e2 := hcomm (1 - χ) hχ' fun y => (hcase y).imp_right fun h => h.elim
    (fun h => ⟨1, h.mono fun z hz => by simp [hz]⟩) fun h => ⟨0, h.mono fun z hz => by simp [hz]⟩
  have hs1 := contMDiff_fun_smul hχ hu
  have hs2 := contMDiff_fun_smul hχ' hu
  have hv1 := hh.contMDiff_apply hs1
  have hv2 := hh'.contMDiff_apply hs2
  have p1 := congrFun (hh.homotopy _ hs1 ((h0 a le_rfl).mono fun z hz => by simp [hz])) x
  have p2 := congrFun (hh'.homotopy _ hs2 ((h1 b le_rfl).mono fun z hz => by simp [hz])) x
  have hQW : Q (joinContractions ρ χ h h' u) x = Q (h (χ • u)) x + Q (h' ((1 - χ) • u)) x := by
    rw [← Pi.add_apply, ← hr.map_add _ _ hv1 hv2]
    exact hr.apply_congr_nhds (contMDiff_fun_smul hρ (hv1.add hv2)) (hv1.add hv2)
      (hx.mono fun z hz => by simp [hz])
  have hWQ : joinContractions ρ χ h h' (Q u) x =
      h (Q (χ • u)) x + h' (Q ((1 - χ) • u)) x := by
    rw [e1, e2]
    simp [joinContractions, hx.eq_of_nhds]
  have hP : E.projectField u x = E.projectField (χ • u) x + E.projectField ((1 - χ) • u) x := by
    simp only [FieldBundle.projectField, Pi.smul_apply', ← Matrix.mulVec_add, ← add_smul,
      Pi.sub_apply, Pi.one_apply, add_sub_cancel, one_smul]
  rw [homotopyRemainder, Pi.sub_apply, Pi.sub_apply, hQW, hWQ, hP, ← p1, ← p2, Pi.add_apply,
    Pi.add_apply]
  abel

/-- **Complexes of fields on the line with contractions shrink on balls.** -/
theorem shrinksOnBalls_of_isLineContraction (hQ : IsFieldOperator 1 Q)
    (hQ2 : ∀ u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → Q (Q u) = 0)
    (hcon : ∀ a, ∃ h, IsLineContraction Q a h) :
    IsFieldOperator 1 Q ∧
      (∀ u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → Q (Q u) = 0) ∧
      ∀ {c c' : EuclideanSpace ℝ (Fin 1)} {r r' : ℝ}, 0 < r → 0 < r' →
        Metric.ball c r ⊆ Metric.ball c' r' → ∀ {p q : ℤ}, p + 1 = q → ∀ {F : Functional E 1},
        F ∈ observableTerms E 1 (Metric.ball c' r') q →
        opDerivationSmooth Q F ∈ observableTerms E 1 (Metric.ball c r) (q + 1) →
        ∃ H ∈ observableTerms E 1 (Metric.ball c' r') p,
          F - opDerivationSmooth Q H ∈ observableTerms E 1 (Metric.ball c r) q := by
  refine ⟨hQ, hQ2, fun {c c' r r'} hr hr' hsub {p q} hpq {F} hF hdF => ?_⟩
  set a := c 0 - r / 2 with ha
  set b := c 0 + r / 2 with hb
  obtain ⟨h, hh⟩ := hcon a
  obtain ⟨h', hh'⟩ := hcon b
  have hball : ∀ t, |t - c 0| < r → linePoint t ∈ Metric.ball c r := fun t ht => by
    rw [Metric.mem_ball, EuclideanSpace.dist_eq]
    simpa [Real.dist_eq, Real.sqrt_sq_eq_abs] using ht
  have haB : linePoint a ∈ Metric.ball c r := hball a (by
    rw [ha, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]
    exact half_lt_self hr)
  have hbB : linePoint b ∈ Metric.ball c r := hball b (by
    rw [hb, add_sub_cancel_left, abs_of_pos (half_pos hr)]
    exact half_lt_self hr)
  -- the step between the base points and the cut-off
  let χ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y =>
    Real.smoothTransition ((y 0 - (c 0 - r / 4)) / (r / 2))
  have hχ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ χ := by
    refine contMDiff_iff_contDiff.2 (Real.smoothTransition.contDiff.comp ?_)
    fun_prop
  have h0 : ∀ t ≤ a, χ =ᶠ[𝓝 (linePoint t)] 0 := fun t ht => by
    have hlt : linePoint t 0 < c 0 - r / 4 := by
      rw [linePoint_apply]
      linarith
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.continuousAt.eventually
      (Iio_mem_nhds hlt)] with y hy
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (le_of_lt hy)) (half_pos hr).le)
  have h1 : ∀ t, b ≤ t → χ =ᶠ[𝓝 (linePoint t)] 1 := fun t ht => by
    have hlt : c 0 + r / 4 < linePoint t 0 := by
      rw [linePoint_apply]
      linarith
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.continuousAt.eventually
      (Ioi_mem_nhds hlt)] with y hy
    refine Real.smoothTransition.one_of_one_le ((one_le_div (half_pos hr)).2 ?_)
    have hy' : c 0 + r / 4 < y 0 := hy
    linarith
  let ρ : ContDiffBump c' := ⟨r', r' + 1, hr', lt_add_one r'⟩
  have hρ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ ρ := contMDiff_iff_contDiff.2 ρ.contDiff
  have hρ1 : ∀ x ∈ Metric.ball c' r', ρ =ᶠ[𝓝 x] 1 := fun x hx =>
    ρ.eventuallyEq_one_of_mem_ball hx
  set H := joinContractions ρ χ h h'
  have hH : IsProperFieldMap H :=
    isProperFieldMap_joinContractions hh hh' hρ ρ.hasCompactSupport hχ
  have hH' : IsHomogeneousFieldMap (-1) H := isHomogeneousFieldMap_joinContractions hh hh' hχ
  have hFs := observableTerms_le_slotTerms hF
  have hHF : slotDerivation H 0 F ∈ slotTerms E (fun _ : Fin 1 => Metric.ball c' r') p :=
    slotDerivation_mem' hH hH' Metric.isOpen_ball (keepsCompactsIn_joinContractions hh hh' hχ
      (convex_ball c' r') (hsub haB) (hsub hbB)) 0 hFs (by omega)
  have hHdF : slotDerivation H 0 (opDerivationSmooth Q F) ∈
      slotTerms E (fun _ : Fin 1 => Metric.ball c r) q :=
    slotDerivation_mem' hH hH' Metric.isOpen_ball (keepsCompactsIn_joinContractions hh hh' hχ
      (convex_ball c r) haB hbB) 0 (observableTerms_le_slotTerms hdF) (by omega)
  have e := add_slotDerivation_homotopy hQ hH hH' 0 hF.1 hFs.2.1
  -- what remains sees the fields between the base points
  have hR : slotMap 0 (homotopyRemainder Q H) 0 F ∈
      slotTerms E (fun _ : Fin 1 => Metric.ball c r) q := by
    have hbig : slotMap 0 (homotopyRemainder Q H) 0 F ∈
        slotTerms E (fun _ : Fin 1 => Metric.ball c' r') q :=
      e ▸ add_mem (add_mem hFs (hQ.opDerivationSmooth_mem_slotTerms hHF hpq))
        (slotTerms_mono (fun _ => hsub) _ hHdF)
    refine ⟨hbig.1, hbig.2.1, fun x hx i _ => ?_, hbig.2.2.2⟩
    rw [Fin.fin_one_eq_zero i]
    by_contra hxB
    have hx0 : x 0 0 ∉ Icc a b := fun hx0 => hxB (by
      rw [← linePoint_self (x 0)]
      refine hball _ (abs_lt.2 ⟨?_, ?_⟩) <;> linarith [hx0.1, hx0.2])
    have hcont : Continuous fun y : Fin 1 → EuclideanSpace ℝ (Fin 1) => y 0 0 := by fun_prop
    refine notMem_distSupport (isClosed_Icc.isOpen_compl.preimage hcont) hx0
      (fun t ht hts => ?_) hx
    rw [slotMap_apply _ _ _ _ ht.1, hF.1.apply_congr hFs.2.1
      ((hQ.isProperFieldMap.homotopyRemainder hH).isSmoothKernel_applyAt 0 0 ht.1)
      isSmoothKernel_zero fun y hy => ?_, hF.1.map_zero]
    have hyB : y 0 ∈ Metric.ball c' r' := hFs.2.2.1 hy 0 trivial
    filter_upwards [(continuous_apply 0).continuousAt.eventually
      (Metric.isOpen_ball.mem_nhds hyB)] with z hz
    funext α
    rw [applyAt_eq, homotopyRemainder_joinContractions hQ hh hh' hρ hχ h0 h1 (hρ1 _ hz)
      (ht.1.contMDiff_slotField 0 z α) fun s hs => ?_]
    · simp
    · have hup : Continuous fun y => update z (0 : Fin 1) y :=
        continuous_const.update 0 continuous_id
      have hs0 : t =ᶠ[𝓝 (update z 0 (linePoint s))] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun h => hts h (by simpa using hs)
      filter_upwards [(hup.tendsto _).eventually hs0] with y hy
      funext c
      simp [slotField, hy]
  refine ⟨-slotDerivation H 0 F, mem_observableTerms_of_slotTerms (neg_mem hHF) fun π s _ => by
    rw [Subsingleton.elim π 1, reindex_one], mem_observableTerms_of_slotTerms ?_ fun π s _ => by
    rw [Subsingleton.elim π 1, reindex_one]⟩
  rw [map_neg, sub_neg_eq_add, eq_sub_of_add_eq e]
  exact sub_mem hR hHdF

end BVTheory
