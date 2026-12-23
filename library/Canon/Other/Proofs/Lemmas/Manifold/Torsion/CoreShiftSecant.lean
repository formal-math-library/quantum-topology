import Canon.Other.Proofs.Lemmas.Analysis.GraphCone
import Canon.Other.Proofs.Lemmas.Analysis.GraphTransverse
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreShift

/-!
# The collar fields near the subcomplex

In coordinates in which the subcomplex is the graph of a Lipschitz function, the scaling field
moves away from the graph where the first coordinate stands still; next to a point that is no
vertex, where the function is strictly differentiable, it moves away from it altogether. So next to
the subcomplex the scaling field is not opposite to a field leaving it, and away from the vertices
no convex combination of these two and a field along it vanishes.

## Main results

* `Canon.SmoothTriangulation.eventually_segment_radial_scaleOff_ne_zero`;
* `Canon.SmoothTriangulation.eventually_collar_combination_ne_zero`;
* `Canon.SmoothTriangulation.exists_width_collar_combination_ne_zero`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace

namespace Canon.SmoothTriangulation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] [Nonempty M] {T' : SmoothTriangulation n M}
  {D : Finset (Fin T'.numVertices)}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {P : M → ℝ × F} {f : ℝ → F} {σ : F}
  {V : Set M} {q₀ : M} {L : ℝ}

/-- The point from which the coordinates `D` are scaled: it has none of them. -/
private def scaleFoot (D : Finset (Fin T'.numVertices)) (y : Fin T'.numVertices → ℝ)
    (v : Fin T'.numVertices) : ℝ :=
  if v ∈ D then 0 else y v / (1 - ∑ w ∈ D, y w)

omit [Nonempty M] in
private theorem tendsto_scaleFoot {y₀ : Fin T'.numVertices → ℝ} (h : ∀ v ∈ D, y₀ v = 0) :
    Tendsto (scaleFoot D) (𝓝 y₀) (𝓝 y₀) := by
  have hl : ∑ w ∈ D, y₀ w = 0 := Finset.sum_eq_zero h
  refine tendsto_pi_nhds.2 fun v => ?_
  by_cases hv : v ∈ D
  · simp [scaleFoot, hv, h v hv]
  · have hc : ContinuousAt (fun y : Fin T'.numVertices → ℝ => y v / (1 - ∑ w ∈ D, y w)) y₀ :=
      (continuous_apply v).continuousAt.div (by fun_prop) (by simp [hl])
    simpa [scaleFoot, hv, hl] using hc.tendsto

omit [Nonempty M] in
/-- A point off the subcomplex lies on a segment from its foot, whose direction gives the scaling
field. -/
private theorem exists_scaleFoot_add_smul {t : Finset (Fin T'.numVertices)}
    {y : Fin T'.numVertices → ℝ} (hy : y ∈ closedSimplex t) (hl0 : 0 < ∑ w ∈ D, y w)
    (hl1 : ∑ w ∈ D, y w < 1) :
    scaleFoot D y ∈ closedSimplex t ∧ ∑ v ∈ D, scaleFoot D y v = 0 ∧
      ∃ η, scaleFoot D y + (∑ w ∈ D, y w) • η = y ∧
        scaleOff D y = ((∑ w ∈ D, y w) * (1 - ∑ w ∈ D, y w)) • η ∧
        ‖η‖ ≤ 1 ∧ ∑ v, η v = 0 ∧ (∀ v ∉ t, η v = 0) ∧ ∑ v ∈ D, η v = 1 := by
  set l := ∑ w ∈ D, y w with hl
  have h1l : 0 < 1 - l := sub_pos.2 hl1
  have hcompl : ∑ v ∈ Dᶜ, y v = 1 - l := by
    have := Finset.sum_add_sum_compl D y
    linarith [hy.1.2]
  refine ⟨⟨⟨fun v => ?_, ?_⟩, fun v hv => by simp [scaleFoot, hy.2 v hv]⟩,
    Finset.sum_eq_zero fun v hv => if_pos hv,
    fun v => if v ∈ D then y v / l else -(y v / (1 - l)), funext fun v => ?_, funext fun v => ?_,
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun v => ?_, ?_,
    fun v hv => by simp [hy.2 v hv], ?_⟩
  · simp only [scaleFoot]
    split_ifs
    exacts [le_rfl, div_nonneg (hy.1.1 v) h1l.le]
  · simp only [scaleFoot]
    rw [← Finset.sum_add_sum_compl D, Finset.sum_congr rfl fun v hv => if_pos hv,
      Finset.sum_congr rfl fun v hv => if_neg (Finset.mem_compl.1 hv)]
    simp [← Finset.sum_div, hcompl, ← hl, div_self h1l.ne']
  · simp only [scaleFoot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hl]
    split_ifs
    · field_simp; ring
    · field_simp; ring
  · simp only [scaleOff, Pi.smul_apply, smul_eq_mul, ← hl]
    split_ifs <;> field_simp
  · simp only [Real.norm_eq_abs]
    split_ifs with hv
    · rw [abs_of_nonneg (div_nonneg (hy.1.1 v) hl0.le), div_le_one hl0]
      exact Finset.single_le_sum (fun w _ => hy.1.1 w) hv
    · rw [abs_neg, abs_of_nonneg (div_nonneg (hy.1.1 v) h1l.le), div_le_one h1l]
      exact hcompl ▸ Finset.single_le_sum (fun w _ => hy.1.1 w) (Finset.mem_compl.2 hv)
  · rw [← Finset.sum_add_sum_compl D, Finset.sum_congr rfl fun v hv => if_pos hv,
      Finset.sum_congr rfl fun v hv => if_neg (Finset.mem_compl.1 hv), Finset.sum_neg_distrib,
      ← Finset.sum_div, ← Finset.sum_div, hcompl, ← hl, div_self hl0.ne', div_self h1l.ne',
      add_neg_cancel]
  · rw [Finset.sum_congr rfl fun v hv => if_pos hv, ← Finset.sum_div, ← hl, div_self hl0.ne']

private theorem offWeight_extend {t : Finset (Fin T'.numVertices)}
    (ht : t ∈ T'.complex.faces) {y : Fin T'.numVertices → ℝ} (hy : y ∈ closedSimplex t) :
    T'.offWeight D (T'.extend y) = ∑ v ∈ D, y v := by
  show ∑ v ∈ D, (T'.homeo.symm (T'.extend (⟨y, mem_iUnion₂.2 ⟨t, ht, hy⟩⟩ :
    geometricRealization T'.complex).1)).1 v = _
  rw [T'.extend_apply, T'.homeo.symm_apply_apply]

/-- Near a point of a closed simplex coordinates of the manifold have, in those of the simplex, a
continuous derivative, which on parallel vectors is that of the composition. -/
private theorem exists_simplex_derivative {t : Finset (Fin T'.numVertices)}
    (ht : t ∈ T'.complex.faces) {y₀ : Fin T'.numVertices → ℝ} (hy₀ : y₀ ∈ closedSimplex t)
    (hV : IsOpen V) (hy₀V : T'.extend y₀ ∈ V) (hP : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ × F) 1 P V) :
    ∃ r > 0, ∃ g' : (Fin T'.numVertices → ℝ) → (Fin T'.numVertices → ℝ) →L[ℝ] ℝ × F,
      MapsTo T'.extend (closedSimplex t ∩ Metric.ball y₀ r) V ∧
      (∀ y ∈ closedSimplex t ∩ Metric.ball y₀ r,
        HasFDerivWithinAt (fun y => P (T'.extend y)) (g' y)
          (closedSimplex t ∩ Metric.ball y₀ r) y) ∧
      ContinuousWithinAt g' (closedSimplex t ∩ Metric.ball y₀ r) y₀ ∧
      ∀ y ∈ closedSimplex t ∩ Metric.ball y₀ r, ∀ w, ∑ v, w v = 0 → (∀ v ∉ t, w v = 0) →
        g' y w = mfderiv (𝓡 n) 𝓘(ℝ, ℝ × F) P (T'.extend y) (mfderivWithin
          𝓘(ℝ, Fin T'.numVertices → ℝ) (𝓡 n) T'.extend (closedSimplex t) y w) := by
  set B₀ := closedSimplex t
  let g : (Fin T'.numVertices → ℝ) → ℝ × F := fun y => P (T'.extend y)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhdsWithin_iff.1
    (((T'.contMDiffOn t ht).continuousOn y₀ hy₀).preimage_mem_nhdsWithin (hV.mem_nhds hy₀V))
  set B₁ := B₀ ∩ Metric.ball y₀ r₁
  have hB₁V : MapsTo T'.extend B₁ V := fun y hy => hball₁ ⟨hy.2, hy.1⟩
  have hy₁ : y₀ ∈ B₁ := ⟨hy₀, Metric.mem_ball_self hr₁⟩
  have hg : ContDiffOn ℝ 1 g B₁ := contMDiffOn_iff_contDiffOn.1
    (hP.comp ((T'.contMDiffOn t ht).mono inter_subset_left) hB₁V)
  obtain ⟨u', hu', -, g', hg', hc'⟩ :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt (n := (0 : WithTop ℕ∞)) (by simp)).1
      (by rw [zero_add]; exact hg y₀ hy₁)
  rw [insert_eq_of_mem hy₁] at hu'
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhdsWithin_iff.1 hu'
  set B := B₀ ∩ Metric.ball y₀ (min r₁ r₂)
  have hBu : B ⊆ u' := fun y hy => hball₂
    ⟨Metric.ball_subset_ball (min_le_right _ _) hy.2, hy.1,
      Metric.ball_subset_ball (min_le_left _ _) hy.2⟩
  have hBV : MapsTo T'.extend B V := fun y hy =>
    hB₁V ⟨hy.1, Metric.ball_subset_ball (min_le_left _ _) hy.2⟩
  have hgB : ∀ y ∈ B, HasFDerivWithinAt g (g' y) B y := fun y hy =>
    (hg' y (hBu hy)).mono hBu
  have hg'c : ContinuousWithinAt g' B y₀ := (hc'.continuousWithinAt.mono hBu)
  -- on vectors parallel to the simplex this is the derivative of the composition
  have hD : ∀ y ∈ B, ∀ w : Fin T'.numVertices → ℝ, ∑ v, w v = 0 → (∀ v ∉ t, w v = 0) → g' y w =
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ × F) P (T'.extend y)
        (mfderivWithin 𝓘(ℝ, Fin T'.numVertices → ℝ) (𝓡 n) T'.extend B₀ y w) := by
    intro y hy w hw0 hwt
    have h1 := ((((hP _ (hBV hy)).contMDiffAt (hV.mem_nhds (hBV hy))).mdifferentiableAt
      one_ne_zero).hasMFDerivAt.comp_hasMFDerivWithinAt y
        ((T'.contMDiffOn t ht y hy.1).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
      ).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt g (g' y) B₀ y :=
      (hgB y hy).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ (Metric.isOpen_ball.mem_nhds hy.2))
    exact (hasFDerivWithinAt_closedSimplex_unique hy.1 h2 h1 hw0 hwt)
  exact ⟨min r₁ r₂, lt_min hr₁ hr₂, g', hBV, hgB, hg'c, hD⟩

/-- The image of a pushed field in such coordinates. -/
private theorem mfderiv_pushField_eq {W : (Fin T'.numVertices → ℝ) → Fin T'.numVertices → ℝ}
    (hW : T'.IsParallel W) {t : Finset (Fin T'.numVertices)} (ht : t ∈ T'.complex.faces) (q : M)
    (hy : (T'.homeo.symm q).1 ∈ closedSimplex t) :
    (mfderiv (𝓡 n) 𝓘(ℝ, ℝ × F) P q (T'.pushField W q) : ℝ × F) =
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ × F) P (T'.extend (T'.homeo.symm q).1) (mfderivWithin
        𝓘(ℝ, Fin T'.numVertices → ℝ) (𝓡 n) T'.extend (closedSimplex t) (T'.homeo.symm q).1
          (W (T'.homeo.symm q).1)) := by
  have hq : T'.extend (T'.homeo.symm q).1 = q :=
    (T'.extend_apply _).trans (T'.homeo.apply_symm_apply q)
  have key : ∀ x, x = q → ∀ v : TangentSpace (𝓡 n) x, v = T'.pushField W x →
      (mfderiv (𝓡 n) 𝓘(ℝ, ℝ × F) P q (T'.pushField W q) : ℝ × F) =
        mfderiv (𝓡 n) 𝓘(ℝ, ℝ × F) P x v := by
    rintro x rfl v rfl
    rfl
  refine key _ hq _ ?_
  have e := pushField_homeo hW ht _ hy
  rw [T'.homeo.apply_symm_apply] at e
  exact (Eq.trans (hq.symm ▸ rfl) e).symm

/-- The differential of the coordinates is injective on the vectors parallel to a simplex at a
point. -/
private theorem eq_zero_of_mfderiv_eq_zero
    (hPinj : Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, ℝ × F) P q₀))
    {t : Finset (Fin T'.numVertices)} (ht : t ∈ T'.complex.faces)
    {y₀ : Fin T'.numVertices → ℝ} (hy₀ : y₀ ∈ closedSimplex t) (hy₀q : T'.extend y₀ = q₀)
    {w : Fin T'.numVertices → ℝ} (hw0 : ∑ v, w v = 0) (hwt : ∀ v ∉ t, w v = 0)
    (h : mfderiv (𝓡 n) 𝓘(ℝ, ℝ × F) P (T'.extend y₀) (mfderivWithin
      𝓘(ℝ, Fin T'.numVertices → ℝ) (𝓡 n) T'.extend (closedSimplex t) y₀ w) = 0) : w = 0 := by
  have key : ∀ q, q = q₀ → ∀ v : TangentSpace (𝓡 n) q,
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ × F) P q v = 0 → v = 0 := by
    rintro q rfl v hv
    exact hPinj (hv.trans (map_zero _).symm)
  exact T'.injective_mfderivWithin t ht y₀ hy₀ w hw0 hwt (key _ hy₀q _ h)

omit [Nonempty M] in
/-- What holds near a point in the coordinates of every closed simplex holds near the point. -/
private theorem eventually_of_forall_face {α : Type*} {l : Filter α} {p : α → M} {Q : α → Prop}
    (hp : Tendsto p l (𝓝 q₀))
    (h : ∀ t ∈ T'.complex.faces, (T'.homeo.symm q₀).1 ∈ closedSimplex t →
      ∀ᶠ z in l, (T'.homeo.symm (p z)).1 ∈ closedSimplex t → Q z) : ∀ᶠ z in l, Q z := by
  have hY : Tendsto (fun z => (T'.homeo.symm (p z)).1) l (𝓝 (T'.homeo.symm q₀).1) :=
    ((continuous_subtype_val.comp T'.homeo.symm.continuous).tendsto q₀).comp hp
  have : ∀ t : {t // t ∈ T'.complex.faces},
      ∀ᶠ z in l, (T'.homeo.symm (p z)).1 ∈ closedSimplex t.1 → Q z := fun t => by
    by_cases hy : (T'.homeo.symm q₀).1 ∈ closedSimplex t.1
    · exact h t.1 t.2 hy
    · filter_upwards [hY.eventually ((isClosed_closedSimplex t.1).isOpen_compl.mem_nhds hy)]
        with z hz hzt
      exact absurd hzt hz
  filter_upwards [eventually_all.2 this] with z hz
  obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 (T'.homeo.symm (p z)).2
  exact hz ⟨t, ht⟩ hy

omit [Nonempty M] in
private theorem isCompact_unit_directions (t D : Finset (Fin T'.numVertices)) :
    IsCompact {w : Fin T'.numVertices → ℝ |
      ‖w‖ ≤ 1 ∧ ∑ v, w v = 0 ∧ (∀ v ∉ t, w v = 0) ∧ ∑ v ∈ D, w v = 1} := by
  refine (isCompact_closedBall 0 1).of_isClosed_subset ?_ fun w hw => by simpa using hw.1
  simp only [Set.ofPred_and, ofPred_forall]
  exact (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const)))

omit [Nonempty M] in
private theorem convex_closedSimplex (t : Finset (Fin T'.numVertices)) :
    Convex ℝ (closedSimplex t) := fun p hp q hq a b ha hb hab =>
  ⟨convex_stdSimplex ℝ _ hp.1 hq.1 ha hb hab, fun w hw => by simp [hp.2 w hw, hq.2 w hw]⟩

/-- Next to a point of the subcomplex that is no vertex, in coordinates in which the subcomplex is
a graph with slope `σ` there, the scaling field grows along every unit vector that nearly gives the
offset from the graph, after correction by any slope near `σ`. -/
theorem eventually_inner_pushField_scaleOff_pos (hV : IsOpen V) (hq₀ : q₀ ∈ V)
    (hP : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ × F) 1 P V)
    (hPinj : Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, ℝ × F) P q₀))
    (hf : HasStrictDerivAt f σ (P q₀).1)
    (hgraph : ∀ q ∈ V, T'.offWeight D q = 0 → (P q).2 = f (P q).1)
    (hO₀ : T'.offWeight D q₀ = 0)
    (hedge : ∃ a b, a ≠ b ∧ (T'.homeo.symm q₀).1 a ≠ 0 ∧ (T'.homeo.symm q₀).1 b ≠ 0)
    (hL₀ : 0 ≤ L) (hL : L < 1) :
    ∀ᶠ z : M × F in 𝓝 (q₀, σ), 0 < T'.offWeight D z.1 → ∀ u : F, ∀ ρ : ℝ, ‖u‖ = 1 → 0 ≤ ρ →
      ‖(P z.1).2 - f (P z.1).1 - ρ • u‖ ≤ L * ρ →
        0 < ⟪u, (mfderiv (𝓡 n) 𝓘(ℝ, ℝ × F) P z.1 (T'.pushField (scaleOff D) z.1) : ℝ × F).2 -
          (mfderiv (𝓡 n) 𝓘(ℝ, ℝ × F) P z.1 (T'.pushField (scaleOff D) z.1) : ℝ × F).1 • z.2⟫ := by
  classical
  refine eventually_of_forall_face (T' := T') (p := Prod.fst) (continuous_fst.tendsto _)
    fun t ht hy₀ => ?_
  set y₀ := (T'.homeo.symm q₀).1
  have hy₀q : T'.extend y₀ = q₀ := (T'.extend_apply _).trans (T'.homeo.apply_symm_apply q₀)
  obtain ⟨r, hr, g', hBV, hgB, hg'c, hD⟩ :=
    exists_simplex_derivative ht hy₀ hV (hy₀q.symm ▸ hq₀) hP
  set B := closedSimplex t ∩ Metric.ball y₀ r
  let g : (Fin T'.numVertices → ℝ) → ℝ × F := fun y => P (T'.extend y)
  have hyB : y₀ ∈ B := ⟨hy₀, Metric.mem_ball_self hr⟩
  have hinj : ∀ w : Fin T'.numVertices → ℝ, ∑ v, w v = 0 → (∀ v ∉ t, w v = 0) → g' y₀ w = 0 →
      w = 0 := fun w hw0 hwt h =>
    eq_zero_of_mfderiv_eq_zero hPinj ht hy₀ hy₀q hw0 hwt ((hD y₀ hyB w hw0 hwt).symm.trans h)
  -- the transverse part of the direction from the subcomplex
  have hD₀ : ∀ v ∈ D, y₀ v = 0 := fun v hv =>
    (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hy₀.1.1 v).1 hO₀ v hv
  let Z : (Fin T'.numVertices → ℝ) → F := fun w => (g' y₀ w).2 - (g' y₀ w).1 • σ
  set K := {w : Fin T'.numVertices → ℝ |
    ‖w‖ ≤ 1 ∧ ∑ v, w v = 0 ∧ (∀ v ∉ t, w v = 0) ∧ ∑ v ∈ D, w v = 1}
  have hZ : ∀ w ∈ K, Z w ≠ 0 := by
    rintro η ⟨-, hη0, hηt, hηD⟩ hZη
    obtain ⟨a, b, hab, ha, hb⟩ := hedge
    have hat : a ∈ t := by_contra fun h => ha (hy₀.2 a h)
    have hbt : b ∈ t := by_contra fun h => hb (hy₀.2 b h)
    have haD : a ∉ D := fun h => ha (hD₀ a h)
    have hbD : b ∉ D := fun h => hb (hD₀ b h)
    set e₀ : (Fin T'.numVertices → ℝ) := Pi.single a 1 - Pi.single b 1 with he₀
    have he0 : ∑ v, e₀ v = 0 := by simp [e₀]
    have het : ∀ v ∉ t, e₀ v = 0 := fun v hv => by
      simp [e₀, show v ≠ a from fun h => hv (h ▸ hat), show v ≠ b from fun h => hv (h ▸ hbt)]
    have heD : ∑ v ∈ D, e₀ v = 0 := by simp [e₀, haD, hbD]
    have hcurve : ∀ᶠ s : ℝ in 𝓝 0, y₀ + s • e₀ ∈ B := by
      have hc : Continuous fun s : ℝ => y₀ + s • e₀ := by fun_prop
      have hpa : 0 < y₀ a := (hy₀.1.1 a).lt_of_ne' ha
      have hpb : 0 < y₀ b := (hy₀.1.1 b).lt_of_ne' hb
      filter_upwards [hc.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
          (show y₀ + (0 : ℝ) • e₀ ∈ Metric.ball y₀ (r) by simpa using hyB.2)),
        ((continuous_apply a).comp hc).continuousAt.preimage_mem_nhds (Ioi_mem_nhds
          (show (0 : ℝ) < (y₀ + (0 : ℝ) • e₀) a by simpa using hpa)),
        ((continuous_apply b).comp hc).continuousAt.preimage_mem_nhds (Ioi_mem_nhds
          (show (0 : ℝ) < (y₀ + (0 : ℝ) • e₀) b by simpa using hpb))] with s hs hsa hsb
      refine ⟨⟨⟨fun v => ?_, ?_⟩, fun v hv => by simp [hy₀.2 v hv, het v hv]⟩, hs⟩
      · rcases eq_or_ne v a with rfl | hva
        · exact (mem_Ioi.1 hsa).le
        rcases eq_or_ne v b with rfl | hvb
        · exact (mem_Ioi.1 hsb).le
        simpa [e₀, hva, hvb] using hy₀.1.1 v
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum, he0, hy₀.1.2]
    have hg0 : HasDerivAt (fun s : ℝ => g (y₀ + s • e₀)) (g' y₀ e₀) 0 := by
      have hline : HasDerivWithinAt (fun s : ℝ => y₀ + s • e₀) e₀ {s | y₀ + s • e₀ ∈ B} 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add y₀).hasDerivWithinAt
      have h1 := HasFDerivWithinAt.comp_hasDerivWithinAt 0
        (by simpa using hgB y₀ hyB : HasFDerivWithinAt g (g' y₀) B (y₀ + (0 : ℝ) • e₀)) hline
        fun s hs => hs
      exact h1.hasDerivAt hcurve
    have he₀Z : (g' y₀ e₀).2 = (g' y₀ e₀).1 • σ := by
      have h2 : HasDerivAt (fun s : ℝ => (g (y₀ + s • e₀)).2) (g' y₀ e₀).2 0 :=
        (ContinuousLinearMap.snd ℝ ℝ F).hasFDerivAt.comp_hasDerivAt 0 hg0
      have h1 : HasDerivAt (fun s : ℝ => (g (y₀ + s • e₀)).1) (g' y₀ e₀).1 0 :=
        (ContinuousLinearMap.fst ℝ ℝ F).hasFDerivAt.comp_hasDerivAt 0 hg0
      have h3 : HasDerivAt (fun s : ℝ => f (g (y₀ + s • e₀)).1) ((g' y₀ e₀).1 • σ) 0 :=
        HasDerivAt.scomp (0 : ℝ) (by simpa [g, hy₀q] using hf.hasDerivAt) h1
      refine h2.unique (h3.congr_of_eventuallyEq ?_)
      filter_upwards [hcurve] with s hs
      refine hgraph _ (hBV hs) ((offWeight_extend ht hs.1).trans ?_)
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, heD, Finset.sum_eq_zero hD₀]
    have hηZ : (g' y₀ η).2 = (g' y₀ η).1 • σ := sub_eq_zero.1 hZη
    have hw := hinj ((g' y₀ e₀).1 • η - (g' y₀ η).1 • e₀)
      (by simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hη0, he0])
      (fun v hv => by simp [hηt v hv, het v hv]) (by
        rw [map_sub, map_smul, map_smul]
        refine Prod.ext ?_ ?_
        · simp; ring
        · simp [hηZ, he₀Z, smul_smul, mul_comm])
    have hβ : (g' y₀ e₀).1 = 0 := by
      have := congrArg (fun w : (Fin T'.numVertices → ℝ) => ∑ v ∈ D, w v) hw
      simpa [Finset.sum_sub_distrib, ← Finset.mul_sum, hηD, heD] using this
    have he := hinj e₀ he0 het (Prod.ext hβ (by simpa [hβ] using he₀Z))
    simpa [e₀, hab] using congrFun he a
  have hK : IsCompact K := isCompact_unit_directions t D
  obtain ⟨c, hc, hcZ⟩ : ∃ c > 0, ∀ w ∈ K, c ≤ ‖Z w‖ := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun w hw => absurd hw (by simp [h])⟩
    obtain ⟨w₀, hw₀, hmin⟩ := hK.exists_isMinOn h
      (show Continuous fun w => ‖Z w‖ by fun_prop).continuousOn
    exact ⟨_, norm_pos_iff.2 (hZ w₀ hw₀), fun w hw => hmin hw⟩
  have hgy₀ : HasStrictDerivAt f σ (g y₀).1 := by simpa [g, hy₀q] using hf
  have key := eventually_inner_pos_of_transverse ((convex_closedSimplex t).inter (convex_ball y₀ r))
    hgB hg'c hyB hgy₀ hc one_pos hL₀ hL
  have hl : Tendsto (fun y : Fin T'.numVertices → ℝ => ∑ v ∈ D, y v) (𝓝 y₀) (𝓝 0) :=
    (continuous_finsetSum _ fun v _ => continuous_apply v).tendsto' _ _ (Finset.sum_eq_zero hD₀)
  have h1 : Tendsto (fun z : M × F => (T'.homeo.symm z.1).1) (𝓝 (q₀, σ)) (𝓝 y₀) :=
    ((continuous_subtype_val.comp T'.homeo.symm.continuous).comp continuous_fst).tendsto' _ _ rfl
  have hΦ := (((tendsto_scaleFoot hD₀).comp h1).prodMk_nhds (hl.comp h1)).prodMk_nhds
    (continuous_snd.tendsto (q₀, σ))
  filter_upwards [hΦ.eventually key, h1.eventually (Metric.isOpen_ball.mem_nhds hyB.2),
    h1.eventually ((tendsto_scaleFoot hD₀).eventually (Metric.isOpen_ball.mem_nhds hyB.2)),
    h1.eventually (hl.eventually (Iio_mem_nhds one_pos))]
    with ⟨q, m⟩ hkey hyball hπball hl1 hy hO u ρ hu hρ hoffset
  simp only [Function.comp_apply] at hkey hyball hπball hl1 hy hO hoffset ⊢
  set y := (T'.homeo.symm q).1
  have hl0 : 0 < ∑ v ∈ D, y v := hO
  obtain ⟨hπt, hπD, η, hπη, hS, hη1, hη0, hηt, hηD⟩ := exists_scaleFoot_add_smul hy hl0 hl1
  have hπB : scaleFoot D y ∈ B := ⟨hπt, hπball⟩
  have hqy : T'.extend y = q := (T'.extend_apply _).trans (T'.homeo.apply_symm_apply q)
  have := hkey η hη1 (hcZ η ⟨hη1, hη0, hηt, hηD⟩) hl0 hπB
    (hπη.symm ▸ (⟨hy, hyball⟩ : y ∈ B))
    (hgraph _ (hBV hπB) ((offWeight_extend ht hπB.1).trans hπD)) u ρ hu hρ
    (by rw [hπη]; simpa [g, hqy] using hoffset)
  rw [hπη] at this
  rw [mfderiv_pushField_eq (T'.isParallel_scaleOff D) ht q hy,
    ← hD y ⟨hy, hyball⟩ _ ((T'.isParallel_scaleOff D) t ht y hy).1
      (fun v hv => ((T'.isParallel_scaleOff D) t ht y hy).2 v (hy.2 v hv)),
    hS, map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_smul _ ((g' y η).1), ← smul_sub, real_inner_smul_right]
  exact mul_pos (mul_pos hl0 (sub_pos.2 hl1)) this

/-- Next to any point of the subcomplex, in coordinates in which it is the graph of a Lipschitz
function, the scaling field is not opposite to a field that, keeping the first coordinate, leaves
the graph. -/
theorem eventually_segment_radial_scaleOff_ne_zero (hV : IsOpen V) (hq₀ : q₀ ∈ V)
    (hP : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ × F) 1 P V)
    (hPinj : Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, ℝ × F) P q₀)) {K : NNReal}
    (hf : LipschitzWith K f)
    (hgraph : ∀ q ∈ V, T'.offWeight D q = 0 → (P q).2 = f (P q).1)
    (hO₀ : T'.offWeight D q₀ = 0) (hL₀ : 0 ≤ L) (hL : L < 1)
    {R : ∀ q : M, TangentSpace (𝓡 n) q}
    (hframe : ∀ q ∈ V, 0 < T'.offWeight D q → ∃ u : F, ∃ ρ : ℝ, ‖u‖ = 1 ∧ 0 ≤ ρ ∧
      ‖(P q).2 - f (P q).1 - ρ • u‖ ≤ L * ρ ∧
      (mfderiv (𝓡 n) 𝓘(ℝ, ℝ × F) P q (R q) : ℝ × F).1 = 0 ∧
      0 < ⟪u, (mfderiv (𝓡 n) 𝓘(ℝ, ℝ × F) P q (R q) : ℝ × F).2⟫) :
    ∀ᶠ q in 𝓝[{q | 0 < T'.offWeight D q}] q₀, ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • R q + s • T'.pushField (scaleOff D) q ≠ 0 := by
  classical
  refine eventually_of_forall_face (T' := T') (p := id)
    (tendsto_id.mono_left nhdsWithin_le_nhds) fun t ht hy₀ => ?_
  set y₀ := (T'.homeo.symm q₀).1
  have hy₀q : T'.extend y₀ = q₀ := (T'.extend_apply _).trans (T'.homeo.apply_symm_apply q₀)
  obtain ⟨r, hr, g', hBV, hgB, hg'c, hD⟩ :=
    exists_simplex_derivative ht hy₀ hV (hy₀q.symm ▸ hq₀) hP
  set B := closedSimplex t ∩ Metric.ball y₀ r
  have hyB : y₀ ∈ B := ⟨hy₀, Metric.mem_ball_self hr⟩
  have hD₀ : ∀ v ∈ D, y₀ v = 0 := fun v hv =>
    (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hy₀.1.1 v).1 hO₀ v hv
  set K' := {w : Fin T'.numVertices → ℝ |
    ‖w‖ ≤ 1 ∧ ∑ v, w v = 0 ∧ (∀ v ∉ t, w v = 0) ∧ ∑ v ∈ D, w v = 1}
  obtain ⟨c, hc, hcg⟩ : ∃ c > 0, ∀ w ∈ K', c ≤ ‖g' y₀ w‖ := by
    have hK : IsCompact K' := isCompact_unit_directions t D
    rcases K'.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun w hw => absurd hw (by simp [h])⟩
    obtain ⟨w₀, ⟨-, hw0, hwt, hwD⟩, hmin⟩ := hK.exists_isMinOn h
      (show Continuous fun w => ‖g' y₀ w‖ by fun_prop).continuousOn
    refine ⟨_, norm_pos_iff.2 fun h0 => ?_, fun w hw => hmin hw⟩
    have := eq_zero_of_mfderiv_eq_zero hPinj ht hy₀ hy₀q hw0 hwt
      ((hD y₀ hyB w₀ hw0 hwt).symm.trans h0)
    simp [this] at hwD
  have key := eventually_inner_pos_of_segment_from_graph (π₀ := y₀)
    ((convex_closedSimplex t).inter (convex_ball y₀ r)) hgB hg'c hf hc one_pos hL₀ hL
  have hl : Tendsto (fun y : Fin T'.numVertices → ℝ => ∑ v ∈ D, y v) (𝓝 y₀) (𝓝 0) :=
    (continuous_finsetSum _ fun v _ => continuous_apply v).tendsto' _ _ (Finset.sum_eq_zero hD₀)
  have h1 : Tendsto (fun q : M => (T'.homeo.symm q).1)
      (𝓝[{q | 0 < T'.offWeight D q}] q₀) (𝓝 y₀) :=
    ((continuous_subtype_val.comp T'.homeo.symm.continuous).tendsto' _ _ rfl).mono_left
      nhdsWithin_le_nhds
  have hΦ := ((tendsto_scaleFoot hD₀).comp h1).prodMk_nhds (hl.comp h1)
  filter_upwards [hΦ.eventually key, h1.eventually (Metric.isOpen_ball.mem_nhds hyB.2),
    h1.eventually ((tendsto_scaleFoot hD₀).eventually (Metric.isOpen_ball.mem_nhds hyB.2)),
    h1.eventually (hl.eventually (Iio_mem_nhds one_pos)), self_mem_nhdsWithin]
    with q hkey hyball hπball hl1 hO hy s hs h0
  simp only [Function.comp_apply, id_eq] at hkey hyball hπball hl1 hy
  set y := (T'.homeo.symm q).1
  have hl0 : 0 < ∑ v ∈ D, y v := hO
  obtain ⟨hπt, hπD, η, hπη, hS, hη1, hη0, hηt, hηD⟩ := exists_scaleFoot_add_smul hy hl0 hl1
  have hπB : scaleFoot D y ∈ B := ⟨hπt, hπball⟩
  have hqy : T'.extend y = q := (T'.extend_apply _).trans (T'.homeo.apply_symm_apply q)
  obtain ⟨u, ρ, hu, hρ, hoffset, hR1, hR2⟩ := hframe q (hqy ▸ hBV ⟨hy, hyball⟩) hO
  have hpos := (hkey η hη1 (hcg η ⟨hη1, hη0, hηt, hηD⟩) hl0 hπB
    (hπη.symm ▸ (⟨hy, hyball⟩ : y ∈ B))
    (hgraph _ (hBV hπB) ((offWeight_extend ht hπB.1).trans hπD)) u ρ hu hρ
    (by rw [hπη]; simpa [hqy] using hoffset)).1
  rw [hπη] at hpos
  let dP : TangentSpace (𝓡 n) q →L[ℝ] ℝ × F := mfderiv (𝓡 n) 𝓘(ℝ, ℝ × F) P q
  have hdS : dP (T'.pushField (scaleOff D) q) =
      ((∑ v ∈ D, y v) * (1 - ∑ v ∈ D, y v)) • g' y η := by
    show (mfderiv (𝓡 n) 𝓘(ℝ, ℝ × F) P q (T'.pushField (scaleOff D) q) : ℝ × F) = _
    rw [mfderiv_pushField_eq (T'.isParallel_scaleOff D) ht q hy,
      ← hD y ⟨hy, hyball⟩ _ ((T'.isParallel_scaleOff D) t ht y hy).1
        (fun v hv => ((T'.isParallel_scaleOff D) t ht y hy).2 v (hy.2 v hv)), hS, map_smul]
  have e := congrArg dP h0
  rw [map_add, map_smul, map_smul, map_zero, hdS] at e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg (fun v : ℝ × F => ⟪u, v.2⟫) e
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero,
    show (dP (R q)).1 = 0 from hR1, mul_zero, zero_add, mul_eq_zero] at e1
  simp only [Prod.snd_add, Prod.smul_snd, inner_add_right, real_inner_smul_right, Prod.snd_zero,
    inner_zero_right] at e2
  replace hR2 : 0 < ⟪u, (dP (R q)).2⟫ := hR2
  rcases hs.1.eq_or_lt with rfl | hs0
  · simp at e2
    linarith
  rcases e1 with h | h | h
  · exact absurd h hs0.ne'
  · rcases h with h | h <;> linarith
  · nlinarith [mul_pos hs0 (mul_pos (mul_pos hl0 (sub_pos.2 hl1)) (hpos h)),
      mul_nonneg (sub_nonneg.2 hs.2) hR2.le]

/-- Next to a point of the subcomplex that is no vertex, in coordinates in which the subcomplex is
a graph with slope `σ` there, no convex combination of the collar fields vanishes if, in them, the
first is nonzero and has a slope near `σ` along which the second leaves the graph. -/
theorem eventually_collar_combination_ne_zero (hV : IsOpen V) (hq₀ : q₀ ∈ V)
    (hP : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ × F) 1 P V)
    (hPinj : Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, ℝ × F) P q₀))
    (hf : HasStrictDerivAt f σ (P q₀).1)
    (hgraph : ∀ q ∈ V, T'.offWeight D q = 0 → (P q).2 = f (P q).1)
    (hO₀ : T'.offWeight D q₀ = 0)
    (hedge : ∃ a b, a ≠ b ∧ (T'.homeo.symm q₀).1 a ≠ 0 ∧ (T'.homeo.symm q₀).1 b ≠ 0)
    (hL₀ : 0 ≤ L) (hL : L < 1) {b R : ∀ q : M, TangentSpace (𝓡 n) q} {A : Set M} {m : M → F}
    (hm : Tendsto m (𝓝[A ∩ {q | 0 < T'.offWeight D q}] q₀) (𝓝 σ))
    (hframe : ∀ q ∈ A ∩ V, 0 < T'.offWeight D q → b q ≠ 0 ∧ ∃ u : F, ∃ ρ : ℝ, ‖u‖ = 1 ∧ 0 ≤ ρ ∧
      ‖(P q).2 - f (P q).1 - ρ • u‖ ≤ L * ρ ∧
      ⟪u, (mfderiv (𝓡 n) 𝓘(ℝ, ℝ × F) P q (b q) : ℝ × F).2 -
        (mfderiv (𝓡 n) 𝓘(ℝ, ℝ × F) P q (b q) : ℝ × F).1 • m q⟫ = 0 ∧
      0 < ⟪u, (mfderiv (𝓡 n) 𝓘(ℝ, ℝ × F) P q (R q) : ℝ × F).2 -
        (mfderiv (𝓡 n) 𝓘(ℝ, ℝ × F) P q (R q) : ℝ × F).1 • m q⟫) :
    ∀ᶠ q in 𝓝[A ∩ {q | 0 < T'.offWeight D q}] q₀, ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • ((1 - r) • b q + r • R q) + s • T'.pushField (scaleOff D) q ≠ 0 := by
  have h := eventually_inner_pushField_scaleOff_pos hV hq₀ hP hPinj hf hgraph hO₀ hedge hL₀ hL
  filter_upwards [
    (((tendsto_id (α := M)).mono_left nhdsWithin_le_nhds).prodMk_nhds hm).eventually h,
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hq₀)]
    with q hq hqA hqV r hr s hs h0
  obtain ⟨hb, u, ρ, hu, hρ, hoffset, hφb, hφR⟩ := hframe q ⟨hqA.1, hqV⟩ hqA.2
  let dP : TangentSpace (𝓡 n) q →L[ℝ] ℝ × F := mfderiv (𝓡 n) 𝓘(ℝ, ℝ × F) P q
  let φ : TangentSpace (𝓡 n) q → ℝ := fun v => ⟪u, (dP v).2 - (dP v).1 • m q⟫
  have hφS : 0 < φ (T'.pushField (scaleOff D) q) := hq hqA.2 u ρ hu hρ hoffset
  replace hφR : 0 < φ (R q) := hφR
  have hφ : ∀ (a : ℝ) v w, φ (a • v + w) = a * φ v + φ w := fun a v w => by
    simp only [φ, map_add, map_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, inner_sub_right, inner_add_right, real_inner_smul_right]
    ring
  have hφ0 : φ 0 = 0 := by simp [φ]
  have e := congrArg φ h0
  rw [hφ, show s • T'.pushField (scaleOff D) q = s • T'.pushField (scaleOff D) q + 0 by simp,
    hφ, hφ, show r • R q = r • R q + 0 by simp, hφ, hφ0] at e
  change (1 - s) * ((1 - r) * φ (b q) + (r * φ (R q) + 0)) + (s * φ _ + 0) = 0 at e
  rw [show φ (b q) = 0 from hφb] at e
  have h1 : 0 ≤ (1 - s) * (r * φ (R q)) :=
    mul_nonneg (sub_nonneg.2 hs.2) (mul_nonneg hr.1 hφR.le)
  have hs0 : s = 0 := by
    rcases hs.1.eq_or_lt with h | h
    · exact h.symm
    · nlinarith [mul_pos h hφS]
  subst hs0
  have hr0 : r = 0 := by
    rcases hr.1.eq_or_lt with h | h
    · exact h.symm
    · nlinarith [mul_pos h hφR]
  subst hr0
  exact hb (by simpa using h0)

omit [Nonempty M] in
/-- If next to every point of a closed set on the subcomplex no combination of the collar fields
vanishes, then none does on the set near the subcomplex. -/
theorem exists_width_collar_combination_ne_zero [CompactSpace M] [T2Space M] {A : Set M}
    (hA : IsClosed A) {Q : M → Prop}
    (h : ∀ q₀ ∈ A, T'.offWeight D q₀ = 0 →
      ∀ᶠ q in 𝓝[A ∩ {q | 0 < T'.offWeight D q}] q₀, Q q) :
    ∃ δ > 0, ∀ q ∈ A, 0 < T'.offWeight D q → T'.offWeight D q < δ → Q q := by
  set O := T'.offWeight D
  have hO : ∀ q, 0 ≤ O q := fun q => Finset.sum_nonneg fun v _ => by
    obtain ⟨t, -, hy⟩ := mem_iUnion₂.1 (T'.homeo.symm q).2
    exact hy.1.1 v
  set U := interior {q | q ∈ A → 0 < O q → Q q}
  have hU : ∀ q ∈ A, O q = 0 → q ∈ U := fun q hq h0 => mem_interior_iff_mem_nhds.2 (by
    filter_upwards [eventually_nhdsWithin_iff.1 (h q hq h0)] with x hx hxA hx0
    exact hx ⟨hxA, hx0⟩)
  have hUQ : ∀ q ∈ U, q ∈ A → 0 < O q → Q q := fun q hq =>
    (interior_subset (s := {q | q ∈ A → 0 < O q → Q q}) hq :)
  rcases (A \ U).eq_empty_or_nonempty with he | he
  · exact ⟨1, one_pos, fun q hq h0 _ => hUQ q (by_contra fun hqU =>
      (he ▸ (⟨hq, hqU⟩ : q ∈ A \ U) : q ∈ (∅ : Set M))) hq h0⟩
  obtain ⟨q₀, hq₀, hmin⟩ := (hA.sdiff isOpen_interior).isCompact.exists_isMinOn he
    (continuous_offWeight D).continuousOn
  exact ⟨O q₀, (hO q₀).lt_of_ne' fun h0 => hq₀.2 (hU q₀ hq₀.1 h0), fun q hq h0 hlt =>
    hUQ q (by_contra fun hqU => not_le.2 hlt (hmin (⟨hq, hqU⟩ : q ∈ A \ U))) hq h0⟩

end Canon.SmoothTriangulation

end
