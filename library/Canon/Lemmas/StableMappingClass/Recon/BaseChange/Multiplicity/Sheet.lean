/-
The test germ at a transversal point.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.BaseChange
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.ChartOf
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Coordinates
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Counts
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Isotopy
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.OrientationIntegral
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Point
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.SheetTest
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Vertical

/-!
# The test germ at a transversal point

Near a transversal point of the fibre product of `f` and `g` linear coordinates give a sheet: the
product of the two spaces near the point is covered, branched by the groups, by a normal slice
times the intersection.  The class of the graph of `g` has on the slice the value of a vertical
slice, the order of the group of the target, so the point cocycle of the intersection is a test
germ of the piece with unit scalar.

Route: slices meeting the translates of the graph only at the origin are isotopic; the class of
the graph has integral one on a vertical slice; `exists_test_of_sheet` does the rest.

## Main results

* `TransversalPoint.exists_slice_value`: the value on a normal slice.
* `TransversalPoint.exists_test`, `TransversalPoint.hasUnitTest`: the test.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology Metric
open ModuliIntersectionData (IsPushforward IsAffineSimplex IsPositiveSimplexAtZero CountsPoint)
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

/-- The boundary of a simplex lies where its faces lie. -/
theorem boundary_single_mem_of_faces {X : Type u} [TopologicalSpace X] {A : Set X} :
    ∀ {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌),
      (∀ w : stdSimplex ℝ (Fin (n + 1)), (∃ i, w i = 0) → SingularSimplex.toMap σ w ∈ A) →
        singularChainBoundary X n (Finsupp.single σ 1) ∈ singularChainsIn X A (n - 1) := by
  intro n σ h
  cases n with
  | zero =>
    rw [show singularChainBoundary X 0 (Finsupp.single σ 1) = 0 from rfl]
    exact Submodule.zero_mem _
  | succ n =>
    rw [singularChainBoundary_single_succ]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) 1)
    rw [SingularSimplex.δ_eq_reindex, SingularSimplex.reindex, SingularSimplex.toMap_ofMap]
    exact h _ ⟨i, SingularKan.map_succAbove_apply_self i t⟩

/-- The open images of balls in a chart of a given dimension. -/
theorem isOpenMap_chart_comp {W : Type u} [TopologicalSpace W] {d d' : ℕ} (h : d = d')
    (c : OrbifoldChart d W) {Φ : (Fin d' → ℂ) → (Fin d → ℂ)} (hΦ : ContinuousOn Φ (ball 0 1))
    (hi : InjOn Φ (ball 0 1)) (hs : MapsTo Φ (ball 0 1) c.source) :
    IsOpenMap fun b : ball (0 : Fin d' → ℂ) 1 => c.toFun (Φ b) := fun U hU => by
  subst h
  rw [show (fun b : ball (0 : Fin d → ℂ) 1 => c.toFun (Φ b)) = c.toFun ∘ Φ ∘ Subtype.val from rfl,
    image_comp, image_comp]
  refine c.isOpen_image _ (image_subset_iff.2 fun v hv => hs ?_)
    (Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (isOpen_ball.isOpenMap_subtype_val U hU)
      (hΦ.mono ?_) (hi.mono ?_))
  · obtain ⟨b, -, rfl⟩ := hv
    exact b.2
  all_goals exact Subtype.coe_image_subset _ _

/-- The centre of a compatible chart counts with the order of its group, in any dimension. -/
theorem countsPoint_chart {W : Type u} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    {d d' : ℕ} (hdd : d = d') {weight : W → ℕ} {chart : W → OrbifoldChart d W}
    (h : IsOrbifoldAtlas weight chart) {c : OrbifoldChart d W} (hc : c.IsChartOf weight chart)
    {Φ : (Fin d' → ℂ) → (Fin d → ℂ)} (hΦ : DifferentiableOn ℂ Φ (ball 0 1))
    (hi : InjOn Φ (ball 0 1)) (hs : MapsTo Φ (ball 0 1) c.source) (hΦ0 : Φ 0 = 0) :
    CountsPoint (fun b : ball (0 : Fin d' → ℂ) 1 => c.toFun (Φ b)) (Nat.card c.G) h.integral := by
  subst hdd
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hφ : IsOpenEmbedding fun b : ball (0 : Fin 0 → ℂ) 1 => c.toFun (Φ b) :=
      IsOpenEmbedding.of_continuous_injective_isOpenMap
        (c.continuousOn.comp hΦ.continuousOn hs).domRestrict
        (fun a b _ => Subsingleton.elim a b) (isOpenMap_chart_comp rfl c hΦ.continuousOn hi hs)
    have hcard : weight (c.toFun (Φ 0)) = Nat.card c.G := by
      rw [hc.weight_eq _ (hs (mem_ball_self one_pos)), hΦ0]
      exact Nat.card_congr (Equiv.subtypeUnivEquiv fun γ => map_zero (c.act γ))
    rw [← hcard]
    refine h.countsPoint_integral hφ isOpen_ball (mem_ball_self one_pos) Subset.rfl
      (f := fun _ => 0) (differentiableOn_const _) (fun _ _ => (chart _).zero_mem) fun b hb => ?_
    rw [h.apply_zero]
    exact congrArg (fun v => c.toFun (Φ v)) (Subsingleton.elim _ _)
  · exact countsPoint_integral_chart h hd.ne' hc hΦ hi hs hΦ0

section Coordinates

variable {G : Type*} [Group G] {dY m : ℕ} {A B : Submodule ℂ (Fin dY → ℂ)}
  (act : G →* ((Fin dY → ℂ) ≃L[ℂ] (Fin dY → ℂ))) (ι : (Fin m → ℂ) →L[ℂ] (Fin dY → ℂ))
  (ν : (Fin dY → ℂ) →L[ℂ] (Fin dY → ℂ) × B)

/-- The first coordinates of a sheet: a normal slice. -/
abbrev sheetNormal (dY m : ℕ) : (Fin (dY + m) → ℂ) →L[ℂ] (Fin dY → ℂ) :=
  (ContinuousLinearMap.fst ℂ (Fin dY → ℂ) (Fin m → ℂ)).comp
    (splitCoord dY m : _ →L[ℂ] (Fin dY → ℂ) × (Fin m → ℂ))

/-- The last coordinates of a sheet: the intersection. -/
abbrev sheetAlong (dY m : ℕ) : (Fin (dY + m) → ℂ) →L[ℂ] (Fin m → ℂ) :=
  (ContinuousLinearMap.snd ℂ (Fin dY → ℂ) (Fin m → ℂ)).comp
    (splitCoord dY m : _ →L[ℂ] (Fin dY → ℂ) × (Fin m → ℂ))

/-- The vector of the sheet in the first space. -/
abbrev sheetLeft : (Fin (dY + m) → ℂ) →L[ℂ] (Fin dY → ℂ) :=
  ((ContinuousLinearMap.fst ℂ (Fin dY → ℂ) B).comp ν).comp (sheetNormal dY m) +
    ι.comp (sheetAlong dY m)

/-- The vector of the sheet in the second space. -/
abbrev sheetRight : (Fin (dY + m) → ℂ) →L[ℂ] (Fin dY → ℂ) :=
  ((B.subtypeL.comp (ContinuousLinearMap.snd ℂ (Fin dY → ℂ) B)).comp ν).comp (sheetNormal dY m) +
    ι.comp (sheetAlong dY m)

variable {act ι ν}

/-- An invariant retraction reads the last coordinates. -/
theorem retraction_sheetLeft {R : (Fin dY → ℂ) →L[ℂ] (Fin m → ℂ)} (hRι : ∀ i, R (ι i) = i)
    (hRν : ∀ n, R (ν n).1 = 0) (v : Fin (dY + m) → ℂ) :
    R (sheetLeft ι ν v) = sheetAlong dY m v := by
  simp [map_add, hRν, hRι]

/-- Only on the axis are the two vectors translates of one another. -/
theorem sheetNormal_eq_zero_of_act (hν : ∀ γ n, (ν n).1 = act γ (ν n).2 → n = 0)
    (hinv : ∀ γ i, act γ (ι i) = ι i) {γ : G} {v : Fin (dY + m) → ℂ}
    (h : act γ (sheetRight ι ν v) = sheetLeft ι ν v) : sheetNormal dY m v = 0 := by
  simp only [add_apply, ContinuousLinearMap.comp_apply, map_add, hinv, add_left_inj] at h
  exact hν γ _ h.symm

/-- The two vectors determine the coordinates. -/
theorem eq_of_sheetLeft_sheetRight_eq {R : (Fin dY → ℂ) →L[ℂ] (Fin m → ℂ)}
    (hRι : ∀ i, R (ι i) = i) (hRν : ∀ n, R (ν n).1 = 0)
    (hν : ∀ γ n, (ν n).1 = act γ (ν n).2 → n = 0) {v v' : Fin (dY + m) → ℂ}
    (ha : sheetLeft ι ν v = sheetLeft ι ν v') (hb : sheetRight ι ν v = sheetRight ι ν v') :
    v = v' := by
  have hi : sheetAlong dY m v = sheetAlong dY m v' := by
    rw [← retraction_sheetLeft hRι hRν, ha, retraction_sheetLeft hRι hRν]
  change (ν (sheetNormal dY m v)).1 + ι (sheetAlong dY m v) =
    (ν (sheetNormal dY m v')).1 + ι (sheetAlong dY m v') at ha
  change ((ν (sheetNormal dY m v)).2 : Fin dY → ℂ) + ι (sheetAlong dY m v) =
    ((ν (sheetNormal dY m v')).2 : Fin dY → ℂ) + ι (sheetAlong dY m v') at hb
  rw [hi, add_left_inj] at ha hb
  have hfst : sheetNormal dY m v = sheetNormal dY m v' := sub_eq_zero.1 (hν 1 _ (by
    rw [map_sub, Prod.fst_sub, Prod.snd_sub, Submodule.coe_sub, map_one, ha, hb, sub_self,
      sub_self]
    rfl))
  exact (splitCoord dY m).injective (Prod.ext hfst hi)

end Coordinates

variable {X Y P Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  [TopologicalSpace Z] {dX dY dP m : ℕ} {wX : X → ℕ} {chartX : X → OrbifoldChart dX X}
  {wY : Y → ℕ} {chartY : Y → OrbifoldChart dY Y} {wP : P → ℕ} {chartP : P → OrbifoldChart dP P}
  {wZ : Z → ℕ} {chartZ : Z → OrbifoldChart m Z} {f : C(X, Y)} {g : C(P, Y)} {q : C(Z, X)}
  {η : C(Z, P)} {z : Z}

namespace TransversalPoint

variable (T : TransversalPoint wX chartX wY chartY wP chartP wZ chartZ f g q η z)

include T in
/-- The dimensions add up. -/
theorem dim_eq : dX + dP = dY + m := by
  have h := T.sup_act 1
  rw [map_one, show (1 : (Fin dY → ℂ) ≃L[ℂ] (Fin dY → ℂ)).toLinearEquiv.toLinearMap =
    LinearMap.id from rfl, Submodule.map_id] at h
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq T.A T.B
  rw [h, finrank_top, T.finrank_inf, T.finrank_A, T.finrank_B, Module.finrank_fin_fun] at h1
  exact h1.symm

/-- A small closed ball of pairs of vectors lies in the neighbourhood of the point. -/
theorem exists_radius : ∃ r > 0, ∀ v : (Fin dY → ℂ) × T.B, ‖v‖ ≤ r →
    v.1 ∈ T.nhd ∧ (v.2 : Fin dY → ℂ) ∈ T.nhd := by
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 T.isOpen_nhd 0 T.zero_mem
  refine ⟨r / 2, half_pos hr, fun v hv => ⟨h ?_, h ?_⟩⟩ <;> rw [mem_ball_zero_iff]
  · exact lt_of_le_of_lt ((norm_fst_le v).trans hv) (half_lt_self hr)
  · exact lt_of_le_of_lt ((norm_snd_le v).trans hv) (half_lt_self hr)

/-- The point of the product read from a pair of vectors. -/
abbrev point (v : (Fin dY → ℂ) × (Fin dY → ℂ)) : X × P :=
  (T.cX.toFun (T.toX v.1), T.cP.toFun (T.toP v.2))

/-- It is continuous near the origin. -/
theorem continuousOn_point : ContinuousOn T.point (T.nhd ×ˢ T.nhd) :=
  (T.cX.continuousOn.comp T.differentiableOn_toX.continuousOn T.mapsTo_toX).prodMap
    (T.cP.continuousOn.comp T.differentiableOn_toP.continuousOn T.mapsTo_toP)

/-- The fibre product on pairs: the vectors are translates of one another. -/
theorem point_mem_fibreSet_iff {a b : Fin dY → ℂ} (ha : a ∈ T.nhd) (haA : a ∈ T.A)
    (hb : b ∈ T.nhd) (hbB : b ∈ T.B) :
    T.point (a, b) ∈ fibreSet g f ↔ ∃ γ, T.cY.act γ b = a := by
  show f _ = g _ ↔ _
  rw [T.map_toX _ ha haA, T.map_toP _ hb hbB, eq_comm,
    T.cY.eq_iff _ (T.nhd_subset hb) _ (T.nhd_subset ha)]

/-- Pairs read as one point have translated first vectors. -/
theorem exists_act_of_point_eq {a b a' b' : Fin dY → ℂ} (ha : a ∈ T.nhd) (haA : a ∈ T.A)
    (ha' : a' ∈ T.nhd) (haA' : a' ∈ T.A) (h : T.point (a, b) = T.point (a', b')) :
    ∃ γ, T.cY.act γ a = a' := by
  have hf := congrArg (fun x : X × P => f x.1) h
  rw [T.map_toX _ ha haA, T.map_toX _ ha' haA'] at hf
  exact (T.cY.eq_iff _ (T.nhd_subset ha) _ (T.nhd_subset ha')).1 hf

/-- A pair of vectors in the product of the two charts. -/
abbrev productCoord (v : (Fin dY → ℂ) × (Fin dY → ℂ)) : Fin (dX + dP) → ℂ :=
  (splitCoord dX dP).symm (T.toX v.1, T.toP v.2)

/-- The chart of the product reads the point. -/
theorem chart_productCoord (v : (Fin dY → ℂ) × (Fin dY → ℂ)) :
    (T.cX.prod T.cP).toFun (T.productCoord v) = T.point v := by
  simp [OrbifoldChart.prod, productCoord, point]

/-- The coordinates are holomorphic. -/
theorem differentiableOn_productCoord :
    DifferentiableOn ℂ T.productCoord (T.nhd ×ˢ T.nhd) :=
  (splitCoord dX dP).symm.differentiable.comp_differentiableOn
    ((T.differentiableOn_toX.comp differentiableOn_fst fun _ hv => hv.1).prodMk
      (T.differentiableOn_toP.comp differentiableOn_snd fun _ hv => hv.2))

/-- They stay in the chart. -/
theorem mapsTo_productCoord :
    MapsTo T.productCoord (T.nhd ×ˢ T.nhd) (T.cX.prod T.cP).source := fun v hv => by
  simpa [OrbifoldChart.prod, productCoord] using ⟨T.mapsTo_toX hv.1, T.mapsTo_toP hv.2⟩

/-- On the two spaces they are injective. -/
theorem injOn_productCoord :
    InjOn T.productCoord ((T.nhd ∩ T.A) ×ˢ (T.nhd ∩ T.B)) := fun v hv w hw he => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj ((splitCoord dX dP).symm.injective he)
  exact Prod.ext (T.injOn_toX hv.1 hw.1 h1) (T.injOn_toP hv.2 hw.2 h2)

/-- **A scale for a sheet**: after scaling the unit balls, and that of radius two, land near the
point. -/
theorem exists_scale {k : ℕ} (αL βL : (Fin k → ℂ) →L[ℂ] (Fin dY → ℂ))
    (ι : (Fin m → ℂ) →L[ℂ] (Fin dY → ℂ)) {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) {O : Set (X × P)}
    (hO : IsOpen O) (hzO : (q z, η z) ∈ O) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ₁ ∧ (∀ v, ‖v‖ < 2 → (ρ : ℂ) • αL v ∈ T.nhd ∧
      (ρ : ℂ) • βL v ∈ T.nhd ∧ T.point ((ρ : ℂ) • αL v, (ρ : ℂ) • βL v) ∈ O) ∧
      ∀ i, ‖i‖ < 1 → (ρ : ℂ) • ι i ∈ T.nhd := by
  have hat0 : T.point (0, 0) ∈ O := by
    show (T.cX.toFun (T.toX 0), T.cP.toFun (T.toP 0)) ∈ O
    rwa [T.toX_zero, T.toP_zero, T.centre_X, T.centre_P]
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1
    (T.continuousOn_point.isOpen_inter_preimage (T.isOpen_nhd.prod T.isOpen_nhd) hO) (0, 0)
    ⟨⟨T.zero_mem, T.zero_mem⟩, hat0⟩
  set M := 2 * (‖αL‖ + ‖βL‖ + ‖ι‖ + 1)
  have hM : (0 : ℝ) < M := by positivity
  set ρ := min ρ₁ (r / M) / 2
  have hρ : 0 < ρ := half_pos (lt_min hρ₁ (div_pos hr hM))
  have hρM : ρ * M < r := by
    rw [← lt_div_iff₀ hM]
    exact (half_lt_self (lt_min hρ₁ (div_pos hr hM))).trans_le (min_le_right _ _)
  have hscale : ∀ x : Fin dY → ℂ, ‖x‖ ≤ M → ‖(ρ : ℂ) • x‖ < r := fun x hx => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact (mul_le_mul_of_nonneg_left hx hρ.le).trans_lt hρM
  refine ⟨ρ, hρ, (half_lt_self (lt_min hρ₁ (div_pos hr hM))).trans_le (min_le_left _ _),
    fun v hv => ?_, fun i hi => ?_⟩
  · have h : (((ρ : ℂ) • αL v, (ρ : ℂ) • βL v) : _ × _) ∈ ball (0, 0) r := by
      rw [Prod.mk_zero_zero, mem_ball_zero_iff, Prod.norm_def]
      refine max_lt (hscale _ ?_) (hscale _ ?_)
      · have := (αL.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv.le (norm_nonneg _))
        linarith [norm_nonneg βL, norm_nonneg ι]
      · have := (βL.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv.le (norm_nonneg _))
        linarith [norm_nonneg αL, norm_nonneg ι]
    exact ⟨(hrO h).1.1, (hrO h).1.2, (hrO h).2⟩
  · have h : (((ρ : ℂ) • ι i, 0) : (Fin dY → ℂ) × (Fin dY → ℂ)) ∈ ball (0, 0) r := by
      rw [Prod.mk_zero_zero, mem_ball_zero_iff, Prod.norm_def, norm_zero]
      refine max_lt (hscale _ ?_) hr
      have := (ι.le_opNorm i).trans (mul_le_mul_of_nonneg_left hi.le (norm_nonneg _))
      linarith [norm_nonneg αL, norm_nonneg βL, norm_nonneg ι]
    exact (hrO h).1.1

/-- **The sheet of the piece**: scaled coordinates of the intersection count with the order of
the group of the piece, and give the common point of both vectors. -/
theorem exists_piece [T2Space Z] [CompactSpace Z] (hZ : IsOrbifoldAtlas wZ chartZ)
    {ι : (Fin m → ℂ) →L[ℂ] (Fin dY → ℂ)}
    (hι : ∀ i, ι i ∈ T.A ⊓ T.B) (hinj : Function.Injective ι) {c : ℂ} (hc : c ≠ 0)
    (hdom : ∀ i, ‖i‖ < 1 → c • ι i ∈ T.nhd) :
    ∃ ψ : C(ball (0 : Fin m → ℂ) 1, Z), CountsPoint ψ (Nat.card T.cZ.G) hZ.integral ∧
      ψ (ballZero m) = z ∧ ∀ i, (q (ψ i), η (ψ i)) = T.point (c • ι i, c • ι i) := by
  let κ : (Fin m → ℂ) →L[ℂ] (Fin dY → ℂ) := c • ι
  have hκI : ∀ i, κ i ∈ T.A ⊓ T.B := fun i => (T.A ⊓ T.B).smul_mem _ (hι i)
  have hκdom : ∀ i ∈ ball (0 : Fin m → ℂ) 1, κ i ∈ T.nhd := fun i hi =>
    hdom i (mem_ball_zero_iff.1 hi)
  refine ⟨⟨fun i => T.cZ.toFun (T.toZ (κ i)),
    (T.cZ.continuousOn.comp T.differentiableOn_toZ.continuousOn T.mapsTo_toZ).comp_continuous
      (κ.continuous.comp continuous_subtype_val) fun i => hκdom i i.2⟩,
    countsPoint_chart rfl hZ T.isChartOf_Z
      (T.differentiableOn_toZ.comp κ.differentiable.differentiableOn hκdom)
      (fun i hi j hj he => hinj (smul_right_injective _ hc
        (T.injOn_toZ ⟨hκdom i hi, hκI i⟩ ⟨hκdom j hj, hκI j⟩ he)))
      (fun i hi => T.mapsTo_toZ (hκdom i hi)) (by simp [T.toZ_zero]), ?_, fun i => ?_⟩
  · show T.cZ.toFun (T.toZ (κ 0)) = z
    rw [map_zero, T.toZ_zero, T.centre_Z]
  · show (q (T.cZ.toFun (T.toZ (κ i))), η (T.cZ.toFun (T.toZ (κ i)))) = _
    rw [T.fst_toZ _ (hκdom i i.2) (hκI i), T.snd_toZ _ (hκdom i i.2) (hκI i)]
    rfl

variable [T2Space Y] [CompactSpace Y] [T2Space P] [CompactSpace P] [ConnectedSpace Y]
  [ConnectedSpace P]

/-- **The value of the class of the graph on a normal slice** is the order of the group of the
target. -/
theorem exists_slice_value (hY : IsOrbifoldAtlas wY chartY) (hP : IsOrbifoldAtlas wP chartP)
    (hdY : dY ≠ 0) (hdP : dP ≠ 0) {Γ : singularCocyclesB ℂ (Y × P) ℂ (2 * dY)}
    (hΓ : IsGraphCocycle hP hY g Γ) (ν : (Fin dY → ℂ) →L[ℂ] (Fin dY → ℂ) × T.B)
    (hνA : ∀ n, (ν n).1 ∈ T.A) (hν : ∀ γ n, (ν n).1 = T.cY.act γ (ν n).2 → n = 0) :
    ∃ ρ₁ > 0, ∀ ρ : ℝ, 0 < ρ → ρ < ρ₁ → ∀ φ : C(ball (0 : Fin dY → ℂ) 1, X × P),
      (∀ v, φ v = (T.cX.toFun (T.toX ((ρ : ℂ) • (ν v).1)),
        T.cP.toFun (T.toP ((ρ : ℂ) • ((ν v).2 : Fin dY → ℂ))))) →
      ∀ p, IsPositiveSimplexAtZero p → ∀ s, IsAffineSimplex id p s →
        singularCochainTransport ℂ φ (2 * dY) (graphPull f Γ) s = Nat.card T.cY.G := by
  obtain ⟨r, hr, hrn⟩ := T.exists_radius
  let E := Fin dY → ℂ
  -- the product of the chart of the target and the second map, on all pairs
  let sq : C(E × T.B, E × T.B) := ⟨fun v => (r / max r ‖v‖) • v,
    (continuous_const.div (by fun_prop) fun v =>
      (lt_max_of_lt_left hr).ne').smul continuous_id⟩
  have hsq : ∀ v, ‖sq v‖ ≤ r := fun v => by
    show ‖(r / max r ‖v‖) • v‖ ≤ r
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ (lt_max_of_lt_left hr)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le
  have hsq' : ∀ v, ‖v‖ ≤ r → sq v = v := fun v hv => by
    show (r / max r ‖v‖) • v = v
    rw [max_eq_left hv, div_self hr.ne', one_smul]
  let H : C(E × T.B, Y × P) :=
    ⟨fun v => (T.cY.toFun (sq v).1, T.cP.toFun (T.toP ((sq v).2 : E))),
      (T.cY.continuousOn.comp_continuous (by fun_prop)
        fun v => T.nhd_subset (hrn _ (hsq v)).1).prodMk
      ((T.cP.continuousOn.comp T.differentiableOn_toP.continuousOn T.mapsTo_toP).comp_continuous
        (by fun_prop) fun v => (hrn _ (hsq v)).2)⟩
  have hH : IsRelCocycleOn (H ⁻¹' range (graphMap g)) (ball 0 r)
      (singularCochainTransport ℂ H (2 * dY) Γ.1) := by
    refine ⟨(isVanishingOn_transport H hΓ.2.1).mono fun v hv => ⟨mem_univ _, hv.2⟩, ?_⟩
    rw [← singularCochainTransport_singularCoboundary]
    exact (isVanishingOn_transport H hΓ.2.2).mono fun _ _ => mem_univ _
  let V : T.cY.G → Submodule ℂ (E × T.B) := fun γ => LinearMap.range
    (((T.cY.act γ).toLinearEquiv.toLinearMap.comp T.B.subtype).prod LinearMap.id)
  let L' : E →L[ℂ] E × T.B := ContinuousLinearMap.inl ℂ E T.B
  obtain ⟨ρ₀, hρ₀, hiso⟩ := exists_value_push_eq_of_complementary V (L := ν) (L' := L')
    (S := H ⁻¹' range (graphMap g)) (W := ball 0 r)
    (fun γ x hx => by
      obtain ⟨b, hb⟩ := hx
      refine hν γ x ?_
      rw [← hb]
      rfl)
    (fun γ x hx => by
      obtain ⟨b, hb⟩ := hx
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hb
      have h2 : b = 0 := h2
      rw [h2, map_zero] at hb
      exact (congrArg Prod.fst hb).symm)
    isOpen_ball (mem_ball_self hr) (fun v hv ⟨p, hp⟩ => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hp
      have hn := hrn v (mem_ball_zero_iff.1 hv).le
      change g p = T.cY.toFun (sq v).1 at h1
      change p = T.cP.toFun (T.toP ((sq v).2 : E)) at h2
      rw [hsq' v (mem_ball_zero_iff.1 hv).le] at h1 h2
      rw [h2, T.map_toP _ hn.2 v.2.2] at h1
      obtain ⟨γ, hγ⟩ := (T.cY.eq_iff _ (T.nhd_subset hn.2) _ (T.nhd_subset hn.1)).1 h1
      exact ⟨γ, v.2, Prod.ext hγ rfl⟩) hH
  refine ⟨min ρ₀ (r / (‖ν‖ + 1)), lt_min hρ₀ (div_pos hr (by positivity)),
    fun ρ hρ hρ₁ φ hφ p hp s hs => ?_⟩
  obtain ⟨hρ₀', hρr⟩ := lt_min_iff.1 hρ₁
  rw [lt_div_iff₀ (by positivity)] at hρr
  have hnormρ : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hsmall : ∀ v : ball (0 : E) 1, ‖ν ((ρ : ℂ) • (v : E))‖ ≤ r ∧ ρ * ‖(v : E)‖ < r ∧
      ‖(ρ : ℂ) • (v : E)‖ < ρ₀ := fun v => by
    have hv := mem_ball_zero_iff.1 v.2
    have h1 : ρ * ‖(v : E)‖ ≤ ρ := mul_le_of_le_one_right hρ.le hv.le
    have h2 : ρ ≤ r := by nlinarith [norm_nonneg ν]
    refine ⟨(ν.le_opNorm _).trans ?_, by nlinarith [norm_nonneg ν], ?_⟩
    · rw [norm_smul, hnormρ]
      nlinarith [norm_nonneg ν, norm_nonneg (v : E)]
    · rw [norm_smul, hnormρ]
      exact lt_of_le_of_lt h1 hρ₀'
  have hpair : ∀ v : ball (0 : E) 1, ‖(((ρ : ℂ) • (v : E), (0 : T.B)) : E × T.B)‖ ≤ r := fun v => by
    rw [Prod.norm_def, norm_zero, norm_smul, hnormρ]
    exact max_le (hsmall v).2.1.le hr.le
  let e : C(ball (0 : E) 1, E) := ⟨fun v => (ρ : ℂ) • (v : E), by fun_prop⟩
  have hfac : (f.prodMap (ContinuousMap.id P)).comp φ = H.comp ((ν : C(E, E × T.B)).comp e) := by
    refine ContinuousMap.ext fun v => ?_
    show Prod.map f id (φ v) = H (ν ((ρ : ℂ) • (v : E)))
    have hn := hrn _ (hsmall v).1
    rw [hφ]
    show _ = (T.cY.toFun (sq _).1, T.cP.toFun (T.toP ((sq _).2 : E)))
    rw [hsq' _ (hsmall v).1, map_smul]
    rw [map_smul] at hn
    refine Prod.ext ?_ rfl
    exact T.map_toX _ hn.1 (T.A.smul_mem _ (hνA _))
  let φY : C(ball (0 : E) 1, Y) := ⟨fun v => T.cY.toFun ((ρ : ℂ) • (v : E)),
    T.cY.continuousOn.comp_continuous e.continuous fun v => T.nhd_subset (hrn _ (hpair v)).1⟩
  have hfac' : H.comp ((L' : C(E, E × T.B)).comp e) = (slice (η z)).comp φY := by
    refine ContinuousMap.ext fun v => ?_
    show (T.cY.toFun (sq ((ρ : ℂ) • (v : E), 0)).1,
      T.cP.toFun (T.toP ((sq ((ρ : ℂ) • (v : E), 0)).2 : E))) = (_, η z)
    rw [hsq' _ (hpair v)]
    refine Prod.ext rfl ?_
    show T.cP.toFun (T.toP 0) = η z
    rw [T.toP_zero, T.centre_P]
  have hkey := hiso e (fun v => (hsmall v).2.2) (Finsupp.single s 1)
    (boundary_single_mem_of_faces s fun w hw => by
      intro h0
      refine toMap_ne_ballZero hp hs w hw (Subtype.ext ?_)
      exact (smul_eq_zero.1 h0).resolve_left (Complex.ofReal_ne_zero.2 hρ.ne'))
  rw [← linearCombination_singularCochainMap_eq (R := ℂ),
    ← linearCombination_singularCochainMap_eq (R := ℂ), Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, one_smul, one_smul, ← singularCochainTransport_eq_map,
    ← singularCochainTransport_eq_map, singularCochainTransport_comp, singularCochainTransport_comp,
    hfac'] at hkey
  rw [graphPull, singularCochainTransport_comp, hfac, hkey, ← singularCochainTransport_comp]
  -- the vertical slice
  have hv : IsVanishingOn (singularCocycleMap ℂ ℂ (2 * dY) (slice (η z)) Γ).1
      {φY (ballZero dY)}ᶜ := by
    rw [coe_singularCocycleMap, ← singularCochainTransport_eq_map]
    refine (isVanishingOn_transport _ hΓ.2.1).mono fun y hy => ⟨mem_univ _, fun ⟨p', hp'⟩ => hy ?_⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hp'
    change p' = η z at h2
    rw [h2] at h1
    refine h1.symm.trans ?_
    show g (η z) = T.cY.toFun ((ρ : ℂ) • (0 : E))
    rw [smul_zero, ← T.centre_P, ← T.toP_zero, T.map_toP 0 T.zero_mem T.B.zero_mem]
  have hone := integral_pullback_slice_eq_one hY hP hdY (hP.integral_ne_zero hdP)
    (hY.integral_prod_cross hP) g (c := Submodule.Quotient.mk Γ) hΓ.1 (η z)
  rw [pullback_of_mk] at hone
  have hcount : CountsPoint φY (Nat.card T.cY.G) hY.integral :=
    countsPoint_chart rfl hY T.isChartOf_Y (Φ := fun v => (ρ : ℂ) • v)
      (differentiable_id.const_smul (ρ : ℂ)).differentiableOn
      (smul_right_injective _ (Complex.ofReal_ne_zero.2 hρ.ne')).injOn
      (fun v hv => T.nhd_subset (hrn _ (hpair ⟨v, hv⟩)).1)
      (smul_zero _)
  have hval := value_of_countsPoint rfl φY hcount _ hv hp (s := s) fun t => by
    refine (congrArg Subtype.val (toMap_eq_of_isAffineSimplex hs
      (fun w => ⟨_, affine_mem_ball hp.1 id w⟩) (fun w => rfl) t)).trans rfl
  rw [hone, one_mul, coe_singularCocycleMap, ← singularCochainTransport_eq_map] at hval
  exact hval.symm

variable [T2Space X] [CompactSpace X] [ConnectedSpace X] [T2Space Z] [CompactSpace Z]

include T in
/-- **The test at a transversal point.** -/
theorem exists_test (hX : IsOrbifoldAtlas wX chartX) (hY : IsOrbifoldAtlas wY chartY)
    (hP : IsOrbifoldAtlas wP chartP) (hZ : IsOrbifoldAtlas wZ chartZ) (hdY : dY ≠ 0)
    (hdP : dP ≠ 0) {Γ : singularCocyclesB ℂ (Y × P) ℂ (2 * dY)}
    (hΓ : IsGraphCocycle hP hY g Γ) {O : Set (X × P)} (hO : IsOpen O)
    (hzO : (q z, η z) ∈ O) (hqη : ∀ z', f (q z') = g (η z')) :
    ∃ (d : singularCochain (X × P) ℂ (2 * m))
      (v : singularCocyclesB ℂ (X × P) ℂ (2 * dX + 2 * dP)) (w : singularCocyclesB ℂ Z ℂ (2 * m))
      (K : Set (X × P)), IsGermExtension (graphPull f Γ) (fibreSet g f) d v.1 ∧
        IsClosed K ∧ K ⊆ O ∧ IsVanishingOn d Kᶜ ∧
        w.1 = singularCochainTransport ℂ (q.prodMk η) (2 * m) d ∧
        hX.crossIntegral hP (ComplexCohomology.of _ (Submodule.Quotient.mk v)) =
          hZ.integral (ComplexCohomology.of _ (Submodule.Quotient.mk w)) ∧
        hZ.integral (ComplexCohomology.of _ (Submodule.Quotient.mk w)) ≠ 0 := by
  classical
  have hdim := T.dim_eq
  let E := Fin dY → ℂ
  obtain ⟨ι, R, ν, hι, hRι, hR, hνA, hν⟩ :=
    exists_transversal_coordinates T.cY.act T.finrank_inf T.sup_act T.act_eq_self
  let fstL := sheetNormal dY m
  let sndL := sheetAlong dY m
  let αL := sheetLeft ι ν
  let βL := sheetRight ι ν
  obtain ⟨ρ₁, hρ₁, hslice⟩ :=
    T.exists_slice_value hY hP hdY hdP hΓ ν (fun n => (hνA n).1) hν
  obtain ⟨ρ, hρ, hρρ₁, hdom', hκdom'⟩ := T.exists_scale αL βL ι hρ₁ hO hzO
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  let at' : E × E → X × P := T.point
  let α : (Fin (dY + m) → ℂ) →L[ℂ] E := (ρ : ℂ) • αL
  let β : (Fin (dY + m) → ℂ) →L[ℂ] E := (ρ : ℂ) • βL
  have hdom : ∀ v, ‖v‖ < 2 → α v ∈ T.nhd ∧ β v ∈ T.nhd ∧ at' (α v, β v) ∈ O := hdom'
  have hαA : ∀ v, α v ∈ T.A := fun v =>
    T.A.smul_mem _ (T.A.add_mem (hνA _).1 (hι _).1)
  have hβB : ∀ v, β v ∈ T.B := fun v =>
    T.B.smul_mem _ (T.B.add_mem (ν _).2.2 (hι _).2)
  have hRα : ∀ v, R (α v) = (ρ : ℂ) • sndL v := fun v => by
    rw [← retraction_sheetLeft hRι (fun n => (hνA n).2) v, ← map_smul]
    rfl
  have hinv : ∀ γ v, T.cY.act γ (ι v) = ι v := fun γ v => T.act_eq_self γ _ (hι v)
  let pt : (Fin (dY + m) → ℂ) → X × P := fun v => at' (α v, β v)
  -- the last coordinates are determined, and the fibre product is the axis
  have hsnd : ∀ v v', ‖v‖ < 2 → ‖v'‖ < 2 → pt v = pt v' → sndL v = sndL v' := by
    intro v v' hv hv' he
    obtain ⟨γ, hγ⟩ := T.exists_act_of_point_eq (hdom v hv).1 (hαA v) (hdom v' hv').1 (hαA v') he
    refine smul_right_injective _ hρ0 ?_
    show (ρ : ℂ) • sndL v = (ρ : ℂ) • sndL v'
    rw [← hRα, ← hRα, ← hγ, hR]
  have haxis : ∀ v, ‖v‖ < 2 → (pt v ∈ fibreSet g f ↔ fstL v = 0) := by
    intro v hv
    rw [T.point_mem_fibreSet_iff (hdom v hv).1 (hαA v) (hdom v hv).2.1 (hβB v)]
    refine ⟨fun ⟨γ, hγ⟩ => ?_, fun h => ⟨1, ?_⟩⟩
    · simp only [α, β, smul_apply, map_smul] at hγ
      exact sheetNormal_eq_zero_of_act hν hinv ((smul_right_inj hρ0).1 hγ)
    · replace h : (splitCoord dY m v).1 = 0 := h
      simp [α, β, αL, βL, h]
      rfl
  -- the sheet
  let S := fibreSet g f
  have hS : IsClosed S := isClosed_eq (f.continuous.comp continuous_fst)
    (g.continuous.comp continuous_snd)
  have hu : IsRelCocycleOn S univ (graphPull f Γ) := isRelCocycleOn_graphPull hP hY hΓ
  have hball : ∀ b : ball (0 : Fin (dY + m) → ℂ) 1, ‖(b : Fin (dY + m) → ℂ)‖ < 2 := fun b =>
    (mem_ball_zero_iff.1 b.2).trans one_lt_two
  have hptc : ContinuousOn pt (ball 0 2) := T.continuousOn_point.comp
    (α.continuous.prodMk β.continuous).continuousOn
    fun v hv => ⟨(hdom v (mem_ball_zero_iff.1 hv)).1, (hdom v (mem_ball_zero_iff.1 hv)).2.1⟩
  have hnhd : MapsTo (fun v => (α v, β v)) (ball 0 1) (T.nhd ×ˢ T.nhd) := fun v hv =>
    have h := hdom v ((mem_ball_zero_iff.1 hv).trans one_lt_two)
    ⟨h.1, h.2.1⟩
  let Φ : (Fin (dY + m) → ℂ) → (Fin (dX + dP) → ℂ) := fun v => T.productCoord (α v, β v)
  have hΦpt : ∀ v, (T.cX.prod T.cP).toFun (Φ v) = pt v := fun v => T.chart_productCoord _
  have hΦd : DifferentiableOn ℂ Φ (ball 0 1) := T.differentiableOn_productCoord.comp
    (α.differentiable.prodMk β.differentiable).differentiableOn hnhd
  have hΦs : MapsTo Φ (ball 0 1) (T.cX.prod T.cP).source := T.mapsTo_productCoord.comp hnhd
  have hΦi : InjOn Φ (ball 0 1) := fun v hv v' hv' he => by
    obtain ⟨ha, hb⟩ := Prod.mk.inj (T.injOn_productCoord ⟨⟨(hnhd hv).1, hαA v⟩, (hnhd hv).2, hβB v⟩
      ⟨⟨(hnhd hv').1, hαA v'⟩, (hnhd hv').2, hβB v'⟩ he)
    exact eq_of_sheetLeft_sheetRight_eq hRι (fun n => (hνA n).2) hν
      (smul_right_injective _ hρ0 ha) (smul_right_injective _ hρ0 hb)
  let φ : C(ball (0 : Fin (dY + m) → ℂ) 1, X × P) :=
    ⟨fun b => pt b, hptc.comp_continuous continuous_subtype_val
      fun b => mem_ball_zero_iff.2 (hball b)⟩
  have hφ : IsOpenMap φ := by
    have h := isOpenMap_chart_comp hdim (T.cX.prod T.cP) hΦd.continuousOn hΦi hΦs
    simp only [hΦpt] at h
    exact h
  let C₀ : Set (Fin (dY + m) → ℂ) := closedBall 0 1 ∩ {v | sndL v = 0}
  have hC₀ : ∀ v ∈ C₀, ‖v‖ < 2 := fun v hv =>
    lt_of_le_of_lt (mem_closedBall_zero_iff.1 hv.1) one_lt_two
  let K : Set (X × P) := pt '' C₀
  have hK : IsClosed K := (((isCompact_closedBall _ _).inter_right
    (isClosed_eq sndL.continuous continuous_const)).image_of_continuousOn
      (hptc.mono fun v hv => mem_ball_zero_iff.2 (hC₀ v hv))).isClosed
  have hsnd0 : ∀ v : ball (0 : Fin (dY + m) → ℂ) 1,
      ballSnd dY m v = ballZero m ↔ sndL (v : Fin (dY + m) → ℂ) = 0 := fun v => Subtype.ext_iff
  have hfst0 : ∀ v : ball (0 : Fin (dY + m) → ℂ) 1,
      ballFst dY m v = ballZero dY ↔ fstL (v : Fin (dY + m) → ℂ) = 0 := fun v => Subtype.ext_iff
  have h00 : φ (ballZero (dY + m)) = (q z, η z) := by
    show at' (α 0, β 0) = _
    rw [map_zero, map_zero]
    exact Prod.ext (by simp [at', T.toX_zero, T.centre_X]) (by simp [at', T.toP_zero, T.centre_P])
  -- the piece
  obtain ⟨ψ, hψ, hψ0, hψpt⟩ := T.exists_piece hZ hι
    (Function.LeftInverse.injective hRι) hρ0 hκdom'
  obtain ⟨d, v, w, hdv, hdK, hw, heq, hne⟩ := exists_test_of_sheet (a := dY) (b := m) hdY hS hu φ
    hφ (fun v v' he => Subtype.ext (hsnd v v' (hball v) (hball v') he))
    (fun v => (haxis v (hball v)).trans (hfst0 v).symm) hK
    (fun v => ⟨fun ⟨v', hv', he⟩ => (hsnd0 v).2
        ((hsnd v v' (hball v) (hC₀ v' hv') he.symm).trans hv'.2),
      fun h => ⟨v, ⟨ball_subset_closedBall v.2, (hsnd0 v).1 h⟩, rfl⟩⟩)
    (by
      rintro x ⟨v, hv, rfl⟩ hx
      show pt v = pt 0
      rw [show v = 0 from (splitCoord dY m).injective
        ((Prod.ext ((haxis v (hC₀ v hv)).1 hx) hv.2 :
          splitCoord dY m v = (0, 0)).trans (map_zero _).symm)])
    (J := (hX.prod hP).integral) (cW := Nat.card (T.cX.prod T.cP).G)
    (by
      have h := countsPoint_chart hdim (hX.prod hP) (T.isChartOf_X.prod T.isChartOf_P) hΦd hΦi hΦs
        (by simp [Φ, T.toX_zero, T.toP_zero])
      simp only [hΦpt] at h
      exact h)
    (I := hZ.integral) (cZ := Nat.card T.cZ.G) (q.prodMk η) hqη ψ hψ
    (fun i => by
      refine (hψpt i).trans ?_
      show _ = at' (α (ballAxis dY m i).1, β (ballAxis dY m i).1)
      have h1 : (splitCoord dY m (ballAxis dY m i).1).1 = 0 :=
        congrArg Subtype.val (ballFst_ballPair (a := dY) (ballZero dY, i))
      have h2 : (splitCoord dY m (ballAxis dY m i).1).2 = i :=
        congrArg Subtype.val (ballSnd_ballPair (a := dY) (ballZero dY, i))
      simp [at', point, α, β, αL, βL, h1, h2])
    (fun z' hz' => by
      rw [hψ0]
      rw [h00] at hz'
      exact T.eq_of_eq z' (congrArg Prod.fst hz') (congrArg Prod.snd hz'))
    (cY := Nat.card T.cY.G)
    (hslice ρ hρ hρρ₁ _ fun n => by
      show at' (α (ballSlice dY m n).1, β (ballSlice dY m n).1) = _
      have h1 : (splitCoord dY m (ballSlice dY m n).1).1 = n :=
        congrArg Subtype.val (ballFst_ballPair (b := m) (n, ballZero m))
      have h2 : (splitCoord dY m (ballSlice dY m n).1).2 = 0 :=
        congrArg Subtype.val (ballSnd_ballPair (b := m) (n, ballZero m))
      simp [at', point, α, β, αL, βL, h1, h2])
    (T.card_eq.trans (Nat.card_prod _ _).symm) Nat.card_pos.ne' Nat.card_pos.ne'
    (n := 2 * dX + 2 * dP) (by omega)
  refine ⟨d, v, w, K, hdv, hK, ?_, hdK, hw, ?_, hne⟩
  · rintro _ ⟨v', hv', rfl⟩
    exact (hdom v' (hC₀ v' hv')).2.2
  · rw [← heq, hX.integral_prod hP]

end TransversalPoint

variable [T2Space X] [CompactSpace X] [ConnectedSpace X] [T2Space Y] [CompactSpace Y]
  [ConnectedSpace Y] [T2Space P] [CompactSpace P] [ConnectedSpace P] {ι : Type} [Finite ι]
  {Z' : ι → Type u} [∀ i, TopologicalSpace (Z' i)] [∀ i, T2Space (Z' i)]
  [∀ i, CompactSpace (Z' i)] {wZ' : ∀ i, Z' i → ℕ}
  {chartZ' : ∀ i, Z' i → OrbifoldChart m (Z' i)} {q' : ∀ i, C(Z' i, X)} {η' : ∀ i, C(Z' i, P)}

/-- **A transversal point off the small set, met by one piece alone, gives that piece a test with
unit scalar.** -/
theorem TransversalPoint.hasUnitTest {i : ι} {z : Z' i}
    (T : TransversalPoint wX chartX wY chartY wP chartP (wZ' i) (chartZ' i) f g (q' i) (η' i) z)
    (hX : IsOrbifoldAtlas wX chartX) (hY : IsOrbifoldAtlas wY chartY)
    (hP : IsOrbifoldAtlas wP chartP) (hZ : ∀ i, IsOrbifoldAtlas (wZ' i) (chartZ' i))
    (hdY : dY ≠ 0) (hdP : dP ≠ 0) (hqη : ∀ z', f (q' i z') = g (η' i z')) {S₁ : Set (X × P)}
    (hS₁ : IsClosed S₁) (hzS₁ : (q' i z, η' i z) ∉ S₁)
    (honly : ∀ j, j ≠ i → ∀ z', (q' j z', η' j z') ≠ (q' i z, η' i z)) :
    HasUnitTest hP hY hX hZ g f (fun i => (q' i).prodMk (η' i)) S₁ i := by
  intro Γ hΓ
  let O : Set (X × P) := (S₁ ∪ ⋃ j : {j // j ≠ i}, range ((q' j).prodMk (η' j)))ᶜ
  have hO : IsOpen O := (hS₁.union (isClosed_iUnion_of_finite fun j : {j // j ≠ i} =>
    (isCompact_range ((q' j.1).prodMk (η' j.1)).continuous).isClosed)).isOpen_compl
  obtain ⟨d, v, w, K, hdv, hK, hKO, hdK, hw, heq, hne⟩ :=
    T.exists_test hX hY hP (hZ i) hdY hdP hΓ hO (by
      rintro (h | h)
      · exact hzS₁ h
      · obtain ⟨j, z', h⟩ := mem_iUnion.1 h
        exact honly j j.2 z' h) hqη
  have hpiece : (hZ i).integral (ComplexCohomology.of _ (Submodule.Quotient.mk w)) =
      pieceValue hZ (fun i => (q' i).prodMk (η' i)) i d := by
    rw [IsOrbifoldAtlas.integral, LinearMap.smul_apply, evalCycle_of_mk, smul_eq_mul, hw,
      pieceValue]
  refine ⟨d, v.1, hdv, ⟨Kᶜ, hK.isOpen_compl, fun x hx hxK => hKO hxK (Or.inl hx.2),
    killsRelCycles_of_isVanishingOn hdK⟩, fun j hj => ?_, ?_, hpiece ▸ hne⟩
  · have h0 : singularCochainTransport ℂ ((q' j).prodMk (η' j)) (2 * m) d = 0 :=
      isVanishingOn_univ_iff.1 ((isVanishingOn_transport _ hdK).mono fun z' _ hzK =>
        hKO hzK (Or.inr (mem_iUnion.2 ⟨⟨j, hj⟩, z', rfl⟩)))
    simp [pieceValue, h0]
  · rw [← hpiece, ← heq, IsOrbifoldAtlas.crossIntegral, LinearMap.smul_apply, evalCycle_of_mk,
      smul_eq_mul, fibreValue]

end StableMappingClass.Recon
