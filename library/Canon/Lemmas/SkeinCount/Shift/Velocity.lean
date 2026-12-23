/-
The velocities of shifts of a curve along its boundary.
-/
import Canon.Lemmas.ComplementaryLemmas.Cotangent.FlowPreserves
import Canon.Lemmas.Manifold.SymplecticAlongMap
import Canon.Lemmas.Manifold.MotionAlongFields
import Canon.Lemmas.Manifold.PoissonLieAlgebra
import Canon.Lemmas.SkeinCount.Shift.UnitNormal

/-!
# Velocities of shifts

Along a curve in the Lagrangian of a brane, transverse to the vector field `ξ`, the unit normals `ν`
of the planes spanned by the curve and by `ξ` have vectors `Jν`, which the form pairs with the
tangent vectors of the Lagrangian as the metric does with `ν`.  They can be chosen smoothly.

## Main results

* `SkeinsOnBranes.BraneFamily.exists_local_velocity`: near one point of the curve.
* `SkeinsOnBranes.BraneFamily.exists_velocity`: along a compact curve.
-/

open Bundle Filter Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinsOnBranes.BraneFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}
  (B : BraneFamily σ IM M) (s : P)

/-- The form makes every covector of the Lagrangian of a vector. -/
theorem exists_form_eq (m : M) (φ : TangentSpace IM m →ₗ[ℝ] ℝ) :
    ∃ v : TangentSpace 𝓘(ℝ, E) (B.map s m), ∀ w : TangentSpace IM m,
      (σ s).toFun (B.map s m) ![mfderiv IM 𝓘(ℝ, E) (B.map s) m w, v] = φ w := by
  have hσ : Manifold.IsSymplecticOver 𝓘(ℝ, E) (σ s).toFun :=
    ⟨(σ s).contDiffWithinAt, (σ s).closed, (σ s).nondegenerate⟩
  let D : TangentSpace IM m →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (B.map s m) :=
    (mfderiv IM 𝓘(ℝ, E) (B.map s) m).toLinearMap
  obtain ⟨D', hD'⟩ := D.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 ((B.isLagrangian s).1.injective_mfderiv m))
  obtain ⟨v, hv⟩ := hσ.exists_apply_eq (-φ ∘ₗ D')
  let α : E [⋀^Fin 2]→L[ℝ] ℝ := (σ s).toFun (B.map s m)
  refine ⟨v, fun w => ?_⟩
  have h1 (a b : E) : α ![a, b] = -α ![b, a] := by
    rw [← Manifold.twoFormFlat_apply, ← Manifold.twoFormFlat_apply, Manifold.twoFormFlat_swap]
  refine (h1 (D w) v).trans ((congrArg Neg.neg (hv (D w))).trans ?_)
  have h2 : D' (D w) = w := LinearMap.congr_fun hD' w
  simp [h2]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {c : N → M} {a : ∀ y, TangentSpace IM (c y)}

/-- Near each point of the curve the vectors `Jν` can be chosen smoothly, as combinations of vector
fields of the ambient manifold. -/
theorem exists_local_velocity [T2Space X]
    (ha : ContMDiff J IM.tangent ∞ fun y => (⟨c y, a y⟩ : TangentBundle IM M))
    (hli : ∀ y, LinearIndependent ℝ ![a y, B.vectorField s (c y)]) (y₀ : N) :
    ∃ (Y : Fin 3 → ∀ x : X, TangentSpace 𝓘(ℝ, E) x) (β : Fin 3 → N → ℝ), ∃ U ∈ 𝓝 y₀,
      (∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        fun x => (⟨x, Y j x⟩ : TangentBundle 𝓘(ℝ, E) X)) ∧
      (∀ j, ∃ C, IsCompact C ∧ ∀ x ∉ C, Y j x = 0) ∧
      (∀ j, ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (β j) U) ∧
      ∀ y ∈ U, ∀ ν, B.IsUnitNormal s (c y) (a y) (B.vectorField s (c y)) ν →
        ∀ w, (σ s).toFun (B.map s (c y)) ![mfderiv IM 𝓘(ℝ, E) (B.map s) (c y) w,
          ∑ j, β j y • (show E from Y j (B.map s (c y)))] = (B.metric s).inner (c y) w ν := by
  have : T2Space M := (B.isLagrangian s).1.isEmbedding.t2Space
  obtain ⟨ν₀, hν₀⟩ := B.exists_isUnitNormal s (hli y₀)
  obtain ⟨e₀, -, he0, he1, he2⟩ := hν₀.exists_basis
  obtain ⟨W, hW, hW₀⟩ := exists_contMDiff_vectorField_eq IM (x := c y₀) ν₀
  let w (k : Fin 3) (y : N) : TangentSpace IM (c y) :=
    ![a y, B.vectorField s (c y), W (c y)] k
  have hc : ContMDiff J IM ∞ c := (contMDiff_proj _).comp ha
  have hw (k : Fin 3) : ContMDiff J IM.tangent ∞
      fun y => (⟨c y, w k y⟩ : TangentBundle IM M) := by
    fin_cases k
    exacts [ha, B.contMDiff_vectorField.comp ((contMDiff_const (c := s)).prodMk hc), hW.comp hc]
  choose V hV using fun j : Fin 3 => B.exists_form_eq s (c y₀) (e₀.coord j)
  choose Y hY hYc hYV using fun j => Manifold.exists_contMDiff_vectorField_of_isCompact (V j)
  have hi := (B.isLagrangian s).1.contMDiff
  have hdw (k : Fin 3) : ContMDiff J 𝓘(ℝ, E).tangent ∞ fun y =>
      (⟨B.map s (c y), mfderiv IM 𝓘(ℝ, E) (B.map s) (c y) (w k y)⟩ : TangentBundle 𝓘(ℝ, E) X) :=
    (hi.contMDiff_tangentMap (m := ∞) le_rfl).comp (hw k)
  -- the pairings of the frame along the curve with the fields
  let b (k j : Fin 3) (y : N) : ℝ := (σ s).toFun (B.map s (c y))
    ![mfderiv IM 𝓘(ℝ, E) (B.map s) (c y) (w k y), Y j (B.map s (c y))]
  have hb (k j : Fin 3) : ContMDiff J 𝓘(ℝ, ℝ) ∞ (b k j) := fun y =>
    (ComplementaryLemmas.isSmoothForm_and_extDeriv_eq_zero (σ s)).1.contMDiffAt_along (hi.comp hc y)
      fun i => by
        fin_cases i
        exacts [hdw k y, (hY j).comp (hi.comp hc) y]
  have hb₀ (k j : Fin 3) : b k j y₀ = if k = j then 1 else 0 := by
    have h1 : w k y₀ = e₀ k := by
      fin_cases k
      exacts [he0.symm, he1.symm, hW₀.trans he2.symm]
    show (σ s).toFun (B.map s (c y₀)) ![_, Y j (B.map s (c y₀))] = _
    rw [hYV, hV, h1, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  -- the products of the frame
  let g (k l : Fin 3) (y : N) : ℝ := (B.metric s).inner (c y) (w k y) (w l y)
  have hg (k l : Fin 3) : ContMDiff J 𝓘(ℝ, ℝ) ∞ (g k l) := by
    let : RiemannianBundle fun m : M => TangentSpace IM m := ⟨(B.metric s).toRiemannianMetric⟩
    exact ContMDiff.inner_bundle (F := F) (E := fun m : M => TangentSpace IM m) (hw k) (hw l)
  let q (j : Fin 3) (y : N) : ℝ := b 0 (j + 1) y * b 1 (j + 2) y - b 0 (j + 2) y * b 1 (j + 1) y
  have hq (j : Fin 3) : ContMDiff J 𝓘(ℝ, ℝ) ∞ (q j) :=
    ((hb 0 _).mul (hb 1 _)).sub ((hb 0 _).mul (hb 1 _))
  let D (y : N) : ℝ := ∑ j, b 2 j y * q j y
  have hD : ContMDiff J 𝓘(ℝ, ℝ) ∞ D := contMDiff_finsetSum fun j _ => (hb 2 j).mul (hq j)
  have hD₀ : D y₀ = 1 := by simp [D, q, hb₀, Fin.sum_univ_three]
  let G (y : N) : ℝ := g 0 0 y * g 1 1 y - g 0 1 y ^ 2
  have hG : ContMDiff J 𝓘(ℝ, ℝ) ∞ G := ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).pow 2)
  let K (y : N) : ℝ := g 2 2 y * G y - g 0 2 y ^ 2 * g 1 1 y - g 1 2 y ^ 2 * g 0 0 y +
    2 * g 0 1 y * g 0 2 y * g 1 2 y
  have hK : ContMDiff J 𝓘(ℝ, ℝ) ∞ K := ((((hg 2 2).mul hG).sub
    (((hg 0 2).pow 2).mul (hg 1 1))).sub (((hg 1 2).pow 2).mul (hg 0 0))).add
      (((contMDiff_const.mul (hg 0 1)).mul (hg 0 2)).mul (hg 1 2))
  have hGpos (y : N) : 0 < G y := gram_pos (hli y)
  have hKν (y : N) {ν} (hν : B.IsUnitNormal s (c y) (a y) (B.vectorField s (c y)) ν) :
      (B.metric s).inner (c y) (w 2 y) ν ^ 2 * G y = K y := hν.sq_inner_mul_gram (w 2 y)
  refine ⟨Y, fun j y => √(K y / G y) / D y * q j y,
    {y | D y ≠ 0} ∩ {y | ∀ ν, B.IsUnitNormal s (c y) (a y) (B.vectorField s (c y)) ν →
      0 < (B.metric s).inner (c y) (w 2 y) ν}, inter_mem ?_ ?_, hY, hYc, fun j y hy => ?_,
    fun y hy ν hν => ?_⟩
  · exact hD.continuous.continuousAt.eventually_ne (by rw [hD₀]; exact one_ne_zero)
  · exact IsUnitNormal.eventually_pos (ha.continuous.continuousAt) (hw 1).continuous.continuousAt
      (hw 2).continuous.continuousAt
      (show B.IsUnitNormal s (c y₀) (a y₀) (B.vectorField s (c y₀)) (W (c y₀)) by rwa [hW₀])
  · obtain ⟨ν, hν⟩ := B.exists_isUnitNormal s (hli y)
    have h1 : K y / G y ≠ 0 := by
      rw [← hKν y hν]
      exact (div_pos (mul_pos (pow_pos (hy.2 ν hν) 2) (hGpos y)) (hGpos y)).ne'
    exact ((((Real.contDiffAt_sqrt h1).contMDiffAt.comp y ((hK y).div₀ (hG y) (hGpos y).ne')).div₀
      (hD y) hy.1).mul (hq j y)).contMDiffWithinAt
  · have hr : √(K y / G y) = (B.metric s).inner (c y) (w 2 y) ν := by
      rw [← hKν y hν, mul_div_cancel_right₀ _ (hGpos y).ne', Real.sqrt_sq (hy.2 ν hν).le]
    obtain ⟨e, -, ha', hξ', rfl⟩ := hν.exists_basis
    -- both sides are linear in `w`, and agree on the frame
    let α : E [⋀^Fin 2]→L[ℝ] ℝ := (σ s).toFun (B.map s (c y))
    let V : E := ∑ j, (√(K y / G y) / D y * q j y) • (show E from Y j (B.map s (c y)))
    let L : TangentSpace IM (c y) →ₗ[ℝ] ℝ :=
      ((Manifold.twoFormFlat α).flip V).toLinearMap ∘ₗ
        (mfderiv IM 𝓘(ℝ, E) (B.map s) (c y)).toLinearMap -
      ((B.metric s).inner (c y) (e 2)).toLinearMap
    have hs (v : TangentSpace IM (c y)) :
        (B.metric s).inner (c y) (e 2) v = (B.metric s).inner (c y) v (e 2) :=
      (B.metric s).symm (c y) _ _
    have hL (k : Fin 3) : L (w k y) = √(K y / G y) / D y * ∑ j, b k j y * q j y -
        (B.metric s).inner (c y) (w k y) (e 2) := by
      refine congrArg₂ (· - ·) ?_ (hs _)
      refine (map_sum (Manifold.twoFormFlat α _) _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Manifold.twoFormFlat_apply, smul_eq_mul, mul_assoc, mul_comm (q j y)]
      rfl
    have h0 : L (e 0) = 0 := by
      rw [ha']
      refine (hL 0).trans ?_
      rw [show (B.metric s).inner (c y) (w 0 y) (e 2) = 0 from hν.1, sub_zero]
      refine mul_eq_zero_of_right _ ?_
      simp only [Fin.sum_univ_three, q, Fin.isValue, Fin.reduceAdd]
      ring
    have h1 : L (e 1) = 0 := by
      rw [hξ']
      refine (hL 1).trans ?_
      rw [show (B.metric s).inner (c y) (w 1 y) (e 2) = 0 from hν.2.1, sub_zero]
      refine mul_eq_zero_of_right _ ?_
      simp only [Fin.sum_univ_three, q, Fin.isValue, Fin.reduceAdd]
      ring
    have h2 : L (w 2 y) = 0 := by
      rw [hL, ← hr, sub_eq_zero]
      exact div_mul_cancel₀ _ hy.1
    have h3 : L (e 2) = 0 := by
      have h4 := congrArg L (e.sum_repr (w 2 y))
      rw [Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul, h0, h1, h2, smul_zero,
        smul_zero, zero_add, zero_add] at h4
      have h5 : B.IsUnitNormal s (c y) (e 0) (e 1) (e 2) := by rwa [ha', hξ']
      exact (smul_eq_zero.1 h4).resolve_left (h5.inner_eq_repr (w 2 y) ▸ (hy.2 _ hν).ne')
    have h5 : L = 0 := by
      refine e.ext fun k => ?_
      fin_cases k
      exacts [h0, h1, h3]
    exact fun w => sub_eq_zero.1 ((congrArg₂ (· - ·) (Manifold.twoFormFlat_apply α _ _).symm
      (hs w).symm).trans (LinearMap.congr_fun h5 w))

/-- Along a compact curve the vectors `Jν` are combinations of vector fields of the ambient manifold
with smooth coefficients. -/
theorem exists_velocity [T2Space X] [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [T2Space N]
    [CompactSpace N] (ha : ContMDiff J IM.tangent ∞ fun y => (⟨c y, a y⟩ : TangentBundle IM M))
    (hli : ∀ y, LinearIndependent ℝ ![a y, B.vectorField s (c y)]) :
    ∃ (t : Finset N) (Y : t × Fin 3 → ∀ x : X, TangentSpace 𝓘(ℝ, E) x) (β : t × Fin 3 → N → ℝ),
      (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        fun x => (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) X)) ∧
      (∀ i, ∃ C, IsCompact C ∧ ∀ x ∉ C, Y i x = 0) ∧ (∀ i, ContMDiff J 𝓘(ℝ, ℝ) ∞ (β i)) ∧
      ∀ y ν, B.IsUnitNormal s (c y) (a y) (B.vectorField s (c y)) ν →
        ∀ w, (σ s).toFun (B.map s (c y)) ![mfderiv IM 𝓘(ℝ, E) (B.map s) (c y) w,
          ∑ i, β i y • (show E from Y i (B.map s (c y)))] = (B.metric s).inner (c y) w ν := by
  classical
  choose Y β U hU hY hYc hβ h using B.exists_local_velocity s ha hli
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun y => interior (U y))
    fun y => interior_mem_nhds.2 (hU y)
  -- the coefficients of the velocities form convex sets
  let V (y : N) : (t × Fin 3 → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ
    fun i : t × Fin 3 => (show E from Y i.1 i.2 (B.map s (c y)))
  let A (y : N) : Set (t × Fin 3 → ℝ) := {f | ∀ ν,
    B.IsUnitNormal s (c y) (a y) (B.vectorField s (c y)) ν → ∀ w, (σ s).toFun (B.map s (c y))
      ![mfderiv IM 𝓘(ℝ, E) (B.map s) (c y) w, V y f] = (B.metric s).inner (c y) w ν}
  have hA (y : N) : Convex ℝ (A y) := by
    intro f hf g hg k l _ _ hkl ν hν w
    let α : E [⋀^Fin 2]→L[ℝ] ℝ := (σ s).toFun (B.map s (c y))
    let v : E := mfderiv IM 𝓘(ℝ, E) (B.map s) (c y) w
    have h1 : α ![v, V y f] = _ := hf ν hν w
    have h2 : α ![v, V y g] = _ := hg ν hν w
    show α ![v, V y (k • f + l • g)] = _
    rw [← Manifold.twoFormFlat_apply] at h1 h2 ⊢
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, h1, h2, ← add_smul, hkl, one_smul]
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤) J hA fun y => by
    obtain ⟨y₀, hy₀, hy⟩ := mem_iUnion₂.1 (ht.ge (mem_univ y))
    refine ⟨U y₀, mem_interior_iff_mem_nhds.1 hy,
      fun y => ∑ j, β y₀ j y • Pi.single (⟨y₀, hy₀⟩, j) 1,
      contMDiffOn_finsetSum fun j _ => (hβ y₀ j).smul contMDiffOn_const, fun y hy ν hν w => ?_⟩
    have h1 : V y (∑ j, β y₀ j y • Pi.single (⟨y₀, hy₀⟩, j) 1) =
        ∑ j, β y₀ j y • (show E from Y y₀ j (B.map s (c y))) := by
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
      exact (Fintype.linearCombination_apply_single ..).trans (one_smul _ _)
    rw [h1]
    exact h y₀ y hy ν hν w
  exact ⟨t, fun i => Y i.1 i.2, fun i y => g y i, fun i => hY _ _, fun i => hYc _ _,
    contMDiff_pi_space.1 g.contMDiff, hg⟩

end SkeinsOnBranes.BraneFamily
