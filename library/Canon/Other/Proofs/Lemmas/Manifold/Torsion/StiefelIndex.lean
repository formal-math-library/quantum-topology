import Canon.Other.Proofs.Lemmas.Manifold.Torsion.StiefelFieldContinuous
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.BarycentricCells
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The singular field next to a barycentre

To first order at the barycentre of a simplex the singular field of a smooth triangulation is a
positive multiple of the piecewise linear map that negates the vectors parallel to the simplex and
keeps those to the opposite vertices. In a chart at the barycentre the straight homotopy from it
to a linear map that is `-1` on the tangent plane of the simplex and `1` on a complement has no
zeros on a small punctured ball.

## Main results

* `Canon.SmoothTriangulation.finrank_chartPlane`: the plane has the dimension of the simplex.
-/

noncomputable section

open Set Filter Topology Asymptotics Metric
open scoped Manifold

namespace Canon

section Simplex

variable {V : Type*} [Fintype V] [DecidableEq V] {s t : Finset V}

/-- The vectors parallel to the simplex spanned by a set of vertices. -/
def parallelVectors (s : Finset V) : Submodule ℝ (V → ℝ) where
  carrier := {w | ∑ v, w v = 0 ∧ ∀ v ∉ s, w v = 0}
  add_mem' := fun {a b} ha hb =>
    ⟨by simp [Finset.sum_add_distrib, ha.1, hb.1], fun v hv => by simp [ha.2 v hv, hb.2 v hv]⟩
  zero_mem' := ⟨by simp, fun _ _ => rfl⟩
  smul_mem' := fun r a ha =>
    ⟨by simp [← Finset.mul_sum, ha.1], fun v hv => by simp [ha.2 v hv]⟩

omit [DecidableEq V] in
theorem parallelVectors_mono (h : s ⊆ t) : parallelVectors s ≤ parallelVectors t :=
  fun _ hw => ⟨hw.1, fun v hv => hw.2 v fun hv' => hv (h hv')⟩

/-- The part parallel to a simplex of a vector, along the lines to the opposite vertices from the
barycentre of the simplex. -/
def parallelPart (s : Finset V) : (V → ℝ) →L[ℝ] (V → ℝ) :=
  ContinuousLinearMap.pi fun v => if v ∈ s then
    ContinuousLinearMap.proj v + (s.card : ℝ)⁻¹ • ∑ u ∈ sᶜ, ContinuousLinearMap.proj u else 0

theorem parallelPart_apply (s : Finset V) (h : V → ℝ) (v : V) :
    parallelPart s h v = if v ∈ s then h v + (s.card : ℝ)⁻¹ * ∑ u ∈ sᶜ, h u else 0 := by
  rw [parallelPart, ContinuousLinearMap.pi_apply]
  split_ifs <;> simp

/-- The parallel part of a vector is parallel. -/
theorem parallelPart_mem (hs : s.Nonempty) {h : V → ℝ} (hh : ∑ v, h v = 0) :
    parallelPart s h ∈ parallelVectors s := by
  refine ⟨?_, fun v hv => by simp [parallelPart_apply, hv]⟩
  simp only [parallelPart_apply, Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hs)), one_mul,
    Finset.sum_add_sum_compl, hh]

/-- The parallel part fixes the parallel vectors. -/
theorem parallelPart_eq_self {h : V → ℝ} (hh : h ∈ parallelVectors s) : parallelPart s h = h := by
  funext v
  rw [parallelPart_apply]
  split_ifs with hv
  · rw [Finset.sum_eq_zero fun u hu => hh.2 u (Finset.mem_compl.1 hu), mul_zero, add_zero]
  · exact (hh.2 v hv).symm

/-- The field of a simplex at its barycentre, to first order: minus on the parallel part and plus
on the rest, times the barycentric coordinate. -/
theorem isLittleO_simplexField_sub (hs : s.Nonempty) :
    (fun x => simplexField x - (s.card : ℝ)⁻¹ •
      ((x - simplexBarycentre s) - (2 : ℝ) • parallelPart s (x - simplexBarycentre s)))
      =o[𝓝[stdSimplex ℝ V] simplexBarycentre s] fun x => x - simplexBarycentre s := by
  set c : ℝ := (s.card : ℝ)⁻¹ with hc
  set b := simplexBarycentre s
  have hcard : (s.card : ℝ) * c = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 hs))
  have hbv : ∀ v, b v = if v ∈ s then c else 0 := fun v => rfl
  set l := 𝓝[stdSimplex ℝ V] b
  set H : (V → ℝ) → V → ℝ := fun x => x - b
  have hH : ∀ v, (fun x => H x v) =O[l] fun x => ‖H x‖ := fun v =>
    .of_bound 1 (.of_forall fun x => by simpa using norm_le_pi_norm (H x) v)
  have hH0 : ∀ v, Tendsto (fun x => H x v) l (𝓝 0) := fun v => by
    have : Continuous fun x : V → ℝ => x v - b v := by fun_prop
    simpa [H, l] using (this.tendsto b).mono_left nhdsWithin_le_nhds
  have hmul : ∀ (v : V) (f : (V → ℝ) → ℝ), Tendsto f l (𝓝 0) →
      (fun x => H x v * f x) =o[l] fun x => ‖H x‖ := fun v f hf => by
    simpa using (hH v).mul_isLittleO ((isLittleO_one_iff ℝ).2 hf)
  have hQ : (fun x => ∑ j, H x j * H x j) =o[l] fun x => ‖H x‖ :=
    IsLittleO.fun_sum fun j _ => hmul j _ (hH0 j)
  refine isLittleO_norm_right.1 (isLittleO_pi.2 fun v => ?_)
  refine IsLittleO.congr' (f₁ := fun x => H x v *
    (-2 * c * (∑ u ∈ sᶜ, H x u) + (∑ j, H x j * H x j) - H x v) +
      (if v ∈ s then c else 0) * ∑ j, H x j * H x j) ?_ ?_ EventuallyEq.rfl
  · refine (hmul v _ ?_).add (hQ.const_mul_left _)
    have h1 : Tendsto (fun x => ∑ u ∈ sᶜ, H x u) l (𝓝 0) := by
      simpa using tendsto_finsetSum sᶜ fun u _ => hH0 u
    have h2 : Tendsto (fun x => ∑ j, H x j * H x j) l (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ => (hH0 j).mul (hH0 j)
    simpa using ((h1.const_mul (-2 * c)).add h2).sub (hH0 v)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hsum : ∑ u ∈ s, H x u = -∑ u ∈ sᶜ, H x u := by
      have : ∑ u, H x u = 0 := by
        simp [H, Finset.sum_sub_distrib, hx.2, hbv, Finset.sum_ite_mem, hcard]
      rw [← Finset.sum_add_sum_compl s] at this
      linarith
    have hS : ∑ j, x j ^ 2 = c - 2 * c * (∑ u ∈ sᶜ, H x u) + ∑ j, H x j * H x j := by
      have : ∀ j, x j ^ 2 =
          (if j ∈ s then c * c + 2 * c * H x j else 0) + H x j * H x j := fun j => by
        simp only [H, Pi.sub_apply, hbv]
        split_ifs <;> ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← mul_assoc, hcard, hsum]
      ring
    have hxv : x v = H x v + b v := by simp [H]
    simp only [Pi.sub_apply, Pi.smul_apply, simplexField, hS, smul_eq_mul, parallelPart_apply,
      hxv, hbv, ← hc, add_sub_cancel_right]
    split_ifs with hv <;> simp only [H, Pi.sub_apply, hbv, hv, if_true, if_false] <;> ring

omit [DecidableEq V] in
/-- A continuous homogeneous family without zeros off the origin of a subspace is bounded below. -/
theorem exists_mul_norm_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : Submodule ℝ (V → ℝ)) (K : ℝ → (V → ℝ) →L[ℝ] G) (hK : Continuous K)
    (hne : ∀ a ∈ Icc (0 : ℝ) 1, ∀ h ∈ P, K a h = 0 → h = 0) :
    ∃ δ > 0, ∀ a ∈ Icc (0 : ℝ) 1, ∀ h ∈ P, δ * ‖h‖ ≤ ‖K a h‖ := by
  set A := Icc (0 : ℝ) 1 ×ˢ (sphere (0 : V → ℝ) 1 ∩ P)
  have hA : IsCompact A := isCompact_Icc.prod
    ((isCompact_sphere _ _).inter_right P.closed_of_finiteDimensional)
  have hcont : Continuous fun q : ℝ × (V → ℝ) => ‖K q.1 q.2‖ :=
    ((hK.comp continuous_fst).clm_apply continuous_snd).norm
  obtain ⟨δ, hδ, hle⟩ := hA.exists_forall_le' hcont.continuousOn (a := 0) fun q hq =>
    norm_pos_iff.2 fun h => ne_zero_of_mem_unit_sphere ⟨q.2, hq.2.1⟩ (hne q.1 hq.1 q.2 hq.2.2 h)
  refine ⟨δ, hδ, fun a ha h hh => ?_⟩
  rcases eq_or_ne h 0 with rfl | h0
  · simp
  have := hle (a, ‖h‖⁻¹ • h) ⟨ha, by simp [norm_smul, norm_ne_zero_iff.2 h0], P.smul_mem _ hh⟩
  simp only [map_smul, norm_smul, norm_inv, norm_norm] at this
  rwa [mul_comm _ ‖K a h‖, ← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.2 h0)] at this

end Simplex

namespace SmoothTriangulation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] [Nonempty M] (T : SmoothTriangulation n M)
  {s t : Finset (Fin T.numVertices)} {p : M} {x : Fin T.numVertices → ℝ}

/-- The derivative within a simplex of the triangulation, read in the chart at a point. -/
def chartDerivative (p : M) (t : Finset (Fin T.numVertices)) (x : Fin T.numVertices → ℝ) :
    (Fin T.numVertices → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _)
      p).continuousLinearMapAt ℝ (T.extend x)).comp
    (mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) (𝓡 n) T.extend (closedSimplex t) x)

/-- The tangent plane of a simplex at its barycentre, in the chart there. -/
def chartPlane (s : Finset (Fin T.numVertices)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (parallelVectors s).map (T.chartDerivative (T.extend (simplexBarycentre s)) s
    (simplexBarycentre s)).toLinearMap

/-- On vectors parallel to a face the derivatives agree. -/
theorem chartDerivative_apply_of_subset (ht : t ∈ T.complex.faces) (hst : s ⊆ t)
    (hx : x ∈ closedSimplex s) {w : Fin T.numVertices → ℝ} (hw : w ∈ parallelVectors s) :
    T.chartDerivative p s x w = T.chartDerivative p t x w :=
  congrArg _ (mfderivWithin_closedSimplex_apply_of_subset hst hx
    ((T.contMDiffOn t ht x (closedSimplex_mono hst hx)).mdifferentiableWithinAt one_ne_zero)
    hw.1 hw.2)

/-- The derivative is injective on the parallel vectors. -/
theorem chartDerivative_eq_zero (ht : t ∈ T.complex.faces) (hx : x ∈ closedSimplex t)
    (hp : T.extend x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source)
    {w : Fin T.numVertices → ℝ} (hw : w ∈ parallelVectors t)
    (h : T.chartDerivative p t x w = 0) : w = 0 := by
  refine T.injective_mfderivWithin t ht x hx w hw.1 hw.2 ?_
  set e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _) p
  have hb : T.extend x ∈ e.baseSet := hp
  exact (e.symmL_continuousLinearMapAt (R := ℝ) hb _).symm.trans
    ((congrArg (e.symmL ℝ (T.extend x)) h).trans (map_zero _))

/-- The derivative in the chart is a derivative of the triangulation in the chart. -/
theorem hasFDerivWithinAt_chartDerivative (ht : t ∈ T.complex.faces) (hx : x ∈ closedSimplex t)
    (hp : T.extend x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source) :
    HasFDerivWithinAt (extChartAt (𝓡 n) p ∘ T.extend) (T.chartDerivative p t x)
      (closedSimplex t) x := by
  have h := ((hasMFDerivAt_extChartAt (I := 𝓡 n) hp).comp_hasMFDerivWithinAt x
    ((T.contMDiffOn t ht x hx).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
    ).hasFDerivWithinAt
  rw [chartDerivative, TangentBundle.continuousLinearMapAt_trivializationAt hp,
    (hasMFDerivAt_extChartAt (I := 𝓡 n) hp).mfderiv]
  exact h

/-- The derivative on a fixed parallel vector is continuous along the simplex. -/
theorem continuousWithinAt_chartDerivative (ht : t ∈ T.complex.faces) (hx : x ∈ closedSimplex t)
    {w : Fin T.numVertices → ℝ} (hw : w ∈ parallelVectors t) :
    ContinuousWithinAt (fun y => T.chartDerivative (T.extend x) t y w) (closedSimplex t) x := by
  have hb := continuousOn_mfderivWithin_closedSimplex_apply (T.contMDiffOn t ht)
    (g := id) (W := fun _ => w) continuousOn_id (mapsTo_id _) continuousOn_const
    (fun _ _ => hw.1) (fun _ _ => hw.2) x hx
  refine ((FiberBundle.continuousWithinAt_totalSpace _ _).1 hb).2.congr_of_eventuallyEq_of_mem
    ?_ hx
  filter_upwards [((T.contMDiffOn t ht).continuousOn x hx).preimage_mem_nhdsWithin
    ((chartAt (EuclideanSpace ℝ (Fin n)) (T.extend x)).open_source.mem_nhds
      (mem_chart_source _ (T.extend x)))] with y hy
  exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (by exact hy) _

/-- The plane of a simplex has the dimension of the simplex. -/
theorem finrank_chartPlane (hs : s ∈ T.complex.faces) :
    Module.finrank ℝ (T.chartPlane s) = s.card - 1 := by
  classical
  have hne : s.Nonempty := T.complex.isRelLowerSet_faces hs |>.1
  rw [chartPlane, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj fun w w' h => ?_]
  · let e : parallelVectors s →ₗ[ℝ] (s → ℝ) :=
      { toFun := fun w v => w.1 v
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have he : Function.Injective e := fun w w' h => Subtype.ext <| funext fun v =>
      if hv : v ∈ s then congrFun h ⟨v, hv⟩ else by rw [w.2.2 v hv, w'.2.2 v hv]
    let f : (s → ℝ) →ₗ[ℝ] ℝ := ∑ v : s, LinearMap.proj v
    have hf : Function.Surjective f := fun r => by
      obtain ⟨v, hv⟩ := hne
      exact ⟨Pi.single ⟨v, hv⟩ r, by simp [f, LinearMap.sum_apply]⟩
    have hr : LinearMap.range e = LinearMap.ker f := by
      refine le_antisymm ?_ fun u hu => ?_
      · rintro _ ⟨w, rfl⟩
        show f (e w) = 0
        have := w.2.1
        rw [← Finset.sum_subset s.subset_univ fun v _ hv => w.2.2 v hv,
          ← Finset.sum_coe_sort] at this
        simpa [f, e, LinearMap.sum_apply] using this
      · let w : Fin T.numVertices → ℝ := fun v => if hv : v ∈ s then u ⟨v, hv⟩ else 0
        refine ⟨⟨w, ?_, fun v hv => dif_neg hv⟩, funext fun v => dif_pos v.2⟩
        rw [← Finset.sum_subset s.subset_univ fun v _ hv => dif_neg hv, ← Finset.sum_coe_sort]
        simpa [f, w, LinearMap.sum_apply] using hu
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.2 hf, finrank_top, Module.finrank_self, Module.finrank_pi,
      Fintype.card_coe, ← hr, LinearMap.finrank_range_of_inj he] at h1
    omega
  · have hb := simplexBarycentre_mem_openSimplex hne
    exact Subtype.ext (sub_eq_zero.1 (T.chartDerivative_eq_zero hs hb.1
      (mem_chart_source _ _) (sub_mem w.2 w'.2) (by
        rw [map_sub]
        exact sub_eq_zero.2 h)))

/-- The straight homotopy from the field to a linear reflection has no zero on a simplex next to
the barycentre of one of its faces. -/
theorem eventually_combination_ne_zero (hs : s ∈ T.complex.faces) (ht : t ∈ T.complex.faces)
    (hst : s ⊆ t) (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hQ : ∀ y, Q y ∈ T.chartPlane s) (hQ' : ∀ y ∈ T.chartPlane s, Q y = y) :
    let b := simplexBarycentre s
    let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _)
      (T.extend b)
    let φ := extChartAt (𝓡 n) (T.extend b)
    ∀ᶠ x in 𝓝[closedSimplex t] b, x ≠ b → ∀ a ∈ Icc (0 : ℝ) 1,
      (1 - a) • e.continuousLinearMapAt ℝ (T.extend x) (T.stiefelField (T.extend x)) +
        a • ((φ (T.extend x) - φ (T.extend b)) - (2 : ℝ) • Q (φ (T.extend x) - φ (T.extend b)))
          ≠ 0 := by
  intro b e φ
  have hne : s.Nonempty := T.complex.isRelLowerSet_faces hs |>.1
  have hbs : b ∈ closedSimplex s := (simplexBarycentre_mem_openSimplex hne).1
  have hbt : b ∈ closedSimplex t := closedSimplex_mono hst hbs
  set c : ℝ := (s.card : ℝ)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 hne))
  set D := T.chartDerivative (T.extend b) t
  set L := D b
  set R := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - (2 : ℝ) • Q
  set lin := ContinuousLinearMap.id ℝ (Fin T.numVertices → ℝ) - (2 : ℝ) • parallelPart s
  set h : (Fin T.numVertices → ℝ) → Fin T.numVertices → ℝ := fun x => x - b
  set l := 𝓝[closedSimplex t] b
  have hpar : ∀ x ∈ closedSimplex t, h x ∈ parallelVectors t := fun x hx =>
    ⟨by simp [h, Finset.sum_sub_distrib, hx.1.2, hbt.1.2],
      fun v hv => by simp [h, hx.2 v hv, hbt.2 v hv]⟩
  obtain ⟨δ, hδ, hK⟩ := exists_mul_norm_le (parallelVectors t)
    (fun a => ((1 - a) * c) • L.comp lin + a • R.comp L) (by fun_prop) fun a ha w hw h0 => by
    set κ := (1 - a) * c + a
    have hκ : 0 < κ := by
      rcases ha.1.eq_or_lt with rfl | ha'
      · simpa [κ] using hc0
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ha.2) hc0.le) ha'
    have hπ := parallelPart_mem hne hw.1
    have hmem : L (parallelPart s w) ∈ T.chartPlane s :=
      ⟨_, hπ, T.chartDerivative_apply_of_subset ht hst hbs hπ⟩
    have e0 : κ • L w = ((1 - a) * c * 2) • L (parallelPart s w) + (a * 2) • Q (L w) := by
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
        ContinuousLinearMap.id_apply, lin, R, map_sub, map_smul, smul_sub, smul_smul] at h0
      rw [← sub_eq_zero, ← h0, add_smul]
      abel
    have hw' : L w ∈ T.chartPlane s := by
      rw [← (T.chartPlane s).smul_mem_iff hκ.ne', e0]
      exact add_mem (Submodule.smul_mem _ _ hmem) (Submodule.smul_mem _ _ (hQ _))
    obtain ⟨w', hw's, hww'⟩ := id hw'
    have hinj : ∀ u ∈ parallelVectors t, L u = 0 → u = 0 := fun u hu =>
      T.chartDerivative_eq_zero ht hbt (mem_chart_source _ _) hu
    have hwe : w = w' := sub_eq_zero.1 <| hinj _ (sub_mem hw (parallelVectors_mono hst hw's)) <| by
      rw [map_sub, sub_eq_zero, ← hww']
      exact T.chartDerivative_apply_of_subset ht hst hbs hw's
    rw [hQ' _ hw', parallelPart_eq_self (hwe ▸ hw's), ← add_smul] at e0
    have : κ • L w = 0 := by
      rw [show (1 - a) * c * 2 + a * 2 = κ + κ by ring, add_smul κ κ] at e0
      exact left_eq_add.1 e0
    exact hinj w hw ((smul_eq_zero.1 this).resolve_left hκ.ne')
  -- first order terms
  have hF : (fun x => simplexField x - c • lin (h x)) =o[l] h :=
    (isLittleO_simplexField_sub hne).mono (nhdsWithin_mono _ fun x hx => hx.1)
  have hFO : ∀ v, (fun x => simplexField x v) =O[l] fun x => ‖h x‖ := fun v => by
    have h1 : (fun x => simplexField x) =O[l] h :=
      (hF.isBigO.add ((lin.isBigO_comp h l).const_smul_left c)).congr_left fun x => by simp
    exact (IsBigO.of_bound' (.of_forall fun x => norm_le_pi_norm (simplexField x) v)).trans
      h1.norm_right
  have h1 : (fun x => D x (simplexField x) - c • L (lin (h x))) =o[l] h := by
    have hu : ∀ v ∈ t, Pi.single v (1 : ℝ) - b ∈ parallelVectors t := fun v hv =>
      ⟨by simp [Finset.sum_sub_distrib, hbt.1.2], fun u hu => by
        simp [Pi.single_eq_of_ne fun e : u = v => hu (e ▸ hv), hbt.2 u hu]⟩
    have h3 : (fun x => ∑ v ∈ t, simplexField x v •
        (D x (Pi.single v 1 - b) - L (Pi.single v 1 - b))) =o[l] h := by
      refine IsLittleO.fun_sum fun v hv => isLittleO_norm_right.1 ?_
      have := tendsto_sub_nhds_zero_iff.2 (T.continuousWithinAt_chartDerivative ht hbt (hu v hv))
      simpa using (hFO v).smul_isLittleO ((isLittleO_one_iff ℝ).2 this)
    refine (h3.add ((L.isBigO_comp _ l).trans_isLittleO hF)).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hexp : ∑ v ∈ t, simplexField x v • (Pi.single v (1 : ℝ) - b) = simplexField x := by
      have hz : ∀ v ∉ t, simplexField x v = 0 := fun v hv => by simp [simplexField, hx.2 v hv]
      rw [Finset.sum_subset t.subset_univ fun v _ hv => by simp [hz v hv]]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        sum_simplexField_eq_zero hx, zero_smul, sub_zero]
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [Finset.sum_congr rfl fun v _ => (smul_sub (simplexField x v) _ _).trans
      (congrArg₂ (· - ·) (map_smul (D x) _ _).symm (map_smul L _ _).symm),
      Finset.sum_sub_distrib, ← map_sum, ← map_sum, hexp]
    rw [map_sub, map_smul]
    abel
  have h2 : (fun x => φ (T.extend x) - φ (T.extend b) - L (h x)) =o[l] h :=
    (T.hasFDerivWithinAt_chartDerivative ht hbt (mem_chart_source _ _)).isLittleO
  set ε := δ / (2 + ‖R‖)
  have hε : 0 < ε := div_pos hδ (by positivity)
  filter_upwards [h1.def hε, h2.def hε, self_mem_nhdsWithin] with x hx1 hx2 hx hxb a ha h0
  have hV : e.continuousLinearMapAt ℝ (T.extend x) (T.stiefelField (T.extend x)) =
      D x (simplexField x) := by
    have hxr : x ∈ geometricRealization T.complex := mem_iUnion₂.2 ⟨t, ht, hx⟩
    have := T.stiefelField_homeo ht ⟨x, hxr⟩ hx
    rw [← T.toTriangulation.extend_apply ⟨x, hxr⟩] at this
    exact congrArg (e.continuousLinearMapAt ℝ (T.extend x)) this
  rw [hV] at h0
  have hle := hK a ha (h x) (hpar x hx)
  have heq : (((1 - a) * c) • L.comp lin + a • R.comp L) (h x) =
      -((1 - a) • (D x (simplexField x) - c • L (lin (h x))) +
        a • R (φ (T.extend x) - φ (T.extend b) - L (h x))) := by
    rw [eq_neg_iff_add_eq_zero, ← h0]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, R, map_sub, smul_sub, smul_smul]
    abel
  rw [heq, norm_neg] at hle
  have hpos : 0 < ‖h x‖ := norm_pos_iff.2 (sub_ne_zero.2 hxb)
  have h4 : ‖(1 - a) • (D x (simplexField x) - c • L (lin (h x))) +
      a • R (φ (T.extend x) - φ (T.extend b) - L (h x))‖ ≤ (1 + ‖R‖) * (ε * ‖h x‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, one_add_mul]
    refine add_le_add ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans hx1)
      ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans (R.le_opNorm_of_le hx2))
    · rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
    · rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [ha.1], ha.2⟩
  have h5 : (1 + ‖R‖) * ε < δ := by
    rw [mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg R]
  nlinarith

/-- Next to the barycentre of a simplex, in the chart there, the straight homotopy from the
singular field to the linear map negating the plane of the simplex and fixing the kernel of a
projection to it has no zero. -/
theorem eventually_straightHomotopy_ne_zero (hs : s ∈ T.complex.faces)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hQ : ∀ y, Q y ∈ T.chartPlane s) (hQ' : ∀ y ∈ T.chartPlane s, Q y = y) :
    let p := T.extend (simplexBarycentre s)
    let φ := extChartAt (𝓡 n) p
    ∀ᶠ q in 𝓝 p, q ≠ p → ∀ a ∈ Icc (0 : ℝ) 1,
      (1 - a) • (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _)
          p).continuousLinearMapAt ℝ q (T.stiefelField q) +
        a • ((φ q - φ p) - (2 : ℝ) • Q (φ q - φ p)) ≠ 0 := by
  intro p φ
  set b := simplexBarycentre s
  set e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _) p with he
  set Z : ℝ → M → EuclideanSpace ℝ (Fin n) := fun a q =>
    (1 - a) • e.continuousLinearMapAt ℝ q (T.stiefelField q) +
      a • ((φ q - φ p) - (2 : ℝ) • Q (φ q - φ p)) with hZ
  have hne : s.Nonempty := T.complex.isRelLowerSet_faces hs |>.1
  have hbo := simplexBarycentre_mem_openSimplex hne
  have hbr : b ∈ geometricRealization T.complex := mem_iUnion₂.2 ⟨s, hs, hbo.1⟩
  -- no zero next to the barycentre
  have hev : ∀ᶠ x in 𝓝[geometricRealization T.complex] b,
      x ≠ b → ∀ a ∈ Icc (0 : ℝ) 1, Z a (T.extend x) ≠ 0 := by
    rw [geometricRealization, nhdsWithin_biUnion T.complex.faces.toFinite]
    simp only [eventually_iSup]
    intro t ht
    by_cases hbt : b ∈ closedSimplex t
    · refine T.eventually_combination_ne_zero hs ht (fun v hv => ?_) Q hQ hQ'
      by_contra hvt
      exact (hbo.2 v hv).ne' (hbt.2 v hvt)
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds ((isClosed_closedSimplex t).isOpen_compl.mem_nhds hbt)]
        with x hx hx' using absurd hx hx'
  have hp : T.homeo.symm p = ⟨b, hbr⟩ := by
    rw [Homeomorph.symm_apply_eq]
    exact T.toTriangulation.extend_apply ⟨b, hbr⟩
  have hq : ∀ q, T.extend (T.homeo.symm q) = q := fun q => by
    rw [T.toTriangulation.extend_apply, Homeomorph.apply_symm_apply]
  have ht : Tendsto (fun q => (T.homeo.symm q : Fin T.numVertices → ℝ)) (𝓝 p)
      (𝓝[geometricRealization T.complex] b) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun q => (T.homeo.symm q).2⟩
    simpa [hp, Function.comp_def] using
      (continuous_subtype_val.comp T.homeo.symm.continuous).tendsto p
  filter_upwards [ht.eventually hev] with q h hqp a ha
  rw [← hq q]
  exact h (fun hx => hqp ((hq q).symm.trans (congrArg T.extend hx))) a ha

end SmoothTriangulation

end Canon
