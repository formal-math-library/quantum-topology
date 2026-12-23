import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Orientation
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.SpaceTime

/-!
# The tangent planes of a cobordism as a smooth family

Near each of its points the tangent planes of a cobordism, also those at the two ends, are the
images of projections that depend smoothly on the point. Hence limits of tangent vectors are
tangent, and every tangent vector is a limit of tangent vectors at any points tending to its own.

## Main statements

* `LinkCobordism.exists_planeProjection`;
* `LinkCobordism.mem_tangentSpan_of_tendsto`, `LinkCobordism.exists_tendsto_tangentSpan`.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} (S : LinkCobordism L₀ L₁) {p : SpaceTime}

/-- In a chart of a cobordism the tangent vectors lie in the plane of the chart. -/
theorem apply_eq_zero_of_mem_tangentSpan
    {φ : OpenPartialHomeomorph SpaceTime (EuclideanSpace ℝ (Fin 4))}
    (hs : ContDiffOn ℝ ∞ φ φ.source)
    (hmem : ∀ x ∈ φ.source, x ∈ S.carrier ↔ 0 ≤ φ x 0 ∧ φ x 2 = 0 ∧ φ x 3 = 0) {p v : SpaceTime}
    (hp : p ∈ S.carrier) (hpφ : p ∈ φ.source) (hv : v ∈ tangentSpan S.carrier p) :
    fderiv ℝ φ p v 2 = 0 ∧ fderiv ℝ φ p v 3 = 0 := by
  have hd : HasFDerivAt φ (fderiv ℝ φ p) p :=
    ((hs.contDiffAt (φ.open_source.mem_nhds hpφ)).differentiableAt (by simp)).hasFDerivAt
  have key : ∀ k : Fin 4, (∀ x ∈ φ.source, x ∈ S.carrier → φ x k = 0) →
      fderiv ℝ φ p v k = 0 := fun k hk => by
    have h : HasFDerivAt (fun x => φ x k) ((EuclideanSpace.proj k).comp (fderiv ℝ φ p)) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp p hd
    refine LinearMap.mem_ker.1 (tangentSpan_le_ker (S := S.carrier) h ?_ hv)
    filter_upwards [nhdsWithin_le_nhds (φ.open_source.mem_nhds hpφ), self_mem_nhdsWithin]
      with x hx hxT
    rw [hk x hx hxT, hk p hpφ hp]
  exact ⟨key 2 fun x hx hxT => ((hmem x hx).1 hxT).2.1,
    key 3 fun x hx hxT => ((hmem x hx).1 hxT).2.2⟩

/-- Near a point a smooth family of projections onto the tangent planes. -/
theorem exists_planeProjection (hp : p ∈ S.carrier) :
    ∃ (U : Set SpaceTime) (P : SpaceTime → SpaceTime →L[ℝ] SpaceTime), IsOpen U ∧ p ∈ U ∧
      ContDiffOn ℝ ∞ P U ∧ ∀ x ∈ U, x ∈ S.carrier → ∀ v,
        P x v ∈ tangentSpan S.carrier x ∧ (v ∈ tangentSpan S.carrier x → P x v = v) := by
  obtain ⟨φ, hpφ, hs, hs', -, hmem⟩ := S.exists_chart p hp
  let e : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.single i (1 : ℝ))
  let π := e 0 + e 1
  let P : SpaceTime → SpaceTime →L[ℝ] SpaceTime := fun x =>
    (fderiv ℝ φ.symm (φ x)).comp (π.comp (fderiv ℝ φ x))
  refine ⟨φ.source, P, φ.open_source, hpφ, ?_, fun x hx hxS v => ?_⟩
  · exact ((hs'.fderiv_of_isOpen φ.open_target (by simp)).comp hs φ.mapsTo).clm_comp
      (contDiffOn_const.clm_comp (hs.fderiv_of_isOpen φ.open_source (by simp)))
  set D := fderiv ℝ φ x with hDdef
  set E' := fderiv ℝ φ.symm (φ x)
  have hD : HasFDerivAt φ D x :=
    ((hs.differentiableOn (by simp)).differentiableAt (φ.open_source.mem_nhds hx)).hasFDerivAt
  have hE : HasFDerivAt φ.symm E' (φ x) :=
    ((hs'.differentiableOn (by simp)).differentiableAt
      (φ.open_target.mem_nhds (φ.map_source hx))).hasFDerivAt
  have hED : ∀ w, E' (D w) = w := fun w => DFunLike.congr_fun
    (((hE.comp x hD).congr_of_eventuallyEq (eventually_of_mem (φ.open_source.mem_nhds hx)
      fun y hy => (φ.left_inv hy).symm)).unique (hasFDerivAt_id x)) w
  have hDE : ∀ z, D (E' z) = z := fun z => DFunLike.congr_fun
    ((((show HasFDerivAt φ D (φ.symm (φ x)) by rw [φ.left_inv hx]; exact hD).comp (φ x) hE
      ).congr_of_eventuallyEq (eventually_of_mem (φ.open_target.mem_nhds (φ.map_source hx))
      fun y hy => (φ.right_inv hy).symm)).unique (hasFDerivAt_id (φ x))) z
  -- the tangent plane in the chart
  let T : SpaceTime →ₗ[ℝ] ℝ × ℝ :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).comp D).prod
      ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).comp D)).toLinearMap
  have hle : tangentSpan S.carrier x ≤ LinearMap.ker T := fun w hw => by
    obtain ⟨h2, h3⟩ := S.apply_eq_zero_of_mem_tangentSpan hs hmem hxS hx hw
    simpa [T] using And.intro h2 h3
  have hsurj : LinearMap.range T = ⊤ := LinearMap.range_eq_top.2 fun z =>
    ⟨E' (z.1 • EuclideanSpace.single 2 1 + z.2 • EuclideanSpace.single 3 1), by simp [T, hDE]⟩
  have hker : tangentSpan S.carrier x = LinearMap.ker T := by
    obtain ⟨v₀, v₁, hli, heq, -⟩ := S.exists_curves hxS
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    have h := LinearMap.finrank_range_add_finrank_ker T
    rw [hsurj, finrank_top, Module.finrank_prod, Module.finrank_self,
      Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin] at h
    rw [heq, ← Matrix.range_cons_cons_empty, finrank_span_eq_card hli]
    simpa using (Nat.add_left_cancel (h.trans (show 3 + 1 = 1 + 1 + 2 by rfl))).le
  refine ⟨?_, fun hv => ?_⟩
  · rw [hker]
    simp [P, T, ← hDdef, hDE, π, e, E']
  · have hv' : D v 2 = 0 ∧ D v 3 = 0 := by simpa [T] using hle hv
    have : π (D v) = D v := by
      ext i
      fin_cases i <;> simp [π, e, hv'.1, hv'.2]
    simp [P, ← hDdef, this, E', hED]

variable {x : ℕ → SpaceTime} {v : SpaceTime}

/-- A limit of tangent vectors is tangent. -/
theorem mem_tangentSpan_of_tendsto (hx : ∀ n, x n ∈ S.carrier) (hxp : Tendsto x atTop (𝓝 p))
    {w : ℕ → SpaceTime} (hw : ∀ n, w n ∈ tangentSpan S.carrier (x n))
    (hwv : Tendsto w atTop (𝓝 v)) : v ∈ tangentSpan S.carrier p := by
  have hp : p ∈ S.carrier := S.isCompact.isClosed.mem_of_tendsto hxp (Eventually.of_forall hx)
  obtain ⟨U, P, hU, hpU, hP, hPv⟩ := S.exists_planeProjection hp
  have hlim : Tendsto (fun n => P (x n) (w n)) atTop (𝓝 (P p v)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (P p, v)).comp
      (((hP.continuousOn.continuousAt (hU.mem_nhds hpU)).tendsto.comp hxp).prodMk_nhds hwv)
  have hev : (fun n => P (x n) (w n)) =ᶠ[atTop] w := by
    filter_upwards [hxp.eventually (hU.mem_nhds hpU)] with n hn
    exact (hPv _ hn (hx n) _).2 (hw n)
  rw [← tendsto_nhds_unique (hlim.congr' hev) hwv]
  exact (hPv p hpU hp v).1

/-- A tangent vector is the limit of tangent vectors at any points tending to its own. -/
theorem exists_tendsto_tangentSpan (hp : p ∈ S.carrier) (hx : ∀ n, x n ∈ S.carrier)
    (hxp : Tendsto x atTop (𝓝 p)) (hv : v ∈ tangentSpan S.carrier p) :
    ∃ w : ℕ → SpaceTime, (∀ n, w n ∈ tangentSpan S.carrier (x n)) ∧
      Tendsto w atTop (𝓝 v) := by
  classical
  obtain ⟨U, P, hU, hpU, hP, hPv⟩ := S.exists_planeProjection hp
  refine ⟨fun n => if x n ∈ U then P (x n) v else 0, fun n => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    exacts [(hPv _ h (hx n) v).1, zero_mem _]
  have hlim : Tendsto (fun n => P (x n) v) atTop (𝓝 v) := by
    have h := ((ContinuousLinearMap.apply ℝ SpaceTime v).continuous.tendsto (P p)).comp
      ((hP.continuousOn.continuousAt (hU.mem_nhds hpU)).tendsto.comp hxp)
    simpa [comp_def, (hPv p hpU hp v).2 hv] using h
  refine hlim.congr' ?_
  filter_upwards [hxp.eventually (hU.mem_nhds hpU)] with n hn
  exact (if_pos hn).symm

end Canon.LinkCobordism
