import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Linearization

/-!
# The gauge action on multiplicative cochains

An equivariant family of matrices on the indices acts on the matrices of the edges by
`A(x, y) ↦ C(x) A(x, y) C(y)⁻¹`. In coordinates on base tuples the action is analytic near zero
and its derivative subtracts the coboundary.

## Main results

* `Canon.CoreCover.gauge`
* `Canon.CoreCover.hasFDerivAt_gauge`
* `Canon.CoreCover.eventually_edgeHom_gauge`
-/

noncomputable section

open Set Filter Asymptotics
open scoped MatrixGroups Matrix.Norms.Operator Topology

namespace Canon

open UpperHalfSpace3

namespace CoreCover

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {c : V → UpperHalfSpace3} {r : ℝ}

/-- The matrix that values on base indices give to an index. -/
def vertexMatrix (v : baseTuples Γ g h c r 0 → Sl2) (x : Γ × V) : SL(2, ℂ) :=
  Sl2.toSL (spread v ![x])

/-- Translation twists the matrix of an index. -/
theorem vertexMatrix_translate {v : baseTuples Γ g h c r 0 → Sl2}
    (hv : ∀ s, Sl2.disc (v s) ∈ Complex.slitPlane) (γ : Γ) (x : Γ × V) :
    vertexMatrix v (γ * x.1, x.2) = twist γ.1 (vertexMatrix v x) := by
  have ht : translate γ ![x] = ![(γ * x.1, x.2)] := funext fun j => by fin_cases j; rfl
  rw [vertexMatrix, vertexMatrix, ← ht, spread_translate]
  refine Sl2.toSL_adjoint _ ?_
  by_cases hs : Meets g h c r ![x]
  · rw [spread_of_meets v hs]
    exact Sl2.disc_adjoint_mem_slitPlane _ (hv _)
  · rw [spread_of_not_meets v hs]
    simp [Sl2.disc]

/-- The gauge action of values on base indices on values on base edges. -/
def gauge (v : baseTuples Γ g h c r 0 → Sl2) (u : baseTuples Γ g h c r 1 → Sl2)
    (s : baseTuples Γ g h c r 1) : Sl2 :=
  Sl2.ofMatrix (vertexMatrix v (s.1 0) * edgeHom u (FreeGroup.of (s.1 0, s.1 1)) *
    (vertexMatrix v (s.1 1))⁻¹).1

variable [Fintype (baseTuples Γ g h c r 0)] [Fintype (baseTuples Γ g h c r 1)]
  {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]

omit [Fintype (baseTuples Γ g h c r 1)] in
/-- The matrix of an index is to first order its value. -/
theorem isFirstOrder_vertexMatrix (x : Γ × V) :
    Sl2.IsFirstOrder (𝓝 0) id (fun v : baseTuples Γ g h c r 0 → Sl2 => vertexMatrix v x)
      fun v => spread v ![x] :=
  .toSL (spread_isBigO _ _ _) tendsto_id

omit [Fintype (baseTuples Γ g h c r 1)] in
/-- The matrix of an index is analytic near zero. -/
theorem analyticAt_vertexMatrix (hlin : ActsLinearly Γ 𝕜) (x : Γ × V) :
    AnalyticAt 𝕜 (fun v : baseTuples Γ g h c r 0 → Sl2 => (vertexMatrix v x).1) 0 :=
  ((Sl2.analyticAt_toSL (X := 0) (by simp [Sl2.disc])).restrictScalars (𝕜 := 𝕜)).comp_of_eq
    ((spreadL (g := g) (h := h) (c := c) (r := r) hlin ![x]).analyticAt 0)
    (map_zero (spreadL (g := g) (h := h) (c := c) (r := r) hlin ![x]))

omit [Fintype (baseTuples Γ g h c r 0)] [Fintype (baseTuples Γ g h c r 1)] in
/-- The gauge action fixes zero. -/
theorem gauge_zero : gauge (0 : baseTuples Γ g h c r 0 → Sl2) 0 = 0 := by
  funext s
  have hv : ∀ x : Γ × V, vertexMatrix (0 : baseTuples Γ g h c r 0 → Sl2) x = 1 := fun x => by
    rw [vertexMatrix]
    by_cases hs : Meets g h c r ![x]
    · rw [spread_of_meets _ hs, Pi.zero_apply, map_zero, Sl2.toSL_zero]
    · rw [spread_of_not_meets _ hs, Sl2.toSL_zero]
  rw [gauge, hv, hv, edgeHom_zero, inv_one, mul_one, mul_one, Matrix.SpecialLinearGroup.coe_one,
    Sl2.ofMatrix_one]
  rfl

/-- The gauge action is analytic at zero. -/
theorem analyticAt_gauge (hlin : ActsLinearly Γ 𝕜) :
    AnalyticAt 𝕜
      (fun x : (baseTuples Γ g h c r 0 → Sl2) × (baseTuples Γ g h c r 1 → Sl2) =>
        gauge x.1 x.2) 0 := by
  refine AnalyticAt.pi fun s => ((Sl2.ofMatrixL.restrictScalars 𝕜).analyticAt _).comp ?_
  have hv : ∀ y : Γ × V, AnalyticAt 𝕜
      (fun x : (baseTuples Γ g h c r 0 → Sl2) × (baseTuples Γ g h c r 1 → Sl2) =>
        (vertexMatrix x.1 y).1) 0 := fun y =>
    (analyticAt_vertexMatrix hlin y).comp_of_eq analyticAt_fst rfl
  have he : AnalyticAt 𝕜
      (fun x : (baseTuples Γ g h c r 0 → Sl2) × (baseTuples Γ g h c r 1 → Sl2) =>
        (edgeHom x.2 (FreeGroup.of (s.1 0, s.1 1))).1) 0 :=
    (analyticAt_edgeHom hlin _ (fun t => by simp [Sl2.disc])).comp_of_eq analyticAt_snd rfl
  simp only [Matrix.SpecialLinearGroup.coe_mul, Sl2.coe_inv_eq_trace_smul_sub]
  exact ((hv _).mul he).mul ((((LinearMap.toContinuousLinearMap
    (Matrix.traceLinearMap (Fin 2) ℂ ℂ)).restrictScalars 𝕜).analyticAt _ |>.comp
      (hv _) |>.smul analyticAt_const).sub (hv _))

/-- The derivative of the gauge action at zero subtracts the coboundary. -/
theorem hasFDerivAt_gauge (hlin : ActsLinearly Γ 𝕜) :
    HasFDerivAt (𝕜 := 𝕜)
      (fun x : (baseTuples Γ g h c r 0 → Sl2) × (baseTuples Γ g h c r 1 → Sl2) => gauge x.1 x.2)
      (ContinuousLinearMap.snd 𝕜 _ _ -
        (coboundaryL g h c r 0 hlin).comp (ContinuousLinearMap.fst 𝕜 _ _)) 0 := by
  refine hasFDerivAt_pi'.2 fun s => ?_
  have h1 : ∀ y : Γ × V, Sl2.IsFirstOrder
      (𝓝 (0 : (baseTuples Γ g h c r 0 → Sl2) × (baseTuples Γ g h c r 1 → Sl2))) id
      (fun x => vertexMatrix x.1 y) fun x => spread x.1 ![y] := fun y =>
    .toSL ((spread_isBigO _ _ _).trans (isBigO_fst_prod' (f' := id))) tendsto_id
  have h2 : Sl2.IsFirstOrder
      (𝓝 (0 : (baseTuples Γ g h c r 0 → Sl2) × (baseTuples Γ g h c r 1 → Sl2))) id
      (fun x => edgeHom x.2 (FreeGroup.of (s.1 0, s.1 1))) fun x =>
        spread x.2 ![s.1 0, s.1 1] := by
    simp only [edgeHom_of]
    exact .toSL ((spread_isBigO _ _ _).trans (isBigO_snd_prod' (f' := id))) tendsto_id
  refine (((h1 (s.1 0)).mul h2 tendsto_id).mul (h1 (s.1 1)).inv tendsto_id |>.congr_term
    fun x => ?_).hasFDerivAt ?_
  · have hs : ![s.1 0, s.1 1] = s.1 := funext fun j => by fin_cases j <;> rfl
    have e0 : s.1 ∘ Fin.succ = ![s.1 1] := funext fun j => by fin_cases j; rfl
    have e1 : s.1 ∘ (1 : Fin 2).succAbove = ![s.1 0] := funext fun j => by fin_cases j; rfl
    simp [coboundaryL_apply, hs, spread_coe, coboundary, s.2.1, Fin.sum_univ_two, e0, e1]
    abel
  · have h0 := congrFun (gauge_zero (g := g) (h := h) (c := c) (r := r) (Γ := Γ)) s
    have hv : ∀ y : Γ × V, vertexMatrix (0 : baseTuples Γ g h c r 0 → Sl2) y = 1 := fun y =>
      Subtype.ext (tendsto_nhds_unique
        ((analyticAt_vertexMatrix (actsLinearly_real (Γ := Γ)) y).continuousAt.tendsto)
        ((isFirstOrder_vertexMatrix y).tendsto tendsto_id))
    show vertexMatrix 0 _ * edgeHom 0 _ * (vertexMatrix 0 _)⁻¹ = 1
    rw [hv, hv, edgeHom_zero, inv_one, mul_one, mul_one]

/-- Near zero the gauge action conjugates the matrix of every meeting edge. -/
theorem eventually_edgeHom_gauge :
    ∀ᶠ x : (baseTuples Γ g h c r 0 → Sl2) × (baseTuples Γ g h c r 1 → Sl2) in 𝓝 0,
      (∀ s, Sl2.disc (x.1 s) ∈ Complex.slitPlane) ∧ ∀ p q, Meets g h c r ![p, q] →
        edgeHom (gauge x.1 x.2) (FreeGroup.of (p, q)) =
          vertexMatrix x.1 p * edgeHom x.2 (FreeGroup.of (p, q)) * (vertexMatrix x.1 q)⁻¹ := by
  have hlin : ActsLinearly Γ ℝ := actsLinearly_real
  have hcont : ∀ᶠ x : (baseTuples Γ g h c r 0 → Sl2) × (baseTuples Γ g h c r 1 → Sl2) in 𝓝 0,
      IsSmall (gauge x.1 x.2) :=
    ((analyticAt_gauge hlin).continuousAt.tendsto.mono_right (le_of_eq
      (congrArg 𝓝 gauge_zero))).eventually eventually_isSmall
  have hv : ∀ᶠ x : (baseTuples Γ g h c r 0 → Sl2) × (baseTuples Γ g h c r 1 → Sl2) in 𝓝 0,
      ∀ s, Sl2.disc (x.1 s) ∈ Complex.slitPlane :=
    eventually_all.2 fun s =>
      ((Sl2.continuous_disc.comp ((continuous_apply s).comp continuous_fst)).tendsto 0).eventually
        (Complex.isOpen_slitPlane.eventually_mem (by simp [Sl2.disc]))
  have hpos : ∀ᶠ x : (baseTuples Γ g h c r 0 → Sl2) × (baseTuples Γ g h c r 1 → Sl2) in 𝓝 0,
      ∀ s : baseTuples Γ g h c r 1, 0 < (vertexMatrix x.1 (s.1 0) *
        edgeHom x.2 (FreeGroup.of (s.1 0, s.1 1)) * (vertexMatrix x.1 (s.1 1))⁻¹).1.trace.re :=
    eventually_all.2 fun s => by
      have hfst : Tendsto (fun x : (baseTuples Γ g h c r 0 → Sl2) ×
          (baseTuples Γ g h c r 1 → Sl2) => x.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
      have hsnd : Tendsto (fun x : (baseTuples Γ g h c r 0 → Sl2) ×
          (baseTuples Γ g h c r 1 → Sl2) => x.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto' _ _ rfl
      have ha := ((isFirstOrder_vertexMatrix (g := g) (h := h) (c := c) (r := r)
        (s.1 0)).tendsto tendsto_id).comp hfst
      have hb := ((isFirstOrder_vertexMatrix (g := g) (h := h) (c := c) (r := r)
        (s.1 1)).inv.tendsto tendsto_id).comp hfst
      have he := (tendsto_edgeHom (g := g) (h := h) (c := c) (r := r)
        (FreeGroup.of (s.1 0, s.1 1))).comp hsnd
      have hm := (ha.mul he).mul hb
      rw [one_mul, one_mul] at hm
      refine ((Complex.continuous_re.comp continuous_id.matrix_trace).tendsto
        (1 : Matrix (Fin 2) (Fin 2) ℂ) |>.comp hm).eventually (isOpen_Ioi.eventually_mem ?_)
      simp [Matrix.trace_fin_two]
  have hu : ∀ᶠ x : (baseTuples Γ g h c r 0 → Sl2) × (baseTuples Γ g h c r 1 → Sl2) in 𝓝 0,
      IsSmall x.2 :=
    (continuous_snd.tendsto' 0 0 rfl).eventually eventually_isSmall
  filter_upwards [hcont, hv, hpos, hu] with x hg hx hp hu
  refine ⟨hx, fun p q hpq => ?_⟩
  set b : baseTuples Γ g h c r 1 := baseOf hpq
  have hw : FreeGroup.of (p, q) = translateWord p.1 (FreeGroup.of (b.1 0, b.1 1)) := by
    rw [translateWord, FreeGroup.map.of]
    simp [b, baseOf, translate]
  have hb0 : edgeHom (gauge x.1 x.2) (FreeGroup.of (b.1 0, b.1 1)) = vertexMatrix x.1 (b.1 0) *
      edgeHom x.2 (FreeGroup.of (b.1 0, b.1 1)) * (vertexMatrix x.1 (b.1 1))⁻¹ := by
    rw [edgeHom_of, show ![b.1 0, b.1 1] = b.1 from funext fun j => by fin_cases j <;> rfl,
      spread_coe]
    exact Sl2.toSL_ofMatrix (hp b)
  rw [hw, edgeHom_translateWord hg, hb0, map_mul, map_mul, map_inv,
    ← vertexMatrix_translate hx, ← vertexMatrix_translate hx, ← edgeHom_translateWord hu]
  simp [b, baseOf, translate]

end CoreCover

end Canon

end
