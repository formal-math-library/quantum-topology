/-
Natural thickenings of pieces of surfaces in an oriented three-manifold.
-/
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Manifold3.SolidTorusOrientation
import Canon.Lemmas.FurtherNotions.KirbySlide.TransverseField

/-!
# Natural thickenings of surfaces

A piece of a surface in an oriented three-manifold may be thickened to a map of its product with a
line that preserves orientation.  Here this is done in a natural way, as by the exponential map and
the unit normal field of a Riemannian metric: the thickening depends on the germs of the piece
alone, and a motion of the plane carries thickenings to thickenings.

## Main results

* `Manifold.exists_thickening`: the natural thickening near a compact set.
-/

open Set Function Filter Topology Module Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section Flows

variable {ι : Type*} {V : ι → (x : M) → TangentSpace I x} {Θ : ι → ℝ → M → M}

omit [IsManifold I ∞ M] in
/-- Flows followed one after another for times in fixed proportions: the velocity at the start. -/
theorem hasMFDerivAt_foldr_flow
    (hΘ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => Θ i p.1 p.2)
    (h0 : ∀ i x, Θ i 0 x = x) (hV : ∀ i x, IsMIntegralCurve (fun t => Θ i t x) (V i)) (a : ι → ℝ)
    (m : M) (l : List ι) :
    l.foldr (fun i x => Θ i (0 * a i) x) m = m ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) I (fun h : ℝ => l.foldr (fun i x => Θ i (h * a i) x) m) 0
        (ContinuousLinearMap.toSpanSingleton ℝ (l.map fun i => a i • (V i m : E)).sum :
          ℝ →L[ℝ] E) := by
  induction l with
  | nil =>
    refine ⟨rfl, (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) m (0 : ℝ)).congr_mfderiv ?_⟩
    exact (ContinuousLinearMap.ext fun x => (smul_zero x).symm :
      (0 : ℝ →L[ℝ] E) = ContinuousLinearMap.toSpanSingleton ℝ (0 : E))
  | cons i l ih =>
    obtain ⟨ih0, ih⟩ := ih
    refine ⟨by rw [List.foldr_cons, ih0, zero_mul, h0], ?_⟩
    set g : ℝ → M := fun h => l.foldr (fun i x => Θ i (h * a i) x) m with hg
    let F : ℝ × M → M := fun p => Θ i p.1 p.2
    have hF : HasMFDerivAt (𝓘(ℝ, ℝ).prod I) I F (0, m)
        ((ContinuousLinearMap.toSpanSingleton ℝ (V i m : E)).coprod (ContinuousLinearMap.id ℝ E) :
          ℝ × E →L[ℝ] E) := by
      have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I F (0, m) :=
        (hΘ i).mdifferentiable (by simp) _
      refine h1.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext fun v => ?_)
      refine (mfderiv_prod_eq_add_apply h1).trans (congrArg₂ (· + ·) ?_ ?_)
      · have e : ∀ x, x = m → (V i x : E) = V i m := by
          rintro _ rfl
          rfl
        exact (DFunLike.congr_fun (hV i m 0).mfderiv v.1).trans
          (congrArg (fun w : E => v.1 • w) (e _ (h0 i m)))
      · have e : (fun z : M => F (0, z)) = id := funext fun z => h0 i z
        change mfderiv I I (fun z : M => F (0, z)) m v.2 = v.2
        rw [e, mfderiv_id]
        rfl
    have hk : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun h : ℝ => (h * a i, g h)) 0
        (((ContinuousLinearMap.toSpanSingleton ℝ (a i)) : ℝ →L[ℝ] ℝ).prod
          (ContinuousLinearMap.toSpanSingleton ℝ (l.map fun i => a i • (V i m : E)).sum) :
            ℝ →L[ℝ] ℝ × E) := by
      refine HasMFDerivAt.prodMk ?_ ih
      have h1 : HasDerivAt (fun h : ℝ => h * a i) (a i) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (a i)
      exact h1.hasFDerivAt.hasMFDerivAt
    have hk0 : ((0 : ℝ) * a i, g 0) = ((0 : ℝ), m) := Prod.ext (zero_mul _) ih0
    rw [← hk0] at hF
    refine (hF.comp (0 : ℝ) hk).congr_mfderiv (ContinuousLinearMap.ext fun (x : ℝ) => ?_)
    change (x • a i) • (V i m : E) + x • (l.map fun i => a i • (V i m : E)).sum =
      x • (a i • (V i m : E) + (l.map fun i => a i • (V i m : E)).sum)
    rw [smul_add, smul_assoc]

omit [IsManifold I ∞ M] in
/-- Flows followed one after another for times that depend smoothly on a parameter. -/
theorem contMDiffAt_foldr_flow
    (hΘ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => Θ i p.1 p.2)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ι → F → ℝ} {p : F → M} {x : F}
    (ha : ∀ i, ContDiffAt ℝ ∞ (a i) x) (hp : ContMDiffAt 𝓘(ℝ, F) I ∞ p x) (l : List ι) :
    ContMDiffAt 𝓘(ℝ, F) I ∞ (fun y => l.foldr (fun i z => Θ i (a i y) z) (p y)) x := by
  induction l with
  | nil => exact hp
  | cons i l ih => exact (hΘ i).contMDiffAt.comp x ((ha i).contMDiffAt.prodMk ih)

end Flows

section Side

open FurtherNotions.KirbySlide

variable (o : Orientation I M) (B : Basis (Fin 3) ℝ E) (hE : finrank ℝ E = 3)

/-- A map of the thickened plane preserves orientation where its vertical velocity points to the
positive side of the plane. -/
theorem preservesAt_of_side_pos {P : ℝ × ℂ → M} {z : ℝ × ℂ}
    (h : 0 < o.sign (B.reindex (finCongr hE.symm)).orientation (P z) *
      B.det ![mfderiv 𝓘(ℝ, ℝ × ℂ) I P z ((0, 1) : ℝ × ℂ),
        mfderiv 𝓘(ℝ, ℝ × ℂ) I P z ((0, Complex.I) : ℝ × ℂ),
        mfderiv 𝓘(ℝ, ℝ × ℂ) I P z ((1, 0) : ℝ × ℂ)]) :
    (Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt o P z := by
  let L : ℝ × ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℂ) I P z
  let v : Fin 3 → E := fun i => L (Manifold3.realComplexBasis i)
  have hv : B.det ![L (0, 1), L (0, Complex.I), L (1, 0)] = B.det v := by
    have e : v = ![L (1, 0), L (0, 1), L (0, Complex.I)] := by
      ext i
      fin_cases i
      · exact congrArg L Manifold3.realComplexBasis_zero
      · exact congrArg L Manifold3.realComplexBasis_one
      · exact congrArg L Manifold3.realComplexBasis_two
    rw [e, det_triple, det_triple]
    ring
  have hne : B.det v ≠ 0 := by
    rw [← hv]
    exact right_ne_zero_of_mul h.ne'
  obtain ⟨hli, hsp⟩ := B.is_basis_iff_det.2 hne.isUnit
  let b : Basis (Fin 3) ℝ E := Basis.mk hli hsp.ge
  have hb : ⇑b = v := Basis.coe_mk _ _
  let A : (ℝ × ℂ) ≃ₗ[ℝ] E := Manifold3.realComplexBasis.equiv b (Equiv.refl _)
  have hA : (A : (ℝ × ℂ) →ₗ[ℝ] E) = (L : (ℝ × ℂ) →ₗ[ℝ] E) :=
    Manifold3.realComplexBasis.ext fun i => by
      change A (Manifold3.realComplexBasis i) = L (Manifold3.realComplexBasis i)
      rw [Basis.equiv_apply, Equiv.refl_apply, hb]
  refine ⟨A, fun w => LinearMap.congr_fun hA w, ?_⟩
  let B' : Basis (Fin (finrank ℝ E)) ℝ E := B.reindex (finCongr hE.symm)
  let b' : Basis (Fin (finrank ℝ E)) ℝ E := b.reindex (finCongr hE.symm)
  have h1 : _root_.Orientation.reindex ℝ E (finCongr A.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ (ℝ × ℂ))) A Manifold3.stdOrientationRealComplex) =
        b'.orientation := by
    rw [Manifold3.stdOrientationRealComplex_eq, ← Basis.orientation_map,
      ← Basis.orientation_reindex]
    congr 1
    apply Basis.eq_of_apply_eq
    intro i
    simp [A, b', Basis.reindex_apply]
  refine h1.trans ?_
  have h2 : B'.det b' = B.det v := by
    rw [Basis.det_reindex, Basis.coe_reindex, hb]
    rfl
  have h3 : B'.orientation = b'.orientation ↔ 0 < B.det v := by
    rw [Basis.orientation_eq_iff_det_pos, h2]
  change 0 < _ * B.det ![L (0, 1), L (0, Complex.I), L (1, 0)] at h
  rw [hv] at h
  by_cases hs : @Eq (_root_.Orientation ℝ E (Fin (finrank ℝ E))) (o.toFun (P z)) B'.orientation
  · rw [Orientation.sign_of_eq hs, one_mul] at h
    exact (h3.2 h).symm.trans hs.symm
  · rw [Orientation.sign_of_ne hs, neg_one_mul, Left.neg_pos_iff] at h
    have h4 := (Basis.orientation_ne_iff_eq_neg B' b'.orientation).1 fun e => h.not_gt (h3.1 e.symm)
    have h5 := (Basis.orientation_ne_iff_eq_neg B' (o.toFun (P z))).1 hs
    exact h4.trans h5.symm

variable {o B hE}

/-- The derivative of a map of the plane, read in a chart. -/
theorem tangentCoordChange_mfderiv_apply {p : ℂ → M} {z : ℂ} {x₀ : M}
    (hp : MDifferentiableAt 𝓘(ℝ, ℂ) I p z) (hz : p z ∈ (chartAt H x₀).source) (a : ℂ) :
    tangentCoordChange I (p z) x₀ (p z) (mfderiv 𝓘(ℝ, ℂ) I p z a) =
      fderiv ℝ (extChartAt I x₀ ∘ p) z a := by
  have h := mfderiv_comp z (mdifferentiableAt_extChartAt (I := I) hz) hp
  rw [mfderiv_extChartAt_eq_tangentCoordChange hz, mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h a).symm

variable (I B)

/-- The determinant of the two derivatives of the map `p` of the plane, read in the chart at `x₀`,
and the vector `e`, times the number `f x` at the point `x` of the surface. -/
def areaCovector (x₀ : M) (f : M → ℝ) (e : E) (p : ℂ → M) (z : ℂ) : ℝ :=
  f (p z) * B.det
    ![fderiv ℝ (extChartAt I x₀ ∘ p) z 1, fderiv ℝ (extChartAt I x₀ ∘ p) z Complex.I, e]

variable {I B} {x₀ : M} {f : M → ℝ} {e : E} {p q : ℂ → M} {z : ℂ}

omit [IsManifold I ∞ M] in
/-- The area depends on the germ of the piece. -/
theorem areaCovector_congr (h : p =ᶠ[𝓝 z] q) :
    areaCovector I B x₀ f e p z = areaCovector I B x₀ f e q z := by
  rw [areaCovector, areaCovector, h.self_of_nhds, (h.fun_comp (extChartAt I x₀)).fderiv_eq]

/-- The area is smooth. -/
theorem contDiffAt_areaCovector [FiniteDimensional ℝ E] (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hs : tsupport f ⊆ (chartAt H x₀).source) (hp : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ p z) :
    ContDiffAt ℝ ∞ (areaCovector I B x₀ f e p) z := by
  by_cases hz : p z ∈ tsupport f
  · have h1 : ContDiffAt ℝ ∞ (extChartAt I x₀ ∘ p) z :=
      ((contMDiffAt_extChartAt' (hs hz)).comp z hp).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (extChartAt I x₀ ∘ p)) z := h1.fderiv_right (by simp)
    have h3 : ∀ (a : ℂ) (i : Fin 3),
        ContDiffAt ℝ ∞ (fun z => B.repr (fderiv ℝ (extChartAt I x₀ ∘ p) z a) i) z := fun a i =>
      (LinearMap.toContinuousLinearMap (B.coord i)).contDiff.contDiffAt.comp z
        (h2.clm_apply contDiffAt_const)
    unfold areaCovector
    refine ((hf.contMDiffAt.comp z hp).contDiffAt).mul ?_
    simp only [det_triple]
    fun_prop (disch := assumption)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hp.continuousAt.eventually
      ((isClosed_tsupport f).isOpen_compl.mem_nhds hz)] with w hw
    rw [areaCovector, image_eq_zero_of_notMem_tsupport hw, zero_mul]

/-- A linear map of the plane multiplies the area by its determinant. -/
theorem det_triple_comp (D : ℂ →L[ℝ] E) (L : ℂ →L[ℝ] ℂ) (e : E) :
    B.det ![D (L 1), D (L Complex.I), e] = L.det * B.det ![D 1, D Complex.I, e] := by
  have h : ∀ w : ℂ, D w = w.re • D 1 + w.im • D Complex.I := fun w => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have hL : L.det = (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  rw [h (L 1), h (L Complex.I), hL, det_triple, det_triple]
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

/-- The area of a piece after a change of coordinates. -/
theorem areaCovector_comp (hs : tsupport f ⊆ (chartAt H x₀).source) {g : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ}
    (hg : HasFDerivAt g L z) (hp : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ p (g z)) :
    areaCovector I B x₀ f e (p ∘ g) z = L.det * areaCovector I B x₀ f e p (g z) := by
  by_cases hz : p (g z) ∈ tsupport f
  · have h1 : ContDiffAt ℝ ∞ (extChartAt I x₀ ∘ p) (g z) :=
      ((contMDiffAt_extChartAt' (hs hz)).comp (g z) hp).contDiffAt
    have h2 : fderiv ℝ (extChartAt I x₀ ∘ p ∘ g) z =
        (fderiv ℝ (extChartAt I x₀ ∘ p) (g z)).comp L :=
      ((h1.differentiableAt (by simp)).hasFDerivAt.comp z hg).fderiv
    rw [areaCovector, areaCovector, h2, comp_apply, mul_left_comm, ← det_triple_comp]
    rfl
  · rw [areaCovector, areaCovector, comp_apply, image_eq_zero_of_notMem_tsupport hz, zero_mul,
      zero_mul, mul_zero]

/-- The field with constant coordinates `e` in a chart lies on the side of the surface that the area
tells. -/
theorem areaCovector_mul_side {u : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    (hp : MDifferentiableAt 𝓘(ℝ, ℂ) I p z) (hz : p z ∈ (chartAt H x₀).source) :
    o.sign u x₀ * areaCovector I B x₀ f e p z *
        side o u B p z (f (p z) • chartField (I := I) x₀ e (p z)) =
      o.sign u (p z) * o.sign u x₀ * (tangentCoordChange I (p z) x₀ (p z)).det *
        (f (p z) * B.det ![mfderiv 𝓘(ℝ, ℂ) I p z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I p z Complex.I,
          chartField (I := I) x₀ e (p z)]) ^ 2 := by
  have h1 : tangentCoordChange I (p z) x₀ (p z) (chartField (I := I) x₀ e (p z)) = e :=
    (tangentCoordChange_comp (I := I) (v := e) (by
      simp only [extChartAt_source]
      exact ⟨⟨hz, mem_chart_source H _⟩, hz⟩)).trans
      (tangentCoordChange_self (by rwa [extChartAt_source]))
  have h2 := det_triple_apply B (tangentCoordChange I (p z) x₀ (p z))
    (mfderiv 𝓘(ℝ, ℂ) I p z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I p z Complex.I)
    (chartField (I := I) x₀ e (p z))
  rw [h1, tangentCoordChange_mfderiv_apply hp hz, tangentCoordChange_mfderiv_apply hp hz] at h2
  have h3 := side_add_smul o u B (p := p) z (chartField (I := I) x₀ e (p z)) 0 (f (p z)) 0
  rw [smul_zero, add_zero, zero_mul, add_zero] at h3
  refine (congrArg (o.sign u x₀ * areaCovector I B x₀ f e p z * ·) h3).trans ?_
  unfold areaCovector side
  rw [h2]
  ring

variable (o B) in
/-- The side of a sum of vectors. -/
theorem side_sum {ι : Type*} (u : _root_.Orientation ℝ E (Fin (finrank ℝ E))) (p : ℂ → M) (z : ℂ)
    (s : Finset ι) (v : ι → E) : side o u B p z (∑ i ∈ s, v i) = ∑ i ∈ s, side o u B p z (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := side_add_smul o u B (p := p) z 0 0 0 0
    rw [smul_zero, add_zero, zero_mul, add_zero] at h
    exact h
  | insert i s hi ih =>
    have h := side_add_smul o u B (p := p) z (v i) (∑ i ∈ s, v i) 1 1
    rw [one_smul, one_smul, one_mul, one_mul] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h, ih]

/-- **Natural thickenings.**  Near a compact set `K` of interior points of an oriented
three-manifold every map `p` of the plane extends to a map `T p` of its product with the line, so
that `T p` is smooth where `p` is smooth, preserves orientation at the points of `K` where `p` is an
immersion, depends on the germs of `p` alone, and is compatible with changes of coordinates of the
plane, of which the determinant scales the line. -/
theorem exists_thickening [FiniteDimensional ℝ E] [T2Space M] (o : Orientation I M)
    (hE : finrank ℝ E = 3) {K : Set M} (hK : IsCompact K) (hKi : K ⊆ I.interior M) :
    ∃ T : (ℂ → M) → ℝ × ℂ → M, (∀ p z, T p (0, z) = p z) ∧
      (∀ p z, ContMDiffAt 𝓘(ℝ, ℂ) I ∞ p z → ∀ t, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ (T p) (t, z)) ∧
      (∀ p z, ContMDiffAt 𝓘(ℝ, ℂ) I ∞ p z → Injective (mfderiv 𝓘(ℝ, ℂ) I p z) → p z ∈ K →
        (Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt o (T p)
          (0, z)) ∧
      (∀ p q z, p =ᶠ[𝓝 z] q → ∀ t, T p (t, z) = T q (t, z)) ∧
      ∀ p g (L : ℂ →L[ℝ] ℂ) z, HasFDerivAt g L z → ContMDiffAt 𝓘(ℝ, ℂ) I ∞ p (g z) →
        ∀ t, T (p ∘ g) (t, z) = T p (L.det * t, g z) := by
  let B : Basis (Fin 3) ℝ E := finBasisOfFinrankEq ℝ E hE
  let u : _root_.Orientation ℝ E (Fin (finrank ℝ E)) := (B.reindex (finCongr hE.symm)).orientation
  have hloc : ∀ x₀ : K, ∃ f : SmoothBumpFunction I (x₀ : M), tsupport f ⊆
      I.interior M ∩ {x | 0 < o.sign u x * o.sign u x₀ * (tangentCoordChange I x x₀ x).det} :=
    fun x₀ => by
      have h1 : I.interior M ∩
          {x | 0 < o.sign u x * o.sign u x₀ * (tangentCoordChange I x x₀ x).det} ∈ 𝓝 (x₀ : M) :=
        inter_mem ((ModelWithCorners.isOpen_interior (I := I) (n := ∞) (by simp)).mem_nhds
          (hKi x₀.2)) (o.eventually_sign_mul_det_pos u x₀)
      obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) (x₀ : M)).mem_iff.1 h1
      exact ⟨f, hf⟩
  choose f hf using hloc
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover' (fun x hx => support (f ⟨x, hx⟩))
    fun x hx => (f ⟨x, hx⟩).support_mem_nhds
  let V : K × Fin 3 → (x : M) → TangentSpace I x := fun i x =>
    f i.1 x • chartField (I := I) (i.1 : M) (B i.2) x
  have hV : ∀ i, ContMDiff I I.tangent ∞ (fun x => (⟨x, V i x⟩ : TangentBundle I M)) := fun i =>
    ContMDiffOn.smul_section_of_tsupport (f i.1).contMDiff.contMDiffOn
      (chartAt H (i.1 : M)).open_source (f i.1).tsupport_subset_chartAt_source
      (contMDiffOn_chartField (i.1 : M) (B i.2))
  have hflow := fun i => exists_contMDiff_flow (hV i) (K := tsupport (f i.1))
    (f i.1).hasCompactSupport (fun x hx => (hf i.1 hx).1) fun x hx => by
      show f i.1 x • _ = _
      rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  choose Θ hΘ hΘ0 hΘV _ using hflow
  let w : (ℂ → M) → K × Fin 3 → ℂ → ℝ := fun p i z =>
    o.sign u (i.1 : M) * areaCovector I B (i.1 : M) (f i.1) (B i.2) p z
  let S : Finset (K × Fin 3) := s ×ˢ Finset.univ
  let T : (ℂ → M) → ℝ × ℂ → M := fun p x =>
    S.toList.foldr (fun i m => Θ i (x.1 * w p i x.2) m) (p x.2)
  have hT0 : ∀ p z, T p (0, z) = p z := fun p z =>
    (hasMFDerivAt_foldr_flow hΘ hΘ0 hΘV (fun i => w p i z) (p z) S.toList).1
  have hTs : ∀ p z, ContMDiffAt 𝓘(ℝ, ℂ) I ∞ p z → ∀ t,
      ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ (T p) (t, z) := fun p z hp t => by
    refine contMDiffAt_foldr_flow (F := ℝ × ℂ) (x := (t, z)) (a := fun i x => x.1 * w p i x.2)
      (p := fun x => p x.2) hΘ (fun i => ?_) (hp.comp (t, z) contDiff_snd.contMDiff.contMDiffAt) _
    have h1 : ContDiffAt ℝ ∞ (w p i) z := contDiffAt_const.mul
      (contDiffAt_areaCovector (f i.1).contMDiff (f i.1).tsupport_subset_chartAt_source hp)
    have h2 : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ => w p i x.2) (t, z) :=
      ContDiffAt.comp (g := w p i) (f := Prod.snd) (t, z) h1 contDiff_snd.contDiffAt
    exact contDiff_fst.contDiffAt.mul h2
  refine ⟨T, hT0, hTs, fun p z hp hinj hz => ?_, fun p q z h t => ?_, fun p g L z hg hp t => ?_⟩
  · refine preservesAt_of_side_pos o B hE ?_
    let L : ℝ × ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℂ) I (T p) (0, z)
    let l : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) I p z
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) I (T p) (0, z) :=
      (hTs p z hp 0).mdifferentiableAt (by simp)
    have h1 : ∀ a : ℂ, L (0, a) = l a := fun a => by
      have hj : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) (fun w : ℂ => ((0 : ℝ), w)) z
          (ContinuousLinearMap.inr ℝ ℝ ℂ) := (hasFDerivAt_prodMk_right (0 : ℝ) z).hasMFDerivAt
      have h' : ∀ f : ℂ → M, T p ∘ (fun w : ℂ => ((0 : ℝ), w)) = f →
          (mfderiv 𝓘(ℝ, ℂ) I f z : ℂ →L[ℝ] E) = L.comp (ContinuousLinearMap.inr ℝ ℝ ℂ) := by
        rintro _ rfl
        exact (hd.hasMFDerivAt.comp z hj).mfderiv
      exact (DFunLike.congr_fun (h' p (funext fun w => hT0 p w)) a).symm
    have h2 : L (1, 0) = ∑ i ∈ S, w p i z • (V i (p z) : E) := by
      have hj : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) (fun t : ℝ => (t, z)) 0
          (ContinuousLinearMap.inl ℝ ℝ ℂ) := (hasFDerivAt_prodMk_left (0 : ℝ) z).hasMFDerivAt
      have h3 := (hasMFDerivAt_foldr_flow hΘ hΘ0 hΘV (fun i => w p i z) (p z) S.toList).2
      refine (DFunLike.congr_fun ((hd.hasMFDerivAt.comp 0 hj).mfderiv.symm.trans h3.mfderiv)
        (1 : ℝ)).trans ?_
      refine (one_smul ℝ _).trans ?_
      exact Finset.sum_map_toList S fun i => w p i z • (V i (p z) : E)
    let V' : K × Fin 3 → E := fun i => V i (p z)
    let χ : K × Fin 3 → E := fun i => chartField (I := I) (i.1 : M) (B i.2) (p z)
    have hsmul : ∀ (a : ℝ) (v : E), side o u B p z (a • v) = a * side o u B p z v := fun a v => by
      have h := side_add_smul o u B (p := p) z v 0 a 0
      rwa [smul_zero, add_zero, zero_mul, add_zero] at h
    have hpd : MDifferentiableAt 𝓘(ℝ, ℂ) I p z := hp.mdifferentiableAt (by simp)
    have hterm : ∀ i : K × Fin 3, p z ∈ tsupport (f i.1) → ∃ c : ℝ, 0 < c ∧
        side o u B p z (w p i z • V' i) = c * (f i.1 (p z) * B.det ![l 1, l Complex.I, χ i]) ^ 2 :=
      fun i hi => ⟨_, (hf i.1 hi).2, (hsmul _ _).trans
        (areaCovector_mul_side hpd ((f i.1).tsupport_subset_chartAt_source hi))⟩
    have h4 : 0 < side o u B p z (∑ i ∈ S, w p i z • V' i) := by
      rw [side_sum]
      refine Finset.sum_pos' (fun i _ => ?_) ?_
      · by_cases hi : p z ∈ tsupport (f i.1)
        · obtain ⟨c, hc, e⟩ := hterm i hi
          rw [e]
          positivity
        · have e : V' i = 0 := by
            show f i.1 (p z) • χ i = 0
            rw [image_eq_zero_of_notMem_tsupport hi, zero_smul]
          rw [e, smul_zero, ← zero_smul ℝ (0 : E), hsmul, zero_mul]
      · obtain ⟨x₀, hx₀, hzx⟩ := mem_iUnion₂.1 (hs hz)
        have hsign : o.sign u (p z) ≠ 0 := by
          unfold Orientation.sign
          split_ifs <;> norm_num
        obtain ⟨v, hv⟩ := exists_det_triple_pos B (linearIndependent_apply hinj) hsign
        obtain ⟨a, ha⟩ : ∃ a, side o u B p z (χ (x₀, a)) ≠ 0 := by
          by_contra! h0
          have hzs : p z ∈ (chartAt H (x₀ : M)).source :=
            (f x₀).tsupport_subset_chartAt_source (subset_tsupport _ hzx)
          let τ : E →L[ℝ] E := tangentCoordChange I (p z) x₀ (p z)
          let τ' : E →L[ℝ] E := tangentCoordChange I (x₀ : M) (p z) (p z)
          have h6 : τ' (τ v) = v := (tangentCoordChange_comp (I := I) (v := v) (by
            simp only [extChartAt_source]
            exact ⟨⟨mem_chart_source H _, hzs⟩, mem_chart_source H _⟩)).trans
            (tangentCoordChange_self (mem_extChartAt_source _))
          have h7 : v = ∑ a, B.repr (τ v) a • χ (x₀, a) := by
            nth_rw 1 [← h6, ← B.sum_repr (τ v)]
            rw [map_sum]
            exact Finset.sum_congr rfl fun a _ => map_smul τ' _ _
          have h8 : side o u B p z v = 0 := by
            rw [h7, side_sum]
            exact Finset.sum_eq_zero fun a _ => by rw [hsmul, h0, mul_zero]
          exact hv.ne' h8
        refine ⟨(x₀, a), Finset.mem_product.2 ⟨hx₀, Finset.mem_univ _⟩, ?_⟩
        obtain ⟨c, hc, e⟩ := hterm (x₀, a) (subset_tsupport _ hzx)
        rw [e]
        exact mul_pos hc (sq_pos_of_ne_zero (mul_ne_zero hzx (right_ne_zero_of_mul ha)))
    have h5 : o.sign u (T p (0, z)) = o.sign u (p z) := by rw [hT0]
    refine lt_of_lt_of_eq h4 ?_
    change _ = o.sign u (T p (0, z)) * B.det ![L (0, 1), L (0, Complex.I), L (1, 0)]
    rw [h5, h1, h1, h2]
    rfl
  · show S.toList.foldr (fun i m => Θ i (t * w p i z) m) (p z) =
      S.toList.foldr (fun i m => Θ i (t * w q i z) m) (q z)
    have e : ∀ i, w p i z = w q i z := fun i => congrArg _ (areaCovector_congr h)
    simp only [e, h.self_of_nhds]
  · show S.toList.foldr (fun i m => Θ i (t * w (p ∘ g) i z) m) (p (g z)) =
      S.toList.foldr (fun i m => Θ i (_ * t * w p i (g z)) m) (p (g z))
    have e : ∀ i, t * w (p ∘ g) i z = L.det * t * w p i (g z) := fun i => by
      show t * (_ * areaCovector I B _ _ _ (p ∘ g) z) = _ * t * (_ * areaCovector I B _ _ _ p (g z))
      rw [areaCovector_comp (f i.1).tsupport_subset_chartAt_source hg hp]
      ring
    simp only [e]

end Side

end Manifold
