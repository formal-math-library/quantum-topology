import Canon.Lemmas.Diagram.MarkedRealization.Tube
import Canon.Other.Proofs.Knot.Surface.BandLink
import Canon.Other.Proofs.Manifold.Orientation

/-!
# Vector fields along closed curves of a fibred three-manifold

A field of tangent vectors along a map is smooth exactly when its coefficients in a smooth frame
are. Along a closed curve of an oriented three-manifold there is a smooth closed frame that begins
with the velocity. If the manifold is fibred over a surface, a band along the curve whose shadow is
immersed goes with a field of vertical vectors that changes its sign around the curve exactly when
the band does.

## Main results

* `Published3.Links.AlongCurve.contDiff_coefficients`: the coefficients of a smooth field in a
  smooth frame are smooth.
* `Published3.Links.AlongCurve.exists_frame`: closed frames along closed curves.
* `Published3.Links.AlongCurve.exists_vertical`: vertical fields along closed curves.
-/

noncomputable section

open Set Function Bundle Module
open scoped Manifold ContDiff Topology

namespace Published3.Links.AlongCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*} [Fintype ι]
  {f : ι → X → E} {c : X → M}

/-- A linear combination, with smooth coefficients, of smooth fields of tangent vectors along one
map is smooth. -/
theorem contMDiff_combination (hc : ContMDiff 𝓘(ℝ, X) I ∞ c)
    (hf : ∀ i, ContMDiff 𝓘(ℝ, X) I.tangent ∞ fun x => (⟨c x, f i x⟩ : TangentBundle I M))
    {a : X → ι → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContMDiff 𝓘(ℝ, X) I.tangent ∞ fun x => (⟨c x, ∑ i, a x i • f i x⟩ : TangentBundle I M) := by
  intro x₀
  rw [contMDiffAt_totalSpace]
  refine ⟨hc x₀, ?_⟩
  set e := trivializationAt E (TangentSpace I) (c x₀) with he
  have h2 : ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, E) ∞
      (fun x => ∑ i, a x i • (e (⟨c x, f i x⟩ : TangentBundle I M)).2) x₀ :=
    ContMDiffAt.sum fun i _ => (contDiff_pi.1 ha i).contMDiff.contMDiffAt.smul
      (contMDiffAt_totalSpace.1 (hf i x₀)).2
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [(e.open_baseSet.preimage hc.continuous).mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I) (c x₀))] with x hx
  let A : E ≃ₗ[ℝ] E := e.linearEquivAt ℝ (c x) hx
  show A (∑ i, a x i • f i x) = ∑ i, a x i • A (f i x)
  simp only [map_sum, map_smul]

/-- **Coefficients in a frame.**  The coefficients of a smooth field of tangent vectors in a smooth
frame are smooth. -/
theorem contDiff_coefficients [FiniteDimensional ℝ E] [Nonempty ι] (hc : ContMDiff 𝓘(ℝ, X) I ∞ c)
    (hf : ∀ i, ContMDiff 𝓘(ℝ, X) I.tangent ∞ fun x => (⟨c x, f i x⟩ : TangentBundle I M))
    (hli : ∀ x, LinearIndependent ℝ fun i => f i x) (hcard : Fintype.card ι = finrank ℝ E)
    {w : X → E} (hw : ContMDiff 𝓘(ℝ, X) I.tangent ∞ fun x => (⟨c x, w x⟩ : TangentBundle I M))
    {a : X → ι → ℝ} (ha : ∀ x, w x = ∑ i, a x i • f i x) : ContDiff ℝ ∞ a := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro x₀
  set e := trivializationAt E (TangentSpace I) (c x₀) with he
  have h1 : ∀ i, ContDiffAt ℝ ∞ (fun x => (e (⟨c x, f i x⟩ : TangentBundle I M)).2) x₀ := fun i =>
    (contMDiffAt_totalSpace.1 (hf i x₀)).2.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun x => (e (⟨c x, w x⟩ : TangentBundle I M)).2) x₀ :=
    (contMDiffAt_totalSpace.1 (hw x₀)).2.contDiffAt
  let B : X → (ι → ℝ) →L[ℝ] E := fun x =>
    ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).smulRight
      (e (⟨c x, f i x⟩ : TangentBundle I M)).2
  have hB : ContDiffAt ℝ ∞ B x₀ := ContDiffAt.sum fun i _ =>
    ((ContinuousLinearMap.smulRightL ℝ (ι → ℝ) E) (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ι => ℝ) i)).contDiff.contDiffAt.comp x₀ (h1 i)
  have hmem : ∀ᶠ x in 𝓝 x₀, c x ∈ e.baseSet := (e.open_baseSet.preimage hc.continuous).mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I) (c x₀))
  have key : ∀ x (_ : c x ∈ e.baseSet),
      (e (⟨c x, w x⟩ : TangentBundle I M)).2 = B x (a x) ∧ (B x).IsInvertible := by
    intro x hx
    let A : E ≃ₗ[ℝ] E := e.linearEquivAt ℝ (c x) hx
    have h5 : ∀ y : ι → ℝ, B x y = A (∑ i, y i • f i x) := by
      intro y
      rw [map_sum]
      simp only [B, sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
        map_smul]
      rfl
    refine ⟨?_, ?_⟩
    · rw [h5, ← ha x]
      rfl
    · let b := basisOfLinearIndependentOfCardEqFinrank (hli x) hcard
      refine ⟨(b.equivFun.symm.trans A).toContinuousLinearEquiv, ?_⟩
      ext y : 1
      refine Eq.trans ?_ (h5 y).symm
      show A (b.equivFun.symm y) = _
      rw [Basis.equivFun_symm_apply]
      simp [b]
  have h7 : ContDiffAt ℝ ∞
      (fun x => (B x).inverse ((e (⟨c x, w x⟩ : TangentBundle I M)).2)) x₀ :=
    (((key x₀ hmem.self_of_nhds).2.contDiffAt_map_inverse (n := ∞)).comp x₀ hB).clm_apply h2
  refine h7.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with x hx
  exact ((key x hx).2.inverse_apply_eq.2 (key x hx).1).symm

/-- A smooth field of tangent vectors has smooth coefficients in a smooth frame. -/
theorem exists_coefficients [FiniteDimensional ℝ E] [Nonempty ι] (hc : ContMDiff 𝓘(ℝ, X) I ∞ c)
    (hf : ∀ i, ContMDiff 𝓘(ℝ, X) I.tangent ∞ fun x => (⟨c x, f i x⟩ : TangentBundle I M))
    (hli : ∀ x, LinearIndependent ℝ fun i => f i x) (hcard : Fintype.card ι = finrank ℝ E)
    {w : X → E} (hw : ContMDiff 𝓘(ℝ, X) I.tangent ∞ fun x => (⟨c x, w x⟩ : TangentBundle I M)) :
    ∃ a : X → ι → ℝ, ContDiff ℝ ∞ a ∧ ∀ x, w x = ∑ i, a x i • f i x := by
  let b := fun x => basisOfLinearIndependentOfCardEqFinrank (hli x) hcard
  have h : ∀ x, w x = ∑ i, (b x).equivFun (w x) i • f i x := fun x => by
    conv_lhs => rw [← (b x).sum_equivFun (w x)]
    simp [b]
  exact ⟨_, contDiff_coefficients hc hf hli hcard hw h, h⟩

variable {F : Type*} [TopologicalSpace F] [T2Space F] {o : Manifold.Orientation I M} {p : M → F}

omit [IsManifold I ∞ M] in
/-- The differential of a map with a period does not change when the period is added. -/
lemma mfderiv_add_period {Φ : X → M} (hΦ : MDifferentiable 𝓘(ℝ, X) I Φ) {v : X}
    (h : ∀ x, Φ (x + v) = Φ x) (x : X) :
    (mfderiv 𝓘(ℝ, X) I Φ (x + v) : X →L[ℝ] E) = mfderiv 𝓘(ℝ, X) I Φ x := by
  have h1 : HasMFDerivAt 𝓘(ℝ, X) 𝓘(ℝ, X) (fun x => x + v) x (ContinuousLinearMap.id ℝ X) :=
    ((hasFDerivAt_id x).add_const v).hasMFDerivAt
  have h2 := ((hΦ (x + v)).hasMFDerivAt.comp (f := fun x => x + v) x h1).mfderiv
  rw [show Φ ∘ (fun x => x + v) = Φ from funext h] at h2
  exact h2.symm

/-- **Closed frames.**  An immersed closed curve in the interior of a fibred oriented three-manifold
carries a smooth closed frame whose first vector is the velocity. -/
theorem exists_frame (hE : finrank ℝ E = 3) (hfib : Skein.Fibred.IsFibred o p) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ) I ∞ c) (hper : ∀ t, c (t + 1) = c t)
    (himm : ∀ t, (Canon.curveVelocity I c t : E) ≠ 0) (hint : ∀ t, I.IsInteriorPoint (c t)) :
    ∃ f : Fin 3 → ℝ → E,
      (∀ i, ContMDiff 𝓘(ℝ) I.tangent ∞ fun t => (⟨c t, f i t⟩ : TangentBundle I M)) ∧
      (∀ i t, f i (t + 1) = f i t) ∧ (∀ t, f 0 t = Canon.curveVelocity I c t) ∧
      ∀ t, LinearIndependent ℝ fun i => f i t := by
  have hinj : ∀ t, Injective (mfderiv 𝓘(ℝ) I c t) := fun t => by
    let L : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ) I c t
    show Injective L
    refine (injective_iff_map_eq_zero L).2 fun x hx => ?_
    have h : L x = x • L 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    exact (smul_eq_zero.1 (h.symm.trans hx)).resolve_right (himm t)
  obtain ⟨Φ, hΦ, hΦper, hΦc, hΦbij⟩ :=
    Skein.Fibred.exists_contMDiff_thickening hE hfib one_pos hc hper hinj hint
  let v : Fin 3 → ℝ × ℝ × ℝ := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]
  let A : ℝ → ℝ × ℝ × ℝ →L[ℝ] E := fun t => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Φ (t, 0, 0)
  refine ⟨fun i t => A t (v i), fun i => ?_, fun i t => ?_, fun t => ?_, fun t => ?_⟩
  · have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞ fun t : ℝ =>
        (⟨(t, 0, 0), v i⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) := by
      have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞ fun x : ℝ × ℝ × ℝ =>
          (⟨x, v i⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) :=
        contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
      exact h2.comp (f := fun t : ℝ => ((t, 0, 0) : ℝ × ℝ × ℝ)) (ContDiff.contMDiff (by fun_prop))
    refine ((hΦ.contMDiff_tangentMap (m := ∞) (by simp)).comp h1).congr fun t => ?_
    exact TotalSpace.ext (hΦc t).symm HEq.rfl
  · have h := mfderiv_add_period (hΦ.mdifferentiable (by simp)) (v := (1, 0, 0))
      (fun x => by
        rw [show x + (1, 0, 0) = (x.1 + 1, x.2.1, x.2.2) by ext <;> simp]
        exact hΦper x.1 x.2.1 x.2.2) (t, 0, 0)
    have e : ((t, 0, 0) : ℝ × ℝ × ℝ) + (1, 0, 0) = (t + 1, 0, 0) := by simp
    rw [e] at h
    exact DFunLike.congr_fun h (v i)
  · have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun t : ℝ => ((t, 0, 0) : ℝ × ℝ × ℝ)) t
        ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
      ((hasFDerivAt_id t).prodMk (hasFDerivAt_const ((0 : ℝ), (0 : ℝ)) t)).hasMFDerivAt
    have h2 := ((hΦ.mdifferentiableAt (x := (t, 0, 0)) (by simp)).hasMFDerivAt.comp
      (f := fun t : ℝ => ((t, 0, 0) : ℝ × ℝ × ℝ)) t h1).mfderiv
    rw [show Φ ∘ (fun t : ℝ => ((t, 0, 0) : ℝ × ℝ × ℝ)) = c from funext hΦc] at h2
    exact (DFunLike.congr_fun h2 (1 : ℝ)).symm
  · have h1 : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      simp only [v, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk] at hg
      fin_cases i <;> simp_all
    exact h1.map' (A t).toLinearMap (LinearMap.ker_eq_bot.2 (hΦbij t).1)

/-- Two linear combinations of independent vectors are equal only if the coefficients are. -/
lemma eq_of_sum_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {v : ι → V}
    (hv : LinearIndependent ℝ v) {a b : ι → ℝ} (h : ∑ i, a i • v i = ∑ i, b i • v i) : a = b := by
  funext i
  refine sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hv (fun i => a i - b i) ?_ i)
  simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]

/-- **The sign of a band.**  Around a closed curve in an oriented three-manifold, two fields of
vectors that make with the velocity a frame at every point are multiplied by the same sign. -/
theorem sign_eq (hE : finrank ℝ E = 3) (hfib : Skein.Fibred.IsFibred o p) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ) I ∞ c) (hper : ∀ t, c (t + 1) = c t) (hint : ∀ t, I.IsInteriorPoint (c t))
    {w q : ℝ → E} (hw : ContMDiff 𝓘(ℝ) I.tangent ∞ fun t => (⟨c t, w t⟩ : TangentBundle I M))
    (hq : ContMDiff 𝓘(ℝ) I.tangent ∞ fun t => (⟨c t, q t⟩ : TangentBundle I M)) {ε ε' : ℝ}
    (hwper : ∀ t, w (t + 1) = ε • w t) (hqper : ∀ t, q (t + 1) = ε' • q t)
    (hli : ∀ t, LinearIndependent ℝ ![(Canon.curveVelocity I c t : E), w t, q t]) : 0 < ε * ε' := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨f, hf, hfper, hf0, hfli⟩ := exists_frame hE hfib hc hper (fun t => (hli t).ne_zero 0) hint
  obtain ⟨a, ha, haw⟩ := exists_coefficients hc hf hfli (by simp [hE]) hw
  obtain ⟨b, hb, hbq⟩ := exists_coefficients hc hf hfli (by simp [hE]) hq
  have ha1 : ∀ t, a (t + 1) = ε • a t := fun t => eq_of_sum_eq (hfli t) (by
    have := haw (t + 1)
    simp only [hfper, hwper, haw t, Finset.smul_sum, smul_smul] at this
    simpa using this.symm)
  have hb1 : ∀ t, b (t + 1) = ε' • b t := fun t => eq_of_sum_eq (hfli t) (by
    have := hbq (t + 1)
    simp only [hfper, hqper, hbq t, Finset.smul_sum, smul_smul] at this
    simpa using this.symm)
  let δ : ℝ → ℝ := fun t => a t 1 * b t 2 - a t 2 * b t 1
  have hδ : Continuous δ := by
    have h1 := fun i => (contDiff_pi.1 ha i).continuous
    have h2 := fun i => (contDiff_pi.1 hb i).continuous
    exact ((h1 1).mul (h2 2)).sub ((h1 2).mul (h2 1))
  have hδ0 : ∀ t, δ t ≠ 0 := by
    intro t h0
    have h1 : ∀ x y : ℝ, x * a t 1 + y * b t 1 = 0 → x * a t 2 + y * b t 2 = 0 →
        x = 0 ∧ y = 0 := by
      intro x y h1 h2
      have h3 : ∑ i, (![-(x * a t 0 + y * b t 0), x, y] : Fin 3 → ℝ) i •
          (![(Canon.curveVelocity I c t : E), w t, q t] : Fin 3 → E) i = 0 := by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ← hf0, haw t, hbq t]
        linear_combination (norm := module) h1 • f 1 t + h2 • f 2 t
      have h4 := Fintype.linearIndependent_iff.1 (hli t) _ h3
      exact ⟨h4 1, h4 2⟩
    simp only [δ] at h0
    have h2 := h1 (b t 1) (-a t 1) (by ring) (by linarith)
    have h3 := h1 (b t 2) (-a t 2) (by linarith) (by ring)
    exact one_ne_zero (h1 1 0 (by linarith [h2.2]) (by linarith [h3.2])).1
  have hδ1 : δ 1 = ε * ε' * δ 0 := by
    have h1 := ha1 0
    have h2 := hb1 0
    rw [zero_add] at h1 h2
    simp only [δ, h1, h2, Pi.smul_apply, smul_eq_mul]
    ring
  by_contra hneg
  have h1 : δ 1 * δ 0 ≤ 0 := by
    rw [hδ1]
    nlinarith [mul_self_nonneg (δ 0), not_lt.1 hneg]
  have h2 : (0 : ℝ) ∈ range δ := by
    rcases mul_nonpos_iff.1 h1 with h | h
    · exact mem_range_of_exists_le_of_exists_ge hδ ⟨0, h.2⟩ ⟨1, h.1⟩
    · exact mem_range_of_exists_le_of_exists_ge hδ ⟨1, h.1⟩ ⟨0, h.2⟩
  obtain ⟨t, ht⟩ := h2
  exact hδ0 t ht

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [ChartedSpace H' F] [IsManifold J ∞ F]

/-- **Vertical fields.**  Let a closed curve in a three-manifold fibred over a surface carry a field
of vectors, closed up to a sign, whose shadow is nowhere tangent to the shadow of the curve. Then
the curve carries a field of nonzero vertical vectors that is closed up to the same sign. -/
theorem exists_vertical (hE : finrank ℝ E = 3) (hE' : finrank ℝ E' = 2)
    (hfib : Skein.Fibred.IsFibred o p) (hp : ContMDiff I J ∞ p) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ) I ∞ c) (hper : ∀ t, c (t + 1) = c t) (hint : ∀ t, I.IsInteriorPoint (c t))
    {w : ℝ → E} (hw : ContMDiff 𝓘(ℝ) I.tangent ∞ fun t => (⟨c t, w t⟩ : TangentBundle I M)) {ε : ℝ}
    (hε : ε ≠ 0) (hwper : ∀ t, w (t + 1) = ε • w t)
    (hli : ∀ t, LinearIndependent ℝ
      ![Canon.differential I J p (c t) (Canon.curveVelocity I c t : E),
        Canon.differential I J p (c t) (w t)]) :
    ∃ q : ℝ → E, ContMDiff 𝓘(ℝ) I.tangent ∞ (fun t => (⟨c t, q t⟩ : TangentBundle I M)) ∧
      (∀ t, Canon.differential I J p (c t) (q t) = 0) ∧ (∀ t, q t ≠ 0) ∧
      ∀ t, q (t + 1) = ε • q t := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos (by omega)
  have himm : ∀ t, (Canon.curveVelocity I c t : E) ≠ 0 := fun t h => by
    exact (hli t).ne_zero 0 ((congrArg (Canon.differential I J p (c t)) h).trans (map_zero _))
  obtain ⟨f, hf, hfper, hf0, hfli⟩ := exists_frame hE hfib hc hper himm hint
  obtain ⟨a, ha, haw⟩ := exists_coefficients hc hf hfli (by simp [hE]) hw
  let P : ℝ → E →L[ℝ] E' := fun t => Canon.differential I J p (c t)
  have hP : ∀ t, P (t + 1) = P t := fun t => congrArg (fun y => Canon.differential I J p y) (hper t)
  have hcp : ContMDiff 𝓘(ℝ) J ∞ fun t => p (c t) := hp.comp hc
  have hpush : ∀ v : ℝ → E,
      ContMDiff 𝓘(ℝ) I.tangent ∞ (fun t => (⟨c t, v t⟩ : TangentBundle I M)) →
      ContMDiff 𝓘(ℝ) J.tangent ∞ (fun t => (⟨p (c t), P t (v t)⟩ : TangentBundle J F)) :=
    fun v hv => (hp.contMDiff_tangentMap (m := ∞) (by simp)).comp hv
  -- a field transverse to the band, and the coefficients of its shadow
  let n : ℝ → Fin 3 → ℝ := fun t => ![0, -a t 2, a t 1]
  have hai := contDiff_pi.1 ha
  have hn : ContDiff ℝ ∞ n := contDiff_pi.2 fun i => by
    fin_cases i
    · exact contDiff_const
    · exact (hai 2).neg
    · exact hai 1
  obtain ⟨b, hb, hbn⟩ := exists_coefficients (f := ![fun t => P t (f 0 t), fun t => P t (w t)]) hcp
    (fun i => by
      fin_cases i
      · exact hpush _ (hf 0)
      · exact hpush _ hw)
    (fun t => by
      have h := hli t
      rw [← hf0 t] at h
      convert h using 1
      funext i
      fin_cases i <;> rfl) (by simp [hE'])
    (hpush _ (contMDiff_combination hc hf hn))
  have hbn' : ∀ t, P t (∑ i, n t i • f i t) = b t 0 • P t (f 0 t) + b t 1 • P t (w t) := fun t => by
    have := hbn t
    rwa [Fin.sum_univ_two] at this
  have hlin : ∀ t, LinearIndependent ℝ ![P t (f 0 t), P t (w t)] := fun t => by
    rw [hf0]
    exact hli t
  -- the periods of the coefficients
  have ha1 : ∀ t, a (t + 1) = ε • a t := fun t => eq_of_sum_eq (hfli t) (by
    have := haw (t + 1)
    simp only [hfper, hwper, haw t, Finset.smul_sum, smul_smul] at this
    simpa using this.symm)
  have hn1 : ∀ t, n (t + 1) = ε • n t := fun t => by
    funext i
    have := ha1 t
    fin_cases i <;> simp [n, this]
  have hb1 : ∀ t, b (t + 1) 0 = ε * b t 0 ∧ b (t + 1) 1 = b t 1 := by
    intro t
    have h1 := hbn' (t + 1)
    simp only [hP, hfper, hwper, hn1, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
      map_smul, hbn' t] at h1
    have h2 := LinearIndependent.pair_iff.1 (hlin t) (ε * b t 0 - b (t + 1) 0)
      (ε * b t 1 - b (t + 1) 1 * ε) (by linear_combination (norm := module) h1)
    exact ⟨by linarith [h2.1], mul_right_cancel₀ hε (by linarith [h2.2])⟩
  -- the vertical field in the frame
  let κ : ℝ → Fin 3 → ℝ := fun t => n t - b t 0 • Pi.single 0 1 - b t 1 • a t
  have hbi := contDiff_pi.1 hb
  have hκ : ContDiff ℝ ∞ κ :=
    (hn.sub ((hbi 0).smul contDiff_const)).sub ((hbi 1).smul ha)
  have hsum : ∀ t, ∑ i, κ t i • f i t = ∑ i, n t i • f i t - b t 0 • f 0 t - b t 1 • w t := by
    intro t
    simp only [κ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, Finset.sum_sub_distrib,
      mul_smul, ← Finset.smul_sum, haw t]
    simp [Pi.single_apply]
  refine ⟨fun t => ∑ i, κ t i • f i t, contMDiff_combination hc hf hκ, fun t => ?_, fun t h0 => ?_,
    fun t => ?_⟩
  · show P t (∑ i, κ t i • f i t) = 0
    rw [hsum, map_sub, map_sub, map_smul, map_smul, hbn' t]
    abel
  · have h1 : κ t = 0 := eq_of_sum_eq (hfli t) (h0.trans (by simp))
    have h2 : ∀ i, n t i - b t 0 * (Pi.single 0 1 : Fin 3 → ℝ) i - b t 1 * a t i = 0 := congrFun h1
    have h3 : a t 1 - b t 1 * a t 2 = 0 := by simpa [n] using h2 2
    have h4 : (1 + b t 1 ^ 2) * a t 2 = 0 := by
      have : -a t 2 - b t 1 * a t 1 = 0 := by simpa [n] using h2 1
      linear_combination -this - b t 1 * h3
    replace h4 : a t 2 = 0 := (mul_eq_zero.1 h4).resolve_left (by positivity)
    have h5 : a t 1 = 0 := by rw [h4] at h3; linarith
    have h6 : w t = a t 0 • f 0 t := by rw [haw, Fin.sum_univ_three, h4, h5]; simp
    have h7 := LinearIndependent.pair_iff.1 (hlin t) (a t 0) (-1) (by rw [h6, map_smul]; module)
    exact absurd h7.2 (by norm_num)
  · refine (hsum (t + 1)).trans (Eq.trans ?_ (congrArg (ε • ·) (hsum t).symm))
    simp only [hfper, hwper, hn1, (hb1 _).1, (hb1 _).2, Pi.smul_apply, smul_eq_mul, mul_smul,
      ← Finset.smul_sum]
    module

end Published3.Links.AlongCurve
