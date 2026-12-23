/-
A split propagator at pairs with first point in a solid torus, less its slice at a point of the
core.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.TubeContraction
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.TubePairs
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.Split
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.CoreForm

/-!
# A split propagator over a solid torus

Let the solid torus of a component of a tube be far from infinity.  The pull-back of a split
propagator to the covered pairs with first point in the solid torus, less the pull-back of its
slice at the base point of the core, is smooth also where the second point is at infinity, closed
and periodic; its slice at the base point and its pull-back along second points at infinity
vanish.  Its integral along the core is a one-form, smooth and closed off the core, equal to the
core form of the propagator away from infinity.

## Main definitions and results

* `Manifold.SplitPropagator.tubeDifference`, with `isSmoothFormOn_tubeDifference`,
  `extDeriv_tubeDifference`, `isTimePeriodic_tubeDifference`.
* `Manifold.SplitPropagator.pullback_pairMap_eq`: the propagator in terms of the difference.
* `Manifold.SplitPropagator.coreIntegral`, `coreIntegral_eq_coreForm`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.SplitPropagator

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)
/-- The model of covered pairs. -/
private abbrev J₀ : ModelWithCorners ℝ ((E₃ × ℂ) × ℝ) (ModelProd (ModelProd E₃ ℂ) ℝ) :=
  ((𝓡 3).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E₃ M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- The pair of the base point of the core and the second point. -/
def baseMap (T : Knot.Tube L) (i : Fin n) (p : (M × ℂ) × ℝ) : M × M := (T i (0, 0), p.1.1)

/-- The covered pairs of distinct points with first point in the open solid torus and second point
off the base point of the core. -/
def tubeDomain (T : Knot.Tube L) (i : Fin n) : Set ((M × ℂ) × ℝ) :=
  {p | ‖p.1.2‖ < 1 ∧ T i (p.2, p.1.2) ≠ p.1.1 ∧ T i (0, 0) ≠ p.1.1}

variable [IsManifold (𝓡 3) ∞ M]

open Classical in
/-- The pull-back of `S + β` less that of its slice at the base point, the two parts of `S`
cancelling at infinity. -/
def tubeDifference (T : Knot.Tube L) (i : Fin n) (e : E₃ → M)
    (S β : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ) :
    (p : (M × ℂ) × ℝ) → TangentSpace J₀ p [⋀^Fin 2]→L[ℝ] ℝ := fun p =>
  (if p.1.1 = e 0 then 0
    else pullback J₀ I₂ (T.pairMap i) S p - pullback J₀ I₂ (baseMap T i) S p) +
  (pullback J₀ I₂ (T.pairMap i) β p - pullback J₀ I₂ (baseMap T i) β p)

/-- The integral of the difference along the core. -/
def coreIntegral (T : Knot.Tube L) (i : Fin n) (e : E₃ → M)
    (S β : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ) :
    (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ :=
  timeIntegral (pullback ((𝓡 3).prod 𝓘(ℝ)) J₀ tubeCore (tubeDifference T i e S β)) 0 (2 * Real.pi)

variable {T : Knot.Tube L} {i : Fin n}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The base map is smooth. -/
theorem contMDiff_baseMap : ContMDiff J₀ I₂ ∞ (baseMap T i) :=
  contMDiff_const.prodMk (contMDiff_fst.comp contMDiff_fst)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The domain is open. -/
theorem isOpen_tubeDomain [T2Space M] : IsOpen (tubeDomain T i) :=
  (isOpen_lt (continuous_fst.snd.norm) continuous_const).inter
    ((isOpen_ne_fun ((T.contMDiff i).continuous.comp
        (continuous_snd.prodMk continuous_fst.snd)) continuous_fst.fst).inter
      (isOpen_ne_fun continuous_const continuous_fst.fst))

variable {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {S β : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ} {G : M × M → E₃} {N : Set (M × M)}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Off infinity the propagator is the difference plus the slice at the base point. -/
theorem pullback_pairMap_eq {p : (M × ℂ) × ℝ} (hp : p.1.1 ≠ e 0) :
    pullback J₀ I₂ (T.pairMap i) (S + β) p =
      tubeDifference T i e S β p + pullback J₀ I₂ (baseMap T i) (S + β) p := by
  rw [pullback_add, pullback_add, Pi.add_apply, Pi.add_apply, tubeDifference, if_neg hp]
  abel

variable [T2Space M] (h : SplitPropagator o e r τ S β G N)
  (hfar : ∀ (θ : ℝ) (w : ℂ), ‖w‖ < 1 → T i (θ, w) ∉ e '' closedBall 0 (r / 2))
include h hfar

omit [T2Space M] in
/-- The solid torus misses infinity. -/
theorem apply_ne_infinity (θ : ℝ) {w : ℂ} (hw : ‖w‖ < 1) : T i (θ, w) ≠ e 0 := fun he =>
  hfar θ w hw (he ▸ mem_image_of_mem e (mem_closedBall_self (by linarith [h.standard.2.1])))

/-- The singular part of the difference is smooth, also at infinity where it is zero. -/
theorem exists_singular_eq : ∀ p ∈ tubeDomain T i, ∃ W : Set ((M × ℂ) × ℝ), IsOpen W ∧ p ∈ W ∧
    ∃ ν : (q : (M × ℂ) × ℝ) → TangentSpace J₀ q [⋀^Fin 2]→L[ℝ] ℝ, IsSmoothFormOn J₀ W ν ∧
      ∀ q ∈ W, tubeDifference T i e S β q =
        ν q + (pullback J₀ I₂ (T.pairMap i) β - pullback J₀ I₂ (baseMap T i) β) q := by
  classical
  intro p hp
  suffices hW : ∃ W : Set ((M × ℂ) × ℝ), IsOpen W ∧ p ∈ W ∧
      ∃ ν : (q : (M × ℂ) × ℝ) → TangentSpace J₀ q [⋀^Fin 2]→L[ℝ] ℝ, IsSmoothFormOn J₀ W ν ∧
      ∀ q ∈ W, (if q.1.1 = e 0 then 0
        else pullback J₀ I₂ (T.pairMap i) S q - pullback J₀ I₂ (baseMap T i) S q) = ν q by
    obtain ⟨W, hW, hpW, ν, hν, he⟩ := hW
    refine ⟨W, hW, hpW, ν, hν, fun q hq => ?_⟩
    rw [tubeDifference, he q hq]
    rfl
  by_cases hy : p.1.1 = e 0
  · -- near infinity the two parts are equal
    have key : ∀ Φ : (M × ℂ) × ℝ → M × M, ContMDiff J₀ I₂ ∞ Φ → (∀ q, (Φ q).2 = q.1.1) →
        (Φ p).1 ∉ e '' closedBall 0 (r / 2) →
        ∀ᶠ q in 𝓝 p, q.1.1 ≠ e 0 → Φ q ∈ finitePairs e →
          pullback J₀ I₂ Φ S q = pullback J₀ (𝓡 3) (fun q : (M × ℂ) × ℝ => q.1.1)
            (directionAngle (𝓡 3) (invertedEndField e r)) q := by
      intro Φ hΦ hΦ2 hfar'
      have ht : Tendsto Φ (𝓝 p) (𝓝 ((Φ p).1, e 0)) := by
        have := hΦ.continuous.tendsto p
        rwa [show Φ p = ((Φ p).1, e 0) from Prod.ext rfl (by rw [hΦ2, hy])] at this
      filter_upwards [ht.eventually (h.singular_eq_snd hfar')] with q hq _ hqF
      refine ContinuousAlternatingMap.ext fun v => ?_
      rw [pullback_apply, hq hqF, ← pullback_apply Φ (pullback I₂ (𝓡 3) Prod.snd
        (directionAngle (𝓡 3) (invertedEndField e r))) q v,
        pullback_pullback_at mdifferentiableAt_snd (hΦ.mdifferentiableAt (by simp)),
        show (fun y => (Φ y).2) = fun q : (M × ℂ) × ℝ => q.1.1 from funext hΦ2]
    have h1 := key _ (T.contMDiff_pairMap i) (fun _ => rfl) (hfar _ _ hp.1)
    have h0 := key _ contMDiff_baseMap (fun _ => rfl) (hfar 0 0 (by simp))
    obtain ⟨W, hWe, hW, hpW⟩ :=
      eventually_nhds_iff.1 ((h1.and h0).and (isOpen_tubeDomain.eventually_mem hp))
    refine ⟨W, hW, hpW, 0, isSmoothFormOn_zero, fun q hq => ?_⟩
    by_cases hq0 : q.1.1 = e 0
    · exact if_pos hq0
    · obtain ⟨⟨e1, e0⟩, hqD⟩ := hWe q hq
      rw [if_neg hq0, e1 hq0 ⟨hqD.2.1, apply_ne_infinity h hfar _ hqD.1, hq0⟩,
        e0 hq0 ⟨hqD.2.2, apply_ne_infinity h hfar _ (by simp), hq0⟩, sub_self]
      rfl
  · set W := tubeDomain T i ∩ {q | q.1.1 ≠ e 0}
    have hW : IsOpen W :=
      isOpen_tubeDomain.inter (isOpen_ne_fun continuous_fst.fst continuous_const)
    refine ⟨W, hW, ⟨hp, hy⟩,
      pullback J₀ I₂ (T.pairMap i) S - pullback J₀ I₂ (baseMap T i) S,
      (h.smoothOn_singular.pullback hW (fun q _ => T.contMDiff_pairMap i q) fun q hq =>
        ⟨hq.1.2.1, apply_ne_infinity h hfar _ hq.1.1, hq.2⟩).sub
      (h.smoothOn_singular.pullback hW (fun q _ => contMDiff_baseMap q) fun q hq =>
        ⟨hq.1.2.2, apply_ne_infinity h hfar _ (by simp), hq.2⟩), fun q hq => ?_⟩
    exact if_neg hq.2

/-- **The difference is smooth.** -/
theorem isSmoothFormOn_tubeDifference :
    IsSmoothFormOn J₀ (tubeDomain T i) (tubeDifference T i e S β) := by
  intro p hp
  obtain ⟨W, hW, hpW, ν, hν, he⟩ := exists_singular_eq h hfar p hp
  have hβ1 : IsSmoothFormOn J₀ W (pullback J₀ I₂ (T.pairMap i) β) :=
    (h.smooth.isSmoothFormOn univ).pullback hW
      (fun q _ => T.contMDiff_pairMap i q) (mapsTo_univ _ _)
  have hβ0 : IsSmoothFormOn J₀ W (pullback J₀ I₂ (baseMap T i) β) :=
    (h.smooth.isSmoothFormOn univ).pullback hW (fun q _ => contMDiff_baseMap q) (mapsTo_univ _ _)
  exact (hν.add (hβ1.sub hβ0)).congr hW he p hpW

/-- **The difference is closed.** -/
theorem extDeriv_tubeDifference {p : (M × ℂ) × ℝ} (hp : p ∈ tubeDomain T i) :
    extDeriv J₀ (tubeDifference T i e S β) p = 0 := by
  set W := tubeDomain T i ∩ {q | q.1.1 ≠ e 0}
  have hW : IsOpen W :=
    isOpen_tubeDomain.inter (isOpen_ne_fun continuous_fst.fst continuous_const)
  have hS := h.smoothOn_singular.add (h.smooth.isSmoothFormOn (finitePairs e))
  have hd : ∀ q ∈ finitePairs e, extDeriv I₂ (S + β) q = 0 := fun q hq => by
    rw [h.smoothOn_singular.extDeriv_add (h.smooth.isSmoothFormOn _) hq, h.extDeriv_smooth q hq,
      add_neg_cancel]
  have hm1 : MapsTo (T.pairMap i) W (finitePairs e) := fun q hq =>
    ⟨hq.1.2.1, apply_ne_infinity h hfar _ hq.1.1, hq.2⟩
  have hm0 : MapsTo (baseMap T i) W (finitePairs e) := fun q hq =>
    ⟨hq.1.2.2, apply_ne_infinity h hfar _ (by simp), hq.2⟩
  have hoff : ∀ q ∈ W, extDeriv J₀ (tubeDifference T i e S β) q = 0 := by
    intro q hq
    rw [extDeriv_congr_of_eqOn hW (η' := pullback J₀ I₂ (T.pairMap i) (S + β) -
        pullback J₀ I₂ (baseMap T i) (S + β))
      (fun z hz => by rw [Pi.sub_apply, pullback_pairMap_eq (T := T) (i := i) hz.2,
        add_sub_cancel_right]) hq,
      (hS.pullback hW (fun z _ => T.contMDiff_pairMap i z) hm1).extDeriv_sub
        (hS.pullback hW (fun z _ => contMDiff_baseMap z) hm0) hq,
      hS.extDeriv_pullback hW (fun z _ => T.contMDiff_pairMap i z) hm1 hq,
      hS.extDeriv_pullback hW (fun z _ => contMDiff_baseMap z) hm0 hq]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [ContinuousAlternatingMap.sub_apply, pullback_apply, pullback_apply, hd _ (hm1 hq),
      hd _ (hm0 hq)]
    exact sub_zero _
  by_cases hy : p.1.1 = e 0
  · refine ((isSmoothFormOn_tubeDifference h hfar).extDeriv isOpen_tubeDomain).eq_of_mem_closure
      (isSmoothFormOn_zero (U := tubeDomain T i)) (S := W) (fun q hq => hoff q hq) hp ?_
    have hd' : Dense ({e 0}ᶜ : Set M) :=
      dense_compl_singleton_iff_not_open.2 fun ho => by
        have hc : ContinuousOn e (ball (0 : E₃) 1) := fun w hw =>
          (h.standard.1.contMDiffAt hw).continuousAt.continuousWithinAt
        have h0 : ball (0 : E₃) 1 ∩ e ⁻¹' {e 0} = {0} := by
          refine Set.Subset.antisymm (fun w hw => h.standard.1.2.1 hw.1 (mem_ball_self one_pos) hw.2)
            ?_
          rintro _ rfl
          exact ⟨mem_ball_self one_pos, rfl⟩
        exact not_isOpen_singleton (0 : E₃) (h0 ▸ hc.isOpen_inter_preimage isOpen_ball ho)
    refine isOpen_tubeDomain.inter_closure ⟨hp, ?_⟩
    have : p ∈ closure ((Prod.fst ∘ Prod.fst : (M × ℂ) × ℝ → M) ⁻¹' {e 0}ᶜ) := by
      rw [← (isOpenMap_fst.comp isOpenMap_fst).preimage_closure_eq_closure_preimage
        (continuous_fst.comp continuous_fst), hd'.closure_eq]
      trivial
    exact this
  · exact hoff p ⟨hp, hy⟩

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] h hfar in
/-- **The difference is periodic** along the core. -/
theorem isTimePeriodic_tubeDifference (U : Set (M × ℂ)) :
    IsTimePeriodic (I := (𝓡 3).prod 𝓘(ℝ, ℂ)) U (2 * Real.pi) (tubeDifference T i e S β) := by
  classical
  refine IsTimePeriodic.of_pullback fun p _ => ?_
  have hsh : ∀ Φ : (M × ℂ) × ℝ → M × M, ContMDiff J₀ I₂ ∞ Φ →
      (∀ q, Φ (timeShift (2 * Real.pi) q) = Φ q) →
      ∀ ν : (z : M × M) → TangentSpace I₂ z [⋀^Fin 2]→L[ℝ] ℝ,
      pullback J₀ J₀ (timeShift (2 * Real.pi)) (pullback J₀ I₂ Φ ν) p = pullback J₀ I₂ Φ ν p := by
    intro Φ hΦ hinv ν
    rw [pullback_pullback_at (hΦ.mdifferentiableAt (by simp))
      ((contMDiff_timeShift (2 * Real.pi)).mdifferentiableAt (by simp)),
      show (fun q => Φ (timeShift (2 * Real.pi) q)) = Φ from funext hinv]
  have h1 := hsh _ (T.contMDiff_pairMap i) fun q => Prod.ext (T.periodic i q.2 q.1.2) rfl
  have h0 := hsh _ (contMDiff_baseMap (T := T) (i := i)) fun q => rfl
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pullback_apply]
  show (tubeDifference T i e S β (timeShift (2 * Real.pi) p)) _ = _
  simp only [tubeDifference, show (timeShift (2 * Real.pi) p).1.1 = p.1.1 from rfl]
  split_ifs with hy
  all_goals simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    zero_add]
  · exact congrArg₂ (· - ·)
      ((pullback_apply _ _ p v).symm.trans (congrArg (fun A => A v) (h1 β)))
      ((pullback_apply _ _ p v).symm.trans (congrArg (fun A => A v) (h0 β)))
  · exact congrArg₂ (· + ·)
      (congrArg₂ (· - ·) ((pullback_apply _ _ p v).symm.trans (congrArg (fun A => A v) (h1 S)))
        ((pullback_apply _ _ p v).symm.trans (congrArg (fun A => A v) (h0 S))))
      (congrArg₂ (· - ·) ((pullback_apply _ _ p v).symm.trans (congrArg (fun A => A v) (h1 β)))
        ((pullback_apply _ _ p v).symm.trans (congrArg (fun A => A v) (h0 β))))

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] h hfar in
/-- The slice of the difference at the base point of the core vanishes. -/
theorem pullback_slice_tubeDifference (y : M) :
    pullback (𝓡 3) J₀ (fun y : M => ((y, (0 : ℂ)), (0 : ℝ))) (tubeDifference T i e S β) y = 0 := by
  classical
  have hs : ContMDiff (𝓡 3) J₀ ∞ fun y : M => ((y, (0 : ℂ)), (0 : ℝ)) :=
    (contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const
  have hc : ∀ ν : (z : M × M) → TangentSpace I₂ z [⋀^Fin 2]→L[ℝ] ℝ,
      pullback (𝓡 3) J₀ (fun y : M => ((y, (0 : ℂ)), (0 : ℝ))) (pullback J₀ I₂ (T.pairMap i) ν) y =
        pullback (𝓡 3) J₀ (fun y : M => ((y, (0 : ℂ)), (0 : ℝ)))
          (pullback J₀ I₂ (baseMap T i) ν) y := by
    intro ν
    rw [pullback_pullback_at ((T.contMDiff_pairMap i).mdifferentiableAt (by simp))
        (hs.mdifferentiableAt (by simp)),
      pullback_pullback_at (contMDiff_baseMap.mdifferentiableAt (by simp))
        (hs.mdifferentiableAt (by simp))]
    rfl
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pullback_apply]
  simp only [tubeDifference]
  split_ifs with hy
  all_goals simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    zero_add]
  · exact sub_eq_zero.2 (congrArg (fun A => A v) (hc β))
  · exact (congrArg₂ (· + ·) (sub_eq_zero.2 (congrArg (fun A => A v) (hc S)))
      (sub_eq_zero.2 (congrArg (fun A => A v) (hc β)))).trans (add_zero 0)

omit [T2Space M] hfar in
/-- The difference vanishes along second points at infinity. -/
theorem pullback_infinity_tubeDifference {p : (M × ℂ) × ℝ} :
    pullback J₀ J₀ (fun q : (M × ℂ) × ℝ => ((e 0, q.1.2), q.2)) (tubeDifference T i e S β) p =
      0 := by
  classical
  set F : (M × ℂ) × ℝ → (M × ℂ) × ℝ := fun q => ((e 0, q.1.2), q.2)
  have hF : ContMDiff J₀ J₀ ∞ F :=
    (contMDiff_const.prodMk (contMDiff_snd.comp contMDiff_fst)).prodMk contMDiff_snd
  have hc : ∀ Φ : (M × ℂ) × ℝ → M × M, ContMDiff J₀ I₂ ∞ Φ → (∀ q, (Φ q).2 = q.1.1) →
      pullback J₀ J₀ F (pullback J₀ I₂ Φ β) p = 0 := by
    intro Φ hΦ h2
    have hg : ContMDiff J₀ (𝓡 3) ∞ fun q => (Φ (F q)).1 := contMDiff_fst.comp (hΦ.comp hF)
    rw [pullback_pullback_at (hΦ.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp)),
      show (fun q => Φ (F q)) = fun q => (fun x : M => (x, e 0)) ((fun q => (Φ (F q)).1) q) from
        funext fun q => Prod.ext rfl (h2 (F q)),
      ← pullback_pullback_at (h := fun x : M => (x, e 0)) (g := fun q => (Φ (F q)).1) (J := 𝓡 3)
        ((show ContMDiff (𝓡 3) I₂ ∞ (fun x : M => (x, e 0)) from
          contMDiff_id.prodMk contMDiff_const).mdifferentiableAt (by simp))
        (hg.mdifferentiableAt (by simp)), h.decomposition.pullback_right]
    exact ContinuousAlternatingMap.ext fun v => rfl
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pullback_apply]
  simp only [tubeDifference, show (F p).1.1 = e 0 from rfl, if_true,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply]
  have e1 := congrArg (fun A : TangentSpace J₀ p [⋀^Fin 2]→L[ℝ] ℝ => A v)
    (hc _ (T.contMDiff_pairMap i) fun _ => rfl)
  have e0 := congrArg (fun A : TangentSpace J₀ p [⋀^Fin 2]→L[ℝ] ℝ => A v)
    (hc _ (contMDiff_baseMap (T := T) (i := i)) fun _ => rfl)
  simp only [pullback_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at e1 e0
  simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply, zero_add]
  exact sub_eq_zero.2 (((pullback_apply _ _ _ _).trans e1).trans
    ((pullback_apply _ _ _ _).trans e0).symm)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] h hfar in
/-- The core goes into the domain over the points off the component. -/
theorem mapsTo_tubeCore :
    MapsTo tubeCore ((range (L i))ᶜ ×ˢ (univ : Set ℝ)) (tubeDomain T i) := fun q hq =>
  ⟨by simp [tubeCore], fun he => hq.1 ⟨q.2, (T.core i q.2).symm.trans he⟩,
    fun he => hq.1 ⟨0, (T.core i 0).symm.trans he⟩⟩

/-- The difference on the core is smooth. -/
theorem isSmoothFormOn_tubeCore_tubeDifference :
    IsSmoothFormOn ((𝓡 3).prod 𝓘(ℝ)) ((range (L i))ᶜ ×ˢ (univ : Set ℝ))
      (pullback ((𝓡 3).prod 𝓘(ℝ)) J₀ tubeCore (tubeDifference T i e S β)) :=
  (isSmoothFormOn_tubeDifference h hfar).pullback
    ((isClosed_range_of_periodic (L.contMDiff i).continuous (L.periodic i)).isOpen_compl.prod
      isOpen_univ) (fun q _ => contMDiff_tubeCore q) (mapsTo_tubeCore (T := T) (i := i))

/-- **The core integral is smooth off the core**, also at infinity. -/
theorem isSmoothFormOn_coreIntegral :
    IsSmoothFormOn (𝓡 3) (range (L i))ᶜ (coreIntegral T i e S β) :=
  (isSmoothFormOn_tubeCore_tubeDifference h hfar).timeIntegral
    (isClosed_range_of_periodic (L.contMDiff i).continuous (L.periodic i)).isOpen_compl _ _

/-- **The core integral is closed.** -/
theorem extDeriv_coreIntegral {y : M} (hy : y ∈ (range (L i))ᶜ) :
    extDeriv (𝓡 3) (coreIntegral T i e S β) y = 0 := by
  have hU := (isClosed_range_of_periodic (L.contMDiff i).continuous (L.periodic i)).isOpen_compl
  have hs : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ)) ∞ (fun z : M => (z, (0 : ℝ))) :=
    contMDiff_slice 0
  have h0 : pullback (𝓡 3) ((𝓡 3).prod 𝓘(ℝ)) (fun z : M => (z, (0 : ℝ)))
      (pullback ((𝓡 3).prod 𝓘(ℝ)) J₀ tubeCore (tubeDifference T i e S β)) y = 0 := by
    rw [pullback_pullback_at (contMDiff_tubeCore.mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))]
    exact pullback_slice_tubeDifference y
  have hp : pullback (𝓡 3) ((𝓡 3).prod 𝓘(ℝ)) (fun z : M => (z, 2 * Real.pi))
      (pullback ((𝓡 3).prod 𝓘(ℝ)) J₀ tubeCore (tubeDifference T i e S β)) y = 0 := by
    rw [pullback_pullback_at (contMDiff_tubeCore.mdifferentiableAt (by simp))
      ((contMDiff_slice _).mdifferentiableAt (by simp)),
      show (fun z : M => tubeCore (z, 2 * Real.pi)) =
        fun z => timeShift (2 * Real.pi) (tubeCore (z, (0 : ℝ))) from
        funext fun z => by simp [tubeCore, timeShift],
      ← pullback_pullback_at (h := timeShift (2 * Real.pi))
        (g := fun z : M => tubeCore (z, (0 : ℝ))) (J := J₀)
        ((contMDiff_timeShift (2 * Real.pi)).mdifferentiableAt (by simp))
        ((contMDiff_tubeCore.comp hs).mdifferentiableAt (by simp))]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply,
      (isTimePeriodic_tubeDifference univ).pullback_timeShift_apply (mem_univ _)]
    exact congrArg (fun A => A v) (pullback_slice_tubeDifference (T := T) (i := i) y)
  rw [coreIntegral, extDeriv_timeIntegral hU (isSmoothFormOn_tubeCore_tubeDifference h hfar)
    (fun q hq => ?_) hy, hp, h0, sub_zero]
  rw [(isSmoothFormOn_tubeDifference h hfar).extDeriv_pullback (hU.prod isOpen_univ)
    (fun q _ => contMDiff_tubeCore q) (mapsTo_tubeCore (T := T) (i := i)) hq]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pullback_apply, extDeriv_tubeDifference h hfar (mapsTo_tubeCore hq)]
  rfl

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] h hfar in
/-- Away from infinity the core integral is the core form of the propagator. -/
theorem coreIntegral_eq_coreForm {y : M} (hy : y ≠ e 0) :
    coreIntegral T i e S β y = coreForm (S + β) (L i) y := by
  show (∫ t in (0 : ℝ)..2 * Real.pi, timeInsertion E₃ 1 _) =
    ∫ t in (0 : ℝ)..2 * Real.pi, timeInsertion E₃ 1 _
  refine intervalIntegral.integral_congr fun t _ => ?_
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [timeInsertion_apply, timeInsertion_apply]
  set u : Fin 2 → E₃ × ℝ := Fin.cons (0, 1) fun j => (v j, 0)
  have hsl : pullback ((𝓡 3).prod 𝓘(ℝ)) J₀ tubeCore (pullback J₀ I₂ (baseMap T i) (S + β))
      (y, t) u = 0 := by
    rw [pullback_pullback_at (contMDiff_baseMap.mdifferentiableAt (by simp))
      (contMDiff_tubeCore.mdifferentiableAt (by simp))]
    rw [show (fun q : M × ℝ => baseMap T i (tubeCore q)) =
      fun q => (fun z : M => (T i (0, 0), z)) (Prod.fst q) from rfl,
      ← pullback_pullback_at (h := fun z : M => (T i (0, 0), z)) (g := (Prod.fst : M × ℝ → M))
        (J := 𝓡 3) ((show ContMDiff (𝓡 3) I₂ ∞ (fun z : M => (T i (0, 0), z)) from
          contMDiff_const.prodMk contMDiff_id).mdifferentiableAt (by simp))
        mdifferentiableAt_fst]
    refine (pullback_apply _ _ _ u).trans ?_
    refine ContinuousMultilinearMap.map_coord_zero _ 0 ?_
    rw [mfderiv_fst (I := 𝓡 3) (I' := 𝓘(ℝ))]
    rfl
  have hcore : (fun q : M × ℝ => T.pairMap i (tubeCore q)) = fun q => (L i q.2, q.1) :=
    funext fun q => Prod.ext (T.core i q.2) rfl
  show pullback ((𝓡 3).prod 𝓘(ℝ)) J₀ tubeCore (tubeDifference T i e S β) (y, t) u =
    pullback ((𝓡 3).prod 𝓘(ℝ)) I₂ (fun q : M × ℝ => (L i q.2, q.1)) (S + β) (y, t) u
  rw [← hcore, ← pullback_pullback_at ((T.contMDiff_pairMap i).mdifferentiableAt (by simp))
    (contMDiff_tubeCore.mdifferentiableAt (by simp))]
  refine (pullback_apply _ _ _ u).trans (Eq.trans ?_ (pullback_apply _ _ _ u).symm)
  rw [pullback_pairMap_eq (T := T) (i := i) (p := tubeCore (y, t)) hy]
  exact ((ContinuousAlternatingMap.add_apply _ _ _).trans
    (add_eq_left.2 ((pullback_apply _ _ _ u).symm.trans hsl))).symm

end Manifold.SplitPropagator
