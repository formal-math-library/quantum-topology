import Canon.Lemmas.Skein.SLnCut.Diffeotopy
import Canon.Lemmas.Skein.SLnCut.PositionOpen
import Canon.Lemmas.Skein.SLnCut.SweepExists

/-!
# Small shifts of a web in a window

A vector field `G` of the window gives the shifts `q ↦ q + v • G q`, damped as the pushes are.
For small `v` they move a web by a step of a sweep: a family of webs in the interior of the
compact set of the window along which finitely many given pushes stay in transverse position.

## Main definitions

* `Skein.SLnCut.moved f F`: framed curves moved by a map.
* `Skein.SLnCut.sweepShift ψ χ G v`: the shift.
* `Skein.SLnCut.IsSweepGood`, `Skein.SLnCut.SweepStep`.

## Main results

* `Skein.SLnCut.IsSweepWindow.eventually_sweepStep`: small shifts are steps.
* `Skein.SLnCut.IsSweepWindow.eventually_exists_preimage`: where shifted points come from.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.SLnCut

open KRel Fibred

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Framed curves moved by a map and its differential. -/
def moved (f : S × ℝ → S × ℝ) {κ : Type*}
    (F : κ → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (k : κ) (t : ℝ) :
    TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) f (F k t)

/-- The shift by `v` along the field `G` in the chart `ψ`, damped by `χ`. -/
def sweepShift (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (v : ℝ) : S × ℝ → S × ℝ :=
  implant ψ fun q => q + (v * χ q) • G q

variable [IsManifold I ∞ S]

/-- The web given by `c` and `e` lies in the interior of `K` and the pushes by the parameters in
`T` put it in transverse position. -/
def IsSweepGood (n : ℕ) (A : Set S) (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ)
    (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (K : Set (S × ℝ)) (T : Set (ℝ × ℝ)) {nC nE : ℕ}
    (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Prop :=
  IsWebParam n c e ∧ Sigma.fst '' webFrames c e ⊆ interior K ∧
    ∀ a ∈ T, IsTransversePosition A (moved (wallPush ψ χ a) c) (moved (wallPush ψ χ a) e)

/-- A step of a sweep: a smooth family of good webs from the circles and edges `x` to `y`. -/
def SweepStep (n : ℕ) (A : Set S) (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ)
    (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (K : Set (S × ℝ)) (T : Set (ℝ × ℝ)) {nC nE : ℕ}
    (x y : (Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) ×
      (Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))) : Prop :=
  ∃ (C : ℝ → Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (D : ℝ → Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)),
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (C p.1 i p.2).proj) ∧
      Continuous fun p : ℝ × ℝ => C p.1 i p.2) ∧
    (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (D p.1 j p.2).proj)
        (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => D p.1 j p.2) (univ ×ˢ Icc 0 1)) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsSweepGood n A ψ χ K T (C u) (D u)) ∧
    (C 0, D 0) = x ∧ (C 1, D 1) = y

/-- The end of a step is good. -/
theorem SweepStep.isSweepGood {n nC nE : ℕ} {A : Set S}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {χ : EuclideanSpace ℝ (Fin 3) → ℝ} {K : Set (S × ℝ)}
    {T : Set (ℝ × ℝ)}
    {x y : (Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) ×
      (Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))}
    (h : SweepStep n A ψ χ K T x y) : IsSweepGood n A ψ χ K T y.1 y.2 := by
  obtain ⟨C, D, -, -, hg, -, h1⟩ := h
  rw [← h1]
  exact hg 1 ⟨zero_le_one, le_rfl⟩

end Defs

namespace IsSweepWindow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {A : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {χ : EuclideanSpace ℝ (Fin 3) → ℝ}
  {U : Set (EuclideanSpace ℝ (Fin 3))} {K : Set (S × ℝ)}
  {G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  (hw : IsSweepWindow o A e ψ χ U K)
include hw

/-- In the chart the shift is the displacement. -/
theorem sweepShift_apply (v : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    sweepShift ψ χ G v (ψ q) = ψ (q + (v * χ q) • G q) :=
  hw.isWallChart.isFibreChart.implant_apply _ q

/-- Outside the image of the chart the shift is the identity. -/
theorem sweepShift_of_notMem (v : ℝ) {x : S × ℝ} (hx : x ∉ ψ '' tsupport χ) :
    sweepShift ψ χ G v x = x :=
  hw.isWallChart.isFibreChart.implant_of_notMem
    (fun q hq => by rw [image_eq_zero_of_notMem_tsupport hq, mul_zero, zero_smul, add_zero]) hx

/-- The shift by zero is the identity. -/
theorem sweepShift_zero : sweepShift ψ χ G 0 = id := by
  funext x
  by_cases hx : x ∈ range ψ
  · obtain ⟨q, rfl⟩ := hx
    rw [hw.sweepShift_apply, zero_mul, zero_smul, add_zero, id]
  · exact hw.sweepShift_of_notMem 0 fun h => hx (image_subset_range _ _ h)

variable [T2Space S]

/-- The shifts depend smoothly on the parameter and the point. -/
theorem contMDiff_sweepShift (hG : ContDiff ℝ ∞ G) :
    ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun z : ℝ × S × ℝ => sweepShift ψ χ G z.1 z.2 :=
  hw.isWallChart.isFibreChart.contMDiff_implant (Φ := fun v q => q + (v * χ q) • G q)
    (contDiff_snd.add ((contDiff_fst.mul (hw.contDiff.comp contDiff_snd)).smul
      (hG.comp contDiff_snd)))
    hw.hasCompactSupport.isCompact
    fun v q hq => by rw [image_eq_zero_of_notMem_tsupport hq, mul_zero, zero_smul, add_zero]

/-- Small shifts are diffeomorphisms which fix the points over the boundary. -/
theorem eventually_exists_diffeomorph (hG : ContDiff ℝ ∞ G) :
    ∀ᶠ v in 𝓝 (0 : ℝ), ∃ Φ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ⇑Φ = sweepShift ψ χ G v ∧ ∀ x : S × ℝ, x.1 ∈ I.boundary S → Φ x = x := by
  have hF := hw.isWallChart.isFibreChart
  obtain ⟨r, hr, hfam⟩ := hF.exists_pos_forall_diffeomorph_family
    (W := fun z : ℝ × EuclideanSpace ℝ (Fin 3) => (z.1 * χ z.2) • G z.2)
    ((contDiff_fst.mul (hw.contDiff.comp contDiff_snd)).smul (hG.comp contDiff_snd))
    hw.hasCompactSupport.isCompact
    (fun a q hq => by simp [image_eq_zero_of_notMem_tsupport hq]) fun q => by simp
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with v hv
  obtain ⟨φ, -, hφ, hφo⟩ := hfam v (mem_ball_zero_iff.1 hv)
  refine ⟨φ 1, funext fun x => ?_, fun x hx => hφo 1 x ?_⟩
  · by_cases hx : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hx
      simp [hφ, hw.sweepShift_apply]
    · have hx' : x ∉ ψ '' tsupport χ := fun h => hx (image_subset_range _ _ h)
      rw [hφo 1 x hx', hw.sweepShift_of_notMem v hx']
  · rintro ⟨q, -, rfl⟩
    have h3 : ψ q ∈ (I.prod 𝓘(ℝ, ℝ)).interior (S × ℝ) := hF.isInteriorPoint q
    rw [ModelWithCorners.interior_prod] at h3
    exact Set.disjoint_left.1 (I.disjoint_interior_boundary (M := S)) h3.1 hx

omit [T2Space S] in
/-- **Shifted points of the window.**  For small `v` a point of the compact set which is shifted to
a point `q'` of the window with `|q'₀| ≤ d'` is a point `q` of the window with `|q₀| ≤ d`, and
`q' = q + v • G q`. -/
theorem eventually_exists_preimage (hG : ContDiff ℝ ∞ G) {d d' : ℝ} (hd : d' < d)
    (hmargin : ∀ q ∈ tsupport χ, ψ q ∈ K → |q 0| ≤ d → q ∈ U) :
    ∀ᶠ v in 𝓝 (0 : ℝ), ∀ p ∈ K, ∀ q' ∈ U, sweepShift ψ χ G v p = ψ q' → |q' 0| ≤ d' →
      ∃ q ∈ U, ψ q = p ∧ |q 0| ≤ d ∧ q' = q + v • G q := by
  have hF := hw.isWallChart.isFibreChart
  obtain ⟨r, hr, hsmall⟩ := exists_pos_forall_norm_lt (P := ℝ)
    (H := fun z : ℝ × EuclideanSpace ℝ (Fin 3) => (z.1 * χ z.2) • G z.2)
    ((continuous_fst.mul (hw.contDiff.continuous.comp continuous_snd)).smul
      (hG.continuous.comp continuous_snd))
    hw.hasCompactSupport.isCompact (fun q => by simp) (sub_pos.2 hd)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with v hv p hp q' hq' hpq hq0
  obtain ⟨q, rfl⟩ : p ∈ range ψ := by
    by_contra hp'
    rw [hw.sweepShift_of_notMem v fun h => hp' (image_subset_range _ _ h)] at hpq
    exact hp' ⟨q', hpq.symm⟩
  rw [hw.sweepShift_apply] at hpq
  have hqq := hF.injective hpq
  have hqs : q ∈ tsupport χ := by
    by_contra hq
    rw [image_eq_zero_of_notMem_tsupport hq, mul_zero, zero_smul, add_zero] at hqq
    exact hq (subset_tsupport _ (by simp [hqq, hw.eq_one q' hq']))
  have h0 : |((v * χ q) • G q) 0| < d - d' :=
    lt_of_le_of_lt (by simpa using PiLp.norm_apply_le ((v * χ q) • G q) (0 : Fin 3))
      (hsmall v (mem_ball_zero_iff.1 hv) q hqs)
  have hd0 : |q 0| ≤ d := by
    have h1 : q' 0 = q 0 + ((v * χ q) • G q) 0 := by rw [← hqq]; rfl
    rw [abs_le] at hq0 ⊢
    rw [abs_lt] at h0
    constructor <;> linarith
  have hqU := hmargin q hqs hp hd0
  exact ⟨q, hqU, rfl, hd0, by rw [← hqq, hw.eq_one q hqU, mul_one]⟩

omit [T2Space S] in
/-- Near a time at which a curve is at a point of the window the shifted curve is the curve plus
the displacement, in coordinates. -/
theorem fibreInv_sweepShift (v : ℝ) {γ : ℝ → S × ℝ} {t : ℝ} {s : Set ℝ}
    (hγ : ContinuousWithinAt γ s t) (ht : γ t ∈ ψ '' U) :
    (fun r => fibreInv ψ (sweepShift ψ χ G v (γ r))) =ᶠ[𝓝[s] t]
      fun r => fibreInv ψ (γ r) + v • G (fibreInv ψ (γ r)) := by
  have hF := hw.isWallChart.isFibreChart
  filter_upwards [hγ.preimage_mem_nhdsWithin (hw.isOpen_image.mem_nhds ht)] with r hr
  obtain ⟨q, hq, hqr⟩ := hr
  rw [← hqr, hw.sweepShift_apply, hF.fibreInv_apply, hF.fibreInv_apply, hw.eq_one q hq, mul_one]

variable {n nC nE : ℕ} {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {ed : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {T : Set (ℝ × ℝ)}

omit hw [FiniteDimensional ℝ E] [T2Space S] in
/-- A family of framed curves moved by a smooth family of maps is jointly smooth and continuous. -/
theorem contMDiffOn_moved_family {Φ : ℝ → S × ℝ → S × ℝ}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun z : ℝ × S × ℝ => Φ z.1 z.2) {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {s : Set ℝ} (hF : IsFramedCurve F s) {r : ℝ × ℝ → ℝ} (hr : ContDiff ℝ ∞ r) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => Φ (r p) (F p.2).proj) (univ ×ˢ s) ∧
      ContinuousOn (fun p : ℝ × ℝ =>
        tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Φ (r p)) (F p.2)) (univ ×ˢ s) := by
  constructor
  · refine hΦ.comp_contMDiffOn (f := fun p : ℝ × ℝ => (r p, (F p.2).proj)) ?_
    exact hr.contMDiff.contMDiffOn.prodMk
      (hF.1.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
  · exact (continuous_tangentMap_family hΦ).comp_continuousOn
      (f := fun p : ℝ × ℝ => (r p, F p.2))
      (hr.continuous.continuousOn.prodMk (hF.2.1.comp continuousOn_snd fun q hq => hq.2))

/-- **Small shifts are steps.**  For small `v` the web shifted by `v` is the end of a step. -/
theorem eventually_sweepStep (hchart : ∀ x ∈ A, ∃ e ψ, IsWallChart o A e ψ ∧ x ∈ e.source)
    (hT : T.Finite) (hTd : ∀ a ∈ T, ∃ Φ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ⇑Φ = wallPush ψ χ a ∧ ∀ x : S × ℝ, x.1 ∈ I.boundary S → Φ x = x)
    (h : IsSweepGood n A ψ χ K T c ed) (hG : ContDiff ℝ ∞ G) :
    ∀ᶠ v in 𝓝 (0 : ℝ), SweepStep n A ψ χ K T (c, ed)
      (moved (sweepShift ψ χ G v) c, moved (sweepShift ψ χ G v) ed) := by
  obtain ⟨hp, hK, hgood⟩ := h
  set Φ := sweepShift ψ χ G with hΦdef
  have hΦ := hw.contMDiff_sweepShift (G := G) hG
  set V : Set ℝ := {v | ∃ Ψ : (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
    ⇑Ψ = Φ v ∧ ∀ x : S × ℝ, x.1 ∈ I.boundary S → Ψ x = x}
  have hV : V ∈ 𝓝 (0 : ℝ) := hw.eventually_exists_diffeomorph hG
  have hparam : ∀ v ∈ V, IsWebParam n (moved (Φ v) c) (moved (Φ v) ed) := by
    rintro v ⟨Ψ, hΨ, hΨb⟩
    rw [← hΨ]
    exact hp.tangentMap_diffeomorph Ψ hΨb
  have hid : ∀ {κ : Type} (F : κ → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      moved (Φ 0) F = F := fun F => by
    funext k t
    rw [moved, hΦdef, hw.sweepShift_zero, tangentMap_id, id]
  -- the pushes
  have hpush : ∀ a ∈ T, ∀ᶠ v in 𝓝 (0 : ℝ), IsTransversePosition A
      (moved (wallPush ψ χ a) (moved (Φ v) c)) (moved (wallPush ψ χ a) (moved (Φ v) ed)) := by
    intro a ha
    obtain ⟨Ψ, hΨ, hΨb⟩ := hTd a ha
    have hev := IsTransversePosition.eventually (n := n) hw.isClosed_wall hchart
      (c := fun v => moved (wallPush ψ χ a) (moved (Φ v) c))
      (e := fun v => moved (wallPush ψ χ a) (moved (Φ v) ed))
      (fun i => by
        rw [← hΨ]
        exact Ψ.contMDiff.comp (contMDiffOn_univ.1
          (univ_prod_univ (α := ℝ) (β := ℝ) ▸
            (contMDiffOn_moved_family hΦ (hp.1 i).1 contDiff_fst).1)))
      (fun j => by
        rw [← hΨ]
        exact Ψ.contMDiff.comp_contMDiffOn
          (contMDiffOn_moved_family hΦ (hp.2.1 j).1 contDiff_fst).1)
      (U := V) (mem_of_mem_nhds hV)
      (fun v hv => by rw [← hΨ]; exact (hparam v hv).tangentMap_diffeomorph Ψ hΨb)
      (by simp only [hid]; exact hgood a ha)
    rwa [nhdsWithin_eq_nhds.2 hV] at hev
  -- the interior of the compact set
  have hin : ∀ (F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Set ℝ), IsFramedCurve F s →
      Icc (0 : ℝ) 1 ⊆ s → (∀ t ∈ Icc (0 : ℝ) 1, (F t).proj ∈ interior K) →
      ∀ᶠ v in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, Φ v (F t).proj ∈ interior K := by
    intro F s hF hs hFK
    obtain ⟨Ω, hΩ, hΩe⟩ := continuousOn_iff'.1
      ((contMDiffOn_moved_family hΦ hF contDiff_fst).1.continuousOn.mono
        (prod_mono (subset_univ univ) hs)) (interior K) isOpen_interior
    suffices h1 : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
        t ∈ Icc (0 : ℝ) 1 → Φ v (F t).proj ∈ interior K from
      h1.mono fun v hv t ht => hv t ht ht
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have h0 : ((0 : ℝ), t) ∈ Ω := by
      refine (hΩe.subset ⟨?_, trivial, ht⟩).1
      show Φ 0 (F t).proj ∈ interior K
      rw [hΦdef, hw.sweepShift_zero]
      exact hFK t ht
    filter_upwards [hΩ.mem_nhds h0] with q hq hqI
    exact (hΩe.symm.subset ⟨hq, trivial, hqI⟩).1
  have hev : ∀ᶠ v in 𝓝 (0 : ℝ), IsSweepGood n A ψ χ K T (moved (Φ v) c) (moved (Φ v) ed) := by
    filter_upwards [hV, (hT.eventually_all).2 hpush,
      eventually_all.2 fun i => hin (c i) univ (hp.1 i).1 (subset_univ _) fun t _ =>
        hK (mem_fst_webFrames_iff.2 (.inl ⟨i, t, rfl⟩)),
      eventually_all.2 fun j => hin (ed j) (Icc 0 1) (hp.2.1 j).1 Subset.rfl fun t ht =>
        hK (mem_fst_webFrames_iff.2 (.inr ⟨j, t, ht, rfl⟩))] with v hv hv' hvc hve
    refine ⟨hparam v hv, fun p hp' => ?_, hv'⟩
    rcases mem_fst_webFrames_iff.1 hp' with ⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩
    · have h1 : Function.Periodic (c i) 1 := (hp.1 i).2.1
      have h2 : c i (Int.fract t) = c i t := by
        rw [Int.fract]; simpa using h1.sub_int_mul_eq (x := t) ⌊t⌋
      have h3 := hvc i (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
      rwa [h2] at h3
    · exact hve j t ht
  obtain ⟨r, hr, hgoodr⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with v hv
  refine ⟨fun u => moved (Φ (Real.smoothTransition u * v)) c,
    fun u => moved (Φ (Real.smoothTransition u * v)) ed, fun i => ?_, fun j => ?_,
    fun u _ => hgoodr ?_, ?_, ?_⟩
  · have h1 := contMDiffOn_moved_family hΦ (hp.1 i).1
      (r := fun p : ℝ × ℝ => Real.smoothTransition p.1 * v)
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)
    rw [univ_prod_univ, contMDiffOn_univ, continuousOn_univ] at h1
    exact h1
  · exact contMDiffOn_moved_family hΦ (hp.2.1 j).1
      (r := fun p : ℝ × ℝ => Real.smoothTransition p.1 * v)
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)
  · rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg u)]
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hv
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg v) (Real.smoothTransition.le_one u)) hv
  · simp [hid]
  · simp

end IsSweepWindow

end Skein.SLnCut
