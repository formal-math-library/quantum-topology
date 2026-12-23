/-
The frames of standing ribbons seen through a chart.
-/
import Canon.Lemmas.Skein.FrameSign.StripFrame

/-!
# The frames of standing ribbons in a chart

Seen through a chart `φ : ℝ³ → M` of a parallelized manifold, a standing ribbon has at a point
of its core the frame of a point, an angle of its direction and a slope.  These data form a
convex space, so the sign of the frames along a standing ribbon depends on its two ends alone.

## Main definitions and statements

* `Skein.FrameSign.standingFrame`, `Skein.FrameSign.standingSign`: the frame and its sign.
* `Skein.FrameSign.seg_standingFrame`: the sign along a ribbon.
* `Skein.FrameSign.standingSign_turn`: one turn of the angle changes the sign.
* `Skein.FrameSign.exists_halfTurnSign_standingFrame`: the sign of the half turn.
-/

open scoped Manifold ContDiff
open Matrix Set Function FundamentalGroup

noncomputable section

namespace Skein

namespace FrameSign

/-- The space of a point, an angle and a slope. -/
abbrev StandingSpace : Type := EuclideanSpace ℝ (Fin 3) × ℝ × ℝ

/-- The horizontal direction of angle `θ`, lifted by the slope `h`. -/
def standingDir (θ h : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos θ, Real.sin θ, h]

/-- The data of the reversed direction. -/
def standingFlip (x : StandingSpace) : StandingSpace :=
  (x.1, x.2.1 + Real.pi, -x.2.2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The frame of a standing ribbon in the chart `φ`, run through with the transverse sign `e`, at
a point where its direction has a given angle and slope. -/
def standingFrame (τ : TangentBundle J M → Fin 3 → ℝ) (φ : EuclideanSpace ℝ (Fin 3) → M) (e : ℝ)
    (x : StandingSpace) : Frame :=
  flagFrame
    (τ ⟨φ x.1, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ x.1 (standingDir x.2.1 x.2.2)⟩)
    (τ ⟨φ x.1, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ x.1
      (!₂[0, 0, e / 4] : EuclideanSpace ℝ (Fin 3))⟩)

/-- The sign of the frames along the straight path from the origin. -/
def standingSign (τ : TangentBundle J M → Fin 3 → ℝ) (φ : EuclideanSpace ℝ (Fin 3) → M) (e : ℝ)
    (x : StandingSpace) : ℤˣ :=
  seg (fun s : ℝ => standingFrame J τ φ e (s • x)) 0 1

variable {J} {τ : TangentBundle J M → Fin 3 → ℝ} {φ : EuclideanSpace ℝ (Fin 3) → M} {e : ℝ}

/-- A whole turn gives the same frame. -/
theorem standingFrame_turn (q : EuclideanSpace ℝ (Fin 3)) (θ h : ℝ) :
    standingFrame J τ φ e (q, θ + 2 * Real.pi, h) = standingFrame J τ φ e (q, θ, h) := by
  simp [standingFrame, standingDir]

variable [IsManifold J ∞ M]
  (hτ : IsParallelization J τ) (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J ∞ φ)
  (hinj : ∀ q, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ q)) (he : e ≠ 0)
include hτ hinj he

omit he in
/-- Two vectors of `ℝ³` that are independent give two independent vectors through a chart. -/
theorem cross_chart_ne_zero (q : EuclideanSpace ℝ (Fin 3)) {u w : EuclideanSpace ℝ (Fin 3)}
    (h : LinearIndependent ℝ ![u, w]) :
    τ ⟨φ q, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ q u⟩ ⨯₃
      τ ⟨φ q, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ q w⟩ ≠ 0 := by
  refine hτ.cross_ne_zero (LinearIndependent.pair_iff.2 fun c d hcd => ?_)
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ q
  have h1 : L (c • u + d • w) = 0 :=
    (L.map_add _ _).trans ((congrArg₂ (· + ·) (L.map_smul c u) (L.map_smul d w)).trans hcd)
  exact LinearIndependent.pair_iff.1 h c d (hinj q (h1.trans L.map_zero.symm))

omit hτ hinj in
/-- The direction along a standing ribbon and the one across it are independent. -/
theorem linearIndependent_standingDir (θ h : ℝ) :
    LinearIndependent ℝ ![standingDir θ h, (!₂[0, 0, e / 4] : EuclideanSpace ℝ (Fin 3))] := by
  rw [LinearIndependent.pair_iff]
  intro c d hcd
  have h0 : c * Real.cos θ = 0 := by
    simpa [standingDir] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hcd
  have h1 : c * Real.sin θ = 0 := by
    simpa [standingDir] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hcd
  have hc : c = 0 := by
    linear_combination (-c) * Real.cos_sq_add_sin_sq θ + Real.cos θ * h0 + Real.sin θ * h1
  have h2 : c * h + d * (e / 4) = 0 := by
    simpa [standingDir] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hcd
  subst hc
  exact ⟨rfl, by simpa [he] using h2⟩

include hφ

/-- The frames of standing ribbons depend continuously on the data. -/
theorem continuous_standingFrame : Continuous (standingFrame J τ φ e) := by
  have h : ∀ w : StandingSpace → EuclideanSpace ℝ (Fin 3), Continuous w →
      Continuous fun x : StandingSpace => τ (⟨φ x.1,
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ x.1 (w x)⟩ : TangentBundle J M) :=
    fun w hw => hτ.continuous.comp ((hφ.continuous_tangentMap (by simp)).comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
        (continuous_fst.prodMk hw)))
  refine continuousOn_univ.1 (continuousOn_flagFrame_comp (h _ ?_).continuousOn
    (h _ continuous_const).continuousOn fun x _ =>
      cross_chart_ne_zero hτ hinj _ (linearIndependent_standingDir he _ _))
  unfold standingDir
  fun_prop

/-- **The sign along a ribbon depends on its ends alone.** -/
theorem seg_standingFrame {c : ℝ → StandingSpace} {a b : ℝ} (hc : ContinuousOn c (uIcc a b)) :
    seg (fun t => standingFrame J τ φ e (c t)) a b =
      standingSign J τ φ e (c a) * standingSign J τ φ e (c b) := by
  let d : ℝ → StandingSpace := fun s => max (-s) 0 • c a + max s 0 • c b
  have hg := (continuous_standingFrame hτ hφ hinj he).continuousOn (s := univ)
  have hd : Continuous d := by fun_prop
  have h1 : seg (fun t => standingFrame J τ φ e (c t)) a b =
      seg (fun s => standingFrame J τ φ e (d s)) (-1) 1 :=
    segValue_comp_eq_of_convex convex_univ hg hc hd.continuousOn (mapsTo_univ _ _)
      (mapsTo_univ _ _) (by simp [d]) (by simp [d])
  have h2 : standingSign J τ φ e (c a) = seg (fun s => standingFrame J τ φ e (d s)) 0 (-1) :=
    segValue_comp_eq_of_convex convex_univ hg (c₁ := fun s : ℝ => s • c a) (by fun_prop)
      hd.continuousOn (mapsTo_univ _ _) (mapsTo_univ _ _) (by simp [d]) (by simp [d])
  have h3 : standingSign J τ φ e (c b) = seg (fun s => standingFrame J τ φ e (d s)) 0 1 :=
    segValue_comp_eq_of_convex convex_univ hg (c₁ := fun s : ℝ => s • c b) (by fun_prop)
      hd.continuousOn (mapsTo_univ _ _) (mapsTo_univ _ _) (by simp [d]) (by simp [d])
  rw [h1, h2, h3, seg_symm _ (-1) 0]
  exact (segValue_mul_segValue ordConnected_univ
    ((continuous_standingFrame hτ hφ hinj he).comp hd).continuousOn (mem_univ _) (mem_univ _)
    (mem_univ _)).symm

/-- **One turn of the angle changes the sign.** -/
theorem standingSign_turn (q : EuclideanSpace ℝ (Fin 3)) (θ h : ℝ) :
    standingSign J τ φ e (q, θ + 2 * Real.pi, h) = -standingSign J τ φ e (q, θ, h) := by
  have hflat : seg (fun ψ => standingFrame J τ φ e (q, ψ, 0)) θ (θ + 2 * Real.pi) = -1 := by
    let A : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ := fun v =>
      τ ⟨φ q, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ q v⟩
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ q
    have hlin : ∀ (c d : ℝ) (u w : EuclideanSpace ℝ (Fin 3)),
        A (c • u + d • w) = c • A u + d • A w := fun c d u w => by
      refine (congrArg (fun v => τ ⟨φ q, v⟩) ((L.map_add _ _).trans
        (congrArg₂ (· + ·) (L.map_smul c u) (L.map_smul d w)))).trans ?_
      exact (hτ.map_add _ _ _).trans (congrArg₂ (· + ·) (hτ.map_smul _ _ _) (hτ.map_smul _ _ _))
    have e1 : (fun ψ => standingFrame J τ φ e (q, ψ, 0)) = fun ψ => flagFrame
        (Real.cos ψ • A !₂[1, 0, 0] + Real.sin ψ • A !₂[0, 1, 0]) (A !₂[0, 0, e / 4]) := by
      funext ψ
      rw [← hlin]
      exact congrArg (fun v => flagFrame (A v) (A !₂[0, 0, e / 4]))
        (by ext k; fin_cases k <;> simp [standingDir])
    rw [e1]
    refine seg_flagFrame_turn ?_ θ
    have hA : ∀ v, A v = 0 → v = 0 := fun v hv =>
      hinj q ((hτ.injective (φ q) _ hv).trans L.map_zero.symm)
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hg
    have h1 := hlin 1 (g 2) (g 0 • !₂[1, 0, 0] + g 1 • !₂[0, 1, 0]) !₂[0, 0, e / 4]
    simp only [one_smul] at h1
    rw [hlin, hg] at h1
    have h2 := hA _ h1
    have k0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h2
    have k1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h2
    have k2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h2
    simp [he] at k0 k1 k2
    intro i
    fin_cases i <;> assumption
  have hturn : standingSign J τ φ e (q, θ, 0) * standingSign J τ φ e (q, θ + 2 * Real.pi, 0) =
      -1 := by
    rw [← hflat]
    exact (seg_standingFrame hτ hφ hinj he (c := fun ψ => (q, ψ, 0)) (by fun_prop)).symm
  have hside := seg_standingFrame hτ hφ hinj he (c := fun s => (q, θ + 2 * Real.pi, s))
    (a := 0) (b := h) (by fun_prop)
  simp only [standingFrame_turn] at hside
  rw [seg_standingFrame hτ hφ hinj he (c := fun s => (q, θ, s)) (by fun_prop)] at hside
  calc standingSign J τ φ e (q, θ + 2 * Real.pi, h)
      = standingSign J τ φ e (q, θ + 2 * Real.pi, 0) *
          (standingSign J τ φ e (q, θ + 2 * Real.pi, 0) *
            standingSign J τ φ e (q, θ + 2 * Real.pi, h)) := by
        rw [← mul_assoc, Int.units_mul_self, one_mul]
    _ = standingSign J τ φ e (q, θ, 0) * standingSign J τ φ e (q, θ + 2 * Real.pi, 0) *
          standingSign J τ φ e (q, θ, h) := by
        rw [← hside, mul_left_comm, mul_assoc]
    _ = -standingSign J τ φ e (q, θ, h) := by rw [hturn, neg_one_mul]

omit hφ in
/-- The reversed direction has the frame turned by a half turn. -/
theorem standingFrame_flip (x : StandingSpace) :
    standingFrame J τ φ e (standingFlip x) =
      rot (standingFrame J τ φ e x) 0 2 (by decide) Real.pi := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ x.1
  have hneg : standingDir (x.2.1 + Real.pi) (-x.2.2) = (-1 : ℝ) • standingDir x.2.1 x.2.2 := by
    ext k
    fin_cases k <;> simp [standingDir]
  refine Eq.trans ?_ (flagFrame_neg_left
    (cross_chart_ne_zero hτ hinj x.1 (linearIndependent_standingDir he x.2.1 x.2.2)))
  refine congrArg (flagFrame · _) ?_
  refine (congrArg (fun v => τ ⟨φ x.1, v⟩)
    ((congrArg L hneg).trans (L.map_smul (-1) _))).trans ?_
  exact (hτ.map_smul _ _ _).trans (neg_one_smul _ _)

/-- **The sign of the half turn of a standing frame.** -/
theorem exists_halfTurnSign_standingFrame : ∃ δ : ℤˣ, ∀ x, halfTurnSign (standingFrame J τ φ e x) =
    δ * standingSign J τ φ e x * standingSign J τ φ e (standingFlip x) := by
  refine ⟨halfTurnSign (standingFrame J τ φ e 0) * standingSign J τ φ e (standingFlip 0),
    fun x => ?_⟩
  have hcont : Continuous standingFlip := by
    unfold standingFlip
    fun_prop
  have hsx : Continuous fun s : ℝ => s • x := by fun_prop
  have h := seg_rot_right (F := fun s : ℝ => standingFrame J τ φ e (s • x)) (a := 0) (b := 1)
    ((continuous_standingFrame hτ hφ hinj he).comp hsx).continuousOn 0 2 (by decide) Real.pi
  simp only [← standingFrame_flip hτ hinj he, zero_smul, one_smul] at h
  rw [seg_standingFrame hτ hφ hinj he (c := fun s : ℝ => standingFlip (s • x))
    (hcont.comp hsx).continuousOn] at h
  simp only [zero_smul, one_smul] at h
  change _ = standingSign J τ φ e x * halfTurnSign (standingFrame J τ φ e 0) *
    halfTurnSign (standingFrame J τ φ e x) at h
  calc halfTurnSign (standingFrame J τ φ e x)
      = halfTurnSign (standingFrame J τ φ e 0) * standingSign J τ φ e x *
          (standingSign J τ φ e x * halfTurnSign (standingFrame J τ φ e 0) *
            halfTurnSign (standingFrame J τ φ e x)) := by
        rw [← mul_assoc, mul_comm (halfTurnSign (standingFrame J τ φ e 0))
          (standingSign J τ φ e x), Int.units_mul_self, one_mul]
    _ = halfTurnSign (standingFrame J τ φ e 0) * standingSign J τ φ e (standingFlip 0) *
          standingSign J τ φ e x * standingSign J τ φ e (standingFlip x) := by
        rw [← h]
        ac_rfl

omit hinj he in
/-- **The frame of a strip drawn in the chart.**  A strip that is the image of a map `P` into
`ℝ³` whose derivatives at a point of the core are a positive multiple of a direction along and
the standing vector across has the standing frame there. -/
theorem stripFrame_eq_standingFrame {S : ℝ × ℝ → M} {ℓ : ℝ}
    {P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hℓ : 0 < ℓ)
    (hSP : EqOn S (φ ∘ P) (Icc 0 ℓ ×ˢ Icc (-1) 1)) {x s θ h : ℝ} (hx : x ∈ Icc 0 ℓ) (hs : 0 < s)
    (hP : DifferentiableAt ℝ P (x, 0)) (h1 : fderiv ℝ P (x, 0) (1, 0) = s • standingDir θ h)
    (h2 : fderiv ℝ P (x, 0) (0, 1) = !₂[0, 0, e / 4]) :
    stripFrame J τ S ℓ x = standingFrame J τ φ e (P (x, 0), θ, h) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J (φ ∘ P) (x, 0) :=
    (hφ.mdifferentiableAt (by simp)).comp _ hP.mdifferentiableAt
  rw [stripFrame_congr hSP hx, stripFrame_eq_bandFrame hℓ hx hd, bandFrame]
  have hL : ∀ w : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) J (φ ∘ P) (x, 0) w : E) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ (P (x, 0)) (fderiv ℝ P (x, 0) w) := fun w => by
    rw [mfderiv_comp _ (hφ.mdifferentiableAt (by simp)) hP.mdifferentiableAt, mfderiv_eq_fderiv]
    rfl
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ (P (x, 0))
  let A : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ := fun v => τ ⟨φ (P (x, 0)), L v⟩
  have e1 : A (s • standingDir θ h) = s • A (standingDir θ h) :=
    (congrArg (fun v => τ ⟨φ (P (x, 0)), v⟩) (L.map_smul s _)).trans (hτ.map_smul _ _ _)
  have h3 := flagFrame_smul_add (A (standingDir θ h)) (A !₂[0, 0, e / 4]) hs 0 one_pos
  rw [zero_smul, zero_add, one_smul] at h3
  refine Eq.trans ?_ h3
  refine congrArg₂ flagFrame ?_ ?_
  · refine (congrArg (fun v : E => τ ⟨φ (P (x, 0)), v⟩) ((hL (1, 0)).trans ?_)).trans e1
    rw [h1]
    rfl
  · refine congrArg (fun v : E => τ ⟨φ (P (x, 0)), v⟩) ((hL (0, 1)).trans ?_)
    rw [h2]
    rfl

end FrameSign

end Skein

end
