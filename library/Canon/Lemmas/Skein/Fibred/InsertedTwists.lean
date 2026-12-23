/-
Half twists inserted into bands.
-/
import Canon.Lemmas.Skein.Fibred.Thickening
import Canon.Lemmas.Skein.Fibred.TurningBands

/-!
# Half twists inserted into bands

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface.  Bands are turned
about their cores inside tubes `B i : ℝ³ → M`, oriented coordinates whose first axis runs along the
core.  A band which makes `k` right-handed half turns once round its core is an annulus or a Möbius
band, and each of them counts `1` in the number of half twists against the surface.

In a fibre chart the twist data of a band in a tube at a parameter `s` are those of a vector which
turns, with the angle of the band, in a positively oriented basis of the plane
(`Skein.Fibred.IsTube.exists_twist`).

## Main definitions

* `Skein.Fibred.IsTube`: tubes about closed curves.
* `Skein.Fibred.tubeBand`: the bands in tubes with given angles.

## Main results

* `Skein.Fibred.IsTube.hasHalfTwists_eq_add`: **the law of inserted half twists**.
* `Skein.Fibred.IsTube.exists_hasSimpleVertical`: turned by almost every constant angle, the bands
  have simple vertical points.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram Reidemeister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {n : ℕ}

/-- Three vectors of space and the first not vertical: the determinant of the second and third
modulo the first, read in their components across the first and along the vertical, is that of the
three vectors. -/
theorem planeDet_mul_lift_sub {A : Fin 3 → EuclideanSpace ℝ (Fin 3)} (h0 : shadowL (A 0) ≠ 0) :
    planeDet (shadowL (A 0)) (shadowL (A 1)) * (A 2 2 - inner ℝ (shadowL (A 2)) (shadowL (A 0)) /
        inner ℝ (shadowL (A 0)) (shadowL (A 0)) * A 0 2) -
      planeDet (shadowL (A 0)) (shadowL (A 2)) * (A 1 2 - inner ℝ (shadowL (A 1)) (shadowL (A 0)) /
        inner ℝ (shadowL (A 0)) (shadowL (A 0)) * A 0 2) =
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det A := by
  have hin : ∀ u v : EuclideanSpace ℝ (Fin 2), inner ℝ u v = u 0 * v 0 + u 1 * v 1 := fun u v => by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
  have hN := inner_self_ne_zero (𝕜 := ℝ).2 h0
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, planeDet, hin, shadowL_apply_zero, shadowL_apply_one,
    ← sq] at hN ⊢
  field_simp
  ring

/-- The strip in the plane through the first axis of space which is turned by the angle `θ s` from
the second coordinate direction towards the third over the parameter `s`. -/
def turnPoint (θ : ℝ → ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.1, q.2 * Real.cos (θ q.1), q.2 * Real.sin (θ q.1)]

/-- The turned strip is smooth. -/
theorem contDiff_turnPoint {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ (turnPoint θ) := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;> simp [turnPoint] <;> fun_prop

/-- The plane through the first axis of space turned by the angle `α` from the second coordinate
direction towards the third. -/
def turnL (α : ℝ) : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Real.cos α • EuclideanSpace.single 1 1 +
      Real.sin α • EuclideanSpace.single 2 1)

/-- The turned plane is embedded. -/
theorem injective_turnL (α : ℝ) : Injective (turnL α) := fun v w hvw => by
  have h := fun j => congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x j) hvw
  have h0 : v.1 = w.1 := by simpa [turnL] using h 0
  have h1 : v.2 * Real.cos α = w.2 * Real.cos α := by simpa [turnL] using h 1
  have h2 : v.2 * Real.sin α = w.2 * Real.sin α := by simpa [turnL] using h 2
  refine Prod.ext h0 ?_
  linear_combination Real.cos α * h1 + Real.sin α * h2 +
    (w.2 - v.2) * Real.sin_sq_add_cos_sq α

/-- The derivative of the turned strip along the axis. -/
theorem hasFDerivAt_turnPoint {θ : ℝ → ℝ} {s : ℝ} (hθ : DifferentiableAt ℝ θ s) :
    HasFDerivAt (turnPoint θ) (turnL (θ s)) (s, 0) := by
  have h : turnPoint θ = fun q => q.1 • EuclideanSpace.single 0 (1 : ℝ) +
      q.2 • (Real.cos (θ q.1) • EuclideanSpace.single 1 (1 : ℝ) +
        Real.sin (θ q.1) • EuclideanSpace.single 2 (1 : ℝ)) := by
    funext q
    ext i
    fin_cases i <;> simp [turnPoint]
  have hθ' : DifferentiableAt ℝ (fun q : ℝ × ℝ => θ q.1) (s, 0) :=
    DifferentiableAt.comp (s, (0 : ℝ)) hθ differentiableAt_fst
  have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ =>
      Real.cos (θ q.1) • EuclideanSpace.single 1 (1 : ℝ) +
        Real.sin (θ q.1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (s, 0) :=
    (hθ'.cos.smul_const _).add (hθ'.sin.smul_const _)
  rw [h]
  have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((s, 0) : ℝ × ℝ))).smul_const
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) |>.add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((s, 0) : ℝ × ℝ))).smul h1.hasFDerivAt)
  exact h2.congr_fderiv (by simp [turnL])

/-- The maps `B i` are tubes around their axes `s ↦ B i (s, 0, 0)`: along the axes they preserve
orientation, and once round the axis the transverse plane comes back up to half a turn. -/
structure IsTube (o : Manifold.Orientation I M) (B : Fin n → EuclideanSpace ℝ (Fin 3) → M) :
    Prop where
  contMDiff (i : Fin n) : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ (B i)
  preservesAt (i : Fin n) (s : ℝ) :
    (Manifold.Orientation.euclidean 3).PreservesAt o (B i) !₂[s, 0, 0]
  add_one (i : Fin n) : (∀ s x y, B i !₂[s + 1, x, y] = B i !₂[s, x, y]) ∨
    ∀ s x y, B i !₂[s + 1, x, y] = B i !₂[s, -x, -y]

/-- The bands in the tubes `B i` whose transverse lines make the angle `θ i s` with the second
coordinate direction, positive towards the third. -/
def tubeBand (B : Fin n → EuclideanSpace ℝ (Fin 3) → M) (θ : Fin n → ℝ → ℝ) (i : Fin n)
    (q : ℝ × ℝ) : M :=
  B i !₂[q.1, q.2 * Real.cos (θ i q.1), q.2 * Real.sin (θ i q.1)]

namespace IsTube

variable {B : Fin n → EuclideanSpace ℝ (Fin 3) → M} {θ : Fin n → ℝ → ℝ}

/-- Bands in tubes are smooth. -/
theorem contMDiff_tubeBand (hB : IsTube o B) (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (tubeBand B θ i) :=
  (hB.contMDiff i).comp (contDiff_turnPoint (hθ i)).contMDiff

/-! ### Tubes in a fibre chart -/

/-- A tube read in a fibre chart is differentiable on its axis. -/
theorem differentiableAt_fibreInv (hB : IsTube o B) (h : IsFibreChart o p e ψ) {i : Fin n} {s : ℝ}
    (hs : B i !₂[s, 0, 0] ∈ range ψ) :
    DifferentiableAt ℝ (fun q => fibreInv ψ (B i q)) !₂[s, 0, 0] :=
  (contMDiffAt_iff_contDiffAt.1 ((h.contMDiffAt_fibreInv hs).comp _
    (hB.contMDiff i).contMDiffAt)).differentiableAt (by simp)

/-- A tube read in a fibre chart has positive Jacobian determinant on its axis. -/
theorem det_fderiv_pos (hB : IsTube o B) (h : IsFibreChart o p e ψ) {i : Fin n} {s : ℝ}
    (hs : B i !₂[s, 0, 0] ∈ range ψ) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun j =>
      fderiv ℝ (fun q => fibreInv ψ (B i q)) !₂[s, 0, 0] (EuclideanSpace.single j (1 : ℝ)) := by
  rw [← Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := ψ) (o'' := o) (h.preserves _) ?_
    (h.contMDiff.mdifferentiable (by simp) _) (hB.differentiableAt_fibreInv h hs).mdifferentiableAt
  refine (hB.preservesAt i s).congr_of_eventuallyEq ?_
  filter_upwards [(hB.contMDiff i).continuous.continuousAt.preimage_mem_nhds
    (h.isOpen_range.mem_nhds hs)] with q hq using (h.apply_fibreInv hq).symm

/-- The derivative along the core of a band in a tube, read in a fibre chart. -/
theorem fderiv_tubeBand (hB : IsTube o B) (h : IsFibreChart o p e ψ) {i : Fin n} {s : ℝ}
    (hs : B i !₂[s, 0, 0] ∈ range ψ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) :
    fderiv ℝ (fun y => fibreInv ψ (tubeBand B θ i y)) (s, 0) =
      (fderiv ℝ (fun q => fibreInv ψ (B i q)) !₂[s, 0, 0]).comp (turnL (θ i s)) := by
  have h1 : turnPoint (θ i) (s, 0) = !₂[s, 0, 0] := by simp [turnPoint]
  exact (HasFDerivAt.comp (g := fun q => fibreInv ψ (B i q)) ((s, 0) : ℝ × ℝ)
    (by rw [h1]; exact (hB.differentiableAt_fibreInv h hs).hasFDerivAt)
    (hasFDerivAt_turnPoint ((hθ i).differentiable (by simp) s))).fderiv

/-- The velocity of the shadow of the axis of a tube. -/
theorem deriv_core (hB : IsTube o B) (h : IsFibreChart o p e ψ) {i : Fin n} {s : ℝ}
    (hs : B i !₂[s, 0, 0] ∈ range ψ) : deriv (fun s => e (p (B i !₂[s, 0, 0]))) s =
      shadowL (fderiv ℝ (fun q => fibreInv ψ (B i q)) !₂[s, 0, 0] (EuclideanSpace.single 0 1)) := by
  have h1 : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) (1, 0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s 0)
  have h2 := (h.deriv_comp_curve (hB.contMDiff_tubeBand (θ := 0) (fun _ => contDiff_const) i) h1
    (by simpa [tubeBand] using hs)).1
  rw [hB.fderiv_tubeBand h hs (θ := 0) fun _ => contDiff_const] at h2
  simpa [tubeBand, turnL] using h2

/-- **The twist data of a band in a tube** are those of a vector which turns, with the angle of the
band, in a positively oriented basis of the plane. -/
theorem exists_twist (hB : IsTube o B) (h : IsFibreChart o p e ψ) {i : Fin n} {s : ℝ}
    (hs : B i !₂[s, 0, 0] ∈ range ψ)
    (hd : deriv (fun s => e (p (B i !₂[s, 0, 0]))) s ≠ 0) :
    ∃ D₁ L₁ D₂ L₂ : ℝ, 0 < D₁ * L₂ - D₂ * L₁ ∧ ∀ θ : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (θ i)) →
      twistDet p e (tubeBand B θ) i s = Real.cos (θ i s) * D₁ + Real.sin (θ i s) * D₂ ∧
        twistLift p e ψ (tubeBand B θ) i s =
          Real.cos (θ i s) * L₁ + Real.sin (θ i s) * L₂ := by
  have hdet := hB.det_fderiv_pos h hs
  rw [hB.deriv_core h hs] at hd
  set A : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j =>
    fderiv ℝ (fun q => fibreInv ψ (B i q)) !₂[s, 0, 0] (EuclideanSpace.single j 1) with hA
  refine ⟨planeDet (shadowL (A 0)) (shadowL (A 1)),
    A 1 2 - inner ℝ (shadowL (A 1)) (shadowL (A 0)) / inner ℝ (shadowL (A 0)) (shadowL (A 0)) *
      A 0 2, planeDet (shadowL (A 0)) (shadowL (A 2)),
    A 2 2 - inner ℝ (shadowL (A 2)) (shadowL (A 0)) / inner ℝ (shadowL (A 0)) (shadowL (A 0)) *
      A 0 2, hdet.trans_eq (planeDet_mul_lift_sub hd).symm, fun θ hθ => ?_⟩
  have hs' : tubeBand B θ i (s, 0) ∈ range ψ := by simpa [tubeBand] using hs
  have h0 : fderiv ℝ (fun y => fibreInv ψ (tubeBand B θ i y)) (s, 0) (1, 0) = A 0 := by
    simp [hB.fderiv_tubeBand h hs hθ, turnL, hA]
  have h1 : fderiv ℝ (fun y => fibreInv ψ (tubeBand B θ i y)) (s, 0) (0, 1) =
      Real.cos (θ i s) • A 1 + Real.sin (θ i s) • A 2 := by
    simp [hB.fderiv_tubeBand h hs hθ, turnL, hA]
  rw [h.twistDet_eq (hB.contMDiff_tubeBand hθ) i hs',
    h.twistLift_eq (hB.contMDiff_tubeBand hθ) i hs', h0, h1]
  constructor
  · simp [planeDet]
    ring
  · simp only [map_add, map_smul, inner_add_left, real_inner_smul_left, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring

/-- If the third direction of a tube is vertical, the shadow of its axis is immersed, and the band
across this direction is not vertical. -/
theorem deriv_core_ne_zero_of_vertical (hB : IsTube o B) (h : IsFibreChart o p e ψ) {i : Fin n}
    {s : ℝ} (hs : B i !₂[s, 0, 0] ∈ range ψ)
    (hv : ∀ y, p (B i !₂[s, 0, y]) = p (B i !₂[s, 0, 0])) :
    deriv (fun s => e (p (B i !₂[s, 0, 0]))) s ≠ 0 ∧
      twistDet p e (tubeBand B 0) i s ≠ 0 := by
  have hdet := (hB.det_fderiv_pos h hs).ne'
  have hd := (hB.differentiableAt_fibreInv h hs).hasFDerivAt
  have hs' : tubeBand B 0 i (s, 0) ∈ range ψ := by simpa [tubeBand] using hs
  rw [h.twistDet_eq (hB.contMDiff_tubeBand (θ := 0) fun _ => contDiff_const) i hs',
    hB.fderiv_tubeBand h hs (θ := 0) fun _ => contDiff_const, hB.deriv_core h hs]
  set L := fderiv ℝ (fun q => fibreInv ψ (B i q)) !₂[s, 0, 0]
  have hL : shadowL (L (EuclideanSpace.single 2 1)) = 0 := by
    have hγ : HasDerivAt (fun y : ℝ => (!₂[s, 0, y] : EuclideanSpace ℝ (Fin 3)))
        (EuclideanSpace.single 2 1) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
        |>.const_add (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3))
      rw [one_smul] at h1
      refine h1.congr_of_eventuallyEq (.of_forall fun y => PiLp.ext fun j => ?_)
      fin_cases j <;> simp
    refine (shadowL.hasFDerivAt.comp_hasDerivAt 0 (hd.comp_hasDerivAt 0 hγ)).unique
      ((hasDerivAt_const 0 (e (p (B i !₂[s, 0, 0])))).congr_of_eventuallyEq ?_)
    filter_upwards [((hB.contMDiff i).continuous.continuousAt.comp
      hγ.continuousAt).preimage_mem_nhds (h.isOpen_range.mem_nhds hs)] with y hy
    exact (h.chart_proj_fibreInv hy).symm.trans (by rw [comp_apply, hv])
  rw [det_of_shadowL_vertical_eq_zero hL] at hdet
  have h1 := left_ne_zero_of_mul hdet
  refine ⟨fun h0 => h1 ?_, by simpa [turnL] using h1⟩
  simp [h0, planeDet]

/-- A band in a tube which makes `k` half turns once round the axis is an annulus or a Möbius
band. -/
theorem isClosedBand (hB : IsTube o B) {i : Fin n} {k : ℤ} (hk : ∀ s, θ i (s + 1) = θ i s + k * π) :
    IsClosedBand (tubeBand B θ) i := by
  simp only [IsClosedBand, tubeBand, hk, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
  rcases hB.add_one i with h | h <;> rcases Int.even_or_odd k with hk | hk <;>
    simp [h, hk.neg_one_zpow]

/-- Bands in tubes are immersed along their cores if the cores lie in the interior and have
immersed shadows. -/
theorem isImmersedBands_of_core (hB : IsTube o B)
    (hint : ∀ i s, I.IsInteriorPoint (B i !₂[s, 0, 0]))
    (hsh : ∀ e ψ, IsFibreChart o p e ψ → ∀ i s, p (B i !₂[s, 0, 0]) ∈ e.source →
      deriv (fun s => e (p (B i !₂[s, 0, 0]))) s ≠ 0) (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) :
    IsImmersedBands o p (tubeBand B θ) := by
  have hcore : ∀ i s, tubeBand B θ i (s, 0) = B i !₂[s, 0, 0] := fun i s => by simp [tubeBand]
  refine ⟨hB.contMDiff_tubeBand hθ, fun i s => ?_, fun i s => hcore i s ▸ hint i s,
    fun e ψ h i s hs => ?_⟩
  · obtain ⟨C, hC, -⟩ := hB.preservesAt i s
    have h1 := hasFDerivAt_turnPoint ((hθ i).differentiable (by simp) s)
    have h2 : turnPoint (θ i) (s, 0) = !₂[s, 0, 0] := by simp [turnPoint]
    have h3 := HasMFDerivAt.comp (I := 𝓘(ℝ, ℝ × ℝ)) (g := B i) ((s, 0) : ℝ × ℝ)
      (by rw [h2]; exact ((hB.contMDiff i).mdifferentiable (by simp) _).hasMFDerivAt)
      h1.hasMFDerivAt
    have h4 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (tubeBand B θ i) (s, 0) = _ := h3.mfderiv
    have h5 : Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I (B i) !₂[s, 0, 0]) :=
      fun v w h => C.injective (by rw [hC, hC, h])
    rw [h4]
    exact h5.comp (injective_turnL (θ i s))
  · simp only [hcore] at hs ⊢
    exact hsh e ψ h i s hs

/-- Bands in tubes are immersed along their cores if one band in the tubes is. -/
theorem isImmersedBands (hB : IsTube o B) {θ₀ : Fin n → ℝ → ℝ}
    (h₀ : IsImmersedBands o p (tubeBand B θ₀)) (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) :
    IsImmersedBands o p (tubeBand B θ) :=
  hB.isImmersedBands_of_core (fun i s => by simpa [tubeBand] using h₀.isInteriorPoint i s)
    (fun e ψ h i s => by simpa [tubeBand] using h₀.shadow e ψ h i s) hθ

/-- Bands in tubes depend smoothly on the angles. -/
theorem contMDiff_family (hB : IsTube o B) {Θ : ℝ → Fin n → ℝ → ℝ}
    (hΘ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Θ q.1 i q.2) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => tubeBand B (Θ q.1) i q.2 := by
  refine (hB.contMDiff i).comp (ContDiff.contMDiff (contDiff_piLp' 2 fun j => ?_))
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Θ q.1 i q.2.1 :=
    (hΘ i).comp (contDiff_fst.prodMk contDiff_snd.fst)
  fin_cases j <;> simp <;> fun_prop

/-- A smooth family of bands in tubes turns about the axes. -/
theorem isTurning (hB : IsTube o B) {Θ : ℝ → Fin n → ℝ → ℝ}
    (h₀ : IsImmersedBands o p (tubeBand B θ))
    (hΘ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Θ q.1 i q.2) (a b : ℝ) :
    IsTurning o p (fun u => tubeBand B (Θ u)) a b :=
  .of_contMDiff (hB.contMDiff_family hΘ) (fun u _ => hB.isImmersedBands h₀ fun i =>
    (hΘ i).comp (contDiff_const.prodMk contDiff_id)) fun u _ i s => by simp [tubeBand]

/-- The numbers of times that the bands of a family in tubes pass the vertical direction change,
once round the axis, by the difference of the numbers of half turns at the two ends. -/
theorem timeIndex_add_one (hB : IsTube o B) {Θ : ℝ → Fin n → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp : IsFibred o p) (h₀ : IsImmersedBands o p (tubeBand B θ))
    (hΘ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Θ q.1 i q.2) {k l : Fin n → ℤ}
    (hk : ∀ i s, Θ a i (s + 1) = Θ a i s + k i * π) (hl : ∀ i s, Θ b i (s + 1) = Θ b i s + l i * π)
    {T : Fin n → ℝ → ℤ} (hT : IsTimeIndex o p (fun u => tubeBand B (Θ u)) a b T) (i : Fin n)
    (s : ℝ) : T i (s + 1) = T i s + (k i - l i) := by
  set Θ' : ℝ → Fin n → ℝ → ℝ := fun u i s => Θ u i (s + 1)
  have hΘ' : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Θ' q.1 i q.2 := fun i =>
    (hΘ i).comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))
  have hcore : ∀ θ i s, tubeBand B θ i (s, 0) = B i !₂[s, 0, 0] := fun θ i s => by simp [tubeBand]
  have hint := h₀.isInteriorPoint i s
  obtain ⟨e, ψ, h, hsrc⟩ := hp _ hint
  have hd := h₀.shadow e ψ h i s hsrc
  have hr := h.mem_range _ hint hsrc
  simp only [hcore] at hint hsrc hd hr
  have h1 : B i !₂[s + 1, 0, 0] = B i !₂[s, 0, 0] :=
    (hB.add_one i).elim (fun h => h s 0 0) fun h => by simpa using h s 0 0
  obtain ⟨D₁, L₁, D₂, L₂, hDL, htw⟩ := hB.exists_twist h hr hd
  obtain ⟨β, hβ⟩ := AxisCrossings.exists_index_turning hDL
  -- the passes at a parameter, through the angles
  have hidx : ∀ {Θ : ℝ → Fin n → ℝ → ℝ}, (∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Θ q.1 i q.2) →
      AxisCrossings.index (fun u => twistDet p e (tubeBand B (Θ u)) i s)
        (fun u => twistLift p e ψ (tubeBand B (Θ u)) i s) a b =
      AxisCrossings.level (Θ a i s - β) - AxisCrossings.level (Θ b i s - β) := fun {Θ} hΘ => by
    have h2 : Continuous fun u => Θ u i s :=
      (hΘ i).continuous.comp (continuous_id.prodMk continuous_const)
    rw [← hβ (fun u => Θ u i s) a b hab h2.continuousOn]
    exact AxisCrossings.index_congr fun u _ =>
      htw _ fun i => (hΘ i).comp (contDiff_const.prodMk contDiff_id)
  -- continuity and nonvanishing
  have hreg : ∀ {Θ : ℝ → Fin n → ℝ → ℝ}, (∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Θ q.1 i q.2) →
      ∀ s, p (B i !₂[s, 0, 0]) ∈ e.source →
      ContinuousOn (fun u => (twistDet p e (tubeBand B (Θ u)) i s,
        twistLift p e ψ (tubeBand B (Θ u)) i s)) (Icc a b) ∧
      ∀ u ∈ Icc a b, twistDet p e (tubeBand B (Θ u)) i s = 0 →
        twistLift p e ψ (tubeBand B (Θ u)) i s ≠ 0 := fun {Θ} hΘ s hs =>
    ⟨((hB.isTurning h₀ hΘ a b).continuousOn e ψ h i).comp (f := fun u : ℝ => (u, s)) (by fun_prop)
      fun u hu => ⟨hu, by simpa [hcore] using hs⟩, fun u hu =>
      ((hB.isTurning h₀ hΘ a b).bands u hu).twistLift_ne_zero h i (by simpa only [hcore] using hs)⟩
  obtain ⟨hc, hne⟩ := hreg hΘ (s + 1) (by rwa [h1])
  obtain ⟨hc', hne'⟩ := hreg hΘ' s hsrc
  rw [hT i s e ψ h (by simpa only [hcore] using hsrc), hidx hΘ,
    hT i (s + 1) e ψ h (by simpa only [hcore, h1] using hsrc),
    AxisCrossings.index_eq_of_mul_eq hab hc'.fst hc'.snd hne' hc.fst hc.snd hne fun u hu => ?_,
    hidx hΘ']
  · simp only [Θ', hk, hl, add_sub_right_comm, AxisCrossings.level_add_int_mul_pi]
    ring
  · obtain ⟨ε, -, hε⟩ := exists_twist_add_one (g := tubeBand B (Θ u)) (g' := tubeBand B (Θ' u))
      (i := i) ((hB.add_one i).imp (fun h s t => by simp only [tubeBand, h, Θ'])
        fun h s t => by simp only [tubeBand, h, Θ', neg_mul]) p e ψ
    rw [(hε s).1, (hε s).2]
    ring

/-- **The law of inserted half twists.**  If the bands of a framing are turned in tubes about their
cores by `k i` right-handed half turns, the number of half twists grows by the sum of the `k i`. -/
theorem hasHalfTwists_eq_add (hB : IsTube o B) (hp : IsFibred o p) {θ' : Fin n → ℝ → ℝ}
    (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hθ' : ∀ i, ContDiff ℝ ∞ (θ' i)) {k k' : Fin n → ℤ}
    (hk : ∀ i s, θ i (s + 1) = θ i s + k i * π) (hk' : ∀ i s, θ' i (s + 1) = θ' i s + k' i * π)
    {h h' : ℤ} (hh : HasHalfTwists o p (tubeBand B θ) h)
    (hh' : HasHalfTwists o p (tubeBand B θ') h') : h = h' + ∑ i, (k i - k' i) := by
  have h₀ : IsImmersedBands o p (tubeBand B θ) := by
    obtain ⟨G, hG, -, hG0, -⟩ := hh
    exact hG0 ▸ hG.bands 0 (by simp)
  set Θ : ℝ → Fin n → ℝ → ℝ := fun u i s => (1 - u) * θ i s + u * θ' i s
  have hΘ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Θ q.1 i q.2 := fun i => by
    have h1 := (hθ i).comp (contDiff_snd (E := ℝ) (F := ℝ))
    have h2 := (hθ' i).comp (contDiff_snd (E := ℝ) (F := ℝ))
    exact ((contDiff_const.sub contDiff_fst).mul h1).add (contDiff_fst.mul h2)
  have h0 : Θ 0 = θ := by funext i s; simp [Θ]
  have h1 : Θ 1 = θ' := by funext i s; simp [Θ]
  have hK := hB.isTurning h₀ hΘ 0 1
  obtain ⟨T, hT⟩ := hK.exists_timeIndex hp zero_le_one
  refine HasHalfTwists.eq_add (K := fun u => tubeBand B (Θ u)) (by simpa only [h0] using hh)
    (by simpa only [h1] using hh') hp zero_le_one hK hT ?_
  exact fun i s => hB.timeIndex_add_one zero_le_one hp h₀ hΘ (by simpa only [h0] using hk)
    (by simpa only [h1] using hk') hT i s

/-- Bands in tubes, turned by almost every constant angle, have simple vertical points. -/
theorem exists_hasSimpleVertical (hB : IsTube o B) (hp : IsFibred o p)
    (h₀ : IsImmersedBands o p (tubeBand B θ)) (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) :
    ∃ c : ℝ, HasSimpleVertical o p (tubeBand B fun i s => θ i s + c) := by
  have hcore : ∀ θ i s, tubeBand B θ i (s, 0) = B i !₂[s, 0, 0] := fun θ i s => by simp [tubeBand]
  have hint : ∀ i s, I.IsInteriorPoint (B i !₂[s, 0, 0]) := fun i s =>
    hcore θ i s ▸ h₀.isInteriorPoint i s
  have hθc : ∀ c : ℝ, ∀ i, ContDiff ℝ ∞ fun s => θ i s + c := fun c i => (hθ i).add contDiff_const
  choose e ψ h hsrc using fun x : Fin n × ℝ => hp _ (hint x.1 x.2)
  set U : Fin n × ℝ → Set ℝ := fun x => {s | B x.1 !₂[s, 0, 0] ∈ range (ψ x)}
  have hcont : ∀ i, Continuous fun s : ℝ => B i !₂[s, 0, 0] := fun i =>
    (hB.contMDiff i).continuous.comp (by fun_prop)
  have hUo : ∀ x, IsOpen (U x) := fun x => (h x).isOpen_range.preimage (hcont x.1)
  have hU : ∀ x : Fin n × ℝ, U x ∈ 𝓝 x.2 := fun x =>
    (hUo x).mem_nhds ((h x).mem_range _ (hint _ _) (hsrc x))
  choose S hS hSU using fun i => TopologicalSpace.countable_cover_nhds fun s : ℝ => hU (i, s)
  set A : Fin n × ℝ → ℝ → ℝ → ℝ := fun x c => twistDet p (e x) (tubeBand B fun i s => θ i s + c) x.1
    with hA
  have hAd : ∀ x c, ∀ s ∈ U x, DifferentiableAt ℝ (A x c) s := fun x c s hs =>
    (h x).differentiableAt_twistDet (hB.contMDiff_tubeBand (hθc c)) x.1 (by rwa [hcore])
  have hAeq : ∀ x, ∀ s ∈ U x, (A x 0 s ≠ 0 ∨ A x (π / 2) s ≠ 0) ∧
      ∀ c, A x c s = Real.cos c * A x 0 s + Real.sin c * A x (π / 2) s := fun x s hs => by
    have hd := h₀.shadow (e x) (ψ x) (h x) x.1 s
      (by rw [hcore]; exact ((h x).mem_range_iff (hint x.1 s)).1 hs)
    simp only [hcore] at hd
    obtain ⟨D₁, L₁, D₂, L₂, hDL, htw⟩ := hB.exists_twist (h x) hs hd
    have h1 := fun c => (htw _ (hθc c)).1
    simp only [hA, h1, Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_zero, Real.sin_zero]
    refine ⟨?_, fun c => by ring⟩
    by_contra hcon
    push Not at hcon
    have h2 := Real.sin_sq_add_cos_sq (θ x.1 s)
    have h3 : D₁ = 0 := by
      linear_combination Real.cos (θ x.1 s) * hcon.1 - Real.sin (θ x.1 s) * hcon.2 - D₁ * h2
    have h4 : D₂ = 0 := by
      linear_combination Real.sin (θ x.1 s) * hcon.1 + Real.cos (θ x.1 s) * hcon.2 - D₂ * h2
    simp [h3, h4] at hDL
  have hae : ∀ᵐ t : ℝ, ∀ i, ∀ y ∈ S i, ¬ ∃ s ∈ U (i, y), A (i, y) 0 s + t * A (i, y) (π / 2) s = 0 ∧
      deriv (A (i, y) 0) s + t * deriv (A (i, y) (π / 2)) s = 0 :=
    MeasureTheory.ae_all_iff.2 fun i => (MeasureTheory.ae_ball_iff (hS i)).2 fun y _ =>
      MeasureTheory.measure_eq_zero_iff_ae_notMem.1 (MeasureTheory.volume_setOf_exists_double_zero
        (hAd (i, y) 0) (hAd (i, y) (π / 2)) fun s hs => (hAeq (i, y) s hs).1)
  obtain ⟨t, ht⟩ := hae.exists
  refine ⟨Real.arctan t, fun e' ψ' h' i s hs h0 => ?_⟩
  have hmem : s ∈ ⋃ y ∈ S i, U (i, y) := by
    rw [hSU i]
    exact mem_univ s
  obtain ⟨y, hy, hsy⟩ := mem_iUnion₂.1 hmem
  have hr : tubeBand B (fun i s => θ i s + Real.arctan t) i (s, 0) ∈ range (ψ (i, y)) := by
    rwa [hcore]
  have hcos := (Real.cos_arctan_pos t).ne'
  have hsin : Real.sin (Real.arctan t) = t * Real.cos (Real.arctan t) := by
    rw [← Real.tan_mul_cos hcos, Real.tan_arctan]
  refine (h (i, y)).deriv_twistDet_ne_zero_of_isFibreChart h' (hB.contMDiff_tubeBand (hθc _)) i hr
    (h'.mem_range _ (by rw [hcore]; exact hint i s) hs) (fun h1 h2 => ht i y hy ⟨s, hsy, ?_, ?_⟩) h0
  · have h3 := h1.symm.trans ((hAeq (i, y) s hsy).2 (Real.arctan t))
    rw [hsin] at h3
    refine (mul_eq_zero.1 ?_).resolve_left hcos
    linear_combination -h3
  · have h3 : A (i, y) (Real.arctan t) =ᶠ[𝓝 s] fun s => Real.cos (Real.arctan t) * A (i, y) 0 s +
        Real.sin (Real.arctan t) * A (i, y) (π / 2) s := by
      filter_upwards [(hUo (i, y)).mem_nhds hsy] with s hs using (hAeq (i, y) s hs).2 _
    have h4 := h2.symm.trans h3.deriv_eq
    rw [deriv_fun_add ((hAd _ _ s hsy).const_mul _) ((hAd _ _ s hsy).const_mul _),
      deriv_const_mul_field, deriv_const_mul_field, hsin] at h4
    refine (mul_eq_zero.1 ?_).resolve_left hcos
    linear_combination -h4

end IsTube

end Skein.Fibred
