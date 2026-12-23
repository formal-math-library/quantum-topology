/-
Annuli round circles of the boundary that are null-homotopic in a polyhedral manifold.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.BoundaryMove
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.Untwist
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveStrip
import Canon.Other.Proofs.Lemmas.Topology.PolarDisc

/-!
# An annulus round a circle of the boundary

A simple closed curve of the boundary of a polyhedral 3-manifold that spans a singular disc in the
manifold is the core of a strip of the boundary, which is not twisted, as the disc pushed into a
collar shows. So an open annulus of the plane maps into the boundary, injectively, with the unit
circle going onto the curve.

## Main definitions

* `Manifold3.Hyperbolisation.openAnnulus`: the annulus of the plane.

## Main results

* `Manifold3.Hyperbolisation.exists_annulusChart`: the annulus round the curve.
* `Manifold3.Hyperbolisation.isOpen_image_annulus`: it is open in the boundary.

This file contains an auxiliary definition and lemmas only.
-/

noncomputable section

open Set Function Metric Topology Geometry Geometry.SimplicialComplex Canon TopManifold Filter
open scoped Real

namespace Manifold3.Hyperbolisation

/-- The open annulus round the unit circle between the radii one half and two. -/
def openAnnulus : Set ℂ := {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2}

/-- The annulus is open. -/
theorem isOpen_openAnnulus : IsOpen openAnnulus :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- The annulus avoids zero. -/
theorem ne_zero_of_mem_openAnnulus {z : ℂ} (hz : z ∈ openAnnulus) : z ≠ 0 := fun h => by
  have := hz.1
  rw [h, norm_zero] at this
  linarith

/-- The unit circle lies in the annulus. -/
theorem circle_mem_openAnnulus (u : Circle) : (u : ℂ) ∈ openAnnulus := by
  constructor <;> rw [Circle.norm_coe] <;> norm_num

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The strip round a curve that spans a disc is not twisted. -/
theorem twist_eq_one {A : Set E} (hA : IsCompactPolyhedron A) (hM : IsTopologicalManifold 3 A)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {Θ : ℝ × ℝ → setBoundary A} (hΘ : Continuous Θ)
    (hper : ∀ x y, Θ (x + 1, y) = Θ (x, ε * y))
    (hinj : ∀ p q : ℝ × ℝ, |p.2| ≤ 1 → |q.2| ≤ 1 → Θ p = Θ q →
      ∃ n : ℤ, q = (p.1 + n, ε ^ n * p.2))
    {D : ℂ → E} (hD : ContinuousOn D (closedBall 0 1)) (hDA : MapsTo D (closedBall 0 1) A)
    (hrim : ∀ t : ℝ, D (Circle.exp (2 * π * t)) = Θ (t, 0)) : ε = 1 := by
  classical
  obtain ⟨c, hc, hcinj, hcA, hc0, -, -⟩ := exists_boundaryParametrisation hA hM
  have hzI : ∀ p ∈ (DehnLemma.stripSlab : Set (EuclideanSpace ℝ (Fin 3))), p 2 ∈ Icc (0 : ℝ) 1 := fun p hp =>
    ⟨hp.2.1.le, hp.2.2.le⟩
  obtain ⟨x₀, hx₀⟩ : A.Nonempty := ⟨D 0, hDA (mem_closedBall_self zero_le_one)⟩
  -- collar coordinates over the strip
  let J : EuclideanSpace ℝ (Fin 3) → A := fun p =>
    if h : c ((Θ (p 0, p 1) : E), p 2) ∈ A then ⟨_, h⟩ else ⟨x₀, hx₀⟩
  have hJ : ∀ p ∈ (DehnLemma.stripSlab : Set (EuclideanSpace ℝ (Fin 3))), (J p : E) = c ((Θ (p 0, p 1) : E), p 2) :=
    fun p hp => by
      show Subtype.val (dite _ _ _) = _
      rw [dif_pos (hcA (show (_, _) ∈ setBoundary A ×ˢ Icc (0 : ℝ) 1 from
        ⟨(Θ (p 0, p 1)).2, hzI p hp⟩))]
  -- the disc, pushed to half height at the rim
  let G : ℂ → E := fun z =>
    if ‖z‖ ≤ 1 / 2 then D (2 * z) else c (D (z / ‖z‖), ‖z‖ - 1 / 2)
  have hcirc : ∀ z : ℂ, z ≠ 0 → ∃ t : ℝ, z / ‖z‖ = Circle.exp (2 * π * t) := fun z hz => by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective ⟨z / ‖z‖, mem_sphere_zero_iff_norm.2
      (by rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)])⟩
    refine ⟨θ / (2 * π), ?_⟩
    rw [mul_div_cancel₀ _ (by positivity), hθ]
  have hDb : ∀ z : ℂ, z ≠ 0 → D (z / ‖z‖) ∈ setBoundary A := fun z hz => by
    obtain ⟨t, ht⟩ := hcirc z hz
    rw [ht, hrim]
    exact (Θ (t, 0)).2
  have hne : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → z ≠ 0 := fun z hz h => by
    rw [h, norm_zero] at hz; linarith
  have hpair : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 1 →
      (D (z / ‖z‖), ‖z‖ - 1 / 2) ∈ setBoundary A ×ˢ Icc (0 : ℝ) 1 :=
    fun z h1 h2 => ⟨hDb z (hne z h1), by constructor <;> dsimp <;> linarith⟩
  have hG : ContinuousOn G (closedBall 0 1) := by
    have hcover : closedBall (0 : ℂ) 1 ⊆
        closedBall 0 (1 / 2) ∪ {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := fun z hz => by
      rcases le_or_gt ‖z‖ (1 / 2) with h | h
      · exact .inl (mem_closedBall_zero_iff.2 h)
      · exact .inr ⟨h.le, mem_closedBall_zero_iff.1 hz⟩
    refine ContinuousOn.mono ?_ hcover
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closedBall
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
    · refine (hD.comp (by fun_prop) fun z hz => ?_).congr fun z hz =>
        if_pos (mem_closedBall_zero_iff.1 hz)
      rw [mem_closedBall_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_ofNat]
      linarith
    · have hdiv : ContinuousOn (fun z : ℂ => z / (‖z‖ : ℂ)) {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
        continuousOn_id.div (by fun_prop) fun z hz => by
          simpa using hne z hz.1
      refine (hc.1.comp ((hD.comp hdiv fun z hz => ?_).prodMk (by fun_prop))
        fun z hz => hpair z hz.1 hz.2).congr fun z hz => ?_
      · rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, norm_norm,
          div_self (norm_ne_zero_iff.2 (hne z hz.1))]
      · by_cases h : ‖z‖ ≤ 1 / 2
        · have h' : ‖z‖ = 1 / 2 := le_antisymm h hz.1
          show (if _ then _ else _) = _
          rw [if_pos h]
          show D (2 * z) = c (D (z / ‖z‖), ‖z‖ - 1 / 2)
          rw [h', sub_self, hc0 _ (by simpa [h'] using hDb z (hne z hz.1))]
          congr 1
          push_cast
          ring
        · exact if_neg h
  have hGA : MapsTo G (closedBall 0 1) A := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    show (if _ then _ else _) ∈ A
    split_ifs with h
    · refine hDA (mem_closedBall_zero_iff.2 ?_)
      rw [norm_mul, Complex.norm_ofNat]
      linarith
    · exact hcA (hpair z (not_le.1 h).le hz)
  let R := Complex.orthonormalBasisOneI.repr
  have hR : ∀ w : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, R.symm w ∈ closedBall (0 : ℂ) 1 :=
    fun w => mem_closedBall_zero_iff.2
      ((LinearIsometryEquiv.norm_map _ _).le.trans (mem_closedBall_zero_iff.1 w.2))
  let F : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, A) :=
    ⟨fun w => ⟨G (R.symm w), hGA (hR w)⟩, (hG.comp_continuous
      (R.symm.continuous.comp continuous_subtype_val) hR).subtype_mk _⟩
  have hcon : ContinuousOn J DehnLemma.stripSlab := by
    refine IsEmbedding.subtypeVal.isInducing.continuousOn_iff.2 ?_
    refine (hc.1.comp ?_ fun p hp => (⟨(Θ (p 0, p 1)).2, hzI p hp⟩ :
      (_, _) ∈ setBoundary A ×ˢ Icc (0 : ℝ) 1)).congr hJ
    exact ((continuous_subtype_val.comp (hΘ.comp (by fun_prop))).continuousOn.prodMk
      (PiLp.continuous_apply 2 _ 2).continuousOn)
  have hεabs : |ε| = 1 := (abs_eq zero_le_one).2 hε
  refine DehnLemma.eq_one_of_core_disc Smoothing.handleStraightens hM.toOther hε hcon
    (fun p hp => ?_) (fun p hp q hq he => ?_) F fun t ht => ?_
  · have hp' : DehnLemma.deckMap 1 ε p ∈ DehnLemma.stripSlab := by
      obtain ⟨h1, h2, h3⟩ := hp
      exact ⟨by simpa [DehnLemma.deckMap, abs_mul, hεabs] using h1,
        by simpa [DehnLemma.deckMap] using h2, by simpa [DehnLemma.deckMap] using h3⟩
    refine Subtype.ext ?_
    rw [hJ _ hp', hJ _ hp]
    have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    simp [DehnLemma.deckMap, hper, ← mul_assoc, hεε]
  · have he' := congrArg Subtype.val he
    rw [hJ _ hp, hJ _ hq] at he'
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hcinj
      (show (_, _) ∈ setBoundary A ×ˢ Icc (0 : ℝ) 1 from ⟨(Θ (p 0, p 1)).2, hzI p hp⟩)
      (show (_, _) ∈ setBoundary A ×ˢ Icc (0 : ℝ) 1 from ⟨(Θ (q 0, q 1)).2, hzI q hq⟩) he')
    obtain ⟨n, hn⟩ := hinj _ _ hp.1.le hq.1.le (Subtype.ext h1)
    obtain ⟨e0, e1⟩ := Prod.mk.inj hn
    refine ⟨n, PiLp.ext fun i => ?_⟩
    fin_cases i <;> simp [DehnLemma.deckMap]
    exacts [e0, e1, h2.symm]
  · refine Subtype.ext ?_
    rw [hJ _ ⟨by simp, by simp, by simp; norm_num⟩]
    show G (R.symm (turnPolar (t, 1))) = _
    have hz : R.symm (turnPolar (t, 1)) = (Circle.exp (2 * π * t) : ℂ) := by
      simp [turnPolar, R, Circle.coe_exp]
    have hn : ¬ ‖(Circle.exp (2 * π * t) : ℂ)‖ ≤ 1 / 2 := by
      rw [Circle.norm_coe]; norm_num
    rw [hz]
    show (if _ then _ else _) = _
    rw [if_neg hn, Circle.norm_coe, Complex.ofReal_one, div_one, hrim]
    norm_num
    rfl

/-- **An annulus round a curve.** A simple closed curve of the boundary that spans a singular disc
is the image of the unit circle by a map of the annulus into the boundary, injective there. -/
theorem exists_annulusChart {A : Set E} (hA : IsCompactPolyhedron A)
    (hM : IsTopologicalManifold 3 A) (k : C(Circle, setBoundary A)) (hk : Injective k)
    {D : ℂ → E} (hD : ContinuousOn D (closedBall 0 1)) (hDA : MapsTo D (closedBall 0 1) A)
    (hDk : ∀ u : Circle, D u = k u) :
    ∃ Ψ : ℂ → setBoundary A, ContinuousOn Ψ openAnnulus ∧ InjOn Ψ openAnnulus ∧
      ∀ u : Circle, Ψ u = k u := by
  let γ : ℝ → setBoundary A := fun t => k (Circle.exp (2 * π * t))
  obtain ⟨ε, hε, Θ, hΘ, hΘ0, hΘp, hΘi⟩ := exists_curveStrip (hasPlaneCharts_setBoundary hM)
    (γ := γ) (k.continuous.comp (by fun_prop))
    (fun t => congrArg k (by rw [mul_add, mul_one, Circle.periodic_exp]))
    fun s t h => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hk h)
      refine ⟨-m, ?_⟩
      have hpi : (0 : ℝ) < 2 * π := by positivity
      have : 2 * π * s = 2 * π * (t + m) := by rw [hm]; ring
      have := mul_left_cancel₀ hpi.ne' this
      push_cast
      linarith
  obtain rfl : ε = 1 := twist_eq_one hA hM hε hΘ hΘp hΘi hD hDA fun t => by
    rw [hDk, hΘ0]
  simp only [one_mul, one_zpow] at hΘp hΘi
  refine ⟨fun z => Θ (Complex.arg z / (2 * π), Real.log ‖z‖), fun z hz => ?_, fun z hz w hw h => ?_,
    fun u => ?_⟩
  · have hz0 := ne_zero_of_mem_openAnnulus hz
    have hlog : ContinuousAt (fun z : ℂ => Real.log ‖z‖) z :=
      ContinuousAt.log continuous_norm.continuousAt (norm_ne_zero_iff.2 hz0)
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hs : z ∈ Complex.slitPlane
    · exact hΘ.continuousAt.comp (((Complex.continuousAt_arg hs).div_const _).prodMk hlog)
    -- across the cut the angle of `-z` is used
    have hneg : -z ∈ Complex.slitPlane :=
      (Complex.mem_slitPlane_or_neg_mem_slitPlane hz0).resolve_left hs
    have hper : ∀ (n : ℤ) x y, Θ (x + n, y) = Θ (x, y) := fun n x y => by
      simpa using Function.Periodic.int_mul (f := fun x => Θ (x, y)) (fun x => hΘp x y) n x
    refine ContinuousAt.congr (f := fun z : ℂ =>
      Θ ((Complex.arg (-z) + π) / (2 * π), Real.log ‖z‖))
      (hΘ.continuousAt.comp (((((Complex.continuousAt_arg hneg).comp
        continuous_neg.continuousAt).add continuousAt_const).div_const _).prodMk hlog)) ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hz0] with w hw
    obtain ⟨n, hn⟩ : ∃ n : ℤ, Complex.arg (-w) + π = Complex.arg w + n * (2 * π) := by
      have h := (Complex.arg_neg_coe_angle hw).symm
      rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
      obtain ⟨m, hm⟩ := h
      exact ⟨1 - m, by push_cast; linarith⟩
    rw [hn, add_div, mul_div_assoc, div_self (by positivity), mul_one]
    exact hper n _ _
  · have hlog : ∀ v ∈ openAnnulus, |Real.log ‖v‖| ≤ 1 := fun v hv => by
      have h0 : (0 : ℝ) < ‖v‖ := norm_pos_iff.2 (ne_zero_of_mem_openAnnulus hv)
      have h2 := Real.log_two_lt_d9
      refine abs_le.2 ⟨?_, ?_⟩
      · have := Real.log_le_log (by norm_num) hv.1.le
        rw [one_div, Real.log_inv] at this
        linarith
      · linarith [Real.log_le_log h0 hv.2.le]
    obtain ⟨n, hn⟩ := hΘi _ _ (hlog z hz) (hlog w hw) h
    obtain ⟨e0, e1⟩ := Prod.mk.inj hn
    have hpi : (0 : ℝ) < 2 * π := by positivity
    rw [div_eq_iff hpi.ne', add_mul, div_mul_cancel₀ _ hpi.ne'] at e0
    have hb₁ := Complex.neg_pi_lt_arg z
    have hb₂ := Complex.arg_le_pi z
    have hb₃ := Complex.neg_pi_lt_arg w
    have hb₄ := Complex.arg_le_pi w
    have hn0 : n = 0 := by
      have h1 : (n : ℝ) < 1 := by nlinarith
      have h2 : (-1 : ℝ) < n := by nlinarith
      have : n < 1 := by exact_mod_cast h1
      have : -1 < n := by exact_mod_cast h2
      omega
    rw [hn0] at e0
    refine Complex.ext_norm_arg (Real.log_injOn_pos (norm_pos_iff.2 (ne_zero_of_mem_openAnnulus hz))
      (norm_pos_iff.2 (ne_zero_of_mem_openAnnulus hw)) e1.symm) ?_
    simpa using e0.symm
  · show Θ (_, _) = _
    rw [Circle.norm_coe, Real.log_one, hΘ0]
    show k _ = k u
    congr 1
    rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- An injective image of an open part of the annulus is open in the boundary. -/
theorem isOpen_image_annulus {A : Set E} (hM : IsTopologicalManifold 3 A)
    {Ψ : ℂ → setBoundary A} (hΨ : ContinuousOn Ψ openAnnulus) (hinj : InjOn Ψ openAnnulus)
    {W : Set ℂ} (hW : IsOpen W) (hWA : W ⊆ openAnnulus) : IsOpen (Ψ '' W) :=
  isOpen_image_of_planeCharts
    (fun z => ⟨OpenPartialHomeomorph.refl ℂ, mem_univ z⟩)
    (hasPlaneCharts_setBoundary hM) hW (hΨ.mono hWA) (hinj.mono hWA)

end Manifold3.Hyperbolisation

end
