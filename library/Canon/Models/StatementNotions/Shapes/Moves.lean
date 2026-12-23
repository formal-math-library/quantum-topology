/-
Diagrams whose shapes are joined by families of maps of the pairs have equal values.
-/
import Canon.Lemmas.Lasagna.SupportedIsotopy
import Canon.Models.StatementNotions.Shapes.Lift

/-!
# Moving shapes

A diagram with one centred ball swept by a shape keeps its value when the shape is moved by
families of maps of the pairs supported between the ball and the unit sphere, as long as the
vector `I` stays nowhere tangent: that vector frames all stages.

## Main results

* `Lasagna.shellField`: the vector `I` of the disc, as a field of `ℝ⁴`.
* `Lasagna.Theory.of_evaluate_eq_of_shapeMove`: the values agree.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} (T : Knot.Tube L)

open Classical in
/-- The vector `I` of the disc at the points of positive radius of the shell coordinates. -/
def shellField (x : E4) : E4 :=
  if h : ∃ c : Fin m × ℝ × ℝ × ℂ, 0 < c.2.1 ∧ x = shellMap T c.1 c.2 then
    fderiv ℝ (shellMap T h.choose.1) h.choose.2 (0, 0, Complex.I)
  else 0

/-- The field at a point with given coordinates. -/
theorem shellField_shellMap (i : Fin m) {q : ℝ × ℝ × ℂ} (hq : 0 < q.1) :
    shellField T (shellMap T i q) = fderiv ℝ (shellMap T i) q (0, 0, Complex.I) := by
  have h : ∃ c : Fin m × ℝ × ℝ × ℂ, 0 < c.2.1 ∧ shellMap T i q = shellMap T c.1 c.2 :=
    ⟨(i, q), hq, rfl⟩
  rw [shellField, dif_pos h]
  obtain ⟨hc, he⟩ := h.choose_spec
  generalize h.choose = c at hc he ⊢
  obtain ⟨j, ρ, t, z⟩ := c
  obtain ⟨ρ', t', z'⟩ := q
  obtain ⟨rfl, hρ, hz, n, hn⟩ := eq_of_shellMap_eq T hq hc he
  simp only at hρ hz hn
  subst hρ hz hn
  have e : (fun y : ℝ × ℝ × ℂ => shellMap T i (y + ((0 : ℝ), (n : ℝ) * (2 * Real.pi), (0 : ℂ)))) =
      shellMap T i := funext fun y => by
    rw [show y + ((0 : ℝ), (n : ℝ) * (2 * Real.pi), (0 : ℂ)) =
      (y.1, y.2.1 + n * (2 * Real.pi), y.2.2) by ext <;> simp]
    exact shellMap_periodic T i _ _ _ n
  have h' := fderiv_comp_add_right (𝕜 := ℝ) (f := shellMap T i) (x := (ρ', t, z'))
    ((0 : ℝ), (n : ℝ) * (2 * Real.pi), (0 : ℂ))
  rw [e] at h'
  rw [h']
  simp

/-- The field is continuous at the points of positive radius of the coordinates. -/
theorem continuousAt_shellField (i : Fin m) {q : ℝ × ℝ × ℂ} (hq : 0 < q.1) :
    ContinuousAt (shellField T) (shellMap T i q) := by
  obtain ⟨g, hg, hg0, hev⟩ := exists_shellMap_inverse T i hq
  have hpos : ∀ᶠ y in 𝓝 (shellMap T i q), 0 < (g y).1 :=
    hg.continuousAt.fst.eventually_mem (isOpen_Ioi.mem_nhds (by simpa [hg0] using hq))
  have hd : Continuous fun p : ℝ × ℝ × ℂ =>
      fderiv ℝ (shellMap T i) p (0, 0, Complex.I) :=
    ((contDiff_shellMap T i).continuous_fderiv (by simp)).clm_apply continuous_const
  refine (ContinuousAt.comp (g := fun p : ℝ × ℝ × ℂ =>
    fderiv ℝ (shellMap T i) p (0, 0, Complex.I)) hd.continuousAt hg.continuousAt).congr ?_
  filter_upwards [hev, hpos] with y h1 h2
  show fderiv ℝ (shellMap T i) (g y) _ = _
  conv_rhs => rw [← h1]
  exact (shellField_shellMap T i h2).symm

variable {T}

/-- The framing of a shape is the field along it. -/
theorem Shape.normal_eq_image {S : Shape m} (hpos : ∀ i p v, (i, p, v) ∈ S → 0 < p.1) :
    Shape.normal T S =
      (fun x => (⟨x, shellField T x⟩ : TangentBundle (𝓡 4) E4)) '' Shape.carrier T S := by
  ext x
  constructor
  · rintro ⟨i, p, v, hS, t, rfl⟩
    exact ⟨_, ⟨i, p, v, hS, t, rfl⟩, Bundle.TotalSpace.ext rfl
      (heq_of_eq (shellField_shellMap T i (q := (p.1, t, p.2)) (hpos i p v hS)))⟩
  · rintro ⟨_, ⟨i, p, v, hS, t, rfl⟩, rfl⟩
    exact ⟨i, p, v, hS, t, Bundle.TotalSpace.ext rfl
      (heq_of_eq (shellField_shellMap T i (q := (p.1, t, p.2)) (hpos i p v hS)))⟩

/-- **Moved shapes give equal values.** -/
theorem Theory.of_evaluate_eq_of_shapeMove {R : Type w} [CommRing R] {N : ℕ}
    (A : Theory.{v} R N) {K K' : SphereLink} (D D' : Diagram (fun _ : Unit => K) K') {r : ℝ}
    (hr : 0 < r) (hb : ∀ p ∈ closedBall (0 : E4) 1, (D.ball ()).toFun p = r • p)
    (hb' : ∀ p ∈ closedBall (0 : E4) 1, (D'.ball ()).toFun p = r • p)
    {S S' : Shape m} (hD : D.surface.HasShape T S) (hD' : D'.surface.HasShape T S')
    {Φ : Fin m → ℝ → ℝ × ℂ → ℝ × ℂ}
    (hΦ : ∀ i, Manifold.IsSupportedFamily (Ioo r 1 ×ˢ univ) (Φ i))
    (hmap : Shape.map (fun i => Φ i 1) S = S') (hpos : ∀ i p v, (i, p, v) ∈ S → 0 < p.1)
    (hI : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i p v, (i, p, v) ∈ S →
      (fderiv ℝ (Φ i τ) p v).1 = 0 → (fderiv ℝ (Φ i τ) p v).2.re ≠ 0)
    (d : ℤ × ℤ) (v : A.space K d) :
    DirectSum.of (fun p => A.space K' p) (D'.surface.degree N fun _ => d)
        (A.evaluate D' (fun _ => d) fun _ => v) =
      DirectSum.of (fun p => A.space K' p) (D.surface.degree N fun _ => d)
        (A.evaluate D (fun _ => d) fun _ => v) := by
  have hopen : IsOpen (Ioo r 1 ×ˢ (univ : Set ℂ)) := isOpen_Ioo.prod isOpen_univ
  obtain ⟨Θ, hΘ, hΘeq⟩ := exists_shellLift (fun _ => hopen)
    (fun _ p hp => hr.trans hp.1.1) hΦ T
  have hposΦ : ∀ τ i p, 0 < p.1 → 0 < (Φ i τ p).1 := fun τ i p hp => by
    by_cases h : p ∈ Ioo r 1 ×ˢ (univ : Set ℂ)
    · exact hr.trans ((hΦ i).mapsTo τ h).1.1
    · rw [(hΦ i).eq_of_notMem τ h]; exact hp
  have hlift : ∀ τ, Shape.Lifts T (Θ τ) (fun i => Φ i τ) S := fun τ i p v hS =>
    ⟨((hΦ i).contDiff τ).differentiable (by simp) p, fun t =>
      ⟨(hΘ.contDiff τ).differentiable (by simp) _, by
        filter_upwards [continuous_fst.continuousAt.eventually_mem
          (show Ioi (0 : ℝ) ∈ 𝓝 (p.1, t, p.2).1 from isOpen_Ioi.mem_nhds (hpos i p v hS))] with q hq
        exact hΘeq τ i (q.1, q.2.2) q.2.1 hq⟩⟩
  have hcar : ∀ τ, ∀ x ∈ Θ τ '' D.surface.carrier, ContinuousAt (shellField T) x := by
    intro τ x hx
    rw [hD.carrier_eq, Shape.image_carrier (hlift τ)] at hx
    obtain ⟨_, _, _, ⟨⟨i, p, v⟩, hS, e⟩, t, rfl⟩ := hx
    cases e
    exact continuousAt_shellField T i (hposΦ τ i p (hpos i p v hS))
  have hO : {x | ∃ i, ∃ p ∈ Ioo r 1 ×ˢ (univ : Set ℂ), ∃ t,
      x = shellMap T i (p.1, t, p.2)} ⊆ Metric.ball 0 1 := by
    rintro x ⟨i, p, hp, t, rfl⟩
    rw [mem_ball_zero_iff, shellMap, norm_smul, BraidShell.norm_chart, mul_one, Real.norm_eq_abs,
      abs_of_pos (hr.trans hp.1.1)]
    exact hp.1.2
  refine A.evaluate_isotopic' D D' (D.isIsotopicRel_of_family D' (fun _ p hp => (hb p hp).trans
    (hb' p hp).symm) hΘ hO (fun _ => ?_) ?_ ?_ (fun _ => shellField T) ?_ ?_ ?_ ?_
    fun _ _ _ _ => rfl) (fun _ => d) (fun _ => v)
  · refine disjoint_left.2 ?_
    rintro x ⟨i, p, hp, t, rfl⟩ ⟨y, hy, e⟩
    have e' := congrArg norm e
    rw [hb y hy, norm_smul, shellMap, norm_smul, BraidShell.norm_chart, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hr, abs_of_pos (hr.trans hp.1.1)] at e'
    have hy1 := mem_closedBall_zero_iff.1 hy
    nlinarith [hp.1.1]
  · rw [hD.carrier_eq, hD'.carrier_eq, Shape.image_carrier (hlift 1), hmap]
  · rw [hD.frames_eq, hD'.frames_eq, Shape.image_frames (hlift 1), hmap]
  · exact fun q hq => ((hcar q.1 q.2 hq.2).comp (f := fun q : ℝ × E4 => q.2)
      continuousAt_snd).continuousWithinAt
  · rw [hD.normal_eq, hD.carrier_eq, Shape.normal_eq_image hpos]
  · rw [hD'.normal_eq, hD'.carrier_eq, Shape.normal_eq_image]
    rw [← hmap]
    rintro _ _ _ ⟨⟨i, p, v⟩, hS, e⟩
    cases e
    exact hposΦ 1 i p (hpos i p v hS)
  · intro τ hτ q hq
    rw [hD.frames_eq] at hq
    obtain ⟨i, p, w, hS, t, a, b, c, e, hdet, rfl⟩ := hq
    have key : ∀ u : ℝ × ℝ × ℂ, fderiv ℝ (Θ τ) (shellMap T i (p.1, t, p.2))
        (fderiv ℝ (shellMap T i) (p.1, t, p.2) u) =
        fderiv ℝ (shellMap T i) ((Φ i τ p).1, t, (Φ i τ p).2)
          ((fderiv ℝ (Φ i τ) p (u.1, u.2.2)).1, u.2.1,
            (fderiv ℝ (Φ i τ) p (u.1, u.2.2)).2) := fun u => by
      have h := Shape.tangentMap_shellVector (hlift τ) hS t u
      rw [tangentMap_euclidean_apply] at h
      exact eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2
    intro hmem
    have hq' : 0 < (Φ i τ p).1 := hposΦ τ i p (hpos i p w hS)
    dsimp only [shellVector] at hmem
    rw [hΘeq τ i p t (hpos i p w hS), shellField_shellMap T i (q := ((Φ i τ p).1, t, _)) hq']
      at hmem
    obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.1 hmem
    erw [key, key, ← map_smul, ← map_smul, ← map_add] at hxy
    have h3 := injective_fderiv_shellMap T i (q := ((Φ i τ p).1, t, (Φ i τ p).2)) hq'.ne' hxy
    have hlin : ∀ s : ℝ, fderiv ℝ (Φ i τ) p (s * w.1, s • w.2) = s • fderiv ℝ (Φ i τ) p w :=
      fun s => by rw [← map_smul]; congr 1
    simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.ext_iff, hlin, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, smul_smul] at h3
    obtain ⟨h1, -, h2⟩ := h3
    rw [← add_smul] at h2
    rw [← mul_assoc, ← mul_assoc, ← add_mul] at h1
    rcases mul_eq_zero.1 h1 with h0 | h0
    · rw [h0, zero_smul] at h2
      exact Complex.I_ne_zero h2.symm
    · have h4 := congrArg Complex.re h2
      simp only [Complex.smul_re, Complex.I_re, smul_eq_mul] at h4
      rcases mul_eq_zero.1 h4 with h5 | h5
      · rw [h5, zero_smul] at h2
        exact Complex.I_ne_zero h2.symm
      · exact hI τ hτ i p w hS h0 h5

end Lasagna

end
