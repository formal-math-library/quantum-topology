/-
Bands which turn about the cores of a germ at prescribed angles.
-/
import Canon.Lemmas.Skein.RelTwist.Tangent

/-!
# Bands at prescribed angles about the cores

In the coordinates of a thickening `N` of a band along its core, the band which leaves the core
at the parameter `s` in the direction of angle `φ s` in the plane of the last two coordinates,
with the speed `exp (ρ s)`, is the image under `N` of the map
`(s, u) ↦ (s, u exp (ρ s) cos (φ s), u exp (ρ s) sin (φ s))` (`Skein.RelTwist.polarLift`,
`Skein.polarBand`).

* `Skein.isTwistedBandGerm_polarBand`: for periodic `ρ` and angles `φ` which increase by a
  multiple of `2π` once around the cores, these bands form a germ of a family of annuli and
  Möbius bands, with the cores (`Skein.polarBand_apply_zero`) and the types
  (`Skein.sameType_polarBand`) of the germ whose bands were thickened.
* `Skein.mfderiv_polarBand`: their differential along the cores, in particular the direction
  in which they leave the cores.
* `Skein.thinCarries_polarBand`: two such families whose angles increase by the same multiples
  of `2π` have thin bands carried one to the other by ambient isotopies.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open BallStandard RelTwist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

namespace RelTwist

/-- The map `(s, u) ↦ (s, u exp (ρ s) cos (φ s), u exp (ρ s) sin (φ s))` of the plane into
`ℝ³`: the band which leaves the first axis at `s` in the direction of angle `φ s` in the plane
of the last two coordinates, with the speed `exp (ρ s)`. -/
def polarLift (ρ φ : ℝ → ℝ) (p : ℝ × ℝ) : E3 :=
  planeIncl (p.1, p.2 * Real.exp (ρ p.1) * Real.cos (φ p.1)) +
    (p.2 * Real.exp (ρ p.1) * Real.sin (φ p.1)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- The coordinates of a point of the band at prescribed angles. -/
theorem polarLift_apply (ρ φ : ℝ → ℝ) (s u : ℝ) :
    polarLift ρ φ (s, u) =
      !₂[s, u * Real.exp (ρ s) * Real.cos (φ s), u * Real.exp (ρ s) * Real.sin (φ s)] := by
  ext j
  fin_cases j <;> simp [polarLift]

/-- On the first axis the band at prescribed angles is the inclusion. -/
theorem polarLift_apply_zero (ρ φ : ℝ → ℝ) (s : ℝ) : polarLift ρ φ (s, 0) = planeIncl (s, 0) := by
  simp [polarLift]

/-- Bands at angles and speeds which depend smoothly on parameters depend smoothly on the
parameters. -/
theorem contDiff_polarLift_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R Φ : X → ℝ} {q : X → ℝ × ℝ} (hR : ContDiff ℝ ∞ R) (hΦ : ContDiff ℝ ∞ Φ)
    (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ fun x => planeIncl ((q x).1, (q x).2 * Real.exp (R x) * Real.cos (Φ x)) +
      ((q x).2 * Real.exp (R x) * Real.sin (Φ x)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  have h1 : ContDiff ℝ ∞ fun x => (q x).2 * Real.exp (R x) :=
    hq.snd.mul (Real.contDiff_exp.comp hR)
  exact (planeIncl.contDiff.comp (hq.fst.prodMk (h1.mul (Real.contDiff_cos.comp hΦ)))).add
    ((h1.mul (Real.contDiff_sin.comp hΦ)).smul contDiff_const)

/-- The band at smooth angles and speeds is smooth. -/
theorem contDiff_polarLift {ρ φ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (polarLift ρ φ) :=
  contDiff_polarLift_comp (hρ.comp contDiff_fst) (hφ.comp contDiff_fst) contDiff_id

/-- The direction in which the band at prescribed angles leaves the first axis. -/
theorem fderiv_polarLift_zero_one {ρ φ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hφ : ContDiff ℝ ∞ φ)
    (s : ℝ) : fderiv ℝ (polarLift ρ φ) (s, 0) (0, 1) =
      !₂[0, Real.exp (ρ s) * Real.cos (φ s), Real.exp (ρ s) * Real.sin (φ s)] := by
  refine _root_.fderiv_apply_zero_one ((contDiff_polarLift hρ hφ).differentiable (by simp) _) ?_
  have e : (fun t : ℝ => polarLift ρ φ (s, t)) = fun t => planeIncl (s, 0) +
      t • (!₂[0, Real.exp (ρ s) * Real.cos (φ s), Real.exp (ρ s) * Real.sin (φ s)] : E3) := by
    funext t
    rw [polarLift_apply]
    ext j
    fin_cases j <;> simp <;> ring
  rw [e]
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const
    (!₂[0, Real.exp (ρ s) * Real.cos (φ s), Real.exp (ρ s) * Real.sin (φ s)] : E3)).const_add
      (planeIncl (s, 0))
  simpa using h

/-- The derivative along the first axis of the band at prescribed angles. -/
theorem fderiv_polarLift {ρ φ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hφ : ContDiff ℝ ∞ φ) (s : ℝ)
    (v : ℝ × ℝ) : fderiv ℝ (polarLift ρ φ) (s, 0) v =
      !₂[v.1, v.2 * Real.exp (ρ s) * Real.cos (φ s), v.2 * Real.exp (ρ s) * Real.sin (φ s)] := by
  have h1 : fderiv ℝ (polarLift ρ φ) (s, 0) (1, 0) = planeIncl (1, 0) := by
    refine _root_.fderiv_apply_one_zero
      ((contDiff_polarLift hρ hφ).differentiable (by simp) _) ?_
    have e1 : (fun t : ℝ => polarLift ρ φ (t, 0)) = fun t => planeIncl (t, 0) :=
      funext (polarLift_apply_zero ρ φ)
    rw [e1]
    have h2 : HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
    exact planeIncl.hasFDerivAt.comp_hasDerivAt s h2
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, h1, fderiv_polarLift_zero_one hρ hφ]
  ext j
  fin_cases j <;> simp <;> ring

/-- **The band at prescribed angles is a germ in the coordinates of a thickening**, as soon as
the speed is periodic and the angle increases by a multiple of `2π` once around the axis. -/
theorem isLiftGerm_polarLift {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {ρ φ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hφ : ContDiff ℝ ∞ φ) (hρper : ∀ s, ρ (s + 2 * Real.pi) = ρ s) {k : ℤ}
    (hφper : ∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi * k) : IsLiftGerm ε (polarLift ρ φ) := by
  refine ⟨contDiff_polarLift hρ hφ, polarLift_apply_zero ρ φ, fun s u => ?_, fun s => ?_⟩
  · have hc : Real.cos (φ s + 2 * Real.pi * k) = Real.cos (φ s) := by
      rw [show φ s + 2 * Real.pi * k = φ s + k * (2 * Real.pi) by ring]
      exact Real.cos_add_int_mul_two_pi _ _
    have hs : Real.sin (φ s + 2 * Real.pi * k) = Real.sin (φ s) := by
      rw [show φ s + 2 * Real.pi * k = φ s + k * (2 * Real.pi) by ring]
      exact Real.sin_add_int_mul_two_pi _ _
    rw [polarLift_apply, polarLift_apply, hρper, hφper, hc, hs]
    ext j
    rcases hε with rfl | rfl <;> fin_cases j <;> simp [turn]
  · rw [fderiv_polarLift_zero_one hρ hφ]
    have h1 : Real.cos (φ s) ≠ 0 ∨ Real.sin (φ s) ≠ 0 := by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      have := Real.cos_sq_add_sin_sq (φ s)
      rw [hcon.1, hcon.2] at this
      norm_num at this
    rcases h1 with h1 | h1
    · left
      simpa using h1
    · right
      simpa using h1

/-- A band is an annulus or a Möbius band according to the sign of its thickening. -/
theorem IsCoreThickening.apply_add {o : Manifold.Orientation I M} {g : ℝ × ℝ → M} {ε : ℝ}
    {N : E3 → M} (h : IsCoreThickening o g ε N) (hε : ε = 1 ∨ ε = -1) (s u : ℝ) :
    g (s + 2 * Real.pi, u) = g (s, ε * u) := by
  have hε2 : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  rw [← h.apply_planeIncl, ← h.apply_planeIncl, ← h.apply_turn (planeIncl (s, ε * u)),
    turn_planeIncl, ← mul_assoc, hε2, one_mul]

end RelTwist

/-- The **bands at the angles `φ i` and the speeds `exp (ρ i)`** about the cores of the bands
with the thickenings `N i`: the `i`-th band leaves its core at the parameter `s` in the direction
of angle `φ i s` in the plane of the last two coordinates of `N i`. -/
def polarBand (N : Fin n → E3 → M) (ρ φ : Fin n → ℝ → ℝ) (i : Fin n) (p : ℝ × ℝ) : M :=
  N i (polarLift (ρ i) (φ i) p)

section

variable {o : Manifold.Orientation I M} {b : Fin n → ℝ × ℝ → M} {ε : Fin n → ℝ}
  {N : Fin n → E3 → M} {ρ φ : Fin n → ℝ → ℝ}

/-- The bands at prescribed angles have the cores of the bands which were thickened. -/
theorem polarBand_apply_zero (hN : ∀ i, IsCoreThickening o (b i) (ε i) (N i)) (i : Fin n)
    (s : ℝ) : polarBand N ρ φ i (s, 0) = b i (s, 0) := by
  rw [polarBand, polarLift_apply_zero, (hN i).apply_planeIncl]

/-- **The bands at prescribed angles form a germ** of a family of annuli and Möbius bands, as
soon as the speeds are periodic and the angles increase by multiples of `2π` once around the
cores. -/
theorem isTwistedBandGerm_polarBand (hb : IsTwistedBandGerm I b)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hN : ∀ i, IsCoreThickening o (b i) (ε i) (N i))
    (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hρper : ∀ i s, ρ i (s + 2 * Real.pi) = ρ i s) {k : Fin n → ℤ}
    (hφper : ∀ i s, φ i (s + 2 * Real.pi) = φ i s + 2 * Real.pi * k i) :
    IsTwistedBandGerm I (polarBand N ρ φ) :=
  IsLiftGerm.isTwistedBandGerm hb hε hN fun i =>
    isLiftGerm_polarLift (hε i) (hρ i) (hφ i) (hρper i) (hφper i)

/-- Once around its core, a band at prescribed angles comes back to itself if the band which
was thickened is an annulus, and to itself with the two sides exchanged if it is a Möbius
band. -/
theorem polarBand_apply_add (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hN : ∀ i, IsCoreThickening o (b i) (ε i) (N i))
    (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hρper : ∀ i s, ρ i (s + 2 * Real.pi) = ρ i s) {k : Fin n → ℤ}
    (hφper : ∀ i s, φ i (s + 2 * Real.pi) = φ i s + 2 * Real.pi * k i) (i : Fin n) (s u : ℝ) :
    polarBand N ρ φ i (s + 2 * Real.pi, u) = polarBand N ρ φ i (s, ε i * u) := by
  rw [polarBand, polarBand,
    (isLiftGerm_polarLift (hε i) (hρ i) (hφ i) (hρper i) (hφper i)).apply_turn,
    (hN i).apply_turn]

/-- The bands at prescribed angles have the types of the bands which were thickened. -/
theorem sameType_polarBand (hb : IsTwistedBandGerm I b) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hN : ∀ i, IsCoreThickening o (b i) (ε i) (N i))
    (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hρper : ∀ i s, ρ i (s + 2 * Real.pi) = ρ i s) {k : Fin n → ℤ}
    (hφper : ∀ i s, φ i (s + 2 * Real.pi) = φ i s + 2 * Real.pi * k i) :
    Diagram.MarkedDiagram.SameType (polarBand N ρ φ) b := by
  have hp := isTwistedBandGerm_polarBand hb hε hN hρ hφ hρper hφper
  have hturn := polarBand_apply_add hε hN hρ hφ hρper hφper
  intro i
  rcases hε i with h1 | h1
  · refine iff_of_true (fun s u => ?_) fun s u => ?_
    · rw [hturn, h1, one_mul]
    · rw [(hN i).apply_add (hε i), h1, one_mul]
  · refine iff_of_false (hp.not_periodic_of_antiperiodic fun s u => ?_)
      (hb.not_periodic_of_antiperiodic fun s u => ?_)
    · rw [hturn, h1, neg_one_mul]
    · rw [(hN i).apply_add (hε i), h1, neg_one_mul]

/-- **The differential of the bands at prescribed angles along the cores.**  At the parameter
`s` the `i`-th band leaves its core in the direction which the differential of the thickening
`N i` assigns to the vector of length `exp (ρ i s)` and angle `φ i s` in the plane of the last
two coordinates. -/
theorem mfderiv_polarBand (hN : ∀ i, IsCoreThickening o (b i) (ε i) (N i))
    (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (i : Fin n) (s : ℝ)
    (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I (polarBand N ρ φ i) (s, 0) v : E) =
      mfderiv (𝓡 3) I (N i) (planeIncl (s, 0))
        (!₂[v.1, v.2 * Real.exp (ρ i s) * Real.cos (φ i s),
          v.2 * Real.exp (ρ i s) * Real.sin (φ i s)] : E3) := by
  have h1 := (hN i).mfderiv_eq_of_lift (G := polarBand N ρ φ i)
    (contDiff_polarLift (hρ i) (hφ i)) (polarLift_apply_zero (ρ i) (φ i)) one_pos
    (fun _ _ _ => rfl) s v
  rwa [fderiv_polarLift (hρ i) (hφ i)] at h1

/-- **Bands at angles with the same numbers of turns.**  Let `N i` be thickenings of the bands
of a germ `b` of a family of annuli and Möbius bands in an oriented Hausdorff three-manifold.
Two families of bands at prescribed angles about the cores of `b` whose angles increase by the
same multiples `2π k i` of `2π` once around the cores have thin bands which are carried one to
the other by ambient isotopies. -/
theorem thinCarries_polarBand [T2Space M] (hE : Module.finrank ℝ E = 3)
    (hb : IsTwistedBandGerm I b) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hN : ∀ i, IsCoreThickening o (b i) (ε i) (N i)) {ρ' φ' : Fin n → ℝ → ℝ}
    (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hρ' : ∀ i, ContDiff ℝ ∞ (ρ' i)) (hφ' : ∀ i, ContDiff ℝ ∞ (φ' i))
    (hρper : ∀ i s, ρ i (s + 2 * Real.pi) = ρ i s)
    (hρper' : ∀ i s, ρ' i (s + 2 * Real.pi) = ρ' i s) {k : Fin n → ℤ}
    (hφper : ∀ i s, φ i (s + 2 * Real.pi) = φ i s + 2 * Real.pi * k i)
    (hφper' : ∀ i s, φ' i (s + 2 * Real.pi) = φ' i s + 2 * Real.pi * k i) :
    ThinCarries I (polarBand N ρ φ) (polarBand N ρ' φ') := by
  -- the speeds and the angles of the family
  obtain ⟨R, hRdef⟩ : ∃ R : Fin n → ℝ → ℝ → ℝ, R = fun i l s => (1 - l) * ρ i s + l * ρ' i s :=
    ⟨_, rfl⟩
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : Fin n → ℝ → ℝ → ℝ, Φ = fun i l s => (1 - l) * φ i s + l * φ' i s :=
    ⟨_, rfl⟩
  have hR : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ => R i x.1 x.2 := fun i => by
    rw [hRdef]
    exact ((contDiff_const.sub contDiff_fst).mul ((hρ i).comp contDiff_snd)).add
      (contDiff_fst.mul ((hρ' i).comp contDiff_snd))
  have hΦ : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ => Φ i x.1 x.2 := fun i => by
    rw [hΦdef]
    exact ((contDiff_const.sub contDiff_fst).mul ((hφ i).comp contDiff_snd)).add
      (contDiff_fst.mul ((hφ' i).comp contDiff_snd))
  have hpair : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => (x.1, x.2.1) :=
    contDiff_fst.prodMk contDiff_snd.fst
  have hΓ : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => polarLift (R i x.1) (Φ i x.1) x.2 :=
    fun i => contDiff_polarLift_comp (q := fun x : ℝ × ℝ × ℝ => x.2) ((hR i).comp hpair)
      ((hΦ i).comp hpair) contDiff_snd
  have hgerm : ∀ i, ∀ l ∈ Icc (0 : ℝ) 1, IsLiftGerm (ε i) (polarLift (R i l) (Φ i l)) :=
    fun i l _ => isLiftGerm_polarLift (hε i)
      ((hR i).comp (contDiff_const.prodMk contDiff_id))
      ((hΦ i).comp (contDiff_const.prodMk contDiff_id))
      (fun s => by rw [hRdef]; simp only; rw [hρper, hρper'])
      (k := k i) (fun s => by rw [hΦdef]; simp only; rw [hφper, hφper']; ring)
  have key := thinCarries_of_isLiftGerm_family hE hb hε hN
    (Γ := fun i x => polarLift (R i x.1) (Φ i x.1) x.2) hΓ hgerm
  have h0 : ∀ i, R i 0 = ρ i ∧ Φ i 0 = φ i := fun i => by
    rw [hRdef, hΦdef]
    exact ⟨funext fun s => by simp, funext fun s => by simp⟩
  have h1 : ∀ i, R i 1 = ρ' i ∧ Φ i 1 = φ' i := fun i => by
    rw [hRdef, hΦdef]
    exact ⟨funext fun s => by simp, funext fun s => by simp⟩
  have e0 : (fun i q => N i (polarLift (R i 0) (Φ i 0) q)) = polarBand N ρ φ := by
    funext i q
    rw [(h0 i).1, (h0 i).2, polarBand]
  have e1 : (fun i q => N i (polarLift (R i 1) (Φ i 1) q)) = polarBand N ρ' φ' := by
    funext i q
    rw [(h1 i).1, (h1 i).2, polarBand]
  rwa [e0, e1] at key

end

end Skein
