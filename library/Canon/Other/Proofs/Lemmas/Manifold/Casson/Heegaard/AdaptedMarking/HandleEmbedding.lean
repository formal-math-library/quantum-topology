import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AdaptedMarking.HandleCorner
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AdaptedMarking.HandleLoops
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AdaptedMarking.HandleSign
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AdaptedMarking.TorusGenerators
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Skein.Curve.CrossingTorus
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcOrbit

/-!
# A punctured torus in the standard surface with fitting generators

The plumbing of the curve across the first hole and of the circle about it, pushed close to the
two curves, is a punctured torus in the standard surface. The standard generators, carried to the
crossing along a path that comes in by the diagonal, fit it: those of the other handles have loops
off the two curves, hence off the torus, and so have the curves across the other holes and smaller
circles about them, which cross once each with the sign of the torus.

## Main results

* `Canon.CassonHeegaard.exists_handleEmbedding`
-/

noncomputable section

open Set Function Filter Topology
open scoped unitInterval Manifold ContDiff
open Path.Homotopic.Quotient (mk)

namespace Canon.CassonHeegaard

open StandardSurface CharacterVariety.HandlebodyDensity HandlebodyProfile RegularFunction
open Skein.Torus (angleMap angleMap_one_eq_iff)
open Skein.Plumbing (Push squareChart)

/-- The angle at which a push leaves a point of the diagonal. -/
def diagonalAngle (P : Push) (s : ℝ) : ℝ :=
  -Skein.Plumbing.angle (P.onTorus 1 (angleMap 1 (-s, -s))).1

/-- A point of the diagonal of the square is on the diagonal of its coordinates. -/
theorem angleMap_diag_eq_squareChart (s : ℝ) (hs : s ∈ Ioo 0 Real.pi) :
    angleMap 1 (-s, -s) =
      squareChart (Real.tan ((Real.pi - s) / 2), Real.tan ((Real.pi - s) / 2)) := by
  rw [Skein.Plumbing.squareChart, Real.arctan_tan (by linarith [hs.2, Real.pi_pos])
    (by linarith [hs.1]), show Real.pi + 2 * ((Real.pi - s) / 2) = 2 * Real.pi - s by ring,
    angleMap_one_eq_iff]
  exact ⟨⟨-1, by push_cast; ring⟩, -1, by push_cast; ring⟩

/-- A point of the diagonal of the coordinates of the square is on the diagonal. -/
theorem squareChart_diag (a : ℝ) :
    squareChart (a, a) =
      angleMap 1 (-(Real.pi - 2 * Real.arctan a), -(Real.pi - 2 * Real.arctan a)) := by
  rw [Skein.Plumbing.squareChart, angleMap_one_eq_iff]
  exact ⟨⟨1, by push_cast; ring⟩, 1, by push_cast; ring⟩

/-- The first angle of a point of the diagonal. -/
theorem angle_diag {s : ℝ} (hs : s ∈ Ico 0 Real.pi) :
    Skein.Plumbing.angle (angleMap 1 (-s, -s)).1 = -s := by
  simpa [angleMap] using Skein.Plumbing.angle_exp (θ := -s)
    (by rw [abs_neg, abs_of_nonneg hs.1]; exact hs.2)

/-- A push moves a point of the diagonal along it, strictly monotonically. -/
theorem onTorus_diag (P : Push) {s : ℝ} (hs : s ∈ Ioo 0 Real.pi) :
    diagonalAngle P s ∈ Ioo 0 Real.pi ∧
      P.onTorus 1 (angleMap 1 (-s, -s)) =
        angleMap 1 (-diagonalAngle P s, -diagonalAngle P s) := by
  set a := Real.tan ((Real.pi - s) / 2)
  have ha : 0 < a := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hs.2]) (by linarith [hs.1])
  set b := P.factor 1 (a, a) * a with hb
  have hb0 : 0 < b := mul_pos (zero_lt_one.trans_le (P.one_le_factor _ _)) ha
  have e : P.onTorus 1 (angleMap 1 (-s, -s)) =
      angleMap 1 (-(Real.pi - 2 * Real.arctan b), -(Real.pi - 2 * Real.arctan b)) := by
    rw [angleMap_diag_eq_squareChart s hs, P.onTorus_squareChart, ← squareChart_diag]
    simp [Push.toFun, hb, a]
  have hr : Real.pi - 2 * Real.arctan b ∈ Ioo 0 Real.pi :=
    ⟨by linarith [Real.arctan_lt_pi_div_two b], by linarith [Real.arctan_pos.2 hb0]⟩
  have ed : diagonalAngle P s = Real.pi - 2 * Real.arctan b := by
    rw [diagonalAngle, e, angle_diag (Ioo_subset_Ico_self hr), neg_neg]
  rw [ed]
  exact ⟨hr, e⟩

/-- An angle of the diagonal, negated, is less than a half turn in size. -/
theorem abs_neg_lt {s : ℝ} (hs : s ∈ Ico 0 Real.pi) : |-s| < Real.pi := by
  rw [abs_neg, abs_of_nonneg hs.1]
  exact hs.2

/-- A push does not move the crossing. -/
theorem diagonalAngle_zero (P : Push) : diagonalAngle P 0 = 0 := by
  have h : angleMap 1 ((-0 : ℝ), (-0 : ℝ)) ∉ range squareChart := fun h =>
    (Skein.Plumbing.mem_range_squareChart.1 h).1 (by simp [angleMap])
  rw [diagonalAngle, P.onTorus_of_notMem h]
  simp [angleMap, Skein.Plumbing.angle_one]

/-- A push moves the diagonal into itself. -/
theorem onTorus_diag_Ico (P : Push) {s : ℝ} (hs : s ∈ Ico 0 Real.pi) :
    diagonalAngle P s ∈ Ico 0 Real.pi ∧
      P.onTorus 1 (angleMap 1 (-s, -s)) =
        angleMap 1 (-diagonalAngle P s, -diagonalAngle P s) := by
  rcases hs.1.eq_or_lt with rfl | h
  · rw [diagonalAngle_zero]
    exact ⟨⟨le_rfl, Real.pi_pos⟩, P.onTorus_of_notMem (fun h =>
      (Skein.Plumbing.mem_range_squareChart.1 h).1 (by simp [angleMap])) 1⟩
  · exact ⟨Ioo_subset_Ico_self (onTorus_diag P ⟨h, hs.2⟩).1, (onTorus_diag P ⟨h, hs.2⟩).2⟩

/-- The angle moves continuously. -/
theorem continuousOn_diagonalAngle (P : Push) :
    ContinuousOn (diagonalAngle P) (Ico 0 Real.pi) := by
  intro s hs
  obtain ⟨hd, he⟩ := onTorus_diag_Ico P hs
  have hne := angleMap_ne_puncture (b := -s) (abs_neg_lt hs)
  have h1 : ContinuousAt (fun r : ℝ => P.onTorus 1 (angleMap 1 (-r, -r))) s :=
    ContinuousAt.comp (g := P.onTorus 1) (f := fun r : ℝ => angleMap 1 (-r, -r))
      (P.contMDiffAt_onTorus_time 1 hne).continuousAt
      ((Skein.Torus.contMDiff_angleMap 1).continuous.comp (by fun_prop)).continuousAt
  have h2 : ContinuousAt Skein.Plumbing.angle (P.onTorus 1 (angleMap 1 (-s, -s))).1 := by
    refine ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg ?_)
      continuous_subtype_val.continuousAt
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun e => ?_, Circle.coe_ne_zero _⟩
    have := angle_diag hd
    rw [← he] at this
    rw [Skein.Plumbing.angle, e] at this
    linarith [hd.1, Real.pi_pos]
  exact (ContinuousAt.comp (g := Skein.Plumbing.angle)
    (f := fun r : ℝ => (P.onTorus 1 (angleMap 1 (-r, -r))).1) h2 h1.fst).neg.continuousWithinAt

/-- The angle moves monotonically. -/
theorem diagonalAngle_lt (P : Push) {r s : ℝ} (hr : r ∈ Ioo 0 Real.pi) (hs : s ∈ Ioo 0 Real.pi)
    (h : r < s) : diagonalAngle P r < diagonalAngle P s := by
  obtain ⟨hr', er⟩ := onTorus_diag P hr
  obtain ⟨hs', es⟩ := onTorus_diag P hs
  rw [angleMap_diag_eq_squareChart r hr, P.onTorus_squareChart,
    angleMap_diag_eq_squareChart _ hr'] at er
  rw [angleMap_diag_eq_squareChart s hs, P.onTorus_squareChart,
    angleMap_diag_eq_squareChart _ hs'] at es
  have ht : ∀ {x y : ℝ}, x ∈ Ioo 0 Real.pi → y ∈ Ioo 0 Real.pi →
      (Real.tan ((Real.pi - y) / 2) < Real.tan ((Real.pi - x) / 2) ↔ x < y) := fun {x y} hx hy => by
    rw [Real.strictMonoOn_tan.lt_iff_lt ⟨by linarith [hy.2, Real.pi_pos], by linarith [hy.1]⟩
      ⟨by linarith [hx.2, Real.pi_pos], by linarith [hx.1]⟩]
    constructor <;> intro <;> linarith
  rw [← ht hr' hs']
  have hab := (ht hr hs).2 h
  set a := Real.tan ((Real.pi - r) / 2)
  set b := Real.tan ((Real.pi - s) / 2)
  have hb : 0 < b := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hs.2]) (by linarith [hs.1])
  have hq : Skein.Plumbing.radiusSq (P.toFun 1 (b, b)) <
      Skein.Plumbing.radiusSq (P.toFun 1 (a, a)) := by
    rw [P.radiusSq_toFun 1 (fun e => hb.ne' (congrArg Prod.fst e)),
      P.radiusSq_toFun 1 (fun e => (hb.trans hab).ne' (congrArg Prod.fst e))]
    exact P.strictMono_add_added 1 (by simp only [Skein.Plumbing.radiusSq]; nlinarith)
  rw [Skein.Plumbing.squareChart_injective er, Skein.Plumbing.squareChart_injective es] at hq
  simp only [Skein.Plumbing.radiusSq] at hq
  have h1 : 0 < Real.tan ((Real.pi - diagonalAngle P r) / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hr'.2]) (by linarith [hr'.1])
  nlinarith

/-- A point that a push moves to the diagonal is on it. -/
theorem exists_of_onTorus_eq_diag (P : Push) {z : Torus} (hz : z ≠ Skein.Torus.puncture) {s : ℝ}
    (hs : s ∈ Ioo 0 Real.pi) (h : P.onTorus 1 z = angleMap 1 (-s, -s)) :
    ∃ r ∈ Ioo 0 Real.pi, z = angleMap 1 (-r, -r) ∧ diagonalAngle P r = s := by
  by_cases hm : z ∈ range squareChart
  · obtain ⟨w, rfl⟩ := hm
    rw [P.onTorus_squareChart, angleMap_diag_eq_squareChart s hs] at h
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (Skein.Plumbing.squareChart_injective h)
    simp only [Push.toFun, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
    have hk : 0 < P.factor 1 w := zero_lt_one.trans_le (P.one_le_factor _ _)
    have ha : 0 < Real.tan ((Real.pi - s) / 2) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hs.2]) (by linarith [hs.1])
    have he : w.2 = w.1 := mul_left_cancel₀ hk.ne' (e2.trans e1.symm)
    have hw : 0 < w.1 := pos_of_mul_pos_right (e1 ▸ ha) hk.le
    refine ⟨Real.pi - 2 * Real.arctan w.1, ?_, ?_, ?_⟩
    · exact ⟨by linarith [Real.arctan_lt_pi_div_two w.1], by linarith [Real.arctan_pos.2 hw]⟩
    · rw [← squareChart_diag]
      exact congrArg squareChart (Prod.ext rfl he)
    · rw [diagonalAngle, ← squareChart_diag, P.onTorus_squareChart]
      have : w = (w.1, w.1) := Prod.ext rfl he
      rw [← this, show P.toFun 1 w = (Real.tan ((Real.pi - s) / 2), Real.tan ((Real.pi - s) / 2))
        from Prod.ext e1 e2, ← angleMap_diag_eq_squareChart s hs,
        angle_diag (Ioo_subset_Ico_self hs), neg_neg]
  · rw [P.onTorus_of_notMem hm] at h
    exact absurd ⟨_, (h.trans (angleMap_diag_eq_squareChart s hs)).symm⟩ hm

/-- The standard surface of positive genus has a punctured torus with fitting generators. -/
theorem exists_handleEmbedding {g : ℕ} (hg : 0 < g) :
    ∃ ι : Circle × Circle → Surface g,
      IsOpenEmbedding (fun z : ({1}ᶜ : Set (Circle × Circle)) => ι z) ∧
        HasTorusGenerators g ι := by
  obtain ⟨γ, η, -, h0, ht, h1, ⟨u, t, hγ, hη⟩, c, la, lb, hla, hlb, hc, hca, hcb⟩ :=
    exists_handleCurves hg
  obtain ⟨Φ, hΦ, hΦi, hΦo, hΦ₁, hΦ₂⟩ :=
    Skein.Torus.exists_embedding_of_transverse (StandardCollar.orientation g) h0 ht h1
  -- the meridian goes to the circle backwards
  obtain ⟨ι₀, hsm, hinj, hbij, hι₁, hι₂⟩ : ∃ ι₀ : Skein.Torus.punctured → Surface g,
      ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ ι₀ ∧ Injective ι₀ ∧
      (∀ p, Bijective (differential ((𝓡 1).prod (𝓡 1)) (𝓡 2) ι₀ p)) ∧
      (∀ r, ι₀ (Skein.Torus.x₁ r) = γ r) ∧ ∀ r, ι₀ (Skein.Torus.x₂ r) = η (-r) := by
    rcases hΦ₂ with h | h
    · refine ⟨Φ ∘ Skein.Torus.mirror, hΦ.comp Skein.Torus.contMDiff_mirror,
        hΦi.comp Skein.Torus.mirror_injective, fun p => ?_, fun r => ?_, fun r => ?_⟩
      · rw [differential_comp (hΦ.mdifferentiableAt (by simp))
          (Skein.Torus.contMDiff_mirror.mdifferentiableAt (by simp))]
        exact (hΦo _).bijective.comp (Skein.Torus.preservesOrientationAt_mirror p).bijective
      · rw [comp_apply, ← hΦ₁ r]
        exact congrArg Φ (Subtype.ext (by simp [Skein.Torus.mirror, Skein.Torus.coe_x₁, angleMap]))
      · rw [comp_apply, ← h (-r)]
        exact congrArg Φ (Subtype.ext (by
          simp [Skein.Torus.mirror, Skein.Torus.coe_x₂, angleMap, ← Circle.exp_neg]))
    · exact ⟨Φ, hΦ, hΦi, fun p => (hΦo p).bijective, hΦ₁, h⟩
  classical
  let f : Torus → Surface g := fun z =>
    if h : z ≠ Skein.Torus.puncture then ι₀ ⟨z, h⟩ else base g
  have hfι : ∀ p : Skein.Torus.punctured, f (p : Torus) = ι₀ p := fun p => dif_pos p.2
  have hf : ContinuousOn f {Skein.Torus.puncture}ᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hsm.continuous.congr fun p => (hfι p).symm
  have hfinj : InjOn f {Skein.Torus.puncture}ᶜ := fun x hx y hy e =>
    congrArg Subtype.val (hinj (((hfι ⟨x, hx⟩).symm.trans e).trans (hfι ⟨y, hy⟩)))
  have hf₁ : ∀ r : ℝ, f (angleMap 1 (2 * Real.pi * r, 0)) = γ r := fun r => by
    rw [← Skein.Torus.coe_x₁, hfι, hι₁]
  have hf₂ : ∀ r : ℝ, f (angleMap 1 (0, 2 * Real.pi * r)) = η (-r) := fun r => by
    rw [← Skein.Torus.coe_x₂, hfι, hι₂]
  obtain ⟨δ, hδ, hquarter, u₁, hu₁⟩ := exists_corner hg hγ hη h0 hf hfinj hf₁ hf₂
  choose L hL hLe using fun p : {l : Fin g // (l : ℕ) ≠ 0} × Fin 2 =>
    exists_loop_offFirstHandle p.1.1 p.1.2 p.2
  choose cK pK qK hcK hpK hqK hpA hqx hipK hiqK hmeetK hevK using
    fun i : {l : Fin g // (l : ℕ) ≠ 0} =>
      exists_crossingLoops i.1.2 (r := 5 / 4) ⟨le_rfl, by norm_num⟩
  set K : Set (Surface g) := range u₁ ∪ ((⋃ p, range (L p)) ∪ ⋃ i, range (pK i) ∪ range (qK i))
  have hKc : IsClosed K :=
    ((isCompact_range u₁.continuous).union
      ((isCompact_iUnion fun p => isCompact_range (L p).continuous).union
        (isCompact_iUnion fun i => (isCompact_range (pK i).continuous).union
          (isCompact_range (qK i).continuous)))).isClosed
  have hKcur : ∀ r, γ r ∉ K ∧ η r ∉ K := fun r => by
    have hfar : ∀ i (q : Surface g), q ∈ range (pK i) ∪ range (qK i) → 19 / 4 ≤ incl q 0 := by
      intro i q hq
      have hi : (1 : ℝ) ≤ ((i.1 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 i.2
      rcases hq with hq | ⟨s, rfl⟩
      · rw [(arcCurve_coord i.1.2 (hpA i hq)).1, holeAbscissa]
        linarith
      · have := (abs_le.1 (hqx i s)).1
        rw [holeAbscissa] at this
        linarith
    refine ⟨?_, ?_⟩ <;> rintro (⟨s, hs⟩ | hm | hm)
    · exact (hu₁ s).2 (Or.inl (hs.symm ▸ ⟨r, rfl⟩))
    · obtain ⟨p, s, hs⟩ := mem_iUnion.1 hm
      have hc' := arcCurve_coord (s := true) hg (p := γ r) ⟨_, (hγ r).symm⟩
      obtain ⟨-, h | h⟩ := hs ▸ hL p s
      · have := hc'.2
        simp [StandardSurface.sign] at this
        linarith
      · rw [hc'.1, sub_self, abs_zero] at h
        linarith
    · obtain ⟨i, hm⟩ := mem_iUnion.1 hm
      have := hfar i _ hm
      rw [(arcCurve_coord (s := true) hg (p := γ r) ⟨_, (hγ r).symm⟩).1, holeAbscissa_zero] at this
      linarith
    · exact (hu₁ s).2 (Or.inr (hs.symm ▸ ⟨r, rfl⟩))
    · obtain ⟨p, s, hs⟩ := mem_iUnion.1 hm
      obtain ⟨h | h, -⟩ := hs ▸ hL p s
      · rw [hη] at h
        simp [incl_rangeCurve, rangePoint] at h
        linarith [profile_rangePlane_pos (g := g) zero_lt_one hg (r + u), Real.sqrt_eq_zero'.1 h]
      · rw [hη, holeAbscissa_zero] at h
        simp [incl_rangeCurve, rangePoint, rangePlane, middleRadius_zero_one.1,
          middleRadius_zero_one.2] at h
        linarith [Real.neg_one_le_cos (2 * Real.pi * (r + u))]
    · obtain ⟨i, hm⟩ := mem_iUnion.1 hm
      have := hfar i _ hm
      rw [hη] at this
      simp [incl_rangeCurve, rangePoint, rangePlane, middleRadius_zero_one.1,
        middleRadius_zero_one.2] at this
      linarith [Real.neg_one_le_cos (2 * Real.pi * (r + u))]
  obtain ⟨P, hP⟩ := Skein.Plumbing.exists_push_into (hKc.isOpen_compl.preimage hsm.continuous)
    (fun p hp => by
      have hex : ∀ w : Circle, ∃ r : ℝ, Circle.exp (2 * Real.pi * r) = w := fun w =>
        ⟨Complex.arg w / (2 * Real.pi),
          by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
      rcases hp with h | h
      · obtain ⟨r, hr⟩ := hex (p : Torus).2
        have e : p = Skein.Torus.x₂ r := Subtype.ext (by
          rw [Skein.Torus.coe_x₂]; exact Prod.ext (by simp [angleMap, h]) (by simp [angleMap, hr]))
        show ι₀ p ∉ K
        rw [e, hι₂]
        exact (hKcur _).2
      · obtain ⟨r, hr⟩ := hex (p : Torus).1
        have e : p = Skein.Torus.x₁ r := Subtype.ext (by
          rw [Skein.Torus.coe_x₁]; exact Prod.ext (by simp [angleMap, hr]) (by simp [angleMap, h]))
        show ι₀ p ∉ K
        rw [e, hι₁]
        exact (hKcur _).1)
  have hπ2 : Circle.exp Real.pi * Circle.exp Real.pi = 1 := by
    rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  set ι : Circle × Circle → Surface g := fun z => f (P.onTorus 1 (z * torusBase))
  have hshift : ∀ z : Circle × Circle, z ≠ 1 ↔ z * torusBase ≠ Skein.Torus.puncture := fun z => by
    rw [not_iff_not]
    exact ⟨fun e => by rw [e, one_mul]; rfl,
      fun e => mul_right_cancel (e.trans (one_mul torusBase).symm)⟩
  have hιK : ∀ z : Circle × Circle, z ≠ 1 → ι z ∉ K := fun z hz => by
    show f (P.onTorus 1 (z * torusBase)) ∉ K
    exact (hfι (P.onPunctured 1 ⟨_, (hshift z).1 hz⟩)).symm ▸ hP _
  have hιK' : ∀ q ∈ K, ∀ z : Circle × Circle, (z, (0 : ℝ)) ∈ farTorus → ι z ≠ q :=
    fun q hq z hz e => hιK z (fun e1 => one_notMem_farTorus (e1 ▸ hz)) (e ▸ hq)
  have hopen : IsOpenEmbedding fun z : ({1}ᶜ : Set (Circle × Circle)) => ι z := by
    set Ψ := ι₀ ∘ P.onPunctured 1
    have hΨ : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ Ψ := hsm.comp (P.contMDiff_onPunctured_time 1)
    have hΨb : ∀ p, Bijective (differential ((𝓡 1).prod (𝓡 1)) (𝓡 2) Ψ p) := fun p => by
      rw [differential_comp (hsm.mdifferentiableAt (by simp))
        ((P.contMDiff_onPunctured_time 1).mdifferentiableAt (by simp))]
      exact (hbij _).comp (P.isOrientationPreserving_onPunctured 1 p).bijective
    have : Nonempty Skein.Torus.punctured := ⟨Skein.Torus.x₁ 0⟩
    have hΨo : IsOpenEmbedding Ψ := .of_continuous_injective_isOpenMap hΨ.continuous
      (hinj.comp (P.onPunctured_injective 1)) (isOpenMap_iff_nhds_le.2 fun p =>
        ((map_nhds_and_contMDiffAt_invFunOn isOpen_univ hΨ.contMDiffOn
          (hinj.comp (P.onPunctured_injective 1)).injOn (mem_univ p) (hΨb p)).1).ge)
    let shift : ({1}ᶜ : Set (Circle × Circle)) ≃ₜ Skein.Torus.punctured :=
      (Homeomorph.mulRight torusBase).subtype fun z => hshift z
    convert hΨo.comp shift.isOpenEmbedding using 1
    funext z
    exact hfι (P.onPunctured 1 (shift z))
  refine ⟨ι, hopen, ?_⟩
  -- on the two circles and along the diagonal
  have haxes : ∀ a b : ℝ, Circle.exp a = 1 ∨ Circle.exp b = 1 →
      P.onTorus 1 (angleMap 1 (a, b)) = angleMap 1 (a, b) := fun a b h =>
    P.onTorus_of_notMem (fun hm => (Skein.Plumbing.mem_range_squareChart.1 hm).elim fun h1 h2 =>
      h.elim (fun e => h1 (by simpa [angleMap] using e))
        fun e => h2 (by simpa [angleMap] using e)) 1
  have hbase : ι torusBase = γ 0 := by
    rw [← hf₁ 0]
    show f _ = f _
    rw [show torusBase * torusBase = angleMap 1 ((2 * Real.pi * 0 : ℝ), (0 : ℝ)) by
      simp [torusBase, angleMap, hπ2]]
    rw [haxes _ _ (Or.inr Circle.exp_zero)]
  have hιa : ∀ r : ℝ,
      ι (Circle.exp (Real.pi + 2 * Real.pi * r), Circle.exp Real.pi) = γ r := fun r => by
    show f _ = _
    rw [show ((Circle.exp (Real.pi + 2 * Real.pi * r), Circle.exp Real.pi) : Circle × Circle) *
        torusBase = angleMap 1 (2 * Real.pi * r, 0) by
      simp [angleMap, torusBase, Circle.exp_add, hπ2, mul_right_comm (Circle.exp Real.pi)],
      haxes _ _ (Or.inr Circle.exp_zero), hf₁]
  have hιb : ∀ r : ℝ,
      ι (Circle.exp Real.pi, Circle.exp (Real.pi + 2 * Real.pi * r)) = η (-r) := fun r => by
    show f _ = _
    rw [show ((Circle.exp Real.pi, Circle.exp (Real.pi + 2 * Real.pi * r)) : Circle × Circle) *
        torusBase = angleMap 1 (0, 2 * Real.pi * r) by
      simp [angleMap, torusBase, Circle.exp_add, hπ2, mul_right_comm (Circle.exp Real.pi)],
      haxes _ _ (Or.inl Circle.exp_zero), hf₂]
  have hdiag : ∀ s, diagonalAngle P s < δ ∨ s ∉ Ico 0 Real.pi := fun s => by
    refine or_iff_not_imp_right.2 fun hs => lt_of_not_ge fun hge => ?_
    rw [not_not] at hs
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc hs.1 ((continuousOn_diagonalAngle P).mono
      fun x hx => ⟨hx.1, hx.2.trans_lt hs.2⟩) ⟨(diagonalAngle_zero P).le.trans hδ.1.le, hge⟩
    have hr' : r ∈ Ico 0 Real.pi := ⟨hr.1, hr.2.trans_lt hs.2⟩
    set z : Circle × Circle := angleMap 1 (-r, -r) * torusBase
    have hz : z * torusBase = angleMap 1 (-r, -r) := by
      rw [show z * torusBase = angleMap 1 (-r, -r) * (torusBase * torusBase) from mul_assoc _ _ _,
        show torusBase * torusBase = 1 from Prod.ext hπ2 hπ2, mul_one]
    have hz1 : z ≠ 1 := (hshift z).2 (hz ▸ angleMap_ne_puncture (abs_neg_lt hr'))
    refine hιK z hz1 (Or.inl ⟨0, u₁.source.trans ?_⟩)
    show _ = f _
    rw [hz, (onTorus_diag_Ico P hr').2, e]
  have hπ := Real.pi_gt_three
  have harc : ∀ r : I, (r : ℝ) * (Real.pi - 1) ∈ Ico 0 Real.pi := fun r =>
    ⟨by nlinarith [r.2.1], by nlinarith [r.2.2]⟩
  have hιarc : ∀ r : I, ι (diagonalArc r).1 =
      f (angleMap 1 (-diagonalAngle P ((r : ℝ) * (Real.pi - 1)),
        -diagonalAngle P ((r : ℝ) * (Real.pi - 1)))) := fun r => by
    show f _ = f _
    rw [show (diagonalArc r).1 * torusBase = angleMap 1 (-((r : ℝ) * (Real.pi - 1)),
        -((r : ℝ) * (Real.pi - 1))) by
      have e : Circle.exp (Real.pi + r * (1 - Real.pi)) * Circle.exp Real.pi =
          Circle.exp (-((r : ℝ) * (Real.pi - 1))) := by
        rw [← Circle.exp_add]
        exact exp_eq_of_sub_eq 1 (by push_cast; ring)
      exact Prod.ext (e.trans (by simp [angleMap])) (e.trans (by simp [angleMap])),
      (onTorus_diag_Ico P (harc r)).2]
  set x := ι (diagonalArc 1).1 with hx
  let w : Path (ι torusBase) x :=
    { toFun := fun r => ι (diagonalArc r).1
      continuous_toFun := by
        simp only [hιarc]
        refine hf.comp_continuous ?_ fun r => ?_
        · exact (Skein.Torus.contMDiff_angleMap 1).continuous.comp
            (((continuousOn_diagonalAngle P).comp_continuous (by fun_prop) harc).neg.prodMk
              ((continuousOn_diagonalAngle P).comp_continuous (by fun_prop) harc).neg)
        · rw [mem_compl_singleton_iff, ← (onTorus_diag_Ico P (harc r)).2]
          exact P.onTorus_ne_puncture 1 (angleMap_ne_puncture (abs_neg_lt (harc r)))
      source' := congrArg ι (by simp [diagonalArc, torusBase])
      target' := rfl }
  set s₁ := diagonalAngle P (Real.pi - 1)
  have hs₁ : s₁ ∈ Ioo 0 Real.pi ∧ s₁ < δ :=
    ⟨(onTorus_diag P ⟨by linarith, by linarith⟩).1,
      (hdiag _).resolve_right (not_not.2 ⟨by linarith, by linarith⟩)⟩
  have hseg : ∀ r : I, (1 - (r : ℝ)) * s₁ + r * δ ∈ Icc s₁ δ := fun r =>
    ⟨by nlinarith [r.2.1, hs₁.2], by nlinarith [r.2.2, hs₁.2]⟩
  let v : Path x (f (angleMap 1 (-δ, -δ))) :=
    { toFun := fun r => f (angleMap 1 (-((1 - (r : ℝ)) * s₁ + r * δ),
        -((1 - (r : ℝ)) * s₁ + r * δ)))
      continuous_toFun := by
        refine hf.comp_continuous ((Skein.Torus.contMDiff_angleMap 1).continuous.comp
          (by fun_prop)) fun r => angleMap_ne_puncture (abs_neg_lt
            ⟨hs₁.1.1.le.trans (hseg r).1, (hseg r).2.trans_lt hδ.2⟩)
      source' := by rw [hx, hιarc]; simp [s₁]
      target' := by simp }
  have hv : ∀ r, v r ∉ ι '' {z | (z, (0 : ℝ)) ∈ farTorus} := by
    rintro r ⟨z, hz, e⟩
    have hz1 : z ≠ 1 := fun e1 => one_notMem_farTorus (e1 ▸ hz)
    set s := (1 - (r : ℝ)) * s₁ + r * δ
    have hs : s ∈ Ioo 0 Real.pi :=
      ⟨hs₁.1.1.trans_le (hseg r).1, (hseg r).2.trans_lt hδ.2⟩
    have e' : P.onTorus 1 (z * torusBase) = angleMap 1 (-s, -s) := by
      exact hfinj (P.onTorus_ne_puncture 1 ((hshift z).1 hz1))
        (angleMap_ne_puncture (abs_neg_lt (Ioo_subset_Ico_self hs))) e
    obtain ⟨s', hs', hzs, hd⟩ := exists_of_onTorus_eq_diag P ((hshift z).1 hz1) hs e'
    have hlt : s' < Real.pi - 1 := by
      by_contra hge
      refine hz.2 (Real.pi - s', Real.pi - s') ?_ ?_
      · simp only
        nlinarith [hs'.2, not_lt.1 hge]
      · have : z = angleMap 1 (-s', -s') * torusBase := by
          rw [← hzs, mul_assoc, show torusBase * torusBase = 1 from Prod.ext hπ2 hπ2, mul_one]
        rw [this]
        have e : Circle.exp (Real.pi - s') = Circle.exp (-s') * Circle.exp Real.pi := by
          rw [← Circle.exp_add]; congr 1; ring
        simp [angleMap, torusBase, e]
    have := diagonalAngle_lt P hs' ⟨by linarith, by linarith⟩ hlt
    rw [hd] at this
    exact absurd this (not_lt.2 (hseg r).1)
  set cb : Path (base g) (ι torusBase) := c.cast rfl hbase
  let T : FundamentalGroup (Surface g) (base g) ≃* FundamentalGroup (Surface g) (ι torusBase) :=
    FundamentalGroup.fundamentalGroupMulEquivOfPath cb
  have hT : ∀ l : Path (base g) (base g), T (FundamentalGroup.fromPath (mk l)) =
      FundamentalGroup.fromPath (mk (cb.symm.trans (l.trans cb))) := fun l => rfl
  refine ⟨fun i => T ((loops g).standard g (i, 0)), fun i => T ((loops g).standard g (i, 1)),
    (isStandardSurfaceGenerators_loops g).map (f := T.toMonoidHom) T.bijective,
    fun i hi => ?_, fun i hi j => ?_, fun i hi => ?_⟩
  · obtain rfl : i = ⟨0, hg⟩ := Fin.ext hi
    have hcancel : ∀ l : Path (γ 0) (γ 0),
        T (FundamentalGroup.fromPath (mk ((c.trans l).trans c.symm))) =
          FundamentalGroup.fromPath (mk (l.cast hbase hbase)) := fun l => by
      rw [hT]
      have key : ∀ {y : Surface g} (h : y = γ 0) (c' : Path (base g) y),
          c' = c.cast rfl h → mk (c'.symm.trans (((c.trans l).trans c.symm).trans c')) =
            mk (l.cast h h) := by
        rintro y rfl c' rfl
        simp only [Path.cast_rfl_rfl, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
          Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
        rw [← Path.Homotopic.Quotient.trans_assoc (mk c).symm]
        simp
      exact congrArg FundamentalGroup.fromPath (key hbase cb rfl)
    have e0 : (loops g).standard g (⟨0, hg⟩, 0) = (loops g).s 0 := by
      simp only [Tuple.standard, Fin.isValue, if_true, prefixProd_zero, one_mul, inv_one, mul_one]
    have e1 : (loops g).standard g (⟨0, hg⟩, 1) = (loops g).x 0 := by
      simp only [Tuple.standard, Fin.isValue, one_ne_zero, if_false, prefixProd_zero, one_mul,
        inv_one, mul_one]
    refine ⟨la.cast hbase hbase, (lb.cast hbase hbase).symm, ?_, ?_, fun r => ?_, fun r => ?_⟩
    · show _ = T _
      rw [← hcancel, hca, e0]
    · show _ = T _
      rw [e1, ← inv_inv ((loops g).x 0), ← hcb, map_inv, hcancel, FundamentalGroup.inv_def]
      rfl
    · show la r = _
      rw [hla, hιa]
    · show lb (σ r) = _
      rw [hlb, hιb, unitInterval.coe_symm_eq]
      show η.toFun (1 - r) = η.toFun (-r)
      rw [show (1 : ℝ) - r = -r + 1 by ring, η.periodic]
  · set p : {l : Fin g // (l : ℕ) ≠ 0} × Fin 2 := (⟨i, hi⟩, j)
    have hnot : ∀ q ∈ K, q ∉ ι '' {z | (z, (0 : ℝ)) ∈ farTorus} :=
      fun q hq ⟨z, hz, e⟩ => hιK' q hq z hz e
    set vu : Path x (base g) := v.trans u₁ with hvu
    have hvu' : ∀ r, vu r ∉ ι '' {z | (z, (0 : ℝ)) ∈ farTorus} := fun r => by
      simp only [vu, Path.trans_apply]
      split_ifs
      · exact hv _
      · exact hnot _ (Or.inl ⟨_, rfl⟩)
    refine ⟨x, w, (vu.trans (L p)).trans vu.symm, fun r => rfl, fun r => ?_, ?_⟩
    · simp only [Path.trans_apply, Path.symm_apply]
      split_ifs
      · exact hvu' _
      · exact hnot _ (Or.inr (Or.inl (mem_iUnion.2 ⟨p, _, rfl⟩)))
      · exact hvu' _
    · have hquart : mk cb.symm = mk (w.trans vu) := by
        refine Path.Homotopic.Quotient.eq.2 (path_homotopic (q := (true, true)) ?_ ?_)
        · rintro _ ⟨r, rfl⟩
          exact hc ⟨σ r, rfl⟩
        · simp only [vu, Path.trans_range, union_subset_iff]
          refine ⟨?_, ?_, fun y ⟨r, hr⟩ => hr ▸ (hu₁ r).1⟩ <;> rintro _ ⟨r, rfl⟩
          · show ι (diagonalArc r).1 ∈ _
            rw [hιarc]
            exact hquarter _ ⟨(onTorus_diag_Ico P (harc r)).1.1,
              ((hdiag _).resolve_right (not_not.2 (harc r))).le⟩
          · exact hquarter _ ⟨hs₁.1.1.le.trans (hseg r).1, (hseg r).2⟩
      rw [show (![T ((loops g).standard g (i, 0)), T ((loops g).standard g (i, 1))] j) =
          T ((loops g).standard g (i, j)) by fin_cases j <;> rfl, ← hLe p, hT]
      refine congrArg FundamentalGroup.fromPath ?_
      have hrev : (mk (w.trans vu)).symm = mk cb := by
        rw [← hquart, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        StandardSurface.symm_trans] at hquart hrev ⊢
      rw [hquart, ← hrev]
      simp only [Path.Homotopic.Quotient.trans_assoc]
  · set i' : {l : Fin g // (l : ℕ) ≠ 0} := ⟨i, hi⟩
    set X := prefixProd (loops g).x (i : ℕ)
    obtain ⟨lQ, hlQ⟩ := Path.Homotopic.Quotient.mk_surjective
      (FundamentalGroup.toPath X⁻¹)
    replace hlQ : FundamentalGroup.fromPath (mk lQ) = X⁻¹ := congrArg FundamentalGroup.fromPath hlQ
    have hclass : ∀ l : Path (crossingChart g i (5 / 4) 0) (crossingChart g i (5 / 4) 0),
        FundamentalGroup.fromPath (mk ((((cb.symm.trans lQ).trans (cK i')).trans l).trans
          ((cb.symm.trans lQ).trans (cK i')).symm)) =
          T (X * FundamentalGroup.fromPath (mk (((cK i').trans l).trans (cK i').symm)) * X⁻¹) := by
      intro l
      rw [← hlQ, show X = (FundamentalGroup.fromPath (mk lQ))⁻¹ by rw [hlQ, inv_inv]]
      simp only [FundamentalGroup.mul_def, FundamentalGroup.inv_def, FundamentalGroup.fromPath,
        ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm]
      refine Eq.trans ?_ (hT _).symm
      simp only [FundamentalGroup.fromPath, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, StandardSurface.symm_trans,
        Path.Homotopic.Quotient.trans_assoc]
      simp only [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
    refine ⟨_, pK i', qK i', (cb.symm.trans lQ).trans (cK i'), crossingChart g i (5 / 4),
      ?_, ?_, fun r => ⟨?_, ?_⟩, hipK i', hiqK i', hmeetK i',
      isOpenEmbedding_crossingChart i.2 ⟨le_rfl, by norm_num⟩, rfl, hevK i', fun o => ?_⟩
    · rw [hclass, hpK i']
      simp only [Tuple.standard, Fin.isValue, if_true]
      rfl
    · rw [hclass, hqK i']
      simp only [Tuple.standard, Fin.isValue, one_ne_zero, if_false]
      rfl
    · rintro ⟨z, hz, e⟩
      exact hιK' _ (Or.inr (Or.inr (mem_iUnion.2 ⟨i', Or.inl ⟨r, rfl⟩⟩))) z hz e
    · rintro ⟨z, hz, e⟩
      exact hιK' _ (Or.inr (Or.inr (mem_iUnion.2 ⟨i', Or.inr ⟨r, rfl⟩⟩))) z hz e
    · refine isPositiveAt_torusChart_iff hg hopen (t := t) (u := u) ?_
        (fun r => (hιa r).trans (hγ r)) (fun r => (hιb r).trans (hη (-r))) o i.2
      simpa [hγ, hη] using h0

end Canon.CassonHeegaard

end
