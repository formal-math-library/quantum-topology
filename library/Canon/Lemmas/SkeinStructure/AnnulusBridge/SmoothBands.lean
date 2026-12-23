/-
Bands of the oriented smoothing which follow the bands of a crossing.
-/
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Upright
import Canon.Lemmas.SkeinStructure.AnnulusBridge.PiecePhase
import Canon.Lemmas.Skein.SmoothingTransfer

/-!
# The oriented smoothing of an upright crossing

The bands of a smoothing are, near each point of their centre lines, old bands or planar bands
inside the cube.  Each component can be run and faced in one way so that it follows the old bands
and shows the oriented smoothing upright.

## Main results

* `SkeinStructure.BandBridge.IsCubeCrossing.exists_smoothing`: these bands.
-/

noncomputable section

namespace SkeinStructure.BandBridge

open Set Function Homfly Homfly.Writhe Skein Filter Topology
open Skein.KauffmanSphere (zeroArcs crossBox)
open Knot.BallCurve (vec)
open Knot (cross)
open scoped ContDiff Manifold

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {F : Set ℂ} {J φ : R3 → R3}

/-- Disjoint open sets covering the line: one of them is the line. -/
theorem exists_forall_mem {ι : Type*} {Q : ι → Set ℝ}
    (ho : ∀ a, IsOpen (Q a)) (hc : ∀ s, ∃ a, s ∈ Q a)
    (hd : ∀ a a' s, s ∈ Q a → s ∈ Q a' → a = a') : ∃ a, ∀ s, s ∈ Q a := by
  obtain ⟨a, ha⟩ := hc 0
  have hcl : (Q a)ᶜ = ⋃ a' ∈ {a' | a' ≠ a}, Q a' := by
    ext s
    simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · intro hs
      obtain ⟨a', ha'⟩ := hc s
      exact ⟨a', fun e => hs (e ▸ ha'), ha'⟩
    · rintro ⟨a', hne, ha'⟩ hs
      exact hne (hd a' a s ha' hs)
  have hclopen : IsClopen (Q a) :=
    ⟨⟨hcl ▸ isOpen_biUnion fun a' _ => ho a'⟩, ho a⟩
  rcases isClopen_iff.1 hclopen with h | h
  · exact absurd (h ▸ ha : (0 : ℝ) ∈ (∅ : Set ℝ)) (notMem_empty _)
  · exact ⟨a, fun s => h ▸ mem_univ s⟩

/-- A curve in the arcs of the smoothing runs along one of them. -/
theorem exists_smoothArc_velocity {g : ℝ → R3} {v : R3} {s : ℝ} (hg : HasDerivAt g v s)
    (h : ∀ᶠ u in 𝓝 s, g u ∈ zeroArcs) :
    ∃ r, g s = smoothArcs r (g s 0 + g s 1) ∧
      v = (v 0 + v 1) • deriv (smoothArcs r) (g s 0 + g s 1) := by
  set D : ℝ → ℝ := fun u => g u 1 - g u 0 with hD
  have hk : ∀ k, HasDerivAt (fun u => g u k) (v k) s := fun k =>
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) k : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hg
  have hDc : ContinuousAt D s := ((hk 1).sub (hk 0)).continuousAt
  have hne : D s ≠ 0 := fun e => by
    have := h.self_of_nhds.2
    rw [show g s 1 - g s 0 = D s from rfl, e, abs_zero] at this
    linarith [smoothAbs_pos (g s 0 + g s 1)]
  have hsign : ∀ᶠ u in 𝓝 s, 0 < D u * D s :=
    continuousAt_const.eventually_lt (hDc.mul continuousAt_const) (mul_self_pos.2 hne)
  obtain ⟨σ, r, hr, hev⟩ : ∃ (σ : ℝ) (r : Fin 2), smoothArcs r = Homfly.smoothingArc σ ∧
      ∀ᶠ u in 𝓝 s, D u = σ * smoothAbs (g u 0 + g u 1) := by
    rcases hne.lt_or_gt with hneg | hpos
    · refine ⟨-1, 1, rfl, ?_⟩
      filter_upwards [hsign, h] with u hu hz
      have e : |D u| = smoothAbs (g u 0 + g u 1) := hz.2
      rw [abs_of_neg (by nlinarith)] at e
      linarith
    · refine ⟨1, 0, rfl, ?_⟩
      filter_upwards [hsign, h] with u hu hz
      have e : |D u| = smoothAbs (g u 0 + g u 1) := hz.2
      rw [abs_of_pos (by nlinarith)] at e
      linarith
  have heq : g =ᶠ[𝓝 s] fun u => smoothArcs r (g u 0 + g u 1) := by
    filter_upwards [hev, h] with u hu hz
    simp only [hD] at hu
    rw [hr]
    ext k
    fin_cases k <;> simp [Homfly.smoothingArc, hz.1] <;> linarith
  refine ⟨r, heq.eq_of_nhds, ?_⟩
  have harc : HasDerivAt (smoothArcs r) (deriv (smoothArcs r) (g s 0 + g s 1))
      (g s 0 + g s 1) := by
    rw [hr]
    exact (hasDerivAt_smoothingArc σ _).differentiableAt.hasDerivAt
  exact hg.unique ((harc.scomp s ((hk 0).add (hk 1))).congr_of_eventuallyEq heq)

variable {bp : Fin n → ℝ × ℝ → R3} {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}

/-- **The bands of the oriented smoothing of an upright crossing.** -/
theorem IsCubeCrossing.exists_smoothing (h : IsCubeCrossing J φ bp i₁ i₂ t₁ c₁ t₂ c₂)
    (hp : IsBandsIn F bp) (hball : φ '' standardBall ⊆ thickening F) :
    ∃ (m : ℕ) (bz : Fin m → ℝ × ℝ → R3), IsBandsIn F bz ∧
      bandSet bz = (bandSet bp \ φ '' standardBall) ∪ φ '' (zeroSmoothing ∩ standardBall) ∧
      Follows J (φ '' standardBall) bp bz ∧ RunsAlong (φ '' standardBall) bz bp ∧
      (∀ j s, bp j (s, 0) ∉ φ '' standardBall → ∃ i u, bz i (u, 0) = bp j (s, 0)) ∧
      (∀ i s, bz i (s, 0) ∈ φ '' standardBall → ∃ r x, smoothArcs r x ∈ standardBall ∧
        bz i (s, 0) = φ (smoothArcs r x) ∧ ∃ l : ℝ, 0 < l ∧
          deriv (level bz 0 i) s = l • fderiv ℝ φ (smoothArcs r x) (deriv (smoothArcs r) x)) ∧
      (∀ r x, smoothArcs r x ∈ standardBall → ∃ i s, bz i (s, 0) = φ (smoothArcs r x)) ∧
      ∀ i, ∃ u, bz i (u, 0) ∉ φ '' standardBall := by
  set K := φ '' standardBall with hKdef
  have hC := h.chart
  have hder : ∀ p ∈ standardBall,
      Injective (mfderiv 𝓘(ℝ, R3) (𝓡 3) φ p) := fun p hp' => by
    rw [mfderiv_eq_fderiv]
    exact fun a c e => by
      rw [← hC.fderiv_left_inv p hp' a, ← hC.fderiv_left_inv p hp' c]
      exact congrArg _ e
  obtain ⟨m, b, hb, hset, hcore, hlocal⟩ := exists_bands_of_smoothing hp.1
    (contMDiff_iff_contDiff.2 hC.contDiff) hC.injOn hder
    (fun p _ => BoundarylessManifold.isInteriorPoint) h.pos₁.ne' h.pos₂.ne' abs_one
    (show |(-1 : ℝ)| = 1 by simp) h.overPiece h.underPiece h.inter
    (fun _ => by nlinarith [mul_pos h.pos₁ h.pos₂])
    (T := zeroSmoothing) (C := zeroArcs) (Or.inl ⟨rfl, rfl⟩)
  have hbI : IsBandsIn F b := by
    refine ⟨hb, ?_⟩
    rw [hset]
    exact union_subset (sdiff_subset.trans hp.2) ((image_mono inter_subset_right).trans hball)
  have hc0 : ∀ i, Continuous fun u => b i (u, 0) := fun i =>
    (hb.1 i).continuous.comp (Continuous.prodMk_left 0)
  set O : Set R3 := {p | ∀ k, |p k| < 3} with hOdef
  have hOb : O ⊆ standardBall := fun p hp' k => (hp' k).le
  have hO : IsOpen O := by
    simp only [hOdef, ofPred_forall]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).abs continuous_const
  have hOK : ∀ {p}, J p ∈ O → p ∈ K := fun hp' => (hC.mem_iff _).1 (hOb hp')
  -- in the cube the centre lines are the arcs and the bands are flat
  have harcs : ∀ i u, b i (u, 0) ∈ K → J (b i (u, 0)) ∈ zeroArcs ∩ standardBall := by
    intro i u hu
    rcases (hcore _).1 ⟨i, u, rfl⟩ with ⟨-, hn⟩ | ⟨q, hq, hqe⟩
    · exact absurd hu hn
    · rw [← hqe, hC.left_inv q hq.2]; exact hq
  have hflat : ∀ i q, |q.2| ≤ 1 → b i q ∈ K → J (b i q) 2 = 0 := by
    intro i q hq hK'
    have hm : b i q ∈ bandSet b := ⟨i, q.1, q.2, hq, rfl⟩
    rw [hset] at hm
    rcases hm with ⟨-, hn⟩ | ⟨y, hy, hye⟩
    · exact absurd hK' hn
    · rw [← hye, hC.left_inv y hy.2]; exact hy.1.1
  set dd : Fin m → ℝ → ℝ := fun i u =>
    fderiv ℝ J (b i (u, 0)) (deriv (level b 0 i) u) 0 +
      fderiv ℝ J (b i (u, 0)) (deriv (level b 0 i) u) 1 with hdd
  have hg : ∀ i u, HasDerivAt (fun y => J (b i (y, 0)))
      (fderiv ℝ J (b i (u, 0)) (deriv (level b 0 i) u)) u := fun i u =>
    (hC.contDiff_inv.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
      (((hbI.isCurvesIn_level abs_zero_le_one).1.contDiff i).differentiable (by simp) u).hasDerivAt
  have hOev : ∀ i u, J (b i (u, 0)) ∈ O → ∀ᶠ y in 𝓝 u, J (b i (y, 0)) ∈ O := fun i u hu =>
    (hC.contDiff_inv.continuous.comp (hc0 i)).continuousAt.eventually (hO.mem_nhds hu)
  have hinO : ∀ i u, J (b i (u, 0)) ∈ O → dd i u ≠ 0 ∧ area J b i u ≠ 0 ∧
      ∃ r x, smoothArcs r x ∈ standardBall ∧ b i (u, 0) = φ (smoothArcs r x) ∧
        deriv (level b 0 i) u = dd i u • fderiv ℝ φ (smoothArcs r x) (deriv (smoothArcs r) x) := by
    intro i u hu
    obtain ⟨r, hr, hv⟩ := exists_smoothArc_velocity (hg i u)
      ((hOev i u hu).mono fun y hy => (harcs i y (hOK hy)).1)
    have hind : LinearIndependent ℝ ![fderiv ℝ J (b i (u, 0)) (deriv (level b 0 i) u),
        fderiv ℝ J (b i (u, 0)) (side b 0 i u)] := by
      rw [LinearIndependent.pair_iff]
      intro x y e
      rw [← map_smul, ← map_smul, ← map_add] at e
      exact LinearIndependent.pair_iff.1 (hbI.indep_side i u abs_zero_le_one) x y
        (hC.injective_fderiv _ (e.trans (map_zero _).symm))
    have hTne : fderiv ℝ J (b i (u, 0)) (deriv (level b 0 i) u) ≠ 0 := hind.ne_zero 0
    have hdne : dd i u ≠ 0 := fun e =>
      hTne (by rw [hv]; exact (congrArg (· • _) e).trans (zero_smul ..))
    have hev : ∀ᶠ q in 𝓝 ((u, 0) : ℝ × ℝ), J (b i q) 2 = 0 := by
      filter_upwards [(hC.contDiff_inv.continuous.comp (hbI.contDiff
          i).continuous).continuousAt.eventually
          (hO.mem_nhds hu),
        continuous_snd.abs.continuousAt.eventually
          (Iio_mem_nhds (show |((u, (0 : ℝ)) : ℝ × ℝ).2| < 1 by simp))] with q hq hq2
      exact hflat i q hq2.le (hOK hq)
    have hz : ∀ w, fderiv ℝ J (b i (u, 0)) (fderiv ℝ (b i) (u, 0) w) 2 = 0 := by
      intro w
      have hd := ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2 : R3 →L[ℝ] ℝ).hasFDerivAt.comp
          ((u, 0) : ℝ × ℝ)
        ((hC.contDiff_inv.differentiable (by simp) _).hasFDerivAt.comp ((u, 0) : ℝ × ℝ)
          ((hbI.contDiff i).differentiable (by simp) (u, 0)).hasFDerivAt))
      have h0 : HasFDerivAt (fun q => J (b i q) 2) (0 : ℝ × ℝ →L[ℝ] ℝ) (u, 0) :=
        (hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev
      exact congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A w) (hd.unique h0)
    refine ⟨hdne, fun e => ?_, r, _, hr ▸ (hOb hu), ?_, ?_⟩
    · refine cross_ne_zero_of_indep (T := fderiv ℝ J (b i (u, 0)) (deriv (level b 0 i) u))
        (w := fderiv ℝ J (b i (u, 0)) (side b 0 i u)) hind ?_
      have hz1 : fderiv ℝ J (b i (u, 0)) (deriv (level b 0 i) u) 2 = 0 := by
        rw [hbI.deriv_level]; exact hz _
      have hz2 : fderiv ℝ J (b i (u, 0)) (side b 0 i u) 2 = 0 := hz _
      simp only [area, flatArea] at e
      ext k
      fin_cases k <;> simp [cross, hz1, hz2, e]
    · rw [← hr]; exact (hC.injective_inv (hC.left_inv _ (hOb hu))).symm
    · refine hC.injective_fderiv (b i (u, 0)) ?_
      rw [map_smul]
      conv_rhs => rw [← hr, ← (hC.injective_inv (hC.left_inv _ (hOb hu)) :
        φ (J (b i (u, 0))) = b i (u, 0))]
      rw [hC.left_inv _ (hOb hu), hC.fderiv_left_inv _ (hOb hu)]
      exact hv
  -- an old piece of a band
  let Old : Fin m → ℝ → ℝ → ℝ → Prop := fun i u w e => ∃ (j : Fin n) (a : ℝ), w ≠ 0 ∧ |e| = 1 ∧
    ∀ᶠ q in 𝓝 ((u, 0) : ℝ × ℝ), b i q = bp j (a + w * q.1, e * q.2)
  have hold : ∀ i u w e, Old i u w e → b i (u, 0) ∈ K →
      ∃ P A : ℝ, 0 < P ∧ 0 < A ∧ dd i u = w * P ∧ area J b i u = w * e * A := by
    rintro i u w e ⟨j, a, -, -, hev⟩ hK'
    obtain ⟨e1, e2, e3⟩ := deriv_of_eventually_eq_affine hp hbI hev
    obtain ⟨_, _, -, -, -, hA, hP⟩ := h.core_data hp (e1 ▸ hK')
    refine ⟨_, _, hP, hA, ?_, ?_⟩
    · simp only [hdd, e1, e2, map_smul, PiLp.smul_apply, smul_eq_mul]
      ring
    · rw [area, e1, e2, e3, flatArea_smul]
      rfl
  have huniq : ∀ i u w e w' e', Old i u w e → Old i u w' e' → w = w' ∧ e = e' := by
    rintro i u w e w' e' ⟨j, a, -, -, hev⟩ ⟨j', a', -, -, hev'⟩
    obtain ⟨e1, e2, e3⟩ := deriv_of_eventually_eq_affine hp hbI hev
    obtain ⟨f1, f2, f3⟩ := deriv_of_eventually_eq_affine hp hbI hev'
    obtain ⟨rfl, -, k, hk⟩ := hp.1.2.2.2.1 j j' _ _ _ _ (by simp) (by simp) (e1.symm.trans f1)
    have h0 := (hp.isCurvesIn_level (t := (0 : ℝ)) abs_zero_le_one).1
    have eT : deriv (level bp 0 j) (a' + w' * u) = deriv (level bp 0 j) (a + w * u) := by
      rw [hk]; simpa using (h0.periodic_deriv j).int_mul k (a + w * u)
    have eS : side bp 0 j (a' + w' * u) = side bp 0 j (a + w * u) := by
      rw [hk]; simpa using (h0.periodic_field j).int_mul k (a + w * u)
    rw [eT, e2] at f2
    rw [eS, e3] at f3
    have hi := hp.indep_side j (a + w * u) abs_zero_le_one
    exact ⟨smul_left_injective ℝ (hi.ne_zero 0) f2, smul_left_injective ℝ (hi.ne_zero 1) f3⟩
  -- the four ways of running and facing a component
  let sgn : Bool → ℝ := fun x => if x then 1 else -1
  have hsgn : ∀ x, sgn x = 1 ∨ sgn x = -1 := fun x => by cases x <;> simp [sgn]
  have hsgn_pos : ∀ r : ℝ, r ≠ 0 → ∃ x, 0 < sgn x * r := fun r hr => by
    rcases hr.lt_or_gt with h0 | h0
    · exact ⟨false, by simp [sgn, h0]⟩
    · exact ⟨true, by simp [sgn, h0]⟩
  have hsgn_eq : ∀ x y (r : ℝ), 0 < sgn x * r → 0 < sgn y * r → x = y := by
    intro x y r h1 h2
    cases x <;> cases y <;> simp [sgn] at h1 h2 ⊢ <;> linarith
  let Q : Fin m → Bool × Bool → Set ℝ := fun i a =>
    {u | (∃ w e, Old i u w e ∧ 0 < sgn a.1 * w ∧ 0 < sgn a.2 * e) ∨
      (J (b i (u, 0)) ∈ O ∧ 0 < sgn a.1 * dd i u ∧ 0 < sgn a.1 * sgn a.2 * area J b i u)}
  have hQO : ∀ i a u, u ∈ Q i a → J (b i (u, 0)) ∈ O →
      0 < sgn a.1 * dd i u ∧ 0 < sgn a.1 * sgn a.2 * area J b i u := by
    rintro i a u (⟨w, e, ho, hw, he⟩ | ⟨-, hh⟩) hu
    · obtain ⟨P, A, hP, hA, e1, e2⟩ := hold i u w e ho (hOK hu)
      rw [e1, e2]
      exact ⟨by rw [← mul_assoc]; exact mul_pos hw hP,
        by rw [show sgn a.1 * sgn a.2 * (w * e * A) = (sgn a.1 * w) * (sgn a.2 * e) * A by ring]
           exact mul_pos (mul_pos hw he) hA⟩
    · exact hh
  have hQ : ∀ i, ∃ a, ∀ u, u ∈ Q i a := by
    intro i
    refine exists_forall_mem (fun a => isOpen_iff_eventually.2 ?_) (fun u => ?_) ?_
    · rintro u (⟨w, e, ⟨j, a', hw0, he1, hev⟩, hw, he⟩ | ⟨hu, h1, h2⟩)
      · exact ((Continuous.prodMk_left (0 : ℝ)).continuousAt.eventually
          (eventually_eventually_nhds.2 hev)).mono
            fun y hy => Or.inl ⟨w, e, ⟨j, a', hw0, he1, hy⟩, hw, he⟩
      · have hJ := hC.contDiff_inv
        have hdc : Continuous (dd i) := by
          have hT := ((hbI.isCurvesIn_level (t := (0 : ℝ)) abs_zero_le_one).1.contDiff
              i).continuous_deriv
            (by simp)
          have hv : Continuous fun y => fderiv ℝ J (b i (y, 0)) (deriv (level b 0 i) y) :=
            (((hJ.continuous_fderiv (by simp)).comp (hc0 i))).clm_apply hT
          exact ((PiLp.continuous_apply 2 _ 0).comp hv).add
            ((PiLp.continuous_apply 2 _ 1).comp hv)
        filter_upwards [hOev i u hu,
          continuousAt_const.eventually_lt (continuous_const.mul hdc).continuousAt h1,
          continuousAt_const.eventually_lt
            (continuous_const.mul (continuous_area hJ hbI i).1).continuousAt h2] with y y1 y2 y3
        exact Or.inr ⟨y1, y2, y3⟩
    · rcases hlocal i u with ⟨j, a', w, e, hw, he, hev⟩ | ⟨d, d', θ, e, -, -, -, -, hbox, hev⟩
      · obtain ⟨x, hx⟩ := hsgn_pos w hw
        obtain ⟨y, hy⟩ := hsgn_pos e (fun e0 => by simp [e0] at he)
        exact ⟨(x, y), Or.inl ⟨w, e, ⟨j, a', hw, he, hev⟩, hx, hy⟩⟩
      · have hu : J (b i (u, 0)) ∈ O := by
          rw [hev.self_of_nhds, mul_zero, hC.left_inv _ fun k => (hbox k).trans (by norm_num)]
          exact fun k => lt_of_le_of_lt (hbox k) (by norm_num)
        obtain ⟨h1, h2, -⟩ := hinO i u hu
        obtain ⟨x, hx⟩ := hsgn_pos _ h1
        obtain ⟨y, hy⟩ := hsgn_pos (sgn x * area J b i u)
          (mul_ne_zero (by rcases hsgn x with h' | h' <;> simp [h']) h2)
        exact ⟨(x, y), Or.inr ⟨hu, hx, by nlinarith [hy]⟩⟩
    · intro a a' u ha ha'
      by_cases hu : J (b i (u, 0)) ∈ O
      · obtain ⟨h1, h2⟩ := hQO i a u ha hu
        obtain ⟨h1', h2'⟩ := hQO i a' u ha' hu
        obtain ⟨a1, a2⟩ := a
        obtain rfl : a1 = a'.1 := hsgn_eq _ _ _ h1 h1'
        exact Prod.ext rfl (hsgn_eq a2 a'.2 (sgn a'.1 * area J b i u)
          (by nlinarith) (by nlinarith))
      · rcases ha with ⟨w, e, ho, hw, he⟩ | ⟨hu', -⟩
        · rcases ha' with ⟨w', e', ho', hw', he'⟩ | ⟨hu', -⟩
          · obtain ⟨rfl, rfl⟩ := huniq i u w e w' e' ho ho'
            exact Prod.ext (hsgn_eq _ _ _ hw hw') (hsgn_eq _ _ _ he he')
          · exact absurd hu' hu
        · exact absurd hu' hu
  choose a ha using hQ
  set σ : Fin m → ℝ := fun i => sgn (a i).1 with hσdef
  set τ : Fin m → ℝ := fun i => sgn (a i).2 with hτdef
  have hσ : ∀ i, σ i = 1 ∨ σ i = -1 := fun i => hsgn _
  have hτ : ∀ i, τ i = 1 ∨ τ i = -1 := fun i => hsgn _
  have hσsq : ∀ i, σ i * σ i = 1 := fun i => by rcases hσ i with h' | h' <;> simp [h']
  set bz : Fin m → ℝ × ℝ → R3 := fun i q => b i (σ i * q.1, τ i * q.2) with hbz
  have hzI : IsBandsIn F bz := by
    refine ⟨(hb.mulSign hσ).comp_sign hτ, ?_⟩
    rintro x ⟨i, s, t, ht, rfl⟩
    exact hbI.2 ⟨i, _, _, by rcases hτ i with h' | h' <;> simpa [h'] using ht, rfl⟩
  have hzd : ∀ i u, bz i (u, 0) = b i (σ i * u, 0) ∧
      deriv (level bz 0 i) u = σ i • deriv (level b 0 i) (σ i * u) ∧
      side bz 0 i u = τ i • side b 0 i (σ i * u) := fun i u => by
    simpa using deriv_of_eventually_eq_affine hbI hzI (i := i) (j := i) (s := u) (a := 0)
      (w := σ i) (e := τ i) (Eventually.of_forall fun q => by simp [hbz])
  have hpiece : ∀ i u, J (bz i (u, 0)) ∉ O → ∃ (j : Fin n) (a w : ℝ), 0 < w ∧
      ∀ᶠ q in 𝓝 ((u, 0) : ℝ × ℝ), bz i q = bp j (a + w * q.1, q.2) := by
    intro i u hu
    rcases ha i (σ i * u) with ⟨w, e, ⟨j, a', hw0, he1, hev⟩, hw, he⟩ | ⟨hu', -⟩
    · have he' : τ i * e = 1 := by
        have : |τ i * e| = 1 := by
          rw [abs_mul, he1, mul_one]; rcases hτ i with h' | h' <;> simp [h']
        rwa [abs_of_pos he] at this
      refine ⟨j, a', σ i * w, hw, ?_⟩
      have ht : Tendsto (fun q : ℝ × ℝ => ((σ i * q.1, τ i * q.2) : ℝ × ℝ)) (𝓝 (u, 0))
          (𝓝 (σ i * u, 0)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
      filter_upwards [ht.eventually hev] with q hq
      show b i (σ i * q.1, τ i * q.2) = _
      rw [hq]
      simp only [← mul_assoc, mul_comm w (σ i), mul_comm e (τ i), he', one_mul]
    · exact absurd ((hzd i u).1 ▸ hu') hu
  have hon : ∀ i u, bz i (u, 0) ∈ K → 0 < area J bz i u ∧ ∃ r x, smoothArcs r x ∈ standardBall ∧
      bz i (u, 0) = φ (smoothArcs r x) ∧ (∃ l : ℝ, 0 < l ∧
        deriv (level bz 0 i) u = l • fderiv ℝ φ (smoothArcs r x) (deriv (smoothArcs r) x)) ∧
      0 < fderiv ℝ J (bz i (u, 0)) (deriv (level bz 0 i) u) 0 +
        fderiv ℝ J (bz i (u, 0)) (deriv (level bz 0 i) u) 1 := by
    intro i u hu
    obtain ⟨e1, e2, e3⟩ := hzd i u
    by_cases hO' : J (bz i (u, 0)) ∈ O
    · rw [e1] at hO'
      obtain ⟨h1, h2⟩ := hQO i _ _ (ha i _) hO'
      obtain ⟨-, -, r, x, hx, hpt, hT⟩ := hinO i _ hO'
      refine ⟨?_, r, x, hx, e1.trans hpt, ⟨σ i * dd i (σ i * u), h1, ?_⟩, ?_⟩
      · rw [area, e1, e2, e3, flatArea_smul]; exact h2
      · rw [e2, hT, smul_smul]
      · rw [e1, e2, map_smul, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
          ← mul_add]
        exact h1
    obtain ⟨j, a', w, hw, hev⟩ := hpiece i u hO'
    obtain ⟨f1, f2, -⟩ := deriv_of_eventually_eq hp hzI hev
    have harea := area_of_eventually_eq (J := J) hp hzI hev
    obtain ⟨r, x, hxb, hpt, ⟨l, hl, hl'⟩, hA, hP⟩ := h.core_data hp (f1 ▸ hu)
    refine ⟨harea ▸ mul_pos hw hA, ?_⟩
    have hJx : J (bz i (u, 0)) = crossArcs r x := by rw [f1, hpt, hC.left_inv _ hxb]
    have hx3 : |x| = 3 := by
      by_contra hne
      refine hO' (hJx ▸ fun k => ?_)
      have hxle : |x| ≤ 3 := by
        fin_cases r
        · simpa [crossArcs, Knot.overArc] using hxb 0
        · simpa [crossArcs, Knot.underArc] using hxb 1
      have hlt := lt_of_le_of_ne hxle hne
      fin_cases r <;> fin_cases k <;>
        simp [crossArcs, Knot.overArc, Knot.underArc] <;>
        first
        | exact hlt
        | linarith [hill_le_one x, hill_nonneg x, abs_of_nonneg (hill_nonneg x)]
    have hhill : hill x = 0 ∧ deriv hill x = 0 := by
      have h1 : 1 < |x| := by rw [hx3]; norm_num
      have e : hill =ᶠ[𝓝 x] fun _ => 0 :=
        (continuous_abs.continuousAt.eventually (Ioi_mem_nhds h1)).mono fun y hy =>
          hill_of_one_le (le_of_lt hy)
      exact ⟨hill_of_one_le h1.le, by rw [e.deriv_eq, deriv_const]⟩
    obtain ⟨d1, d2⟩ := hasDerivAt_crossArcs x
    obtain ⟨r', hr', hr''⟩ : ∃ r', smoothArcs r' x = crossArcs r x ∧
        deriv (smoothArcs r') x = deriv (crossArcs r) x := by
      have hσd : ∀ σ : ℝ, deriv (Homfly.smoothingArc σ) x =
          vec ((1 - σ * deriv smoothAbs x) / 2) ((1 + σ * deriv smoothAbs x) / 2) 0 := fun σ =>
        (hasDerivAt_smoothingArc σ x).deriv
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3)).1 hx3 with rfl | rfl <;> fin_cases r
      · obtain ⟨s1, s2⟩ := (smoothAbs_outer (t := 3)).1 (by norm_num)
        refine ⟨1, ?_, ?_⟩
        · ext k; fin_cases k <;>
            simp [smoothArcs, Homfly.smoothingArc, crossArcs, Knot.overArc, s1, hhill.1]
        · show deriv (Homfly.smoothingArc (-1)) 3 = deriv Knot.overArc 3
          rw [hσd, d1.deriv, s2, hhill.2]
          norm_num
      · obtain ⟨s1, s2⟩ := (smoothAbs_outer (t := 3)).1 (by norm_num)
        refine ⟨0, ?_, ?_⟩
        · ext k; fin_cases k <;>
            simp [smoothArcs, Homfly.smoothingArc, crossArcs, Knot.underArc, s1, hhill.1]
        · show deriv (Homfly.smoothingArc 1) 3 = deriv Knot.underArc 3
          rw [hσd, d2.deriv, s2, hhill.2]
          norm_num
      · obtain ⟨s1, s2⟩ := (smoothAbs_outer (t := -3)).2 (by norm_num)
        refine ⟨0, ?_, ?_⟩
        · ext k; fin_cases k <;>
            simp [smoothArcs, Homfly.smoothingArc, crossArcs, Knot.overArc, s1, hhill.1] <;>
            norm_num
        · show deriv (Homfly.smoothingArc 1) (-3) = deriv Knot.overArc (-3)
          rw [hσd, d1.deriv, s2, hhill.2]
          norm_num
      · obtain ⟨s1, s2⟩ := (smoothAbs_outer (t := -3)).2 (by norm_num)
        refine ⟨1, ?_, ?_⟩
        · ext k; fin_cases k <;>
            simp [smoothArcs, Homfly.smoothingArc, crossArcs, Knot.underArc, s1, hhill.1]
        · show deriv (Homfly.smoothingArc (-1)) (-3) = deriv Knot.underArc (-3)
          rw [hσd, d2.deriv, s2, hhill.2]
          norm_num
    refine ⟨r', x, hr' ▸ hxb, f1.trans (hr' ▸ hpt), ⟨w * l, mul_pos hw hl, ?_⟩, ?_⟩
    · rw [f2, hl', hr', hr'', smul_smul]
    · rw [f1, f2, map_smul, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_add]
      exact mul_pos hw hP
  refine ⟨m, bz, hzI, ?_, fun i u => ?_, fun i u hu => ?_, fun j s hs => ?_, fun i u hu => ?_,
    fun r x hx => ?_, fun i => ?_⟩
  · rw [← hset, hbz]
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, _, _, by rcases hτ i with h' | h' <;> simpa [h'] using ht, rfl⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      refine ⟨i, σ i * s, τ i * t, by rcases hτ i with h' | h' <;> simpa [h'] using ht, ?_⟩
      rcases hσ i with h' | h' <;> rcases hτ i with h'' | h'' <;> simp [h', h'']
  · by_cases hu : bz i (u, 0) ∈ K
    · exact Or.inl ⟨hu, (hon i u hu).1⟩
    · exact Or.inr (hpiece i u fun h' => hu (hOK h'))
  · obtain ⟨j, a', w, hw, hev⟩ := hpiece i u fun h' => hu (hOK h')
    obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1
      ((Continuous.prodMk_left (0 : ℝ)).continuousAt.eventually hev : ∀ᶠ y in 𝓝 u, _)
    refine ⟨j, ε, fun y => a' + w * y, hε, fun x _ y _ hxy => ?_, fun y hy => (hεb ?_).symm⟩
    · show a' + w * x < a' + w * y
      nlinarith
    · rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · obtain ⟨i, u, hu⟩ := (hcore _).2 (Or.inl ⟨⟨j, s, rfl⟩, hs⟩)
    exact ⟨i, σ i * u, by rw [(hzd i _).1, ← mul_assoc, hσsq, one_mul, hu]⟩
  · obtain ⟨-, r, x, h1, h2, h3, -⟩ := hon i u hu
    exact ⟨r, x, h1, h2, h3⟩
  · have hz : smoothArcs r x ∈ zeroArcs := by
      refine ⟨?_, ?_⟩
      · fin_cases r <;> simp [smoothArcs, Homfly.smoothingArc]
      · fin_cases r <;> simp [smoothArcs, Homfly.smoothingArc] <;> ring_nf <;>
          simp [abs_of_pos, smoothAbs_pos]
    obtain ⟨i, u, hu⟩ := (hcore _).2 (Or.inr (mem_image_of_mem φ ⟨hz, hx⟩))
    exact ⟨i, σ i * u, by rw [(hzd i _).1, ← mul_assoc, hσsq, one_mul, hu]⟩
  · by_contra hall
    push Not at hall
    set f : ℝ → ℝ := fun u => J (bz i (u, 0)) 0 + J (bz i (u, 0)) 1 with hf
    have hfd : ∀ u, HasDerivAt f (fderiv ℝ J (bz i (u, 0)) (deriv (level bz 0 i) u) 0 +
        fderiv ℝ J (bz i (u, 0)) (deriv (level bz 0 i) u) 1) u := by
      intro u
      have hd := (hC.contDiff_inv.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
        (((hzI.isCurvesIn_level (t := (0 : ℝ)) abs_zero_le_one).1.contDiff i).differentiable
            (by simp) u).hasDerivAt
      exact ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u hd).add
        ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u hd)
    have hmono : StrictMono f := strictMono_of_hasDerivAt_pos hfd fun u => by
      obtain ⟨-, _, _, -, -, -, hpos⟩ := hon i u (hall u)
      exact hpos
    have := hmono (zero_lt_one' ℝ)
    simp only [hf] at this
    rw [show ((1 : ℝ)) = 0 + 1 by ring, hzI.1.2.1] at this
    exact lt_irrefl _ this

end SkeinStructure.BandBridge
