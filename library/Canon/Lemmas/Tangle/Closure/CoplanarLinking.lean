/-
A string link in the plane of projection closes to links with vanishing linking numbers.
-/
import Canon.Tangle.StringLinkClosure
import Canon.Lemmas.Analysis.GaussLinking.PathPairing
import Canon.Lemmas.Analysis.GaussLinking.JumpFormula
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Tangle.Reparam
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Closures of string links in the plane of projection

A closure of a string link whose strands lie in the plane `y = 0` is moved, along the isotopy of
the string link, to closed curves in this plane, where the Gauss integrand vanishes.  The strands
and the returning arcs are run through with a profile that stands still at the end points, so
that they fit to smooth closed curves during the whole isotopy.

## Main results

* `GaussLinking.gaussLinking_eq_of_comp`: a continuous change of the parameter of degree one
  keeps the linking integral.
* `TangleB.ClosesTo.linkingNumber_eq_zero_of_coplanar_pair`: if the strands numbered `i` and `j`
  of a string link lie in the plane `y = 0`, then the components numbered `i` and `j` of every
  closure have linking number zero.
* `TangleB.ClosesTo.linkingNumber_eq_zero_of_coplanar`: the closures of a string link in the
  plane `y = 0` have vanishing linking numbers.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff Real

namespace GaussLinking

/-- The linking integral of a closed curve is its pairing with the path of one period. -/
theorem gaussLinking_eq_pathPairing (T : ℝ) (c K : ℝ → ℝ × ℝ × ℝ) :
    gaussLinking T c K = pathPairing T (fun v => c (T * v)) K := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (fun s => ∫ u in (0:ℝ)..T, gaussIntegrand (deriv c s) (deriv K u) (c s - K u)) T
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  simp only [pathPairing, deriv_comp_mul_left, gaussIntegrand_smul_left,
    intervalIntegral.integral_const_mul]
  exact h.symm

/-- A continuous change of the parameter of the first curve that has degree one does not change
the linking integral. -/
theorem gaussLinking_eq_of_comp {T : ℝ} (hT : 0 ≤ T) {c P K : ℝ → ℝ × ℝ × ℝ} {θ : ℝ → ℝ}
    (hc : ContDiff ℝ 1 c) (hP : ContDiff ℝ 1 P) (hK : ContDiff ℝ 1 K) (hPp : Periodic P T)
    (hKp : Periodic K T) (hne : ∀ s t, P s ≠ K t) (hθ : ContinuousOn θ (Icc 0 T))
    (hθT : θ T = θ 0 + T) (hcP : ∀ t ∈ Icc 0 T, c t = P (θ t)) :
    gaussLinking T c K = gaussLinking T P K := by
  have hmem : ∀ v ∈ Icc (0 : ℝ) 1, T * v ∈ Icc 0 T := fun v hv =>
    ⟨mul_nonneg hT hv.1, by nlinarith [hv.2]⟩
  have hcP0 := hcP 0 (left_mem_Icc.2 hT)
  have hc1 : c T = c 0 := by rw [hcP T (right_mem_Icc.2 hT), hθT, hPp, hcP0]
  rw [← gaussLinking_comp_add_left K hPp (θ 0), gaussLinking_eq_pathPairing,
    gaussLinking_eq_pathPairing T fun s => P (s + θ 0)]
  refine pathPairing_eq_of_homotopy hT hK hKp (hc.comp (contDiff_const.mul contDiff_id))
    (hP.comp ((contDiff_const.mul contDiff_id).add contDiff_const))
    (fun u v => P ((1 - u) * θ (T * v) + u * (T * v + θ 0))) ?_ (fun v hv => ?_)
    (fun v _ => ?_) (fun u _ => ?_) fun u _ v _ t => hne _ t
  · refine hP.continuous.comp_continuousOn ?_
    refine ((continuous_const.sub continuous_fst).continuousOn.mul ?_).add
      ((continuous_fst.mul ((continuous_const.mul continuous_snd).add continuous_const))
        ).continuousOn
    exact hθ.comp (continuous_const.mul continuous_snd).continuousOn fun p hp => hmem _ hp.2
  · simp [hcP _ (hmem v hv)]
  · simp
  · constructor
    · simp only [mul_zero, hcP0]
      congr 1
      ring
    · simp only [mul_one, hc1, hcP0]
      rw [show (1 - u) * θ T + u * (T + θ 0) = θ 0 + T by rw [hθT]; ring]
      exact hPp _

/-- The linking integral of two closed curves in the plane `y = 0` vanishes. -/
theorem gaussLinking_eq_zero_of_snd_fst_eq_zero {c₁ c₂ : ℝ → ℝ × ℝ × ℝ}
    (h₁ : ∀ s, (c₁ s).2.1 = 0) (h₂ : ∀ s, (c₂ s).2.1 = 0) (T : ℝ) :
    gaussLinking T c₁ c₂ = 0 := by
  have h : ∀ s t, gaussIntegrand (deriv c₁ s) (deriv c₂ t) (c₁ s - c₂ t) = 0 := fun s t => by
    simp [gaussIntegrand, det3, deriv_snd_fst_eq_zero h₁ s, deriv_snd_fst_eq_zero h₂ t, h₁ s, h₂ t]
  simp [gaussLinking, h]

end GaussLinking

namespace TangleB

open GaussLinking Knot

/-- A profile that goes from `0` to `1` on `[0, π]` and back on `[π, 2 π]`, standing still near
the multiples of `π`. -/
def closingProfile (t : ℝ) : ℝ := Real.smoothTransition ((1 - 3 * Real.cos t) / 2)

/-- The profile is smooth. -/
theorem contDiff_closingProfile {k : ℕ∞} : ContDiff ℝ k closingProfile :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)).div_const 2)

/-- The profile takes its values in `[0, 1]`. -/
theorem closingProfile_mem (t : ℝ) : closingProfile t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The profile begins at `0`. -/
theorem closingProfile_zero : closingProfile 0 = 0 :=
  Real.smoothTransition.zero_of_nonpos (by norm_num)

/-- The profile reaches `1` at `π`. -/
theorem closingProfile_pi : closingProfile π = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

/-- The profile returns to `0` at `2 π`. -/
theorem closingProfile_two_pi : closingProfile (2 * π) = 0 :=
  Real.smoothTransition.zero_of_nonpos (by norm_num)

/-- Where the sine vanishes, the profile is locally constant at `0` or at `1`. -/
theorem closingProfile_eventually_const {t : ℝ} (h : Real.sin t = 0) :
    (∀ᶠ s in 𝓝 t, closingProfile s = 0) ∨ ∀ᶠ s in 𝓝 t, closingProfile s = 1 := by
  have hc := Real.continuous_cos.continuousAt (x := t)
  rcases Real.sin_eq_zero_iff_cos_eq.1 h with h1 | h1
  · refine Or.inl ?_
    filter_upwards [hc.eventually_const_lt (show (1 / 2 : ℝ) < Real.cos t by rw [h1]; norm_num)]
      with s hs
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · refine Or.inr ?_
    filter_upwards [hc.eventually_lt_const (show Real.cos t < (-1 / 2 : ℝ) by rw [h1]; norm_num)]
      with s hs
    exact Real.smoothTransition.one_of_one_le (by linarith)

/-- Two maps of the profile, one for each half of the circle, that agree at `0` and at `1`. -/
def closingCurve {V : Type*} (A B : ℝ → V) (t : ℝ) : V :=
  if 0 ≤ Real.sin t then A (closingProfile t) else B (closingProfile t)

/-- A family of closing curves is smooth if its halves agree at the end points. -/
theorem contDiff_closingCurve {A : ℝ → ℝ → ℝ × ℝ × ℝ} {B : ℝ → ℝ × ℝ × ℝ}
    (hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => A p.1 p.2) (hB : ContDiff ℝ ∞ B)
    (h0 : ∀ u, A u 0 = B 0) (h1 : ∀ u, A u 1 = B 1) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => closingCurve (A p.1) B p.2 := by
  have hA' : ContDiff ℝ ∞ fun p : ℝ × ℝ => A p.1 (closingProfile p.2) :=
    hA.comp (contDiff_fst.prodMk (contDiff_closingProfile.comp contDiff_snd))
  have hB' : ContDiff ℝ ∞ fun p : ℝ × ℝ => B (closingProfile p.2) :=
    hB.comp (contDiff_closingProfile.comp contDiff_snd)
  have hsin : Continuous fun p : ℝ × ℝ => Real.sin p.2 := Real.continuous_sin.comp continuous_snd
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  rcases lt_trichotomy (Real.sin p.2) 0 with h | h | h
  · refine hB'.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hsin continuous_const).mem_nhds h] with q hq
    exact if_neg (not_le.2 hq)
  · refine hB'.contDiffAt.congr_of_eventuallyEq ?_
    rcases closingProfile_eventually_const h with hc | hc <;>
      filter_upwards [continuous_snd.continuousAt.eventually hc] with q hq <;>
      simp only [closingCurve, hq, h0, h1, ite_self]
  · refine hA'.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const hsin).mem_nhds h] with q hq
    exact if_pos (le_of_lt hq)

/-- The closing curves have period `2 π`. -/
theorem periodic_closingCurve {V : Type*} (A B : ℝ → V) :
    Periodic (closingCurve A B) (2 * π) := fun t => by
  simp [closingCurve, closingProfile]

/-- **Strands in the plane of projection close to unlinked curves.**  If two strands of a string
link lie in the plane `y = 0`, then the components of a closure with the same two numbers have
linking number zero, however the other strands run. -/
theorem ClosesTo.linkingNumber_eq_zero_of_coplanar_pair {n : ℕ} {T : TangleB n 0}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : T.ClosesTo L) {i j : Fin n}
    (hi : ∀ s ∈ Icc (0 : ℝ) 1, (T.arc i s).2.1 = 0)
    (hj : ∀ s ∈ Icc (0 : ℝ) 1, (T.arc j s).2.1 = 0) :
    L.linkingNumber i j = 0 := by
  rcases eq_or_ne i j with rfl | hij
  · exact L.linkingNumber_self i
  obtain ⟨-, T', K, ⟨F, hF, hE, ⟨σ, τ, φ, ψ, h0⟩, ⟨σ', τ', φ', ψ', h1⟩⟩, hnum, hL, hK⟩ := h
  choose f hfc hfm hlt hfK hout using hK
  rw [hL.linkingNumber_eq i j]
  refine K.linkingNumber_eq_zero_of_linkingIntegral_eq_zero ?_
  let P : Fin n → ℝ → ℝ × ℝ × ℝ := fun i t => coords3 (K i t)
  show gaussLinking (2 * π) (P i) (P j) = 0
  have hPd : ∀ i, ContDiff ℝ ∞ (P i) := fun i => coords3.contDiff.comp (K.contDiff i)
  have hPd1 : ∀ i, ContDiff ℝ 1 (P i) := fun i => (hPd i).of_le (by simp)
  have hPp : ∀ i, Periodic (P i) (2 * π) := fun i t => congrArg coords3 (K.periodic i t)
  have hPne : ∀ {i j}, i ≠ j → ∀ s t, P i s ≠ P j t := fun {i j} hij s t he =>
    K.apply_ne_of_ne hij s t (coords3_injective he)
  have hPT : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, P i (f i s) = T'.arc i s := fun i s hs => by
    simp [P, hfK i s hs, coords3_apply, toSpace]
  have hw : ∀ u, (F u).width = T'.width ∧ (F u).height = T'.height := fun u =>
    ⟨(hF.1 u).trans ((hF.1 1).symm.trans h1.1),
      (hF.2.1 u).trans ((hF.2.1 1).symm.trans h1.2.1)⟩
  let k : Fin n → Fin n := fun i => σ'.symm i
  have hends : ∀ i, ∀ u, (F u).arc (k i) 0 = P i (f i 0 + 2 * π) ∧
      (F u).arc (k i) 1 = P i (f i 1) := by
    intro i u
    obtain ⟨-, e0, e1, he⟩ := h1.2.2.1 (k i)
    have hk : σ' (k i) = i := σ'.apply_symm_apply i
    rw [hPp i, hPT i 0 (left_mem_Icc.2 zero_le_one), hPT i 1 (right_mem_Icc.2 zero_le_one),
      (hE u (k i)).1, (hE u (k i)).2, ← (hE 1 (k i)).1, ← (hE 1 (k i)).2]
    constructor
    · rw [← hk, he 0 (left_mem_Icc.2 zero_le_one), e0, hk]
    · rw [← hk, he 1 (right_mem_Icc.2 zero_le_one), e1, hk]
  let β : Fin n → ℝ → ℝ := fun i a => f i 0 + 2 * π - a * (f i 0 + 2 * π - f i 1)
  let G : ℝ → Fin n → ℝ → ℝ × ℝ × ℝ := fun u i =>
    closingCurve ((F u).arc (k i)) (fun a => P i (β i a))
  have hβmem : ∀ i, ∀ a ∈ Ioo (0 : ℝ) 1, β i a ∈ Ioo (f i 1) (f i 0 + 2 * π) := fun i a ha => by
    constructor <;> simp only [β] <;> nlinarith [ha.1, ha.2, hlt i]
  have hβ : ∀ i, β i 0 = f i 0 + 2 * π ∧ β i 1 = f i 1 := fun i => by
    constructor <;> simp only [β] <;> ring
  have hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2 := fun i =>
    contDiff_closingCurve (A := fun u => (F u).arc (k i)) (hF.2.2.1 (k i))
      ((hPd i).comp (contDiff_const.sub (contDiff_id.mul contDiff_const)))
      (fun u => by rw [(hβ i).1]; exact (hends i u).1)
      fun u => by rw [(hβ i).2]; exact (hends i u).2
  have hGp : ∀ u i, Periodic (G u i) (2 * π) := fun u i => periodic_closingCurve _ _
  have hmix : ∀ {i j}, i ≠ j → ∀ u, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      (F u).arc (k i) a ≠ P j (β j b) := by
    intro i j hij u a ha b hb he
    have hstrand : ∀ b ∈ ({0, 1} : Set ℝ), P j (β j b) = (F u).arc (k j) b := by
      rintro b (rfl | rfl)
      · rw [(hβ j).1]; exact (hends j u).1.symm
      · rw [(hβ j).2]; exact (hends j u).2.symm
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hb with rfl | rfl | hb'
    · rw [hstrand 0 (Or.inl rfl)] at he
      exact hij (σ'.symm.injective ((F u).arc_injective _ _ a ha 0 hb he).1)
    · rw [hstrand 1 (Or.inr rfl)] at he
      exact hij (σ'.symm.injective ((F u).arc_injective _ _ a ha 1 hb he).1)
    · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ha with rfl | rfl | ha'
      · rw [(hends i u).1] at he
        exact hPne hij _ _ he
      · rw [(hends i u).2] at he
        exact hPne hij _ _ he
      · obtain ⟨g1, g2, -, -, g5, g6⟩ := (F u).arc_mem_openBox (k i) a ha'
        rw [he, (hw u).1] at g2
        rw [he, (hw u).2] at g6
        rw [he] at g1 g5
        exact (hout j _ (hβmem j b hb')).2 ⟨⟨g1.le, g2.le⟩, ⟨g5.le, g6.le⟩⟩
  have hGne : ∀ {i j}, i ≠ j → ∀ u s t, G u i s ≠ G u j t := by
    intro i j hij u s t
    have hs := closingProfile_mem s
    have ht := closingProfile_mem t
    dsimp only [G, closingCurve]
    split_ifs
    · exact fun he => hij (σ'.symm.injective ((F u).arc_injective _ _ _ hs _ ht he).1)
    · exact hmix hij u _ hs _ ht
    · exact fun he => hmix hij.symm u _ ht _ hs he.symm
    · exact hPne hij _ _
  have hG1 : ∀ u i, ContDiff ℝ 1 (G u i) := fun u i =>
    ((hG i).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  -- at the time `1` the strands run along the components of `K`
  have hone : ∀ i, ∃ ν : ℝ → ℝ, Continuous ν ∧ ν 0 = 0 ∧ ν 1 = 1 ∧ ∀ a ∈ Icc (0 : ℝ) 1,
      ν a ∈ Icc (0 : ℝ) 1 ∧ (F 1).arc (k i) a = P i (f i (ν a)) := by
    intro i
    obtain ⟨hφ, e0, e1, he⟩ := h1.2.2.1 (k i)
    have hi0 : invFun (φ' (k i)) 0 = 0 := by conv_lhs => rw [← e0, hφ.invFun_apply]
    have hi1 : invFun (φ' (k i)) 1 = 1 := by conv_lhs => rw [← e1, hφ.invFun_apply]
    refine ⟨_, hφ.invFun.contDiff.continuous, hi0, hi1, fun a ha => ?_⟩
    have hmem := hφ.invFun.mem_Icc hi0 hi1 ha
    refine ⟨hmem, ?_⟩
    conv_lhs => rw [← hφ.apply_invFun a]
    rw [← he _ hmem, hPT i _ hmem, σ'.apply_symm_apply]
  choose ν hνc hν0 hν1 hν using hone
  have hG1K : ∀ i (Q : ℝ → ℝ × ℝ × ℝ), ContDiff ℝ 1 Q → Periodic Q (2 * π) →
      (∀ s t, P i s ≠ Q t) → gaussLinking (2 * π) (G 1 i) Q = gaussLinking (2 * π) (P i) Q := by
    intro i Q hQ hQp hne
    refine gaussLinking_eq_of_comp Real.two_pi_pos.le (hG1 1 i) (hPd1 i) hQ (hPp i) hQp hne
      (θ := fun t => if t ≤ π then f i (ν i (closingProfile t))
        else β i (closingProfile t)) ?_ ?_ fun t ht => ?_
    · refine ContinuousOn.if ?_ ?_ ?_
      · rintro t ⟨-, ht⟩
        rw [show {x : ℝ | x ≤ π} = Iic π from rfl, frontier_Iic] at ht
        rw [mem_singleton_iff.1 ht, closingProfile_pi, hν1, (hβ i).2]
      · exact (hfc i).comp ((hνc i).comp
          (contDiff_closingProfile (k := ⊤)).continuous).continuousOn
          fun t _ => (hν i _ (closingProfile_mem t)).1
      · exact ((contDiff_const.sub (contDiff_id.mul contDiff_const)).comp
          (contDiff_closingProfile (k := ⊤))).continuous.continuousOn
    · rw [if_neg (by linarith [Real.pi_pos]), if_pos Real.pi_pos.le, closingProfile_two_pi,
        closingProfile_zero, hν0, (hβ i).1]
    · dsimp only [G, closingCurve]
      by_cases htπ : t ≤ π
      · rw [if_pos htπ, if_pos (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 htπ)]
        exact (hν i _ (closingProfile_mem t)).2
      · rw [if_neg htπ]
        rcases ht.2.eq_or_lt with rfl | ht2
        · rw [Real.sin_two_pi, if_pos le_rfl, closingProfile_two_pi, (hβ i).1]
          exact (hends i 1).1
        · rw [if_neg]
          have := Real.sin_pos_of_pos_of_lt_pi (x := t - π) (by linarith) (by linarith)
          rw [Real.sin_sub_pi] at this
          linarith
  -- at the time `0` the two strands lie in the plane
  have hflat : ∀ i, (∀ s ∈ Icc (0 : ℝ) 1, (T.arc i s).2.1 = 0) → ∀ t, (G 0 i t).2.1 = 0 := by
    intro i hy t
    have hβ0 : ∀ a ∈ Ioo (0 : ℝ) 1, (P i (β i a)).2.1 = 0 := fun a ha =>
      (hout i _ (hβmem i a ha)).1
    obtain ⟨hφ, e0, e1, he⟩ := h0.2.2.1 i
    have hk : k i = σ i := by
      refine ((F 0).arc_injective _ _ 0 (left_mem_Icc.2 zero_le_one) 0
        (left_mem_Icc.2 zero_le_one) ?_).1
      rw [(hends i 0).1, hPp i, hPT i 0 (left_mem_Icc.2 zero_le_one), hnum i,
        he 0 (left_mem_Icc.2 zero_le_one), e0]
    have hy' : ∀ a ∈ Icc (0 : ℝ) 1, ((F 0).arc (k i) a).2.1 = 0 := fun a ha => by
      rw [hk, he a ha]
      exact hy _ (hφ.mem_Icc e0 e1 ha)
    dsimp only [G, closingCurve]
    split_ifs
    · exact hy' _ (closingProfile_mem t)
    · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (closingProfile_mem t) with h | h | h
      · rw [h, (hβ i).1, ← (hends i 0).1]
        exact hy' 0 (left_mem_Icc.2 zero_le_one)
      · rw [h, (hβ i).2, ← (hends i 0).2]
        exact hy' 1 (right_mem_Icc.2 zero_le_one)
      · exact hβ0 _ h
  have hPG : ∀ s t, P j s ≠ G 1 i t := fun s t he => by
    dsimp only [G, closingCurve] at he
    split_ifs at he
    · rw [(hν i _ (closingProfile_mem t)).2] at he
      exact hPne hij.symm _ _ he
    · exact hPne hij.symm _ _ he
  calc gaussLinking (2 * π) (P i) (P j)
      = gaussLinking (2 * π) (G 1 i) (P j) := (hG1K i _ (hPd1 j) (hPp j) (hPne hij)).symm
    _ = gaussLinking (2 * π) (P j) (G 1 i) :=
        gaussLinking_symm Real.two_pi_pos.le (hG1 1 i) (hPd1 j) fun s t he => hPG t s he.symm
    _ = gaussLinking (2 * π) (G 1 j) (G 1 i) := (hG1K j _ (hG1 1 i) (hGp 1 i) hPG).symm
    _ = gaussLinking (2 * π) (G 0 j) (G 0 i) :=
        gaussLinking_eq_of_smooth_family (g₁ := fun u => G u j) (g₂ := fun u => G u i)
          ((hG j).of_le (WithTop.coe_le_coe.2 le_top)) ((hG i).of_le (WithTop.coe_le_coe.2 le_top))
          (fun u => hGp u j) (fun u => hGp u i) (hGne hij.symm) 1 0
    _ = 0 := gaussLinking_eq_zero_of_snd_fst_eq_zero (hflat j hj) (hflat i hi) _

/-- **String links in the plane of projection close to unlinked curves.**  If the strands of a
string link lie in the plane `y = 0`, then the linking numbers of every closure of it vanish. -/
theorem ClosesTo.linkingNumber_eq_zero_of_coplanar {n : ℕ} {T : TangleB n 0}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : T.ClosesTo L)
    (hy : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (T.arc i s).2.1 = 0) (i j : Fin n) :
    L.linkingNumber i j = 0 :=
  h.linkingNumber_eq_zero_of_coplanar_pair (hy i) (hy j)

end TangleB

end
