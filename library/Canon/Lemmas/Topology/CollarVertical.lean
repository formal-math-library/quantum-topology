import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Vertical coordinates on a collar of circles

On a collar `((u, v), t)` of a torus made of the circles of the coordinate `v`, a circle valued
function that is bijective on the circles over one end agrees, up to sign and up to a power of `u`,
with `v * exp D` for a continuous real function `D` with `x ↦ x + D` increasing.  The mixtures of
such functions with `0` are again of this kind, so two such functions at the two ends extend,
normalised, to one vertical coordinate on the whole collar.

## Main results

* `CollarVertical.exists_shift`: the real function of one end.
* `CollarVertical.exists_homeomorph`: the coordinate of the collar with prescribed ends.
-/

open Set Function Topology
open scoped Real

namespace CollarVertical

/-- A self map of the circle with an increasing lift that moves on by a turn with the argument is
bijective. -/
theorem bijective_of_strictMono_lift {f : Circle → Circle} {H : ℝ → ℝ} (hH : Continuous H)
    (hm : StrictMono H) (hper : ∀ (x : ℝ) (n : ℤ), H (x + n * (2 * π)) = H x + n * (2 * π))
    (hf : ∀ x, f (Circle.exp x) = Circle.exp (H x)) : Bijective f := by
  constructor
  · intro v v' h
    rw [← Circle.exp_arg v, ← Circle.exp_arg v'] at h ⊢
    rw [hf, hf, Circle.exp_eq_exp] at h
    obtain ⟨n, hn⟩ := h
    exact Circle.exp_eq_exp.2 ⟨n, hm.injective (hn.trans (hper _ n).symm)⟩
  · intro w
    have h2 : (0 : ℝ) < 2 * π := by positivity
    have hy := toIcoMod_mem_Ico h2 (H 0) (Complex.arg w)
    have hy' : toIcoMod h2 (H 0) (Complex.arg w) ∈ Icc (H 0) (H (2 * π)) :=
      ⟨hy.1, hy.2.le.trans (le_of_eq (by simpa using (hper 0 1).symm))⟩
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc h2.le hH.continuousOn hy'
    refine ⟨Circle.exp x, ?_⟩
    rw [hf, hx, toIcoMod, zsmul_eq_mul, Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one,
      Circle.exp_arg]

/-- A function that is bijective on the circles below a level is the vertical coordinate, moved
by a real function and normalised by a sign and a power of `u`. -/
theorem exists_shift {τ : ℝ} {F : (Circle × Circle) × ℝ → Circle}
    (hF : ContinuousOn F {p | p.2 < τ})
    (hbij : ∀ u t, t < τ → Bijective fun v => F ((u, v), t)) :
    ∃ (ε k : ℤ) (D : (Circle × Circle) × ℝ → ℝ), (ε = 1 ∨ ε = -1) ∧
      ContinuousOn D {p | p.2 < τ} ∧
      (∀ p, p.2 < τ → p.1.2 * Circle.exp (D p) = F p ^ ε * p.1.1 ^ k) ∧
      ∀ u t, t < τ → StrictMono fun x => x + D ((u, Circle.exp x), t) := by
  let E : ℝ × ℝ × ℝ → (Circle × Circle) × ℝ :=
    fun z => ((Circle.exp z.2.1, Circle.exp z.2.2), τ - Real.exp z.1)
  have hEc : Continuous E := by fun_prop
  have hE : ∀ z, E z ∈ {p : (Circle × Circle) × ℝ | p.2 < τ} := fun z => by
    simp [E, Real.exp_pos]
  have hf : Continuous fun z => F (E z) := hF.comp_continuous hEc hE
  obtain ⟨G, ⟨-, hG'⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨_, hf⟩ : C(ℝ × ℝ × ℝ, Circle)) (0, 0, 0) _ (Circle.exp_arg (F (E (0, 0, 0))))
  have hG : ∀ z, Circle.exp (G z) = F (E z) := congrFun hG'
  obtain ⟨k, hk⟩ := Circle.exists_int_of_exp_eq
    (F := fun z => G (z.1, z.2.1 + 2 * π, z.2.2)) (G := G) (by fun_prop) G.continuous fun z => by
      simp only [hG, E, Circle.exp_add, Circle.exp_two_pi, mul_one]
  obtain ⟨ε, hε⟩ := Circle.exists_int_of_exp_eq
    (F := fun z => G (z.1, z.2.1, z.2.2 + 2 * π)) (G := G) (by fun_prop) G.continuous fun z => by
      simp only [hG, E, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hfib : ∀ σ s, Bijective fun v => F ((Circle.exp s, v), τ - Real.exp σ) :=
    fun σ s => hbij _ _ (sub_lt_self _ (Real.exp_pos σ))
  have hε1 : ε = 1 ∨ ε = -1 := by
    have hc : Continuous fun v => F ((Circle.exp 0, v), τ - Real.exp 0) :=
      hF.comp_continuous (by fun_prop) fun v => sub_lt_self _ (Real.exp_pos 0)
    let h := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hfib 0 0)) hc
    rw [← Circle.degree_eq_of_lift (f := (h : C(Circle, Circle))) (F := fun x => G (0, 0, x))
      (by fun_prop) (fun x => hG _) (t := 0) (hε (0, 0, 0))]
    exact Circle.degree_homeomorph h
  have hεε : (ε : ℝ) * ε = 1 := by rcases hε1 with rfl | rfl <;> simp
  let H : ℝ × ℝ × ℝ → ℝ := fun z => ε * (G z - k * z.2.1)
  have hHc : Continuous H := by fun_prop
  have hH : ∀ z (m n : ℤ), H (z.1, z.2.1 + m * (2 * π), z.2.2 + n * (2 * π)) =
      H z + n * (2 * π) := fun z m n => by
    have h1 : Periodic (fun s => H (z.1, s, z.2.2 + n * (2 * π))) (2 * π) := fun s => by
      have := hk (z.1, s, z.2.2 + n * (2 * π))
      simp only [H] at this ⊢
      rw [this]; ring
    have h2 : Periodic (fun x => H (z.1, z.2.1, x) - x) (2 * π) := fun x => by
      have := hε (z.1, z.2.1, x)
      simp only [H] at this ⊢
      rw [this]
      linear_combination (2 * π) * hεε
    rw [show H (z.1, z.2.1 + m * (2 * π), z.2.2 + n * (2 * π)) =
      H (z.1, z.2.1, z.2.2 + n * (2 * π)) from h1.int_mul m z.2.1]
    linear_combination h2.int_mul n z.2.2
  have hHexp : ∀ z, Circle.exp (H z) = F (E z) ^ ε * Circle.exp z.2.1 ^ (-(ε * k)) := fun z => by
    rw [← hG, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add]
    simp only [H]
    congr 1
    push_cast
    ring
  have hmono : ∀ σ s, StrictMono fun x => H (σ, s, x) := by
    intro σ s
    have hc : Continuous fun x => H (σ, s, x) := by fun_prop
    refine (hc.strictMono_of_inj fun x y h => ?_).resolve_right fun ha => ?_
    · have hGxy : G (σ, s, x) = G (σ, s, y) := by
        simp only [H] at h
        linear_combination (ε : ℝ) * h - (G (σ, s, x) - G (σ, s, y)) * hεε
      have h1 : F ((Circle.exp s, Circle.exp x), τ - Real.exp σ) =
          F ((Circle.exp s, Circle.exp y), τ - Real.exp σ) := by
        rw [show F _ = _ from (hG (σ, s, x)).symm, show F _ = _ from (hG (σ, s, y)).symm, hGxy]
      obtain ⟨n, rfl⟩ := Circle.exp_eq_exp.1 ((hfib σ s).1 h1)
      have h3 := hH (σ, s, y) 0 n
      simp only [Int.cast_zero, zero_mul, add_zero] at h3
      linarith
    · have h1 := hH (σ, s, 0) 0 1
      simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_one, one_mul, zero_add] at h1
      linarith [ha (show (0 : ℝ) < 2 * π by positivity), Real.pi_pos]
  let D : (Circle × Circle) × ℝ → ℝ := fun p =>
    H (Real.log (τ - p.2), Complex.arg p.1.1, Complex.arg p.1.2) - Complex.arg p.1.2
  have hD : ∀ z, D (E z) = H z - z.2.2 := fun z => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp z.2.1))
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp z.2.2))
    simp only [D, E, sub_sub_cancel, Real.log_exp]
    rw [hm, hn, hH]
    ring
  have hrange : ∀ p : (Circle × Circle) × ℝ, p.2 < τ → ∀ x : ℝ,
      E (Real.log (τ - p.2), Complex.arg p.1.1, x) = ((p.1.1, Circle.exp x), p.2) :=
        fun p hp x => by
    simp [E, Circle.exp_arg, Real.exp_log (sub_pos.2 hp)]
  refine ⟨ε, -(ε * k), D, hε1, ?_, fun p hp => ?_, fun u t ht => ?_⟩
  · refine (continuousOn_open_iff (isOpen_lt continuous_snd continuous_const)).2 fun W hW => ?_
    have hEo : IsOpenMap E := by
      have hσ : IsOpenMap fun σ : ℝ => τ - Real.exp σ :=
        (Homeomorph.subLeft τ).isOpenMap.comp Real.isOpenEmbedding_exp.isOpenMap
      exact (Homeomorph.prodComm ℝ (Circle × Circle)).isOpenMap.comp (hσ.prodMap
        (Circle.isCoveringMap_exp.isOpenMap.prodMap Circle.isCoveringMap_exp.isOpenMap))
    convert hEo _ (hW.preimage (hHc.sub (by fun_prop : Continuous fun z : ℝ × ℝ × ℝ => z.2.2)))
      using 1
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_image]
    constructor
    · rintro ⟨hp, hpW⟩
      exact ⟨(Real.log (τ - p.2), Complex.arg p.1.1, Complex.arg p.1.2), hpW,
        by rw [hrange p hp, Circle.exp_arg]⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hE z, by rwa [hD]⟩
  · simp only [D, Circle.exp_sub, hHexp, hrange p hp, Circle.exp_arg]
    exact mul_div_cancel _ _
  · have hz : ∀ x, D ((u, Circle.exp x), t) =
        H (Real.log (τ - t), Complex.arg u, x) - x := fun x => by
      rw [← hD, hrange ((u, Circle.exp x), t) ht]
    intro x y hxy
    simp only [hz, add_sub_cancel]
    exact hmono _ _ hxy

/-- Two functions that are bijective on the circles over the two ends extend, normalised by signs
and powers of `u`, to a vertical coordinate of the whole collar. -/
theorem exists_homeomorph {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) {F₀ F₁ : (Circle × Circle) × ℝ → Circle}
    (h₀ : ContinuousOn F₀ {p | p.2 < τ₀})
    (hb₀ : ∀ u t, t < τ₀ → Bijective fun v => F₀ ((u, v), t))
    (h₁ : ContinuousOn F₁ {p | τ₁ < p.2})
    (hb₁ : ∀ u t, τ₁ < t → Bijective fun v => F₁ ((u, v), t)) :
    ∃ (Φ : (Circle × Circle) × ℝ ≃ₜ (Circle × Circle) × ℝ) (ε₀ k₀ ε₁ k₁ : ℤ),
      (ε₀ = 1 ∨ ε₀ = -1) ∧ (ε₁ = 1 ∨ ε₁ = -1) ∧
      (∀ p, (Φ p).1.1 = p.1.1 ∧ (Φ p).2 = p.2) ∧
      (∀ p, p.2 ≤ τ₀ - 2 → (Φ p).1.2 = F₀ p ^ ε₀ * p.1.1 ^ k₀) ∧
      ∀ p, τ₁ + 2 ≤ p.2 → (Φ p).1.2 = F₁ p ^ ε₁ * p.1.1 ^ k₁ := by
  obtain ⟨ε₀, k₀, D₀, hε₀, hD₀, he₀, hm₀⟩ := exists_shift h₀ hb₀
  obtain ⟨ε₁, k₁, D₁, hε₁, hD₁, he₁, hm₁⟩ := exists_shift (τ := -τ₁)
    (F := fun p => F₁ (p.1, -p.2))
    (h₁.comp (by fun_prop) fun p (hp : p.2 < -τ₁) => show τ₁ < -p.2 by linarith)
    fun u t ht => hb₁ u (-t) (by linarith)
  let lam₀ : ℝ → ℝ := fun t => max 0 (min 1 (τ₀ - 1 - t))
  let lam₁ : ℝ → ℝ := fun t => max 0 (min 1 (t - τ₁ - 1))
  let A₀ : (Circle × Circle) × ℝ → ℝ := fun p => if p.2 < τ₀ then lam₀ p.2 * D₀ p else 0
  let A₁ : (Circle × Circle) × ℝ → ℝ := fun p =>
    if τ₁ < p.2 then lam₁ p.2 * D₁ (p.1, -p.2) else 0
  have hA₀ : Continuous A₀ := continuous_iff_continuousAt.2 fun p => by
    rcases lt_or_ge p.2 τ₀ with h | h
    · have ho : IsOpen {q : (Circle × Circle) × ℝ | q.2 < τ₀} :=
        isOpen_lt continuous_snd continuous_const
      exact (((show Continuous fun q : (Circle × Circle) × ℝ => lam₀ q.2 by fun_prop
        ).continuousOn.mul
        hD₀).congr fun q hq => if_pos hq).continuousAt (ho.mem_nhds h)
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
        (show τ₀ - 1 < p.2 by linarith)] with q hq
      simp only [A₀, lam₀]
      split_ifs
      · rw [max_eq_left (by simp [le_of_lt (show τ₀ - 1 < q.2 from hq)]), zero_mul]
      · rfl
  have hA₁ : Continuous A₁ := continuous_iff_continuousAt.2 fun p => by
    rcases lt_or_ge τ₁ p.2 with h | h
    · have ho : IsOpen {q : (Circle × Circle) × ℝ | τ₁ < q.2} :=
        isOpen_lt continuous_const continuous_snd
      exact (((show Continuous fun q : (Circle × Circle) × ℝ => lam₁ q.2 by fun_prop
        ).continuousOn.mul
        (hD₁.comp (by fun_prop) fun q (hq : τ₁ < q.2) => show -q.2 < -τ₁ by linarith)).congr
          fun q hq => if_pos hq).continuousAt (ho.mem_nhds h)
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
        (show p.2 < τ₁ + 1 by linarith)] with q hq
      simp only [A₁, lam₁]
      split_ifs
      · rw [max_eq_left ((min_le_right _ _).trans (by linarith [show q.2 < τ₁ + 1 from hq])),
          zero_mul]
      · rfl
  let Φ : (Circle × Circle) × ℝ → (Circle × Circle) × ℝ :=
    fun p => ((p.1.1, p.1.2 * Circle.exp (A₀ p + A₁ p)), p.2)
  have hΦc : Continuous Φ := by fun_prop
  have hfib : ∀ u t, Bijective fun v => v * Circle.exp (A₀ ((u, v), t) + A₁ ((u, v), t)) := by
    intro u t
    refine bijective_of_strictMono_lift
      (H := fun x => x + (A₀ ((u, Circle.exp x), t) + A₁ ((u, Circle.exp x), t))) (by fun_prop)
      ?_ (fun x n => ?_) fun x => (Circle.exp_add _ _).symm
    · have hmix : ∀ (c : ℝ) (g : ℝ → ℝ), 0 ≤ c → c ≤ 1 → StrictMono (fun x => x + g x) →
          StrictMono fun x => x + c * g x := by
        intro c g hc hc' hg x y hxy
        have := hg hxy
        rcases hc.lt_or_eq with h | h
        · nlinarith
        · simp [← h, hxy]
      simp only [A₀, A₁]
      rcases lt_or_ge t τ₀ with h | h
      · simp only [if_pos h, if_neg (show ¬ τ₁ < t by linarith), add_zero]
        exact hmix _ _ (le_max_left _ _) (max_le zero_le_one (min_le_left _ _)) (hm₀ u t h)
      · simp only [if_neg h.not_gt, zero_add]
        split_ifs with h'
        · exact hmix _ _ (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))
            (hm₁ u (-t) (by linarith))
        · exact fun x y hxy => by simpa using hxy
    · simp only [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
      ring
  have hΦb : Bijective Φ := by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · obtain ⟨⟨u, v⟩, t⟩ := p
      obtain ⟨⟨u', v'⟩, t'⟩ := q
      simp only [Φ, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, h⟩, rfl⟩ := h
      rw [(hfib u t).1 h]
    · obtain ⟨v, hv⟩ := (hfib q.1.1 q.2).2 q.1.2
      exact ⟨((q.1.1, v), q.2), Prod.ext (Prod.ext rfl hv) rfl⟩
  have hΦp : IsProperMap Φ := isProperMap_iff_isCompact_preimage.2 ⟨hΦc, fun K hK =>
    ((isCompact_univ (X := Circle × Circle)).prod (hK.image continuous_snd)).of_isClosed_subset
      (hK.isClosed.preimage hΦc) fun p hp => ⟨mem_univ _, Φ p, hp, rfl⟩⟩
  refine ⟨(Equiv.ofBijective Φ hΦb).toHomeomorphOfContinuousClosed hΦc hΦp.isClosedMap,
    ε₀, k₀, ε₁, k₁, hε₀, hε₁, fun p => ⟨rfl, rfl⟩, fun p hp => ?_, fun p hp => ?_⟩
  · show p.1.2 * Circle.exp (A₀ p + A₁ p) = _
    rw [← he₀ p (by linarith)]
    simp only [A₀, A₁, if_pos (show p.2 < τ₀ by linarith), if_neg (show ¬ τ₁ < p.2 by linarith),
      lam₀, min_eq_left (show (1 : ℝ) ≤ τ₀ - 1 - p.2 by linarith), max_eq_right zero_le_one,
      one_mul, add_zero]
  · show p.1.2 * Circle.exp (A₀ p + A₁ p) = _
    have h := he₁ (p.1, -p.2) (by simp only; linarith)
    simp only [neg_neg] at h
    rw [← h]
    simp only [A₀, A₁, if_neg (show ¬ p.2 < τ₀ by linarith), if_pos (show τ₁ < p.2 by linarith),
      lam₁, min_eq_left (show (1 : ℝ) ≤ p.2 - τ₁ - 1 by linarith), max_eq_right zero_le_one,
      one_mul, zero_add]

end CollarVertical
