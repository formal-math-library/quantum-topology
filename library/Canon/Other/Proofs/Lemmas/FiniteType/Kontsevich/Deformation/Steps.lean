import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.Openness
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.Reparam
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.ValueMotion
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Small steps along a deformation through Morse curves

A member of a deformation close to a given one is taken to it in three steps: a change of
parameter moves its critical parameters to the old ones, an affine motion of the critical values
moves those to the old ones, and a straight segment with constant critical parameters and values
finishes. So the integral is locally constant along the deformation.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.Kontsevich

open FiniteType

variable {n : ℕ}

/-- A smooth function of a parameter vector and a parameter gives a family that is continuous with
two derivatives. -/
lemma IsC2Family.of_contDiff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : Fin n → V × ℝ → EuclideanSpace ℝ (Fin 3)) (hF : ∀ i, ContDiff ℝ ∞ (F i)) (S : Set V)
    (hper : ∀ x ∈ S, ∀ i, Periodic (fun s => F i (x, s)) 1) :
    IsC2Family fun (x : S) i s => F i ((x : V), s) := by
  have hd : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V × ℝ → E),
      ContDiff ℝ ∞ f → ∀ x s, deriv (fun t => f (x, t)) s = fderiv ℝ f (x, s) (0, 1) :=
    fun f hf x s => ((hf.differentiable (by simp) (x, s)).hasFDerivAt.comp_hasDerivAt s
      ((HasDerivAt.prodMk (hasDerivAt_const s x) (hasDerivAt_id' s)) :
        HasDerivAt (fun t => (x, t)) ((0 : _), (1 : ℝ)) s)).deriv
  have hd' : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V × ℝ → E),
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p : V × ℝ => fderiv ℝ f p (0, 1) :=
    fun f hf => (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hval : Continuous fun p : S × ℝ => ((p.1 : V), p.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hh : ∀ i, ContDiff ℝ ∞ fun p => F i p 2 := fun i => contDiff_euclidean.1 (hF i) 2
  refine ⟨fun x i => (hF i).comp (contDiff_const.prodMk contDiff_id), fun x => hper x x.2,
    fun i => (hF i).continuous.comp hval, fun i => ?_, fun i => ?_⟩
  · simp_rw [hd (F i) (hF i)]
    exact (hd' _ (hF i)).continuous.comp hval
  · have e : ∀ x : V, deriv (height ∘ fun s => F i (x, s)) =
        fun s => fderiv ℝ (fun p => F i p 2) (x, s) (0, 1) := fun x =>
      funext fun s => hd (fun p => F i p 2) (hh i) x s
    simp_rw [e, hd _ (hd' _ (hh i))]
    exact (hd' _ (hd' _ (hh i))).continuous.comp hval

/-- For finitely many parameters in one period there is around each a periodic bump that is one
nearby and zero near the others. -/
lemma exists_parameterBump {C : Finset ℝ} (hC : ∀ c ∈ C, c ∈ Ico (0 : ℝ) 1) {e : ℝ} (he : e ∈ C) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ Periodic ρ 1 ∧ (∀ᶠ s in 𝓝 e, ρ s = 1) ∧
      ∀ c ∈ C, c ≠ e → ∀ᶠ s in 𝓝 c, ρ s = 0 := by
  classical
  set g : ℝ → ℝ := fun s => Real.cos (2 * Real.pi * (s - e)) with hg
  set D := insert (-1 : ℝ) ((C.erase e).image g)
  set M := D.max' ⟨_, Finset.mem_insert_self _ _⟩
  have hM : M < 1 := (Finset.max'_lt_iff _ _).2 fun y hy => by
    rcases Finset.mem_insert.1 hy with rfl | hy
    · norm_num
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hne, hc⟩ := Finset.mem_erase.1 hc
    refine (Real.cos_le_one _).lt_of_ne fun h => hne ?_
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h
    have hk' : c - e = k := mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [← hk]; ring)
    have h1 := hC c hc
    have h2 := hC e he
    have hb : -1 < (k : ℝ) ∧ (k : ℝ) < 1 := ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    have : k = 0 := by
      obtain ⟨a, b⟩ := hb
      norm_cast at a b
      omega
    rw [this] at hk'
    simpa [sub_eq_zero] using hk'
  set A := (3 + M) / 4
  set B := (1 + M) / 2
  have hcont : Continuous g := by fun_prop
  refine ⟨fun s => Real.smoothTransition ((g s - B) / (A - B)),
    Real.smoothTransition.contDiff.comp (by fun_prop), fun s => ?_, ?_, fun c hc hne => ?_⟩
  · simp only [hg, show 2 * Real.pi * (s + 1 - e) = 2 * Real.pi * (s - e) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  · filter_upwards [hcont.continuousAt.eventually_const_lt
      (show A < g e by simp [g, A]; linarith)] with s hs
    exact Real.smoothTransition.one_of_one_le ((one_le_div (by simp [A, B]; linarith)).2
      (by linarith))
  · have hgc : g c ≤ M :=
      Finset.le_max' D _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem g (Finset.mem_erase.2 ⟨hne, hc⟩)))
    filter_upwards [hcont.continuousAt.eventually_lt_const
      (show g c < B by simp only [B]; linarith)] with s hs
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by simp [A, B]; linarith))

variable {P : Finset (Fin n × ℝ)}

/-- The combination of the bumps around the parameters on the `i`-th curve with coefficients
`q`. -/
def bumpShift (ρ : P → ℝ → ℝ) (q : P → ℝ) (i : Fin n) (s : ℝ) : ℝ :=
  ∑ p : P, (if p.1.1 = i then q p else 0) * ρ p s

/-- It is smooth in the coefficients and the parameter. -/
lemma contDiff_bumpShift {ρ : P → ℝ → ℝ} (hρ : ∀ p, ContDiff ℝ ∞ (ρ p)) (i : Fin n) :
    ContDiff ℝ ∞ fun x : (P → ℝ) × ℝ => bumpShift ρ x.1 i x.2 := by
  refine ContDiff.sum fun p _ => ?_
  by_cases h : p.1.1 = i
  · simp only [if_pos h]
    exact ((contDiff_apply ℝ ℝ p).comp contDiff_fst).mul ((hρ p).comp contDiff_snd)
  · simp only [if_neg h, zero_mul]
    exact contDiff_const

/-- Near a parameter it is constant, equal to the coefficient there. -/
lemma eventually_bumpShift_eq {ρ : P → ℝ → ℝ} (h1 : ∀ p : P, ∀ᶠ s in 𝓝 p.1.2, ρ p s = 1)
    (h0 : ∀ p p' : P, p.1.1 = p'.1.1 → p ≠ p' → ∀ᶠ s in 𝓝 p'.1.2, ρ p s = 0)
    (q : P → ℝ) (p : P) : ∀ᶠ s in 𝓝 p.1.2, bumpShift ρ q p.1.1 s = q p := by
  have h : ∀ᶠ s in 𝓝 p.1.2, ∀ p' : P, p'.1.1 = p.1.1 → p' ≠ p → ρ p' s = 0 :=
    eventually_all.2 fun p' => by
      by_cases hp : p'.1.1 = p.1.1 ∧ p' ≠ p
      · filter_upwards [h0 p' p hp.1 hp.2] with s hs using fun _ _ => hs
      · exact .of_forall fun s ha hb => absurd ⟨ha, hb⟩ hp
  filter_upwards [h, h1 p] with s hs hs1
  rw [bumpShift, Finset.sum_eq_single p (fun p' _ hne => ?_) (by simp), if_pos rfl, hs1, mul_one]
  by_cases hp : p'.1.1 = p.1.1
  · rw [hs p' hp hne, mul_zero]
  · rw [if_neg hp, zero_mul]

/-- The integral is constant along a deformation through Morse curves, given existence, constancy
along families with constant critical values, and continuity along families with constant critical
parameters. -/
theorem hasIntegral_of_morseDeformation_of_steps
    (hex : ∀ γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3), IsMorseCurves γ → ∃ Z, HasIntegral γ Z)
    (hI : ∀ H : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ i, ContDiff ℝ ∞ (uncurry (H i))) →
      (∀ u ∈ Icc (0 : ℝ) 1, IsMorseCurves fun i => H i u) →
      (∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s,
        deriv (height ∘ H i u) s = 0 ↔ deriv (height ∘ H i 0) s = 0) →
      (∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s,
        deriv (height ∘ H i 0) s = 0 → height (H i u s) = height (H i 0 s)) →
      ∀ Z, HasIntegral (fun i => H i 0) Z → HasIntegral (fun i => H i 1) Z)
    (hcont : ∀ H : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ i, ContDiff ℝ ∞ (uncurry (H i))) →
      (∀ u ∈ Icc (0 : ℝ) 1, IsMorseCurves fun i => H i u) →
      (∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s,
        deriv (height ∘ H i u) s = 0 ↔ deriv (height ∘ H i 0) s = 0) →
      ∀ Z : ℝ → ∀ m, ChordSpace ℂ (Skeleton.circles n) m,
        (∀ u ∈ Icc (0 : ℝ) 1, HasIntegral (fun i => H i u) (Z u)) →
        ∀ (m : ℕ) (φ : ChordSpace ℂ (Skeleton.circles n) m →ₗ[ℂ] ℂ),
          ContinuousOn (fun u => φ (Z u m)) (Icc 0 1))
    {γ γ' : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (h : MorseDeformation γ γ')
    {Z : ∀ m, ChordSpace ℂ (Skeleton.circles n) m} (hZ : HasIntegral γ Z) : HasIntegral γ' Z := by
  classical
  obtain ⟨H, hH, hM, he⟩ := h
  choose! W hW using fun u (hu : u ∈ Icc (0 : ℝ) 1) => hex _ (hM u hu)
  suffices hloc : ∀ u₀ ∈ Icc (0 : ℝ) 1, ∀ᶠ u in 𝓝[Icc 0 1] u₀, W u = W u₀ by
    have hl : IsLocallyConstant fun u : Icc (0 : ℝ) 1 => W u :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun u => by
        have := hloc u u.2
        rw [← map_nhds_subtype_val u, eventually_map] at this
        exact this
    have hpre : PreconnectedSpace (Icc (0 : ℝ) 1) :=
      Subtype.preconnectedSpace isPreconnected_Icc
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have e : W 1 = Z := by
      rw [show W 1 = W 0 from hl.apply_eq_of_preconnectedSpace ⟨1, h11⟩ ⟨0, h01⟩]
      refine (hW 0 h01).unique ?_
      simpa only [(he _).1] using hZ
    have := hW 1 h11
    rw [e] at this
    simpa only [(he _).2] using this
  intro u₀ hu₀
  have hsm : ∀ u i, ContDiff ℝ ∞ (H i u) := fun u i =>
    (hH i).comp (contDiff_const.prodMk contDiff_id)
  set γ₀ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun i => H i u₀ with hγ₀
  have hM₀ : IsMorseCurves γ₀ := hM u₀ hu₀
  -- the critical parameters and the bumps around them
  set P := hM₀.finite_criticalPairs.toFinset
  have hPmem : ∀ p, p ∈ P ↔ p.2 ∈ Ico (0 : ℝ) 1 ∧ deriv (height ∘ γ₀ p.1) p.2 = 0 :=
    fun p => Set.Finite.mem_toFinset _
  have hbump : ∀ p : P, ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ Periodic ρ 1 ∧
      (∀ᶠ s in 𝓝 p.1.2, ρ s = 1) ∧ ∀ p' : P, p.1.1 = p'.1.1 → p ≠ p' →
        ∀ᶠ s in 𝓝 p'.1.2, ρ s = 0 := fun p => by
    obtain ⟨ρ, h1, h2, h3, h4⟩ := exists_parameterBump
      (C := (P.filter fun x => x.1 = p.1.1).image Prod.snd) (e := p.1.2) (fun c hc => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
        exact ((hPmem x).1 (Finset.mem_filter.1 hx).1).1)
      (Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨p.2, rfl⟩, rfl⟩)
    exact ⟨ρ, h1, h2, h3, fun p' hi hne => h4 _
      (Finset.mem_image.2 ⟨p', Finset.mem_filter.2 ⟨p'.2, hi.symm⟩, rfl⟩)
      fun e => hne (Subtype.ext (Prod.ext hi e.symm))⟩
  choose ρ hρ hρper hρ1 hρ0 using hbump
  have hshift := eventually_bumpShift_eq hρ1 hρ0
  have hshper : ∀ q i, Periodic (bumpShift ρ q i) 1 := fun q i s => by
    simp only [bumpShift, hρper _ s]
  let ez : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  -- the members: base, parameters moved by `q`, heights moved by `a`, segment parameter `U`
  let F : Fin n → (ℝ × (P → ℝ) × (P → ℝ) × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3) := fun i x =>
    (1 - x.1.2.2.2) • γ₀ i x.2 + x.1.2.2.2 •
      (H i x.1.1 (x.2 + bumpShift ρ x.1.2.1 i x.2) + bumpShift ρ x.1.2.2.1 i x.2 • ez)
  have hF : ∀ i, ContDiff ℝ ∞ (F i) := fun i => by
    have hU : ContDiff ℝ ∞ fun x : (ℝ × (P → ℝ) × (P → ℝ) × ℝ) × ℝ => x.1.2.2.2 :=
      contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
    have hq : ContDiff ℝ ∞ fun x : (ℝ × (P → ℝ) × (P → ℝ) × ℝ) × ℝ =>
        bumpShift ρ x.1.2.1 i x.2 :=
      (contDiff_bumpShift hρ i).comp
        ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd)
    have ha : ContDiff ℝ ∞ fun x : (ℝ × (P → ℝ) × (P → ℝ) × ℝ) × ℝ =>
        bumpShift ρ x.1.2.2.1 i x.2 :=
      (contDiff_bumpShift hρ i).comp
        ((contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).prodMk
          contDiff_snd)
    exact ((contDiff_const.sub hU).smul ((hsm u₀ i).comp contDiff_snd)).add
      (hU.smul (((hH i).comp ((contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.add hq))).add (ha.smul contDiff_const)))
  let S : Set (ℝ × (P → ℝ) × (P → ℝ) × ℝ) := {x | x.1 ∈ Icc (0 : ℝ) 1 ∧
    ∀ p : P, deriv (height ∘ H p.1.1 x.1) (p.1.2 + x.2.1 p) = 0}
  have hper : ∀ x ∈ S, ∀ i, Periodic (fun s => F i (x, s)) 1 := fun x hx i s => by
    simp only [F, hγ₀]
    rw [hshper _ i s, hshper _ i s, (hM u₀ hu₀).periodic i s,
      show s + 1 + bumpShift ρ x.2.1 i s = s + bumpShift ρ x.2.1 i s + 1 by ring,
      (hM x.1 hx.1).periodic i _]
  have hC2 := IsC2Family.of_contDiff F hF S hper
  have hheight : ∀ x i s, height (F i (x, s)) = (1 - x.2.2.2) * height (γ₀ i s) + x.2.2.2 *
      (height (H i x.1 (s + bumpShift ρ x.2.1 i s)) + bumpShift ρ x.2.2.1 i s) := fun x i s => by
    simp [F, height, ez]
    ring
  -- the old critical parameters stay critical
  have hfix : ∀ x : S, ∀ i s, deriv (height ∘ γ₀ i) s = 0 →
      deriv (height ∘ fun t => F i ((x : ℝ × (P → ℝ) × (P → ℝ) × ℝ), t)) s = 0 := by
    intro x i s h0
    have e := hC2.critical_add_int x i (Int.fract s) ⌊s⌋
    rw [Int.fract_add_floor] at e
    rw [e]
    have hp : (i, Int.fract s) ∈ P := (hPmem _).2 ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, by
      have := (periodic_deriv ((hM₀.periodic i).comp height)).sub_int_mul_eq (x := s) ⌊s⌋
      rw [mul_one] at this
      exact this.trans h0⟩
    have h0' : deriv (height ∘ γ₀ i) (Int.fract s) = 0 := ((hPmem _).1 hp).2
    have hd₀ := ((contDiff_euclidean.1 (hM₀.smooth i) 2).differentiable (by simp)
      (Int.fract s)).hasDerivAt
    have hd₁ : HasDerivAt (height ∘ H i (x : ℝ × (P → ℝ) × (P → ℝ) × ℝ).1) 0
        (Int.fract s + (x : ℝ × (P → ℝ) × (P → ℝ) × ℝ).2.1 ⟨_, hp⟩) := by
      have := ((contDiff_euclidean.1 (hsm (x : ℝ × (P → ℝ) × (P → ℝ) × ℝ).1 i) 2).differentiable
        (by simp) (Int.fract s + (x : ℝ × (P → ℝ) × (P → ℝ) × ℝ).2.1 ⟨_, hp⟩)).hasDerivAt
      rwa [show deriv (fun t => H i (x : ℝ × (P → ℝ) × (P → ℝ) × ℝ).1 t 2) _ = 0 from
        x.2.2 ⟨_, hp⟩] at this
    rw [show deriv (fun t => γ₀ i t 2) _ = 0 from h0'] at hd₀
    refine HasDerivAt.deriv ?_
    have := (hd₀.const_mul (1 - (x : ℝ × (P → ℝ) × (P → ℝ) × ℝ).2.2.2)).fun_add
      (((hd₁.comp_add_const (Int.fract s) _).add_const
        ((x : ℝ × (P → ℝ) × (P → ℝ) × ℝ).2.2.1 ⟨_, hp⟩)).const_mul
          (x : ℝ × (P → ℝ) × (P → ℝ) × ℝ).2.2.2)
    simp only [mul_zero, add_zero] at this
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [hshift (x : ℝ × (P → ℝ) × (P → ℝ) × ℝ).2.1 ⟨_, hp⟩,
      hshift (x : ℝ × (P → ℝ) × (P → ℝ) × ℝ).2.2.1 ⟨_, hp⟩] with t ht ht'
    simp only [comp_apply, hheight, ht, ht']
    rfl
  -- members near the base are Morse with the old critical parameters
  have hgood : ∀ᶠ y : ℝ × (P → ℝ) × (P → ℝ) in 𝓝 (u₀, 0, 0), ∀ U ∈ Icc (0 : ℝ) 1,
      (y.1, y.2.1, y.2.2, U) ∈ S →
        IsMorseCurves (fun i s => F i ((y.1, y.2.1, y.2.2, U), s)) ∧ ∀ i s,
          deriv (height ∘ fun t => F i ((y.1, y.2.1, y.2.2, U), t)) s = 0 ↔
            deriv (height ∘ γ₀ i) s = 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun U _ => ?_
    have hx₀ : (u₀, (0 : P → ℝ), (0 : P → ℝ), U) ∈ S :=
      ⟨hu₀, fun p => by simpa using ((hPmem p.1).1 p.2).2⟩
    have hbase : (fun i s => F i ((u₀, (0 : P → ℝ), (0 : P → ℝ), U), s)) = γ₀ := by
      funext i s
      simp [F, bumpShift, hγ₀, ← add_smul]
    have hx₀' : IsMorseCurves ((fun (x : S) i s =>
        F i ((x : ℝ × (P → ℝ) × (P → ℝ) × ℝ), s)) ⟨_, hx₀⟩) :=
      (congrArg IsMorseCurves hbase).mpr hM₀
    have hev := (hC2.eventually_isMorseCurves hx₀').and (hC2.eventually_critical_iff hx₀'
      (.of_forall fun x i s hs => hfix x i s (by
        rw [← congrFun hbase i]; exact hs)))
    obtain ⟨V, hV, hVs⟩ := (mem_nhds_subtype S _ _).1 hev
    have hcont' : Continuous fun z : (ℝ × (P → ℝ) × (P → ℝ)) × ℝ =>
        (z.1.1, z.1.2.1, z.1.2.2, z.2) := by fun_prop
    filter_upwards [hcont'.continuousAt.preimage_mem_nhds
      (x := ((u₀, (0 : P → ℝ), (0 : P → ℝ)), U)) hV] with z hz hzS
    obtain ⟨h1, h2⟩ := hVs (show (⟨_, hzS⟩ : S) ∈ Subtype.val ⁻¹' V from hz)
    refine ⟨h1, fun i s => (h2 i s).trans ?_⟩
    rw [← congrFun hbase i]
  have hφpos : ∀ᶠ q : P → ℝ in 𝓝 0, ∀ i s, 0 < deriv (fun t => t + bumpShift ρ q i t) s := by
    have hd : ∀ q i s, HasDerivAt (fun t => t + bumpShift ρ q i t)
        (1 + ∑ p : P, (if p.1.1 = i then q p else 0) * deriv (ρ p) s) s := fun q i s =>
      (hasDerivAt_id' s).fun_add (HasDerivAt.fun_sum fun p _ =>
        ((hρ p).differentiable (by simp) s).hasDerivAt.const_mul _)
    refine eventually_forall_param (fun q i s k hq => ?_) fun i s _ => ?_
    · rw [(hd q i _).deriv]
      rw [(hd q i _).deriv] at hq
      simpa only [show ∀ p, deriv (ρ p) (s + k) = deriv (ρ p) s from fun p => by
        simpa using ((periodic_deriv (hρper p)).int_mul k) s] using hq
    · have hc : Continuous fun x : (P → ℝ) × ℝ =>
          1 + ∑ p : P, (if p.1.1 = i then x.1 p else 0) * deriv (ρ p) x.2 := by
        refine continuous_const.add (continuous_finsetSum _ fun p _ => ?_)
        refine Continuous.mul ?_ (((hρ p).continuous_deriv (by simp)).comp continuous_snd)
        by_cases hp : p.1.1 = i
        · simp only [if_pos hp]; exact (continuous_apply p).comp continuous_fst
        · simp only [if_neg hp]; exact continuous_const
      filter_upwards [(hc.continuousAt (x := ((0 : P → ℝ), s))).eventually_const_lt
        (show (0 : ℝ) < _ by simp)] with x hx
      rw [(hd x.1 i x.2).deriv]; exact hx
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hgood.and
    (((continuous_fst.comp continuous_snd).continuousAt
      (x := (u₀, (0 : P → ℝ), (0 : P → ℝ)))).eventually hφpos))
  -- how close the parameters and the time must be for the shifts of the values to be small
  have hval : ∀ᶠ z : ℝ × ℝ in 𝓝 (u₀, 0), ∀ p : P,
      |height (γ₀ p.1.1 p.1.2) - height (H p.1.1 z.1 (p.1.2 + z.2))| < δ := by
    refine eventually_all.2 fun p => ?_
    have hc : Continuous fun z : ℝ × ℝ =>
        |height (γ₀ p.1.1 p.1.2) - height (H p.1.1 z.1 (p.1.2 + z.2))| :=
      (continuous_const.sub ((contDiff_euclidean.1 (hH p.1.1) 2).continuous.comp
        (continuous_fst.prodMk (continuous_const.add continuous_snd)))).abs
    exact hc.continuousAt.eventually_lt_const (by simp [hγ₀, hδ])
  obtain ⟨η, hη, hball'⟩ := Metric.mem_nhds_iff.1 hval
  set ε := min δ η
  have hε : 0 < ε := lt_min hδ hη
  have hHC2 := IsC2Family.of_contDiff (fun i (x : ℝ × ℝ) => H i x.1 x.2)
    (fun i => hH i) (Icc (0 : ℝ) 1) fun u hu i => (hM u hu).periodic i
  have hcrit : ∀ᶠ u : Icc (0 : ℝ) 1 in 𝓝 ⟨u₀, hu₀⟩, ∀ p : P,
      ∃ s, |s - p.1.2| < ε ∧ deriv (height ∘ H p.1.1 (u : ℝ)) s = 0 :=
    eventually_all.2 fun p => hHC2.eventually_exists_critical (x₀ := ⟨u₀, hu₀⟩) hM₀
      ((hPmem p.1).1 p.2).2 hε
  have hnear : ∀ᶠ u : Icc (0 : ℝ) 1 in 𝓝 ⟨u₀, hu₀⟩, W u = W u₀ := by
    filter_upwards [hcrit, continuous_subtype_val.continuousAt.eventually_mem
      (Metric.ball_mem_nhds u₀ hε)] with u hu hud
    choose s hs hs0 using hu
    let q : P → ℝ := fun p => s p - p.1.2
    let a : P → ℝ := fun p => height (γ₀ p.1.1 p.1.2) - height (H p.1.1 u (s p))
    have hqn : ‖q‖ < ε := (pi_norm_lt_iff hε).2 fun p => hs p
    have han : ‖a‖ < δ := (pi_norm_lt_iff hδ).2 fun p => by
      have := hball' (show ((u : ℝ), q p) ∈ Metric.ball (u₀, (0 : ℝ)) η by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
        exact ⟨(Real.dist_eq _ _ ▸ Metric.mem_ball.1 hud).trans_le (min_le_right _ _),
          (hs p).trans_le (min_le_right _ _)⟩) p
      simpa [q, a] using this
    have hbox : ∀ b ∈ Icc (0 : ℝ) 1, ((u : ℝ), q, b • a) ∈
        Metric.ball (u₀, (0 : P → ℝ), (0 : P → ℝ)) δ := fun b hb => by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
      refine ⟨(Metric.mem_ball.1 hud).trans_le (min_le_left _ _), ?_, ?_⟩
      · rw [dist_zero_right]; exact hqn.trans_le (min_le_left _ _)
      · rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hb.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hb.2).trans_lt han
    have hS : ∀ (b U : ℝ), ((u : ℝ), q, b • a, U) ∈ S := fun b U =>
      ⟨u.2, fun p => by simpa [q] using hs0 p⟩
    have hgd : ∀ b ∈ Icc (0 : ℝ) 1, ∀ U ∈ Icc (0 : ℝ) 1, _ := fun b hb U hU =>
      (hball (hbox b hb)).1 U hU (hS b U)
    have hφ : ∀ i s, 0 < deriv (fun t => t + bumpShift ρ q i t) s :=
      (hball (hbox 0 (left_mem_Icc.2 zero_le_one))).2
    let φ : Fin n → CircleReparam := fun i =>
      { toFun := fun t => t + bumpShift ρ q i t
        smooth := contDiff_id.add
          ((contDiff_bumpShift hρ i).comp (contDiff_const.prodMk contDiff_id))
        deriv_pos := hφ i
        map_add_one := fun t => by simp only [hshper q i t]; ring }
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    -- move the parameters
    have h1 : HasIntegral (fun i t => F i (((u : ℝ), q, (0 : ℝ) • a, 1), t)) (W u) := by
      convert (hW u u.2).reparamCurves (φ := φ) (hsm u) (hM u u.2).periodic using 1
      funext i t
      simp [F, reparamCurves, bumpShift, φ]
    -- move the values
    have h2 := hasIntegral_of_values_affine hex hI hcont
      (fun i b t => F i (((u : ℝ), q, b • a, 1), t))
      (fun i => (hF i).comp ((((contDiff_const (c := (u : ℝ))).prodMk
        ((contDiff_const (c := q)).prodMk ((contDiff_fst.smul contDiff_const).prodMk
          (contDiff_const (c := (1 : ℝ)))))) : ContDiff ℝ ∞ fun z : ℝ × ℝ =>
          ((u : ℝ), q, z.1 • a, (1 : ℝ))).prodMk contDiff_snd))
      (fun b hb => (hgd b hb 1 h11).1)
      (fun i b hb t => ((hgd b hb 1 h11).2 i t).trans ((hgd 0 h01 1 h11).2 i t).symm)
      (fun i b _ t _ => by
        simp only [hheight, bumpShift, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.sum_congr rfl fun p _ => show (b * if p.1.1 = i then a p else 0) * ρ p t =
          (if p.1.1 = i then b * a p else 0) * ρ p t by split <;> simp]
        simp only [mul_assoc, ← Finset.mul_sum, one_mul, zero_mul, ite_self,
          Finset.sum_const_zero, add_zero]
        ring)
      h1
    -- finish along the segment
    have h3 := hI (fun i U t => F i (((u : ℝ), q, (1 : ℝ) • a, 1 - U), t))
      (fun i => (hF i).comp ((((contDiff_const (c := (u : ℝ))).prodMk
        ((contDiff_const (c := q)).prodMk ((contDiff_const (c := (1 : ℝ) • a)).prodMk
          (contDiff_const.sub contDiff_fst)))) : ContDiff ℝ ∞ fun z : ℝ × ℝ =>
          ((u : ℝ), q, (1 : ℝ) • a, (1 : ℝ) - z.1)).prodMk contDiff_snd))
      (fun U hU => (hgd 1 h11 (1 - U) ⟨by linarith [hU.2], by linarith [hU.1]⟩).1)
      (fun i U hU t => ((hgd 1 h11 (1 - U) ⟨by linarith [hU.2], by linarith [hU.1]⟩).2 i t).trans
        ((hgd 1 h11 (1 - 0) ⟨by norm_num, by norm_num⟩).2 i t).symm)
      (fun i U _ t ht => by
        have ht0 := ((hgd 1 h11 (1 - 0) ⟨by norm_num, by norm_num⟩).2 i t).1 ht
        have hp : (i, Int.fract t) ∈ P := (hPmem _).2 ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, by
          have := (periodic_deriv ((hM₀.periodic i).comp height)).sub_int_mul_eq (x := t) ⌊t⌋
          rw [mul_one] at this
          exact this.trans ht0⟩
        have key : ∀ V, height (F i (((u : ℝ), q, (1 : ℝ) • a, V), t)) =
            height (γ₀ i (Int.fract t)) := fun V => by
          have hrw := (hper _ (hS 1 V) i).sub_int_mul_eq (x := t) ⌊t⌋
          rw [mul_one] at hrw
          rw [← hrw, hheight, ← Int.fract,
            show bumpShift ρ q i (Int.fract t) = q ⟨_, hp⟩ from
              (hshift q ⟨_, hp⟩).self_of_nhds,
            show bumpShift ρ ((1 : ℝ) • a) i (Int.fract t) = ((1 : ℝ) • a) ⟨_, hp⟩ from
              (hshift _ ⟨_, hp⟩).self_of_nhds]
          simp [q, a]
          ring
        rw [key, key])
      (W u) (by simpa using h2)
    refine HasIntegral.unique ?_ (hW u₀ hu₀)
    convert h3 using 1
    funext i t
    simp [F, hγ₀]
  rw [← map_nhds_subtype_val (⟨u₀, hu₀⟩ : Icc (0 : ℝ) 1), eventually_map]
  exact hnear

end Canon.Kontsevich
