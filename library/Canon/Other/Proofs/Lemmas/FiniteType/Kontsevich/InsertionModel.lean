import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.InsertionSplit
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The model zigzag and transport of window integrands

A smooth function equal to the identity outside `(-1, 1)` with exactly two critical points, both
non-degenerate, and with values in `[-1, 1]` on `[-1, 1]`. The integral over a window is
unchanged by an increasing change of parameter and an increasing affine change of height.
-/

noncomputable section

open Set MeasureTheory Function
open scoped ContDiff

namespace Canon.Kontsevich

open FiniteType LevelSplit

/-- The blend that is `1` on `x² ≤ 1/4` and `0` on `1 ≤ x²`. -/
def zigzagBlend (x : ℝ) : ℝ := Real.smoothTransition (4 / 3 * (1 - x ^ 2))

/-- The model zigzag: a cubic near `0`, the identity outside `(-1, 1)`. -/
def zigzag (x : ℝ) : ℝ := x + zigzagBlend x * (x ^ 3 - 19 / 16 * x)

/-- The zigzag is smooth. -/
lemma contDiff_zigzag : ContDiff ℝ ∞ zigzag := by
  unfold zigzag zigzagBlend
  exact contDiff_id.add ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop))

/-- Outside `(-1, 1)` the zigzag is the identity. -/
lemma zigzag_eq_self {x : ℝ} (hx : 1 ≤ |x|) : zigzag x = x := by
  have : 1 ≤ x ^ 2 := by nlinarith [sq_abs x]
  simp [zigzag, zigzagBlend, Real.smoothTransition.zero_of_nonpos (x := 4 / 3 * (1 - x ^ 2))
    (by linarith)]

/-- The zigzag maps `[-1, 1]` into itself. -/
lemma zigzag_mapsTo : MapsTo zigzag (Icc (-1) 1) (Icc (-1) 1) := by
  rintro x ⟨h₁, h₂⟩
  have hb0 := Real.smoothTransition.nonneg (4 / 3 * (1 - x ^ 2))
  have hb1 := Real.smoothTransition.le_one (4 / 3 * (1 - x ^ 2))
  have hp : |x ^ 3 - 3 / 16 * x| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h₁) (sub_nonneg.2 h₂),
      mul_nonneg (sub_nonneg.2 h₂) (sq_nonneg (x + 1 / 2)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ x + 1) (sq_nonneg (x - 1 / 2))]
  rw [abs_le] at hp
  have key : zigzag x = (1 - zigzagBlend x) * x + zigzagBlend x * (x ^ 3 - 3 / 16 * x) := by
    simp only [zigzag]; ring
  rw [key]
  exact convex_Icc (-1 : ℝ) 1 ⟨h₁, h₂⟩ hp (sub_nonneg.2 hb1) hb0 (by simp [zigzagBlend])

/-- The derivative of the zigzag. -/
lemma hasDerivAt_zigzag (x : ℝ) : HasDerivAt zigzag
    (1 + (deriv zigzagBlend x * (x ^ 3 - 19 / 16 * x) +
      zigzagBlend x * (3 * x ^ 2 - 19 / 16))) x := by
  have hB : ContDiff ℝ ∞ zigzagBlend := Real.smoothTransition.contDiff.comp (by fun_prop)
  refine (hasDerivAt_id x).fun_add (((hB.differentiable (by simp) x).hasDerivAt).fun_mul ?_)
  simpa using ((hasDerivAt_pow 3 x).fun_sub ((hasDerivAt_id x).const_mul (19 / 16 : ℝ)))

/-- The blend falls away from `0`. -/
lemma mul_deriv_zigzagBlend_nonpos (x : ℝ) : x * deriv zigzagBlend x ≤ 0 := by
  have hs : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
  have h : HasDerivAt zigzagBlend
      (deriv Real.smoothTransition (4 / 3 * (1 - x ^ 2)) * (4 / 3 * -(2 * x))) x := by
    refine (hs _).hasDerivAt.comp x ?_
    simpa using ((hasDerivAt_pow 2 x).const_sub 1).const_mul (4 / 3 : ℝ)
  rw [h.deriv]
  nlinarith [mul_nonneg (Real.smoothTransition.monotone.deriv_nonneg
    (x := 4 / 3 * (1 - x ^ 2))) (mul_self_nonneg x)]

/-- The critical points of the zigzag are `±1/4`. -/
lemma deriv_zigzag_eq_zero {x : ℝ} : deriv zigzag x = 0 ↔ x = 1 / 4 ∨ x = -(1 / 4) := by
  rw [(hasDerivAt_zigzag x).deriv]
  constructor
  · intro h
    rcases le_or_gt 1 (x ^ 2) with h1 | h1
    · have hB : zigzagBlend x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      have hd : deriv zigzagBlend x = 0 := by
        refine IsLocalMin.deriv_eq_zero ?_
        exact Filter.Eventually.of_forall fun y => by
          rw [hB]; exact Real.smoothTransition.nonneg _
      simp [hB, hd] at h
    rcases le_or_gt (x ^ 2) (1 / 4) with h2 | h2
    · have hB : zigzagBlend x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have hd : deriv zigzagBlend x = 0 := by
        refine IsLocalMax.deriv_eq_zero ?_
        exact Filter.Eventually.of_forall fun y => by
          rw [hB]; exact Real.smoothTransition.le_one _
      rw [hB, hd] at h
      have : (x - 1 / 4) * (x + 1 / 4) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · exact .inl (by linarith)
      · exact .inr (by linarith)
    · exfalso
      have hb0 : 0 ≤ zigzagBlend x := Real.smoothTransition.nonneg _
      have hb1 : zigzagBlend x ≤ 1 := Real.smoothTransition.le_one _
      have h3 : 0 ≤ deriv zigzagBlend x * (x ^ 3 - 19 / 16 * x) := by
        have := mul_nonneg (neg_nonneg.2 (mul_deriv_zigzagBlend_nonpos x))
          (by linarith : (0 : ℝ) ≤ 19 / 16 - x ^ 2)
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left (le_of_lt h2) hb0]
  · intro h
    have h2 : x ^ 2 = 1 / 16 := by rcases h with rfl | rfl <;> norm_num
    have hB : zigzagBlend x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have hd : deriv zigzagBlend x = 0 := by
      refine IsLocalMax.deriv_eq_zero ?_
      exact Filter.Eventually.of_forall fun y => by
        rw [hB]; exact Real.smoothTransition.le_one _
    rw [hB, hd, h2]; norm_num

/-- The critical points of the zigzag are non-degenerate. -/
lemma deriv_deriv_zigzag_ne_zero {x : ℝ} (hx : deriv zigzag x = 0) :
    deriv (deriv zigzag) x ≠ 0 := by
  have h2 : x ^ 2 < 1 / 4 ∧ x ≠ 0 := by
    rcases deriv_zigzag_eq_zero.1 hx with rfl | rfl <;> norm_num
  have he : deriv zigzag =ᶠ[nhds x] fun y => 3 * y ^ 2 - 3 / 16 := by
    filter_upwards [((isOpen_Iio (a := (1 / 4 : ℝ))).preimage (continuous_pow 2)).mem_nhds
      (show x ^ 2 < 1 / 4 from h2.1)] with y (hy : y ^ 2 < 1 / 4)
    have hB : zigzagBlend =ᶠ[nhds y] fun _ => 1 := by
      filter_upwards [((isOpen_Iio (a := (1 / 4 : ℝ))).preimage (continuous_pow 2)).mem_nhds
        (show y ^ 2 < 1 / 4 from hy)] with z (hz : z ^ 2 < 1 / 4)
      exact Real.smoothTransition.one_of_one_le (by linarith)
    rw [(hasDerivAt_zigzag y).deriv, hB.deriv_eq, hB.eq_of_nhds, deriv_const]
    ring
  rw [he.deriv_eq, (((hasDerivAt_pow 2 x).const_mul (3 : ℝ)).sub_const (3 / 16)).deriv]
  simpa using h2.2

variable {n n' l : ℕ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
  {γ' : Fin n' → ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin n} {i' : Fin n'} {a b a' b' α β : ℝ}
  {r : (Fin n × ℝ) × (Fin n × ℝ) → ℂ} {r' : (Fin n' × ℝ) × (Fin n' × ℝ) → ℂ} {θ : ℝ → ℝ}

/-- The window `[a, b]` of `γ` with the rates `r` is carried by `θ` to the window `[a', b']` of
`γ'` with the rates `r'`, the heights being related by `t = α u + β`. -/
structure IsWindowMap (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
    (γ' : Fin n' → ℝ → EuclideanSpace ℝ (Fin 3)) (r : (Fin n × ℝ) × (Fin n × ℝ) → ℂ)
    (r' : (Fin n' × ℝ) × (Fin n' × ℝ) → ℂ) (i : Fin n) (i' : Fin n') (a b a' b' α β : ℝ)
    (θ : ℝ → ℝ) : Prop where
  pos : 0 < α
  subset : Icc a b ⊆ Ico 0 1 ∧ Icc a' b' ⊆ Ico 0 1
  mono : StrictMonoOn θ (Icc a b)
  bijOn : BijOn θ (Icc a b) (Icc a' b')
  height_eq : ∀ s ∈ Icc a b, heightAt γ (i, s) = α * heightAt γ' (i', θ s) + β
  rate_eq : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, s < s' →
    heightAt γ (i, s) = heightAt γ (i, s') →
    r ((i, s), (i, s')) = r' ((i', θ s), (i', θ s')) / α

namespace IsWindowMap

variable (h : IsWindowMap γ γ' r r' i i' a b a' b' α β θ)
include h

/-- A pairing in the window is carried to one at the corresponding levels. -/
lemma integrand_eq (hs : ∀ c, ContDiff ℝ ∞ (γ c)) {u : Fin l → ℝ} (hu : Injective u)
    (hlev : ∀ j, α * u j + β ∈ levels γ) :
    windowIntegrand γ r i a b l (fun j => α * u j + β) =
      ((α : ℂ) ^ l)⁻¹ • windowIntegrand γ' r' i' a' b' l u := by
  classical
  set t : Fin l → ℝ := fun j => α * u j + β
  have ht : Injective t := fun x y he => hu (by simpa [t, h.pos.ne'] using he)
  let Θ : (Fin n × ℝ) × (Fin n × ℝ) → (Fin n' × ℝ) × (Fin n' × ℝ) :=
    fun c => ((i', θ c.1.2), (i', θ c.2.2))
  have hlt : ∀ {P}, P ∈ windowPairings γ i a b t → ∀ j : Fin l, (P j).1.2 < (P j).2.2 := by
    intro P hP j
    rcases (hP.1 j).2.2.2.2 with h1 | h1
    · rw [show (P j).1.1 = i from (hP.2 j false).1, show (P j).2.1 = i from (hP.2 j true).1] at h1
      exact absurd h1 (lt_irrefl _)
    · exact h1.2
  have hform : ∀ {P}, P ∈ windowPairings γ i a b t → ∀ j : Fin l,
      P j = ((i, (P j).1.2), (i, (P j).2.2)) := fun {P} hP j =>
    Prod.ext (Prod.ext (hP.2 j false).1 rfl) (Prod.ext (hP.2 j true).1 rfl)
  have hmem : ∀ {P}, P ∈ windowPairings γ i a b t →
      (Θ ∘ P) ∈ windowPairings γ' i' a' b' u := by
    intro P hP
    refine ⟨fun j => ?_, fun j c => ?_⟩
    · have m1 : (P j).1.2 ∈ Icc a b := (hP.2 j false).2
      have m2 : (P j).2.2 ∈ Icc a b := (hP.2 j true).2
      have e1 := (hP.1 j).2.2.1
      have e2 := (hP.1 j).2.2.2.1
      rw [hform hP j] at e1 e2
      rw [h.height_eq _ m1] at e1
      rw [h.height_eq _ m2] at e2
      refine ⟨h.subset.2 (h.bijOn.mapsTo m1), h.subset.2 (h.bijOn.mapsTo m2), ?_, ?_,
        .inr ⟨rfl, h.mono m1 m2 (hlt hP j)⟩⟩
      · simpa [t, h.pos.ne', Θ] using e1
      · simpa [t, h.pos.ne', Θ] using e2
    · cases c
      · exact ⟨rfl, h.bijOn.mapsTo (hP.2 j false).2⟩
      · exact ⟨rfl, h.bijOn.mapsTo (hP.2 j true).2⟩
  have fP : (windowPairings γ i a b t).Finite :=
    (finite_pairings hs hlev).subset fun _ hP => hP.1
  have hinj : InjOn (fun P => Θ ∘ P) (windowPairings γ i a b t) := by
    intro P hP Q hQ he
    funext j
    have := congrFun he j
    simp only [Function.comp_apply, Θ, Prod.mk.injEq, true_and] at this
    have p1 : (P j).1.2 = (Q j).1.2 :=
      h.bijOn.injOn (hP.2 j false).2 (hQ.2 j false).2 this.1
    have p2 : (P j).2.2 = (Q j).2.2 := h.bijOn.injOn (hP.2 j true).2 (hQ.2 j true).2 this.2
    rw [hform hP j, hform hQ j, p1, p2]
  have himage : (fun P => Θ ∘ P) '' windowPairings γ i a b t = windowPairings γ' i' a' b' u := by
    refine Subset.antisymm (image_subset_iff.2 fun P hP => hmem hP) fun Q hQ => ?_
    choose s hs1 hs2 using fun (j : Fin l) (c : Bool) => h.bijOn.surjOn (hQ.2 j c).2
    have hQf : ∀ j, Q j = ((i', (Q j).1.2), (i', (Q j).2.2)) := fun j =>
      Prod.ext (Prod.ext (hQ.2 j false).1 rfl) (Prod.ext (hQ.2 j true).1 rfl)
    refine ⟨fun j => ((i, s j false), (i, s j true)), ⟨fun j => ?_, fun j c => ?_⟩, ?_⟩
    · have e1 := (hQ.1 j).2.2.1
      have e2 := (hQ.1 j).2.2.2.1
      have e3 := (hQ.1 j).2.2.2.2
      rw [hQf j] at e1 e2 e3
      simp only [lt_irrefl, true_and, false_or] at e3
      have q1 : θ (s j false) = (Q j).1.2 := hs2 j false
      have q2 : θ (s j true) = (Q j).2.2 := hs2 j true
      refine ⟨h.subset.1 (hs1 j false), h.subset.1 (hs1 j true), ?_, ?_, .inr ⟨rfl, ?_⟩⟩
      · rw [h.height_eq _ (hs1 j false), q1, e1]
      · rw [h.height_eq _ (hs1 j true), q2, e2]
      · exact (h.mono.lt_iff_lt (hs1 j false) (hs1 j true)).1 (by rw [q1, q2]; exact e3)
    · cases c
      · exact ⟨rfl, hs1 j false⟩
      · exact ⟨rfl, hs1 j true⟩
    · funext j
      rw [hQf j]
      simp only [Function.comp_apply, Θ]
      rw [show θ (s j false) = (Q j).1.2 from hs2 j false,
        show θ (s j true) = (Q j).2.2 from hs2 j true]
  rw [windowIntegrand, windowIntegrand, ← himage, finsum_mem_image hinj,
    finsum_mem_eq_finite_toFinset_sum _ fP, finsum_mem_eq_finite_toFinset_sum _ fP,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [Finite.mem_toFinset] at hP
  have hw : ∏ j, r (P j) = ((α : ℂ) ^ l)⁻¹ * ∏ j, r' ((Θ ∘ P) j) := by
    calc ∏ j, r (P j) = ∏ j, r' (Θ (P j)) / (α : ℂ) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          have e1 := (hP.1 j).2.2.1
          have e2 := (hP.1 j).2.2.2.1
          rw [hform hP j] at e1 e2
          conv_lhs => rw [hform hP j]
          exact h.rate_eq _ (hP.2 j false).2 _ (hP.2 j true).2 (hlt hP j) (e1.trans e2.symm)
      _ = _ := by rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
                    Fintype.card_fin, div_eq_inv_mul]; rfl
  rw [hw, mul_smul]
  congr 2
  -- the two diagrams are drawn by the same word
  refine congrArg _ (congrArg ChordDiagram.mk (ChordWord.ext (funext fun x => ?_)))
  rcases x with x | x
  swap
  · exact x.elim0
  rw [pairingWord_word, pairingWord_word]
  refine congrArg _ (sortedEnds_eq ?_ _ (fun e => ?_) ?_).symm
  · intro x y hxy
    rw [endpoints_onCircle, endpoints_onCircle] at hxy
    refine endpoints_injective γ' hu (hmem hP).1 ?_
    exact Prod.ext (((hmem hP).2 x.1 x.2).1.trans ((hmem hP).2 y.1 y.2).1.symm)
      (Prod.ext_iff.1 hxy).2
  · refine iff_of_true (mem_sortedEnds.2 ?_) ?_ <;> exact congrArg Sum.inl (Subsingleton.elim _ _)
  · have hci : Injective (endpoints (onCircle ∘ P)) := fun x y hxy => by
      rw [endpoints_onCircle, endpoints_onCircle] at hxy
      exact endpoints_injective γ ht hP.1
        (Prod.ext ((hP.2 x.1 x.2).1.trans (hP.2 y.1 y.2).1.symm) (Prod.ext_iff.1 hxy).2)
    refine (pairwise_sortedEnds hci _).imp fun {x y} hxy => ?_
    rw [endpoints_onCircle] at hxy ⊢
    rw [endpoints_onCircle] at hxy ⊢
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    cases x2 <;> cases y2 <;>
      exact h.mono (hP.2 _ _).2 (hP.2 _ _).2 hxy

/-- The integral over the window is carried along. -/
theorem setIntegral_eq (hs : ∀ c, ContDiff ℝ ∞ (γ c)) {L : Set ℝ} (hL : MeasurableSet L)
    (hlev : ∀ u ∈ L, α * u + β ∈ levels γ)
    (ψ : ChordSpace ℂ Skeleton.circle l →ₗ[ℂ] ℂ)
    (hint : IntegrableOn (fun u => ψ (windowIntegrand γ' r' i' a' b' l u)) (tuples L l)) :
    IntegrableOn (fun t => ψ (windowIntegrand γ r i a b l t))
        (tuples ((fun u => α * u + β) '' L) l) ∧
      ∫ t in tuples ((fun u => α * u + β) '' L) l, ψ (windowIntegrand γ r i a b l t) =
        ∫ u in tuples L l, ψ (windowIntegrand γ' r' i' a' b' l u) := by
  set f : (Fin l → ℝ) → Fin l → ℝ := fun u j => α * u j + β with hf
  have hmono : StrictMono fun u : ℝ => α * u + β := fun x y hxy => by
    have := mul_lt_mul_of_pos_left hxy h.pos
    simp only; linarith
  have himg : tuples ((fun u => α * u + β) '' L) l = f '' tuples L l := by
    ext t
    constructor
    · rintro ⟨ht, htL⟩
      choose u hu hut using htL
      refine ⟨u, ⟨fun x y hxy => hmono.lt_iff_lt.1 ?_, hu⟩, funext hut⟩
      simp only [hut]; exact ht hxy
    · rintro ⟨u, ⟨hu, huL⟩, rfl⟩
      exact ⟨hmono.comp_strictAnti hu, fun j => ⟨u j, huL j, rfl⟩⟩
  let f' : (Fin l → ℝ) →L[ℝ] Fin l → ℝ := α • ContinuousLinearMap.id ℝ _
  have hdet : |f'.det| = α ^ l := by
    have : f'.det = α ^ l := by
      show LinearMap.det (α • (LinearMap.id : (Fin l → ℝ) →ₗ[ℝ] Fin l → ℝ)) = α ^ l
      rw [LinearMap.det_smul]; simp
    rw [this, abs_of_pos (pow_pos h.pos l)]
  have hder : ∀ u ∈ tuples L l, HasFDerivWithinAt f f' (tuples L l) u := fun u _ => by
    have : HasFDerivAt f f' u := hasFDerivAt_pi'.2 fun j => by
      have := ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin l => ℝ) j u).const_mul α).add_const β
      rwa [show (ContinuousLinearMap.proj j).comp f' =
        α • (ContinuousLinearMap.proj j : (Fin l → ℝ) →L[ℝ] ℝ) by ext v; simp [f']]
    exact this.hasFDerivWithinAt
  have hinj : InjOn f (tuples L l) := fun u _ v _ huv =>
    funext fun j => hmono.injective (congrFun huv j)
  have hS := measurableSet_tuples hL l
  have heq : EqOn (fun u => |f'.det| • ψ (windowIntegrand γ r i a b l (f u)))
      (fun u => ψ (windowIntegrand γ' r' i' a' b' l u)) (tuples L l) := fun u hu => by
    simp only [hdet, hf, h.integrand_eq hs hu.1.injective fun j => hlev _ (hu.2 j), map_smul,
      Complex.real_smul, smul_eq_mul]
    rw [Complex.ofReal_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 h.pos.ne')), one_mul]
  rw [himg]
  exact ⟨(integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hder hinj _).2
    (hint.congr_fun heq.symm hS),
    (integral_image_eq_integral_abs_det_fderiv_smul volume hS hder hinj _).trans
      (setIntegral_congr_fun hS heq)⟩

end IsWindowMap

end Canon.Kontsevich
