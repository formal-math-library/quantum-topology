/-
Two copies of the plug can be exchanged.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugExchange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayPlaces

/-!
# The sides of the exchange of two copies of the plug

The coordinates of the handles identify their cores. So two copies of the plug can be exchanged, if
their frames and directions agree in the cores.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.boxSide`: the exchange in any boxes about the rays.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.areSides`: **two copies can be exchanged.**
* `SeibergWitten.HeegaardPlug.AlignedField.exists_forall_isExchange`: the exchange for families.
-/

open Complex FloerAnalysis Manifold Metric FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface Set
open scoped ContDiff Matrix Quaternion Real

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

/-- **A box**: the function `f` of the coordinates of a handle says how far the fields are
exchanged, completely near the zero, and not at all off a smaller handle. -/
structure FineScale.IsBox {w d : ℝ} (s : FineScale w d)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ f
  tsupport_subset : tsupport f ⊆ ball 0 (s.right + s.room)
  eq_one {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 (1 / 10)) : f p = 1

theorem FineScale.isBox_exchangeBox {w d : ℝ} (s : FineScale w d) :
    s.IsBox s.exchangeBox where
  contDiff := s.contDiff_exchangeBox
  tsupport_subset := s.tsupport_exchangeBox_subset
  eq_one {p} hp := by
    have h1 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 < (1 / 10) ^ 2 := by
      rw [← Fin.sum_univ_three (fun i => p i ^ 2), ← EuclideanSpace.real_norm_sq_eq]
      exact pow_lt_pow_left₀ (mem_ball_zero_iff.1 hp) (norm_nonneg p) two_ne_zero
    obtain ⟨h2, h3⟩ := abs_lt_of_sq_lt_sq' (a := p 0) (b := 1 / 10) (by nlinarith) (by norm_num)
    rw [FineScale.exchangeBox, s.exchangePart_eq_one (by linarith [s.right_pos, s.nine_le_room]),
      Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by nlinarith), one_mul, one_mul]

namespace AlignedField

section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} (N : AlignedField F A H P ν ε δ μ B)

/-- Frames that agree in large balls agree in smaller ones. -/
private theorem isFrameIdentification_symm {e e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {i h : Fin g ⊕ Fin g} {r R : ℝ} (hr : r ≤ R)
    (he : IsFrameIdentification e e' (N.exchange i h R)) :
    IsFrameIdentification e' e (N.exchange h i r) := by
  have h1 {x : M} (hx : x ∈ (N.exchange h i r).source) : x ∈ (N.exchange i h R).target ∧
      N.exchange h i r x = (N.exchange i h R).symm x := by
    obtain ⟨p, hp, hpr, rfl⟩ := N.mem_source_exchange.1 hx
    have h2 : N.handle i p ∈ (N.exchange i h R).source :=
      N.mem_source_exchange.2 ⟨p, hp, ball_subset_ball hr hpr, rfl⟩
    have h3 := N.exchange_handle (i := i) (h := h) R hp
    refine ⟨h3 ▸ (N.exchange i h R).map_source h2, ?_⟩
    rw [N.exchange_handle r hp, ← h3, (N.exchange i h R).left_inv h2]
  have h4 {y : M} (hy : y ∈ (N.exchange h i r).target) : y ∈ (N.exchange i h R).source ∧
      (N.exchange h i r).symm y = N.exchange i h R y := by
    obtain ⟨h5, h6⟩ := h1 ((N.exchange h i r).map_target hy)
    rw [(N.exchange h i r).right_inv hy] at h6
    refine ⟨h6 ▸ (N.exchange i h R).map_target h5, ?_⟩
    conv_rhs => rw [h6]
    exact ((N.exchange i h R).right_inv h5).symm
  refine ⟨(he.contMDiffOn_symm.mono fun x hx => (h1 hx).1).congr fun x hx => (h1 hx).2,
    (he.contMDiffOn.mono fun y hy => (h4 hy).1).congr fun y hy => (h4 hy).2, fun x hx k => ?_⟩
  have h5 : N.exchange h i r =ᶠ[nhds x] (N.exchange i h R).symm :=
    ((N.exchange h i r).open_source.eventually_mem hx).mono fun y hy => (h1 hy).2
  rw [h5.mfderiv_eq, (h1 hx).2]
  exact he.symm.mfderiv_eq x (h1 hx).1 k

/-- Where a field with the one-form of `N` is zero, so is `N`. -/
private theorem field_eq_zero {G : ExactField o} (hG : G.form = N.form) {x : M}
    (hx : G.field x = 0) : N.field x = 0 := by
  funext k
  rw [N.field_apply, ← hG, ← sum_frameMatrix_smul G.isFrame N.frame,
    ← sum_frameMatrix_smul G.isFrame N.frame, G.extDeriv_apply, hx]
  exact zero_dotProduct _

/-- Fields with the one-form of `N` agree in two handles, if their frames agree there. -/
private theorem field_handle_eq (hμ : μ ≠ 0) {G G' : ExactField o} (hG : G.form = N.form)
    (hG' : G'.form = N.form) {i j : Fin g ⊕ Fin g} (hij : i.isLeft = j.isLeft) {r : ℝ}
    (h : IsFrameIdentification G.frame G'.frame (N.exchange i j r))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) (hr : p ∈ ball 0 r) :
    G'.field (N.handle j p) = G.field (N.handle i p) := by
  have h1 : N.handle i p ∈ (N.exchange i j r).source := N.mem_source_exchange.2 ⟨p, hp, hr, rfl⟩
  have h2 := N.exchange_handle (i := i) (h := j) r hp
  have h3 := N.isFrameIdentification_exchange hμ (i := i) (h := j) (r := r) (e := N.frame)
    (e' := N.frame) fun p _ => by rw [frameMatrix_self, frameMatrix_self]
  have h4 (k : Fin 3) : G'.frame k (N.handle j p) =
      ∑ l, frameMatrix N.isFrame G.frame (N.handle i p) k l • N.frame l (N.handle j p) := by
    have h5 := h.mfderiv_eq _ h1 k
    rw [← sum_frameMatrix_smul N.isFrame G.frame, h2] at h5
    refine h5.symm.trans ((map_sum (mfderiv (𝓡 3) (𝓡 3) (N.exchange i j r)
      (N.handle i p)) _ _).trans (Finset.sum_congr rfl fun l _ => ?_))
    refine (map_smul (mfderiv (𝓡 3) (𝓡 3) (N.exchange i j r) (N.handle i p)) _ _).trans ?_
    rw [h3.mfderiv_eq _ h1, h2]
  have h5 : (zeroSign j : ℝ) = zeroSign i := by
    cases i <;> cases j <;> simp_all [zeroSign]
  funext k
  rw [G'.field_apply, G.field_apply, h4, h4, hG', hG,
    ← sum_frameMatrix_smul N.isFrame G.frame _ (N.handle i p),
    ← sum_frameMatrix_smul N.isFrame G.frame _ (N.handle i p), N.extDeriv_apply, N.extDeriv_apply,
    (N.isScaled _).field_apply p hp, (N.isScaled _).field_apply p hp, h5]

section Strip

variable [T2Space M] [RiemannSurface S] {s : FineScale w d} {Z : StripSize g} {N}
  (hZ : N.IsStripSize s Z) (h : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d) (hε : ε < 1 / 2)
  (hμ : 0 < μ) (hx₀ : (∀ j, N.rayPlace s s.right j = N.barrierPlace s) ∧
    μ * s.room ≤ -((1 - 2 * ε) * N.barrierPlace s))
include hZ h hw hd hε hμ hx₀

/-- The exchange on the strip is complete behind the barriers. -/
private theorem stripAngle_eq_zero {x : ℝ} {j : Fin g}
    (hx : x ∉ Icc (Z.p₁ j false) (Z.p₁ j true)) :
    s.stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s) x = 0 := by
  have h1 : 0 < 1 - 2 * ε := by linarith
  have h2 := s.room_pos
  have h3 := s.hasLongRay.add_le_tubeLength
  have h4 (i : Fin g ⊕ Fin g) := N.rayPlace_eq_add s h hw hd (r := s.right + s.room / 4)
    (r' := s.right) (by linarith) (by linarith) i
  refine s.stripAngle_eq_zero (div_pos h1 hμ) ?_ fun hx' => hx ?_
  · rw [div_mul_eq_mul_div, ← neg_div, le_div_iff₀ hμ]
    linarith [hx₀.2]
  · have h5 : (s.right + s.room / 4 - s.right) / ((1 - 2 * ε) / μ) ≤
        s.room / (2 * ((1 - 2 * ε) / μ)) := by
      rw [add_sub_cancel_left, ← div_div]
      gcongr
      linarith
    rw [hZ.p₁_eq]
    simp only [edgePlaces, if_true, Bool.false_eq_true, if_false, h4, hx₀.1]
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩

/-- The exchange on the strip is complete at its ends. -/
private theorem stripAngle_ends (j : Fin g) :
    s.stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s) Z.α = 0 ∧
      s.stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s) Z.β = 0 := by
  have h1 : 0 < (1 - 2 * ε) / μ := div_pos (by linarith) hμ
  have h2 := s.room_pos
  have h3 := s.hasLongRay
  have h4 := N.rayPlace_eq_add s h hw hd (r := s.strip) (r' := s.right)
    (by rw [FineScale.strip]; linarith [h3.add_le, h3.lt, h3.add_le_tubeLength])
    (by linarith [h3.add_le_tubeLength]) (edgeHandle j false)
  have h5 : (s.strip - s.right) / ((1 - 2 * ε) / μ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by rw [FineScale.strip]; linarith [h3.add_le, h3.lt]) h1.le
  have h6 := Finset.single_le_sum (f := fun j => |N.rayPlace s s.strip j|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ (edgeHandle j false))
  have h7 := neg_abs_le (N.rayPlace s s.strip (edgeHandle j false))
  have h8 : 0 < s.room / (2 * ((1 - 2 * ε) / μ)) := by positivity
  have h9 : Z.α < N.barrierPlace s + s.room / (2 * ((1 - 2 * ε) / μ)) := by
    rw [hZ.α_eq]
    linarith [hx₀.1 (edgeHandle j false)]
  have h10 : s.room ≤ -((1 - 2 * ε) / μ * N.barrierPlace s) := by
    rw [div_mul_eq_mul_div, ← neg_div, le_div_iff₀ hμ]
    linarith [hx₀.2]
  refine ⟨s.stripAngle_eq_zero h1 h10 fun hx => h9.not_gt hx.1,
    s.stripAngle_eq_zero h1 h10 fun hx => ?_⟩
  rw [hZ.β_eq] at hx
  linarith [hx.2]

/-- The exchange of two copies of the strip. -/
private theorem exists_isStripExchange {τ : ℝ} (hτ : τ ^ 2 = 1)
    {C : Bool → Matrix (Fin g) (Fin g) ℝ} (hC : ∀ e, C e ∈ Matrix.orthogonalGroup (Fin g) ℝ) :
    ∃ K, IsStripExchange K Z.p₁ C (-I)
      (fun x => τ * Real.cos (s.stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s) x))
        fun x => τ * Real.sin (s.stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s) x) := by
  obtain ⟨K, -, hK⟩ := FineScale.exists_abs_deriv_stripAngle_le
  have h1 : 0 < (1 - 2 * ε) / μ := div_pos (by linarith) hμ
  have h2 := s.contDiff_stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s)
  refine ⟨K * ((1 - 2 * ε) / μ), contDiff_const.mul (Real.contDiff_cos.comp h2),
    contDiff_const.mul (Real.contDiff_sin.comp h2), fun x => ?_, fun x => ?_, fun {x} hx => ?_,
    fun {x j} hx => ?_, hC, (neg_sq I).trans I_sq⟩
  · rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, hτ, one_mul]
  · have h3 := (h2.differentiable (by simp) x).hasDerivAt
    have h4 := (h3.cos.const_mul τ).deriv
    have h5 := (h3.sin.const_mul τ).deriv
    refine (congrArg abs ?_).trans_le (hK s (N.barrierPlace s) x h1.le)
    rw [h4, h5]
    linear_combination deriv (s.stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s)) x * hτ +
      τ ^ 2 * deriv (s.stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s)) x *
        Real.cos_sq_add_sin_sq (s.stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s) x)
  · rw [s.stripAngle_eq h1 _ hx, Real.cos_pi_div_two, mul_zero]
    rw [div_mul_eq_mul_div, ← neg_div, le_div_iff₀ hμ]
    linarith [hx₀.2]
  · rw [stripAngle_eq_zero hZ h hw hd hε hμ hx₀ hx, Real.sin_zero, mul_zero]

end Strip

/-- **The exchange with the boxes `f`** in the handles, seen from one copy. -/
def boxSide (s : FineScale w d) (m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (τ : ℝ)
    (G : ExactField o) (f : Fin g ⊕ Fin g → EuclideanSpace ℝ (Fin 3) → ℝ)
    (A' φ' : ℝ → ℝ → M → ℍ[ℝ]) : ExchangeSide M g :=
  { N.exchangeSide s m τ G A' φ' with
    cosine := fun y => τ * Real.cos (π / 2 * (1 - N.coreFunction f y))
    sine := fun y => τ * Real.sin (π / 2 * (1 - N.coreFunction f y)) }

section Box

variable {s : FineScale w d} (hB : s.right + s.room ≤ B)
  {f : Fin g ⊕ Fin g → EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ∀ j, s.IsBox (f j))
include hB hf

/-- Where the own fields are turned, nothing is cut off. -/
private theorem zeroCutoff_eq_one_of_box {x : M} (hx : N.coreFunction f x ≠ 1) :
    N.zeroCutoff x = 1 := by
  refine N.zeroCutoff_eq_one fun j h => hx ?_
  obtain ⟨p, hp, rfl⟩ := h
  rw [N.coreFunction_handle (ball_subset_ball (by linarith [s.right_pos, s.nine_le_room]) hp),
    (hf j).eq_one hp]

variable [T2Space M] {m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ} {τ : ℝ} {G : ExactField o}
  {A' φ' : ℝ → ℝ → M → ℍ[ℝ]}

private theorem contMDiff_box : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y =>
    π / 2 * (1 - N.coreFunction f y) :=
  contMDiff_const.mul (contMDiff_const.sub (N.contMDiff_coreFunction hB
    (fun j => (hf j).tsupport_subset) fun j => (hf j).contDiff))

/-- Off the handles nothing is exchanged. -/
private theorem tsupport_boxSide_subset : tsupport (N.boxSide s m τ G f A' φ').cosine ⊆
    ⋃ i : Fin g × Bool, ((N.boxSide s m τ G f A' φ').handle i.1 i.2).target := by
  have h1 : Function.support (N.boxSide s m τ G f A' φ').cosine ⊆
      Function.support (N.coreFunction f) := fun y hy h => hy <| by
    change τ * Real.cos (π / 2 * (1 - N.coreFunction f y)) = 0
    rw [h, sub_zero, mul_one, Real.cos_pi_div_two, mul_zero]
  refine (closure_mono h1).trans ((N.tsupport_coreFunction_subset hB
    fun j => (hf j).tsupport_subset).trans (iUnion_subset fun j => ?_))
  cases j with
  | inl i => exact subset_iUnion_of_subset (i, true) subset_rfl
  | inr i => exact subset_iUnion_of_subset (i, false) subset_rfl

/-- The functions and the directions of one side are smooth. -/
private theorem isSmooth_boxSide (hH : H.core < B) (hτ : τ ^ 2 = 1)
    (hG : ∀ x, G.field x = 0 → N.field x = 0) : (N.boxSide s m τ G f A' φ').IsSmooth := by
  have h1 : 1 / 10 < B := by linarith [s.right_pos, s.nine_le_room]
  refine ⟨contMDiff_const.mul (Real.contDiff_sin.comp_contMDiff (N.contMDiff_box hB hf)),
    contMDiff_exchangeUnit h1 hH G.contMDiff hG, fun y => ?_, fun {y} hy => ?_⟩
  · change (τ * Real.cos _) ^ 2 + (τ * Real.sin _) ^ 2 = 1
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, hτ, one_mul]
  · have h2 : N.zeroCutoff y = 1 := N.zeroCutoff_eq_one_of_box hB hf fun h => hy <| by
      change τ * Real.sin (π / 2 * (1 - N.coreFunction f y)) = 0
      rw [h, sub_self, mul_zero, Real.sin_zero, mul_zero]
    refine dotProduct_exchangeUnit h2 fun h => ?_
    obtain ⟨j, rfl⟩ := N.exists_handle_eq hH (hG _ h)
    rw [zeroCutoff_handle (mem_ball_self (by linarith)) (by norm_num)] at h2
    exact zero_ne_one h2

end Box

end

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ} {w d : ℝ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}
  {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {V V' : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- The blocks of an orthogonal matrix which does not mix the sides of the strip. -/
private theorem transpose_block_mem {m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}
    (hm : m ∈ Matrix.orthogonalGroup _ ℝ) (hm' : ∀ i j, m i j ≠ 0 → i.isLeft = j.isLeft)
    (e : Bool) : (Matrix.of fun i j => m (edgeHandle i e) (edgeHandle j e))ᵀ ∈
      Matrix.orthogonalGroup (Fin g) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  rw [Matrix.mem_orthogonalGroup_iff'] at hm
  ext i j
  have h1 := congrFun₂ hm (edgeHandle i e) (edgeHandle j e)
  have h2 (i j) : m (.inl i) (.inr j) = 0 := by
    by_contra h
    exact absurd (hm' _ _ h) (by simp)
  have h3 (i j) : m (.inr i) (.inl j) = 0 := by
    by_contra h
    exact absurd (hm' _ _ h) (by simp)
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at h1
  rw [Matrix.mul_apply, Matrix.one_apply]
  cases e <;> simpa [edgeHandle, h2, h3] using h1

section

variable {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {Z : StripSize g}
  (hZ : N.IsStripSize s Z) (h : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d) (hε : ε < 1 / 2)
  (hμ : 0 < μ) (hx₀ : (∀ j, N.rayPlace s s.right j = N.barrierPlace s) ∧
    μ * s.room ≤ -((1 - 2 * ε) * N.barrierPlace s))
  (hs : s.handle.IsRaised H s.left s.right) (hH : H.core < B)
  {m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ} (hm : m ∈ Matrix.orthogonalGroup _ ℝ)
  (hm' : ∀ i j, m i j ≠ 0 → i.isLeft = j.isLeft) {Q : DataPath M V} {Q' : DataPath M V'} {z : V}
  {z' : V'} (hQ : ∀ i j, m i j ≠ 0 → IsFrameIdentification (Q.frame z) (Q'.frame z')
    (N.exchange i j (H.radius 0)))
  (hQ' : ∀ i j, m i j ≠ 0 → ∀ p ∈ ball 0 B,
    Q'.direction (N.handle j p) = Q.direction (N.handle i p)) {G G' : ExactField o}
  (hG : G.form = N.form) (hG' : G'.form = N.form) (hGQ : Q.frame z = fun k y => -G.frame k y)
  (hGQ' : Q'.frame z' = fun k y => -G'.frame k y) {A₁ φ₁ A₂ φ₂ : ℝ → ℝ → M → ℍ[ℝ]}
include hZ h hw hd hε hμ hx₀ hs hH hm hm' hQ hQ' hG hG' hGQ hGQ'

/-- **Two copies of the plug can be exchanged**, with the boxes `f` and `f'`, if the frames and the
directions of the data `Q` at `z` and `Q'` at `z'` agree in the handles where the matrix `m` is not
zero. The bases `G` and `G'` are `N` in these frames. -/
theorem areSides_boxSide {f f' : Fin g ⊕ Fin g → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ∀ j, s.IsBox (f j)) (hf' : ∀ j, s.IsBox (f' j)) (hff' : ∀ i j, m i j ≠ 0 → f' j = f i) :
    ExchangeSide.AreSides (Q.datum z) (Q'.datum z') Z
      (fun e i j => m (edgeHandle i e) (edgeHandle j e)) (N.boxSide s m (-1) G f A₁ φ₁)
        (N.boxSide s m 1 G' f' A₂ φ₂) := by
  have hr : s.right + s.room ≤ H.core := by
    rw [hs.core_eq]
    linarith [s.hasLongRay.add_le_tubeLength, s.handle.tubeLength_le_core]
  have hB := hr.trans hH.le
  have h1 := N.areCores (Q := Q) (Q' := Q') (z := z) (z' := z') hB (C := mᵀ)
    (fun i j hm => N.isFrameIdentification_symm (hr.trans (H.le_radius 0 le_rfl)) (hQ j i hm))
    (f := 0) (fun _ => contDiff_const) (fun _ => by simp) fun _ _ _ => rfl
  have h2 {j : Fin g ⊕ Fin g} {p : EuclideanSpace ℝ (Fin 3)}
      (hp : p ∈ (N.core (s.right + s.room) j).source) : p ∈ ball 0 B := by
    rw [N.source_core hB] at hp
    exact ball_subset_ball hB hp
  have h3 {i j : Fin g ⊕ Fin g} (hij : m i j ≠ 0) {p : EuclideanSpace ℝ (Fin 3)}
      (hp : p ∈ ball 0 B) : N.coreFunction f' (N.handle j p) = N.coreFunction f (N.handle i p) := by
    rw [N.coreFunction_handle hp, N.coreFunction_handle hp, hff' i j hij]
  have h4 {i j : Fin g × Bool} (hij : Matrix.blockDiagonal (fun e =>
      (Matrix.of fun i j => m (edgeHandle i e) (edgeHandle j e))ᵀ) i j ≠ 0) :
      m (edgeHandle j.1 j.2) (edgeHandle i.1 i.2) ≠ 0 := by
    rw [Matrix.blockDiagonal_apply] at hij
    obtain ⟨h5, h6⟩ := ite_ne_right_iff.1 hij
    rwa [← h5]
  have h5 := N.disjoint_exchangeSide s (m := m) (τ := 1) (G := G) (A' := 0) (φ' := 0)
  refine ⟨exists_isStripExchange hZ h hw hd hε hμ hx₀ (by norm_num) fun e => ?_, ?_, fun j => ?_,
    ⟨fun i j => h1.source_eq _ _, h5, h5, fun {i j} hij => h1.isFrameIdentification (h4 hij), ?_,
      ?_, N.tsupport_boxSide_subset hB hf, ?_, fun {i j} hij p hp => ?_⟩,
    N.isSmooth_boxSide hB hf hH (by norm_num) fun _ => N.field_eq_zero hG,
    N.isSmooth_boxSide hB hf' hH (by norm_num) fun _ => N.field_eq_zero hG',
    fun {e i j} hij {p} hp h0 => ?_⟩
  · exact transpose_block_mem hm hm' e
  · rw [hZ.β_eq, hZ.α_eq]
    have h4 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (N.rayPlace s s.strip j)
    linarith
  · obtain ⟨h4, h5⟩ := stripAngle_ends hZ h hw hd hε hμ hx₀ j
    change -1 * Real.sin _ = 0 ∧ -1 * Real.sin _ = 0
    simp [h4, h5]
  · exact contMDiff_const.mul (Real.contDiff_cos.comp_contMDiff (N.contMDiff_box hB hf))
  · exact (contMDiff_const.mul (Real.contDiff_cos.comp_contMDiff (N.contMDiff_box hB hf'))).neg
  · rw [tsupport, Function.support_neg]
    exact N.tsupport_boxSide_subset hB hf'
  · change -(1 * Real.cos (π / 2 * (1 - N.coreFunction f' (N.handle _ p)))) =
      -1 * Real.cos (π / 2 * (1 - N.coreFunction f (N.handle _ p)))
    rw [h3 (h4 hij) (h2 hp), one_mul, neg_one_mul]
  · have hpr := (N.source_core hB _).le hp
    replace hp := h2 hp
    refine ⟨?_, ?_, ?_⟩
    · change 1 * Real.sin (π / 2 * (1 - N.coreFunction f' (N.handle _ p))) =
        -(-1 * Real.sin (π / 2 * (1 - N.coreFunction f (N.handle _ p))))
      rw [h3 hij hp, one_mul, neg_one_mul, neg_neg]
    · have h6 := hQ _ _ hij
      rw [hGQ, hGQ'] at h6
      change N.exchangeUnit G'.field (N.handle _ p) = N.exchangeUnit G.field (N.handle _ p)
      rw [exchangeUnit, exchangeUnit, zeroCutoff, zeroCutoff, N.coreFunction_handle hp,
        N.coreFunction_handle hp, N.field_handle_eq hμ.ne' hG hG' (hm' _ _ hij)
          ⟨h6.contMDiffOn, h6.contMDiffOn_symm, fun x hx k => neg_injective
            ((map_neg (mfderiv (𝓡 3) (𝓡 3) (N.exchange _ _ (H.radius 0)) x) _).symm.trans
              (h6.mfderiv_eq x hx k))⟩ hp
          (ball_subset_ball (hr.trans (H.le_radius 0 le_rfl)) hpr)]
    · refine (Q'.direction_datum z' _).trans (Eq.trans ?_ (Q.direction_datum z _).symm)
      exact congrArg (fun v : Fin 3 → ℝ => (√(∑ j, v j ^ 2))⁻¹ • v) (hQ' _ _ hij p hp)

/-- **Two copies of the plug can be exchanged.** -/
theorem areSides : ExchangeSide.AreSides (Q.datum z) (Q'.datum z') Z
    (fun e i j => m (edgeHandle i e) (edgeHandle j e)) (N.exchangeSide s m (-1) G A₁ φ₁)
      (N.exchangeSide s m 1 G' A₂ φ₂) :=
  areSides_boxSide hZ h hw hd hε hμ hx₀ hs hH hm hm' hQ hQ' hG hG' hGQ hGQ'
    (fun _ => s.isBox_exchangeBox) (fun _ => s.isBox_exchangeBox) fun _ _ _ => rfl

end

omit [RiemannSurface S] in
/-- **The exchange over families of data**, with one complex structure. -/
theorem exists_forall_isExchange {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d}
    {Z : StripSize g} {G G' : ExactField o} {m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}
    {Q Q' : DataPath M V} {W : Type*} [TopologicalSpace W] [Nonempty W] {z : W → V}
    (hz : Continuous z) (t : V)
    (h : ∀ v, ExchangeSide.AreSides (Q.datum (z v)) (Q'.datum (z v)) Z
      (fun e i j => m (edgeHandle i e) (edgeHandle j e))
        (N.exchangeSide s m (-1) G 0 0) (N.exchangeSide s m 1 G' 0 0))
    {β : ∀ v, (Q.datum (z v)).ZeroTerm} {β' : ∀ v, (Q'.datum (z v)).ZeroTerm}
    (hβ : Continuous fun v => (Q.sliceChange (z v) t).arrowCongr (Q.sliceChange (z v) t) (β v))
    (hβ' : Continuous fun v => (Q'.sliceChange (z v) t).arrowCongr (Q'.sliceChange (z v) t) (β' v))
    (hi : ∀ v, ((Q.datum (z v)).line (.const ℝ (β v))).IsInvertible)
    (hi' : ∀ v, ((Q'.datum (z v)).line (.const ℝ (β' v))).IsInvertible) :
    ∃ J C, AreCopiesStructures (fun v => Q.sliceChange (z v) t) (fun v => Q'.sliceChange (z v) t)
      Z.green (fun v => -(Q.datum (z v)).green (β v)) Z.green
        (fun v => -(Q'.datum (z v)).green (β' v)) J C ∧
      ∀ v, N.IsExchange s Z G G' m (β v) (β' v) (J v) (C v) :=
  (ExchangeSide.exists_areCopiesStructures Q Q' hz t h hβ hβ' hi hi').elim fun C hC =>
    ⟨fun v => (h v).exchange, C, hC, fun v => ⟨h v, rfl, hC.isCopiesStructure v⟩⟩

omit [RiemannSurface S] in
/-- **The exchange for one pair of data.** -/
theorem exists_isExchange {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {Z : StripSize g}
    {G G' : ExactField o} {m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ} {Q Q' : DataPath M V}
    {z : V}
    (h : ExchangeSide.AreSides (Q.datum z) (Q'.datum z) Z
      (fun e i j => m (edgeHandle i e) (edgeHandle j e))
        (N.exchangeSide s m (-1) G 0 0) (N.exchangeSide s m 1 G' 0 0))
    {β : (Q.datum z).ZeroTerm} {β' : (Q'.datum z).ZeroTerm}
    (hi : ((Q.datum z).line (.const ℝ β)).IsInvertible)
    (hi' : ((Q'.datum z).line (.const ℝ β')).IsInvertible) :
    ∃ J C, N.IsExchange s Z G G' m β β' J C := by
  obtain ⟨J, C, -, h1⟩ := exists_forall_isExchange (W := Unit) continuous_const z (fun _ => h)
    continuous_const continuous_const (fun _ => hi) fun _ => hi'
  exact ⟨_, _, h1 ()⟩

end AlignedField

end SeibergWitten.HeegaardPlug
