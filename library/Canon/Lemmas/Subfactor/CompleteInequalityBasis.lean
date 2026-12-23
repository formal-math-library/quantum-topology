import Canon.Lemmas.Subfactor.PimsnerPopa
import Canon.Lemmas.VonNeumann.InfiniteFactor
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Bases

/-!
# Quasi-bases from the complete inequality of Pimsner and Popa

From dualizability to finite index, second half. Let `E` be a conditional expectation of `M` onto
`N` on a separable Hilbert space with `‖∑ xᵢ vᵢ‖² ≤ C ∑ ⟪vᵢ, E (xᵢ⋆ xⱼ) vⱼ⟫` for all finite
families in `M`. A maximal family `b` in `M` that is orthogonal for `E`, with projections
`E (bᵢ⋆ bᵢ)`, is countable, `∑ bᵢ bᵢ⋆ ≤ C`, and only `0` is orthogonal to all of it. If it is
finite it is a quasi-basis; if `N` contains isometries `u` with orthogonal ranges, the single
operator `∑ bᵢ uᵢ⋆` is one. No normality of `E` is used. Thus the index of Kosaki of `E` is finite.

## Main results

* `Subfactor.exists_isQuasiBasis_of_complete_inequality`: the quasi-basis.
* `Subfactor.kosakiIndex_ne_top_of_complete_inequality`: the index is finite.
* `Subfactor.exists_isometry_sequence`: two isometries with orthogonal ranges give a sequence.
* `Subfactor.kosakiIndex_ne_top_of_infinite`: the index is finite over an infinite factor.
-/

open scoped InnerProductSpace NNReal
open VonNeumannAlgebra

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {C : ℝ}

/-- A set of elements of `M` orthogonal for `E`, each nonzero with `E (b⋆ b)` a projection. -/
def IsOrthogonalSet (M : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H))
    (S : Set (H →L[ℂ] H)) : Prop :=
  (∀ b ∈ S, b ∈ M ∧ b ≠ 0 ∧ IsStarProjection (E (star b * b))) ∧
    ∀ b ∈ S, ∀ c ∈ S, b ≠ c → E (star b * c) = 0

section

variable (hE : IsExpectation N M E)
  (hC : ∀ (n : ℕ) (x : Fin n → H →L[ℂ] H), (∀ i, x i ∈ M) → ∀ v : Fin n → H,
    ‖∑ i, x i (v i)‖ ^ 2 ≤ C * (∑ i, ∑ j, ⟪v i, E (star (x i) * x j) (v j)⟫_ℂ).re)
include hC

/-- The inequality makes the expectation faithful. -/
theorem eq_zero_of_map_star_mul_self {x : H →L[ℂ] H} (hx : x ∈ M) (h : E (star x * x) = 0) :
    x = 0 := by
  ext v
  have := hC 1 (fun _ => x) (fun _ => hx) fun _ => v
  simp only [Fin.sum_univ_one, h, zero_apply, inner_zero_right, Complex.zero_re, mul_zero] at this
  simpa using le_antisymm this (sq_nonneg _)

include hE in
/-- A member of an orthogonal set is fixed by its projection. -/
theorem IsOrthogonalSet.mul_map_self {S : Set (H →L[ℂ] H)} (hS : IsOrthogonalSet M E S)
    {b : H →L[ℂ] H} (hb : b ∈ S) : b * E (star b * b) = b := by
  obtain ⟨hbM, -, hp⟩ := hS.1 b hb
  set p := E (star b * b)
  have hbbM : star b * b ∈ M := mul_mem (star_mem hbM) hbM
  have hpN : p ∈ N := hE.map_mem hbbM
  have hpM : p ∈ M := hE.le hpN
  have hd : b * (1 - p) ∈ M := mul_mem hbM (sub_mem (one_mem M) hpM)
  refine (sub_eq_zero.mp ?_).symm
  rw [show b - b * p = b * (1 - p) by rw [mul_sub, mul_one]]
  refine eq_zero_of_map_star_mul_self hC hd ?_
  have hqN : 1 - p ∈ N := sub_mem (one_mem N) hpN
  rw [star_mul, hp.one_sub.isSelfAdjoint.star_eq,
    show (1 - p) * star b * (b * (1 - p)) = (1 - p) * (star b * b) * (1 - p) by
      simp only [mul_assoc], hE.map_mul_mul hqN hbbM hqN]
  change (1 - p) * p * (1 - p) = 0
  rw [sub_mul, one_mul, hp.isIdempotentElem.eq, sub_self, zero_mul]

/-- The rows of an orthogonal set are bounded by `√C`. -/
theorem IsOrthogonalSet.norm_sum_apply_sq_le (hC0 : 0 ≤ C) {S : Set (H →L[ℂ] H)}
    (hS : IsOrthogonalSet M E S) (t : Finset S) (w : S → H) :
    ‖∑ b ∈ t, (b : H →L[ℂ] H) (w b)‖ ^ 2 ≤ C * ∑ b ∈ t, ‖w b‖ ^ 2 := by
  classical
  let e : Fin t.card ≃ t := t.equivFin.symm
  have h := hC t.card (fun i => ((e i : S) : H →L[ℂ] H)) (fun i => (hS.1 _ (e i : S).2).1)
    fun i => w (e i)
  have hlhs : ∑ i, ((e i : S) : H →L[ℂ] H) (w (e i)) = ∑ b ∈ t, (b : H →L[ℂ] H) (w b) := by
    rw [← Finset.sum_coe_sort t, ← Equiv.sum_comp e]
  rw [hlhs] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC0)
  rw [← Finset.sum_coe_sort t (fun b => ‖w b‖ ^ 2), ← Equiv.sum_comp e, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hji => ?_) (fun h => absurd (Finset.mem_univ i) h)]
  · have hp := (hS.1 _ (e i : S).2).2.2
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine ((E _).le_opNorm _).trans ?_
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    exact hp.norm_le
  · rw [hS.2 _ (e i : S).2 _ (e j : S).2 fun h => hji
      (e.injective (Subtype.ext (Subtype.ext h))).symm, zero_apply, inner_zero_right]

/-- The sum of `‖b⋆ ξ‖²` over an orthogonal set is at most `C ‖ξ‖²`. -/
theorem IsOrthogonalSet.sum_norm_adjoint_sq_le (hC0 : 0 ≤ C) {S : Set (H →L[ℂ] H)}
    (hS : IsOrthogonalSet M E S) (t : Finset S) (ξ : H) :
    ∑ b ∈ t, ‖star (b : H →L[ℂ] H) ξ‖ ^ 2 ≤ C * ‖ξ‖ ^ 2 := by
  set η := ∑ b ∈ t, (b : H →L[ℂ] H) (star (b : H →L[ℂ] H) ξ) with hη
  set q := ∑ b ∈ t, ‖star (b : H →L[ℂ] H) ξ‖ ^ 2 with hq
  have h1 : ‖η‖ ^ 2 ≤ C * q := hS.norm_sum_apply_sq_le hC hC0 t _
  have h2 : q = (⟪ξ, η⟫_ℂ).re := by
    rw [hη, inner_sum, Complex.re_sum, hq]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  have h3 : q ≤ ‖ξ‖ * ‖η‖ := h2 ▸ (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun b _ => sq_nonneg _
  rcases hq0.eq_or_lt with h | h
  · rw [← h]; positivity
  have h4 : q ^ 2 ≤ ‖ξ‖ ^ 2 * ‖η‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hq0 h3 2
  have h5 : q * q ≤ C * ‖ξ‖ ^ 2 * q := by
    rw [← sq, show C * ‖ξ‖ ^ 2 * q = ‖ξ‖ ^ 2 * (C * q) by ring]
    exact h4.trans (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
  exact le_of_mul_le_mul_right h5 h

/-- On a separable Hilbert space an orthogonal set is countable. -/
theorem IsOrthogonalSet.countable [TopologicalSpace.SeparableSpace H] (hC0 : 0 ≤ C)
    {S : Set (H →L[ℂ] H)} (hS : IsOrthogonalSet M E S) : Countable S := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense H
  have hsum : ∀ ξ : H, Summable fun b : S => ‖star (b : H →L[ℂ] H) ξ‖ ^ 2 := fun ξ =>
    summable_of_sum_le (fun b => sq_nonneg _) fun t => hS.sum_norm_adjoint_sq_le hC hC0 t ξ
  have hcover : (Set.univ : Set S) ⊆
      ⋃ ξ ∈ D, Function.support fun b : S => ‖star (b : H →L[ℂ] H) ξ‖ ^ 2 := by
    intro b _
    by_contra h
    simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at h
    refine (hS.1 b b.2).2.1 (star_eq_zero.mp (ContinuousLinearMap.ext fun v => ?_))
    have hcl : ∀ ξ ∈ D, star (b : H →L[ℂ] H) ξ = (0 : H →L[ℂ] H) ξ := fun ξ hξ => by
      simpa using h ξ hξ
    exact congrFun (Continuous.ext_on hDd (star (b : H →L[ℂ] H)).continuous continuous_const
      fun ξ hξ => by simpa using hcl ξ hξ) v
  exact Set.countable_univ_iff.mp
    (Set.Countable.mono hcover (hDc.biUnion fun ξ _ => (hsum ξ).countable_support))

omit hC in
/-- There is a maximal orthogonal set. -/
theorem exists_maximal_isOrthogonalSet :
    ∃ S, IsOrthogonalSet M E S ∧ ∀ T, IsOrthogonalSet M E T → S ⊆ T → T = S := by
  obtain ⟨S, hS⟩ := zorn_subset {S | IsOrthogonalSet M E S} fun c hc hchain => by
    refine ⟨⋃₀ c, ⟨fun b ⟨s, hs, hbs⟩ => (hc hs).1 b hbs, fun b hb b' hb' hne => ?_⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
    obtain ⟨s, hs, hbs⟩ := hb
    obtain ⟨s', hs', hbs'⟩ := hb'
    rcases hchain.total hs hs' with h | h
    · exact (hc hs').2 b (h hbs) b' hbs' hne
    · exact (hc hs).2 b hbs b' (h hbs') hne
  exact ⟨S, hS.1, fun T hT hST => (hST.antisymm (hS.2 hT hST)).symm⟩

include hE in
/-- Only zero is orthogonal to a maximal orthogonal set. -/
theorem eq_zero_of_orthogonal_to_maximal {S : Set (H →L[ℂ] H)} (hS : IsOrthogonalSet M E S)
    (hmax : ∀ T, IsOrthogonalSet M E T → S ⊆ T → T = S) {x : H →L[ℂ] H} (hx : x ∈ M)
    (h : ∀ b ∈ S, E (star b * x) = 0) : x = 0 := by
  by_contra hx0
  have hxx : star x * x ∈ M := mul_mem (star_mem hx) hx
  have ha : E (star x * x) ∈ N := hE.map_mem hxx
  obtain ⟨e, k, heN, hkN, he, he0, hk, -, hkake⟩ := VonNeumannAlgebra.exists_gap_projection N ha
    (hE.map_nonneg hxx (star_mul_self_nonneg x))
    fun h0 => hx0 (eq_zero_of_map_star_mul_self hC hx h0)
  set y := x * (k * e) with hy
  have hkeN : k * e ∈ N := mul_mem hkN heN
  have hyM : y ∈ M := mul_mem hx (hE.le hkeN)
  have hyy : E (star y * y) = e := by
    rw [hy, star_mul, show star (k * e) * star x * (x * (k * e)) =
      star (k * e) * (star x * x) * (k * e) by simp only [mul_assoc],
      hE.map_mul_mul (star_mem hkeN) hxx hkeN, star_mul, hk.star_eq, he.isSelfAdjoint.star_eq,
      show e * k * E (star x * x) * (k * e) = e * (k * E (star x * x) * k * e) by
        simp only [mul_assoc], hkake, he.isIdempotentElem.eq]
  have hby : ∀ b ∈ S, E (star b * y) = 0 := fun b hb => by
    have h1 := hE.map_mul_mul (one_mem N) (mul_mem (star_mem (hS.1 b hb).1) hx) hkeN
    rw [one_mul, one_mul, h b hb, zero_mul] at h1
    rw [hy, ← mul_assoc, h1]
  have hyb : ∀ b ∈ S, E (star y * b) = 0 := fun b hb => by
    have h1 := hE.map_star (mul_mem (star_mem (hS.1 b hb).1) hyM)
    rwa [hby b hb, star_zero, star_mul, star_star] at h1
  have hy0 : y ≠ 0 := fun h0 => he0 (by rw [← hyy, h0, mul_zero, hE.map_zero])
  have hyS : y ∉ S := fun hyS => he0 (by rw [← hyy]; exact hby y hyS)
  refine hyS (hmax (insert y S) ⟨fun b hb => ?_, fun b hb c hc hne => ?_⟩
    (Set.subset_insert y S) ▸ Set.mem_insert y S)
  · rcases hb with rfl | hb
    · exact ⟨hyM, hy0, hyy ▸ he⟩
    · exact hS.1 b hb
  · rcases hb with rfl | hb <;> rcases hc with rfl | hc
    · exact absurd rfl hne
    · exact hyb c hc
    · exact hby b hb
    · exact hS.2 b hb c hc hne

include hE in
/-- For an orthogonal set the coefficient of `b` absorbs the projection of `b`. -/
theorem IsOrthogonalSet.map_mul_map {S : Set (H →L[ℂ] H)} (hS : IsOrthogonalSet M E S)
    {b : H →L[ℂ] H} (hb : b ∈ S) {x : H →L[ℂ] H} (hx : x ∈ M) :
    E (star b * b) * E (star b * x) = E (star b * x) := by
  obtain ⟨hbM, -, hp⟩ := hS.1 b hb
  have hpN : E (star b * b) ∈ N := hE.map_mem (mul_mem (star_mem hbM) hbM)
  have h := hE.map_mul_mul hpN (mul_mem (star_mem hbM) hx) (one_mem N)
  rw [mul_one, mul_one, ← mul_assoc] at h
  nth_rw 1 [← hp.isSelfAdjoint.star_eq] at h
  rw [← star_mul, hS.mul_map_self hE hC hb] at h
  exact h.symm

include hE in
/-- A finite maximal orthogonal set is a quasi-basis; an infinite one becomes a single element by
isometries with orthogonal ranges. -/
theorem exists_isQuasiBasis_of_complete_inequality [TopologicalSpace.SeparableSpace H]
    (hC0 : 0 ≤ C) (u : ℕ → H →L[ℂ] H) (hu : ∀ i, u i ∈ N)
    (hu1 : ∀ i, star (u i) * u i = 1) (hu0 : ∀ i j, i ≠ j → star (u i) * u j = 0) :
    ∃ b : H →L[ℂ] H, IsQuasiBasis M E fun _ : Fin 1 => b := by
  classical
  obtain ⟨S, hS, hmax⟩ := exists_maximal_isOrthogonalSet (M := M) (E := E)
  have := hS.countable hC hC0
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat S
  have hu0' : ∀ i j : S, i ≠ j → star (u (f i)) * u (f j) = 0 := fun i j h =>
    hu0 _ _ fun e => h (hf e)
  -- Bessel for the isometries
  have hbessel : ∀ (t : Finset S) (v : H), ∑ i ∈ t, ‖star (u (f i)) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    intro t v
    set η := ∑ i ∈ t, u (f i) (star (u (f i)) v) with hη
    have h1 : ∀ i ∈ t, star (u (f i)) η = star (u (f i)) v := fun i hi => by
      rw [hη, map_sum, Finset.sum_eq_single i (fun j _ hji => ?_) (fun h => absurd hi h)]
      · rw [← mul_apply_eq_comp, hu1, one_apply_eq_self]
      · rw [← mul_apply_eq_comp, hu0' i j hji.symm, zero_apply]
    set q := ∑ i ∈ t, ‖star (u (f i)) v‖ ^ 2 with hq
    have h2 : ∀ z : H, (⟪z, η⟫_ℂ).re =
        ∑ i ∈ t, (⟪star (u (f i)) z, star (u (f i)) v⟫_ℂ).re := fun z => by
      rw [hη, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
    have h3 : ‖η‖ ^ 2 = q := by
      have h4 : (⟪η, η⟫_ℂ).re = q := by
        rw [h2, hq]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [h1 i hi, inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [← h4, inner_self_eq_norm_sq_to_K]
      norm_cast
    have h5 : q = (⟪v, η⟫_ℂ).re := by
      rw [h2, hq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    nlinarith [(Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) v η), norm_nonneg η,
      norm_nonneg v, sq_nonneg (‖η‖ - ‖v‖)]
  have hbound : ∀ (t : Finset S) (v : H), ‖∑ i ∈ t, (i : H →L[ℂ] H) (star (u (f i)) v)‖ ≤
      Real.sqrt C * ‖v‖ := by
    intro t v
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, Real.sq_sqrt hC0]
    exact (hS.norm_sum_apply_sq_le hC hC0 t _).trans
      (mul_le_mul_of_nonneg_left (hbessel t v) hC0)
  have hsummable : ∀ v : H, Summable fun i : S => (i : H →L[ℂ] H) (star (u (f i)) v) := by
    intro v
    rw [summable_iff_vanishing_norm]
    intro ε hε
    have hs : Summable fun i : S => ‖star (u (f i)) v‖ ^ 2 :=
      summable_of_sum_le (fun i => sq_nonneg _) fun t => hbessel t v
    have hδ : 0 < ε ^ 2 / (C + 1) := by positivity
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hs _ hδ
    refine ⟨s, fun t ht => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    have h1 := (le_abs_self _).trans_lt (hs t ht)
    rw [lt_div_iff₀ (by positivity)] at h1
    have h2 := hS.norm_sum_apply_sq_le hC hC0 t fun i => star (u (f i)) v
    nlinarith [Finset.sum_nonneg fun i (_ : i ∈ t) => sq_nonneg ‖star (u (f i)) v‖]
  let B₀ : H →ₗ[ℂ] H :=
    { toFun := fun v => ∑' i : S, (i : H →L[ℂ] H) (star (u (f i)) v)
      map_add' := fun v w => by
        simp only [map_add]
        exact (hsummable v).tsum_add (hsummable w)
      map_smul' := fun c v => by
        simp only [map_smul, RingHom.id_apply]
        exact (hsummable v).tsum_const_smul c }
  let B : H →L[ℂ] H := B₀.mkContinuous (Real.sqrt C) fun v =>
    le_of_tendsto ((hsummable v).hasSum.norm) (Filter.Eventually.of_forall fun t => hbound t v)
  have hBapply : ∀ v, B v = ∑' i : S, (i : H →L[ℂ] H) (star (u (f i)) v) := fun v => rfl
  have hBM : B ∈ M := by
    rw [← M.commutant_commutant, mem_commutant_iff]
    intro g hg
    ext v
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hBapply, hBapply, g.map_tsum (hsummable v)]
    refine tsum_congr fun i => ?_
    have h1 : g ((i : H →L[ℂ] H) (star (u (f i)) v)) = (i : H →L[ℂ] H) (g (star (u (f i)) v)) :=
      congrArg (fun T : H →L[ℂ] H => T (star (u (f i)) v))
        (mem_commutant_iff.mp hg _ (hS.1 i i.2).1).symm
    have h2 : g (star (u (f i)) v) = star (u (f i)) (g v) :=
      congrArg (fun T : H →L[ℂ] H => T v)
        (mem_commutant_iff.mp hg _ (hE.le (star_mem (hu (f i))))).symm
    rw [h1, h2]
  have hBu : ∀ i : S, B * u (f i) = (i : H →L[ℂ] H) := fun i => by
    ext v
    rw [mul_apply_eq_comp, hBapply, tsum_eq_single i fun j hj => ?_]
    · rw [← mul_apply_eq_comp (star (u (f i))), hu1, one_apply_eq_self]
    · rw [← mul_apply_eq_comp (star (u (f j))), hu0' j i hj, zero_apply, map_zero]
  -- the coefficient of `B` along `b`
  have hcoef : ∀ i : S, E (star (i : H →L[ℂ] H) * B) =
      E (star (i : H →L[ℂ] H) * i) * star (u (f i)) := by
    intro i
    have hiM := (hS.1 i i.2).1
    have hTN : E (star (i : H →L[ℂ] H) * B) ∈ N := hE.map_mem (mul_mem (star_mem hiM) hBM)
    have hTu : ∀ j : S, E (star (i : H →L[ℂ] H) * B) * u (f j) =
        E (star (i : H →L[ℂ] H) * j) := fun j => by
      have h := hE.map_mul_mul (one_mem N) (mul_mem (star_mem hiM) hBM) (hu (f j))
      rw [one_mul, one_mul, mul_assoc, hBu] at h
      exact h.symm
    set R := E (star (i : H →L[ℂ] H) * B) - E (star (i : H →L[ℂ] H) * i) * star (u (f i)) with hR
    have hRN : R ∈ N :=
      sub_mem hTN (mul_mem (hE.map_mem (mul_mem (star_mem hiM) hiM)) (star_mem (hu _)))
    have hRu : ∀ j : S, R * u (f j) = 0 := fun j => by
      rw [hR, sub_mul, hTu, mul_assoc]
      by_cases h : i = j
      · subst h
        rw [hu1, mul_one, sub_self]
      · rw [hu0' i j h, mul_zero, sub_zero, hS.2 i i.2 j j.2 fun e => h (Subtype.ext e)]
    have huR : ∀ j : S, star (u (f j)) * star R = 0 := fun j => by
      rw [← star_mul, hRu, star_zero]
    have hBR : B * star R = 0 := by
      ext v
      rw [mul_apply_eq_comp, hBapply, zero_apply]
      convert tsum_zero with j
      rw [← mul_apply_eq_comp (star (u (f j))), huR, zero_apply, map_zero]
    have hTR : E (star (i : H →L[ℂ] H) * B) * star R = 0 := by
      have h := hE.map_mul_mul (one_mem N) (mul_mem (star_mem hiM) hBM) (star_mem hRN)
      rw [one_mul, one_mul, mul_assoc, hBR, mul_zero, hE.map_zero] at h
      exact h.symm
    have hRR : R * star R = 0 := by
      conv_lhs => arg 1; rw [hR]
      rw [sub_mul, hTR, mul_assoc, huR, mul_zero, sub_zero]
    exact sub_eq_zero.mp ((CStarRing.mul_star_self_eq_zero_iff R).mp hRR)
  refine ⟨B, fun _ => hBM, fun x hx => ?_⟩
  rw [Fin.sum_univ_one]
  have haN : E (star B * x) ∈ N := hE.map_mem (mul_mem (star_mem hBM) hx)
  refine (sub_eq_zero.mp (eq_zero_of_orthogonal_to_maximal hE hC hS hmax
    (sub_mem hx (mul_mem hBM (hE.le haN))) fun b hb => ?_)).symm
  obtain ⟨hbM, -, -⟩ := hS.1 b hb
  have hub : star (u (f ⟨b, hb⟩)) * E (star B * x) = E (star b * x) := by
    have h := hE.map_mul_mul (star_mem (hu (f ⟨b, hb⟩))) (mul_mem (star_mem hBM) hx) (one_mem N)
    rw [mul_one, mul_one, ← mul_assoc, ← star_mul, hBu] at h
    exact h.symm
  have h2 : E (star b * (B * E (star B * x))) = E (star b * B) * E (star B * x) := by
    have h := hE.map_mul_mul (one_mem N) (mul_mem (star_mem hbM) hBM) haN
    rwa [one_mul, one_mul, mul_assoc] at h
  rw [mul_sub, hE.map_sub (mul_mem (star_mem hbM) hx)
    (mul_mem (star_mem hbM) (mul_mem hBM (hE.le haN))), h2, hcoef ⟨b, hb⟩, mul_assoc, hub,
    hS.map_mul_map hE hC hb hx, sub_self]

include hE in
/-- Between factors on a separable space the index of Kosaki is finite under the complete
inequality, when the smaller factor has a sequence of isometries with orthogonal ranges. -/
theorem kosakiIndex_ne_top_of_complete_inequality [TopologicalSpace.SeparableSpace H]
    [Nontrivial H] (hN : N.IsFactorB) (hM : M.IsFactorB) (hC0 : 0 ≤ C) (u : ℕ → H →L[ℂ] H)
    (hu : ∀ i, u i ∈ N) (hu1 : ∀ i, star (u i) * u i = 1)
    (hu0 : ∀ i j, i ≠ j → star (u i) * u j = 0) : kosakiIndex N M E ≠ ⊤ := by
  obtain ⟨b, hb⟩ := exists_isQuasiBasis_of_complete_inequality hE hC hC0 u hu hu1 hu0
  have hbb : b * star b ∈ M := mul_mem (hb.mem 0) (star_mem (hb.mem 0))
  obtain ⟨c, hc⟩ := hM _ hbb (mem_commutant_iff.mpr fun x hx => by
    simpa using hb.sum_mul_star_comm hE hx)
  obtain ⟨r, rfl⟩ := exists_nnreal_of_smul_one_nonneg (hc ▸ mul_star_self_nonneg b)
  rw [kosakiIndex_eq_quasiBasisIndex hN hM hE,
    quasiBasisIndex_eq hE hb (r := r) (by simpa using hc)]
  exact ENNReal.coe_ne_top

end

/-- Two isometries with orthogonal ranges give a sequence of them. -/
theorem exists_isometry_sequence {s t : H →L[ℂ] H} (hs : s ∈ N) (ht : t ∈ N)
    (hss : star s * s = 1) (htt : star t * t = 1) (hst : star s * t = 0) :
    ∃ u : ℕ → H →L[ℂ] H, (∀ i, u i ∈ N) ∧ (∀ i, star (u i) * u i = 1) ∧
      ∀ i j, i ≠ j → star (u i) * u j = 0 := by
  have hpow : ∀ n : ℕ, star (t ^ n) * t ^ n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', star_mul, mul_assoc, ← mul_assoc (star t), htt, one_mul, ih]
  have hlt : ∀ i j, i < j → star (t ^ i * s) * (t ^ j * s) = 0 := fun i j hij => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    rw [star_mul, show i + k + 1 = i + (k + 1) from add_assoc i k 1, pow_add, pow_succ', mul_assoc,
      mul_assoc (t ^ i), ← mul_assoc (star (t ^ i)), hpow, one_mul, mul_assoc t, ← mul_assoc,
      hst, zero_mul]
  refine ⟨fun n => t ^ n * s, fun n => mul_mem (pow_mem ht n) hs, fun n => ?_, fun i j hij => ?_⟩
  · rw [star_mul, mul_assoc, ← mul_assoc (star (t ^ n)), hpow, one_mul, hss]
  · rcases hij.lt_or_gt with h | h
    · exact hlt i j h
    · simpa using congrArg star (hlt j i h)

/-- Over an infinite factor on a separable space the complete inequality gives a finite index. -/
theorem kosakiIndex_ne_top_of_infinite [TopologicalSpace.SeparableSpace H] [Nontrivial H]
    (hE : IsExpectation N M E)
    (hC : ∀ (n : ℕ) (x : Fin n → H →L[ℂ] H), (∀ i, x i ∈ M) → ∀ v : Fin n → H,
      ‖∑ i, x i (v i)‖ ^ 2 ≤ C * (∑ i, ∑ j, ⟪v i, E (star (x i) * x j) (v j)⟫_ℂ).re)
    (hC0 : 0 ≤ C) (hN : N.IsFactorB) (hM : M.IsFactorB) {v : H →L[ℂ] H} (hvN : v ∈ N)
    (hv : star v * v = 1) (hv' : v * star v ≠ 1) : kosakiIndex N M E ≠ ⊤ := by
  obtain ⟨s, hs, t, ht, hss, htt, hst⟩ := exists_two_isometries N hN hvN hv hv'
  obtain ⟨u, hu, hu1, hu0⟩ := exists_isometry_sequence hs ht hss htt hst
  exact kosakiIndex_ne_top_of_complete_inequality hE hC hN hM hC0 u hu hu1 hu0

end Subfactor
