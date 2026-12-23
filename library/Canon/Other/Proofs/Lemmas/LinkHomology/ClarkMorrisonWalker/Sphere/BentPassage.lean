import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.BentEvents
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.SweepPlan
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.ElementaryExamples
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.RestingCrossings

/-!
# The top passing one point

In a passage the angle rests at a right angle and the bend changes only over a small disc round
a point `q`, over which the top is the line `y = H (c - e x)` at the time of passing and moves
there. For small discs the rest over the disc is known: windows about its parameters over `q`, and
no double point but `q`.

## Main definitions

* `Link.FarArc.IsPassage`.

## Main results

* `Link.FarArc.IsPassage.image_diff_eq`, `Link.FarArc.IsPassage.notMem_roundDisc`;
* `Link.FarArc.eventually_notMem_roundDisc_double`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology Real
open Real (sin cos)

namespace Canon

namespace Link.FarArc

variable {L : Link} (F : L.FarArc)

/-- On `[s₀, s₁]` only the bend over the disc of radius `r` round `q` changes, and at `τ` the top
passes `q` on the line of slope `e` at the level `c`, being clear elsewhere. -/
structure IsPassage (θ : ℝ → ℝ) (d : ℝ → ℝ → ℝ) (e c : ℝ) (q : ℝ × ℝ) (r s₀ s₁ τ : ℝ) : Prop where
  mem : τ ∈ Ioo s₀ s₁
  nonneg : 0 ≤ s₀
  le_one : s₁ ≤ 1
  angle : ∀ s ∈ Icc s₀ s₁, θ s = π / 2
  moves : ∀ s ∈ Icc s₀ s₁, ∀ x, d s x = d τ x ∨
    (x, F.height * d s x) ∈ openRoundDisc q r ∧ (x, F.height * d τ x) ∈ openRoundDisc q r
  line : ∀ᶠ x in 𝓝 q.1, d τ x = c - e * x
  speed : deriv (fun s => d s q.1) τ ≠ 0
  clearAway : F.IsClearAway (fun x => cos (θ τ) + d τ x) q
  rest_eq : ∀ i t, ¬F.OnArc i t → L.shadow i t ∈ roundDisc q r →
    L.curve i t 1 = F.height * (cos (θ τ) + d τ (L.curve i t 0)) → L.shadow i t = q

variable {F} {θ : ℝ → ℝ} {d : ℝ → ℝ → ℝ} {e c r s₀ s₁ τ : ℝ} {q : ℝ × ℝ}

theorem abs_sub_le_of_mem_roundDisc (hr : 0 ≤ r) {y : ℝ × ℝ} (h : y ∈ roundDisc q r) :
    |y.1 - q.1| ≤ r := by
  have h' : (y.1 - q.1) ^ 2 + (y.2 - q.2) ^ 2 ≤ r ^ 2 := h
  exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (y.2 - q.2)]) hr

theorem abs_sub_le_of_mem_openRoundDisc (hr : 0 ≤ r) {y : ℝ × ℝ} (h : y ∈ openRoundDisc q r) :
    |y.1 - q.1| ≤ r :=
  abs_sub_le_of_mem_roundDisc hr
    (closure_openRoundDisc_subset q r (subset_closure h))

/-- Every component is over two places of the axis. -/
theorem exists_apply_zero_ne (hL : L.IsGeneric) (i : Fin L.numComponents) (x₀ : ℝ) :
    ∃ t, L.curve i t 0 ≠ x₀ := by
  by_contra! h
  obtain ⟨t, -, ht⟩ := exists_deriv_eq_zero (f := fun s => L.curve i s 1) one_pos
    (contDiff_euclidean.1 (L.smooth i) 1).continuous.continuousOn
    (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1)
      (by simpa using (L.periodic i 0).symm))
  refine hL.immersed i t ?_
  rw [deriv_shadow, ht, show (fun s => L.curve i s 0) = fun _ => x₀ from funext h]
  simp

/-- Over the interior of the ball the rest stays rest nearby. -/
theorem eventually_not_onArc {i : Fin L.numComponents} {t : ℝ} (h : ¬F.OnArc i t)
    (hx : |L.curve i t 0| < F.radius) : ∀ᶠ s in 𝓝 t, ¬F.OnArc i s := by
  have hy : L.curve i t 1 < F.height :=
    ((le_abs_self _).trans ((PiLp.norm_apply_le (L.curve i t) 1).trans
      (F.norm_le_of_not_onArc h))).trans_lt F.radius_lt_height
  filter_upwards [(contDiff_euclidean.1 (L.smooth i) 1).continuous.continuousAt.eventually
      (eventually_lt_nhds hy),
    (contDiff_euclidean.1 (L.smooth i) 0).continuous.abs.continuousAt.eventually
      (eventually_lt_nhds hx)] with s hsy hsx hs
  obtain ⟨rfl, -⟩ := id hs
  exact hsy.ne (straight_of_onArc hs hsx.le).1

theorem IsTurnPair.onTop_of_onArc {a b : ℝ} (hT : F.IsTurnPair a b) {i : Fin L.numComponents}
    {t : ℝ} (h : F.OnArc i t) (hx : |L.curve i t 0| ≤ F.radius) : F.OnTop a b i t := by
  obtain ⟨rfl, k, hk, he⟩ := F.exists_eq_of_onArc h
  exact ⟨rfl, k, hT.mem_Ioo_of_abs_le hk (he ▸ hx)⟩

theorem IsTurnPair.onArc_of_onTop {a b : ℝ} (hT : F.IsTurnPair a b) {i : Fin L.numComponents}
    {t : ℝ} (h : F.OnTop a b i t) : F.OnArc i t := by
  obtain ⟨hi, k, hk⟩ := h
  exact ⟨Fin.ext hi, k,
    ⟨hT.first_lt.trans hk.1, hk.2.trans hT.lt_last⟩⟩

variable (F) in
/-- For small discs round `q` the double points of the rest over the disc are at `q`. -/
theorem eventually_notMem_roundDisc_double (hL : L.IsGeneric) (q : ℝ × ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p p' : Fin L.numComponents × ℝ, ¬SameParam p p' →
      L.shadow p.1 p.2 = L.shadow p'.1 p'.2 → L.shadow p.1 p.2 ≠ q →
        L.shadow p.1 p.2 ∉ roundDisc q r := by
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ v ∈ (fun p : Fin L.numComponents × ℝ => L.shadow p.1 p.2) ''
        {p | p.2 ∈ Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p}, v ≠ q → v ∉ roundDisc q r :=
    (hL.finite_doublePoints.image _).eventually_all.2 fun v _ =>
      eventually_imp_distrib_left.2 fun hv => eventually_notMem_roundDisc hv
  filter_upwards [h] with r hr p p' hne he hq
  have hp := L.sameParam_fract' p
  rw [L.shadow_eq_of_sameParam hp] at hq ⊢
  refine hr _ ⟨(p.1, Int.fract p.2), ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩, rfl⟩ hq
  refine L.isDoublePoint_of_eq (q := p') ?_ fun hs => hne (hp.symm.trans (SameParam.symm hs))
  exact he.symm.trans (L.shadow_eq_of_sameParam hp)

namespace IsPassage

variable (h : F.IsPassage θ d e c q r s₀ s₁ τ)

include h

theorem cos_eq_zero {s : ℝ} (hs : s ∈ Icc s₀ s₁) : cos (θ s) = 0 := by
  rw [h.angle s hs, Real.cos_pi_div_two]

theorem eventually_cos_eq_zero : ∀ᶠ s in 𝓝 τ, cos (θ s) = 0 :=
  (Icc_mem_nhds h.mem.1 h.mem.2 : _ ∈ 𝓝 τ) |> fun hn => by
    filter_upwards [hn] with s hs using h.cos_eq_zero hs

theorem mem_Icc : τ ∈ Icc s₀ s₁ :=
  Ioo_subset_Icc_self h.mem

/-- Where the curves of two times differ both project into the disc. -/
theorem eq_or_mem {σ : ℝ → ℝ} (hσ : ∀ s, σ s = θ s ∨ σ s = -θ s)
    (hσc : ∀ s ∈ Icc s₀ s₁, σ s = σ τ) (hr : 0 ≤ r) (hqR : |q.1| + r < F.radius) {s : ℝ}
    (hs : s ∈ Icc s₀ s₁) (i : Fin L.numComponents) (t : ℝ) :
    F.bentCurve (σ s) (d s) i t = F.bentCurve (σ τ) (d τ) i t ∨
      (F.bentCurve (σ s) (d s) i t 0, F.bentCurve (σ s) (d s) i t 1) ∈ openRoundDisc q r ∧
      (F.bentCurve (σ τ) (d τ) i t 0, F.bentCurve (σ τ) (d τ) i t 1) ∈ openRoundDisc q r := by
  classical
  have hcos : cos (σ τ) = 0 := by
    rcases hσ τ with e | e <;> simp [e, h.cos_eq_zero h.mem_Icc]
  by_cases harc : F.OnArc i t
  swap
  · exact .inl (by simp [bentCurve, harc])
  rcases h.moves s hs (L.curve i t 0) with e | ⟨e₁, e₂⟩
  · refine .inl ?_
    simp only [bentCurve, if_pos harc, hσc s hs]
    ext l
    fin_cases l <;> simp [bendPoint, e]
  · refine .inr ?_
    have hx := abs_sub_le_of_mem_openRoundDisc hr e₁
    have hxR : |L.curve i t 0| ≤ F.radius := by
      linarith [abs_sub_abs_le_abs_sub (L.curve i t 0) q.1]
    obtain ⟨rfl, -⟩ := id harc
    have hy := (straight_of_onArc harc hxR).1
    simp only [bentCurve, if_pos harc, hσc s hs, bendPoint, hcos, zero_add, hy,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_comm _ F.height]
    exact ⟨e₁, e₂⟩

/-- Outside the cylinder over the disc the link rests. -/
theorem image_diff_eq {σ : ℝ → ℝ} (hσ : ∀ s, σ s = θ s ∨ σ s = -θ s)
    (hσc : ∀ s ∈ Icc s₀ s₁, σ s = σ τ) {β : ℝ} (hb : F.IsBend β σ d) (hr : 0 ≤ r)
    (hqR : |q.1| + r < F.radius) {s : ℝ} (hs : s ∈ Icc s₀ s₁) :
    (hb.stage s).image \ cylinderOver (openRoundDisc q r) =
      (hb.stage τ).image \ cylinderOver (openRoundDisc q r) := by
  ext x
  simp only [Link.image, Set.mem_sdiff, mem_iUnion, mem_range]
  constructor <;> rintro ⟨⟨i, t, rfl⟩, hx⟩ <;> refine ⟨⟨i, t, ?_⟩, hx⟩ <;>
    rcases h.eq_or_mem hσ hσc hr hqR hs i t with e | ⟨e₁, e₂⟩
  · exact e.symm
  · exact absurd e₁ hx
  · exact e
  · exact absurd e₂ hx

/-- At the time of passing every other meeting is outside the closed disc. -/
theorem notMem_roundDisc {a b : ℝ} (hT : F.IsTurnPair a b) {σ : ℝ → ℝ}
    (hσ : ∀ s, σ s = θ s ∨ σ s = -θ s) {hd : ContDiff ℝ ∞ (d τ)} {hf : F.Fits (σ τ) (d τ)}
    (hr : 0 ≤ r) (hqR : |q.1| + r < F.radius)
    (hdbl : ∀ p p' : Fin L.numComponents × ℝ, ¬SameParam p p' →
      L.shadow p.1 p.2 = L.shadow p'.1 p'.2 → L.shadow p.1 p.2 ≠ q →
        L.shadow p.1 p.2 ∉ roundDisc q r)
    {p p' : Fin L.numComponents × ℝ} (hne : ¬SameParam p p')
    (he : (F.bentLink (σ τ) (d τ) hd hf).shadow p.1 p.2 =
      (F.bentLink (σ τ) (d τ) hd hf).shadow p'.1 p'.2)
    (hq : (F.bentLink (σ τ) (d τ) hd hf).shadow p.1 p.2 ≠ q) :
    (F.bentLink (σ τ) (d τ) hd hf).shadow p.1 p.2 ∉ roundDisc q r := by
  intro hin
  have hcos : cos (σ τ) = cos (θ τ) := by rcases hσ τ with e | e <;> simp [e]
  have mixed : ∀ {p p' : Fin L.numComponents × ℝ}, F.OnArc p.1 p.2 → ¬F.OnArc p'.1 p'.2 →
      (F.bentLink (σ τ) (d τ) hd hf).shadow p.1 p.2 =
        (F.bentLink (σ τ) (d τ) hd hf).shadow p'.1 p'.2 →
      L.shadow p'.1 p'.2 ∈ roundDisc q r → L.shadow p'.1 p'.2 = q := fun hp hp' he hin => by
    refine h.rest_eq _ _ hp' hin ?_
    rw [← hcos]
    exact (F.top_of_meets hp hp' he).2.1
  by_cases hp : F.OnArc (L := L) p.1 p.2 <;> by_cases hp' : F.OnArc (L := L) p'.1 p'.2
  · have hz := (hT.zero_of_meets hp hp' hne he).2.2.1
    have hx := abs_sub_le_of_mem_roundDisc hr hin
    rw [F.shadow_bentLink_of_onArc hp] at hx
    linarith [abs_sub_abs_le_abs_sub (L.curve p.1 p.2 0) q.1]
  · refine hq ?_
    rw [he, F.shadow_bentLink_of_not_onArc hp'] at hin ⊢
    exact mixed hp hp' he hin
  · refine hq ?_
    rw [F.shadow_bentLink_of_not_onArc hp] at hin ⊢
    exact mixed hp' hp he.symm hin
  · rw [F.shadow_bentLink_of_not_onArc hp] at hin hq
    rw [F.shadow_bentLink_of_not_onArc hp, F.shadow_bentLink_of_not_onArc hp'] at he
    exact hdbl p p' hne he hq hin

end IsPassage

end Link.FarArc

end Canon

end
