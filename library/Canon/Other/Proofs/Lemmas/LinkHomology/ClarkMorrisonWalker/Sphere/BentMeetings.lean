import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.BentShadow
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode

/-!
# Meetings in the projection of a bent arc

Away from one point `q` of the plane a bend may be clear. Then every meeting of branches that
touch and every triple point of the projection lies at `q`, and there the top passes over the
rest.

## Main definitions

* `Link.FarArc.IsClearAway`.

## Main results

* `Link.FarArc.IsClearAway.meets_of_planeCross_eq_zero`, `Link.FarArc.IsClearAway.meets_of_three`;
* `Link.FarArc.IsTurnPair.sameParam_of_top`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology
open Real (sin cos)

namespace Canon

namespace Link

variable {L : Link}

namespace FarArc

variable (F : L.FarArc)

/-- The bend with the factor `A` is clear away from the point `q` of the plane. -/
structure IsClearAway (A : ℝ → ℝ) (q : ℝ × ℝ) : Prop where
  zero : F.HasSimpleZeros A
  rest : ∀ i t, ¬F.OnArc i t → L.shadow i t ≠ q →
    L.curve i t 1 = F.height * A (L.curve i t 0) →
    deriv (fun s => L.curve i s 1) t -
        F.height * deriv A (L.curve i t 0) * deriv (fun s => L.curve i s 0) t ≠ 0 ∧
      ∀ j t', ¬F.OnArc j t' → L.shadow j t' = L.shadow i t → i = j ∧ ∃ k : ℤ, t' = t + k

variable {θ : ℝ} {d : ℝ → ℝ} {hd : ContDiff ℝ ∞ d} {hf : F.Fits θ d}

theorem deriv_shadow (i : Fin L.numComponents) (t : ℝ) :
    deriv (L.shadow i) t = (deriv (fun s => L.curve i s 0) t, deriv (fun s => L.curve i s 1) t) :=
  (((contDiff_euclidean.1 (L.smooth i) 0).differentiable (by simp) _).hasDerivAt.prodMk
    ((contDiff_euclidean.1 (L.smooth i) 1).differentiable (by simp) _).hasDerivAt).deriv

/-- Where the top passes over the rest the branches cross as the line of the top crosses the
rest. -/
theorem planeCross_top {p q : Fin L.numComponents × ℝ} (hpa : F.OnArc p.1 p.2)
    (hqa : ¬F.OnArc q.1 q.2)
    (he : (F.bentLink θ d hd hf).shadow p.1 p.2 = (F.bentLink θ d hd hf).shadow q.1 q.2) :
    planeCross (deriv ((F.bentLink θ d hd hf).shadow p.1) p.2)
        (deriv ((F.bentLink θ d hd hf).shadow q.1) q.2) =
      deriv (fun s => L.curve p.1 s 0) p.2 *
        (deriv (fun s => L.curve q.1 s 1) q.2 - F.height *
          deriv (fun x => cos θ + d x) (L.curve q.1 q.2 0) *
            deriv (fun s => L.curve q.1 s 0) q.2) := by
  obtain ⟨e0, -, hy, -, hy'⟩ := F.top_of_meets hpa hqa he
  rw [(F.hasDerivAt_shadow_bentLink_of_onArc hpa).deriv, F.deriv_shadow_bentLink_of_not_onArc hqa,
    deriv_shadow, hy, hy', e0]
  simp only [planeCross]
  ring

variable {F} {a b : ℝ} {q₀ : ℝ × ℝ}

/-- Over one place of the axis in the ball the arc has one parameter. -/
theorem IsTurnPair.sameParam_of_top (hT : F.IsTurnPair a b) {p q : Fin L.numComponents × ℝ}
    (hp : F.OnArc p.1 p.2) (hq : F.OnArc q.1 q.2) (hR : |L.curve p.1 p.2 0| ≤ F.radius)
    (he : L.curve p.1 p.2 0 = L.curve q.1 q.2 0) : SameParam p q := by
  obtain ⟨hp₁, k, hk, hpc⟩ := F.exists_eq_of_onArc hp
  obtain ⟨hq₁, m, hm, hqc⟩ := F.exists_eq_of_onArc hq
  rw [hpc, hqc] at he
  rw [hpc] at hR
  have hs := hT.mem_Ioo_of_abs_le hk hR
  have ht := hT.mem_Ioo_of_abs_le hm (he ▸ hR)
  refine ⟨hp₁.trans hq₁.symm, k - m, ?_⟩
  rcases hT.strictMonoOn_or_strictAntiOn (p := a) (q := b) hT.first_lt.le hT.lt_last.le
    (fun ha => lt_irrefl _ ha.1) (fun hb => lt_irrefl _ hb.2) with hmono | hmono <;>
    · have := hmono.injOn (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) he
      push_cast
      linarith

namespace IsClearAway

variable (hC : F.IsClearAway (fun x => cos θ + d x) q₀) (hT : F.IsTurnPair a b) (hL : L.IsGeneric)

include hC hT hL

/-- Branches that touch: the top passes over the rest at the point left out. -/
theorem meets_of_planeCross_eq_zero {p q : Fin L.numComponents × ℝ} (hne : ¬SameParam p q)
    (he : (F.bentLink θ d hd hf).shadow p.1 p.2 = (F.bentLink θ d hd hf).shadow q.1 q.2)
    (h0 : planeCross (deriv ((F.bentLink θ d hd hf).shadow p.1) p.2)
      (deriv ((F.bentLink θ d hd hf).shadow q.1) q.2) = 0) :
    F.OnArc p.1 p.2 ∧ ¬F.OnArc q.1 q.2 ∧ L.shadow q.1 q.2 = q₀ ∨
      F.OnArc q.1 q.2 ∧ ¬F.OnArc p.1 p.2 ∧ L.shadow p.1 p.2 = q₀ := by
  have mixed : ∀ {p q : Fin L.numComponents × ℝ}, F.OnArc p.1 p.2 → ¬F.OnArc q.1 q.2 →
      (F.bentLink θ d hd hf).shadow p.1 p.2 = (F.bentLink θ d hd hf).shadow q.1 q.2 →
      planeCross (deriv ((F.bentLink θ d hd hf).shadow p.1) p.2)
        (deriv ((F.bentLink θ d hd hf).shadow q.1) q.2) = 0 → L.shadow q.1 q.2 = q₀ := by
    intro p q hpa hqa he h0
    rw [F.planeCross_top hpa hqa he] at h0
    by_contra hq
    obtain ⟨-, ey, -, hx', -⟩ := F.top_of_meets hpa hqa he
    exact (hC.rest q.1 q.2 hqa hq ey).1 ((mul_eq_zero.1 h0).resolve_left hx')
  by_cases hpa : F.OnArc (L := L) p.1 p.2 <;> by_cases hqa : F.OnArc (L := L) q.1 q.2
  · exact absurd h0 (hT.planeCross_ne_zero hC.zero hpa hqa hne he)
  · exact .inl ⟨hpa, hqa, mixed hpa hqa he h0⟩
  · refine .inr ⟨hqa, hpa, mixed hqa hpa he.symm ?_⟩
    simp only [planeCross] at h0 ⊢
    linarith
  · rw [F.deriv_shadow_bentLink_of_not_onArc hpa, F.deriv_shadow_bentLink_of_not_onArc hqa] at h0
    rw [F.shadow_bentLink_of_not_onArc hpa, F.shadow_bentLink_of_not_onArc hqa] at he
    exact absurd h0 (hL.planeCross_ne_zero hne he)

/-- Three branches over one point: two of the rest under the top at the point left out. -/
theorem meets_of_three {p q r : Fin L.numComponents × ℝ}
    (hpq : ¬SameParam p q) (hpr : ¬SameParam p r) (hqr : ¬SameParam q r)
    (h₁ : (F.bentLink θ d hd hf).shadow p.1 p.2 = (F.bentLink θ d hd hf).shadow q.1 q.2)
    (h₂ : (F.bentLink θ d hd hf).shadow p.1 p.2 = (F.bentLink θ d hd hf).shadow r.1 r.2) :
    (F.bentLink θ d hd hf).shadow p.1 p.2 = q₀ ∧
      ∃ u v : Fin L.numComponents × ℝ, ¬F.OnArc u.1 u.2 ∧ ¬F.OnArc v.1 v.2 ∧ ¬SameParam u v ∧
        L.shadow u.1 u.2 = q₀ ∧ L.shadow v.1 v.2 = q₀ := by
  have two : ∀ {p q r : Fin L.numComponents × ℝ},
      (F.bentLink θ d hd hf).shadow p.1 p.2 = (F.bentLink θ d hd hf).shadow q.1 q.2 →
      (F.bentLink θ d hd hf).shadow p.1 p.2 = (F.bentLink θ d hd hf).shadow r.1 r.2 →
      ¬SameParam q r → F.OnArc p.1 p.2 → ¬F.OnArc q.1 q.2 → ¬F.OnArc r.1 r.2 →
      (F.bentLink θ d hd hf).shadow p.1 p.2 = q₀ ∧
        ∃ u v : Fin L.numComponents × ℝ, ¬F.OnArc u.1 u.2 ∧ ¬F.OnArc v.1 v.2 ∧ ¬SameParam u v ∧
          L.shadow u.1 u.2 = q₀ ∧ L.shadow v.1 v.2 = q₀ := by
    intro p q r h₁ h₂ hqr hpa hqa hra
    obtain ⟨-, ey, -, -, -⟩ := F.top_of_meets hpa hqa h₁
    have hsh : L.shadow r.1 r.2 = L.shadow q.1 q.2 := by
      rw [← F.shadow_bentLink_of_not_onArc (hd := hd) (hf := hf) hqa,
        ← F.shadow_bentLink_of_not_onArc (hd := hd) (hf := hf) hra]
      exact h₂.symm.trans h₁
    have hq : L.shadow q.1 q.2 = q₀ := by
      by_contra hq
      exact hqr ((hC.rest q.1 q.2 hqa hq ey).2 r.1 r.2 hra hsh)
    exact ⟨(h₁.trans (F.shadow_bentLink_of_not_onArc hqa)).trans hq, q, r, hqa, hra, hqr, hq,
      hsh.trans hq⟩
  have one : ∀ {p q r : Fin L.numComponents × ℝ}, ¬SameParam p q →
      (F.bentLink θ d hd hf).shadow p.1 p.2 = (F.bentLink θ d hd hf).shadow q.1 q.2 →
      (F.bentLink θ d hd hf).shadow p.1 p.2 = (F.bentLink θ d hd hf).shadow r.1 r.2 →
      F.OnArc p.1 p.2 → F.OnArc q.1 q.2 → F.OnArc r.1 r.2 := by
    intro p q r hne h₁ h₂ hpa hqa
    by_contra hra
    have hz := (hT.zero_of_meets hpa hqa hne h₁).2.2.1
    have := (F.top_of_meets hpa hra h₂).1
    linarith [this ▸ F.abs_apply_zero_le hra]
  have all : ¬(F.OnArc p.1 p.2 ∧ F.OnArc q.1 q.2 ∧ F.OnArc r.1 r.2) := by
    rintro ⟨hpa, hqa, hra⟩
    obtain ⟨hp₁, k, hk, hpc⟩ := F.exists_eq_of_onArc hpa
    obtain ⟨hq₁, l, hl, hqc⟩ := F.exists_eq_of_onArc hqa
    obtain ⟨hr₁, m, hm, hrc⟩ := F.exists_eq_of_onArc hra
    have e₁ := (hT.zero_of_meets hpa hqa hpq h₁).1
    have e₂ := (hT.zero_of_meets hpa hra hpr h₂).1
    rw [hpc, hqc] at e₁
    rw [hpc, hrc] at e₂
    rcases hT.eq_or_eq_or_eq hk hl hm e₁ e₂ with e | e | e
    · exact hpq ⟨hp₁.trans hq₁.symm, k - l, by push_cast; linarith⟩
    · exact hpr ⟨hp₁.trans hr₁.symm, k - m, by push_cast; linarith⟩
    · exact hqr ⟨hq₁.trans hr₁.symm, l - m, by push_cast; linarith⟩
  by_cases hpa : F.OnArc (L := L) p.1 p.2 <;> by_cases hqa : F.OnArc (L := L) q.1 q.2 <;>
    by_cases hra : F.OnArc (L := L) r.1 r.2
  · exact absurd ⟨hpa, hqa, hra⟩ all
  · exact absurd (one hpq h₁ h₂ hpa hqa) hra
  · exact absurd (one hpr h₂ h₁ hpa hra) hqa
  · exact two h₁ h₂ hqr hpa hqa hra
  · exact absurd (one hqr (h₁.symm.trans h₂) h₁.symm hqa hra) hpa
  · rw [h₁]
    exact two h₁.symm (h₁.symm.trans h₂) hpr hqa hpa hra
  · rw [h₂]
    exact two h₂.symm (h₂.symm.trans h₁) hpq hra hpa hqa
  · rw [F.shadow_bentLink_of_not_onArc hpa, F.shadow_bentLink_of_not_onArc hqa] at h₁
    rw [F.shadow_bentLink_of_not_onArc hpa, F.shadow_bentLink_of_not_onArc hra] at h₂
    exact absurd (hL.sameParam_or h₁ h₂) (by tauto)

end IsClearAway

end FarArc

end Link

end Canon

end
