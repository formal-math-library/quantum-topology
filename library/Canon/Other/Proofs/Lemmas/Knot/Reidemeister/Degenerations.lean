import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Events
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Perturbation
import Mathlib.Tactic.FinCases

/-!
# The degenerations of a moving link that general position excludes

Each of them says that the jets of the projection at a few distinct parameters at one time solve
more equations than there are unknowns. A moving link without them has no events but simple
cusps, simple tangencies and simple triple points.
-/

noncomputable section

open Set Function

namespace Canon

namespace CurveFamily

/-- The jets at `k` parameters. -/
abbrev Jets (k : ℕ) : Type := Fin k → Fin 6 → ℝ × ℝ

/-- The entry of order `s` of the jet at the point `l`. -/
def jet {k : ℕ} (l : Fin k) (s : Fin 6) : Jets k →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.proj s).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Fin 6 → ℝ × ℝ) l)

@[simp] lemma jet_apply {k : ℕ} (l : Fin k) (s : Fin 6) (J : Jets k) : jet l s J = J l s := rfl

/-- `n` linear equations on the jets at `k` parameters, with `q` further unknowns. -/
abbrev Equations (k q n : ℕ) : Type := (Fin q → ℝ) → Fin n → Jets k →L[ℝ] ℝ × ℝ

/-- At no interior time do the jets at distinct parameters solve the equations. -/
def Avoids {m k q n : ℕ} (f : Fin m → ℝ × ℝ → ℝ × ℝ) (E : Equations k q n) : Prop :=
  ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ pts : Fin k → Fin m × ℝ,
    (∀ l l', l < l' → ¬ SameParam (pts l) (pts l')) → ∀ μ : Fin q → ℝ,
    ¬ ∀ r, E μ r (fun l => planeJet (f (pts l).1) (τ, (pts l).2)) = 0

/-- A cusp with vanishing second derivative. -/
def flatCusp : Equations 1 0 2 := fun _ => ![jet 0 1, jet 0 2]

/-- A cusp with dependent second and third derivatives. -/
def degenerateCusp : Equations 1 1 2 := fun μ => ![jet 0 1, jet 0 3 - μ 0 • jet 0 2]

/-- A cusp that unfolds with speed zero. -/
def slowCusp : Equations 1 1 2 := fun μ => ![jet 0 1, jet 0 5 - μ 0 • jet 0 2]

/-- A cusp on another branch. -/
def cuspOnBranch : Equations 2 0 2 := fun _ => ![jet 0 1, jet 1 0 - jet 0 0]

/-- Two cusps. -/
def twoCusps : Equations 2 0 2 := fun _ => ![jet 0 1, jet 1 1]

/-- A cusp and a tangency. -/
def cuspWithTangency : Equations 3 1 3 :=
  fun μ => ![jet 0 1, jet 1 0 - jet 2 0, jet 1 1 - μ 0 • jet 2 1]

/-- A cusp and a triple point. -/
def cuspWithTriple : Equations 4 0 3 :=
  fun _ => ![jet 0 1, jet 2 0 - jet 1 0, jet 3 0 - jet 1 0]

/-- A tangency of branches with equal curvature. -/
def osculation : Equations 2 2 3 :=
  fun μ => ![jet 0 0 - jet 1 0, jet 0 1 - μ 0 • jet 1 1,
    jet 0 2 - μ 0 ^ 2 • jet 1 2 - μ 1 • jet 1 1]

/-- A tangency that unfolds with speed zero. -/
def slowTangency : Equations 2 2 3 :=
  fun μ => ![jet 0 0 - jet 1 0, jet 0 1 - μ 0 • jet 1 1, jet 0 4 - jet 1 4 - μ 1 • jet 1 1]

/-- A tangency on a third branch. -/
def tangencyOnBranch : Equations 3 1 3 :=
  fun μ => ![jet 0 0 - jet 1 0, jet 0 1 - μ 0 • jet 1 1, jet 2 0 - jet 1 0]

/-- Two tangencies. -/
def twoTangencies : Equations 4 2 4 :=
  fun μ => ![jet 0 0 - jet 1 0, jet 0 1 - μ 0 • jet 1 1, jet 2 0 - jet 3 0,
    jet 2 1 - μ 1 • jet 3 1]

/-- A tangency and a triple point. -/
def tangencyWithTriple : Equations 5 1 4 :=
  fun μ => ![jet 0 0 - jet 1 0, jet 0 1 - μ 0 • jet 1 1, jet 3 0 - jet 2 0, jet 4 0 - jet 2 0]

/-- A quadruple point. -/
def quadruplePoint : Equations 4 0 3 :=
  fun _ => ![jet 1 0 - jet 0 0, jet 2 0 - jet 0 0, jet 3 0 - jet 0 0]

/-- Two triple points. -/
def twoTriples : Equations 6 0 4 :=
  fun _ => ![jet 1 0 - jet 0 0, jet 2 0 - jet 0 0, jet 4 0 - jet 3 0, jet 5 0 - jet 3 0]

/-- A triple point that persists to first order. -/
def slowTriple : Equations 3 3 4 :=
  fun μ => ![jet 1 0 - jet 0 0, jet 2 0 - jet 0 0,
    jet 1 4 + μ 1 • jet 1 1 - (jet 0 4 + μ 0 • jet 0 1),
    jet 2 4 + μ 2 • jet 2 1 - (jet 0 4 + μ 0 • jet 0 1)]

/-- None of the excluded degenerations occurs. -/
structure IsNondegenerate {m : ℕ} (f : Fin m → ℝ × ℝ → ℝ × ℝ) : Prop where
  flatCusp : Avoids f flatCusp
  degenerateCusp : Avoids f degenerateCusp
  slowCusp : Avoids f slowCusp
  cuspOnBranch : Avoids f cuspOnBranch
  twoCusps : Avoids f twoCusps
  cuspWithTangency : Avoids f cuspWithTangency
  cuspWithTriple : Avoids f cuspWithTriple
  osculation : Avoids f osculation
  slowTangency : Avoids f slowTangency
  tangencyOnBranch : Avoids f tangencyOnBranch
  twoTangencies : Avoids f twoTangencies
  tangencyWithTriple : Avoids f tangencyWithTriple
  quadruplePoint : Avoids f quadruplePoint
  twoTriples : Avoids f twoTriples
  slowTriple : Avoids f slowTriple

section Classification

variable {G : CurveFamily} {τ : ℝ}

lemma exists_eq_smul_of_planeCross_eq_zero {v w : ℝ × ℝ} (hw : w ≠ 0)
    (h : Link.planeCross w v = 0) : ∃ c : ℝ, v = c • w := by
  simp only [Link.planeCross] at h
  rcases eq_or_ne w.1 0 with h1 | h1
  · have h2 : w.2 ≠ 0 := fun h2 => hw (Prod.ext h1 h2)
    refine ⟨v.2 / w.2, Prod.ext ?_ ?_⟩ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · rw [h1, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
      rw [h1, mul_zero]
      exact h.resolve_left h2
    · field_simp
  · refine ⟨v.1 / w.1, Prod.ext ?_ ?_⟩ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · field_simp
    · field_simp
      linarith

variable (hG : IsNondegenerate G.plane) (hτ : τ ∈ Ioo (0 : ℝ) 1)
include hG hτ

lemma IsNondegenerate.not_isMeeting_cusp {x : Fin G.numComponents × ℝ}
    (hx : partialParam (G.plane x.1) (τ, x.2) = 0) (p : Fin G.numComponents × ℝ) :
    ¬ G.IsMeeting τ x p := fun hm =>
  hG.cuspOnBranch τ hτ ![x, p] (by simp [Fin.forall_fin_two, hm.2]) ![]
    (by simp [Fin.forall_fin_two, CurveFamily.cuspOnBranch, planeJet, hx, hm.1])

lemma IsNondegenerate.partialParam_ne_zero {p q : Fin G.numComponents × ℝ}
    (hm : G.IsMeeting τ p q) : partialParam (G.plane q.1) (τ, q.2) ≠ 0 :=
  fun h => hG.not_isMeeting_cusp hτ h p hm.symm

lemma IsNondegenerate.exists_smul {p q : Fin G.numComponents × ℝ} (hm : G.IsMeeting τ p q)
    (hc : G.cross τ p q = 0) :
    ∃ c : ℝ, partialParam (G.plane p.1) (τ, p.2) = c • partialParam (G.plane q.1) (τ, q.2) := by
  refine exists_eq_smul_of_planeCross_eq_zero (hG.partialParam_ne_zero hτ hm) ?_
  rw [← neg_eq_zero, ← hc, cross]
  simp only [Link.planeCross]
  ring

lemma IsNondegenerate.isCuspAt {x : Fin G.numComponents × ℝ}
    (hx : partialParam (G.plane x.1) (τ, x.2) = 0) : G.IsCuspAt τ x := by
  have hw : partialParam (partialParam (G.plane x.1)) (τ, x.2) ≠ 0 := fun h =>
    hG.flatCusp τ hτ ![x] (by simp) ![]
      (by simp [Fin.forall_fin_two, CurveFamily.flatCusp, planeJet, hx, h])
  have hdist : ∀ {p q}, G.IsMeeting τ p q → ¬ SameParam x p := fun {p q} hm hs =>
    hG.not_isMeeting_cusp hτ hx q (hm.congr hs.symm ⟨rfl, 0, by simp⟩)
  refine ⟨hx, fun p hp => ?_, fun h => ?_, fun h => ?_, hG.not_isMeeting_cusp hτ hx,
    fun p q hm hc => ?_, fun p q r hpq hpr => ?_⟩
  · by_contra hne
    exact hG.twoCusps τ hτ ![x, p] (by simp [Fin.forall_fin_two, hne]) ![]
      (by simp [Fin.forall_fin_two, CurveFamily.twoCusps, planeJet, hx, hp])
  · obtain ⟨c, hc⟩ := exists_eq_smul_of_planeCross_eq_zero hw h
    exact hG.degenerateCusp τ hτ ![x] (by simp) ![c]
      (by simp [Fin.forall_fin_two, CurveFamily.degenerateCusp, planeJet, hx, hc])
  · obtain ⟨c, hc⟩ := exists_eq_smul_of_planeCross_eq_zero hw h
    exact hG.slowCusp τ hτ ![x] (by simp) ![c]
      (by simp [Fin.forall_fin_two, CurveFamily.slowCusp, planeJet, hx, hc])
  · obtain ⟨c, hc'⟩ := hG.exists_smul hτ hm hc
    exact hG.cuspWithTangency τ hτ ![x, p, q]
      (by simp [Fin.forall_fin_succ, hdist hm, hdist hm.symm, hm.2]) ![c]
      (by simp [Fin.forall_fin_succ, CurveFamily.cuspWithTangency, planeJet, hx, hc', hm.1])
  · by_contra hne
    exact hG.cuspWithTriple τ hτ ![x, p, q, r]
      (by simp [Fin.forall_fin_succ, hdist hpq, hdist hpq.symm, hdist hpr.symm, hpq.2, hpr.2, hne])
      ![] (by simp [Fin.forall_fin_succ, CurveFamily.cuspWithTriple, planeJet, hx, ← hpq.1, ←
        hpr.1])

/-- At a tangency no third branch passes. -/
lemma IsNondegenerate.sameParam_of_isMeeting {a b p : Fin G.numComponents × ℝ}
    (hm : G.IsMeeting τ a b) (hc : G.cross τ a b = 0) (hp : G.IsMeeting τ a p) :
    SameParam b p := by
  by_contra hne
  obtain ⟨c, hc'⟩ := hG.exists_smul hτ hm hc
  exact hG.tangencyOnBranch τ hτ ![a, b, p] (by simp [Fin.forall_fin_succ, hm.2, hp.2, hne]) ![c]
    (by simp [Fin.forall_fin_succ, CurveFamily.tangencyOnBranch, planeJet, hc', ← hm.1, ← hp.1])

lemma IsNondegenerate.isTangencyAt (himm : ∀ i t, partialParam (G.plane i) (τ, t) ≠ 0)
    {a b : Fin G.numComponents × ℝ} (hm : G.IsMeeting τ a b) (hc : G.cross τ a b = 0) :
    G.IsTangencyAt τ a b := by
  obtain ⟨k, hk⟩ := hG.exists_smul hτ hm hc
  have hb := hG.partialParam_ne_zero hτ hm
  have hc' : G.cross τ b a = 0 := by rw [cross_swap, hc, neg_zero]
  -- a parameter at the tangency has one partner
  have hall : ∀ {p q}, G.IsMeeting τ p q → SameParam a p → SameParam b q := fun {p q} hpq hs =>
    hG.sameParam_of_isMeeting hτ hm hc (hpq.congr hs.symm ⟨rfl, 0, by simp⟩)
  have hall' : ∀ {p q}, G.IsMeeting τ p q → SameParam b p → SameParam a q := fun {p q} hpq hs =>
    hG.sameParam_of_isMeeting hτ hm.symm hc' (hpq.congr hs.symm ⟨rfl, 0, by simp⟩)
  refine ⟨himm, hm, hc, fun p q hpq hpc => ?_, fun c hc₁ h => ?_, fun h => ?_,
    fun p q r hpq hpr => ?_⟩
  · by_cases hap : SameParam a p
    · exact Or.inl ⟨hap, hall hpq hap⟩
    by_cases hbp : SameParam b p
    · exact Or.inr ⟨hbp, hall' hpq hbp⟩
    have haq : ¬ SameParam a q := fun hs => hbp (hall hpq.symm hs)
    have hbq : ¬ SameParam b q := fun hs => hap (hall' hpq.symm hs)
    obtain ⟨l, hl⟩ := hG.exists_smul hτ hpq hpc
    exact (hG.twoTangencies τ hτ ![a, b, p, q]
      (by simp [Fin.forall_fin_succ, hm.2, hap, hbp, haq, hbq, hpq.2]) ![k, l]
      (by simp [Fin.forall_fin_succ, CurveFamily.twoTangencies, planeJet, hk, hl, hm.1,
        hpq.1])).elim
  · obtain rfl : c = k := smul_left_injective ℝ hb (hc₁.symm.trans hk)
    obtain ⟨l, hl⟩ := exists_eq_smul_of_planeCross_eq_zero hb h
    exact hG.osculation τ hτ ![a, b] (by simp [Fin.forall_fin_two, hm.2]) ![c, l]
      (by simp [Fin.forall_fin_succ, CurveFamily.osculation, planeJet, hk, hm.1, hl])
  · obtain ⟨l, hl⟩ := exists_eq_smul_of_planeCross_eq_zero hb h
    exact hG.slowTangency τ hτ ![a, b] (by simp [Fin.forall_fin_two, hm.2]) ![k, l]
      (by simp [Fin.forall_fin_succ, CurveFamily.slowTangency, planeJet, hk, hm.1, hl])
  · by_contra hne
    have hqr : G.IsMeeting τ q r := ⟨hpq.1.symm.trans hpr.1, hne⟩
    -- a member of the triple at the tangency would have two partners
    have hno : ∀ x y z, G.IsMeeting τ x y → G.IsMeeting τ x z → ¬ SameParam y z →
        ¬ SameParam a x ∧ ¬ SameParam b x := fun x y z hy hz hyz =>
      ⟨fun hs => hyz ((hall hy hs).symm.trans (hall hz hs)),
        fun hs => hyz ((hall' hy hs).symm.trans (hall' hz hs))⟩
    obtain ⟨hap, hbp⟩ := hno p q r hpq hpr hne
    obtain ⟨haq, hbq⟩ := hno q p r hpq.symm hqr hpr.2
    obtain ⟨har, hbr⟩ := hno r p q hpr.symm hqr.symm hpq.2
    exact hG.tangencyWithTriple τ hτ ![a, b, p, q, r]
      (by simp [Fin.forall_fin_succ, hm.2, hap, hbp, haq, hbq, har, hbr, hpq.2, hpr.2, hne]) ![k]
      (by simp [Fin.forall_fin_succ, CurveFamily.tangencyWithTriple, planeJet, hk, hm.1, ← hpq.1,
        ← hpr.1])

lemma IsNondegenerate.isTripleAt (himm : ∀ i t, partialParam (G.plane i) (τ, t) ≠ 0)
    (hcr : ∀ p q, G.IsMeeting τ p q → G.cross τ p q ≠ 0) {a b c : Fin G.numComponents × ℝ}
    (hab : G.IsMeeting τ a b) (hac : G.IsMeeting τ a c) (hbc : G.IsMeeting τ b c)
    (h₁ : G.height b.1 (τ, b.2) < G.height a.1 (τ, a.2))
    (h₂ : G.height c.1 (τ, c.2) < G.height b.1 (τ, b.2)) : G.IsTripleAt τ a b c := by
  have hquad : ∀ p, G.plane p.1 (τ, p.2) = G.plane a.1 (τ, a.2) →
      SameParam a p ∨ SameParam b p ∨ SameParam c p := fun p hp => by
    by_contra! hne
    exact hG.quadruplePoint τ hτ ![a, b, c, p]
      (by simp [Fin.forall_fin_succ, hab.2, hac.2, hbc.2, hne]) ![]
      (by simp [Fin.forall_fin_succ, CurveFamily.quadruplePoint, planeJet, hp, ← hab.1, ← hac.1])
  refine ⟨himm, hcr, hab, hac, hbc, h₁, h₂, fun p q r hpq hpr hqr => ?_,
    fun q hq => ?_, ?_⟩
  · refine hquad p ?_
    by_contra hne
    have hsame : ∀ {u v : Fin G.numComponents × ℝ}, G.plane u.1 (τ, u.2) = G.plane p.1 (τ, p.2) →
        G.plane v.1 (τ, v.2) = G.plane a.1 (τ, a.2) → ¬ SameParam v u := fun hu hv hs =>
      hne ((hu.symm.trans (plane_eq_of_sameParam hs τ)).trans hv)
    exact hG.twoTriples τ hτ ![a, b, c, p, q, r]
      (by simp [Fin.forall_fin_succ, hab.2, hac.2, hbc.2, hpq.2, hpr.2, hqr,
        hsame rfl rfl, hsame rfl hab.1.symm, hsame rfl hac.1.symm, hsame hpq.1.symm rfl,
        hsame hpq.1.symm hab.1.symm, hsame hpq.1.symm hac.1.symm, hsame hpr.1.symm rfl,
        hsame hpr.1.symm hab.1.symm, hsame hpr.1.symm hac.1.symm]) ![]
      (by simp [Fin.forall_fin_succ, CurveFamily.twoTriples, planeJet, ← hab.1, ← hac.1, ← hpq.1,
        ← hpr.1])
  · exact (hquad q hq.1.symm).resolve_left hq.2
  · rintro ⟨α, β, γ, e₁, e₂⟩
    exact hG.slowTriple τ hτ ![a, b, c] (by simp [Fin.forall_fin_succ, hab.2, hac.2, hbc.2])
      ![α, β, γ] (by simp [Fin.forall_fin_succ, CurveFamily.slowTriple, planeJet, ← hab.1, ← hac.1,
        ← e₁, ← e₂])

omit hG hτ in
/-- A time with an immersed projection, transversal meetings and no triple point is generic. -/
lemma isGeneric_link_of_hasNoTriple (hτ' : τ ∈ Icc (0 : ℝ) 1)
    (himm : ∀ i t, partialParam (G.plane i) (τ, t) ≠ 0)
    (hcr : ∀ p q, G.IsMeeting τ p q → G.cross τ p q ≠ 0) (h3 : G.HasNoTriple τ) :
    (G.link hτ').IsGeneric := by
  have hne : ∀ {p q : Fin G.numComponents × ℝ}, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
      p ≠ q → ¬ SameParam p q := fun {p q} hp hq hpq ⟨h, k, hk⟩ => hpq (Prod.ext h (by
    have h1 : (-1 : ℝ) < k := by linarith [hp.2, hq.1]
    have h2 : (k : ℝ) < 1 := by linarith [hp.1, hq.2]
    norm_cast at h1 h2
    obtain rfl : k = 0 := by omega
    simpa using hk.symm))
  refine ⟨fun i t => (deriv_link_shadow hτ' i t).symm ▸ himm i t, fun p q r hp hq hr hpq hpr => ?_,
    fun p q hp hq hpq he => ?_⟩
  · by_contra! h
    exact hne hq hr h.2.2 (h3 p q r ⟨(link_shadow_eq_iff hτ' p q).1 hpq, hne hp hq h.1⟩
      ⟨(link_shadow_eq_iff hτ' p r).1 hpr, hne hp hr h.2.1⟩)
  · exact (planeCross_link hτ' p q).trans_ne
      (hcr p q ⟨(link_shadow_eq_iff hτ' p q).1 he, hne hp hq hpq⟩)

/-- Without the degenerations an interior time is generic or has one event. -/
theorem IsNondegenerate.isGeneric_or_event :
    (G.link (Ioo_subset_Icc_self hτ)).IsGeneric ∨
      (∃ x, G.IsCuspAt τ x) ∨ (∃ a b, G.IsTangencyAt τ a b) ∨ ∃ a b c, G.IsTripleAt τ a b c := by
  by_cases himm : ∀ i t, partialParam (G.plane i) (τ, t) ≠ 0
  swap
  · push Not at himm
    obtain ⟨i, t, h⟩ := himm
    exact Or.inr (Or.inl ⟨(i, t), hG.isCuspAt hτ h⟩)
  by_cases hcr : ∀ p q, G.IsMeeting τ p q → G.cross τ p q ≠ 0
  swap
  · push Not at hcr
    obtain ⟨a, b, hm, hc⟩ := hcr
    exact Or.inr (Or.inr (Or.inl ⟨a, b, hG.isTangencyAt hτ himm hm hc⟩))
  by_cases h3 : G.HasNoTriple τ
  · exact Or.inl (isGeneric_link_of_hasNoTriple _ himm hcr h3)
  simp only [HasNoTriple, not_forall] at h3
  obtain ⟨p, q, r, hpq, hpr, hne⟩ := h3
  have hqr : G.IsMeeting τ q r := ⟨hpq.1.symm.trans hpr.1, hne⟩
  refine Or.inr (Or.inr (Or.inr ?_))
  have hz := fun {a b} (h : G.IsMeeting τ a b) =>
    (height_ne_of_isMeeting (Ioo_subset_Icc_self hτ) h).lt_or_gt
  have mk := fun {a b c} (hab : G.IsMeeting τ a b) (hac : G.IsMeeting τ a c)
      (hbc : G.IsMeeting τ b c) h₁ h₂ =>
    (⟨a, b, c, hG.isTripleAt hτ himm hcr hab hac hbc h₁ h₂⟩ : ∃ a b c, G.IsTripleAt τ a b c)
  rcases hz hpq with h | h <;> rcases hz hpr with h' | h' <;> rcases hz hqr with h'' | h''
  · exact mk hqr.symm hpr.symm hpq.symm h'' h
  · exact mk hqr hpq.symm hpr.symm h'' h'
  · linarith
  · exact mk hpq.symm hqr hpr h h'
  · exact mk hpr.symm hqr.symm hpq h' h
  · linarith
  · exact mk hpr hpq hqr.symm h' h''
  · exact mk hpq hpr hqr h h''

end Classification

end CurveFamily

end Canon
