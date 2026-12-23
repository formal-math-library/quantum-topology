import Canon.Other.Proofs.Lemmas.Knot.PlaneReidemeister.EventDiagrams
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.TangencyGeneric
import Canon.Other.Proofs.Lemmas.Knot.Virtual.EventWindows
import Canon.Other.Proofs.Lemmas.Knot.Virtual.NearbyCrossings

/-!
# A tangency changes Gauss diagrams by a second move

The Gauss diagrams of a moving link just before and just after a tangency have the crossings away
from the tangency in common. On one side there are two more, of opposite signs, with neighbouring
upper visits and neighbouring lower visits, so all these diagrams are virtually equivalent.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.SurfaceFamily

variable {S : ClosedOrientedManifold 2} {A : SurfaceAtlas S} {G : SurfaceFamily A} {τ₀ : ℝ}
  {a c : Fin G.numComponents × ℝ}

/-- Where the only triple meetings are trivial, the parameters near one branch of an isolated
meeting meet only the other branch. -/
theorem exists_isMeeting_eq (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) (ha : G.velocity τ₀ a ≠ 0)
    (hno : G.HasNoTriple τ₀) (hm : G.IsMeeting τ₀ a c)
    (hiso : ∀ᶠ z in 𝓝 (a.2, c.2), G.shadow a.1 (τ₀, z.1) = G.shadow c.1 (τ₀, z.2) → z.1 = a.2) :
    ∃ η > 0, ∀ t ∈ Icc (a.2 - η) (a.2 + η), ∀ b, G.IsMeeting τ₀ (a.1, t) b →
      t = a.2 ∧ SameParam c b := by
  have key : ∀ j, ∀ᶠ s in 𝓝 a.2, ∀ t ∈ Icc (0 : ℝ) 1, G.IsMeeting τ₀ (a.1, s) (j, t) →
      s = a.2 := fun j => by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    by_cases he : G.shadow a.1 (τ₀, a.2) = G.shadow j (τ₀, t)
    · by_cases hs : SameParam a (j, t)
      · have hmap : Tendsto (fun z : ℝ × ℝ => (τ₀, z)) (𝓝 (a.2, t)) (𝓝 (τ₀, a.2, t)) :=
          (Continuous.prodMk_right τ₀).tendsto _
        filter_upwards [hmap.eventually (eventually_not_isMeeting hτ₀ ha hs)] with z hz hzm
        exact absurd hzm hz
      · obtain ⟨hj, k, hk⟩ := hno a c (j, t) hm ⟨he, hs⟩
        simp only at hj hk
        subst hj hk
        have hmap : Tendsto (fun z : ℝ × ℝ => (z.1, z.2 - (k : ℝ))) (𝓝 (a.2, c.2 + k))
            (𝓝 (a.2, c.2)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
        filter_upwards [hmap.eventually hiso] with z hz hzm
        exact hz (hzm.congr (sameParam_self _)
          (⟨rfl, -k, by push_cast; ring⟩ : SameParam (c.1, z.2) (c.1, z.2 - k))).1
    · have c₁ : Continuous fun z : ℝ × ℝ => G.shadow a.1 (τ₀, z.1) :=
        (G.contMDiff_shadow _).continuous.comp (by fun_prop)
      have c₂ : Continuous fun z : ℝ × ℝ => G.shadow j (τ₀, z.2) :=
        (G.contMDiff_shadow j).continuous.comp (by fun_prop)
      filter_upwards [(isOpen_ne_fun c₁ c₂).mem_nhds he] with z hz hzm
      exact absurd hzm.1 hz
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 key)
  refine ⟨η / 2, half_pos hη, fun t ht b hb => ?_⟩
  obtain rfl : t = a.2 := hball (y := t) (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]) b.1 (Int.fract b.2)
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      (hb.congr (sameParam_self _) (SameParam.symm ⟨rfl, ⌊b.2⌋, (Int.fract_add_floor _).symm⟩))
  exact ⟨rfl, hno a c b hm hb⟩

/-- Nearby parameters of two branches of a meeting have their heights in the same order. -/
theorem eventually_same_order (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) (hm : G.IsMeeting τ₀ a c) {b : S.carrier}
    (hb : G.shadow a.1 (τ₀, a.2) ∈ A.base b) :
    ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (τ₀, a.2, c.2),
      0 < (G.level a.1 (z.1, z.2.1) - G.level c.1 (z.1, z.2.2)) *
          (G.level a.1 (τ₀, a.2) - G.level c.1 (τ₀, c.2)) ∧
        0 < (G.height b a.1 (z.1, z.2.1) - G.height b c.1 (z.1, z.2.2)) *
          (G.height b a.1 (τ₀, a.2) - G.height b c.1 (τ₀, c.2)) := by
  have c₁ : Continuous fun z : ℝ × ℝ × ℝ => (z.1, z.2.1) := by fun_prop
  have c₂ : Continuous fun z : ℝ × ℝ × ℝ => (z.1, z.2.2) := by fun_prop
  have hlev : ∀ i : Fin G.numComponents, Continuous (G.level i) := fun i =>
    continuous_subtype_val.comp (continuous_snd.comp (G.contMDiff i).continuous)
  have hhne : G.height b a.1 (τ₀, a.2) ≠ G.height b c.1 (τ₀, c.2) := fun he => by
    refine hm.2 (G.injective τ₀ hτ₀ _ _ _ _ ?_)
    rw [← A.point_height b (G.curve a.1 (τ₀, a.2)) hb,
      ← A.point_height b (G.curve c.1 (τ₀, c.2))
        (show G.shadow c.1 (τ₀, c.2) ∈ A.base b from hm.1 ▸ hb)]
    exact congrArg₂ (A.point b) hm.1 he
  have h₁ : ContinuousAt (G.height b a.1) (τ₀, a.2) :=
    (A.contMDiffAt_height hb).continuousAt.comp (G.contMDiff a.1).continuous.continuousAt
  have h₂ : ContinuousAt (G.height b c.1) (τ₀, c.2) :=
    (A.contMDiffAt_height
      (show G.shadow c.1 (τ₀, c.2) ∈ A.base b from hm.1 ▸ hb)).continuousAt.comp
        (G.contMDiff c.1).continuous.continuousAt
  refine Eventually.and ?_ ?_
  · exact (((hlev _).comp c₁).sub ((hlev _).comp c₂)).continuousAt.mul continuousAt_const
      |>.eventually (lt_mem_nhds (mul_self_pos.2 (sub_ne_zero.2 (level_ne hτ₀ hm))))
  · exact ((h₁.comp (f := fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) (x := (τ₀, a.2, c.2))
        c₁.continuousAt).sub
      (h₂.comp (f := fun z : ℝ × ℝ × ℝ => (z.1, z.2.2)) (x := (τ₀, a.2, c.2))
        c₂.continuousAt)).mul continuousAt_const
      |>.eventually (lt_mem_nhds (mul_self_pos.2 (sub_ne_zero.2 hhne)))

/-- A persisting order of two heights says which branch is upper. -/
private theorem tangency_level {x y x₀ y₀ : ℝ} (h : 0 < (x - y) * (x₀ - y₀)) :
    y ≠ x ∧ (y < x ↔ decide (y₀ < x₀) = true) := by
  refine ⟨fun e => by simp [e] at h, ?_⟩
  rw [decide_eq_true_iff]
  constructor <;> intro hl <;> by_contra hn <;> nlinarith

/-- Two crossings of two branches, turning oppositely with the heights in one order, have just
one marked corner. -/
private theorem tangency_mark {σ : ℝ} {b : S.carrier} {p q : Bool → ℝ}
    (hb : ∀ γ, G.shadow a.1 (σ, p γ) ∈ A.base b)
    (hpq : ∀ γ, G.shadow a.1 (σ, p γ) = G.shadow c.1 (σ, q γ))
    (hx : Link.planeCross (partialParam (G.plane b a.1) (σ, p false))
        (partialParam (G.plane b c.1) (σ, q false)) *
      Link.planeCross (partialParam (G.plane b a.1) (σ, p true))
        (partialParam (G.plane b c.1) (σ, q true)) < 0)
    (hord : ∀ γ, 0 < (G.level a.1 (σ, p γ) - G.level c.1 (σ, q γ)) *
          (G.level a.1 (τ₀, a.2) - G.level c.1 (τ₀, c.2)) ∧
        0 < (G.height b a.1 (σ, p γ) - G.height b c.1 (σ, q γ)) *
          (G.height b a.1 (τ₀, a.2) - G.height b c.1 (τ₀, c.2))) :
    G.IsMarkedAt σ (a.1, p false) (c.1, q false) ↔
      ¬G.IsMarkedAt σ (a.1, p true) (c.1, q true) := by
  have hm : ∀ γ, G.IsMeeting σ (a.1, p γ) (c.1, q γ) := fun γ => ⟨hpq γ, fun e => by
    have := (hord γ).1
    rw [show G.level c.1 (σ, q γ) = G.level a.1 (σ, p γ) from level_eq_of_sameParam e σ,
      sub_self, zero_mul] at this
    exact lt_irrefl _ this⟩
  rw [G.isMarkedAt_iff (hm false) (hb false), G.isMarkedAt_iff (hm true) (hb true)]
  have key : ∀ {x y g₁ g₂ r : ℝ}, x * y < 0 → 0 < g₁ * r → 0 < g₂ * r →
      (0 < x * g₁ ↔ ¬0 < y * g₂) := fun {x y g₁ g₂ r} hxy h₁ h₂ => by
    have hg : 0 < g₁ * g₂ := by
      nlinarith [mul_pos h₁ h₂, mul_self_pos.2 (right_ne_zero_of_mul h₁.ne')]
    have hneg : x * g₁ * (y * g₂) < 0 := by nlinarith [mul_pos hg (neg_pos.2 hxy)]
    refine ⟨fun k₁ k₂ => lt_asymm hneg (mul_pos k₁ k₂), fun k₂ => by_contra fun k₁ => ?_⟩
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 k₁)) (neg_nonneg.2 (not_lt.1 k₂))]
  exact key hx (hord false).2 (hord true).2

open Classical in
/-- The diagram of a time with the persisting crossings and two crossings of the branches at `a`
and `c`, of opposite signs and with one branch above at both, becomes the diagram of the persisting
crossings by a second move. -/
private theorem isSecondMove_of_pair {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hgσ : G.IsGenericAt σ)
    {W : Fin G.numComponents → Set ℝ} (hWper : ∀ i, ∀ t ∈ W i, ∀ k : ℤ, t + k ∈ W i) {m : ℝ}
    (hm : m < 1 / 4) (hWa : ∀ i, periodicWindow a.1 (a.2 - m) (a.2 + m) i ⊆ W i)
    (hWc : ∀ i, periodicWindow c.1 (c.2 - m) (c.2 + m) i ⊆ W i) {C : Type}
    {P : ℝ → C × Bool → Fin G.numComponents × ℝ} {s : C → Bool}
    (hcomp : ∀ τ y, (P τ y).1 = (P τ₀ y).1)
    (hP : (∀ d, G.IsMeeting σ (P σ (d, true)) (P σ (d, false))) ∧
      (∀ d, G.level (P σ (d, false)).1 (σ, (P σ (d, false)).2) <
        G.level (P σ (d, true)).1 (σ, (P σ (d, true)).2)) ∧
      (∀ d, s d = true ↔ G.IsMarkedAt σ (P σ (d, true)) (P σ (d, false))) ∧
      (∀ y z, SameParam (P σ y) (P σ z) → y = z) ∧
      (∀ y z, (P τ₀ y).1 = (P τ₀ z).1 → y ≠ z →
        ⌊(P σ z).2 - (P σ y).2⌋ = ⌊(P τ₀ z).2 - (P τ₀ y).2⌋) ∧
      (∀ y, (P σ y).2 ∉ W (P σ y).1) ∧
      ∀ d e, G.IsMeeting σ d e →
        (∃ x β, SameParam (P σ (x, β)) d ∧ SameParam (P σ (x, !β)) e) ∨
          d.2 ∈ W d.1 ∧ e.2 ∈ W e.1)
    (hself_a : ∀ t ∈ Icc (a.2 - m) (a.2 + m), ∀ t' ∈ Icc (a.2 - m) (a.2 + m),
      ¬G.IsMeeting σ (a.1, t) (a.1, t'))
    (hself_c : ∀ t ∈ Icc (c.2 - m) (c.2 + m), ∀ t' ∈ Icc (c.2 - m) (c.2 + m),
      ¬G.IsMeeting σ (c.1, t) (c.1, t'))
    {δ ρ : ℝ} (hδ : δ < m) (hρ : ρ < m) {p q : Bool → ℝ}
    (hp : ∀ γ, p γ ∈ Icc (a.2 - δ) (a.2 + δ)) (hq : ∀ γ, q γ ∈ Icc (c.2 - ρ) (c.2 + ρ))
    (hne : p false ≠ p true) (hpq : ∀ γ, G.shadow a.1 (σ, p γ) = G.shadow c.1 (σ, q γ)) {β : Bool}
    (hlev : ∀ γ, G.level c.1 (σ, q γ) ≠ G.level a.1 (σ, p γ) ∧
      (G.level c.1 (σ, q γ) < G.level a.1 (σ, p γ) ↔ β = true))
    (hmark : G.IsMarkedAt σ (a.1, p false) (c.1, q false) ↔
      ¬G.IsMarkedAt σ (a.1, p true) (c.1, q true))
    (hcov : ∀ d e, G.IsMeeting σ d e → d.2 ∈ W d.1 → e.2 ∈ W e.1 → ∃ γ,
      SameParam (a.1, p γ) d ∧ SameParam (c.1, q γ) e ∨
        SameParam (a.1, p γ) e ∧ SameParam (c.1, q γ) d)
    {D D₀ : GaussDiagram} (hD : D.IsGaussDiagramOf (G.linkAt hσ))
    (hD₀ : D₀.IsReadFrom (P τ₀) s) : D.IsSecondMove D₀ := by
  obtain ⟨hmeet, hlt, hs, hinj, hfloor, hPW, hcovP⟩ := hP
  have hp' : ∀ γ, p γ ∈ Icc (a.2 - m) (a.2 + m) := fun γ =>
    ⟨by linarith [(hp γ).1], by linarith [(hp γ).2]⟩
  have hq' : ∀ γ, q γ ∈ Icc (c.2 - m) (c.2 + m) := fun γ =>
    ⟨by linarith [(hq γ).1], by linarith [(hq γ).2]⟩
  have hbool : ∀ x y z : Bool, x ≠ z → y ≠ z → x = y := by decide
  have hm' : ∀ γ, G.IsMeeting σ (a.1, p γ) (c.1, q γ) := fun γ =>
    ⟨hpq γ, fun e => (hlev γ).1 (level_eq_of_sameParam e σ)⟩
  have hpinj : ∀ γ δ, SameParam (a.1, p γ) (a.1, p δ) → γ = δ := fun γ δ' ⟨_, k, hk⟩ => by
    dsimp only at hk
    have h1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [(hp' γ).2, (hp' δ').1]
    have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [(hp' γ).1, (hp' δ').2]
    rw [Int.cast_lt] at h1 h2
    obtain rfl : k = 0 := by omega
    rw [Int.cast_zero, add_zero] at hk
    cases γ <;> cases δ'
    exacts [rfl, absurd hk.symm hne, absurd hk hne, rfl]
  have hqinj : ∀ γ δ, SameParam (c.1, q γ) (c.1, q δ) → γ = δ := fun γ δ' e =>
    hpinj γ δ' (hgσ.noTriple _ _ _ (hm' γ).symm
      ((hm' δ').congr (sameParam_self _) e.symm).symm)
  have hsep : ∀ γ δ, ¬SameParam (a.1, p γ) (c.1, q δ) := fun γ δ' e =>
    hself_c _ (hq' δ') _ (hq' γ) ((hm' γ).congr e (sameParam_self _))
  set R : Bool × Bool → Fin G.numComponents × ℝ := fun y =>
    if y.2 = β then (a.1, p y.1) else (c.1, q y.1) with hR
  have hRm : ∀ γ, G.IsMeeting σ (R (γ, true)) (R (γ, false)) ∧
      G.level (R (γ, false)).1 (σ, (R (γ, false)).2) <
        G.level (R (γ, true)).1 (σ, (R (γ, true)).2) := fun γ => by
    obtain ⟨hl, hiff⟩ := hlev γ
    cases β
    · exact ⟨(hm' γ).symm, (not_lt.1 fun e => Bool.false_ne_true (hiff.1 e)).lt_of_ne hl.symm⟩
    · exact ⟨hm' γ, hiff.2 rfl⟩
  have hRinj : ∀ y z, SameParam (R y) (R z) → y = z := by
    rintro ⟨γ, ε₁⟩ ⟨δ', ε₂⟩ e
    simp only [hR] at e
    split_ifs at e with h₁ h₂ h₃
    · exact Prod.ext (hpinj _ _ e) (h₁.trans h₂.symm)
    · exact absurd e (hsep _ _)
    · exact absurd e.symm (hsep _ _)
    · exact Prod.ext (hqinj _ _ e) (hbool _ _ _ h₁ h₃)
  have hRW : ∀ y, (R y).2 ∈ W (R y).1 := fun y => by
    simp only [hR]
    split_ifs
    · exact hWa _ ⟨rfl, 0, by simp; constructor <;> linarith [(hp y.1).1, (hp y.1).2]⟩
    · exact hWc _ ⟨rfl, 0, by simp; constructor <;> linarith [(hq y.1).1, (hq y.1).2]⟩
  have hRcov : ∀ d e, G.IsMeeting σ d e → d.2 ∈ W d.1 → e.2 ∈ W e.1 →
      ∃ γ ε', SameParam (R (γ, ε')) d ∧ SameParam (R (γ, !ε')) e := fun d e hde hd he => by
    obtain ⟨γ, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := hcov d e hde hd he
    · exact ⟨γ, β, by simpa [hR] using h₁, by simpa [hR] using h₂⟩
    · exact ⟨γ, !β, by simpa [hR] using h₂, by simpa [hR] using h₁⟩
  have hlist := isListing_sum (C' := Bool) (W := W) (R := R) hWper hmeet hlt hs hinj hPW hcovP
    (fun γ => (hRm γ).1) (fun γ => (hRm γ).2) hRinj hRW hRcov
  refine ((hlist.isGaussDiagramOf_linkAt_iff hσ hgσ).1 hD).isSecondMove hD₀ (fun _ => rfl)
    (fun d γ => hcomp σ (d, γ)) (fun y z hyz hne' => (hfloor y z hyz hne').symm) ?_ fun ε' => ?_
  · have hsym : ∀ γ, G.IsMarkedAt σ (R (γ, true)) (R (γ, false)) ↔
        G.IsMarkedAt σ (a.1, p γ) (c.1, q γ) := fun γ => by
      cases β
      exacts [⟨fun e => e.symm, fun e => e.symm⟩, Iff.rfl]
    simp only [Sum.elim_inr, ne_eq, decide_eq_decide, hsym]
    exact fun e => (iff_not_self (a := G.IsMarkedAt σ (a.1, p true) (c.1, q true))).elim
      (e.symm.trans hmark)
  -- neighbours
  simp only [GaussDiagram.IsNeighbourPair, Sum.elim_inr]
  by_cases hε' : ε' = β
  · simp only [hR, hε', if_true]
    refine ⟨trivial, a.2 - δ, a.2 + δ, by linarith, hp false, hp true, hne, ?_⟩
    rintro ⟨d | γ, ε''⟩ z₁ z₂ hz k
    · exact notMem_Icc_of_notMem_periodicWindow (fun e => hPW (d, ε'') (hWa _ e)) hz
        (by linarith) (by linarith) k
    · intro hk
      have hne' : ε'' ≠ β := fun e => by
        cases γ
        exacts [z₁ (by rw [e]), z₂ (by rw [e])]
      simp only [Sum.elim_inr, hne', if_false] at hz hk
      exact hself_a _ (hp' γ) (q γ + k) ⟨by linarith [hk.1], by linarith [hk.2]⟩
        ((hm' γ).congr (sameParam_self _) ⟨hz, k, rfl⟩)
  · simp only [hR, hε', if_false]
    refine ⟨trivial, c.2 - ρ, c.2 + ρ, by linarith, hq false, hq true,
      fun e => Bool.false_ne_true (hqinj _ _ ⟨rfl, 0, by simp [e]⟩), ?_⟩
    rintro ⟨d | γ, ε''⟩ z₁ z₂ hz k
    · exact notMem_Icc_of_notMem_periodicWindow (fun e => hPW (d, ε'') (hWc _ e)) hz
        (by linarith) (by linarith) k
    · intro hk
      have he : ε'' = β := hbool _ _ ε' (fun e => by
        cases γ
        exacts [z₁ (by rw [e]), z₂ (by rw [e])]) (Ne.symm hε')
      simp only [Sum.elim_inr, he, if_true] at hz hk
      exact hself_c (p γ + k) ⟨by linarith [hk.1], by linarith [hk.2]⟩ _ (hq' γ)
        ((hm' γ).congr ⟨hz, k, rfl⟩ (sameParam_self _))

/-- Round a tangency all times but its own are times of general position, and the Gauss diagrams
of the links at those times are virtually equivalent. -/
theorem IsTangencyAt.exists_nhds_isVirtuallyEquivalent (h : G.IsTangencyAt τ₀ a c)
    (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) :
    ∃ U ∈ 𝓝 τ₀, (∀ σ ∈ U, σ ≠ τ₀ → G.IsGenericAt σ) ∧
      ∀ σ ∈ U, ∀ σ' ∈ U, ∀ (hσ : σ ∈ Icc (0 : ℝ) 1) (hσ' : σ' ∈ Icc (0 : ℝ) 1)
        (D D' : GaussDiagram), D.IsGaussDiagramOf (G.linkAt hσ) →
          D'.IsGaussDiagramOf (G.linkAt hσ') → D.IsVirtuallyEquivalent D' := by
  classical
  have hunf := h.exists_unfolding G
  set b := G.shadow a.1 (τ₀, a.2) with hb_def
  obtain ⟨δ₁, ρ₁, κ₁, hδ₁, -, hρ₁, -, hκ₁, hev₁⟩ := hunf (1 / 4) (by norm_num)
  -- the meetings near the tangency at its own time
  have hiso : ∀ᶠ z in 𝓝 (a.2, c.2),
      G.shadow a.1 (τ₀, z.1) = G.shadow c.1 (τ₀, z.2) → z.1 = a.2 ∧ z.2 = c.2 := by
    obtain ⟨-, -, -, hone, -⟩ := hev₁.self_of_nhds
    filter_upwards [prod_mem_nhds
      (Icc_mem_nhds (show a.2 - δ₁ < a.2 by linarith) (show a.2 < a.2 + δ₁ by linarith))
      (Icc_mem_nhds (show c.2 - ρ₁ < c.2 by linarith) (show c.2 < c.2 + ρ₁ by linarith))]
      with z hz he
    exact hone rfl _ hz.1 _ hz.2 he
  obtain ⟨ηa, hηa, hfreea⟩ := exists_isMeeting_eq hτ₀ (h.immersed a) h.noTriple h.isMeeting
    (hiso.mono fun z hz he => (hz he).1)
  obtain ⟨ηc, hηc, hfreec⟩ := exists_isMeeting_eq hτ₀ (h.immersed c) h.noTriple h.isMeeting.symm
    (((continuous_swap.tendsto (c.2, a.2)).eventually hiso).mono fun z hz he => (hz he.symm).2)
  -- near the tangency no branch meets itself and the order of the branches persists
  obtain ⟨ε, hε, hself_a, hself_c, horder⟩ : ∃ ε > 0,
      (∀ z : ℝ × ℝ × ℝ, dist z (τ₀, a.2, a.2) < ε →
        ¬G.IsMeeting z.1 (a.1, z.2.1) (a.1, z.2.2)) ∧
      (∀ z : ℝ × ℝ × ℝ, dist z (τ₀, c.2, c.2) < ε →
        ¬G.IsMeeting z.1 (c.1, z.2.1) (c.1, z.2.2)) ∧
      ∀ z : ℝ × ℝ × ℝ, dist z (τ₀, a.2, c.2) < ε →
        0 < (G.level a.1 (z.1, z.2.1) - G.level c.1 (z.1, z.2.2)) *
            (G.level a.1 (τ₀, a.2) - G.level c.1 (τ₀, c.2)) ∧
          0 < (G.height b a.1 (z.1, z.2.1) - G.height b c.1 (z.1, z.2.2)) *
            (G.height b a.1 (τ₀, a.2) - G.height b c.1 (τ₀, c.2)) := by
    obtain ⟨e₁, he₁, k₁⟩ := Metric.eventually_nhds_iff.1
      (eventually_not_isMeeting hτ₀ (h.immersed a) (sameParam_self a))
    obtain ⟨e₂, he₂, k₂⟩ := Metric.eventually_nhds_iff.1
      (eventually_not_isMeeting hτ₀ (h.immersed c) (sameParam_self c))
    obtain ⟨e₃, he₃, k₃⟩ := Metric.eventually_nhds_iff.1
      (eventually_same_order hτ₀ h.isMeeting (A.mem_base b))
    exact ⟨min e₁ (min e₂ e₃), lt_min he₁ (lt_min he₂ he₃),
      fun z hz => k₁ (hz.trans_le (min_le_left _ _)),
      fun z hz => k₂ (hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
      fun z hz => k₃ (hz.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩
  obtain ⟨m, hm, hmδ, hmρ, hma, hmc, hmε, hm4⟩ : ∃ m : ℝ, 0 < m ∧ m < δ₁ ∧ m < ρ₁ ∧
      2 * m < ηa ∧ 2 * m < ηc ∧ m < ε ∧ m < 1 / 4 := by
    have hpos : 0 < min (min δ₁ ρ₁) (min (min (ηa / 2) (ηc / 2)) (min ε (1 / 4))) :=
      lt_min (lt_min hδ₁ hρ₁) (lt_min (lt_min (by linarith) (by linarith))
        (lt_min hε (by norm_num)))
    obtain ⟨m, hm, hlt⟩ := exists_between hpos
    simp only [lt_min_iff] at hlt
    exact ⟨m, hm, hlt.1.1, hlt.1.2, by linarith [hlt.2.1.1], by linarith [hlt.2.1.2], hlt.2.2.1,
      hlt.2.2.2⟩
  obtain ⟨δ₂, ρ₂, κ₂, hδ₂, hδ₂m, hρ₂, hρ₂m, hκ₂, hev₂⟩ := hunf (m / 2) (half_pos hm)
  set W : Fin G.numComponents → Set ℝ := fun i =>
    periodicWindow a.1 (a.2 - m) (a.2 + m) i ∪ periodicWindow c.1 (c.2 - m) (c.2 + m) i
  have hWper : ∀ i, ∀ t ∈ W i, ∀ k : ℤ, t + k ∈ W i := fun i t ht k =>
    ht.imp (fun ht => add_int_mem_periodicWindow ht k) fun ht => add_int_mem_periodicWindow ht k
  have hWmem : ∀ d, SameParam a d ∨ SameParam c d → d.2 ∈ W d.1 := by
    rintro d (⟨hd, k, hk⟩ | ⟨hd, k, hk⟩)
    exacts [.inl ⟨hd.symm, -k, by push_cast; linarith, by push_cast; linarith⟩,
      .inr ⟨hd.symm, -k, by push_cast; linarith, by push_cast; linarith⟩]
  have hgen : G.IsGenericOn τ₀ {d | d.2 ∉ W d.1} := by
    refine ⟨fun d _ => h.immersed d, fun d hd e _ hde => ?_,
      fun d _ e _ f _ => h.noTriple d e f⟩
    by_contra hli
    rcases h.sameParam d e hde hli with ⟨h₁, -⟩ | ⟨-, h₂⟩
    exacts [hd (hWmem d (.inl h₁)), absurd (hWmem e (.inl h₂)) (by assumption)]
  have hin : ∀ d e, G.IsMeeting τ₀ d e → d.2 ∈ closure (W d.1) →
      d.2 ∈ W d.1 ∧ e.2 ∈ W e.1 := fun d e hde hd => by
    rw [closure_union] at hd
    rcases hd with hd | hd
    · obtain ⟨hi, k, hk⟩ := mem_periodicWindow_of_mem_closure (l' := a.2 - 2 * m)
        (r' := a.2 + 2 * m) (by linarith) (by linarith) hd
      have sd : SameParam d (a.1, d.2 + k) := ⟨hi, k, rfl⟩
      obtain ⟨ht, hce⟩ := hfreea _ ⟨by linarith [hk.1], by linarith [hk.2]⟩ e
        (hde.congr sd (sameParam_self e))
      exact ⟨hWmem d (.inl (ht ▸ sd).symm), hWmem e (.inr hce)⟩
    · obtain ⟨hi, k, hk⟩ := mem_periodicWindow_of_mem_closure (l' := c.2 - 2 * m)
        (r' := c.2 + 2 * m) (by linarith) (by linarith) hd
      have sd : SameParam d (c.1, d.2 + k) := ⟨hi, k, rfl⟩
      obtain ⟨ht, hae⟩ := hfreec _ ⟨by linarith [hk.1], by linarith [hk.2]⟩ e
        (hde.congr sd (sameParam_self e))
      exact ⟨hWmem d (.inr (ht ▸ sd).symm), hWmem e (.inl hae)⟩
  obtain ⟨C, hC, P, s, hcomp, -, hev⟩ := exists_nearby_crossings
    (ℓ := fun y : ThickenedSurface S => (y.2 : ℝ))
    (continuous_subtype_val.comp continuous_snd)
    (fun y y' hp hℓ => Prod.ext hp (Subtype.ext hℓ)) hτ₀ W
    (fun i => (isOpen_periodicWindow _ _ _ i).union (isOpen_periodicWindow _ _ _ i))
    hWper hgen hin
  obtain ⟨U, hU, hUall⟩ := eventually_iff_exists_mem.1
    ((h.eventually_isGenericAt hτ₀).and (hev.and (hev₁.and (hev₂.and
      (Metric.ball_mem_nhds τ₀ hε : ∀ᶠ τ in 𝓝 τ₀, τ ∈ Metric.ball τ₀ ε)))))
  -- the two unfoldings have their crossings on the same side
  have hκs : 0 < κ₁ * κ₂ := mul_pos_of_sides hκ₂ hU fun τ hτ hs => by
    obtain ⟨-, -, ⟨-, -, h₁, -⟩, ⟨-, -, -, -, h₂⟩, -⟩ := hUall τ hτ
    obtain ⟨u, -, u', -, hu, -, hu', -, -, he, -⟩ := h₂ hs
    refine (mul_ne_zero hκ₁ (right_ne_zero_of_mul hs.ne)).lt_or_gt.resolve_right fun hp => ?_
    exact h₁ hp u ⟨by linarith [hu.1], by linarith [hu.2]⟩ u'
      ⟨by linarith [hu'.1], by linarith [hu'.2]⟩ he
  obtain ⟨D₀, hD₀⟩ := GaussDiagram.exists_isReadFrom (P τ₀) s hev.self_of_nhds.2.2.2.1
  -- every diagram of a nearby time is equivalent to the one read from the persisting crossings
  suffices key : ∀ σ ∈ U, ∀ (hσ : σ ∈ Icc (0 : ℝ) 1) (D : GaussDiagram),
      D.IsGaussDiagramOf (G.linkAt hσ) → D.IsVirtuallyEquivalent D₀ from
    ⟨U, hU, fun σ hσ => (hUall σ hσ).1, fun σ hσU σ' hσU' hσ hσ' D D' hD hD' =>
      Relation.EqvGen.trans _ _ _ (key σ hσU hσ D hD) (.symm _ _ (key σ' hσU' hσ' D' hD'))⟩
  intro σ hσU hσ D hD
  have hgσ : G.IsGenericAt σ := (isGeneric_linkAt_iff hσ).1 hD.1
  obtain ⟨-, ⟨hmeet, hlt, hs, hinj, hfloor, hout, hcov⟩, ⟨hbase, -, hnone₁, -, htwo₁⟩,
    ⟨-, -, -, -, htwo₂⟩, hσε⟩ := hUall σ hσU
  replace hσε : |σ - τ₀| < ε := hσε
  have hPW : ∀ y, (P σ y).2 ∉ W (P σ y).1 := fun y hy => hout y (subset_closure hy)
  have hdist : ∀ {p q p₀ q₀ : ℝ}, p ∈ Icc (p₀ - m) (p₀ + m) → q ∈ Icc (q₀ - m) (q₀ + m) →
      dist ((σ, p, q) : ℝ × ℝ × ℝ) (τ₀, p₀, q₀) < ε := fun hp hq => by
    simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]
    exact ⟨abs_lt.1 hσε, ⟨by linarith [hp.1], by linarith [hp.2]⟩,
      by linarith [hq.1], by linarith [hq.2]⟩
  -- meetings inside the windows join the two branches
  have hins : ∀ u v, G.IsMeeting σ u v → u.2 ∈ W u.1 → v.2 ∈ W v.1 →
      ∃ p ∈ Icc (a.2 - m) (a.2 + m), ∃ q ∈ Icc (c.2 - m) (c.2 + m),
        G.shadow a.1 (σ, p) = G.shadow c.1 (σ, q) ∧
        (SameParam (a.1, p) u ∧ SameParam (c.1, q) v ∨
          SameParam (a.1, p) v ∧ SameParam (c.1, q) u) := fun u v huv hu hv => by
    rcases hu with ⟨hu₁, k, hk⟩ | ⟨hu₁, k, hk⟩ <;> rcases hv with ⟨hv₁, k', hk'⟩ | ⟨hv₁, k', hk'⟩
    · exact absurd (huv.congr (⟨hu₁, k, rfl⟩ : SameParam u (a.1, u.2 + k))
        (⟨hv₁, k', rfl⟩ : SameParam v (a.1, v.2 + k')))
        (hself_a (σ, _, _) (hdist (Ioo_subset_Icc_self hk) (Ioo_subset_Icc_self hk')))
    · have su : SameParam u (a.1, u.2 + k) := ⟨hu₁, k, rfl⟩
      have sv : SameParam v (c.1, v.2 + k') := ⟨hv₁, k', rfl⟩
      exact ⟨_, Ioo_subset_Icc_self hk, _, Ioo_subset_Icc_self hk', (huv.congr su sv).1,
        .inl ⟨su.symm, sv.symm⟩⟩
    · have su : SameParam u (c.1, u.2 + k) := ⟨hu₁, k, rfl⟩
      have sv : SameParam v (a.1, v.2 + k') := ⟨hv₁, k', rfl⟩
      exact ⟨_, Ioo_subset_Icc_self hk', _, Ioo_subset_Icc_self hk, (huv.congr su sv).1.symm,
        .inr ⟨sv.symm, su.symm⟩⟩
    · exact absurd (huv.congr (⟨hu₁, k, rfl⟩ : SameParam u (c.1, u.2 + k))
        (⟨hv₁, k', rfl⟩ : SameParam v (c.1, v.2 + k')))
        (hself_c (σ, _, _) (hdist (Ioo_subset_Icc_self hk) (Ioo_subset_Icc_self hk')))
  have hne₀ : σ ≠ τ₀ := fun e => h.dependent (e ▸ hgσ.transverse a c (e ▸ h.isMeeting))
  rcases (mul_ne_zero hκ₂ (sub_ne_zero.2 hne₀)).lt_or_gt with hc | hc
  swap
  · -- no crossing in the windows
    have hlist : G.IsListing σ (P σ) s :=
      isListing_of_not_inside hmeet hlt hs hinj hcov fun u v huv hu hv => by
        obtain ⟨p, hp, q, hq, he, -⟩ := hins u v huv hu hv
        refine hnone₁ (pos_of_mul_pos_left (b := κ₂ * κ₂) ?_ (mul_self_nonneg _)) p
          ⟨by linarith [hp.1], by linarith [hp.2]⟩ q ⟨by linarith [hq.1], by linarith [hq.2]⟩ he
        nlinarith [mul_pos hκs hc]
    refine .rel _ _ (.inl (((hlist.isGaussDiagramOf_linkAt_iff hσ hgσ).1 hD).isIso_of_floor hD₀
      (fun y => (hcomp σ y).symm) fun y z hyz hne => hfloor y z ?_ hne))
    rwa [hcomp σ y, hcomp σ z] at hyz
  -- two crossings in the windows
  obtain ⟨u, v, u', v', hu, hv, hu', hv', huv, e₁, e₂, hx, -⟩ := htwo₂ hc
  have hκ₁' : κ₁ * (σ - τ₀) < 0 := by
    by_contra hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hn) hc.le,
      mul_pos hκs (mul_self_pos.2 (sub_ne_zero.2 hne₀))]
  obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, huniq⟩ := htwo₁ hκ₁'
  set p : Bool → ℝ := fun γ => if γ then v else u
  set q : Bool → ℝ := fun γ => if γ then v' else u'
  have hp : ∀ γ, p γ ∈ Icc (a.2 - δ₂) (a.2 + δ₂) := fun γ => by cases γ; exacts [hu, hv]
  have hq : ∀ γ, q γ ∈ Icc (c.2 - ρ₂) (c.2 + ρ₂) := fun γ => by cases γ; exacts [hu', hv']
  have hX : ∀ {z}, z ∈ Icc (a.2 - m) (a.2 + m) → z ∈ Icc (a.2 - δ₁) (a.2 + δ₁) := fun hz =>
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hY : ∀ {z}, z ∈ Icc (c.2 - m) (c.2 + m) → z ∈ Icc (c.2 - ρ₁) (c.2 + ρ₁) := fun hz =>
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hp' : ∀ γ, p γ ∈ Icc (a.2 - m) (a.2 + m) := fun γ =>
    ⟨by linarith [(hp γ).1], by linarith [(hp γ).2]⟩
  have hq' : ∀ γ, q γ ∈ Icc (c.2 - m) (c.2 + m) := fun γ =>
    ⟨by linarith [(hq γ).1], by linarith [(hq γ).2]⟩
  have hord : ∀ γ, _ ∧ _ := fun γ => horder (σ, p γ, q γ) (hdist (hp' γ) (hq' γ))
  have hpq : ∀ γ, G.shadow a.1 (σ, p γ) = G.shadow c.1 (σ, q γ) := fun γ => by
    cases γ; exacts [e₁, e₂]
  refine .rel _ _ (.inr (.inr (.inl (isSecondMove_of_pair hσ hgσ hWper hm4
    (fun i => subset_union_left) (fun i => subset_union_right) hcomp
    ⟨hmeet, hlt, hs, hinj, hfloor, hPW, hcov⟩
    (fun t ht t' ht' => hself_a (σ, t, t') (hdist ht ht'))
    (fun t ht t' ht' => hself_c (σ, t, t') (hdist ht ht')) (by linarith) (by linarith) hp hq
    huv.ne hpq (β := decide (G.level c.1 (τ₀, c.2) < G.level a.1 (τ₀, a.2)))
    (fun γ => ?_) (tangency_mark (b := b)
      (fun γ => hbase (p γ) (hX (hp' γ))) hpq hx fun γ => hord γ) ?_ hD hD₀))))
  · exact tangency_level (hord γ).1
  intro d e hde hd he
  obtain ⟨s', hs', t', ht', he', hor⟩ := hins d e hde hd he
  have a₁ := huniq u (hX (hp' false)) u' (hY (hq' false)) e₁
  have a₂ := huniq v (hX (hp' true)) v' (hY (hq' true)) e₂
  have a₃ := huniq s' (hX hs') t' (hY ht') he'
  have hk : s' = u ∧ t' = u' ∨ s' = v ∧ t' = v' := by
    rcases a₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases a₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [absurd huv (lt_irrefl _), a₃, a₃.symm, absurd huv (lt_irrefl _)]
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨false, hor⟩, ⟨true, hor⟩]

end Canon.SurfaceFamily
