/-
A closed curve with an arc in a graph, pushed off the graph.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.Loops
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Pushing an arc off a graph

In a strip along a graph a stretch `δ` of the middle line joins two points of a closed curve that
meets the stretch there only. An arc of the curve and `δ` make a closed curve, which is
homotopic to one that runs along the arc outside a thin rectangle about `δ` and straight through
the rectangle, so that it meets the graph in fewer points than the whole curve does.

## Main results

* `Manifold3.Hyperbolisation.exists_pushed_circle`: the pushed curve.
-/

noncomputable section

open Set Function Topology Filter
open scoped Real

namespace Manifold3.Hyperbolisation

variable {X : Type*} [TopologicalSpace X]

/-- **An arc pushed off a graph.** -/
theorem exists_pushed_circle [T2Space X] {Q : Set X} {Θ : ℝ × ℝ → X} (hΘ : Continuous Θ)
    (hinj : ∀ a, InjOn Θ (Ioo a (a + 1) ×ˢ Ioo (-1) 1))
    (hopen : ∀ a, ∀ W ⊆ Ioo a (a + 1) ×ˢ Ioo (-1 : ℝ) 1, IsOpen W → IsOpen (Θ '' W))
    (hΘQ : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → Θ p ∈ Q → p.2 = 0) (hQ : ∀ x, Θ (x, 0) ∈ Q)
    {γ : ℝ → X} (hγ : Continuous γ) (hγi : InjOn γ (Ico 0 1)) (hper : Periodic γ 1)
    (hfin : (Q ∩ range γ).Finite) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) {x₀ x₁ : ℝ} (hx : x₀ < x₁)
    (hx1 : x₁ < x₀ + 1) (h0 : Θ (x₀, 0) = γ 0) (h1 : Θ (x₁, 0) = γ β)
    (hmid : ∀ x ∈ Ioo x₀ x₁, Θ (x, 0) ∉ range γ) :
    ∃ k k' : C(Circle, X), (∀ t ∈ Icc (0 : ℝ) 1, k (Circle.exp (2 * π * t)) =
        if t ≤ 1 / 2 then Θ (x₀ + 2 * t * (x₁ - x₀), 0) else γ (β * (2 - 2 * t))) ∧
      k.Homotopic k' ∧ Injective k' ∧ (Q ∩ range k').Finite ∧
      (Q ∩ range k').ncard < (Q ∩ range γ).ncard := by
  classical
  have hrng : IsClosed (range γ) := by
    rw [← hper.image_Icc one_pos 0]
    exact (isCompact_Icc.image hγ).isClosed
  set c : ℝ := (x₀ + x₁ - 1) / 2 with hc
  have hcx : ∀ x ∈ Icc x₀ x₁, x ∈ Ioo c (c + 1) := fun x hx' =>
    ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  set Ω : Set (ℝ × ℝ) := Ioo c (c + 1) ×ˢ Ioo (-1) 1
  have hΩi : InjOn Θ Ω := hinj c
  -- the line near the stretch meets the curve in the two ends only
  have hB : {x ∈ Ioo c (c + 1) | Θ (x, 0) ∈ range γ}.Finite := by
    refine Finite.of_finite_image (f := fun x => Θ (x, 0))
      (hfin.subset (image_subset_iff.2 fun x hx' => ⟨hQ x, hx'.2⟩)) fun x hx' y hy h => ?_
    exact (Prod.mk.inj (hΩi (show (x, (0 : ℝ)) ∈ Ω from ⟨hx'.1, by norm_num⟩)
      (show (y, (0 : ℝ)) ∈ Ω from ⟨hy.1, by norm_num⟩) h)).1
  set G₀ : Set ℝ := Ioo c (c + 1) \ ({x ∈ Ioo c (c + 1) | Θ (x, 0) ∈ range γ} \ {x₀, x₁})
  have hG₀ : IsOpen G₀ := isOpen_Ioo.sdiff (hB.subset sdiff_subset).isClosed
  have hIG₀ : Icc x₀ x₁ ⊆ G₀ := fun x hx' => ⟨hcx x hx', fun h => by
    rcases hx'.1.eq_or_lt with h' | h'
    · exact h.2 (.inl h'.symm)
    rcases hx'.2.eq_or_lt with h'' | h''
    · exact h.2 (.inr h'')
    exact hmid x ⟨h', h''⟩ h.1.2⟩
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.1 hG₀ x₀ (hIG₀ (left_mem_Icc.2 hx.le))
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 hG₀ x₁ (hIG₀ (right_mem_Icc.2 hx.le))
  set ρ : ℝ := min r₀ r₁ / 2
  have hρ : 0 < ρ := half_pos (lt_min hr₀ hr₁)
  set I₀ : Set ℝ := Icc (x₀ - ρ) (x₁ + ρ)
  have hI₀ : I₀ ⊆ G₀ := fun x hx' => by
    have hρ₀ : ρ < r₀ := (half_lt_self (lt_min hr₀ hr₁)).trans_le (min_le_left _ _)
    have hρ₁ : ρ < r₁ := (half_lt_self (lt_min hr₀ hr₁)).trans_le (min_le_right _ _)
    rcases lt_or_ge x x₀ with h | h
    · exact hball₀ (by rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
                       linarith [hx'.1])
    rcases le_or_gt x x₁ with h' | h'
    · exact hIG₀ ⟨h, h'⟩
    · exact hball₁ (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
                       linarith [hx'.2])
  have hseg : ∀ x ∈ I₀, Θ (x, 0) ∈ range γ → x = x₀ ∨ x = x₁ := fun x hx' h =>
    not_not.1 fun hne => (hI₀ hx').2 ⟨⟨(hI₀ hx').1, h⟩, hne⟩
  -- the inverse of the window
  set inv : X → ℝ × ℝ := invFunOn Θ Ω
  have hinv : ∀ p ∈ Ω, inv (Θ p) = p := fun p hp => hΩi.leftInvOn_invFunOn hp
  have hinv' : ∀ z ∈ Θ '' Ω, Θ (inv z) = z := fun z hz => invFunOn_eq hz
  have hΩo : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  have hΘΩ : IsOpen (Θ '' Ω) := hopen c Ω subset_rfl hΩo
  have hinvc : ContinuousOn inv (Θ '' Ω) := by
    refine (continuousOn_open_iff hΘΩ).2 fun W hW => ?_
    convert hopen c (W ∩ Ω) inter_subset_right (hW.inter hΩo) using 1
    ext z
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hz⟩
      rw [mem_preimage, hinv p hp] at hz
      exact ⟨p, ⟨hz, hp⟩, rfl⟩
    · rintro ⟨p, ⟨hpW, hp⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, by rwa [mem_preimage, hinv p hp]⟩
  have hx₀Ω : (x₀, (0 : ℝ)) ∈ Ω := ⟨hcx _ (left_mem_Icc.2 hx.le), by norm_num⟩
  have hx₁Ω : (x₁, (0 : ℝ)) ∈ Ω := ⟨hcx _ (right_mem_Icc.2 hx.le), by norm_num⟩
  -- short pieces of the curve at the ends lie in the window
  obtain ⟨e₀, he₀, hend₀⟩ := Metric.isOpen_iff.1 (hΘΩ.preimage hγ) 0
    (show γ 0 ∈ Θ '' Ω from h0 ▸ mem_image_of_mem Θ hx₀Ω)
  obtain ⟨e₁, he₁, hend₁⟩ := Metric.isOpen_iff.1 (hΘΩ.preimage hγ) β
    (show γ β ∈ Θ '' Ω from h1 ▸ mem_image_of_mem Θ hx₁Ω)
  set t₀ : ℝ := min (e₀ / 2) (β / 4)
  set t₁ : ℝ := β - min (e₁ / 2) (β / 4)
  have ht₀ : 0 < t₀ := lt_min (half_pos he₀) (by linarith [hβ.1])
  have ht₁ : t₁ < β := sub_lt_self _ (lt_min (half_pos he₁) (by linarith [hβ.1]))
  have ht₀₁ : t₀ < t₁ := by
    have := min_le_right (e₀ / 2) (β / 4)
    have := min_le_right (e₁ / 2) (β / 4)
    simp only [t₀, t₁]
    linarith [hβ.1]
  have hwin₀ : ∀ s ∈ Icc 0 t₀, γ s ∈ Θ '' Ω := fun s hs => hend₀ (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact (hs.2.trans (min_le_left _ _)).trans_lt (half_lt_self he₀))
  have hwin₁ : ∀ s ∈ Icc t₁ β, γ s ∈ Θ '' Ω := fun s hs => hend₁ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs.2)]
    have := min_le_left (e₁ / 2) (β / 4)
    have := hs.1
    simp only [t₁] at this
    linarith [half_lt_self he₁])
  have hIco : ∀ s ∈ Icc (0 : ℝ) β, s ∈ Ico (0 : ℝ) 1 := fun s hs =>
    ⟨hs.1, hs.2.trans_lt hβ.2⟩
  -- the height of the rectangle
  set mid : Set X := γ '' Icc t₀ t₁
  obtain ⟨U₁, U₂, -, hU₂, hI₁, hU₂0, hU⟩ := generalized_tube_lemma
    (isCompact_Icc (a := x₀ - ρ) (b := x₁ + ρ)) (isCompact_singleton (x := (0 : ℝ)))
    ((isCompact_Icc.image hγ).isClosed.isOpen_compl.preimage hΘ : IsOpen (Θ ⁻¹' midᶜ)) (by
      rintro ⟨x, y⟩ ⟨hx', rfl⟩ ⟨s, hs, hsx⟩
      have hs' : s ∈ Icc (0 : ℝ) β := ⟨ht₀.le.trans hs.1, hs.2.trans ht₁.le⟩
      rcases hseg x hx' ⟨s, hsx⟩ with rfl | rfl
      · linarith [hγi (hIco s hs') (hIco 0 (left_mem_Icc.2 hβ.1.le)) (hsx.trans h0), hs.1]
      · linarith [hγi (hIco s hs') (hIco β (right_mem_Icc.2 hβ.1.le)) (hsx.trans h1), hs.2])
  have hside : ∀ x ∈ I₀, x ≠ x₀ → x ≠ x₁ → IsOpen {y | Θ (x, y) ∉ range γ} ∧
      (0 : ℝ) ∈ {y | Θ (x, y) ∉ range γ} := fun x hx' hne hne' =>
    ⟨hrng.isOpen_compl.preimage (hΘ.comp (by fun_prop)),
      fun h => (hseg x hx' h).elim hne hne'⟩
  obtain ⟨hl, hl0⟩ := hside (x₀ - ρ) ⟨le_rfl, by linarith⟩ (by linarith) (by linarith)
  obtain ⟨hr, hr0⟩ := hside (x₁ + ρ) ⟨by linarith, le_rfl⟩ (by linarith) (by linarith)
  obtain ⟨η₀, hη₀, hη⟩ := Metric.isOpen_iff.1 ((hU₂.inter (hl.inter hr)))
    0 ⟨hU₂0 rfl, hl0, hr0⟩
  set η : ℝ := min (η₀ / 2) (1 / 2)
  have hηpos : 0 < η := lt_min (half_pos hη₀) (by norm_num)
  have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hηball : ∀ y ∈ Icc (-η) η, y ∈ U₂ ∧ Θ (x₀ - ρ, y) ∉ range γ ∧ Θ (x₁ + ρ, y) ∉ range γ :=
    fun y hy => hη (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact ((abs_le.2 hy).trans (min_le_left _ _)).trans_lt (half_lt_self hη₀))
  set box : Set (ℝ × ℝ) := I₀ ×ˢ Icc (-η) η with hbox
  set R : Set X := Θ '' box
  have hboxΩ : box ⊆ Ω := fun p hp =>
    ⟨(hI₀ hp.1).1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hRc : IsClosed R := ((isCompact_Icc.prod isCompact_Icc).image hΘ).isClosed
  set R' : Set X := Θ '' (Ioo (x₀ - ρ) (x₁ + ρ) ×ˢ Ioo (-η) η)
  have hR' : IsOpen R' := hopen c _ ((Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans
    hboxΩ) (isOpen_Ioo.prod isOpen_Ioo)
  have hR'R : R' ⊆ R := image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hmidR : ∀ s ∈ Icc t₀ t₁, γ s ∉ R := by
    rintro s hs ⟨p, hp, he⟩
    exact hU (show p ∈ U₁ ×ˢ U₂ from ⟨hI₁ hp.1, (hηball _ hp.2).1⟩) ⟨s, hs, he.symm⟩
  -- where the curve leaves the rectangle it is at the top or the bottom
  have edge : ∀ s, γ s ∈ R → s ∈ closure {u | γ u ∉ R} →
      inv (γ s) ∈ box ∧ Θ (inv (γ s)) = γ s ∧ |(inv (γ s)).2| = η := by
    rintro s ⟨p, hp, he⟩ hcl
    rw [← he, hinv p (hboxΩ hp)]
    refine ⟨hp, rfl, le_antisymm (abs_le.2 hp.2) (not_lt.1 fun hlt => ?_)⟩
    have hxne : p.1 ∈ Ioo (x₀ - ρ) (x₁ + ρ) := by
      constructor
      · refine lt_of_le_of_ne hp.1.1 fun h => (hηball _ hp.2).2.1 ⟨s, ?_⟩
        rw [← he, h]
      · refine lt_of_le_of_ne hp.1.2 fun h => (hηball _ hp.2).2.2 ⟨s, ?_⟩
        rw [← he, ← h]
    obtain ⟨u, hu, huR⟩ := mem_closure_iff.1 hcl _ (hR'.preimage hγ)
      (show γ s ∈ R' from ⟨p, ⟨hxne, abs_lt.1 hlt⟩, he⟩)
    exact huR (hR'R hu)
  have hend : γ 0 ∈ R' ∧ γ β ∈ R' :=
    ⟨⟨(x₀, 0), ⟨⟨by linarith, by linarith⟩, by simp [hηpos]⟩, h0⟩,
      ⟨(x₁, 0), ⟨⟨by linarith, by linarith⟩, by simp [hηpos]⟩, h1⟩⟩
  -- the last and the first time in the rectangle
  have hTa : IsCompact (Icc 0 t₀ ∩ γ ⁻¹' R) := isCompact_Icc.inter_right (hRc.preimage hγ)
  have hTb : IsCompact (Icc t₁ β ∩ γ ⁻¹' R) := isCompact_Icc.inter_right (hRc.preimage hγ)
  have ha := hTa.sSup_mem ⟨0, left_mem_Icc.2 ht₀.le, hR'R hend.1⟩
  have hb := hTb.sInf_mem ⟨β, right_mem_Icc.2 ht₁.le, hR'R hend.2⟩
  set σa : ℝ := sSup (Icc 0 t₀ ∩ γ ⁻¹' R)
  set σb : ℝ := sInf (Icc t₁ β ∩ γ ⁻¹' R)
  have hout : ∀ s ∈ Ioo σa σb, γ s ∉ R := fun s hs h => by
    rcases le_or_gt s t₀ with h₀ | h₀
    · exact hs.1.not_ge (le_csSup hTa.bddAbove ⟨⟨ha.1.1.trans hs.1.le, h₀⟩, h⟩)
    rcases lt_or_ge s t₁ with h₁ | h₁
    · exact hmidR s ⟨h₀.le, h₁.le⟩ h
    · exact hs.2.not_ge (csInf_le hTb.bddBelow ⟨⟨h₁, hs.2.le.trans hb.1.2⟩, h⟩)
  have hat₀ : σa < t₀ := ha.1.2.lt_of_ne fun h => hmidR t₀ ⟨le_rfl, ht₀₁.le⟩ (h ▸ ha.2)
  have hbt₁ : t₁ < σb := hb.1.1.lt_of_ne fun h => hmidR t₁ ⟨ht₀₁.le, le_rfl⟩ (h.symm ▸ hb.2)
  have hab : σa < σb := hat₀.trans (ht₀₁.trans hbt₁)
  have hpos : 0 < σa := by
    refine ha.1.1.lt_of_ne fun h => ?_
    have hn := inter_mem (Ioc_mem_nhdsGT ht₀)
      (nhdsWithin_le_nhds (hγ.continuousAt.preimage_mem_nhds (hR'.mem_nhds hend.1)))
    obtain ⟨s, hs, hsR⟩ := Filter.nonempty_of_mem hn
    exact absurd (le_csSup hTa.bddAbove ⟨⟨hs.1.le, hs.2⟩, hR'R hsR⟩) (h ▸ hs.1).not_ge
  have hlt : σb < β := by
    refine hb.1.2.lt_of_ne fun h => ?_
    have hn := inter_mem (Ico_mem_nhdsLT ht₁)
      (nhdsWithin_le_nhds (hγ.continuousAt.preimage_mem_nhds (hR'.mem_nhds hend.2)))
    obtain ⟨s, hs, hsR⟩ := Filter.nonempty_of_mem hn
    exact absurd (csInf_le hTb.bddBelow ⟨⟨hs.1, hs.2.le⟩, hR'R hsR⟩) (h ▸ hs.2).not_ge
  have hcla : σa ∈ closure {u | γ u ∉ R} :=
    closure_mono (fun s hs => hout s hs) (by rw [closure_Ioo hab.ne]; exact left_mem_Icc.2 hab.le)
  have hclb : σb ∈ closure {u | γ u ∉ R} :=
    closure_mono (fun s hs => hout s hs) (by rw [closure_Ioo hab.ne]; exact right_mem_Icc.2 hab.le)
  obtain ⟨hpa, hΘa, hya⟩ := edge σa ha.2 hcla
  obtain ⟨hpb, hΘb, hyb⟩ := edge σb hb.2 hclb
  -- the family of curves
  let ta : ℝ → ℝ := fun r => σa * r
  let tb : ℝ → ℝ := fun r => β - (β - σb) * r
  have hta : ∀ r ∈ Icc (0 : ℝ) 1, ta r ∈ Icc 0 t₀ := fun r hr' =>
    ⟨mul_nonneg ha.1.1 hr'.1, (mul_le_of_le_one_right ha.1.1 hr'.2).trans ha.1.2⟩
  have htb : ∀ r ∈ Icc (0 : ℝ) 1, tb r ∈ Icc t₁ β := fun r hr' => by
    have h1' := mul_le_of_le_one_right (sub_nonneg.2 hlt.le) hr'.2
    have h2' := mul_nonneg (sub_nonneg.2 hlt.le) hr'.1
    constructor <;> simp only [tb] <;> linarith
  let line : ℝ → ℝ → ℝ × ℝ := fun r t =>
    inv (γ (ta r)) + (2 * t) • (inv (γ (tb r)) - inv (γ (ta r)))
  let arc : ℝ → ℝ → ℝ := fun r t => tb r + (2 * t - 1) * (ta r - tb r)
  let L : ℝ × ℝ → X := fun q =>
    if q.2 ≤ 1 / 2 then Θ (line q.1 q.2) else γ (arc q.1 q.2)
  have hline : ∀ r ∈ Icc (0 : ℝ) 1, Θ (line r 0) = γ (ta r) ∧ Θ (line r (1 / 2)) = γ (tb r) :=
    fun r hr' => by
      constructor
      · simp only [line, mul_zero, zero_smul, add_zero]
        exact hinv' _ (hwin₀ _ (hta r hr'))
      · simp only [line, mul_one_div, div_self (two_ne_zero' ℝ), one_smul, add_sub_cancel]
        exact hinv' _ (hwin₁ _ (htb r hr'))
  have hLc : ContinuousOn L (Icc 0 1 ×ˢ Icc 0 1) := by
    have hia : ContinuousOn (fun r => inv (γ (ta r))) (Icc 0 1) :=
      hinvc.comp (hγ.comp (by fun_prop : Continuous ta)).continuousOn fun r hr' =>
        hwin₀ _ (hta r hr')
    have hib : ContinuousOn (fun r => inv (γ (tb r))) (Icc 0 1) :=
      hinvc.comp (hγ.comp (by fun_prop : Continuous tb)).continuousOn fun r hr' =>
        hwin₁ _ (htb r hr')
    have hcov : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆
        Icc 0 1 ×ˢ Icc 0 (1 / 2) ∪ Icc 0 1 ×ˢ Icc (1 / 2) 1 := fun q hq => by
      rcases le_total q.2 (1 / 2) with h | h
      exacts [.inl ⟨hq.1, hq.2.1, h⟩, .inr ⟨hq.1, h, hq.2.2⟩]
    refine ContinuousOn.mono ?_ hcov
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)
    · refine (hΘ.comp_continuousOn ?_).congr fun q hq => if_pos hq.2.2
      have hfst : MapsTo Prod.fst (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2)) (Icc 0 1) := fun q hq => hq.1
      exact (hia.comp continuous_fst.continuousOn hfst).add
        ((show Continuous fun q : ℝ × ℝ => 2 * q.2 by fun_prop).continuousOn.smul ((hib.comp continuous_fst.continuousOn hfst).sub
          (hia.comp continuous_fst.continuousOn hfst)))
    · refine (hγ.comp (by fun_prop : Continuous fun q : ℝ × ℝ => arc q.1 q.2)).continuousOn.congr
        fun q hq => ?_
      by_cases h : q.2 ≤ 1 / 2
      · have h' : q.2 = 1 / 2 := le_antisymm h hq.2.1
        show (if _ then _ else _) = γ (arc q.1 q.2)
        rw [if_pos h, h', (hline _ hq.1).2]
        simp only [arc]
        norm_num
      · exact if_neg h
  have hLe : ∀ r ∈ Icc (0 : ℝ) 1, L (r, 0) = L (r, 1) := fun r hr' => by
    simp only [L]
    rw [if_pos (by norm_num), if_neg (by norm_num), (hline r hr').1]
    simp only [arc]
    congr 1
    ring
  have hsec : ∀ r ∈ Icc (0 : ℝ) 1, ContinuousOn (fun t => L (r, t)) (Icc 0 1) := fun r hr' =>
    hLc.comp (by fun_prop) fun t ht => ⟨hr', ht⟩
  obtain ⟨k, hk, -, -⟩ :=
    exists_circleMap_of_loop (hsec 0 (by simp)) (hLe 0 (by simp))
  obtain ⟨k', hk', hk'r, hk'i⟩ :=
    exists_circleMap_of_loop (hsec 1 (by simp)) (hLe 1 (by simp))
  refine ⟨k, k', fun t ht => ?_, homotopic_of_loops hLc hLe hk hk', hk'i ?_, ?_⟩
  · rw [hk t ht]
    have e0 : inv (γ (ta 0)) = (x₀, 0) := by
      simp only [ta, mul_zero]; rw [← h0, hinv _ hx₀Ω]
    have e1 : inv (γ (tb 0)) = (x₁, 0) := by
      simp only [tb, mul_zero, sub_zero]; rw [← h1, hinv _ hx₁Ω]
    simp only [L]
    split_ifs with h
    · simp only [line, e0, e1]
      exact congrArg Θ (Prod.ext (by simp [smul_eq_mul]) (by simp))
    · simp only [arc, ta, tb]
      congr 1
      ring
  -- at the end the line runs through the rectangle and the arc outside it
  · have e0 : ta 1 = σa := mul_one _
    have e1 : tb 1 = σb := by simp [tb]
    have hbox' : ∀ t ∈ Icc (0 : ℝ) (1 / 2), line 1 t ∈ box := fun t ht => by
      simp only [line, e0, e1]
      exact ((convex_Icc _ _).prod (convex_Icc _ _)).add_smul_sub_mem hpa hpb
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have harc : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, arc 1 t ∈ Ioo σa σb := fun t ht => by
      simp only [arc, e0, e1]
      constructor <;> nlinarith [ht.1, ht.2]
    have hne : inv (γ σb) - inv (γ σa) ≠ 0 := sub_ne_zero.2 fun h => hab.ne (hγi
      (hIco _ ⟨ha.1.1, (hab.trans hlt).le⟩) (hIco _ ⟨ha.1.1.trans hab.le, hlt.le⟩)
      (by rw [← hΘa, ← hΘb, h]))
    intro s hs t ht hst
    simp only [L] at hst
    split_ifs at hst with h h' h'
    · have := hΩi (hboxΩ (hbox' s ⟨hs.1, h⟩)) (hboxΩ (hbox' t ⟨ht.1, h'⟩)) hst
      simp only [line, e0, e1, add_right_inj] at this
      linarith [smul_left_injective ℝ hne this]
    · exact absurd ⟨_, hbox' s ⟨hs.1, h⟩, hst⟩ (hout _ (harc t ⟨not_le.1 h', ht.2⟩))
    · exact absurd ⟨_, hbox' t ⟨ht.1, h'⟩, hst.symm⟩ (hout _ (harc s ⟨not_le.1 h, hs.2⟩))
    · have hs' := harc s ⟨not_le.1 h, hs.2⟩
      have ht' := harc t ⟨not_le.1 h', ht.2⟩
      have := hγi (hIco _ ⟨(hpos.trans hs'.1).le, (hs'.2.trans hlt).le⟩)
        (hIco _ ⟨(hpos.trans ht'.1).le, (ht'.2.trans hlt).le⟩) hst
      simp only [arc, e0, e1] at this
      nlinarith
  -- the count
  · set T : Set X := γ '' (Ioo 0 β ∩ γ ⁻¹' Q)
    set Z : Set X := Θ '' ((fun t => line 1 t) '' Icc 0 (1 / 2) ∩ {p | p.2 = 0})
    have e0 : ta 1 = σa := mul_one _
    have e1 : tb 1 = σb := by simp [tb]
    have hZ : Z.Subsingleton := by
      refine Subsingleton.image ?_ Θ
      rintro _ ⟨⟨s, hs, rfl⟩, hs0⟩ _ ⟨⟨t, ht, rfl⟩, ht0⟩
      simp only [line, e0, e1, mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, Prod.snd_sub,
        smul_eq_mul] at hs0 ht0
      have hst : (2 * s - 2 * t) * ((inv (γ σb)).2 - (inv (γ σa)).2) = 0 := by linarith
      rcases mul_eq_zero.1 hst with h | h
      · rw [show s = t by linarith]
      · rw [sub_eq_zero.1 h] at hs0
        have : (inv (γ σa)).2 = 0 := by linarith
        rw [this, abs_zero] at hya
        exact absurd hya hηpos.ne
    have hsub : Q ∩ range k' ⊆ T ∪ Z := by
      rw [hk'r]
      rintro _ ⟨hzQ, t, ht, rfl⟩
      simp only [L] at hzQ ⊢
      split_ifs at hzQ ⊢ with h
      · have hb' : line 1 t ∈ box := by
          simp only [line, e0, e1]
          exact ((convex_Icc _ _).prod (convex_Icc _ _)).add_smul_sub_mem hpa hpb
            ⟨by linarith [ht.1], by linarith⟩
        exact .inr ⟨_, ⟨⟨t, ⟨ht.1, h⟩, rfl⟩,
          hΘQ _ ((abs_le.2 hb'.2).trans hη1.le) hzQ⟩, rfl⟩
      · refine .inl ⟨_, ⟨?_, hzQ⟩, rfl⟩
        simp only [arc, e0, e1]
        constructor <;> nlinarith [not_le.1 h, ht.2]
    have hTfin : T.Finite := hfin.subset (image_subset_iff.2 fun s hs => ⟨hs.2, mem_range_self s⟩)
    refine ⟨(hTfin.union hZ.finite).subset hsub, ?_⟩
    have hends : ∀ s ∈ Icc (0 : ℝ) β, s = 0 ∨ s = β → γ s ∉ T := by
      rintro s hs hs' ⟨u, hu, he⟩
      have := hγi (hIco u (Ioo_subset_Icc_self hu.1)) (hIco s hs) he
      rcases hs' with rfl | rfl <;> linarith [hu.1.1, hu.1.2]
    have hne0 : γ 0 ≠ γ β := fun h => hβ.1.ne
      (hγi (hIco 0 (left_mem_Icc.2 hβ.1.le)) (hIco β (right_mem_Icc.2 hβ.1.le)) h)
    have hbig : insert (γ 0) (insert (γ β) T) ⊆ Q ∩ range γ := by
      refine insert_subset ⟨h0 ▸ hQ x₀, mem_range_self _⟩
        (insert_subset ⟨h1 ▸ hQ x₁, mem_range_self _⟩ ?_)
      exact image_subset_iff.2 fun s hs => ⟨hs.2, mem_range_self s⟩
    have hcard := ncard_le_ncard hbig hfin
    rw [ncard_insert_of_notMem (by simp [hne0, hends 0 (left_mem_Icc.2 hβ.1.le) (.inl rfl)])
      (hTfin.insert _), ncard_insert_of_notMem (hends β (right_mem_Icc.2 hβ.1.le) (.inr rfl)) hTfin]
      at hcard
    have h2 := (ncard_le_ncard hsub (hTfin.union hZ.finite)).trans (ncard_union_le T Z)
    have h3 := (ncard_le_one hZ.finite).2 fun a ha b hb => hZ ha hb
    omega

end Manifold3.Hyperbolisation

end
