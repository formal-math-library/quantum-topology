import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerBox
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerRegions
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.SegmentChart
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected

/-!
# A chart between two beta edges of a region

Two edges of different beta circles on the boundary of a region, each with the side on which the
region lies, give a chart onto the plane without alpha curves and base points in which the beta
curves are `y = 0` and `y = 1`, with the strip between them in the region.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.exists_betaChart`.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.Floer.Heegaard.CurveSystem.CurveFrame

open Nice
open Examples (E2)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} (F : H.CurveFrame o)

/-- A chart between edges of two beta circles across a region, which approaches both from the
sides of the region, at points joined to the given ones without crossings. -/
theorem exists_betaChart {i j : Fin m} (hij : i ≠ j) {u u' : ℝ} {v v' : Bool} {R : H.Region}
    (hu : u ∉ F.times false i) (hu' : u' ∉ F.times false j) (hv : F.SideMem false i u v R)
    (hv' : F.SideMem false j u' v' R) (hw : ∀ l, H.base l ∈ H.complement) :
    ∃ (c : OpenPartialHomeomorph S E2) (u₁ u₂ : ℝ), IsPositiveChart o c ∧ c.target = univ ∧
      (∀ z ∈ c.source, z ∉ H.alphaUnion ∧ z ∉ range H.base ∧
        (z ∈ H.beta i ↔ c z 1 = 0) ∧ (z ∈ H.beta j ↔ c z 1 = 1) ∧
        (z ∈ H.betaUnion ↔ c z 1 = 0 ∨ c z 1 = 1)) ∧
      (∀ v : E2, v 1 ∈ Ioo 0 1 → c.symm v ∈ H.regionSet R) ∧
      (∀ x ∈ uIcc u u₁, x ∉ F.times false i) ∧ (∀ x ∈ uIcc u' u₂, x ∉ F.times false j) ∧
      c.symm !₂[0, 0] = F.core false i u₁ ∧ c.symm !₂[0, 1] = F.core false j u₂ ∧
      (∀ᶠ w in 𝓝[>] 0, F.band false i (u₁, sgn v * w) ∈ c.source ∧
        0 < c (F.band false i (u₁, sgn v * w)) 1) ∧
      ∀ᶠ w in 𝓝[>] 0, F.band false j (u₂, sgn v' * w) ∈ c.source ∧
        c (F.band false j (u₂, sgn v' * w)) 1 < 1 := by
  have hlc := ChartedSpace.locallyConnectedSpace E2 S
  obtain ⟨z₀, hz₀⟩ : (H.regionSet R).Nonempty := hv.exists.imp' _ fun _ h => h
  have hco : IsOpen H.complement :=
    ((F.isClosed_circleUnion true).union (F.isClosed_circleUnion false)).isOpen_compl
  have hRo : IsOpen (H.regionSet R) := by
    rw [regionSet_eq_connectedComponentIn hz₀]; exact hco.connectedComponentIn
  have hRc : IsPreconnected (H.regionSet R) := by
    rw [regionSet_eq_connectedComponentIn hz₀]; exact isPreconnected_connectedComponentIn
  set P := range H.base
  have hP : IsClosed P := (finite_range H.base).isClosed
  have hR'c : IsPreconnected (H.regionSet R \ P) :=
    isPreconnected_diff_finite (E := E2) (by rw [← Module.finrank_eq_rank]; simp) hRo hRc
      (finite_range H.base)
  set others : Set S := ⋃ l : {l // l ≠ i ∧ l ≠ j}, H.beta l
  set Z : Set S := H.alphaUnion ∪ P ∪ others
  have hbeta : ∀ l, IsClosed (H.beta l) := fun l => (F.isCompact_circle false l).isClosed
  have huniv : ∀ z, z ∈ H.betaUnion ↔ z ∈ H.beta i ∨ z ∈ H.beta j ∨ z ∈ others := fun z => by
    constructor
    · intro h
      obtain ⟨l, hl⟩ := mem_iUnion.1 h
      by_cases e : l = i
      · exact Or.inl (e ▸ hl)
      by_cases e' : l = j
      · exact Or.inr (Or.inl (e' ▸ hl))
      · exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨l, e, e'⟩, hl⟩))
    · rintro (h | h | h)
      · exact mem_iUnion.2 ⟨i, h⟩
      · exact mem_iUnion.2 ⟨j, h⟩
      · obtain ⟨l, hl⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨l.1, hl⟩
  have hcurves : (H.beta j ∪ H.beta i ∪ Z)ᶜ ⊆ H.complement := fun z hz h => by
    rcases h with h | h
    · exact hz (Or.inr (Or.inl (Or.inl h)))
    · rcases (huniv z).1 h with h | h | h
      exacts [hz (Or.inl (Or.inr h)), hz (Or.inl (Or.inl h)), hz (Or.inr (Or.inr h))]
  -- boxes free of the other circle and of the points to avoid
  have hbn : ∀ (l : Fin m) (x : ℝ), F.core false l x ∉ P := fun l x ⟨r, hr⟩ =>
    ((mem_complement_iff false).1 (hr ▸ hw r)).1 (F.core_mem_circleUnion false l x)
  have hbox : ∀ (l : Fin m) (x : ℝ) (s : Bool), x ∉ F.times false l → F.SideMem false l x s R →
      ∀ (U : Set S), IsOpen U → F.core false l x ∈ U →
      ∃ (ε : ℝ) (c : OpenPartialHomeomorph S E2), 0 < ε ∧ IsPositiveChart o c ∧
        c.target = {w | |w 0| < ε ∧ |w 1| < ε} ∧ c.source ⊆ U ∧
        (∀ z ∈ c.source, (z ∈ H.beta l ↔ c z 1 = 0) ∧ z ∉ H.alphaUnion ∧ z ∉ P ∧
          ∀ l', l' ≠ l → z ∉ H.beta l') ∧
        (∀ w ∈ c.target, c.symm w = F.band false l (x + sgn s * w 0, sgn s * w 1)) ∧
        ∀ z ∈ c.source, 0 < c z 1 → z ∈ H.regionSet R \ P := by
    intro l x s hx hs U hU hxU
    set O : Set S := (⋃ l' : {l' // l' ≠ l}, H.beta l')ᶜ
    have hO : IsOpen O := (isClosed_iUnion_of_finite fun l' : {l' // l' ≠ l} =>
      hbeta l').isOpen_compl
    have hxO : F.core false l x ∈ O := fun h => by
      obtain ⟨l', hl'⟩ := mem_iUnion.1 h
      exact Set.disjoint_left.1 (F.disjoint false l'.2) hl' (F.core_mem_circle false l x)
    obtain ⟨ε, c, hε, -, hcp, hct, hcU, hcc, hcs, hcR⟩ := F.exists_boxChart hx hs
      (hU.inter (hO.inter hP.isOpen_compl)) ⟨hxU, hxO, hbn l x⟩ one_pos
    refine ⟨ε, c, hε, hcp, hct, fun z hz => (hcU hz).1, fun z hz => ⟨?_, (hcc z hz).2,
      (hcU hz).2.2, fun l' hl' h => (hcU hz).2.1 (mem_iUnion.2 ⟨⟨l', hl'⟩, h⟩)⟩, hcs,
      fun z hz h => ⟨hcR z hz h, (hcU hz).2.2⟩⟩
    rw [← (hcc z hz).1]
    refine ⟨fun h => mem_iUnion.2 ⟨l, h⟩, fun h => ?_⟩
    obtain ⟨l', hl'⟩ := mem_iUnion.1 h
    by_contra hne
    exact (hcU hz).2.1 (mem_iUnion.2 ⟨⟨l', fun e => hne (e ▸ hl')⟩, hl'⟩)
  obtain ⟨ε', cq, hε', hcqp, hcqt, -, hcqc, hcqs, hcqR⟩ :=
    hbox j u' v' hu' hv' univ isOpen_univ trivial
  set Klow : Set E2 := {w | |w 0| ≤ ε' / 2 ∧ -(ε' / 2) ≤ w 1 ∧ w 1 ≤ 0}
  have hKt : Klow ⊆ cq.target := fun w ⟨h0, h1, h2⟩ => by
    rw [hcqt]; exact ⟨by linarith, by rw [abs_lt]; constructor <;> linarith⟩
  have hbd : Bornology.IsBounded Klow :=
    (isBounded_closedBall (x := (0 : E2)) (r := ε')).subset fun w hw => by
      obtain ⟨h0, h1, h2⟩ := hw
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.sqrt_le_left hε'.le, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos h2]
      nlinarith [abs_nonneg (w 0)]
  have hKc : IsClosed (cq.symm '' Klow) :=
    (IsCompact.image_of_continuousOn (isCompact_of_isClosed_isBounded
      ((isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
        ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)).inter
          (isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const))) hbd)
      (cq.continuousOn_symm.mono hKt)).isClosed
  have hcoreK : F.core false i u ∈ (cq.symm '' Klow)ᶜ := fun ⟨w, hw, e⟩ =>
    (hcqc _ (e ▸ cq.map_target (hKt hw))).2.2.2 i hij (F.core_mem_circle false i u)
  obtain ⟨ε, cp, hε, hcpp, hcpt, hcpK, hcpc, hcps, hcpR⟩ :=
    hbox i u v hu hv _ hKc.isOpen_compl hcoreK
  have hZ : ∀ {z}, z ∉ H.alphaUnion → z ∉ P → (∀ l, l ≠ i → l ≠ j → z ∉ H.beta l) → z ∉ Z := by
    rintro z h1 h2 h3 ((h | h) | h)
    · exact h1 h
    · exact h2 h
    · obtain ⟨l, hl⟩ := mem_iUnion.1 h
      exact h3 l.1 l.2.1 l.2.2 hl
  obtain ⟨c, x₀, x₁, hcp, hct, hc, hstrip, hx₀, hx₁, h₀, h₁, hn₀, hn₁⟩ :=
    exists_segmentChart (A := H.beta j) (B := H.beta i) (Z := Z) (R := H.regionSet R \ P)
      (hbeta j) (hRo.sdiff hP) hR'c
      (fun z hz h => by
        obtain ⟨ha, hb⟩ := (mem_complement_iff true).1 (regionSet_subset_complement R hz.1)
        rcases h with (h | h) | (h | h) | h
        · exact hb (mem_iUnion.2 ⟨j, h⟩)
        · exact hb (mem_iUnion.2 ⟨i, h⟩)
        · exact ha h
        · exact hz.2 h
        · exact hb ((huniv z).2 (Or.inr (Or.inr h))))
      (fun T hT hsub ⟨z, hzT, hzR⟩ y hy =>
        ⟨subset_regionSet_of_isPreconnected hT (hsub.trans hcurves) hzT hzR.1 hy,
          fun h => hsub hy (Or.inr (Or.inl (Or.inr h)))⟩)
      hε' hcqp hcqt
      (fun z hz => ⟨(hcqc z hz).1, (hcqc z hz).2.2.2 i hij,
        hZ (hcqc z hz).2.1 (hcqc z hz).2.2.1 fun l _ hl => (hcqc z hz).2.2.2 l hl⟩) hcqR
      hε hcpp hcpt
      (fun z hz => ⟨(hcpc z hz).1, (hcpc z hz).2.2.2 j hij.symm,
        hZ (hcpc z hz).2.1 (hcpc z hz).2.2.1 fun l hl _ => (hcpc z hz).2.2.2 l hl⟩) hcpR
      fun z hz => hcpK hz
  have hfree : ∀ {l : Fin m} {x : ℝ} {s : Bool} {e : ℝ} {d : OpenPartialHomeomorph S E2},
      d.target = {w | |w 0| < e ∧ |w 1| < e} → 0 < e →
      (∀ z ∈ d.source, z ∉ H.alphaUnion) →
      (∀ w ∈ d.target, d.symm w = F.band false l (x + sgn s * w 0, sgn s * w 1)) →
      ∀ y₁, |y₁| < e → ∀ y ∈ uIcc x (x + sgn s * y₁), y ∉ F.times false l := by
    intro l x s e d ht he hav hs y₁ hy₁ y hy hyt
    have hb : |sgn s * (y - x)| < e := by
      refine lt_of_le_of_lt ?_ hy₁
      rw [abs_mul, show |sgn s| = 1 by cases s <;> simp, one_mul]
      refine (abs_sub_left_of_mem_uIcc hy).trans ?_
      rw [add_sub_cancel_left, abs_mul, show |sgn s| = 1 by cases s <;> simp, one_mul]
    have hm : (!₂[sgn s * (y - x), 0] : E2) ∈ d.target := by
      rw [ht]; exact ⟨by simpa using hb, by simpa using he⟩
    have := hav _ (d.map_target hm)
    rw [hs _ hm] at this
    simp [← mul_assoc, sgn_mul_self] at this
    exact this ((mem_crossings_iff false).1 hyt).2
  have hcps' : ∀ {w : ℝ}, |w| < ε →
      cp.symm !₂[x₀, w] = F.band false i (u + sgn v * x₀, sgn v * w) := fun hw => by
    rw [hcps _ (by rw [hcpt]; exact ⟨by simpa using hx₀, by simpa using hw⟩)]
    simp
  have hcqs' : ∀ {w : ℝ}, |w| < ε' →
      cq.symm !₂[x₁, w] = F.band false j (u' + sgn v' * x₁, sgn v' * w) := fun hw => by
    rw [hcqs _ (by rw [hcqt]; exact ⟨by simpa using hx₁, by simpa using hw⟩)]
    simp
  refine ⟨c, u + sgn v * x₀, u' + sgn v' * x₁, hcp, hct, fun z hz => ?_,
    fun w hw => (hstrip w hw).1,
    hfree hcpt hε (fun z hz => (hcpc z hz).2.1) hcps x₀ hx₀,
    hfree hcqt hε' (fun z hz => (hcqc z hz).2.1) hcqs x₁ hx₁,
    h₀.trans ((hcps' (by simpa using hε)).trans (by rw [mul_zero])),
    h₁.trans ((hcqs' (by simpa using hε')).trans (by rw [mul_zero])), ?_, ?_⟩
  · obtain ⟨hzZ, hzA, hzB⟩ := hc z hz
    refine ⟨fun h => hzZ (Or.inl (Or.inl h)), fun h => hzZ (Or.inl (Or.inr h)), hzB, hzA, ?_⟩
    rw [huniv, hzA, hzB]
    exact ⟨fun h => h.elim Or.inl fun h => h.elim Or.inr fun h => absurd (Or.inr h) hzZ,
      fun h => h.elim Or.inl fun h => Or.inr (Or.inl h)⟩
  · filter_upwards [hn₀, Ioo_mem_nhdsGT hε] with w hw hw'
    rwa [← hcps' (by rw [abs_of_pos hw'.1]; exact hw'.2)]
  · filter_upwards [hn₁, Ioo_mem_nhdsGT hε'] with w hw hw'
    rwa [← hcqs' (by rw [abs_of_pos hw'.1]; exact hw'.2)]

end Canon.Floer.Heegaard.CurveSystem.CurveFrame

end
