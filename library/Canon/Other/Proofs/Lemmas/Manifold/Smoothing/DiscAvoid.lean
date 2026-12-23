import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Homotopy.Lifting

/-!
# Null loops avoid thickened discs

A disc in a space `Y` whose boundary misses disjoint thickened discs, relatively open in `Y`, can
be changed off its boundary to miss half as thick ones: the angle at which it crosses a thickened
disc lifts to the line, and where the lift is large the disc is pushed into a parallel disc.

## Main results

* `Canon.Smoothing.exists_disc_avoiding`
-/

noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace Canon.Smoothing

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A disc whose boundary misses one thickened disc is changed only into that thickened disc to
miss the half as thick one. -/
private theorem exists_disc_avoiding_one {Y : Set X} {e : ℂ × ℝ → X}
    (hec : ContinuousOn e (closedBall 0 1 ×ˢ Icc (-1) 1))
    (hei : InjOn e (closedBall 0 1 ×ˢ Icc (-1) 1))
    (heY : MapsTo e (closedBall 0 1 ×ˢ Icc (-1) 1) Y)
    (hopen : ∃ O, IsOpen O ∧ O ∩ Y = e '' (closedBall 0 1 ×ˢ Ioo (-1) 1))
    {F : ℂ → X} (hF : ContinuousOn F (closedBall 0 1)) (hFY : MapsTo F (closedBall 0 1) Y)
    (hrim : ∀ z ∈ sphere (0 : ℂ) 1, F z ∉ e '' (closedBall 0 1 ×ˢ Ioo (-1) 1)) :
    ∃ F' : ℂ → X, ContinuousOn F' (closedBall 0 1) ∧ EqOn F' F (sphere 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, F' z ∈ Y ∧
        F' z ∉ e '' (closedBall 0 1 ×ˢ Ioo (-(1 / 2)) (1 / 2)) ∧
        (F' z = F z ∨ F' z ∈ e '' (closedBall 0 1 ×ˢ Icc (-1) 1)) := by
  classical
  set A := closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1
  have hAc : IsCompact A := (isCompact_closedBall _ _).prod isCompact_Icc
  set Q := e '' (closedBall 0 1 ×ˢ Ioo (-1) 1)
  have hQA : closedBall (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ A := prod_mono_right Ioo_subset_Icc_self
  set inv : X → ℂ × ℝ := invFunOn e A
  have hinv : ∀ p ∈ A, inv (e p) = p := fun p hp => hei.leftInvOn_invFunOn hp
  have hinvA : ∀ y ∈ e '' A, inv y ∈ A := by
    rintro _ ⟨p, hp, rfl⟩
    rwa [hinv p hp]
  have hinvc : ContinuousOn inv (e '' A) := by
    have := isCompact_iff_compactSpace.1 hAc
    have hemb := (hec.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hei)).isEmbedding
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_subtype_val.comp (hemb.continuous_iff.2 ?_ :
      Continuous fun y : e '' A => (⟨inv y, hinvA y y.2⟩ : A))
    exact continuous_subtype_val.congr fun y => (invFunOn_eq y.2).symm
  -- the crossing angle
  set u : X → Circle := fun y => if y ∈ Q then Circle.exp (π * ((inv y).2 + 1)) else 1
  have hu : ∀ p ∈ A, u (e p) = Circle.exp (π * (p.2 + 1)) := fun p hp => by
    by_cases hQ : e p ∈ Q
    · exact (if_pos hQ).trans (by rw [hinv p hp])
    · refine (if_neg hQ).trans ?_
      rcases eq_or_ne p.2 1 with h | h
      · rw [h, show π * (1 + 1) = 2 * π by ring, Circle.exp_two_pi]
      · have h' : p.2 = -1 := (hp.2.1.eq_or_lt.resolve_right fun h1 =>
          hQ ⟨p, ⟨hp.1, h1, hp.2.2.lt_of_ne h⟩, rfl⟩).symm
        rw [h', neg_add_cancel, mul_zero, Circle.exp_zero]
  have huc : ContinuousOn u Y := by
    obtain ⟨O, hO, hOY⟩ := hopen
    intro y hy
    refine ContinuousWithinAt.mono ?_
      (show Y ⊆ e '' A ∪ (Y \ O) from fun z hz => by
        by_cases h : z ∈ O
        · exact .inl (image_mono hQA (hOY.subset ⟨h, hz⟩))
        · exact .inr ⟨hz, h⟩)
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases hyA : y ∈ e '' A
      · have hc : ContinuousOn (fun z => Circle.exp (π * ((inv z).2 + 1))) (e '' A) :=
          (Circle.exp.continuous.comp (by fun_prop : Continuous fun q : ℂ × ℝ => π * (q.2 + 1))
            ).comp_continuousOn hinvc
        have hcongr : ∀ z ∈ e '' A, u z = Circle.exp (π * ((inv z).2 + 1)) := by
          rintro _ ⟨p, hp, rfl⟩
          rw [hu p hp, hinv p hp]
        exact (hc y hyA).congr hcongr (hcongr y hyA)
      · exact continuousWithinAt_of_notMem_closure
          ((hAc.image_of_continuousOn hec).isClosed.closure_eq.symm ▸ hyA)
    · by_cases hyO : y ∈ O
      · refine continuousWithinAt_of_notMem_closure fun hcl => ?_
        obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hcl O hO hyO
        exact hz'.2 hz
      · have hout : ∀ z ∈ Y \ O, u z = 1 := fun z hz =>
          if_neg fun hQ => hz.2 (hOY.ge hQ).1
        exact continuousWithinAt_const.congr hout (hout y ⟨hy, hyO⟩)
  -- its lift
  set r : ℂ → ℂ := fun z => ((max 1 ‖z‖)⁻¹ : ℝ) • z
  have hr : ∀ z, r z ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv,
      Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _)),
      inv_mul_le_one₀ (one_pos.trans_le (le_max_left _ _))]
    exact le_max_right _ _
  have hrid : ∀ z ∈ closedBall (0 : ℂ) 1, r z = z := fun z hz => by
    simp [r, max_eq_left (mem_closedBall_zero_iff.1 hz)]
  have hrc : Continuous r := ((continuous_const.max continuous_norm).inv₀ fun z =>
    (one_pos.trans_le (le_max_left _ _)).ne').smul continuous_id
  let f : C(ℂ, Circle) :=
    ⟨fun z => u (F (r z)), huc.comp_continuous (hF.comp_continuous hrc hr) fun z => hFY (hr z)⟩
  have hS1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have hf1 : ∀ z ∈ sphere (0 : ℂ) 1, f z = 1 := fun z hz => by
    show u (F (r z)) = 1
    rw [hrid z (sphere_subset_closedBall hz)]
    exact if_neg (hrim z hz)
  obtain ⟨g, ⟨hg1, hg⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 1 0
      (by rw [Circle.exp_zero, hf1 1 hS1])
  have hgu : ∀ z ∈ closedBall (0 : ℂ) 1, Circle.exp (g z) = u (F z) := fun z hz => by
    have h : Circle.exp (g z) = u (F (r z)) := congrFun hg z
    rwa [hrid z hz] at h
  have hg0 : ∀ z ∈ sphere (0 : ℂ) 1, g z = 0 := fun z hz => by
    have hconn : IsPreconnected (sphere (0 : ℂ) 1) :=
      (isConnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one).isPreconnected
    have := isPreconnected_iff_preconnectedSpace.1 hconn
    have h := Circle.isCoveringMap_exp.const_of_comp (g := fun w : sphere (0 : ℂ) 1 => g w)
      (by fun_prop) (fun a a' => by
        rw [show Circle.exp (g a) = f a from congrFun hg a,
          show Circle.exp (g a') = f a' from congrFun hg a', hf1 _ a.2, hf1 _ a'.2])
      ⟨z, hz⟩ ⟨1, hS1⟩
    exact h.trans hg1
  -- on the two levels the disc is on the parallel discs
  have hlevel : ∀ (v s : ℝ), π * (s + 1) ∈ Ioo 0 (2 * π) → Circle.exp v = Circle.exp (π * (s + 1)) →
      ∀ z ∈ closedBall (0 : ℂ) 1, g z = v → F z ∈ e '' A ∧ (inv (F z)).2 = s := by
    intro v s hs hv z hz hgz
    have hne : Circle.exp (π * (s + 1)) ≠ 1 := fun h => by
      obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h
      rw [hk] at hs
      have h1 : (0 : ℝ) < k := pos_of_mul_pos_left hs.1 (by positivity)
      have h2 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith [hs.2])
        (by positivity : (0 : ℝ) ≤ 2 * π)
      have h1' : (0 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < 1 := by exact_mod_cast h2
      omega
    have hQ : F z ∈ Q := by_contra fun h => hne (by rw [← hv, ← hgz, hgu z hz]; exact if_neg h)
    obtain ⟨p, hp, hpz⟩ := hQ
    refine ⟨⟨p, hQA hp, hpz⟩, ?_⟩
    rw [← hpz, hinv p (hQA hp)]
    have h := hgu z hz
    rw [hgz, hv, ← hpz, hu p (hQA hp)] at h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
    have h1 : -1 < (k : ℝ) := by
      have := mul_pos Real.pi_pos (show (0:ℝ) < p.2 + 1 by linarith [hp.2.1])
      nlinarith [hs.2, hk, hs.1, Real.pi_pos,
        mul_lt_mul_of_pos_left (show p.2 + 1 < 2 by linarith [hp.2.2]) Real.pi_pos]
    have h2 : (k : ℝ) < 1 := by
      nlinarith [hs.2, hk, hs.1, Real.pi_pos,
        mul_pos Real.pi_pos (show (0 : ℝ) < p.2 + 1 by linarith [hp.2.1])]
    have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < 1 := by exact_mod_cast h2
    obtain rfl : k = 0 := by omega
    simp only [Int.cast_zero, zero_mul, add_zero, mul_eq_mul_left_iff, add_left_inj,
      Real.pi_ne_zero, or_false] at hk
    exact hk.symm
  have hext : ∀ (v s : ℝ), π * (s + 1) ∈ Ioo 0 (2 * π) → Circle.exp v = Circle.exp (π * (s + 1)) →
      ∃ p : C(ℂ, ℂ), (∀ z, p z ∈ closedBall (0 : ℂ) 1) ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, g z = v → e (p z, s) = F z := fun v s hs hv => by
    set Z : Set ℂ := closedBall 0 1 ∩ g ⁻¹' {v}
    have hZ : IsClosed Z := isClosed_closedBall.inter (isClosed_singleton.preimage g.continuous)
    let q : C(Z, ℂ) := ⟨fun z => (inv (F z)).1,
      continuous_fst.comp (hinvc.comp_continuous
        (hF.comp_continuous continuous_subtype_val fun z => z.2.1) fun z =>
          (hlevel v s hs hv z z.2.1 z.2.2).1)⟩
    obtain ⟨p, hp⟩ := q.exists_restrict_eq hZ
    refine ⟨⟨fun z => r (p z), hrc.comp p.continuous⟩, fun z => hr _, fun z hz hgz => ?_⟩
    obtain ⟨⟨w, hw, hwz⟩, h2⟩ := hlevel v s hs hv z hz hgz
    show e (r (p z), s) = F z
    rw [show p z = (inv (F z)).1 from DFunLike.congr_fun hp ⟨z, hz, hgz⟩]
    rw [← hwz, hinv w hw] at h2 ⊢
    rw [hrid _ hw.1, ← h2]
  obtain ⟨p₁, hp₁, hp₁F⟩ := hext (π / 2) (-(1 / 2))
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (congrArg _ (by ring))
  obtain ⟨p₂, hp₂, hp₂F⟩ := hext (-(π / 2)) (1 / 2)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    (Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩)
  set F' : ℂ → X := fun z => if π / 2 ≤ g z then e (p₁ z, -(1 / 2))
    else if g z ≤ -(π / 2) then e (p₂ z, 1 / 2) else F z
  have hA1 : ∀ z, (p₁ z, -(1 / 2 : ℝ)) ∈ A := fun z => ⟨hp₁ z, by norm_num⟩
  have hA2 : ∀ z, (p₂ z, (1 / 2 : ℝ)) ∈ A := fun z => ⟨hp₂ z, by norm_num⟩
  refine ⟨F', ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hcl := isClosed_closedBall (x := (0 : ℂ)) (ε := 1)
    set B₁ := closedBall (0 : ℂ) 1 ∩ {z | π / 2 ≤ g z}
    set B₂ := closedBall (0 : ℂ) 1 ∩ {z | g z ≤ -(π / 2)}
    set B₃ := closedBall (0 : ℂ) 1 ∩ {z | -(π / 2) ≤ g z ∧ g z ≤ π / 2}
    have c1 : ContinuousOn F' B₁ := (hec.comp (f := fun z => (p₁ z, -(1 / 2 : ℝ)))
      (by fun_prop) fun z _ => hA1 z).congr fun z hz => if_pos hz.2
    have c2 : ContinuousOn F' B₂ := (hec.comp (f := fun z => (p₂ z, (1 / 2 : ℝ)))
      (by fun_prop) fun z _ => hA2 z).congr fun z hz => by
        have h2 : g z ≤ -(π / 2) := hz.2
        exact (if_neg (not_le.2 (by linarith [Real.pi_pos]))).trans (if_pos h2)
    have c3 : ContinuousOn F' B₃ := (hF.mono inter_subset_left).congr fun z hz => by
      simp only [F']
      split_ifs with h1 h2
      · exact hp₁F z hz.1 (le_antisymm hz.2.2 h1)
      · exact hp₂F z hz.1 (le_antisymm h2 hz.2.1)
      · rfl
    have k1 : IsClosed B₁ := hcl.inter (isClosed_le continuous_const g.continuous)
    have k2 : IsClosed B₂ := hcl.inter (isClosed_le g.continuous continuous_const)
    have k3 : IsClosed B₃ := hcl.inter
      ((isClosed_le continuous_const g.continuous).inter
        (isClosed_le g.continuous continuous_const))
    refine ((c1.union_of_isClosed c2 k1 k2).union_of_isClosed c3 (k1.union k2) k3).mono
      fun z hz => ?_
    rcases le_total (π / 2) (g z) with h | h
    · exact .inl (.inl ⟨hz, h⟩)
    rcases le_total (g z) (-(π / 2)) with h' | h'
    · exact .inl (.inr ⟨hz, h'⟩)
    · exact .inr ⟨hz, h', h⟩
  · show (if _ then _ else _) = F z
    rw [hg0 z hz, if_neg (not_le.2 (half_pos Real.pi_pos)),
      if_neg (not_le.2 (neg_lt_zero.2 (half_pos Real.pi_pos)))]
  · have hout : ∀ (p : ℂ) (s : ℝ), (p, s) ∈ A → s ∉ Ioo (-(1 / 2 : ℝ)) (1 / 2) →
        e (p, s) ∉ e '' (closedBall 0 1 ×ˢ Ioo (-(1 / 2)) (1 / 2))
        := fun p s hps hs ⟨w, hw, hwe⟩ => by
      have h := hei (show w ∈ A from ⟨hw.1, by linarith [hw.2.1], by linarith [hw.2.2]⟩) hps hwe
      exact hs (by rw [h] at hw; exact hw.2)
    show (if _ then _ else _) ∈ Y ∧ (if _ then _ else _) ∉ _ ∧
      ((if _ then _ else _) = F z ∨ (if _ then _ else _) ∈ e '' A)
    split_ifs with h1 h2
    · exact ⟨heY (hA1 z), hout _ _ (hA1 z) (fun h => lt_irrefl _ h.1),
        .inr (mem_image_of_mem e (hA1 z))⟩
    · exact ⟨heY (hA2 z), hout _ _ (hA2 z) (fun h => lt_irrefl _ h.2),
        .inr (mem_image_of_mem e (hA2 z))⟩
    · refine ⟨hFY hz, fun ⟨p, hp, hpz⟩ => ?_, .inl rfl⟩
      have h := hgu z hz
      rw [← hpz, hu p ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩] at h
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
      have h3 := mul_lt_mul_of_pos_left hp.2.1 Real.pi_pos
      have h4 := mul_lt_mul_of_pos_left hp.2.2 Real.pi_pos
      have ha : (-1 : ℝ) < k := by nlinarith [not_le.1 h1, not_le.1 h2, Real.pi_pos]
      have hb : (k : ℝ) < 0 := by nlinarith [not_le.1 h1, not_le.1 h2, Real.pi_pos]
      have ha' : (-1 : ℤ) < k := by exact_mod_cast ha
      have hb' : k < 0 := by exact_mod_cast hb
      omega

/-- A disc in `Y` whose boundary misses finitely many disjoint thickened discs, relatively open
in `Y`, is changed off its boundary to miss half as thick ones. -/
theorem exists_disc_avoiding {Y : Set X} {J : Type*} [Finite J] (e : J → ℂ × ℝ → X)
    (hec : ∀ j, ContinuousOn (e j) (closedBall 0 1 ×ˢ Icc (-1) 1))
    (hei : ∀ j, InjOn (e j) (closedBall 0 1 ×ˢ Icc (-1) 1))
    (heY : ∀ j, MapsTo (e j) (closedBall 0 1 ×ˢ Icc (-1) 1) Y)
    (hopen : ∀ j, ∃ O, IsOpen O ∧ O ∩ Y = e j '' (closedBall 0 1 ×ˢ Ioo (-1) 1))
    (hdisj : Pairwise (Disjoint on fun j => e j '' (closedBall 0 1 ×ˢ Icc (-1) 1)))
    {F : ℂ → X} (hF : ContinuousOn F (closedBall 0 1)) (hFY : MapsTo F (closedBall 0 1) Y)
    (hrim : ∀ j, ∀ z ∈ sphere (0 : ℂ) 1, F z ∉ e j '' (closedBall 0 1 ×ˢ Ioo (-1) 1)) :
    ∃ F' : ℂ → X, ContinuousOn F' (closedBall 0 1) ∧ EqOn F' F (sphere 0 1) ∧
      MapsTo F' (closedBall 0 1)
        (Y \ ⋃ j, e j '' (closedBall 0 1 ×ˢ Ioo (-(1 / 2)) (1 / 2))) := by
  classical
  have := Fintype.ofFinite J
  suffices h : ∀ s : Finset J, ∃ F' : ℂ → X, ContinuousOn F' (closedBall 0 1) ∧
      EqOn F' F (sphere 0 1) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, F' z ∈ Y ∧
        ∀ j ∈ s, F' z ∉ e j '' (closedBall 0 1 ×ˢ Ioo (-(1 / 2)) (1 / 2)) by
    obtain ⟨F', h1, h2, h3⟩ := h Finset.univ
    exact ⟨F', h1, h2, fun z hz => ⟨(h3 z hz).1, fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact (h3 z hz).2 j (Finset.mem_univ j) hj⟩⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨F, hF, eqOn_refl _ _, fun z hz => ⟨hFY hz, by simp⟩⟩
  | @insert j s hj ih =>
    obtain ⟨G, hG, hGF, hGY⟩ := ih
    obtain ⟨G', hG', hG'G, hG'p⟩ := exists_disc_avoiding_one (hec j) (hei j) (heY j) (hopen j) hG
      (fun z hz => (hGY z hz).1) fun z hz => hGF hz ▸ hrim j z hz
    refine ⟨G', hG', hG'G.trans hGF, fun z hz => ⟨(hG'p z hz).1, fun i hi => ?_⟩⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact (hG'p z hz).2.1
    rcases (hG'p z hz).2.2 with h | h
    · exact h.symm ▸ (hGY z hz).2 i hi
    · exact fun h' => disjoint_left.1 (hdisj (fun e : j = i => hj (e ▸ hi))) h
        (image_mono (Set.prod_mono_right (show Ioo (-(1 / 2 : ℝ)) (1 / 2) ⊆ Icc (-1) 1 from
          fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)) h')

end Canon.Smoothing

end
