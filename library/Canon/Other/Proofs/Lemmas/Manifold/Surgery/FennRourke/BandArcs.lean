import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandLinking

/-!
# The arcs of a band sum in its band

A band sum that misses the middle line of its band crosses each half of the band in one arc, which
joins the ends of the two sides lying in that half. Outside the band it runs once along each of
the two summands.

## Main results

* `Canon.IsBandSum.exists_arcs`
-/

noncomputable section

open Set Function
open scoped Topology

namespace Canon

/-- The end of the side `x = a` of a band at height `y`. -/
def bandSideEnd (a y : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[a, y, 0]

namespace IsSimpleLoop

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The range of a simple loop is closed. -/
lemma isClosed_range (hγ : IsSimpleLoop γ) : IsClosed (range γ) := by
  rw [show range γ = γ '' Icc 0 1 from (hγ.periodic.image_Icc one_pos 0).symm.trans (by norm_num)]
  exact (isCompact_Icc.image hγ.continuous).isClosed

end IsSimpleLoop

namespace IsBandSum

variable {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {γ₁ u₁ γ₂ u₂ γ u : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A loop that meets the cube in a side leaves the square at the two ends of the side. -/
lemma exists_outer_ends (hφ : IsBandChart φ) {δ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hδ : IsSimpleLoop δ) {a : ℝ} (ha : |a| ≤ 1) (hpre : φ ⁻¹' range δ ∩ bandCube = bandSide a) :
    IsConnected (range δ \ φ '' bandSquare) ∧
      ∀ x ∈ φ '' bandSquare, x ∈ closure (range δ \ φ '' bandSquare) →
        x = φ (bandSideEnd a 2) ∨ x = φ (bandSideEnd a (-2)) := by
  obtain ⟨hc, ho⟩ := isConnected_inter_square hφ hδ hpre
  obtain ⟨b, c, -, -, -, hO, -⟩ := exists_outer_arc hδ hφ.isClosed_image hc ho
  refine ⟨hO, ?_⟩
  rintro _ ⟨q, hq, rfl⟩ hx
  have hr : φ q ∈ range δ := hδ.isClosed_range.closure_subset (closure_mono sdiff_subset hx)
  have hside : q ∈ bandSide a := hpre ▸ ⟨hr, hq.1⟩
  suffices h : q 1 = 2 ∨ q 1 = -2 by
    refine h.imp (fun h => ?_) fun h => ?_ <;>
    · congr 1
      ext i
      fin_cases i <;> simp [bandSideEnd, h, hside.1, hside.2.2]
  by_contra hn
  push Not at hn
  -- near an inner point of the side the loop stays in the side
  set U : Set (EuclideanSpace ℝ (Fin 3)) := {q | ∀ i, |q i| < 2}
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (PiLp.continuous_apply 2 _ i).abs continuous_const
  have hqU : q ∈ U := fun i => by
    fin_cases i
    · exact lt_of_le_of_lt (hside.1 ▸ ha) (by norm_num)
    · exact lt_of_le_of_ne hside.2.1 fun e => by
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).1 e with e | e
        · exact hn.1 e
        · exact hn.2 e
    · simp [hside.2.2]
  have hnhds : φ '' U ∈ 𝓝 (φ q) := by
    obtain ⟨A, hA, -⟩ := hφ.exists_strictFDeriv q
    rw [← hA.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map (hU.mem_nhds hqU)
  obtain ⟨_, ⟨p, hp, rfl⟩, hpr, hpQ⟩ := mem_closure_iff_nhds.1 hx _ hnhds
  have hpc : p ∈ bandCube := fun i => (hp i).le
  have hps : p ∈ bandSide a := hpre ▸ ⟨hpr, hpc⟩
  exact hpQ ⟨p, ⟨hpc, hps.2.2⟩, rfl⟩

/-- A band sum missing the middle line of the band has parameters `x < y < z < w < x + 1` such
that it runs along the first summand between `x` and `y`, along the second between `z` and `w`,
and between `y` and `z` and between `w` and `x + 1` inside the two halves of the band, from an end
of one side to the end of the other in the same half. -/
theorem exists_arcs (H : IsBandSum φ γ₁ u₁ γ₂ u₂ γ u)
    (hy : ∀ q ∈ bandCube, φ q ∈ range γ → q 1 ≠ 0) :
    ∃ x y z w : ℝ, ∃ σ : ℝ, x < y ∧ y < z ∧ z < w ∧ w < x + 1 ∧ (σ = 1 ∨ σ = -1) ∧
      γ '' Ioo x y = range γ₁ \ φ '' bandSquare ∧ γ '' Ioo z w = range γ₂ \ φ '' bandSquare ∧
      γ y = φ (bandSideEnd (-1) (2 * σ)) ∧ γ z = φ (bandSideEnd 1 (2 * σ)) ∧
      γ w = φ (bandSideEnd 1 (-2 * σ)) ∧ γ x = φ (bandSideEnd (-1) (-2 * σ)) ∧
      (∀ t ∈ Icc y z, ∃ q ∈ bandSquare, φ q = γ t ∧ 0 < σ * q 1) ∧
      ∀ t ∈ Icc w (x + 1), ∃ q ∈ bandSquare, φ q = γ t ∧ σ * q 1 < 0 := by
  have hγ := H.loop.simple
  have hQ := H.chart.isClosed_image
  set Q := φ '' bandSquare with hQd
  obtain ⟨hO₁, he₁⟩ := exists_outer_ends H.chart H.loop₁.simple (a := -1) (by norm_num) H.side₁
  obtain ⟨hO₂, he₂⟩ := exists_outer_ends H.chart H.loop₂.simple (a := 1) (by norm_num) H.side₂
  have hout : range γ \ Q = (range γ₁ ∪ range γ₂) \ Q := by
    have hsub : Q ⊆ φ '' bandCube := image_mono inter_subset_left
    refine Subset.antisymm (fun x ⟨hx, hn⟩ => ⟨?_, hn⟩) fun x ⟨hx, hn⟩ => ⟨?_, hn⟩
    · exact (H.outside ▸ ⟨hx, fun hc => hn (H.mem_square_of_mem (.inl hx) hc)⟩ :
        x ∈ (range γ₁ ∪ range γ₂) \ φ '' bandCube).1
    · exact (H.outside.symm ▸ ⟨hx, fun hc => hn (H.mem_square_of_mem (.inr hx) hc)⟩ :
        x ∈ range γ \ φ '' bandCube).1
  have key : ∀ {f f' : ℝ → EuclideanSpace ℝ (Fin 3)}, IsSimpleLoop f → IsSimpleLoop f' →
      Disjoint (range f) (range f') → range γ \ Q = (range f ∪ range f') \ Q →
      IsConnected (range f \ Q) → ∀ v, γ v ∉ range f \ Q →
      ∃ p q, v ≤ p ∧ p < q ∧ q ≤ v + 1 ∧ γ '' Ioo p q = range f \ Q ∧
        (γ p ∈ Q ∧ γ p ∈ closure (range f \ Q)) ∧ (γ q ∈ Q ∧ γ q ∈ closure (range f \ Q)) ∧
        Ioo v (v + 1) ∩ γ ⁻¹' (range f \ Q) = Ioo p q := by
    intro f f' hf hf' hd hout hcf v hv
    have hO : range f \ Q = range γ ∩ (Qᶜ ∩ (range f')ᶜ) := by
      ext x
      refine ⟨fun hx => ⟨(hout ▸ ⟨.inl hx.1, hx.2⟩ : x ∈ range γ \ Q).1, hx.2,
        fun hx' => disjoint_left.1 hd hx.1 hx'⟩, fun ⟨hx, hxQ, hx'⟩ => ?_⟩
      exact ⟨((hout ▸ ⟨hx, hxQ⟩ : x ∈ (range f ∪ range f') \ Q).1).resolve_right hx', hxQ⟩
    obtain ⟨p, q, hp, hpq, hq, him, hpO, hqO, hJ⟩ :=
      hγ.exists_arc (hQ.isOpen_compl.inter hf'.isClosed_range.isOpen_compl) hO hcf hv
    have hcl : ∀ r ∈ Icc p q, γ r ∈ closure (range f \ Q) := fun r hr => him ▸
      image_closure_subset_closure_image hγ.continuous ⟨r, by rwa [closure_Ioo hpq.ne], rfl⟩
    have hQend : ∀ r ∈ Icc p q, γ r ∉ range f \ Q → γ r ∈ Q := fun r hr hn => by_contra fun h =>
      hn ⟨hf.isClosed_range.closure_subset (closure_mono sdiff_subset (hcl r hr)), h⟩
    exact ⟨p, q, hp, hpq, hq, him, ⟨hQend p (left_mem_Icc.2 hpq.le) hpO,
      hcl p (left_mem_Icc.2 hpq.le)⟩, ⟨hQend q (right_mem_Icc.2 hpq.le) hqO,
      hcl q (right_mem_Icc.2 hpq.le)⟩, hJ⟩
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ : ∃ p ∈ range γ, p ∉ range γ₁ \ Q := by
    obtain ⟨p, hp⟩ := hO₂.nonempty
    exact ⟨p, (hout ▸ ⟨.inr hp.1, hp.2⟩ : p ∈ range γ \ Q).1,
      fun h => disjoint_left.1 H.disjoint h.1 hp.1⟩
  obtain ⟨x, y, -, hxy, -, himX, ⟨hxQ, hxc⟩, ⟨hyQ, hyc⟩, -⟩ :=
    key H.loop₁.simple H.loop₂.simple H.disjoint hout hO₁ v hv
  obtain ⟨z, w, hxz, hzw, hwx, himZ, ⟨hzQ, hzc⟩, ⟨hwQ, hwc⟩, hJ⟩ :=
    key H.loop₂.simple H.loop₁.simple H.disjoint.symm (by rw [hout, union_comm]) hO₂ x
      fun h => h.2 hxQ
  have hends₁ := fun p hp hc => he₁ p hp hc
  have hends₂ := fun p hp hc => he₂ p hp hc
  have hne : ∀ {p q : EuclideanSpace ℝ (Fin 3)}, p ∈ closure (range γ₁ \ Q) →
      q ∈ closure (range γ₂ \ Q) → p ≠ q := fun hp hq e => disjoint_left.1 H.disjoint
    (H.loop₁.simple.isClosed_range.closure_subset (closure_mono sdiff_subset hp))
    (H.loop₂.simple.isClosed_range.closure_subset (closure_mono sdiff_subset (e ▸ hq)))
  have hyx : y < x + 1 := by
    by_contra hle
    push Not at hle
    -- the whole loop would be one summand
    obtain ⟨p, hp⟩ := hO₂.nonempty
    obtain ⟨t, ht, rfl⟩ := hγ.exists_mem_Ico x (hout ▸ ⟨.inr hp.1, hp.2⟩ : p ∈ range γ \ Q).1
    rcases ht.1.eq_or_lt with rfl | h
    · exact hp.2 hxQ
    · exact disjoint_left.1 H.disjoint
        (himX ▸ mem_image_of_mem γ ⟨h, ht.2.trans_le hle⟩ : γ t ∈ range γ₁ \ Q).1 hp.1
  have hyz : y < z := by
    refine lt_of_le_of_ne (le_of_not_gt fun hlt => ?_) fun e => hne hyc hzc (by rw [e])
    obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hlt hzw)
    exact disjoint_left.1 H.disjoint
      (himX ▸ mem_image_of_mem γ ⟨hxz.trans_lt ht, (lt_min_iff.1 ht').1⟩ :
        γ t ∈ range γ₁ \ Q).1
      (himZ ▸ mem_image_of_mem γ ⟨ht, (lt_min_iff.1 ht').2⟩ : γ t ∈ range γ₂ \ Q).1
  have hwx' : w < x + 1 := lt_of_le_of_ne hwx fun e => hne hxc hwc (by rw [e, hγ.periodic x])
  -- the gaps lie in the square
  have hgap : ∀ t ∈ Icc x (x + 1), t ∉ Ioo x y → t ∉ Ioo z w → γ t ∈ Q := by
    intro t ht hn₁ hn₂
    rcases eq_or_lt_of_le ht.1 with rfl | h1
    · exact hxQ
    rcases eq_or_lt_of_le ht.2 with rfl | h2
    · rwa [hγ.periodic x]
    by_contra hn
    rcases (hout ▸ ⟨mem_range_self t, hn⟩ : γ t ∈ (range γ₁ ∪ range γ₂) \ Q).1 with h | h
    · obtain ⟨r, hr, e⟩ := (himX.symm ▸ ⟨h, hn⟩ : γ t ∈ γ '' Ioo x y)
      exact hn₁ (hγ.injOn_Ioo x ⟨hr.1, hr.2.trans hyx⟩ ⟨h1, h2⟩ e ▸ hr)
    · exact hn₂ (hJ ▸ ⟨⟨h1, h2⟩, h, hn⟩)
  set g : ℝ → ℝ := fun t => Function.invFun φ (γ t) 1 with hg
  have hinv : ∀ {t}, γ t ∈ Q → Function.invFun φ (γ t) ∈ bandSquare ∧
      φ (Function.invFun φ (γ t)) = γ t ∧ g t ≠ 0 := fun {t} ⟨q, hq, e⟩ => by
    simp only [hg, ← e, Function.leftInverse_invFun H.chart.injective q]
    exact ⟨hq, trivial, hy q hq.1 ⟨t, e.symm⟩⟩
  have hgc : ∀ {t}, γ t ∈ Q → ContinuousAt g t := fun {t} ht => by
    have h := H.chart.continuous_invFun (Function.invFun φ (γ t))
    rw [(hinv ht).2.1] at h
    exact ((PiLp.continuous_apply 2 _ (1 : Fin 3)).continuousAt.comp h).comp
      hγ.continuous.continuousAt
  have hsign : ∀ {a b : ℝ}, a ≤ b → (∀ t ∈ Icc a b, γ t ∈ Q) → ∀ t ∈ Icc a b,
      0 < g a * g t := fun {a b} hab hin t ht => by
    by_contra hn
    have h0 : (0 : ℝ) ∈ g '' Icc a t := by
      have hcont : ContinuousOn g (Icc a t) := fun r hr =>
        (hgc (hin r ⟨hr.1, hr.2.trans ht.2⟩)).continuousWithinAt
      rcases le_total (g a) 0 with h | h
      · refine intermediate_value_Icc ht.1 hcont ⟨h, ?_⟩
        by_contra h'
        exact hn (mul_pos_of_neg_of_neg (h.lt_of_ne (hinv (hin a ⟨le_rfl, hab⟩)).2.2)
          (lt_of_not_ge h'))
      · refine intermediate_value_Icc' ht.1 hcont ⟨?_, h⟩
        by_contra h'
        exact hn (mul_pos (h.lt_of_ne (hinv (hin a ⟨le_rfl, hab⟩)).2.2.symm) (lt_of_not_ge h'))
    obtain ⟨r, hr, e⟩ := h0
    exact (hinv (hin r ⟨hr.1, hr.2.trans ht.2⟩)).2.2 e
  have hA : ∀ t ∈ Icc y z, γ t ∈ Q := fun t ht => hgap t
    ⟨hxy.le.trans ht.1, ht.2.trans (hzw.le.trans hwx)⟩ (fun h => not_lt.2 ht.1 h.2)
    fun h => not_lt.2 ht.2 h.1
  have hB : ∀ t ∈ Icc w (x + 1), γ t ∈ Q := fun t ht => hgap t
    ⟨(hxy.trans (hyz.trans hzw)).le.trans ht.1, ht.2⟩
    (fun h => by linarith [h.2, ht.1]) fun h => not_lt.2 ht.1 h.2
  have hgend : ∀ {t : ℝ} {a r : ℝ}, γ t = φ (bandSideEnd a r) → g t = r := fun {t a r} e => by
    simp [hg, e, Function.leftInverse_invFun H.chart.injective _, bandSideEnd]
  have hx1 : γ (x + 1) = γ x := hγ.periodic x
  -- the height of an end tells which one it is
  have hend : ∀ {a t : ℝ}, γ t ∈ Q → γ t = φ (bandSideEnd a 2) ∨ γ t = φ (bandSideEnd a (-2)) →
      γ t = φ (bandSideEnd a (g t)) ∧ (g t = 2 ∨ g t = -2) := fun {a t} _ h => by
    rcases h with h | h <;> rw [hgend h] <;> exact ⟨h, by norm_num⟩
  obtain ⟨ey, vy⟩ := hend hyQ (hends₁ _ hyQ hyc)
  obtain ⟨ez, vz⟩ := hend hzQ (hends₂ _ hzQ hzc)
  obtain ⟨ew, vw⟩ := hend hwQ (hends₂ _ hwQ hwc)
  obtain ⟨ex, vx⟩ := hend hxQ (hends₁ _ hxQ hxc)
  have s1 := hsign hyz.le hA z (right_mem_Icc.2 hyz.le)
  have s2 := hsign hwx'.le hB (x + 1) (right_mem_Icc.2 hwx'.le)
  rw [show g (x + 1) = g x by simp only [hg, hx1]] at s2
  have hdiff : γ y ≠ γ x := fun e => by
    obtain ⟨k, hk⟩ := hγ.eq_imp x y e.symm
    have h1 : (0 : ℝ) < k := by linarith
    have h2 : (k : ℝ) < 1 := by linarith
    have := Int.cast_pos.1 h1
    have : k < 1 := by exact_mod_cast h2
    omega
  have hopp : g x = -g y := by
    rcases vx with a | a <;> rcases vy with b | b <;>
      first
        | exact absurd (ey.trans (by rw [b, ← a, ← ex])) hdiff
        | linarith
  have hzy : g z = g y := by rcases vz with a | a <;> rcases vy with b | b <;> nlinarith
  have hwxe : g w = g x := by rcases vw with a | a <;> rcases vx with b | b <;> nlinarith
  refine ⟨x, y, z, w, g y / 2, hxy, hyz, hzw, hwx', by rcases vy with b | b <;> simp [b],
    himX, himZ, ?_, ?_, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rwa [show 2 * (g y / 2) = g y by ring]
  · rwa [show 2 * (g y / 2) = g z by rw [hzy]; ring]
  · rwa [show -2 * (g y / 2) = g w by rw [hwxe, hopp]; ring]
  · rwa [show -2 * (g y / 2) = g x by rw [hopp]; ring]
  · obtain ⟨hs, e, -⟩ := hinv (hA t ht)
    refine ⟨_, hs, e, ?_⟩
    have := hsign hyz.le hA t ht
    change 0 < g y / 2 * g t
    nlinarith
  · obtain ⟨hs, e, -⟩ := hinv (hB t ht)
    refine ⟨_, hs, e, ?_⟩
    have h1 := hsign hwx'.le hB t ht
    change g y / 2 * g t < 0
    rw [hwxe, hopp] at h1
    nlinarith

end IsBandSum

end Canon
