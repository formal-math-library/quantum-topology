/-
Homotopic families of arcs that end along radii of discs are isotopic.
-/
import Canon.Lemmas.MarkedSurface.Proofs.HomotopicArcs
import Canon.Lemmas.MarkedSurface.PushOffDiscs

/-!
# Arcs between discs

Around each of finitely many points of a closed surface let a disc be given.  Disjoint arcs run from
rim to rim outside of the discs and go on to the centres along radii.  Two arcs with the same radii
may be homotopic in the surface without the centres.  The homotopy is pushed off the discs.  Then
the centres, the ends of the radii and further points of the discs are marked, and no two of the
arcs and radii have the same ends.  So one isotopy carries each arc to its partner and keeps all
radii and all marked points.

## Main definition and result

* `MarkedSurface.IsRadialFamily`: such families of arcs.
* `MarkedSurface.IsRadialFamily.exists_isotopy`: the isotopy.
-/

open Set Metric Topology
open scoped unitInterval

namespace MarkedSurface

variable {K P κ : Type*} [TopologicalSpace K]

/-- The arcs `m i` run outside of the discs `D p` from the rim at the direction `u i false` of the
disc `q i false` to the rim at the direction `u i true` of the disc `q i true`, and are disjoint. -/
structure IsRadialFamily (D : P → ℂ → K) (q : κ → Bool → P) (u : κ → Bool → ℂ) (m : κ → I → K) :
    Prop where
  /-- The arcs are continuous. -/
  continuous : ∀ i, Continuous (m i)
  /-- They do not meet themselves. -/
  injective : ∀ i, Function.Injective (m i)
  /-- They start at the rim of a disc. -/
  zero : ∀ i, m i 0 = D (q i false) (u i false)
  /-- They end at the rim of a disc. -/
  one : ∀ i, m i 1 = D (q i true) (u i true)
  /-- They avoid the discs in between. -/
  notMem : ∀ i t, t ≠ 0 → t ≠ 1 → ∀ p, m i t ∉ D p '' closedBall 0 1
  /-- They are disjoint. -/
  disjoint : ∀ i j, i ≠ j → Disjoint (range (m i)) (range (m j))

namespace IsRadialFamily

variable {D : P → ℂ → K} {q : κ → Bool → P} {u : κ → Bool → ℂ} {m m' : κ → I → K} {M : Set K}

/-- The arcs and the radii. -/
private def withRadii (D : P → ℂ → K) (q : κ → Bool → P) (u : κ → Bool → ℂ) (m : κ → I → K) :
    κ ⊕ κ × Bool → I → K :=
  Sum.elim m fun x t => D (q x.1 x.2) ((t : ℝ) * u x.1 x.2)

variable (hD : ∀ p, IsOpenEmbedding (D p))
  (hdisj : Pairwise fun p p' => Disjoint (D p '' ball 0 3) (D p' '' ball 0 3))
  (hu : ∀ i b, ‖u i b‖ = 1) (hq : ∀ i b j c, q i b = q j c → u i b = u j c → i = j ∧ b = c)
  (hM0 : ∀ i b, D (q i b) 0 ∈ M) (hM1 : ∀ i b, D (q i b) (u i b) ∈ M)
  (hMD : M ⊆ ⋃ p, D p '' closedBall 0 1)
  (hMu : ∀ i b, ∀ t : ℝ, 0 < t → t < 1 → D (q i b) (t * u i b) ∉ M)

include hD hdisj hu hq in
/-- Two points on radii are equal only at a common centre or on the same radius. -/
private theorem radius_eq {i j : κ} {b c : Bool} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : D (q i b) (s * u i b) = D (q j c) (t * u j c)) :
    s = t ∧ (s ≠ 0 → i = j ∧ b = c) := by
  have hn : ∀ (i : κ) (b : Bool) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ‖(s : ℂ) * u i b‖ = s :=
    fun i b s hs => by rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.1]
  have hp : q i b = q j c := by
    by_contra hne
    refine disjoint_left.1 (hdisj hne) ⟨_, ?_, rfl⟩ ⟨_, ?_, h.symm⟩ <;>
      rw [mem_ball_zero_iff, hn] <;> first | assumption | linarith [hs.2, ht.2]
  rw [← hp] at h
  have h1 := (hD _).injective h
  have h2 : s = t := by rw [← hn i b hs, h1, hn j c ht]
  refine ⟨h2, fun h0 => hq _ _ _ _ hp ?_⟩
  rw [← h2] at h1
  exact mul_left_cancel₀ (by exact_mod_cast h0) h1

include hD hdisj hu hq hM0 hM1 hMD hMu in
/-- The arcs and the radii meet one another in marked points only. -/
private theorem isArcFamily (h : IsRadialFamily D q u m) : IsArcFamily M (withRadii D q u m) := by
  have hrad : ∀ (i : κ) (b : Bool) (t : I),
      D (q i b) ((t : ℝ) * u i b) ∈ D (q i b) '' closedBall 0 1 := fun i b t => ⟨_, by
      rw [mem_closedBall_zero_iff, norm_mul, hu, mul_one, Complex.norm_real,
        Real.norm_of_nonneg t.2.1]
      exact t.2.2, rfl⟩
  have hcross : ∀ i j b, range (m i) ∩ range (fun t : I => D (q j b) ((t : ℝ) * u j b)) ⊆ M := by
    rintro i j b _ ⟨⟨s, rfl⟩, t, ht⟩
    by_cases h0 : s = 0
    · rw [h0, h.zero]
      exact hM1 i false
    by_cases h1 : s = 1
    · rw [h1, h.one]
      exact hM1 i true
    exact absurd ((show D (q j b) ((t : ℝ) * u j b) = m i s from ht) ▸ hrad j b t)
      (h.notMem i s h0 h1 _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | ⟨i, b⟩)
    · exact h.continuous i
    · exact (hD _).continuous.comp (by fun_prop)
  · rintro (i | ⟨i, b⟩)
    · exact h.injective i
    · intro s t hst
      exact Subtype.ext (radius_eq hD hdisj hu hq s.2 t.2 hst).1
  · rintro (i | ⟨i, b⟩)
    · exact mem_of_eq_of_mem (h.zero i) (hM1 i false)
    · simpa [withRadii] using hM0 i b
  · rintro (i | ⟨i, b⟩)
    · exact mem_of_eq_of_mem (h.one i) (hM1 i true)
    · simpa [withRadii] using hM1 i b
  · rintro (i | ⟨i, b⟩) t h0 h1
    · intro hm
      obtain ⟨p, hp⟩ := mem_iUnion.1 (hMD hm)
      exact h.notMem i t h0 h1 p hp
    · exact hMu i b t (unitInterval.pos_iff_ne_zero.2 h0) (unitInterval.lt_one_iff_ne_one.2 h1)
  · rintro (i | ⟨i, b⟩) (j | ⟨j, c⟩) hij
    · intro x hx
      exact absurd hx.2 (disjoint_left.1 (h.disjoint i j fun e => hij (by rw [e])) hx.1)
    · exact hcross i j c
    · rw [inter_comm]
      exact hcross j i b
    · rintro _ ⟨⟨s, rfl⟩, t, ht⟩
      have h1 := radius_eq hD hdisj hu hq s.2 t.2 ht.symm
      by_cases h0 : (s : ℝ) = 0
      · simpa [withRadii, h0] using hM0 i b
      · obtain ⟨rfl, rfl⟩ := h1.2 h0
        exact absurd rfl hij

include hD hdisj hu hq hM0 hM1 hMD hMu in
/-- **Homotopic families of arcs with the same radii are isotopic all at once**: one isotopy of the
closed surface, which fixes the marked points, carries each arc to its partner and each radius to
itself. -/
theorem exists_isotopy [Finite κ] [Finite P] {g : ℕ} (hK : Surface.IsOfType K g 0 0)
    (hM : M.Finite) (h : IsRadialFamily D q u m) (h' : IsRadialFamily D q u m')
    {F : κ → I × I → K} (hF : ∀ i, Continuous (F i)) (hFD : ∀ i x p, F i x ≠ D p 0)
    (hF0 : ∀ i t, F i (0, t) = m i t) (hF1 : ∀ i t, F i (1, t) = m' i t)
    (hFz : ∀ i s, F i (s, 0) = m i 0) (hFo : ∀ i s, F i (s, 1) = m i 1) :
    ∃ H : I → K ≃ₜ K, Continuous (fun x : I × K => H x.1 x.2) ∧ H 0 = Homeomorph.refl K ∧
      (∀ t, ∀ x ∈ M, H t x = x) ∧ (∀ i, H 1 '' range (m i) = range (m' i)) ∧
        ∀ i b, H 1 '' range (fun t : I => D (q i b) ((t : ℝ) * u i b)) =
          range fun t : I => D (q i b) ((t : ℝ) * u i b) := by
  have := hK.t2Space
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨i₀⟩⟩
  · exact ⟨fun _ => Homeomorph.refl K, continuous_snd, rfl, fun _ _ _ => rfl, fun i => hκ.elim i,
      fun i => hκ.elim i⟩
  have hoff : ∀ {β : κ → I → K}, IsRadialFamily D q u β → ∀ i t p, β i t ∉ D p '' ball 0 1 := by
    intro β hβ i t p hp
    have hend : ∀ b, D (q i b) (u i b) ∉ D p '' ball 0 1 := by
      rintro b ⟨z, hz, e⟩
      obtain rfl : p = q i b := by
        by_contra hne
        exact disjoint_left.1 (hdisj hne) ⟨z, ball_subset_ball (by norm_num) hz, rfl⟩
          ⟨u i b, by rw [mem_ball_zero_iff, hu]; norm_num, e.symm⟩
      rw [(hD _).injective e, mem_ball_zero_iff, hu] at hz
      exact lt_irrefl _ hz
    by_cases h0 : t = 0
    · rw [h0, hβ.zero] at hp
      exact hend false hp
    by_cases h1 : t = 1
    · rw [h1, hβ.one] at hp
      exact hend true hp
    exact hβ.notMem i t h0 h1 p (image_mono ball_subset_closedBall hp)
  -- push the homotopies off the discs
  have hpush := fun i => exists_homotopy_off_discs hD hdisj (hF i) (hFD i) (by
    rintro ⟨s, t⟩ (rfl | rfl | rfl | rfl) p
    · rw [hF0]
      exact hoff h i t p
    · rw [hF1]
      exact hoff h' i t p
    · rw [hFz]
      exact hoff h i 0 p
    · rw [hFo]
      exact hoff h i 1 p)
  choose G hG hGb hGo using hpush
  let R : κ ⊕ κ × Bool → I × I → K :=
    Sum.elim G fun x y => D (q x.1 x.2) ((y.2 : ℝ) * u x.1 x.2)
  have hR0 : (fun i t => R i (0, t)) = withRadii D q u m := by
    funext i t
    rcases i with i | i
    · exact (hGb i (0, t) (Or.inl rfl)).trans (hF0 i t)
    · rfl
  have hR1 : (fun i t => R i (1, t)) = withRadii D q u m' := by
    funext i t
    rcases i with i | i
    · exact (hGb i (1, t) (Or.inr (Or.inl rfl))).trans (hF1 i t)
    · rfl
  have hA := h.isArcFamily hD hdisj hu hq hM0 hM1 hMD hMu
  have hA' := h'.isArcFamily hD hdisj hu hq hM0 hM1 hMD hMu
  have hMdisc : ∀ x, (∀ p, x ∉ D p '' closedBall 0 1) → x ∉ M := fun x hx hm => by
    obtain ⟨p, hp⟩ := mem_iUnion.1 (hMD hm)
    exact hx p hp
  have hRc : ∀ i, Continuous (R i) := by
    rintro (i | ⟨i, b⟩)
    · exact hG i
    · exact (hD _).continuous.comp (by fun_prop)
  have hRz : ∀ i s, R i (s, 0) = withRadii D q u m i 0 := by
    rintro (i | ⟨i, b⟩) s
    · exact (hGb i (s, 0) (Or.inr (Or.inr (Or.inl rfl)))).trans (hFz i s)
    · rfl
  have hRo : ∀ i s, R i (s, 1) = withRadii D q u m i 1 := by
    rintro (i | ⟨i, b⟩) s
    · exact (hGb i (s, 1) (Or.inr (Or.inr (Or.inr rfl)))).trans (hFo i s)
    · rfl
  have hRi : ∀ i s t, t ≠ 0 → t ≠ 1 → R i (s, t) ∉ M := by
    rintro (i | ⟨i, b⟩) s t h0 h1
    · refine hMdisc _ fun p => ?_
      by_cases hs0 : s = 0
      · rw [hs0, show R (Sum.inl i) (0, t) = m i t from congrFun₂ hR0 (Sum.inl i) t]
        exact h.notMem i t h0 h1 p
      by_cases hs1 : s = 1
      · rw [hs1, show R (Sum.inl i) (1, t) = m' i t from congrFun₂ hR1 (Sum.inl i) t]
        exact h'.notMem i t h0 h1 p
      exact hGo i (s, t) hs0 hs1 h0 h1 p
    · exact (hR0 ▸ hA).notMem (Sum.inr (i, b)) t h0 h1
  have hcard : 2 < M.ncard := by
    have hne := (h.injective i₀).ne zero_ne_one
    rw [h.zero, h.one] at hne
    have h0 : ∀ b, D (q i₀ false) 0 ≠ D (q i₀ b) (u i₀ b) := fun b e => by
      have := radius_eq hD hdisj hu hq (i := i₀) (b := false) (j := i₀) (c := b) (s := 0) (t := 1)
        (by simp) (by simp) (by simpa using e)
      exact zero_ne_one this.1
    exact (two_lt_ncard hM).2 ⟨_, hM0 i₀ false, _, hM1 i₀ false, _, hM1 i₀ true, h0 _, h0 _, hne⟩
  have hends : ∀ i j, withRadii D q u m i 0 ∈ range (withRadii D q u m j) →
      withRadii D q u m i 1 ∈ range (withRadii D q u m j) → i = j := by
    rintro (i | ⟨i, b⟩) (j | ⟨j, c⟩) hi0 hi1
    · by_contra hij
      exact disjoint_left.1 (h.disjoint i j fun e => hij (by rw [e])) ⟨0, rfl⟩ hi0
    · exfalso
      obtain ⟨s, hs⟩ := hi0
      obtain ⟨t, ht⟩ := hi1
      have h0 := radius_eq hD hdisj hu hq s.2 ⟨zero_le_one, le_rfl⟩
        (b := c) (c := false) (i := j) (j := i) (by
          rw [Complex.ofReal_one, one_mul, ← h.zero]
          exact hs)
      have h1 := radius_eq hD hdisj hu hq t.2 ⟨zero_le_one, le_rfl⟩
        (b := c) (c := true) (i := j) (j := i) (by
          rw [Complex.ofReal_one, one_mul, ← h.one]
          exact ht)
      have e0 := (h0.2 (by rw [h0.1]; exact one_ne_zero)).2
      have e1 := (h1.2 (by rw [h1.1]; exact one_ne_zero)).2
      exact Bool.false_ne_true (e0.symm.trans e1)
    · exfalso
      obtain ⟨s, hs⟩ := hi0
      have hs' : m j s = D (q i b) ((0 : ℝ) * u i b) := hs
      have hc : ∀ c, D (q j c) (u j c) ≠ D (q i b) ((0 : ℝ) * u i b) := fun c e =>
        one_ne_zero (radius_eq hD hdisj hu hq (s := 1) (by simp) (by simp)
          (by rwa [Complex.ofReal_one, one_mul])).1
      by_cases h0 : s = 0
      · rw [h0, h.zero] at hs'
        exact hc false hs'
      by_cases h1 : s = 1
      · rw [h1, h.one] at hs'
        exact hc true hs'
      exact h.notMem j s h0 h1 (q i b) ⟨_, by simp, hs'.symm⟩
    · obtain ⟨t, ht⟩ := hi1
      have h1 := radius_eq hD hdisj hu hq t.2 ⟨zero_le_one, le_rfl⟩ ht
      obtain ⟨rfl, rfl⟩ := h1.2 (by rw [h1.1]; exact one_ne_zero)
      rfl
  obtain ⟨H, hH, hH0, hfix, hH1⟩ := IsArcFamily.exists_isotopy_of_homotopy hK hM (F := R)
    (by omega) hRc (fun i s => hRz i s ▸ hA.zero_mem i) (fun i s => hRo i s ▸ hA.one_mem i) hRi
    (hR0 ▸ hA) (hR1 ▸ hA') (fun i j => by
      rw [hRz, hRo, show (fun t => R j (0, t)) = withRadii D q u m j from congrFun hR0 j]
      exact hends i j)
  refine ⟨H, hH, hH0, hfix, fun i => ?_, fun i b => hH1 (Sum.inr (i, b))⟩
  have := hH1 (Sum.inl i)
  rwa [show (fun t => R (Sum.inl i) (0, t)) = m i from congrFun hR0 (Sum.inl i),
    show (fun t => R (Sum.inl i) (1, t)) = m' i from congrFun hR1 (Sum.inl i)] at this

end IsRadialFamily

end MarkedSurface
