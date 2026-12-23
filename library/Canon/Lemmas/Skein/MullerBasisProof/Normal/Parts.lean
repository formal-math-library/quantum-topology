/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Corners.CornerCurve
import Canon.Lemmas.Skein.MullerBasisProof.Corners.CutChain
import Canon.Lemmas.Surface.NormalCurve.Reverse
import Canon.Lemmas.Surface.NormalCurve.StripHomotopy

/-!
# The arcs of a cut curve of the closure in the surface

A cut curve of the closure of a glued space `S` of ideal triangles is in `S` exactly on its
pieces in the triangles of `S`, and a maximal run of such pieces is an arc of `S` which meets
the boundary at its two ends alone.  If no piece returns, such an arc is not homotopic with fixed
ends to a path in one boundary side: it crosses the sides of the triangles without turning back.

## Main statements

* `Surface.ClosurePattern.exists_inl_of_mem_range_incl`: the pieces in the surface.
* `Surface.ClosurePattern.exists_arc_of_isCutStructure`: the arc of a run.
-/

universe u t

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface.ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} {P : ClosurePattern side₀}
  [Finite F] [hs₀ : Fact (SideLeTwo side₀)] {hsurj : ∀ e, ∃ f k, side₀ f k = e}
  {δ : ℝ → IdealRealization P.side} {m : ℕ} {τ : ℤ → ℝ} {f : ℤ → P.Face} {a b : ℤ → Fin 3}
  {y : ℤ → ℝ → Fin 3 → ℝ}

/-- A piece in a triangle of the surface lies in the surface. -/
theorem mem_range_incl_of_eq_inl (h : (P.triangulation hsurj).IsCutStructure δ m τ f a b y)
    {j : ℤ} {f₀ : F} (hf : f j = Sum.inl f₀) {s : ℝ} (hs : s ∈ Icc (τ j) (τ (j + 1))) :
    δ s ∈ range P.incl := by
  obtain ⟨hm, e⟩ := h.lift j s hs
  rw [hf] at e
  exact ⟨IdealRealization.mk side₀ f₀ ⟨y j s, hm⟩, e⟩

/-- A point of the curve in the surface lies on a piece in a triangle of the surface. -/
theorem exists_inl_of_mem_range_incl (h : (P.triangulation hsurj).IsCutStructure δ m τ f a b y)
    {j : ℤ} {s : ℝ} (hs : s ∈ Ico (τ j) (τ (j + 1))) (hw : δ s ∈ range P.incl) :
    ∃ (j' : ℤ) (f₀ : F), f j' = Sum.inl f₀ ∧ s ∈ Icc (τ j') (τ (j' + 1)) := by
  rcases hfj : f j with f₀ | e
  · exact ⟨j, f₀, hfj, Ico_subset_Icc_self hs⟩
  obtain ⟨hm, hz⟩ := h.lift j s (Ico_subset_Icc_self hs)
  rw [hfj] at hz
  obtain ⟨w, hw⟩ := hw
  rcases hs.1.eq_or_lt with rfl | hlt
  · -- at a cut time the triangle of the point is one of the two faces at the edge
    obtain ⟨f₁, X, rfl⟩ := exists_rep w
    rcases (mk_eq_mk_iff (P.sideLeTwo_side hs₀.out)).1
      (show IdealRealization.mk P.side (Sum.inr e) ⟨y j (τ j), hm⟩ =
        IdealRealization.mk P.side (Sum.inl f₁) X from hz.trans hw.symm) with
      ⟨e', -⟩ | ⟨k, l, hne, hkl, hk, -, -, -⟩
    · simp at e'
    · obtain rfl : a j = k := side_unique hm (h.start j) hk
      have e1 := h.side_eq (j - 1)
      have e2 := h.side_ne (j - 1)
      rw [sub_add_cancel, hfj] at e1 e2
      rcases P.sideLeTwo_side hs₀.out (Sum.inr e, a j) (Sum.inl f₁, l) (f (j - 1), b (j - 1))
        hkl (hkl.symm.trans e1.symm) with e' | e' | e'
      · simp at e'
      · refine ⟨j - 1, f₁, (Prod.mk.inj e').1.symm, ?_⟩
        rw [sub_add_cancel]
        exact ⟨(h.strictMono (sub_one_lt j)).le, le_rfl⟩
      · exact absurd e'.symm e2
  · exact absurd (hz.trans hw.symm)
      (mk_inr_ne_incl (P := P) (fun i => h.pos_of_mem_Ioo j s ⟨hlt, hs.2⟩ i) w)

/-- Between two cut times the curve is in the interior of the surface. -/
theorem notMem_boundary_of_mem_Ioo (h : (P.triangulation hsurj).IsCutStructure δ m τ f a b y)
    {j : ℤ} {f₀ : F} (hf : f j = Sum.inl f₀) {s : ℝ} (hs : s ∈ Ioo (τ j) (τ (j + 1)))
    {w : IdealRealization side₀} (hw : P.incl w = δ s) :
    w ∉ (𝓡∂ 2).boundary (IdealRealization side₀) := by
  obtain ⟨hm, e⟩ := h.lift j s (Ioo_subset_Icc_self hs)
  rw [hf] at e
  obtain rfl : w = IdealRealization.mk side₀ f₀ ⟨y j s, hm⟩ := P.incl_injective (hw.trans e.symm)
  rw [mk_mem_boundary_iff]
  rintro ⟨k, hk, -⟩
  exact (h.pos_of_mem_Ioo j s hs (k + 2)).ne' hk

/-- At a cut time the curve is on the boundary of the surface exactly if it comes from a fan. -/
theorem cut_time_mem_boundary_iff (h : (P.triangulation hsurj).IsCutStructure δ m τ f a b y)
    {j : ℤ} {f₀ : F} (hf : f j = Sum.inl f₀) {w : IdealRealization side₀}
    (hw : P.incl w = δ (τ j)) :
    w ∈ (𝓡∂ 2).boundary (IdealRealization side₀) ↔ ∀ g, f (j - 1) ≠ Sum.inl g := by
  obtain ⟨hm, e⟩ := h.lift j (τ j) ⟨le_rfl, (h.strictMono (lt_add_one j)).le⟩
  rw [hf] at e
  obtain rfl : w = IdealRealization.mk side₀ f₀ ⟨y j (τ j), hm⟩ :=
    P.incl_injective (hw.trans e.symm)
  rw [mk_mem_boundary_iff]
  have e1 := h.side_eq (j - 1)
  have e2 := h.side_ne (j - 1)
  rw [sub_add_cancel, hf] at e1 e2
  constructor
  · rintro ⟨k, hk, hb⟩ g hg
    obtain rfl : a j = k := side_unique hm (h.start j) hk
    rw [hg] at e1 e2
    obtain ⟨e3, e4⟩ := Prod.mk.inj (hb (g, b (j - 1)) (Label.old.inj e1))
    exact e2 (by rw [e3, e4])
  · intro hg
    refine ⟨a j, h.start j, ?_⟩
    rcases hfj : f (j - 1) with g | z
    · exact absurd hfj (hg g)
    · rw [hfj] at e1
      exact P.isBoundarySide_of_side_inr_eq e1

/-- **The arc of a run.**  If the piece `p` of a cut curve without returning pieces is in the
surface and the piece before it is not, the pieces `p, …, q - 1` up to the first one which is
not in the surface make an arc of the surface which meets the boundary exactly at its ends and
is homotopic with fixed ends to no path in a boundary side. -/
theorem exists_arc_of_isCutStructure (h : (P.triangulation hsurj).IsCutStructure δ m τ f a b y)
    (hab : ∀ j, b j ≠ a j) (hinj : ∀ s s', δ s = δ s' → ∃ K : ℤ, s' = s + K) {p : ℤ} {f₀ : F}
    (hp : f p = Sum.inl f₀) (hp' : ∀ g, f (p - 1) ≠ Sum.inl g) :
    ∃ (q : ℤ) (g : ℝ → IdealRealization side₀),
      p < q ∧ τ q < τ p + 1 ∧ (∀ i ∈ Ico p q, ∃ f₁, f i = Sum.inl f₁) ∧
      (∀ g₁, f q ≠ Sum.inl g₁) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, P.incl (g s) = δ (τ p + s * (τ q - τ p))) ∧
      ContinuousOn g (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        g s ∈ (𝓡∂ 2).boundary (IdealRealization side₀) ↔ s = 0 ∨ s = 1) ∧
      InjOn g (Icc 0 1) ∧
      ∀ {z₀ z₁ : IdealRealization side₀} (c ρ : Path z₀ z₁) (B : BoundarySide side₀),
        (∀ s : unitInterval, c s = g s) → c.Homotopic ρ → ¬ ∀ s, ρ s ∈ sideSet B := by
  classical
  -- the first piece which is not in the surface
  have hpm : ∀ g, f (p - 1 + m) ≠ Sum.inl g := fun g => by rw [h.f_add]; exact hp' g
  obtain ⟨q, ⟨hpq, hq⟩, hleast⟩ :=
    Int.exists_least_of_bdd (P := fun i : ℤ => p ≤ i ∧ ∀ g, f i ≠ Sum.inl g)
      ⟨p, fun i hi => hi.1⟩ ⟨p - 1 + m, by have := h.pos; omega, hpm⟩
  have hpq' : p < q := lt_of_le_of_ne hpq fun e => hq f₀ (e ▸ hp)
  have hqm : q ≤ p - 1 + m := hleast _ ⟨by have := h.pos; omega, hpm⟩
  have hrun : ∀ i ∈ Ico p q, ∃ f₁, f i = Sum.inl f₁ := fun i hi => by
    by_contra hne
    exact absurd (hleast i ⟨hi.1, fun g e => hne ⟨g, e⟩⟩) (not_le.2 hi.2)
  have htq : τ q < τ p + 1 := by
    rw [← h.t_add]
    exact h.strictMono (by omega)
  have hlt : τ p < τ q := h.strictMono hpq'
  -- the arc
  have : Nonempty (IdealRealization side₀) :=
    let ⟨w, _⟩ := mem_range.1
      (mem_range_incl_of_eq_inl h hp ⟨le_rfl, (h.strictMono (lt_add_one p)).le⟩)
    ⟨w⟩
  have hlift : ∀ j, ∀ s ∈ Icc (τ j) (τ (j + 1)), j ∈ Ico p q → δ s ∈ range P.incl :=
    fun j s hs hj =>
    mem_range_incl_of_eq_inl h (hrun j hj).choose_spec hs
  have hpiece : ∀ u ∈ Icc (τ p) (τ q), ∃ j ∈ Ico p q, u ∈ Icc (τ j) (τ (j + 1)) := by
    intro u hu
    rcases hu.2.eq_or_lt with rfl | hu2
    · exact ⟨q - 1, ⟨by omega, by omega⟩, (h.strictMono (sub_one_lt q)).le, by simp⟩
    obtain ⟨j, hj⟩ := h.exists_mem_Ico u
    have h1 := h.strictMono.lt_iff_lt.1 (hu.1.trans_lt hj.2)
    have h2 := h.strictMono.lt_iff_lt.1 (hj.1.trans_lt hu2)
    exact ⟨j, ⟨by omega, h2⟩, Ico_subset_Icc_self hj⟩
  have htime : ∀ s ∈ Icc (0 : ℝ) 1, τ p + s * (τ q - τ p) ∈ Icc (τ p) (τ q) := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  set g : ℝ → IdealRealization side₀ := fun s =>
    Function.invFun P.incl (δ (τ p + s * (τ q - τ p))) with hgdef
  have hg : ∀ s ∈ Icc (0 : ℝ) 1, P.incl (g s) = δ (τ p + s * (τ q - τ p)) := fun s hs => by
    obtain ⟨j, hj, hs'⟩ := hpiece _ (htime s hs)
    exact Function.invFun_eq (hlift j _ hs' hj)
  have hinterior : ∀ s ∈ Ioo (0 : ℝ) 1, g s ∉ (𝓡∂ 2).boundary (IdealRealization side₀) := by
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    have hu : τ p + s * (τ q - τ p) ∈ Ioo (τ p) (τ q) := ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    obtain ⟨j, hj⟩ := h.exists_mem_Ico (τ p + s * (τ q - τ p))
    have h1 := h.strictMono.lt_iff_lt.1 (hu.1.trans hj.2)
    have h2 := h.strictMono.lt_iff_lt.1 (hj.1.trans_lt hu.2)
    obtain ⟨f₁, hf₁⟩ := hrun j ⟨by omega, h2⟩
    rcases hj.1.eq_or_lt with e | e
    · rw [cut_time_mem_boundary_iff h hf₁ ((hg s hs').trans (congrArg δ e.symm))]
      have : p < j := h.strictMono.lt_iff_lt.1 (e ▸ hu.1)
      obtain ⟨f₂, hf₂⟩ := hrun (j - 1) ⟨by omega, by omega⟩
      exact fun hh => hh f₂ hf₂
    · exact notMem_boundary_of_mem_Ioo h hf₁ ⟨e, hj.2⟩ (hg s hs')
  have hg0 : g 0 ∈ (𝓡∂ 2).boundary (IdealRealization side₀) :=
    (cut_time_mem_boundary_iff h hp (by
      rw [hg 0 ⟨le_rfl, zero_le_one⟩, zero_mul, add_zero])).2 hp'
  have hg1 : g 1 ∈ (𝓡∂ 2).boundary (IdealRealization side₀) := by
    -- the end is the start of a piece in a fan
    rw [← P.incl_mem_fanFaces_iff hsurj, hg 1 ⟨zero_le_one, le_rfl⟩, one_mul, add_sub_cancel]
    obtain ⟨hm, e⟩ := h.lift q (τ q) ⟨le_rfl, (h.strictMono (lt_add_one q)).le⟩
    exact mem_iUnion₂.2 ⟨f q, fun ⟨g₁, hg₁⟩ => hq g₁ hg₁.symm, ⟨_, hm⟩, e⟩
  have hcont : ContinuousOn g (Icc 0 1) := by
    refine (P.isClosedEmbedding_incl hsurj).toIsEmbedding.toIsInducing.continuousOn_iff.2
      (ContinuousOn.congr ?_ hg)
    have hδ : ContinuousOn δ (Icc (τ p) (τ q)) := by
      have hcl : ∀ j : ℤ, ContinuousOn δ (Icc (τ j) (τ (j + 1))) := by
        intro j
        have hc : ContinuousOn (fun u => (P.triangulation hsurj).faceMap (f j)
            ⟨y j (projIcc (τ j) (τ (j + 1)) (h.strictMono (lt_add_one j)).le u),
              (h.lift j _ (projIcc _ _ _ u).2).1⟩) (Icc (τ j) (τ (j + 1))) :=
          (((P.triangulation hsurj).continuous_faceMap _).comp (Continuous.subtype_mk
            ((h.contDiffOn j).continuousOn.comp_continuous (continuous_subtype_val.comp
              continuous_projIcc) fun u => (projIcc _ _ _ u).2) _)).continuousOn
        refine hc.congr fun u hu => ?_
        obtain ⟨hm, e⟩ := h.lift j u hu
        rw [← e]
        congr 2
        rw [projIcc_of_mem _ hu]
      have hn : ∀ n : ℕ, ContinuousOn δ (Icc (τ p) (τ (p + n))) := by
        intro n
        induction n with
        | zero => simp [continuousOn_singleton]
        | succ n ih =>
          rw [← Icc_union_Icc_eq_Icc (h.strictMono.monotone (show p ≤ p + n by omega))
            (h.strictMono.monotone (show p + n ≤ p + (n + 1 : ℕ) by omega))]
          refine ih.union_of_isClosed ?_ isClosed_Icc isClosed_Icc
          rw [show p + ((n + 1 : ℕ) : ℤ) = p + n + 1 by push_cast; ring]
          exact hcl _
      obtain ⟨n, hn'⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hpq)
      rw [show q = p + n by omega]
      exact hn n
    exact hδ.comp (by fun_prop) htime
  refine ⟨q, g, hpq', htq, hrun, hq, hg, hcont, fun s hs => ⟨fun hb => ?_, ?_⟩, ?_, ?_⟩
  · by_contra hne
    rw [not_or] at hne
    exact hinterior s ⟨hs.1.lt_of_ne' hne.1, hs.2.lt_of_ne hne.2⟩ hb
  · rintro (rfl | rfl)
    exacts [hg0, hg1]
  · intro s hs s' hs' he
    obtain ⟨K, hK⟩ := hinj _ _ ((hg s hs).symm.trans ((congrArg P.incl he).trans (hg s' hs')))
    have h1 := htime s hs
    have h2 := htime s' hs'
    have hK0 : K = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hK' | hK'
      · have : (K : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hK'
        linarith [h1.2, h2.1]
      · have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK'
        linarith [h1.1, h2.2]
    rw [hK0, Int.cast_zero, add_zero] at hK
    exact mul_right_cancel₀ (sub_pos.2 hlt).ne' (by linarith)
  · intro z₀ z₁ c ρ B hc hcρ hρ
    have : Nonempty F := ⟨B.1.1⟩
    obtain ⟨N, f₁, x, hN, hf₁, hch, -, ha, hx0, hx1⟩ :=
      exists_isCrossingChain_of_isCutStructure (g := g) (t₂ := τ q) (h.shift p)
        (by simpa using hlt) (fun s hs => by simpa using hg s hs) hg1 hinterior
    obtain ⟨w, hw, hw0, hwρ⟩ := exists_lift_sideSet hsurj B.2 ρ hρ
    have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hch' : IsCrossingChain side₀ ρ.extend 0 (fun i => (i : ℝ)) (fun _ => B.1.1)
        (fun _ => B.1.2) fun _ => w := by
      refine ⟨by simp, by simp, fun i hi => by simp, fun i hi => ?_, fun i hi s hs => ?_,
        fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i),
        fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      · obtain rfl : i = 0 := by omega
        simpa using hw
      · obtain rfl : i = 0 := by omega
        exact hwρ s (by simpa using hs)
    -- the ends have one representative each
    have hfirst : B.1.1 = f₁ 0 ∧ w 0 = x 0 0 := by
      have e : IdealRealization.mk side₀ B.1.1 (w 0) =
          IdealRealization.mk side₀ (f₁ 0) (x 0 0) := by
        rw [← hwρ 0 hI0, ← hch.eq_mk 0 N.zero_le 0 ⟨hch.start.le, (hch.time_mem (i := 1)
          (by omega)).1⟩, ρ.extend_zero, ← c.source]
        exact hc 0
      exact (eq_of_mk_eq_mk_of_isBoundarySide hs₀.out (hw0 0 hI0) B.2 e).imp Eq.symm Eq.symm
    have hlast : B.1.1 = f₁ N ∧ w 1 = x N 1 := by
      have e : IdealRealization.mk side₀ B.1.1 (w 1) =
          IdealRealization.mk side₀ (f₁ N) (x N 1) := by
        rw [← hwρ 1 hI1, ← hch.eq_mk N le_rfl 1 ⟨(hch.time_mem (i := N) (by omega)).2,
          hch.finish.ge⟩, ρ.extend_one, ← c.target]
        exact hc 1
      exact (eq_of_mk_eq_mk_of_isBoundarySide hs₀.out (hw0 1 hI1) B.2 e).imp Eq.symm Eq.symm
    obtain ⟨rfl, -⟩ := hch.eq_of_homotopicRel hs₀.out hch' hfirst hlast
      (c := c.toContinuousMap) (c' := ρ.toContinuousMap) hc (fun s => (ρ.extend_extends' s).symm)
      hcρ (fun i hi => by rw [← ha i (by omega)]; exact hab _)
      (fun i hi => absurd hi (Nat.not_lt_zero _))
    -- no crossing: the piece would return
    rw [← hfirst.2] at hx0
    rw [← hlast.2] at hx1
    refine hab p ?_
    simp only [zero_add, Nat.cast_zero] at hx0 hx1
    rw [side_unique (w 0).2 hx0 (hw0 0 hI0), side_unique (w 1).2 hx1 (hw0 1 hI1)]

end Surface.ClosurePattern
