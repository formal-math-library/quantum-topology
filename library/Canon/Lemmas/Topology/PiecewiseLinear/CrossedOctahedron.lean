/-
An octahedron with two crossing squares: a polyhedron with a quadruple line.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.CubeEmbedding
import Canon.Lemmas.Topology.PiecewiseLinear.OctahedronKinds

/-!
# A polyhedron with a quadruple line

The octahedron with its two sections by `x 1 = 0` and `x 2 = 0`: four half planes meet along the
axis of the two sections.  Each of its points lies in an embedded square, but at the origin it is
modelled on none of the five models of simple polyhedra.

* `SimplePolyhedronSanity.crossedOctahedron`: this polyhedron.
* `SimplePolyhedronSanity.exists_disc_through`: a square in it through each of its points.
* `SimplePolyhedronSanity.not_kind_crossedOctahedron`: the origin has none of the five kinds.
-/

noncomputable section

namespace SimplePolyhedronSanity

open Set Topology Filter Geometry.SimplicialComplex SpineModel

/-- The octahedron and its sections by two coordinate planes. -/
def crossedOctahedron : Set (Fin 3 → ℝ) :=
  {x | |x 0| + |x 1| + |x 2| ≤ 1 ∧ (|x 0| + |x 1| + |x 2| = 1 ∨ x 1 = 0 ∨ x 2 = 0)}

theorem octahedron_subset : octahedron ⊆ crossedOctahedron := fun x hx => by
  have : |x 0| + |x 1| + |x 2| = 1 := by linarith [hx.2.out]
  exact ⟨this.le, Or.inl this⟩

/-- The crossed octahedron is a compact polyhedron. -/
theorem isCompactPolyhedron_crossedOctahedron : IsCompactPolyhedron crossedOctahedron := by
  classical
  let l : Fin 3 → (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := fun i =>
    (LinearMap.proj i : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).toAffineMap
  have hl : ∀ i x, l i x = x i := fun i x => by simp [l]
  let sg : Bool → ℝ := fun b => if b then 1 else -1
  let u : (Fin 3 → Bool) → (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := fun s =>
    AffineMap.const ℝ _ 1 - sg (s 0) • l 0 - sg (s 1) • l 1 - sg (s 2) • l 2
  have hu : ∀ s x, u s x = 1 - sg (s 0) * x 0 - sg (s 1) * x 1 - sg (s 2) * x 2 := fun s x => by
    simp [u, hl]
  let extra : (Fin 3 → Bool) × Fin 3 → (Fin 3 → ℝ) →ᵃ[ℝ] ℝ := fun q =>
    ![u q.1 - sg (q.1 1) • l 1, u q.1 - sg (q.1 2) • l 2,
      sg (q.1 1) • l 1 - sg (q.1 2) • l 2] q.2
  obtain ⟨K, hK, hKs⟩ := exists_simplex_superset_box 3 1
  obtain ⟨T, hT, hsp, hsign⟩ := exists_space_eq_inter_halfSpaces K hK (finite_range u)
    ((finite_range l).union (finite_range extra))
  have key : ∀ s : Fin 3 → Bool, ∀ x : Fin 3 → ℝ,
      sg (s 0) * x 0 + sg (s 1) * x 1 + sg (s 2) * x 2 ≤ |x 0| + |x 1| + |x 2| := fun s x => by
    have : ∀ b (a : ℝ), sg b * a ≤ |a| := fun b a => by
      cases b <;> simp [sg, le_abs_self, neg_le_abs]
    linarith [this (s 0) (x 0), this (s 1) (x 1), this (s 2) (x 2)]
  have hspace : T.space = {x | |x 0| + |x 1| + |x 2| ≤ 1} := by
    rw [hsp]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, forall_mem_range, hu]
    constructor
    · rintro ⟨-, h⟩
      have h' := h fun i => decide (0 ≤ x i)
      have e : ∀ i, sg (decide (0 ≤ x i)) * x i = |x i| := fun i => by
        by_cases hi : 0 ≤ x i
        · simp [sg, hi, abs_of_nonneg hi]
        · simp [sg, hi, abs_of_neg (lt_of_not_ge hi)]
      simp only [e] at h'
      linarith
    · intro h
      refine ⟨hKs ?_, fun s => by linarith [key s x]⟩
      have := abs_nonneg (x 0); have := abs_nonneg (x 1); have := abs_nonneg (x 2)
      have hb : ∀ i, |x i| ≤ 1 := fun i => by fin_cases i <;> simp <;> linarith
      exact ⟨fun i => by simpa using (abs_le.1 (hb i)).1, fun i =>
          by simpa using (abs_le.1 (hb i)).2⟩
  obtain ⟨Z, hZ, hZs, -⟩ := exists_space_eq_zeroSet T hT
    (fun x => min (1 - (|x 0| + |x 1| + |x 2|)) (min |x 1| |x 2|)) fun σ hσ => by
      have h : ∀ i, ∃ b : Bool, ∀ x ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)), |x i| = sg b * x i :=
        fun i => (hsign σ hσ _ (Or.inl ⟨i, rfl⟩)).elim
          (fun h => ⟨true, fun x hx => by simp [sg, abs_of_nonneg (hl i x ▸ h x hx)]⟩)
          fun h => ⟨false, fun x hx => by simp [sg, abs_of_nonpos (hl i x ▸ h x hx)]⟩
      choose c hc using h
      let A := u c; let B := sg (c 1) • l 1; let C := sg (c 2) • l 2
      have hA : ∀ x ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)), 1 - (|x 0| + |x 1| + |x 2|) = A x :=
        fun x hx => by simp only [A, hu, hc _ x hx]; ring
      have hB : ∀ x ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)), |x 1| = B x := fun x hx => by
        simp [B, hl, hc 1 x hx]
      have hC : ∀ x ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)), |x 2| = C x := fun x hx => by
        simp [C, hl, hc 2 x hx]
      suffices ∃ g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ, ∀ x ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)),
          min (A x) (min (B x) (C x)) = g x
          from this.imp fun g hg x hx => by dsimp only; rw [hA x hx, hB x hx, hC x hx, hg x hx]
      have cmp : ∀ (j : Fin 3) (P Q : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ), extra (c, j) = P - Q →
          (∀ x ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)), Q x ≤ P x) ∨
            ∀ x ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)), P x ≤ Q x := fun j P Q e =>
        (hsign σ hσ (extra (c, j)) (Or.inr ⟨_, rfl⟩)).imp
          (fun h x hx => by simpa [e, sub_nonneg] using h x hx)
          fun h x hx => by simpa [e, sub_nonpos] using h x hx
      rcases cmp 2 B C rfl with h | h
      · rcases cmp 1 A C rfl with h' | h'
        · exact ⟨C, fun x hx => by rw [min_eq_right (h x hx), min_eq_right (h' x hx)]⟩
        · exact ⟨A, fun x hx => by rw [min_eq_right (h x hx), min_eq_left (h' x hx)]⟩
      · rcases cmp 0 A B rfl with h' | h'
        · exact ⟨B, fun x hx => by rw [min_eq_left (h x hx), min_eq_right (h' x hx)]⟩
        · exact ⟨A, fun x hx => by rw [min_eq_left (h x hx), min_eq_left (h' x hx)]⟩
  refine ⟨Z, hZ, hZs.trans (Set.ext fun x => ?_)⟩
  rw [hspace]
  refine and_congr_right fun hx => ?_
  have h1 := abs_nonneg (x 1); have h2 := abs_nonneg (x 2)
  simp only [Set.mem_ofPred_eq] at hx ⊢
  constructor
  · intro h
    rcases min_choice (1 - (|x 0| + |x 1| + |x 2|)) (min |x 1| |x 2|) with e | e <;> rw [e] at h
    · exact Or.inl (by linarith)
    · rcases min_choice |x 1| |x 2| with e | e <;> rw [e] at h
      exacts [Or.inr (Or.inl (abs_eq_zero.1 h)), Or.inr (Or.inr (abs_eq_zero.1 h))]
  · have hm : 0 ≤ min |x 1| |x 2| := le_min h1 h2
    rintro (h | h | h)
    · rw [h, sub_self, min_eq_left hm]
    · rw [h, abs_zero, min_eq_left h2, min_eq_right]; linarith
    · rw [h, abs_zero, min_eq_right h1, min_eq_right]; linarith

/-- Each point of the crossed octahedron lies in an embedded square, as its centre. -/
theorem exists_disc_through {x : Fin 3 → ℝ} (hx : x ∈ crossedOctahedron) :
    ∃ f : (Fin 3 → ℝ) → Fin 3 → ℝ, IsPLEmbeddingOn disc f ∧ f 0 = x ∧
      f '' disc ⊆ crossedOctahedron := by
  classical
  have hplane : ∀ j k : Fin 3, (j = 1 ∧ k = 2 ∨ j = 2 ∧ k = 1) → x j = 0 →
      |x 0| + |x 1| + |x 2| < 1 → ∃ f : (Fin 3 → ℝ) → Fin 3 → ℝ, IsPLEmbeddingOn disc f ∧
        f 0 = x ∧ f '' disc ⊆ crossedOctahedron := by
    intro j k hjk hj hS
    set ε := (1 - (|x 0| + |x 1| + |x 2|)) / 2 with hε
    have hε0 : 0 < ε := by linarith
    -- the square in the plane `x j = 0`
    let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
      (LinearMap.proj 0 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).smulRight (Pi.single 0 ε) +
        (LinearMap.proj 1 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).smulRight (Pi.single k ε)
    let A : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) := L.toAffineMap + AffineMap.const ℝ _ x
    have hA : ∀ y, A y 0 = x 0 + ε * y 0 ∧ A y k = x k + ε * y 1 ∧ A y j = 0 := fun y => by
      rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [A, L, hj] <;> constructor <;> ring
    have h3 : ∀ i : Fin 3, i = 0 ∨ i = k ∨ i = j := by
      rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    refine ⟨A, isPLEmbeddingOn_affine isCompactPolyhedron_disc A ?_, by simp [A], ?_⟩
    · intro y hy z hz h
      have e0 := congrFun h 0
      have e1 := congrFun h k
      rw [(hA y).1, (hA z).1] at e0
      rw [(hA y).2.1, (hA z).2.1] at e1
      ext i
      fin_cases i
      exacts [mul_left_cancel₀ hε0.ne' (add_left_cancel e0),
        mul_left_cancel₀ hε0.ne' (add_left_cancel e1), hy.1.trans hz.1.symm]
    · rintro _ ⟨y, ⟨-, h0, h1⟩, rfl⟩
      obtain ⟨a0, ak, aj⟩ := hA y
      have d : ∀ u w : ℝ, |w| ≤ 1 → |u + ε * w| ≤ |u| + ε := fun u w hw => by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos hε0]
        nlinarith
      have d0 := d (x 0) _ h0
      have dk := d (x k) _ h1
      rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨?_, Or.inr (Or.inl aj)⟩
        rw [a0, ak, aj, abs_zero]
        rw [hj, abs_zero] at hε
        linarith
      · refine ⟨?_, Or.inr (Or.inr aj)⟩
        rw [a0, ak, aj, abs_zero]
        rw [hj, abs_zero] at hε
        linarith
  rcases hx.1.lt_or_eq with hS | hS
  · rcases hx.2 with h | h | h
    · exact absurd h hS.ne
    · exact hplane 1 2 (Or.inl ⟨rfl, rfl⟩) h hS
    · exact hplane 2 1 (Or.inr ⟨rfl, rfl⟩) h hS
  · have hxo : x ∈ octahedron := ⟨⟨fun i => ?_, fun i => ?_⟩, by simp [hS]⟩
    · obtain ⟨f, hf, hf0, hsub, -⟩ := kind_octahedron hxo
      exact ⟨f, hf, hf0, hsub.trans octahedron_subset⟩
    all_goals
      have := abs_nonneg (x 0); have := abs_nonneg (x 1); have := abs_nonneg (x 2)
      have hb : |x i| ≤ 1 := by fin_cases i <;> simp <;> linarith
      simp [abs_le] at hb
      simp only [Pi.neg_apply, Pi.one_apply]
      linarith [hb.1, hb.2]

/-- Near the origin the crossed octahedron is two crossing planes. -/
theorem mem_crossedOctahedron_of_ball {z : Fin 3 → ℝ} (hz : z ∈ Metric.ball 0 (1 / 4)) :
    z ∈ crossedOctahedron ↔ z 1 = 0 ∨ z 2 = 0 := by
  have h : ∀ i, |z i| < 1 / 4 := fun i =>
    lt_of_le_of_lt (norm_le_pi_norm z i) (mem_ball_zero_iff.1 hz)
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  exact ⟨fun hx => hx.2.resolve_left (by linarith), fun hx => ⟨by linarith, Or.inr hx⟩⟩

/-- No neighbourhood of a point of the quadruple line maps into the plane continuously and
injectively. -/
theorem not_injOn_plane {s : ℝ} (hs : |s| < 1 / 8) {N : Set (Fin 3 → ℝ)}
    (hN : N ∈ 𝓝[crossedOctahedron] ![s, 0, 0]) {h : (Fin 3 → ℝ) → ℝ × ℝ}
    (hc : ContinuousOn h N) : ¬InjOn h N := by
  intro hinj
  obtain ⟨U, hUo, hxU, hU⟩ := mem_nhdsWithin.1 hN
  have hmem : ∀ z : Fin 3 → ℝ, (∀ i, |z i| < 1 / 4) → z 1 = 0 ∨ z 2 = 0 →
      z ∈ crossedOctahedron := fun z hz hz' => (mem_crossedOctahedron_of_ball
        (mem_ball_zero_iff.2 ((pi_norm_lt_iff (by norm_num)).2 hz))).2 hz'
  let a : ℝ × ℝ → Fin 3 → ℝ := fun p => ![s + p.1, p.2, 0]
  let c : ℝ → Fin 3 → ℝ := fun r => ![s, 0, r]
  let V : Set (ℝ × ℝ) := a ⁻¹' U ∩ Ioo (-(1 / 8)) (1 / 8) ×ˢ Ioo (-(1 / 8)) (1 / 8)
  obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
  have haN : ∀ p ∈ V, a p ∈ N := fun p ⟨hp, ⟨p1, p2⟩, q1, q2⟩ => hU ⟨hp, hmem _ (fun i => by
    fin_cases i <;> simp [a, abs_lt] <;> constructor <;> linarith) (Or.inr (by simp [a]))⟩
  have ha : Continuous a := by fun_prop
  have hV : IsOpen V := (hUo.preimage ha).inter (isOpen_Ioo.prod isOpen_Ioo)
  have ha0 : a 0 = ![s, 0, 0] := by simp [a]
  have h0V : (0 : ℝ × ℝ) ∈ V := ⟨by rw [mem_preimage, ha0]; exact hxU, by simp⟩
  have hopen : IsOpen ((fun p => h (a p)) '' V) := by
    refine Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hV (hc.comp ha.continuousOn haN)
      fun p hp q hq e => ?_
    have e' := hinj (haN p hp) (haN q hq) e
    have e0 := congrFun e' 0
    have e1 := congrFun e' 1
    simp [a] at e0 e1
    exact Prod.ext e0 e1
  have hcN : ∀ᶠ r in 𝓝 (0 : ℝ), c r ∈ N := by
    filter_upwards [(by fun_prop : Continuous c).continuousAt.preimage_mem_nhds
      (hUo.mem_nhds (show c 0 ∈ U by simpa [c] using hxU)),
      Ioo_mem_nhds (show (-(1 / 8) : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 / 8 by norm_num)]
      with r hr hr'
    exact hU ⟨hr, hmem _ (fun i => by
      fin_cases i <;> simp [c, abs_lt] <;> constructor <;> linarith [hr'.1, hr'.2])
        (Or.inl (by simp [c]))⟩
  have hh : Tendsto (fun r => h (c r)) (𝓝 0) (𝓝 (h ![s, 0, 0])) := by
    refine (hc _ (ha0 ▸ haN 0 h0V)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, hcN⟩)
    simpa [c] using ((by fun_prop : Continuous c).tendsto 0)
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), h (c r) ∈ (fun p => h (a p)) '' V :=
    hh (hopen.mem_nhds ⟨0, h0V, by simp [ha0]⟩)
  obtain ⟨r, ⟨hrN, p, hp, hpr⟩, hr⟩ := (((hcN.and hev).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r)).exists
  have := congrFun (hinj (haN p hp) hrN hpr) 2
  simp [a, c] at this
  linarith

/-- The four open half spaces that hold the four half planes off the quadruple line. -/
def halfSpace (a : Fin 4) : Set (Fin 3 → ℝ) :=
  {z | 0 < ![z 1, -z 1, z 2, -z 2] a}

theorem isOpen_halfSpace (a : Fin 4) : IsOpen (halfSpace a) :=
  isOpen_lt continuous_const (by fin_cases a <;> simp <;> fun_prop)

/-- Three convex pieces cannot cover a neighbourhood of a point of the quadruple line. -/
theorem not_three_pieces {m : Set (Fin 3 → ℝ)} {f : (Fin 3 → ℝ) → Fin 3 → ℝ} (hm : IsCompact m)
    (hf : IsPLEmbeddingOn m f) (hsub : f '' m ⊆ crossedOctahedron) {s : ℝ} (hs : |s| < 1 / 8)
    {q : Fin 3 → ℝ} (hq : q ∈ m) (hfq : f q = ![s, 0, 0])
    (hn : f '' m ∈ 𝓝[crossedOctahedron] ![s, 0, 0]) {r : ℝ} (hr : 0 < r)
    (W : Fin 3 → Set (Fin 3 → ℝ)) (hW : ∀ k, W k ⊆ m) (hconv : ∀ k, Convex ℝ (W k))
    (hplanar : ∀ k, ∀ p ∈ W k, ∃ P, IsOpen P ∧ p ∈ P ∧
      ∃ φ : (Fin 3 → ℝ) → ℝ × ℝ, Continuous φ ∧ InjOn φ (m ∩ P))
    (hdense : m ∩ Metric.ball q r ⊆ closure (⋃ k, W k)) : False := by
  have hne : Nonempty (Fin 3 → ℝ) := ⟨0⟩
  set x : Fin 3 → ℝ := ![s, 0, 0] with hx
  let g := Function.invFunOn f m
  have hgc : ContinuousOn g (f '' m) := hf.continuousOn_invFunOn hm
  have hg : ∀ y ∈ f '' m, g y ∈ m ∧ f (g y) = y := fun y hy =>
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have hgf : ∀ p ∈ m, g (f p) = p := fun p hp => hf.1.leftInvOn_invFunOn hp
  obtain ⟨U₀, hU₀, hxU₀, hU₀s⟩ := mem_nhdsWithin.1 hn
  set U := U₀ ∩ Metric.ball 0 (1 / 8) with hUdef
  have hUo : IsOpen U := hU₀.inter Metric.isOpen_ball
  have hxU : x ∈ U := ⟨hxU₀, by
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 8)]
    intro i; fin_cases i <;> simp [x] <;> linarith⟩
  have hUs : U ∩ crossedOctahedron ⊆ f '' m := fun z hz => hU₀s ⟨hz.1.1, hz.2⟩
  obtain ⟨O, hO, hqO, hOs⟩ := mem_nhdsWithin.1 ((hf.continuousOn q hq).preimage_mem_nhdsWithin
    (hUo.mem_nhds (hfq ▸ hxU)))
  obtain ⟨r', hr', hball⟩ := Metric.isOpen_iff.1 hO q hqO
  let B := Metric.ball q (min r r')
  have hfB : ∀ p ∈ m ∩ B, f p ∈ U := fun p hp =>
    hOs ⟨hball (Metric.ball_subset_ball (min_le_right _ _) hp.2), hp.1⟩
  -- the pieces miss the quadruple line, their points being planar
  have haxis : ∀ k, ∀ p ∈ W k ∩ B, ¬(f p 1 = 0 ∧ f p 2 = 0) := by
    rintro k p ⟨hpW, hpB⟩ ⟨e1, e2⟩
    obtain ⟨P, hP, hpP, φ, hφ, hφi⟩ := hplanar k p hpW
    have hpm := hW k hpW
    have e : f p = ![f p 0, 0, 0] := by ext i; fin_cases i <;> simp [e1, e2]
    have hp0 : |f p 0| < 1 / 8 :=
      lt_of_le_of_lt (norm_le_pi_norm (f p) 0) (mem_ball_zero_iff.1 (hfB p ⟨hpm, hpB⟩).2)
    obtain ⟨Q, hQ, hpQ, hQs⟩ := mem_nhdsWithin.1 ((hgc (f p) (mem_image_of_mem f hpm))
      |>.preimage_mem_nhdsWithin (hP.mem_nhds ((hgf p hpm).symm ▸ hpP)))
    refine not_injOn_plane hp0 (N := U ∩ Q ∩ crossedOctahedron)
      (mem_nhdsWithin.2 ⟨U ∩ Q, hUo.inter hQ, e ▸ ⟨hfB p ⟨hpm, hpB⟩, hpQ⟩, subset_rfl⟩)
      (h := fun y => φ (g y)) (hφ.comp_continuousOn (hgc.mono fun y hy => hUs ⟨hy.1.1, hy.2⟩))
      fun y hy z hz h => ?_
    have my := hUs ⟨hy.1.1, hy.2⟩
    have mz := hUs ⟨hz.1.1, hz.2⟩
    rw [← (hg y my).2, ← (hg z mz).2,
      hφi ⟨(hg y my).1, hQs ⟨hy.1.2, my⟩⟩ ⟨(hg z mz).1, hQs ⟨hz.1.2, mz⟩⟩ h]
  -- each half plane meets the image of some piece
  have hmeet : ∀ a : Fin 4, ∃ k, ∃ p ∈ W k ∩ B, f p ∈ halfSpace a := by
    intro a
    let v : Fin 3 → ℝ := ![![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]] a
    let c : ℝ → Fin 3 → ℝ := fun ε => x + ε • v
    have hcX : ∀ᶠ ε in 𝓝 (0 : ℝ), c ε ∈ U ∩ crossedOctahedron := by
      filter_upwards [(by fun_prop : Continuous c).continuousAt.preimage_mem_nhds
        (hUo.mem_nhds (show c 0 ∈ U by simpa [c] using hxU))] with ε hε
      refine ⟨hε, (mem_crossedOctahedron_of_ball
        (Metric.ball_subset_ball (by norm_num) hε.2)).2 ?_⟩
      fin_cases a <;> simp [c, v, x]
    have hgx : g x = q := hfq ▸ hgf q hq
    have hgB : ∀ᶠ ε in 𝓝 (0 : ℝ), g (c ε) ∈ B := by
      refine ((hgc x ⟨q, hq, hfq⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨?_, hcX.mono fun ε h => hUs h⟩)).eventually (Metric.isOpen_ball.mem_nhds
          (hgx ▸ Metric.mem_ball_self (lt_min hr hr')))
      simpa [c] using ((by fun_prop : Continuous c).tendsto 0)
    obtain ⟨ε, ⟨hε, hεB⟩, hε0⟩ := (((hcX.and hgB).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε)).exists
    obtain ⟨hpm, hpc⟩ := hg _ (hUs hε)
    have hH : f (g (c ε)) ∈ halfSpace a := by
      rw [hpc]
      fin_cases a <;> simpa [halfSpace, c, v, x] using hε0
    obtain ⟨V, hV, hpV, hVs⟩ := mem_nhdsWithin.1 ((hf.continuousOn _ hpm).preimage_mem_nhdsWithin
      ((isOpen_halfSpace a).mem_nhds hH))
    obtain ⟨p, ⟨hpV', hpB⟩, hpW⟩ := mem_closure_iff.1
      (hdense ⟨hpm, Metric.ball_subset_ball (min_le_left _ _) hεB⟩) _
      (hV.inter Metric.isOpen_ball) ⟨hpV, hεB⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hpW
    exact ⟨k, p, ⟨hk, hpB⟩, hVs ⟨hpV', hW k hk⟩⟩
  choose κ hκ using hmeet
  obtain ⟨a, b, hab, hk⟩ := Fintype.exists_ne_map_eq_of_card_lt κ (by simp)
  obtain ⟨p, hp, hpa⟩ := hκ a
  obtain ⟨p', hp', hpb⟩ := hκ b
  rw [← hk] at hp'
  set S := f '' (W (κ a) ∩ B)
  have hS : IsPreconnected S := ((hconv (κ a)).inter (convex_ball q _)).isPreconnected.image f
    (hf.continuousOn.mono fun z hz => hW _ hz.1)
  have hplane : ∀ y ∈ S, (y 1 = 0 ∨ y 2 = 0) ∧ ¬(y 1 = 0 ∧ y 2 = 0) := by
    rintro _ ⟨z, hz, rfl⟩
    have hzm := hW _ hz.1
    exact ⟨(mem_crossedOctahedron_of_ball
      (Metric.ball_subset_ball (by norm_num) (hfB z ⟨hzm, hz.2⟩).2)).1 (hsub ⟨z, hzm, rfl⟩),
      haxis _ z hz⟩
  -- a connected set off the line lies in one half plane
  have hcov : S ⊆ halfSpace a ∪ ⋃ c ≠ a, halfSpace c := by
    intro y hy
    obtain ⟨h, h'⟩ := hplane y hy
    obtain ⟨c, hc⟩ : ∃ c, y ∈ halfSpace c := by
      rcases lt_trichotomy (y 1) 0 with e1 | e1 | e1
      · exact ⟨1, by simpa [halfSpace] using e1⟩
      · rcases lt_trichotomy (y 2) 0 with e2 | e2 | e2
        · exact ⟨3, by simpa [halfSpace] using e2⟩
        · exact absurd ⟨e1, e2⟩ h'
        · exact ⟨2, by simpa [halfSpace] using e2⟩
      · exact ⟨0, by simpa [halfSpace] using e1⟩
    rcases eq_or_ne c a with rfl | hca
    exacts [Or.inl hc, Or.inr (mem_iUnion₂.2 ⟨c, hca, hc⟩)]
  obtain ⟨y, hy, hya, hyo⟩ := hS _ _ (isOpen_halfSpace a)
    (isOpen_biUnion fun c _ => isOpen_halfSpace c) hcov ⟨_, ⟨p, hp, rfl⟩, hpa⟩
    ⟨_, ⟨p', hp', rfl⟩, mem_iUnion₂.2 ⟨b, hab.symm, hpb⟩⟩
  obtain ⟨c, hca, hyc⟩ := mem_iUnion₂.1 hyo
  have hy' := (hplane y hy).1
  fin_cases a <;> fin_cases c <;> first
    | exact absurd rfl hca
    | (simp [halfSpace] at hya hyc; rcases hy' with h | h <;> linarith)

theorem zero_eq_vec : (0 : Fin 3 → ℝ) = ![0, 0, 0] := by
  ext i
  fin_cases i <;> simp

/-- A part of the square is no neighbourhood of the origin of the crossed octahedron. -/
theorem not_nhds_of_subset_disc {m : Set (Fin 3 → ℝ)} {f : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hmd : m ⊆ disc) (hc : IsCompact m) (hf : IsPLEmbeddingOn m f)
    (hn : f '' m ∈ 𝓝[crossedOctahedron] 0) : False := by
  have hne : Nonempty (Fin 3 → ℝ) := ⟨0⟩
  let φ : (Fin 3 → ℝ) → ℝ × ℝ := fun z => (z 0, z 1)
  refine not_injOn_plane (s := 0) (by norm_num) (zero_eq_vec ▸ hn)
    (h := fun y => φ (Function.invFunOn f m y))
    ((by fun_prop : Continuous φ).comp_continuousOn (hf.continuousOn_invFunOn hc))
    fun y hy z hz h => ?_
  simp only [φ, Prod.mk.injEq] at h
  rw [← Function.invFunOn_eq (f := f) hy, ← Function.invFunOn_eq (f := f) hz]
  congr 1
  ext i
  fin_cases i
  exacts [h.1, h.2,
    (hmd (Function.invFunOn_mem hy)).1.trans (hmd (Function.invFunOn_mem hz)).1.symm]

/-- The three wings or their halves are no neighbourhood of the origin of the crossed
octahedron. -/
theorem not_nhds_of_wings {m : Set (Fin 3 → ℝ)} {f : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hc : IsCompact m) (hf : IsPLEmbeddingOn m f) (hf0 : f 0 = 0)
    (hsub : f '' m ⊆ crossedOctahedron) (hn : f '' m ∈ 𝓝[crossedOctahedron] 0)
    (hm : m = tripleLine ∨ m = tripleLineEnd) : False := by
  have hmt : m ⊆ tripleLine := by
    rcases hm with rfl | rfl
    exacts [subset_rfl, fun z hz => hz.1]
  have h0 : (0 : Fin 3 → ℝ) ∈ m := by
    rcases hm with rfl | rfl
    exacts [mem_tripleLine_iff.2 ⟨by simp, by simp⟩, zero_mem_tripleLineEnd]
  let O : Fin 3 → Set (Fin 3 → ℝ) := ![{z | 0 < z 1}, {z | 0 < z 2}, {z | z 1 < 0}]
  let φ : Fin 3 → (Fin 3 → ℝ) → ℝ × ℝ :=
    ![fun z => (z 0, z 1), fun z => (z 0, z 2), fun z => (z 0, z 1)]
  have hwing : ∀ k, ∀ z ∈ tripleLine, z ∈ O k → ∃ t b : ℝ, |t| ≤ 1 ∧ 0 < b ∧ b ≤ 1 ∧
      z = t • ![1, 0, 0] + b • wingEnd k := by
    rintro k z ⟨t, j, b, ht, hb0, hb1, rfl⟩ hz
    refine ⟨t, b, ht, ?_, hb1, ?_⟩
    · fin_cases k <;> fin_cases j <;> simp [O, wingEnd] at hz <;> linarith
    · have : j = k := by
        fin_cases k <;> fin_cases j <;> simp [O, wingEnd] at hz ⊢ <;> linarith
      rw [this]
  refine not_three_pieces (s := 0) hc hf hsub (by norm_num) h0 (hf0.trans zero_eq_vec)
    (zero_eq_vec ▸ hn) (r := 1) one_pos (fun k => m ∩ O k) (fun k => inter_subset_left) ?_ ?_ ?_
  · intro k z hz w hw a b ha hb hab
    obtain ⟨t, s, ht, hs, hs1, rfl⟩ := hwing k z (hmt hz.1) hz.2
    obtain ⟨t', s', ht', hs', hs1', rfl⟩ := hwing k w (hmt hw.1) hw.2
    have e : a • (t • ![1, 0, 0] + s • wingEnd k) + b • (t' • ![1, 0, 0] + s' • wingEnd k) =
        (a * t + b * t') • ![1, 0, 0] + (a * s + b * s') • wingEnd k := by module
    have hpos : 0 < a * s + b * s' := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp [show b = 1 by linarith, hs']
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hs) (mul_nonneg hb hs'.le)
    rw [abs_le] at ht ht'
    have hmem : (a * t + b * t') • ![1, 0, 0] + (a * s + b * s') • wingEnd k ∈ tripleLine :=
      ⟨_, k, _, abs_le.2 ⟨by nlinarith, by nlinarith⟩, hpos.le, by nlinarith, rfl⟩
    rw [e]
    refine ⟨?_, by fin_cases k <;> simp [O, wingEnd, hpos] <;> linarith⟩
    rcases hm with rfl | rfl
    · exact hmem
    · refine ⟨hmem, ?_⟩
      have h1 := hz.1.2
      have h2 := hw.1.2
      fin_cases k <;> simp [wingEnd] at h1 h2 ⊢ <;> positivity
  · intro k z hz
    refine ⟨O k, by fin_cases k <;> simp [O] <;> exact isOpen_lt (by fun_prop) (by fun_prop),
      hz.2, φ k, by fin_cases k <;> exact (continuous_apply _).prodMk (continuous_apply _),
          fun y hy w hw h => ?_⟩
    obtain ⟨t, b, -, -, -, rfl⟩ := hwing k y (hmt hy.1) hy.2
    obtain ⟨t', b', -, -, -, rfl⟩ := hwing k w (hmt hw.1) hw.2
    fin_cases k <;> simp [φ, wingEnd] at h <;> obtain ⟨rfl, rfl⟩ := h <;> rfl
  · rintro z ⟨hz, -⟩
    obtain ⟨t, j, b, ht, hb0, hb1, rfl⟩ := hmt hz
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n => t • ![1, 0, 0] + (b + (1 - b) * (1 / 2) ^ (n + 1)) • wingEnd j,
      fun n => mem_iUnion.2 ?_, ?_⟩
    · have hp : (0 : ℝ) < (1 / 2) ^ (n + 1) ∧ (1 / 2 : ℝ) ^ (n + 1) ≤ 1 :=
        ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
      have hpos : 0 < b + (1 - b) * (1 / 2) ^ (n + 1) := by
        rcases hb1.lt_or_eq with h | rfl
        · exact add_pos_of_nonneg_of_pos hb0 (mul_pos (by linarith) hp.1)
        · simp
      have hmem : t • ![1, 0, 0] + (b + (1 - b) * (1 / 2) ^ (n + 1)) • wingEnd j ∈ tripleLine :=
        ⟨t, j, _, ht, hpos.le, by nlinarith, rfl⟩
      refine ⟨j, ?_, by
      simp only [one_div, inv_pow] at hpos
      fin_cases j <;> simp [O, wingEnd] <;> linarith⟩
      rcases hm with rfl | rfl
      · exact hmem
      · refine ⟨hmem, ?_⟩
        have := hz.2
        fin_cases j <;> simpa [wingEnd] using this
    · have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).comp (tendsto_add_atTop_nat 1))
      simpa using (((h.const_mul (1 - b)).const_add b).smul_const (wingEnd j)).const_add
        (t • ![(1 : ℝ), 0, 0])

/-- The cone over the edges of a tetrahedron is no neighbourhood of the origin of the crossed
octahedron. -/
theorem not_nhds_of_vertexCone {f : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hf : IsPLEmbeddingOn vertexCone f) (hf0 : f 0 = 0)
    (hsub : f '' vertexCone ⊆ crossedOctahedron)
    (hn : f '' vertexCone ∈ 𝓝[crossedOctahedron] 0) : False := by
  -- at another point of the line the preimage has a weight on some corner
  obtain ⟨Λ, hΛ, hinv, hfin, -⟩ := exists_weights
  have hc : IsCompact vertexCone :=
    space_coneComplex ▸ isCompact_space_of_finite_faces hfin
  obtain ⟨U, hU, h0U, hUs⟩ := mem_nhdsWithin.1 hn
  let c : ℝ → Fin 3 → ℝ := fun s => ![s, 0, 0]
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), c s ∈ U ∧ |s| < 1 / 8 :=
    Filter.Eventually.and ((by fun_prop : Continuous c).continuousAt.preimage_mem_nhds
      (hU.mem_nhds (show c 0 ∈ U by simpa [c, ← zero_eq_vec] using h0U)))
      ((continuous_abs.tendsto' 0 0 abs_zero).eventually (Iio_mem_nhds (by norm_num)))
  obtain ⟨s, ⟨hsU, hs⟩, hs0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s)).exists
  have hsX : c s ∈ crossedOctahedron :=
    ⟨by simp [c]; linarith, Or.inr (Or.inl (by simp [c]))⟩
  obtain ⟨q, hq, hfq⟩ := hUs ⟨hsU, hsX⟩
  have hq0 : q ≠ 0 := fun h => by
    rw [h, hf0] at hfq
    have := congrFun hfq 0
    simp [c] at this
    linarith
  obtain ⟨hw0, hw1, hwq, -⟩ := hΛ q hq
  obtain ⟨i, hi⟩ : ∃ i, Λ q (some i) ≠ 0 := by
    by_contra! h
    exact hq0 (by rw [← hwq]; simp [h])
  let v := tetrahedronCorner
  let W : Fin 3 → Set (Fin 3 → ℝ) := fun k =>
    {z | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b ≤ 1 ∧ z = a • v i + b • v (i.succAbove k)}
  let y : Fin 4 → Fin 4 → ℝ → ℝ → Option (Fin 4) → ℝ := fun i j a b =>
    fun o => o.elim (1 - a - b) fun k => if k = i then a else if k = j then b else 0
  -- weights of the combination of two corners
  have hcomb : ∀ (i j : Fin 4), i ≠ j → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ 1 →
      a • v i + b • v j ∈ vertexCone ∧
        ∀ k, Λ (a • v i + b • v j) (some k) = if k = i then a else if k = j then b else 0 := by
    intro i j hij a b ha hb hab
    have e : ∑ k : Fin 4, y i j a b (some k) • tetrahedronCorner k = a • v i + b • v j := by
      rw [Finset.sum_eq_add i j hij (fun k _ hk => by simp [y, hk.1, hk.2]) (by simp) (by simp)]
      simp [y, v, hij.symm]
    obtain ⟨h1, h2⟩ := hinv (y i j a b) (fun o => by
      cases o with
      | none => simp [y]; linarith
      | some k => simp only [y, Option.elim]; split_ifs <;> simp [ha, hb])
      (by
        rw [Fintype.sum_option, Finset.sum_eq_add i j hij
          (fun k _ hk => by simp [y, hk.1, hk.2]) (by simp) (by simp)]
        simp [y, hij.symm])
      ⟨i, j, fun k hki hkj => by simp [y, hki, hkj]⟩
    rw [e] at h1 h2
    exact ⟨h1, fun k => by rw [h2]; rfl⟩
  -- a point of the cone is a combination of the corners of one sector
  have hsector : ∀ z ∈ vertexCone, ∀ i j : Fin 4, i ≠ j →
      (∀ k, k ≠ i → k ≠ j → Λ z (some k) = 0) →
      z ∈ convexHull ℝ ({0, v i, v j} : Set (Fin 3 → ℝ)) := by
    intro z hz i j hij h
    obtain ⟨g0, g1, gz, -⟩ := hΛ z hz
    rw [Fintype.sum_option, Finset.sum_eq_add i j hij (fun k _ hk => h k hk.1 hk.2)
      (by simp) (by simp)] at g1
    rw [← gz, Finset.sum_eq_add i j hij (fun k _ hk => by simp [h k hk.1 hk.2]) (by simp)
      (by simp)]
    have := (convex_convexHull ℝ ({0, v i, v j} : Set (Fin 3 → ℝ))).sum_mem
      (t := Finset.univ (α := Fin 3)) (w := ![Λ z none, Λ z (some i), Λ z (some j)])
      (z := ![0, v i, v j]) (fun k _ => by fin_cases k <;> simp [g0])
      (by simp [Fin.sum_univ_three]; linarith)
      (fun k _ => subset_convexHull ℝ _ (by fin_cases k <;> simp))
    simpa [Fin.sum_univ_three] using this
  have hmemC : ∀ z, z ∈ vertexCone ↔
      ∃ i j : Fin 4, i ≠ j ∧ z ∈ convexHull ℝ ({0, v i, v j} : Set (Fin 3 → ℝ)) := fun z => by
    simp [vertexCone, v]
  have hweight : ∀ (i j : Fin 4), i ≠ j → ∀ z ∈ convexHull ℝ ({0, v i, v j} : Set (Fin 3 → ℝ)),
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ z = a • v i + b • v j := by
    intro i j hij z hz
    refine convexHull_min (s := ({0, v i, v j} : Set (Fin 3 → ℝ)))
      (t := {z | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ z = a • v i + b • v j}) ?_ ?_ hz
    · rintro _ (rfl | rfl | rfl)
      exacts [⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩,
        ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp⟩,
        ⟨0, 1, le_rfl, zero_le_one, by norm_num, by simp⟩]
    · rintro _ ⟨a, b, ha, hb, hab, rfl⟩ _ ⟨a', b', ha', hb', hab', rfl⟩ u w hu hw huw
      exact ⟨u * a + w * a', u * b + w * b', by positivity, by positivity, by nlinarith,
        by module⟩
  -- near a point, only the sectors that hold it
  have hnear : ∀ p : Fin 3 → ℝ, ∃ P, IsOpen P ∧ p ∈ P ∧ ∀ z ∈ P, ∀ i j : Fin 4,
      z ∈ convexHull ℝ ({0, v i, v j} : Set (Fin 3 → ℝ)) →
        p ∈ convexHull ℝ ({0, v i, v j} : Set (Fin 3 → ℝ)) := by
    intro p
    refine ⟨(⋃ ij ∈ {ij : Fin 4 × Fin 4 | p ∉ convexHull ℝ ({0, v ij.1, v ij.2} :
        Set (Fin 3 → ℝ))}, convexHull ℝ ({0, v ij.1, v ij.2} : Set (Fin 3 → ℝ)))ᶜ,
      ((Set.toFinite _).isClosed_biUnion fun ij _ =>
        (Set.toFinite _).isClosed_convexHull ℝ).isOpen_compl, ?_, fun z hz a b hab => ?_⟩
    · simp only [mem_compl_iff, mem_iUnion₂, mem_ofPred_eq]
      rintro ⟨ij, h1, h2⟩
      exact h1 h2
    · by_contra hp
      exact hz (mem_iUnion₂.2 ⟨(a, b), hp, hab⟩)
  obtain ⟨P, hPo, hqP, hP⟩ := hnear q
  obtain ⟨r, hr, hrP⟩ := Metric.isOpen_iff.1 hPo q hqP
  refine not_three_pieces hc hf hsub hs hq hfq (mem_nhdsWithin.2 ⟨U, hU, hsU, hUs⟩) hr W
    ?_ ?_ ?_ ?_
  · rintro k _ ⟨a, b, ha, hb, hab, rfl⟩
    exact (hcomb _ _ (Fin.ne_succAbove i k) a b ha.le hb.le hab).1
  · intro k z hz w hw u u' hu hu' huu
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    obtain ⟨a', b', ha', hb', hab', rfl⟩ := hw
    have hpos : ∀ {x x' : ℝ}, 0 < x → 0 < x' → 0 < u * x + u' * x' := fun {x x'} hx hx' => by
      rcases eq_or_lt_of_le hu with rfl | hu0
      · simp [show u' = 1 by linarith, hx']
      · exact add_pos_of_pos_of_nonneg (mul_pos hu0 hx) (mul_nonneg hu' hx'.le)
    exact ⟨u * a + u' * a', u * b + u' * b', hpos ha ha', hpos hb hb', by nlinarith, by module⟩
  · rintro k _ ⟨a, b, ha, hb, hab, rfl⟩
    set j := i.succAbove k
    have hij : i ≠ j := Fin.ne_succAbove i k
    obtain ⟨P, hPo, hpP, hP⟩ := hnear (a • v i + b • v j)
    let d : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun u z => u 0 * z 0 + u 1 * z 1 + u 2 * z 2
    refine ⟨P, hPo, hpP, fun z => (d (v i) z, d (v j) z), by fun_prop, ?_⟩
    -- only the sector of `i` and `j` holds the point, as both weights are positive
    have honly : ∀ z ∈ vertexCone ∩ P, ∃ a b : ℝ, z = a • v i + b • v j := by
      rintro z ⟨hz, hzP⟩
      obtain ⟨i', j', hij', hzs⟩ := (hmemC z).1 hz
      obtain ⟨a', b', ha', hb', hab', he⟩ := hweight i' j' hij' _ (hP z hzP i' j' hzs)
      obtain ⟨a'', b'', -, -, -, rfl⟩ := hweight i' j' hij' z hzs
      have w1 := (hcomb i j hij a b ha.le hb.le hab).2
      have w2 := (hcomb i' j' hij' a' b' ha' hb' hab').2
      rw [he] at w1
      have hi := (w2 i).symm.trans (w1 i)
      have hj := (w2 j).symm.trans (w1 j)
      simp only [if_true, hij.symm, if_false] at hi hj
      have hi' : i = i' ∨ i = j' := by
        by_contra! h
        rw [if_neg h.1, if_neg h.2] at hi
        linarith
      have hj' : j = i' ∨ j = j' := by
        by_contra! h
        rw [if_neg h.1, if_neg h.2] at hj
        linarith
      rcases hi' with rfl | rfl <;> rcases hj' with h | h
      · exact absurd h.symm hij
      · exact ⟨a'', b'', by rw [h]⟩
      · exact ⟨b'', a'', by rw [h, add_comm]⟩
      · exact absurd h.symm hij
    intro y hy z hz h
    obtain ⟨a₁, b₁, rfl⟩ := honly y hy
    obtain ⟨a₂, b₂, rfl⟩ := honly z hz
    have hd : ∀ (u p q : Fin 3 → ℝ) (a b : ℝ), d u (a • p + b • q) = a * d u p + b * d u q :=
      fun u p q a b => by simp [d]; ring
    have hv : ∀ k l : Fin 4, d (v k) (v l) = if k = l then 3 else -1 := fun k l => by
      fin_cases k <;> fin_cases l <;> simp [d, v, tetrahedronCorner] <;> norm_num
    simp only [Prod.mk.injEq, hd, hv, hij, hij.symm, if_true, if_false] at h
    rw [show a₁ = a₂ by linarith [h.1, h.2], show b₁ = b₂ by linarith [h.1, h.2]]
  · rintro z ⟨hz, hzr⟩
    obtain ⟨i', j', hij', hzs⟩ := (hmemC z).1 hz
    obtain ⟨a', b', ha', hb', hab', hqe⟩ := hweight i' j' hij' q (hP z (hrP hzr) i' j' hzs)
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hweight i' j' hij' z hzs
    have hi' : i = i' ∨ i = j' := by
      by_contra! h
      have := (hcomb i' j' hij' a' b' ha' hb' hab').2 i
      rw [← hqe, if_neg h.1, if_neg h.2] at this
      exact hi this
    obtain ⟨k, a, b, ha, hb, hab, hz'⟩ : ∃ k, ∃ a₀ b₀ : ℝ, 0 ≤ a₀ ∧ 0 ≤ b₀ ∧ a₀ + b₀ ≤ 1 ∧
        a • v i' + b • v j' = a₀ • v i + b₀ • v (i.succAbove k) := by
      rcases hi' with rfl | rfl
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij'.symm
        exact ⟨k, a, b, ha, hb, hab, by rw [hk]⟩
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij'
        exact ⟨k, b, a, hb, ha, by linarith, by rw [hk, add_comm]⟩
    rw [hz', mem_closure_iff_seq_limit]
    refine ⟨fun n => (a + (1 / 3 - a) * (1 / 2) ^ (n + 1)) • v i +
      (b + (1 / 3 - b) * (1 / 2) ^ (n + 1)) • v (i.succAbove k),
      fun n => mem_iUnion.2 ⟨k, _, _, ?_, ?_, ?_, rfl⟩, ?_⟩
    all_goals try
      have hp : (0 : ℝ) < (1 / 2) ^ (n + 1) ∧ (1 / 2 : ℝ) ^ (n + 1) ≤ 1 :=
        ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
      nlinarith [mul_nonneg ha (sub_nonneg.2 hp.2), mul_nonneg hb (sub_nonneg.2 hp.2),
        mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hp.2)]
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
    simpa using (((h.const_mul (1 / 3 - a)).const_add a).smul_const (v i)).add
      (((h.const_mul (1 / 3 - b)).const_add b).smul_const (v (i.succAbove k)))

/-- The origin of the crossed octahedron is modelled on none of the five models. -/
theorem not_kind_crossedOctahedron {m : Set (Fin 3 → ℝ)}
    (hm : m = disc ∨ m = tripleLine ∨ m = vertexCone ∨ m = halfDisc ∨ m = tripleLineEnd) :
    ¬IsPLPointOfKind crossedOctahedron m 0 := by
  rintro ⟨f, hf, hf0, hsub, hn⟩
  have hwings : IsCompact tripleLine ∧ IsCompact tripleLineEnd := by
    obtain ⟨⟨T, hT, hs⟩, T', hT', hs'⟩ := isCompactPolyhedron_wings
    exact ⟨hs ▸ isCompact_space_of_finite_faces hT, hs' ▸ isCompact_space_of_finite_faces hT'⟩
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact not_nhds_of_subset_disc subset_rfl (disc_eq_Icc ▸ isCompact_Icc) hf hn
  · exact not_nhds_of_wings hwings.1 hf hf0 hsub hn (Or.inl rfl)
  · exact not_nhds_of_vertexCone hf hf0 hsub hn
  · exact not_nhds_of_subset_disc (fun x hx => hx.1) (halfDisc_eq_Icc ▸ isCompact_Icc) hf hn
  · exact not_nhds_of_wings hwings.2 hf hf0 hsub hn (Or.inr rfl)

end SimplePolyhedronSanity
