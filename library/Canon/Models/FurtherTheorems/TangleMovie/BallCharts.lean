/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KhovanovRozansky.FlatStrip
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Models.FurtherTheorems.TangleMovie.BallTangle

/-!
# Charts of the surface of a tangle cobordism

The surface of a tangle cobordism in a box is locally homeomorphic to the plane inside the box, and
to a half-plane at the end points of its tangles.
-/

open Set Filter Topology KhovanovRozansky FurtherTheorems.TangleMovie Knot
open scoped ContDiff

namespace FurtherTheorems.TangleMovieBall

/-- A point of a parametrized surface has arbitrarily small neighbourhoods that are homeomorphic to
the plane. -/
theorem exists_plane_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M U : Set E}
    {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E} {q : ℝ × ℝ}
    (hφ : IsPositiveChart M c V φ) (hq : q ∈ V) (hU : IsOpen U) (hqU : φ q ∈ U) :
    ∃ W ⊆ U, IsOpen W ∧ φ q ∈ W ∧ Nonempty ((M ∩ W : Set _) ≃ₜ ℝ × ℝ) := by
  have h1 : V ∩ φ ⁻¹' U ∈ 𝓝 q := inter_mem (hφ.isOpen.mem_nhds hq)
    ((hφ.differentiableAt hq).continuousAt (hU.mem_nhds hqU))
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 h1
  obtain ⟨W, hW, hWeq⟩ := hφ.exists_isOpen_image (hrU.trans inter_subset_left) Metric.isOpen_ball
  have himg : φ '' Metric.ball q r = M ∩ (W ∩ U) := by
    rw [← inter_assoc, ← hWeq, inter_eq_left.2]
    rintro _ ⟨x, hx, rfl⟩
    exact (hrU hx).2
  let e := OpenPartialHomeomorph.univBall (E := ℝ × ℝ) q r
  have hs : ∀ x, x ∈ e.source := fun x => by simp [e]
  have ht : e.target = Metric.ball q r := OpenPartialHomeomorph.univBall_target q hr
  have he : ∀ x, e x ∈ Metric.ball q r := fun x => ht ▸ e.map_source (hs x)
  have hmem : ∀ x, φ (e x) ∈ M ∩ (W ∩ U) := fun x => himg ▸ ⟨e x, he x, rfl⟩
  have hinj : Function.Injective fun x => φ (e x) := fun x y h =>
    e.injOn (hs x) (hs y) (hφ.injOn (hrU (he x)).1 (hrU (he y)).1 h)
  let F : ℝ × ℝ → (M ∩ (W ∩ U) : Set E) := fun x => ⟨φ (e x), hmem x⟩
  have hF : Function.Bijective F := by
    refine ⟨fun x y h => hinj (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨x, hx, hxy⟩ : (y : E) ∈ φ '' Metric.ball q r := himg.ge y.2
    exact ⟨e.symm x, Subtype.ext ((congrArg φ (e.right_inv (ht ▸ hx))).trans hxy)⟩
  have hcont : Continuous F := (hφ.contDiffOn.continuousOn.comp_continuous
    (OpenPartialHomeomorph.continuous_univBall q r) fun x => (hrU (he x)).1).subtype_mk _
  have hopen : IsOpenMap F := by
    intro O hO
    have h2 : IsOpen (e '' O) := e.isOpen_image_of_subset_source hO fun x _ => hs x
    have h3 : e '' O ⊆ V := by
      rintro _ ⟨x, -, rfl⟩
      exact (hrU (he x)).1
    obtain ⟨W', hW', hWeq'⟩ := hφ.exists_isOpen_image h3 h2
    refine ⟨W', hW', ?_⟩
    ext y
    constructor
    · intro hy
      obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ : (y : E) ∈ φ '' (e '' O) := hWeq' ▸ ⟨y.2.1, hy⟩
      exact ⟨x, hx, Subtype.ext hxy⟩
    · rintro ⟨x, hx, rfl⟩
      exact (hWeq' ▸ ⟨e x, ⟨x, hx, rfl⟩, rfl⟩ : φ (e x) ∈ M ∩ W').2
  refine ⟨W ∩ U, inter_subset_right, hW.inter hU, ?_,
    ⟨((Equiv.ofBijective F hF).toHomeomorphOfContinuousOpen hcont hopen).symm⟩⟩
  exact (himg ▸ ⟨q, Metric.mem_ball_self hr, rfl⟩ : φ q ∈ M ∩ (W ∩ U)).2

/-- The velocity of a curve in a set is in the tangent cone of the set. -/
theorem mem_tangentConeAt_of_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    {γ : ℝ → E} {J : Set ℝ} {s : ℝ} {v : E} (hγ : HasDerivAt γ v s) (hJ : AccPt s (𝓟 J))
    (h : ∀ s ∈ J, γ s ∈ C) : v ∈ tangentConeAt ℝ C (γ s) := by
  have h1 := (hγ.hasFDerivAt.hasFDerivWithinAt (s := J)).mapsTo_tangent_cone
    ((tangentConeAt_eq_univ hJ).ge (mem_univ (1 : ℝ)))
  refine tangentConeAt_mono (image_subset_iff.2 h) ?_
  simpa using h1

theorem accPt_Icc {a b s : ℝ} (hab : a < b) (hs : s ∈ Icc a b) : AccPt s (𝓟 (Icc a b)) :=
  ((uniqueDiffOn_Icc hab) s hs).accPt

/-- The product of a curve with times has two independent tangent vectors. -/
theorem exists_tangents_of_product {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : Set (F × ℝ)} {γ : ℝ → F} {J : Set ℝ} {s a b t : ℝ} (hγ : deriv γ s ≠ 0)
    (hJ : AccPt s (𝓟 J)) (hs : s ∈ J) (hab : a < b) (ht : t ∈ Icc a b)
    (h : ∀ s ∈ J, ∀ τ ∈ Icc a b, (γ s, τ) ∈ C) : ∃ u ∈ tangentConeAt ℝ C (γ s, t),
      ∃ v ∈ tangentConeAt ℝ C (γ s, t), LinearIndependent ℝ ![u, v] := by
  have h1 : HasDerivAt (fun s => (γ s, t)) (deriv γ s, 0) s :=
    (differentiableAt_of_deriv_ne_zero hγ).hasDerivAt.prodMk (hasDerivAt_const s t)
  have h2 : HasDerivAt (fun τ => (γ s, τ)) ((0 : F), (1 : ℝ)) t :=
    (hasDerivAt_const t (γ s)).prodMk (hasDerivAt_id t)
  have h3 := mem_tangentConeAt_of_curve h1 hJ fun s hs => h s hs t ht
  have h4 := mem_tangentConeAt_of_curve h2 (accPt_Icc hab ht) fun τ hτ => h s hs τ hτ
  refine ⟨_, h3, _, h4, ?_⟩
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  obtain ⟨h5, h6⟩ := Prod.ext_iff.1 hxy
  simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_zero, add_zero, zero_add, smul_eq_mul,
    mul_one, mul_zero, Prod.fst_zero, Prod.snd_zero] at h5 h6
  exact ⟨(smul_eq_zero.1 h5).resolve_right hγ, h6⟩

/-- Where a set is an open part of a parametrized surface it has two independent tangent vectors. -/
theorem exists_tangents_of_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M C U : Set E} {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {p : E}
    (hM : ∀ p ∈ M, ∃ V φ, IsPositiveChart M c V φ ∧ p ∈ φ '' V) (hp : p ∈ M) (hU : IsOpen U)
    (hpU : p ∈ U) (hMC : ∀ y ∈ M, y ∈ U → y ∈ C) : ∃ u ∈ tangentConeAt ℝ C p,
      ∃ v ∈ tangentConeAt ℝ C p, LinearIndependent ℝ ![u, v] := by
  obtain ⟨V, φ, hφ, q, hq, rfl⟩ := hM p hp
  have h1 : V ∩ φ ⁻¹' U ∈ 𝓝 q := inter_mem (hφ.isOpen.mem_nhds hq)
    ((hφ.differentiableAt hq).continuousAt (hU.mem_nhds hpU))
  have h2 : ∀ v, fderiv ℝ φ q v ∈ tangentConeAt ℝ C (φ q) := by
    intro v
    have h3 := ((hφ.differentiableAt hq).hasFDerivAt.hasFDerivWithinAt
      (s := V ∩ φ ⁻¹' U)).mapsTo_tangent_cone ((tangentConeAt_of_mem_nhds h1).ge (mem_univ v))
    refine tangentConeAt_mono ?_ h3
    rintro _ ⟨z, hz, rfl⟩
    exact hMC _ (hφ.mapsTo hz.1) hz.2
  refine ⟨_, h2 (1, 0), _, h2 (0, 1), ?_⟩
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  have h3 : (x, y) = (0 : ℝ × ℝ) := hφ.injective_fderiv hq (by
    rw [continuousLinearMap_apply_prodMk, hxy, map_zero])
  exact Prod.ext_iff.1 h3

section Surface

variable {k l k' l' : ℕ}

theorem carrier_subset_closure (T : TangleB k l) :
    T.carrier ⊆ closure (TangleB.openBox T.width T.height) := by
  rw [TangleB.BasicSanity.closure_openBox T.width_pos T.height_pos]
  exact TangleB.BasicSanity.carrier_subset_closedBox k l T

/-- In its closed box a prolonged tangle is the tangle itself. -/
theorem mem_longCarrier_iff {T : TangleB k l} (hT : HasStraightEnds T) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ closure (TangleB.openBox T.width T.height)) : x ∈ longCarrier T ↔ x ∈ T.carrier := by
  constructor
  · intro h
    obtain ⟨i | j, s, rfl⟩ := mem_iUnion.1 h
    · by_cases hs : s ∈ Icc (0 : ℝ) 1
      · exact Or.inl (mem_iUnion.2 ⟨i, s, hs, rfl⟩)
      · obtain ⟨t, ht, d, hd, -, h1⟩ := (hasRays hT).exists_rayPoint i hs
        rw [TangleB.BasicSanity.closure_openBox T.width_pos T.height_pos] at hx
        obtain ⟨-, -, h2, h3⟩ := hx
        have h4 : T.curve (.inl i) s = T.arc i s := rfl
        rw [h4, h1] at h2 h3
        rcases TangleCobordism.rayPoint_height T.height_pos (TangleCobordism.height_of_mem T i ht) d
          with h5 | h5 <;> rw [h5] at h2 h3 <;> linarith
    · exact Or.inr (mem_iUnion.2 ⟨j, s, rfl⟩)
  · rintro (h | h)
    · obtain ⟨i, s, -, rfl⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨.inl i, s, rfl⟩
    · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨.inr j, s, rfl⟩

theorem exists_endPoint {T : TangleB k l} {x : ℝ × ℝ × ℝ} (hx : x ∈ T.carrier)
    (hx' : x ∉ TangleB.openBox T.width T.height) : ∃ e, x = endPoint T e := by
  obtain ⟨i, h | h⟩ := (TangleB.BasicSanity.carrier_diff_openBox k l T).le ⟨hx, hx'⟩
  exacts [⟨.inl i, h⟩, ⟨.inr i, h⟩]

variable {T₀ : TangleB k l} {T₁ : TangleB k' l'} (S : TangleCobordism T₀ T₁)

include S in
theorem straight_bottom : HasStraightEnds T₀ := by
  obtain ⟨δ, hδ, h⟩ := S.bottom'
  exact (h 0 hδ).2.2.1

include S in
theorem straight_top : T₁.width = T₀.width ∧ T₁.height = T₀.height ∧ HasStraightEnds T₁ := by
  obtain ⟨δ, hδ, h⟩ := S.top'
  obtain ⟨h1, h2, h3, -⟩ := h 1 (by linarith)
  exact ⟨h1, h2, h3⟩

/-- Near the start the surface is the first tangle. -/
theorem exists_bottom : ∃ δ > 0, ∀ t < δ, ∀ x ∈ closure (TangleB.openBox T₀.width T₀.height),
    (x, t) ∈ S.carrier ↔ x ∈ T₀.carrier := by
  obtain ⟨δ, hδ, h⟩ := S.bottom'
  exact ⟨δ, hδ, fun t ht x hx => ((h t ht).2.2.2.1 x).trans
    (mem_longCarrier_iff (straight_bottom S) hx)⟩

/-- Near the end the surface is the second tangle. -/
theorem exists_top : ∃ δ > 0, ∀ t > 1 - δ, ∀ x ∈ closure (TangleB.openBox T₀.width T₀.height),
    (x, t) ∈ S.carrier ↔ x ∈ T₁.carrier := by
  obtain ⟨δ, hδ, h⟩ := S.top'
  obtain ⟨hw, hh, hT⟩ := straight_top S
  refine ⟨δ, hδ, fun t ht x hx => ((h t ht).2.2.2.1 x).trans (mem_longCarrier_iff hT ?_)⟩
  rwa [hw, hh]

/-- On the faces of the box the surface has only the end points of the tangles. -/
theorem mem_carrier_iff_endPoint {x : ℝ × ℝ × ℝ}
    (hx : x ∈ closure (TangleB.openBox T₀.width T₀.height))
    (hx' : x ∉ TangleB.openBox T₀.width T₀.height) (t : ℝ) :
    (x, t) ∈ S.carrier ↔ ∃ e, x = endPoint T₀ e := by
  obtain ⟨K, hK, -, h⟩ := S.side'
  rw [h x (fun h => hx' (hK h)), mem_longCarrier_iff (straight_bottom S) hx]
  refine ⟨fun h => exists_endPoint h hx', ?_⟩
  rintro ⟨i | i, rfl⟩
  exacts [Or.inl (mem_iUnion.2 ⟨i, 0, by simp, rfl⟩), Or.inl (mem_iUnion.2 ⟨i, 1, by simp, rfl⟩)]

/-- The parameters of an arc near its end `s₀`, which is `0` for `κ = 1` and `1` for `κ = -1`. -/
def endPiece (s₀ κ ε : ℝ) : Set ℝ := {s | 0 ≤ κ / ε * (s - s₀) ∧ κ / ε * (s - s₀) < 1}

theorem mem_endPiece_iff {s₀ κ ε : ℝ} (hε : 0 < ε) {s : ℝ} :
    s ∈ endPiece s₀ κ ε ↔ 0 ≤ κ * (s - s₀) ∧ κ * (s - s₀) < ε := by
  show 0 ≤ κ / ε * (s - s₀) ∧ κ / ε * (s - s₀) < 1 ↔ _
  rw [div_mul_eq_mul_div, div_lt_one hε, le_div_iff₀ hε, zero_mul]

theorem endPiece_subset {s₀ κ ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hs : s₀ = 0 ∧ κ = 1 ∨ s₀ = 1 ∧ κ = -1) : endPiece s₀ κ ε ⊆ Icc 0 1 := by
  intro s h
  obtain ⟨h1, h2⟩ := (mem_endPiece_iff hε).1 h
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith

theorem accPt_endPiece {s₀ κ ε : ℝ} (hε : 0 < ε) (hs : s₀ = 0 ∧ κ = 1 ∨ s₀ = 1 ∧ κ = -1) :
    AccPt s₀ (𝓟 (endPiece s₀ κ ε)) := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine (accPt_Icc (half_pos hε) (left_mem_Icc.2 (half_pos hε).le)).mono (principal_mono.2
      fun s hs => (mem_endPiece_iff hε).2 ⟨?_, ?_⟩) <;> linarith [hs.1, hs.2]
  · refine (accPt_Icc (sub_lt_self 1 (half_pos hε)) (right_mem_Icc.2
      (sub_lt_self 1 (half_pos hε)).le)).mono (principal_mono.2
        fun s hs => (mem_endPiece_iff hε).2 ⟨?_, ?_⟩) <;> linarith [hs.1, hs.2]

/-- A short piece of an arc at one of its ends is open in the tangle. -/
theorem exists_isOpen_end (T : TangleB k l) (i : Fin k) {s₀ κ ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hs : s₀ = 0 ∧ κ = 1 ∨ s₀ = 1 ∧ κ = -1) : ∃ W, IsOpen W ∧
      T.carrier ∩ W = T.arc i '' endPiece s₀ κ ε := by
  obtain ⟨hE, hr⟩ := TangleB.BasicSanity.isEmbedding_components k l T
  set f := Sum.elim (fun p : Fin k × Icc (0 : ℝ) 1 => T.arc p.1 p.2)
    (fun q : Fin l × AddCircle (1 : ℝ) => (T.circle_periodic q.1).lift q.2)
  have hO : IsOpen (Sum.inl '' {p : Fin k × Icc (0 : ℝ) 1 | p.1 = i ∧ κ * ((p.2 : ℝ) - s₀) < ε} :
      Set ((Fin k × Icc (0 : ℝ) 1) ⊕ (Fin l × AddCircle (1 : ℝ)))) :=
    isOpenMap_inl _ (((isOpen_discrete {i}).preimage continuous_fst).inter
      (isOpen_lt (f := fun p : Fin k × Icc (0 : ℝ) 1 => κ * ((p.2 : ℝ) - s₀)) (by fun_prop)
        continuous_const))
  obtain ⟨W, hW, hWO⟩ := hE.isInducing.isOpen_iff.1 hO
  refine ⟨W, hW, ?_⟩
  rw [← hr, ← image_preimage_eq_range_inter, hWO, image_image]
  ext x
  constructor
  · rintro ⟨⟨i', s⟩, ⟨rfl, h⟩, rfl⟩
    refine ⟨s, (mem_endPiece_iff hε).2 ⟨?_, h⟩, rfl⟩
    have h1 := s.2.1
    have h2 := s.2.2
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  · rintro ⟨s, hs', rfl⟩
    exact ⟨(i, ⟨s, endPiece_subset hε hε1 hs hs'⟩), ⟨rfl, ((mem_endPiece_iff hε).1 hs').2⟩, rfl⟩

theorem exists_endPoint_eq (T : TangleB k l) (e : Fin k ⊕ Fin k) : ∃ i s₀ κ,
    endPoint T e = T.arc i s₀ ∧ (s₀ = 0 ∧ κ = (1 : ℝ) ∨ s₀ = 1 ∧ κ = -1) := by
  rcases e with i | i
  exacts [⟨i, 0, 1, rfl, by simp⟩, ⟨i, 1, -1, rfl, by simp⟩]

/-- Near an end point of the tangles, and at all times, the surface of a cobordism is the product of
a short piece of an arc and the times. -/
theorem exists_end_product (e : Fin k ⊕ Fin k) : ∃ i s₀ κ ε W, 0 < ε ∧ ε ≤ 1 ∧
    endPoint T₀ e = T₀.arc i s₀ ∧ (s₀ = 0 ∧ κ = 1 ∨ s₀ = 1 ∧ κ = -1) ∧ IsOpen W ∧
    ∀ x ∈ closure (TangleB.openBox T₀.width T₀.height), ∀ t,
      (x, t) ∈ S.carrier ∧ x ∈ W ↔ x ∈ T₀.arc i '' endPiece s₀ κ ε := by
  obtain ⟨i, s₀, κ, hi, hs⟩ := exists_endPoint_eq T₀ e
  obtain ⟨K, hK, hKc, h⟩ := S.side'
  have h1 : T₀.arc i s₀ ∈ Kᶜ := by
    rw [← hi]
    exact fun h => (TangleB.BasicSanity.endLines_subset_frontier T₀.width_pos T₀.height_pos
      (endPoint_mem e)).2 (by
        rw [(TangleB.BasicSanity.isOpen_openBox _ _).interior_eq]
        exact hK h)
  obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhds_iff.1
    ((T₀.arc_contDiff i).continuous.continuousAt.preimage_mem_nhds
      (hKc.isClosed.isOpen_compl.mem_nhds h1))
  have hε' : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨W, hW, hWeq⟩ := exists_isOpen_end T₀ i hε' (min_le_right _ _) hs
  refine ⟨i, s₀, κ, min ε 1, W ∩ Kᶜ, hε', min_le_right _ _, hi, hs,
    hW.inter hKc.isClosed.isOpen_compl, fun x hx t => ?_⟩
  rw [← hWeq]
  constructor
  · rintro ⟨h2, h3, h4⟩
    exact ⟨(mem_longCarrier_iff (straight_bottom S) hx).1 ((h x h4 t).1 h2), h3⟩
  · rintro ⟨h2, h3⟩
    have h4 : x ∉ K := by
      obtain ⟨s, hs', rfl⟩ := hWeq.le ⟨h2, h3⟩
      refine hεK ?_
      obtain ⟨h5, h6⟩ := (mem_endPiece_iff hε').1 hs'
      have h7 := min_le_left ε 1
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith
    exact ⟨(h x h4 t).2 ((mem_longCarrier_iff (straight_bottom S) hx).2 h2), h3, h4⟩

theorem arc_mem_closure (T : TangleB k l) (i : Fin k) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    T.arc i s ∈ closure (TangleB.openBox T.width T.height) :=
  carrier_subset_closure T (Or.inl (mem_iUnion.2 ⟨i, s, hs, rfl⟩))

/-- At an end point of the tangles the surface is homeomorphic to a half-plane. -/
theorem exists_side_chart (e : Fin k ⊕ Fin k) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ V : Set ((ℝ × ℝ × ℝ) × ℝ), IsOpen V ∧ (endPoint T₀ e, t) ∈ V ∧
      ∃ h : (S.surface ∩ V : Set _) ≃ₜ ℝ × Ici (0 : ℝ),
        ∀ x, x.1 = (endPoint T₀ e, t) → ((h x).2 : ℝ) = 0 := by
  obtain ⟨i, s₀, κ, ε, W, hε, hε1, hi, hs, hW, h⟩ := exists_end_product S e
  have hJ := endPiece_subset hε hε1 hs
  have hJ0 : s₀ ∈ endPiece s₀ κ ε := by simp [endPiece]
  let f : endPiece s₀ κ ε × Ioo (0 : ℝ) 1 → (ℝ × ℝ × ℝ) × ℝ := Prod.map (fun s => T₀.arc i s) (·)
  have hf : IsEmbedding f := by
    refine IsEmbedding.prodMap ?_ IsEmbedding.subtypeVal
    have h1 : IsEmbedding fun s : Icc (0 : ℝ) 1 => T₀.arc i s :=
      (((T₀.arc_contDiff i).continuous.comp continuous_subtype_val).isClosedEmbedding
        fun s s' he => Subtype.ext (T₀.arc_injective i i s.1 s.2 s'.1 s'.2 he).2).isEmbedding
    exact h1.comp (IsEmbedding.inclusion hJ)
  have hr : S.surface ∩ W ×ˢ Ioo (0 : ℝ) 1 = range f := by
    ext ⟨x, τ⟩
    constructor
    · rintro ⟨⟨h1, h2, -⟩, h3, h4⟩
      obtain ⟨s, hs', rfl⟩ := (h x h2 τ).1 ⟨h1, h3⟩
      exact ⟨(⟨s, hs'⟩, ⟨τ, h4⟩), rfl⟩
    · rintro ⟨⟨⟨s, hs'⟩, ⟨τ', h4⟩⟩, hx⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hx
      have h2 := arc_mem_closure T₀ i (hJ hs')
      obtain ⟨h1, h3⟩ := (h _ h2 τ').2 ⟨s, hs', rfl⟩
      exact ⟨⟨h1, h2, h4.1.le, h4.2.le⟩, h3, h4⟩
  obtain ⟨e'⟩ := FlatStrip.nonempty_homeomorph_Ioo (zero_lt_one (α := ℝ))
  have hk : κ / ε ≠ 0 := div_ne_zero (by rcases hs with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num) hε.ne'
  refine ⟨W ×ˢ Ioo 0 1, hW.prod isOpen_Ioo, ⟨?_, ht⟩, (Homeomorph.setCongr hr).trans
    (hf.toHomeomorph.symm.trans (((FlatStrip.halfOpenHomeomorph (κ / ε) s₀ hk).prodCongr e').trans
      (Homeomorph.prodComm _ _))), fun x hx => ?_⟩
  · rw [hi]
    exact ((h _ (arc_mem_closure T₀ i (hJ hJ0)) t).2 ⟨s₀, hJ0, rfl⟩).2
  · refine FlatStrip.halfOpenHomeomorph_apply_of_eq _ _ hk _ ?_
    have h1 : hf.toHomeomorph.symm (Homeomorph.setCongr hr x) = (⟨s₀, hJ0⟩, ⟨t, ht⟩) := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext (hx.trans (by rw [hi]; rfl))
    exact congrArg (fun p => (p.1 : ℝ)) h1

/-- The product of a tangle with times has two independent tangent vectors at every point. -/
theorem exists_tangents_of_level {T : TangleB k l} {C : Set ((ℝ × ℝ × ℝ) × ℝ)} {a b t : ℝ}
    (hab : a < b) (ht : t ∈ Icc a b) (h : ∀ x ∈ T.carrier, ∀ τ ∈ Icc a b, (x, τ) ∈ C)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ T.carrier) : ∃ u ∈ tangentConeAt ℝ C (x, t),
      ∃ v ∈ tangentConeAt ℝ C (x, t), LinearIndependent ℝ ![u, v] := by
  rcases hx with hx | hx
  · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
    exact exists_tangents_of_product (T.arc_deriv_ne_zero i s hs) (accPt_Icc one_pos hs) hs hab ht
      fun s hs => h _ (Or.inl (mem_iUnion.2 ⟨i, s, hs, rfl⟩))
  · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
    exact exists_tangents_of_product (J := univ) (T.circle_deriv_ne_zero j s)
      ((accPt_Icc (lt_add_one s) (left_mem_Icc.2 (lt_add_one s).le)).mono
        (principal_mono.2 (subset_univ _))) (mem_univ s) hab ht
      fun s _ => h _ (Or.inr (mem_iUnion.2 ⟨j, s, rfl⟩))

/-- The surface of a cobordism has two independent tangent vectors at every point. -/
theorem exists_tangents {p : (ℝ × ℝ × ℝ) × ℝ} (hp : p ∈ S.surface) :
    ∃ u ∈ tangentConeAt ℝ S.surface p, ∃ v ∈ tangentConeAt ℝ S.surface p,
      LinearIndependent ℝ ![u, v] := by
  obtain ⟨x, t⟩ := p
  obtain ⟨hxt, hx, ht⟩ := hp
  by_cases hxb : x ∈ TangleB.openBox T₀.width T₀.height
  · by_cases ht' : t ∈ Ioo (0 : ℝ) 1
    · exact exists_tangents_of_isOpen S.exists_chart' hxt
        ((TangleB.BasicSanity.isOpen_openBox _ _).prod isOpen_Ioo) ⟨hxb, ht'⟩ fun y hy hy' =>
          ⟨hy, subset_closure hy'.1, Ioo_subset_Icc_self hy'.2⟩
    · have ht' : t = 0 ∨ t = 1 := by
        by_contra h
        rw [not_or] at h
        exact ht' ⟨ht.1.lt_of_ne' h.1, ht.2.lt_of_ne h.2⟩
      rcases ht' with rfl | rfl
      · obtain ⟨δ, hδ, h⟩ := exists_bottom S
        exact exists_tangents_of_level (T := T₀) (C := S.surface) (a := 0) (b := min (δ / 2) 1)
          (by positivity) ⟨le_rfl, by positivity⟩ (fun y hy τ hτ =>
            have hy' := carrier_subset_closure T₀ hy
            ⟨(h τ (by linarith [hτ.2, min_le_left (δ / 2) 1]) y hy').2 hy, hy', hτ.1,
              hτ.2.trans (min_le_right _ _)⟩)
          ((h 0 hδ x hx).1 hxt)
      · obtain ⟨δ, hδ, h⟩ := exists_top S
        obtain ⟨hw, hh, -⟩ := straight_top S
        have h1 := carrier_subset_closure T₁
        rw [hw, hh] at h1
        exact exists_tangents_of_level (T := T₁) (C := S.surface) (a := 1 - min (δ / 2) 1)
          (b := 1) (sub_lt_self _ (by positivity)) ⟨sub_le_self _ (by positivity), le_rfl⟩
          (fun y hy τ hτ =>
            ⟨(h τ (by linarith [hτ.1, min_le_left (δ / 2) 1]) y (h1 hy)).2 hy, h1 hy,
              by linarith [hτ.1, min_le_right (δ / 2) 1], hτ.2⟩)
          ((h 1 (by linarith) x hx).1 hxt)
  · obtain ⟨e, rfl⟩ := (mem_carrier_iff_endPoint S hx hxb t).1 hxt
    obtain ⟨i, s₀, κ, ε, W, hε, hε1, hi, hs, hW, h⟩ := exists_end_product S e
    have hJ := endPiece_subset hε hε1 hs
    have hJ0 : s₀ ∈ endPiece s₀ κ ε := by simp [endPiece]
    rw [hi]
    refine exists_tangents_of_product (J := endPiece s₀ κ ε) (T₀.arc_deriv_ne_zero i s₀ (hJ hJ0)) ?_
      hJ0 one_pos ht fun s hs' τ hτ => ?_
    · exact accPt_endPiece hε hs
    · have h2 := arc_mem_closure T₀ i (hJ hs')
      exact ⟨((h _ h2 τ).2 ⟨s, hs', rfl⟩).1, h2, hτ⟩

end Surface

end FurtherTheorems.TangleMovieBall
