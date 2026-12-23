/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.PairSpace.Hausdorff

/-!
# The compactified space of pairs is compact

Near every pair of points of `M` the compactified space is covered by finitely many compact boxes of
coordinates, in which the directions are normalised by their largest entries.

## Main results

* `Manifold.PairSpace.compactSpace`: if `M` is compact, then so is the compactified space.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

universe u

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- A space that is mapped to a compact one, injectively over the image of a dense part, is compact
if it has compact parts over neighbourhoods of all points. -/
theorem compactSpace_of_eventually {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [CompactSpace Y] {f : X → Y} {D : Set Y} (hd : Dense (f ⁻¹' D))
    (hi : InjOn f (f ⁻¹' D))
    (h : ∀ y, ∃ K : Set X, IsCompact K ∧ ∀ᶠ y' in 𝓝 y, y' ∈ D → y' ∈ f '' K) : CompactSpace X := by
  choose K hK hKy using h
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun y => {y' | y' ∈ D → y' ∈ f '' K y})
    fun y _ => hKy y
  have hc : IsCompact (⋃ y ∈ t, K y) := t.isCompact_biUnion fun y _ => hK y
  refine ⟨?_⟩
  convert hc
  refine (eq_univ_of_univ_subset ?_).symm
  rw [← hd.closure_eq]
  refine closure_minimal (fun x hx => ?_) hc.isClosed
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ (f x)))
  obtain ⟨x', hx', hxx⟩ := hxy hx
  have : x' = x := hi (show f x' ∈ D from hxx ▸ hx) hx hxx
  exact mem_biUnion hy (this ▸ hx')

/-- Compact sets of coordinates in finitely many pieces give a compact set of the glued manifold. -/
theorem GluingPieces.exists_isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {P : GluingPieces.{u} H Y} (hP : ∀ i, ContinuousOn (P.param i) (P.dom i))
    {ι : Type*} [Finite ι] {i : ι → P.Index} {B : ι → Set H} (hB : ∀ k, IsCompact (B k))
    (hd : ∀ k, B k ⊆ P.dom (i k)) :
    ∃ K : Set (P.Space I), IsCompact K ∧ ∀ k, P.param (i k) '' B k ⊆ P.desc I hP '' K := by
  refine ⟨⋃ k, P.incl I (i k) '' (Subtype.val ⁻¹' B k), isCompact_iUnion fun k => ?_, fun k => ?_⟩
  · refine IsCompact.image ?_ (continuous_incl (i k))
    refine (Topology.IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 (hB k)
    exact (hd k).trans Subtype.range_val.ge
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨P.incl I (i k) ⟨x, hd k hx⟩, mem_iUnion.2 ⟨k, mem_image_of_mem _ hx⟩, rfl⟩

/-- A direction is bounded by its coordinates. -/
theorem norm_normalVector_le (l : Fin 3) (ε : ℤˣ) (p : E₃) : ‖normalVector l ε p‖ ≤ 1 + ‖p‖ := by
  have h1 := EuclideanSpace.real_norm_sq_eq (normalVector l ε p)
  have h2 := EuclideanSpace.real_norm_sq_eq p
  rw [Fin.sum_univ_succAbove _ l, normalVector_apply_same] at h1
  simp only [normalVector_apply_succAbove, sq (((ε : ℤ) : ℝ)), sign_mul_self] at h1
  rw [Fin.sum_univ_succ] at h2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  nlinarith [norm_nonneg p, sq_nonneg (p 0)]

/-- Polar coordinates with respect to a largest entry are bounded. -/
theorem exists_polarVector_eq (w : E₃) : ∃ (l : Fin 3) (ε : ℤˣ) (p : EuclideanHalfSpace 3),
    polarVector l ε p.1 = w ∧ p.1 0 ≤ ‖w‖ ∧ ‖p.1‖ ≤ ‖w‖ + 2 := by
  obtain ⟨l, hl⟩ := Finite.exists_max fun j => |w j|
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, ((ε : ℤ) : ℝ) * w l = |w l| := by
    rcases le_total 0 (w l) with h | h
    · exact ⟨1, by simp [abs_of_nonneg h]⟩
    · exact ⟨-1, by simp [abs_of_nonpos h]⟩
  have hw : |w l| ≤ ‖w‖ := PiLp.norm_apply_le w l
  have h0 : polarCoords l ε 1 w 0 = |w l| := by rw [polarCoords_apply_zero, one_mul, hε]
  refine ⟨l, ε, ⟨polarCoords l ε 1 w, h0.symm ▸ abs_nonneg _⟩, ?_, h0.trans_le hw, ?_⟩
  · rcases eq_or_ne (w l) 0 with h | h
    · have hw0 : w = 0 := PiLp.ext fun j => abs_nonpos_iff.1 ((hl j).trans (by simp [h]))
      rw [polarVector_eq_zero_iff.2 (by simp [h]), hw0]
    · rw [polarVector_polarCoords h, one_smul]
  · have h1 : ∀ j : Fin 2, polarCoords l ε 1 w j.succ ^ 2 ≤ 1 := fun j => by
      rw [polarCoords_apply_succ, hε, sq_le_one_iff_abs_le_one, abs_div, abs_abs]
      exact div_le_one_of_le₀ (hl _) (abs_nonneg _)
    have h2 := EuclideanSpace.real_norm_sq_eq (polarCoords l ε 1 w)
    rw [Fin.sum_univ_succ, Fin.sum_univ_two, h0] at h2
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [h1 0, h1 1, norm_nonneg w, abs_nonneg (w l)]

/-- Closed bounded sets of coordinates are compact. -/
theorem isCompact_of_norm_le {B : Set PairModel} (hB : IsClosed B) {R : ℝ}
    (h : ∀ x ∈ B, ‖x.1.1‖ ≤ R ∧ ‖x.2.1‖ ≤ R) : IsCompact B :=
  (pairModel.isClosedEmbedding.isCompact_preimage (isCompact_closedBall 0 R)).of_isClosed_subset hB
    fun x hx => mem_closedBall_zero_iff.2 (max_le (h x hx).1 (h x hx).2)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {o : Orientation (𝓡 3) M} {e : E₃ → M} (he : IsEndParametrisation o e)

namespace PairSpace

/-- Compact coordinates near a pair of distinct finite points. -/
theorem exists_isCompact_of_mem_finitePairs {z : M × M} (hz : z ∈ finitePairs e) :
    ∃ K : Set (PairSpace he), IsCompact K ∧ ∀ᶠ z' in 𝓝 z, z' ∈ blowDown he '' K := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E₃ M
  obtain ⟨ℓ, hℓ⟩ := exists_blowDown_inverse he hz
  obtain ⟨N, ⟨hN, hNc⟩, hNℓ⟩ := (compact_basis_nhds z).mem_iff.1 hℓ
  refine ⟨ℓ '' N, hNc.image_of_continuousOn fun y hy =>
    (hNℓ hy).1.continuousAt.continuousWithinAt, ?_⟩
  filter_upwards [hN] with y hy
  exact ⟨ℓ y, mem_image_of_mem ℓ hy, (hNℓ hy).2⟩

omit [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- Vectors near those of a pair of points at a face belong to points near that pair. -/
theorem exists_forall_place_mem {s : PairFace} {φ φ' : OpenPartialHomeomorph M E₃} {O : Set (M × M)}
    (hO : IsOpen O) {z : M × M} (hz : z ∈ O) (h1 : z.1 ∈ φ.source) (h2 : z.2 ∈ φ'.source) {v₀ : E₃}
    (h0 : s.place (0, v₀) = (φ z.1, φ' z.2)) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∀ u v, ‖u‖ ≤ δ → ‖v - v₀‖ ≤ δ → (s.place (u, v)).1 ∈ φ.target ∧
      (s.place (u, v)).2 ∈ φ'.target ∧
        (φ.symm (s.place (u, v)).1, φ'.symm (s.place (u, v)).2) ∈ O := by
  have hc := s.contDiff_place.continuous.tendsto (0, v₀)
  rw [h0] at hc
  have h3 : ∀ᶠ w in 𝓝 (φ z.1, φ' z.2), w.1 ∈ φ.target ∧ w.2 ∈ φ'.target ∧
      (φ.symm w.1, φ'.symm w.2) ∈ O := by
    have t1 := φ.map_source h1
    have t2 := φ'.map_source h2
    refine (continuousAt_fst.eventually (φ.open_target.mem_nhds t1)).and
      ((continuousAt_snd.eventually (φ'.open_target.mem_nhds t2)).and ?_)
    have h4 : ContinuousAt (fun w : E₃ × E₃ => (φ.symm w.1, φ'.symm w.2)) (φ z.1, φ' z.2) :=
      (ContinuousAt.comp_of_eq (φ.continuousAt_symm t1) continuousAt_fst rfl).prodMk
        (ContinuousAt.comp_of_eq (φ'.continuousAt_symm t2) continuousAt_snd rfl)
    refine h4.eventually (hO.mem_nhds ?_)
    show (φ.symm (φ z.1), φ'.symm (φ' z.2)) ∈ O
    rwa [φ.left_inv h1, φ'.left_inv h2]
  obtain ⟨δ, hδ, hδG⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hc.eventually h3)
  refine ⟨min 1 δ, lt_min one_pos hδ, min_le_left _ _, fun u v hu hv => ?_⟩
  have h4 : (u, v) ∈ Metric.closedBall ((0 : E₃), v₀) δ := by
    rw [mem_closedBall_iff_norm, Prod.mk_sub_mk, Prod.norm_mk, sub_zero]
    exact max_le (hu.trans (min_le_right _ _)) (hv.trans (min_le_right _ _))
  exact hδG h4

/-- A compact box of coordinates. -/
def box (δ c : ℝ) (v₀ : E₃) : Set PairModel :=
  {x | (x.1.1 0 ≤ δ / 4 ∧ ‖x.1.1‖ ≤ 3) ∧ ‖x.2.1 - PairPiece.shift c - v₀‖ ≤ δ}

theorem isCompact_box (δ c : ℝ) (v₀ : E₃) : IsCompact (box δ c v₀) := by
  have k1 : Continuous fun x : PairModel => x.1.1 := continuous_subtype_val.comp continuous_fst
  have k2 : Continuous fun x : PairModel => x.2.1 := continuous_subtype_val.comp continuous_snd
  refine isCompact_of_norm_le (((isClosed_le ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp k1)
    continuous_const).inter (isClosed_le k1.norm continuous_const)).inter (isClosed_le
      ((k2.sub continuous_const).sub continuous_const).norm continuous_const))
    (R := 3 + (|δ| + ‖PairPiece.shift c + v₀‖)) fun x hx => ⟨?_, ?_⟩
  · linarith [hx.1.2, norm_nonneg (PairPiece.shift c + v₀), abs_nonneg δ]
  · have : ‖x.2.1‖ ≤ ‖x.2.1 - PairPiece.shift c - v₀‖ + ‖PairPiece.shift c + v₀‖ := by
      refine (norm_add_le _ _).trans' (le_of_eq ?_)
      congr 1
      abel
    linarith [hx.2, le_abs_self δ]

/-- Compact coordinates near a pair that runs together at a face and has a finite point. -/
theorem exists_isCompact_of_single (s : PairFace) (x₀ : M)
    {φ : OpenPartialHomeomorph M E₃ × OpenPartialHomeomorph M E₃}
    (hφ : ∀ l ε c, (.single s x₀ l ε c : PairPiece M).charts he.chart = φ) {O : Set (M × M)}
    (hO : IsOpen O) (hs : ∀ l ε c x, (.single s x₀ l ε c : PairPiece M).pair he.chart x ∈ O →
      (.single s x₀ l ε c : PairPiece M).IsAllowed he.chart x)
    {z : M × M} (hz : z ∈ O) (h1 : z.1 ∈ φ.1.source) (h2 : z.2 ∈ φ.2.source)
    (h0 : (s.unplace (φ.1 z.1, φ.2 z.2)).1 = 0) :
    ∃ K : Set (PairSpace he), IsCompact K ∧ ∀ᶠ z' in 𝓝 z, z' ∈ blowDown he '' K := by
  set v₀ := (s.unplace (φ.1 z.1, φ.2 z.2)).2 with hv₀
  have hpl : s.unplace (φ.1 z.1, φ.2 z.2) = (0, v₀) := Prod.ext h0 rfl
  obtain ⟨δ, hδ, hδ1, hδG⟩ := exists_forall_place_mem (s := s) hO hz h1 h2
    (by rw [← hpl, s.place_unplace])
  have hdom : ∀ (k : Fin 3 × ℤˣ), box δ (‖v₀‖ + 2) v₀ ⊆
      (.single s x₀ k.1 k.2 (‖v₀‖ + 2) : PairPiece M).domain he.chart := by
    intro k x hx
    have h3 : ‖polarVector k.1 k.2 x.1.1‖ ≤ δ := by
      rw [polarVector, norm_smul, Real.norm_eq_abs, abs_of_nonneg x.1.2]
      calc x.1.1 0 * ‖normalVector k.1 k.2 x.1.1‖ ≤ δ / 4 * 4 := by
            refine mul_le_mul hx.1.1 ?_ (norm_nonneg _) (by positivity)
            linarith [norm_normalVector_le k.1 k.2 x.1.1, hx.1.2]
        _ = δ := by ring
    obtain ⟨h4, h5, h6⟩ := hδG _ _ h3 hx.2
    have h7 : 0 < x.2.1 0 := by
      have := (PiLp.norm_apply_le (x.2.1 - PairPiece.shift (‖v₀‖ + 2) - v₀) 0).trans hx.2
      have h8 := PiLp.norm_apply_le v₀ 0
      simp only [PairPiece.shift, PiLp.sub_apply, PiLp.single_apply, if_true,
        Real.norm_eq_abs, abs_le] at this h8
      linarith [this.1, h8.1]
    refine ⟨⟨h7, ?_, ?_⟩, hs _ _ _ _ ?_⟩
    · rw [hφ]
      exact h4
    · rw [hφ]
      exact h5
    · rw [PairPiece.pair, hφ]
      exact h6
  obtain ⟨K, hK, hKp⟩ := GluingPieces.exists_isCompact (P := pairPieces he) (I := pairModel)
    (fun i => (PairPiece.contMDiffOn_pair he.chart_mem_maximalAtlas i).continuousOn)
    (i := fun k : Fin 3 × ℤˣ => .single s x₀ k.1 k.2 (‖v₀‖ + 2))
    (fun _ => isCompact_box δ (‖v₀‖ + 2) v₀) hdom
  have h3 : ContinuousAt (fun z' : M × M => s.unplace (φ.1 z'.1, φ.2 z'.2)) z :=
    (s.contDiff_unplace.continuous.continuousAt).comp
      ((ContinuousAt.comp_of_eq (φ.1.continuousAt h1) continuousAt_fst rfl).prodMk
        (ContinuousAt.comp_of_eq (φ.2.continuousAt h2) continuousAt_snd rfl))
  refine ⟨K, hK, ?_⟩
  filter_upwards [continuousAt_fst.eventually (φ.1.open_source.mem_nhds h1),
    continuousAt_snd.eventually (φ.2.open_source.mem_nhds h2),
    h3.eventually (Metric.closedBall_mem_nhds _ (show 0 < δ / 4 by positivity))] with z' e1 e2 e3
  obtain ⟨u, v, huv⟩ : ∃ u v, s.unplace (φ.1 z'.1, φ.2 z'.2) = (u, v) := ⟨_, _, rfl⟩
  rw [hpl, huv, dist_eq_norm, Prod.mk_sub_mk, Prod.norm_mk, sub_zero, max_le_iff] at e3
  obtain ⟨l, ε, p, hp, hp0, hp1⟩ := exists_polarVector_eq u
  have h4 : 0 ≤ (v + PairPiece.shift (‖v₀‖ + 2)) 0 := by
    have := (PiLp.norm_apply_le (v - v₀) 0).trans e3.2
    have h8 := PiLp.norm_apply_le v₀ 0
    simp only [PairPiece.shift, PiLp.add_apply, PiLp.sub_apply, PiLp.single_apply, if_true,
      Real.norm_eq_abs, abs_le] at this h8 ⊢
    linarith [this.1, h8.1]
  refine hKp (l, ε) ⟨(p, ⟨_, h4⟩), ⟨⟨hp0.trans e3.1, by linarith⟩, ?_⟩, ?_⟩
  · show ‖v + PairPiece.shift (‖v₀‖ + 2) - PairPiece.shift (‖v₀‖ + 2) - v₀‖ ≤ δ
    rw [add_sub_cancel_right]
    linarith [e3.2]
  · show (.single s x₀ l ε (‖v₀‖ + 2) : PairPiece M).pair he.chart _ = z'
    have h5 : (.single s x₀ l ε (‖v₀‖ + 2) : PairPiece M).coords (pairModel (p, ⟨_, h4⟩)) =
        (φ.1 z'.1, φ.2 z'.2) := by
      show s.place (polarVector l ε p.1, v + PairPiece.shift (‖v₀‖ + 2) -
        PairPiece.shift (‖v₀‖ + 2)) = _
      rw [hp, add_sub_cancel_right, ← huv, s.place_unplace]
    rw [PairPiece.pair, hφ, h5]
    exact Prod.ext (φ.1.left_inv e1) (φ.2.left_inv e2)

omit he in
/-- The vector between those two of the two points and infinity that do not run together. -/
def gap : PairFace → E₃ → E₃ → E₃
  | .diagonal, u, v => v + u
  | _, u, v => v - u

theorem gap_smul (s : PairFace) (r : ℝ) (u v : E₃) : gap s (r • u) (r • v) = r • gap s u v := by
  cases s with
  | diagonal => exact (smul_add r v u).symm
  | first => exact (smul_sub r v u).symm
  | second => exact (smul_sub r v u).symm

theorem continuous_gap (s : PairFace) : Continuous fun w : E₃ × E₃ => gap s w.1 w.2 := by
  cases s with
  | diagonal => exact continuous_snd.add continuous_fst
  | first => exact continuous_snd.sub continuous_fst
  | second => exact continuous_snd.sub continuous_fst

/-- Of two points and infinity two are at least as close as any others. -/
theorem exists_place_eq {a b : E₃} (ha : a ≠ 0) (hb : b ≠ 0) : ∃ (s : PairFace) (u v : E₃),
    s.place (u, v) = (a, b) ∧ v ≠ 0 ∧ ‖u‖ ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * ‖gap s u v‖ ∧ ‖v‖ ≤ max ‖a‖ ‖b‖ := by
  have h1 := norm_sub_norm_le b a
  have h2 := norm_sub_norm_le a b
  have h3 := norm_sub_rev a b
  by_cases h4 : ‖b - a‖ ≤ ‖a‖ ∧ ‖b - a‖ ≤ ‖b‖
  · refine ⟨.diagonal, b - a, a, Prod.ext rfl (add_sub_cancel a b), ha, h4.1, ?_, le_max_left _ _⟩
    show ‖a‖ ≤ 2 * ‖a + (b - a)‖
    rw [add_sub_cancel]
    linarith [h4.2]
  by_cases h5 : ‖a‖ ≤ ‖b‖
  · refine ⟨.first, a, b, rfl, hb, h5, ?_, le_max_right _ _⟩
    show ‖b‖ ≤ 2 * ‖b - a‖
    have : ‖a‖ ≤ ‖b - a‖ := by
      by_contra! h
      exact h4 ⟨h.le, h.le.trans h5⟩
    linarith
  · refine ⟨.second, b, a, rfl, ha, le_of_not_ge h5, ?_, le_max_left _ _⟩
    show ‖a‖ ≤ 2 * ‖a - b‖
    have : ‖b‖ ≤ ‖b - a‖ := by
      by_contra! h
      exact h4 ⟨h.le.trans (le_of_not_ge h5), h.le⟩
    linarith

/-- A compact box of coordinates near the pair `(∞, ∞)`. -/
def cornerBox (s : PairFace) (k : Fin 3) (ε' : ℤˣ) (l : Fin 3) (ε : ℤˣ) : Set PairModel :=
  {x | (‖x.1.1‖ ≤ 6 ∧ ‖x.2.1‖ ≤ 3) ∧ x.2.1 0 ≤ 1 / 50 ∧
    1 / 2 ≤ ‖gap s (polarVector l ε x.1.1) (normalVector k ε' x.2.1)‖}

theorem isCompact_cornerBox (s : PairFace) (k : Fin 3) (ε' : ℤˣ) (l : Fin 3) (ε : ℤˣ) :
    IsCompact (cornerBox s k ε' l ε) := by
  have k1 : Continuous fun x : PairModel => x.1.1 := continuous_subtype_val.comp continuous_fst
  have k2 : Continuous fun x : PairModel => x.2.1 := continuous_subtype_val.comp continuous_snd
  have k3 : IsClosed {x : PairModel |
      1 / 2 ≤ ‖gap s (polarVector l ε x.1.1) (normalVector k ε' x.2.1)‖} :=
    isClosed_le continuous_const ((continuous_gap s).comp
      (((contDiff_polarVector l ε).continuous.comp k1).prodMk
        ((contDiff_normalVector k ε').continuous.comp k2))).norm
  exact isCompact_of_norm_le (((isClosed_le k1.norm continuous_const).inter
    (isClosed_le k2.norm continuous_const)).inter
      ((isClosed_le ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp k2) continuous_const).inter
        k3)) (R := 6) fun x hx => ⟨hx.1.1, by linarith [hx.1.2]⟩

theorem norm_place_le (s : PairFace) (u v : E₃) :
    ‖(s.place (u, v)).1‖ ≤ ‖u‖ + ‖v‖ ∧ ‖(s.place (u, v)).2‖ ≤ ‖u‖ + ‖v‖ := by
  have h1 := norm_nonneg u
  have h2 := norm_nonneg v
  cases s with
  | diagonal => exact ⟨le_add_of_nonneg_left h1, (norm_add_le v u).trans_eq (add_comm _ _)⟩
  | first => exact ⟨le_add_of_nonneg_right h2, le_add_of_nonneg_left h1⟩
  | second => exact ⟨le_add_of_nonneg_left h1, le_add_of_nonneg_right h2⟩

omit [T2Space M] in
theorem cornerBox_subset (s : PairFace) (k : Fin 3) (ε' : ℤˣ) (l : Fin 3) (ε : ℤˣ) :
    cornerBox s k ε' l ε ⊆ (.double s k ε' l ε : PairPiece M).domain he.chart := by
  intro x hx
  have h1 : ‖polarVector l ε x.1.1‖ ≤ 42 := by
    rw [polarVector, norm_smul]
    refine (mul_le_mul ((PiLp.norm_apply_le x.1.1 0).trans hx.1.1) ((norm_normalVector_le l ε
      x.1.1).trans (add_le_add_right hx.1.1 1)) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h2 : ‖normalVector k ε' x.2.1‖ ≤ 4 := by
    linarith [norm_normalVector_le k ε' x.2.1, hx.1.2]
  have h3 : ‖x.2.1 0 • polarVector l ε x.1.1‖ + ‖polarVector k ε' x.2.1‖ < 1 := by
    rw [polarVector.eq_def k, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg x.2.2,
      ← mul_add]
    exact (mul_le_mul hx.2.1 (add_le_add h1 h2) (by positivity) (by norm_num)).trans_lt
      (by norm_num)
  obtain ⟨h4, h5⟩ := norm_place_le s (x.2.1 0 • polarVector l ε x.1.1) (polarVector k ε' x.2.1)
  have h6 : gap s (polarVector l ε x.1.1) (normalVector k ε' x.2.1) ≠ 0 := fun h => by
    have := hx.2.2
    rw [h, norm_zero] at this
    norm_num at this
  refine ⟨⟨trivial, mem_ball_zero_iff.2 (h4.trans_lt h3), mem_ball_zero_iff.2 (h5.trans_lt h3)⟩, ?_⟩
  cases s with
  | diagonal => exact h6
  | first => exact sub_ne_zero.1 h6
  | second => exact sub_ne_zero.1 h6

/-- Compact coordinates near the pair `(∞, ∞)`. -/
theorem exists_isCompact_of_double : ∃ K : Set (PairSpace he), IsCompact K ∧
    ∀ᶠ z' in 𝓝 (e 0, e 0), z' ∈ finitePairs e → z' ∈ blowDown he '' K := by
  have : Finite PairFace := Finite.of_surjective ![.diagonal, .first, .second] <| by
    rintro (_ | _ | _)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  obtain ⟨K, hK, hKp⟩ := GluingPieces.exists_isCompact (P := pairPieces he) (I := pairModel)
    (fun i => (PairPiece.contMDiffOn_pair he.chart_mem_maximalAtlas i).continuousOn)
    (i := fun k : PairFace × (Fin 3 × ℤˣ) × Fin 3 × ℤˣ =>
      .double k.1 k.2.1.1 k.2.1.2 k.2.2.1 k.2.2.2)
    (fun _ => isCompact_cornerBox _ _ _ _ _) fun _ => cornerBox_subset he _ _ _ _ _
  refine ⟨K, hK, ?_⟩
  have h0 : he.chart (e 0) = 0 := he.chart.right_inv he.zero_mem_chart_target
  have hs : e 0 ∈ he.chart.source := he.chart.map_target he.zero_mem_chart_target
  have hb : Metric.ball (0 : E₃) (1 / 50) ∈ 𝓝 (he.chart (e 0)) := by
    rw [h0]
    exact Metric.ball_mem_nhds _ (by norm_num)
  have h1 : ∀ᶠ y in 𝓝 (e 0), y ∈ he.chart.source ∧ ‖he.chart y‖ < 1 / 50 :=
    Filter.Eventually.and (he.chart.open_source.mem_nhds hs)
      (((he.chart.continuousAt hs).eventually hb).mono fun _ h => mem_ball_zero_iff.1 h)
  filter_upwards [continuousAt_fst.eventually h1, continuousAt_snd.eventually h1] with z' h2 h3 hz
  have hne : ∀ {y}, y ∈ he.chart.source → y ≠ e 0 → he.chart y ≠ 0 := fun {y} hy hy0 h => hy0 <|
    he.chart.injOn hy hs (h.trans h0.symm)
  obtain ⟨s, u, v, huv, hv, huv', hg, hv'⟩ := exists_place_eq (hne h2.1 hz.2.1) (hne h3.1 hz.2.2)
  have hv1 : ‖v‖ ≤ 1 / 50 := hv'.trans (max_le h2.2.le h3.2.le)
  obtain ⟨k, ε', p, hp, hp0, hp1⟩ := exists_polarVector_eq v
  have hq : 0 < p.1 0 := lt_of_le_of_ne p.2 fun h => hv (by rw [← hp, polarVector, ← h, zero_smul])
  obtain ⟨l, ε, p', hp', hp0', hp1'⟩ := exists_polarVector_eq ((p.1 0)⁻¹ • u)
  have hpv : p.1 0 • normalVector k ε' p.1 = v := hp
  have hpu : p.1 0 • polarVector l ε p'.1 = u := by rw [hp', smul_inv_smul₀ hq.ne']
  refine hKp (s, (k, ε'), l, ε) ⟨(p', p), ⟨⟨?_, by linarith⟩, hp0.trans hv1, ?_⟩, ?_⟩
  · have h4 : ‖(p.1 0)⁻¹ • u‖ ≤ 4 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hq.le, inv_mul_le_iff₀ hq]
      refine huv'.trans ?_
      rw [← hpv, norm_smul, Real.norm_of_nonneg hq.le]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_normalVector_le k ε' p.1]) hq.le
    linarith
  · have h4 : ‖gap s u v‖ = p.1 0 * ‖gap s (polarVector l ε p'.1) (normalVector k ε' p.1)‖ := by
      rw [← hpv, ← hpu, gap_smul, norm_smul, Real.norm_of_nonneg hq.le]
    rw [h4] at hg
    refine le_of_mul_le_mul_left ?_ hq
    linarith [hp0.trans hg]
  · have h4 : (.double s k ε' l ε : PairPiece M).coords (pairModel (p', p)) =
        (he.chart z'.1, he.chart z'.2) := by
      rw [← huv, ← hpu]
      exact congrArg (fun w => s.place (_, w)) hp
    show (.double s k ε' l ε : PairPiece M).pair he.chart (p', p) = z'
    rw [PairPiece.pair, h4]
    exact Prod.ext (he.chart.left_inv h2.1) (he.chart.left_inv h3.1)

/-- **The compactified space of pairs is compact** if the three-manifold is. -/
instance compactSpace [CompactSpace M] : CompactSpace (PairSpace he) := by
  have h0 : he.chart (e 0) = 0 := he.chart.right_inv he.zero_mem_chart_target
  have hs : e 0 ∈ he.chart.source := he.chart.map_target he.zero_mem_chart_target
  have o1 : IsOpen {z : M × M | z.1 ≠ e 0} := isOpen_ne_fun continuous_fst continuous_const
  have o2 : IsOpen {z : M × M | z.2 ≠ e 0} := isOpen_ne_fun continuous_snd continuous_const
  have o3 : IsOpen {z : M × M | z.1 ≠ z.2} := isOpen_ne_fun continuous_fst continuous_snd
  refine compactSpace_of_eventually (dense_blowDown_preimage he) (injOn_blowDown he) fun z => ?_
  suffices h : ¬z = (e 0, e 0) → ∃ K : Set (PairSpace he), IsCompact K ∧
      ∀ᶠ z' in 𝓝 z, z' ∈ blowDown he '' K by
    rcases eq_or_ne z (e 0, e 0) with rfl | hz
    · exact exists_isCompact_of_double he
    · obtain ⟨K, hK, h⟩ := h hz
      exact ⟨K, hK, h.mono fun _ h _ => h⟩
  intro hz
  by_cases h1 : z.1 = e 0
  · have h2 : z.2 ≠ e 0 := fun h => hz (Prod.ext h1 h)
    exact exists_isCompact_of_single he .first z.2 (φ := (he.chart, chartAt E₃ z.2))
      (fun _ _ _ => rfl) (o3.inter o2) (fun _ _ _ _ h => h) ⟨fun h => h2 (h ▸ h1), h2⟩ (h1 ▸ hs)
      (mem_chart_source _ _) (by rw [h1]; exact h0)
  by_cases h2 : z.2 = e 0
  · exact exists_isCompact_of_single he .second z.1 (φ := (chartAt E₃ z.1, he.chart))
      (fun _ _ _ => rfl) (o3.inter o1) (fun _ _ _ _ h => h) ⟨fun h => h1 (h.trans h2), h1⟩
      (mem_chart_source _ _) (h2 ▸ hs) (by rw [h2]; exact h0)
  by_cases h3 : z.1 = z.2
  · exact exists_isCompact_of_single he .diagonal z.1 (φ := (chartAt E₃ z.1, chartAt E₃ z.1))
      (fun _ _ _ => rfl) (o1.inter o2) (fun _ _ _ _ h => h) ⟨h1, h2⟩ (mem_chart_source _ _)
      (h3 ▸ mem_chart_source _ _) (by rw [← h3]; exact sub_self _)
  · exact exists_isCompact_of_mem_finitePairs he ⟨h3, h1, h2⟩

end PairSpace

end Manifold
