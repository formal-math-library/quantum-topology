import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabTangle
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.SlotChart
import Canon.Other.Proofs.Lemmas.Braid.Word.InclusionPure

/-!
# A window with straight strands in a closed braid

A closed word followed by rest has a chart near part of that rest in which its first strands are
the straight slots of a box. A pure word on these strands inserted there is drawn by its strands
in the box, and changes nothing outside.

## Main definitions

* `Canon.BraidWord.windowSystem`: a word followed by a pure word in a unit of time inside rest.

## Main results

* `Canon.BraidWord.isIsotopicMatching_closedLink_windowSystem`
* `Canon.BraidWord.exists_slotWindow`
-/

noncomputable section

open Set Function Topology Real
open scoped Manifold ContDiff

namespace Canon

open StrandSystem
open UnknotTube (V)

namespace StrandSystem

variable {n : ℕ}

/-- A point of a component of the link of a strand system is a point of one of its strands in
the unit of time. -/
theorem mem_range_curve_iff (P : StrandSystem n) {i : Fin P.toLink.numComponents} {x : V} :
    x ∈ range (P.toLink.curve i) ↔
      ∃ p, P.componentOf p = i ∧ ∃ θ ∈ Ico (0 : ℝ) 1, x = sweep θ (P.point p θ) := by
  obtain ⟨c, rfl⟩ := P.componentEquiv.surjective i
  rw [P.curve_componentEquiv]
  have hm : (P.turnCount c : ℝ) ≠ 0 := by exact_mod_cast (P.turnCount_pos c).ne'
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨(P.perm ^ ⌊(P.turnCount c : ℝ) * t⌋) c.out, ?_, Int.fract ((P.turnCount c : ℝ) * t),
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    · rw [← P.componentOf_out]
      exact (P.componentOf_eq_of_sameCycle ⟨_, rfl⟩).symm
    · rw [← P.point_add_intCast, Int.fract_add_floor]
      conv_rhs => rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, sweep_add_int]
      rfl
  · rintro ⟨p, hp, θ, -, rfl⟩
    rw [← P.componentOf_out] at hp
    obtain ⟨k, rfl⟩ : P.perm.SameCycle c.out p :=
      Quotient.exact (s := Equiv.Perm.SameCycle.setoid P.perm)
        (P.componentEquiv.injective hp).symm
    refine ⟨(θ + k) / P.turnCount c, ?_⟩
    rw [sweptCurve, mul_div_cancel₀ _ hm, P.point_add_intCast, sweep_add_int]

end StrandSystem

namespace BraidWord

open BraidGroup
open SlicedTangle (shiftWord)

variable {m N : ℕ}

/-- A word followed, after two units of rest, by a pure word drawn in one unit of time. -/
def windowTrack (u v : BraidWord m) (hv : toPerm (ofWord v) = 1) : Track m where
  perm := (track u).perm
  len := u.length + 3
  point p t := (track u).point p t +
    ((track v).point ((track u).perm p) ((t - (u.length + 2)) * v.length) -
      base ((track u).perm p))
  len_nonneg := by positivity
  contDiff p :=
    ((track u).contDiff p).add ((((track v).contDiff _).comp (by fun_prop)).sub contDiff_const)
  injective t p q h := by
    simp only at h
    rcases le_or_gt t u.length with ht | ht
    · have hs : (t - (u.length + 2)) * (v.length : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
      simp only [(track v).before _ _ hs, sub_self, add_zero] at h
      exact (track u).injective t h
    · simp only [(track u).after _ t ht.le, add_sub_cancel] at h
      exact (track u).perm.injective ((track v).injective _ h)
  before p t ht := by
    have hl : (0 : ℝ) ≤ u.length := Nat.cast_nonneg _
    rw [(track v).before _ _
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)), sub_self, add_zero]
    exact (track u).before p t ht
  after p t ht := by
    rw [(track u).after _ t (show (u.length : ℝ) ≤ t by linarith), (track v).after _ _
      (show (v.length : ℝ) ≤ _ from le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith))]
    simp [track, hv]

/-- The closure of a word followed by a pure word in a unit of time inside six units of rest. -/
def windowSystem (u v : BraidWord m) (hv : toPerm (ofWord v) = 1) : StrandSystem m :=
  (windowTrack u v hv).close (u.length + 6)
    (by show (u.length : ℝ) + 3 ≤ _; linarith) (by positivity)

/-- A word followed by a pure word closes to that window system. -/
theorem isIsotopicMatching_closedLink_windowSystem (u v : BraidWord m)
    (hv : toPerm (ofWord v) = 1) :
    (u ++ v).closedLink.IsIsotopicMatching (windowSystem u v hv).toLink (u ++ v).componentAt
      (windowSystem u v hv).componentOf := by
  have hu : (0 : ℝ) ≤ u.length := Nat.cast_nonneg _
  have hl : (0 : ℝ) ≤ v.length := Nat.cast_nonneg _
  set K : ℝ := u.length + v.length + 6 with hK
  have hKpos : 0 < K := by positivity
  have hperm : (track v).perm = 1 := by simp [track, hv]
  refine (isIsotopicMatching_closedLink_close (u ++ v)
    (T := (track u).appendAt (track v) u.length le_rfl) (track_append_perm u v).symm
    (fun p t => (track_append_point u v p t).symm) (L := K)
    (by show (u.length : ℝ) + v.length ≤ K; linarith)
    (by simp only [track, List.length_append, Nat.cast_add]; linarith) hKpos).trans ?_
  refine Link.IsIsotopicMatching.trans ?_ ((windowTrack u v hv).isIsotopicMatching_close
    (L := K) (by show (u.length : ℝ) + 3 ≤ K; linarith) hKpos
    (L' := u.length + 6) (by show (u.length : ℝ) + 3 ≤ _; linarith) (by positivity))
  refine Track.isIsotopicMatching_close_of_family (fun s p t => (track u).point p (t * K) +
    ((track v).point ((track u).perm p)
      ((t * K - (u.length + 2 * s)) * ((1 - s) + s * v.length)) - base ((track u).perm p)))
    (fun p => (((track u).contDiff p).comp (by fun_prop)).add
      ((((track v).contDiff _).comp (by fun_prop)).sub contDiff_const))
    (fun s hs p t ht => ?_) (fun s hs p t ht => ?_) (fun s hs t p q h => ?_) (fun p t => ?_)
    fun p t => ?_
  · have ht' : t * K ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht hKpos.le
    rw [(track u).before _ _ ht', (track v).before _ _ (mul_nonpos_of_nonpos_of_nonneg
      (by linarith [hs.1]) (by nlinarith [hs.1, hs.2])), sub_self, add_zero]
  · have ht' : K ≤ t * K := le_mul_of_one_le_left hKpos.le ht
    rw [(track u).after _ _ (show (u.length : ℝ) ≤ _ by linarith),
      (track v).after _ _ (show (v.length : ℝ) ≤ _ from ?_), add_sub_cancel]
    · rfl
    · rcases Nat.eq_zero_or_pos v.length with h0 | h0
      · rw [h0, Nat.cast_zero]
        exact mul_nonneg (by linarith [hs.2]) (by nlinarith [hs.1, hs.2])
      · have h1 : (1 : ℝ) ≤ v.length := by exact_mod_cast h0
        calc (v.length : ℝ) ≤ (v.length + 4) * 1 := by linarith
          _ ≤ _ := mul_le_mul (by linarith [hs.2]) (by nlinarith [hs.1, hs.2]) zero_le_one
            (by linarith [hs.2])
  · simp only at h
    rcases le_or_gt (t * K) u.length with ht | ht
    · have hs' : (t * K - (u.length + 2 * s)) * ((1 - s) + s * v.length) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [hs.1]) (by nlinarith [hs.1, hs.2])
      simp only [(track v).before _ _ hs', sub_self, add_zero] at h
      exact (track u).injective _ h
    · simp only [(track u).after _ _ ht.le, add_sub_cancel] at h
      exact (track u).perm.injective ((track v).injective _ h)
  · simp [Track.appendAt]
  · simp [windowTrack]

/-- Over the first positions a word read on more strands draws its own strands. -/
theorem track_shiftWord_zero_castLE (h : N ≤ m) (w : BraidWord N) (q : Fin N) (t : ℝ) :
    (track (shiftWord 0 (show 0 + N ≤ m by omega) w)).point (Fin.castLE h q) t =
      (track w).point q t := by
  rw [track_shiftWord_point, dif_pos ⟨Nat.zero_le _, by simp⟩]
  simp [toBlock]

/-- Over the later positions a word read on more strands rests. -/
theorem track_shiftWord_zero_of_le (h : N ≤ m) (w : BraidWord N) {p : Fin m} (hp : N ≤ (p : ℕ))
    (t : ℝ) : (track (shiftWord 0 (show 0 + N ≤ m by omega) w)).point p t = base p := by
  rw [track_shiftWord_point, dif_neg]
  omega

/-- A word read on more strands is pure with it. -/
theorem toPerm_ofWord_shiftWord_zero (h : N ≤ m) {w : BraidWord N}
    (hw : toPerm (ofWord w) = 1) :
    toPerm (ofWord (shiftWord 0 (show 0 + N ≤ m by omega) w)) = 1 := by
  rw [shiftWord, ofWord_map_inclusion h w (fun i => ⟨0 + i, by omega⟩) fun i => Nat.zero_add _]
  exact toPerm_inclusion h _ hw

/-- Coordinates in the rest after a word: the abscissa squashed by `g` into the place of the first
positions, the height running back in time from three units after the word. -/
def windowMap (u : BraidWord m) (g : ℝ → ℝ) (x : V) : V :=
  YGraphModel.slotMap 0 (u.length + 3) (u.length + 6) !₂[g (x 0), -x 1, -x 2]

/-- The coordinates are a positive embedding of three units of height and some room. -/
theorem isPositiveEmbeddingOn_windowMap (u : BraidWord m) {g : ℝ → ℝ} (cg : ContDiff ℝ ∞ g)
    (hg : ∀ t, ∃ d, 0 < d ∧ HasDerivAt g d t) :
    Clasper.IsPositiveEmbeddingOn (standardOrientation 3) {x | x 2 ∈ Ioo (-2 : ℝ) 3}
      (windowMap u g) := by
  have hu : (0 : ℝ) ≤ u.length := Nat.cast_nonneg _
  let A : V → V := fun x => !₂[g (x 0), -x 1, -x 2]
  have c := fun i : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := ∞)
  have cA : ContDiff ℝ ∞ A := contDiff_euclidean.2 fun i => by
    fin_cases i
    exacts [cg.comp (c 0), (c 1).neg, (c 2).neg]
  refine Clasper.isPositiveEmbeddingOn_of_det_pos
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun x : V => x 2))
    ((YGraphModel.contDiff_slotMap _ _ _).comp cA).contDiffOn (fun x hx y hy e => ?_)
    fun x _ => ?_
  · have hmem : ∀ z : V, z 2 ∈ Ioo (-2 : ℝ) 3 →
        ((u.length : ℝ) + 3 + -z 2) / (u.length + 6) ∈ Ico (0 : ℝ) 1 := fun z hz =>
      ⟨div_nonneg (by linarith [hz.2]) (by positivity),
        (div_lt_one (by positivity)).2 (by linarith [hz.1])⟩
    obtain ⟨hθ, hv⟩ :=
        YGraphModel.sweep_eq_of_mem (θ := ((u.length : ℝ) + 3 + -x 2) / (u.length + 6))
      (θ' := ((u.length : ℝ) + 3 + -y 2) / (u.length + 6)) (hmem x hx) (hmem y hy)
      (by simpa [windowMap, YGraphModel.slotMap] using e)
    rw [div_left_inj' (by positivity), add_right_inj, neg_inj] at hθ
    simp [toBlock] at hv
    ext i
    fin_cases i
    exacts [(SplitModel.strictMono_of_exists_hasDerivAt hg).injective hv.1, hv.2, hθ]
  · obtain ⟨D, hD, hDpos⟩ := YGraphModel.exists_hasFDerivAt_slotMap 0 ((u.length : ℝ) + 3)
      (show (0 : ℝ) < u.length + 6 by positivity) (A x)
    obtain ⟨d, hd0, hd⟩ := hg (x 0)
    have hA := ((cA.differentiable (by simp)) x).hasFDerivAt
    refine ⟨D.comp (fderiv ℝ A x), hD.comp x hA, ?_⟩
    show 0 < LinearMap.det (D.toLinearMap ∘ₗ (fderiv ℝ A x).toLinearMap)
    rw [LinearMap.det_comp]
    refine mul_pos hDpos ?_
    have key : ∀ v : V, fderiv ℝ A x v = !₂[d * v 0, -v 1, -v 2] := by
      intro v
      have hl : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hAd := hA.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
      have hco : ∀ i, HasDerivAt (fun s : ℝ => (x + s • v) i) (v i) 0 := fun i =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hl
      ext i
      refine ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hAd).unique ?_
      fin_cases i
      · exact hd.comp_of_eq (0 : ℝ) (hco 0) (by simp)
      · exact (hco 1).neg
      · exact (hco 2).neg
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, key, hd0]

section

variable (h : N ≤ m) (u : BraidWord m) {g : ℝ → ℝ}

/-- At the times of the box the strands in the first positions are in it and the others are
beside it; at other times none is in it. -/
theorem windowSystem_point_cases (w : BraidWord N) (hw : toPerm (ofWord w) = 1)
    (hfix : ∀ t : ℝ, 1 ≤ t → t ≤ N → g t = t) (p : Fin m) {θ : ℝ} (hθ : θ ∈ Ico (0 : ℝ) 1) :
    (∃ q : Fin N, (track u).perm p = Fin.castLE h q ∧
      ∃ z ∈ Icc (-1 : ℝ) 2, θ * (u.length + 6) = u.length + 3 - z ∧
        sweep θ ((windowSystem u _ (toPerm_ofWord_shiftWord_zero h hw)).point p θ) =
          windowMap u g (strand w q z)) ∨
    ((windowSystem u _ (toPerm_ofWord_shiftWord_zero h hw)).point p θ =
        (track u).point p (θ * (u.length + 6)) ∧
      (θ * (u.length + 6) ∈ Icc ((u.length : ℝ) + 1) (u.length + 4) →
        N ≤ ((track u).perm p : ℕ))) := by
  have hu : (0 : ℝ) ≤ u.length := Nat.cast_nonneg _
  set v := shiftWord 0 (show 0 + N ≤ m by omega) w with hvdef
  have hlen : v.length = w.length := List.length_map _
  set s := θ * (u.length + 6 : ℝ)
  have hP : (windowSystem u v (toPerm_ofWord_shiftWord_zero h hw)).point p θ =
      (track u).point p s + ((track v).point ((track u).perm p)
        ((s - (u.length + 2)) * v.length) - base ((track u).perm p)) := by
    simp [windowSystem, Track.close, repeatPoint, windowTrack, Int.floor_eq_zero_iff.2 hθ,
      Int.fract_eq_self.2 hθ, s, v]
  rw [hP]
  by_cases hs : s ∈ Icc ((u.length : ℝ) + 1) (u.length + 4)
  · rcases lt_or_ge ((track u).perm p : ℕ) N with hq | hq
    · set q : Fin N := ⟨_, hq⟩
      have hqp : (track u).perm p = Fin.castLE h q := Fin.ext rfl
      refine .inl ⟨q, hqp, u.length + 3 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by ring, ?_⟩
      rw [(track u).after p s (show (u.length : ℝ) ≤ s by linarith [hs.1]), add_sub_cancel, hqp,
        track_shiftWord_zero_castLE h]
      have hr : (w.length : ℝ) * (1 - (u.length + 3 - s)) = (s - (u.length + 2)) * v.length := by
        rw [hlen]; ring
      obtain ⟨⟨hx₁, hx₂⟩, -⟩ := strand_mem_box w q ((s - (u.length + 2)) * v.length)
      simp [windowMap, YGraphModel.slotMap, strand, hr, hfix _ hx₁ hx₂, track, toBlock,
        show s / (u.length + 6 : ℝ) = θ from mul_div_cancel_right₀ _ (by positivity)]
    · refine .inr ⟨?_, fun _ => hq⟩
      rw [track_shiftWord_zero_of_le h w hq, sub_self, add_zero]
  · refine .inr ⟨?_, fun hm => absurd hm hs⟩
    rcases not_and_or.1 hs with hs | hs
    · rw [(track v).before _ _ (mul_nonpos_of_nonpos_of_nonneg
        (by linarith [not_le.1 hs]) (Nat.cast_nonneg _)), sub_self, add_zero]
    · rw [(track v).after _ _ (show (v.length : ℝ) ≤ _ from
        le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [not_le.1 hs]))]
      simp [track, toPerm_ofWord_shiftWord_zero h hw, v]

variable (hfix : ∀ t : ℝ, 1 ≤ t → t ≤ N → g t = t)
include hfix

/-- The window of the box is crossed in the strands of the inserted word. -/
theorem range_inter_windowMap (hg : ∀ t, g t < (N : ℝ) + 1)
    (w : BraidWord N) (hw : toPerm (ofWord w) = 1)
    (i : Fin (windowSystem u _ (toPerm_ofWord_shiftWord_zero h hw)).toLink.numComponents) :
    range ((windowSystem u _ (toPerm_ofWord_shiftWord_zero h hw)).toLink.curve i) ∩
        windowMap u g '' SlabTangle.slotBox N =
      windowMap u g '' ⋃ q,
          ⋃ (_ : (windowSystem u _ (toPerm_ofWord_shiftWord_zero h hw)).componentOf
        (Fin.castLE h q) = i), strand w q '' Icc (-1) 2 := by
  have hu : (0 : ℝ) ≤ u.length := Nat.cast_nonneg _
  set P := windowSystem u _ (toPerm_ofWord_shiftWord_zero h hw)
  have hcomp : ∀ {p : Fin m} {q : Fin N}, (track u).perm p = Fin.castLE h q →
      P.componentOf (Fin.castLE h q) = P.componentOf p := fun {p q} e =>
    P.componentOf_eq_of_sameCycle (e ▸ (Equiv.Perm.SameCycle.refl _ _).apply_left)
  ext x
  constructor
  · rintro ⟨hx, y, hy, rfl⟩
    obtain ⟨p, rfl, θ, hθ, hx⟩ := P.mem_range_curve_iff.1 hx
    rcases windowSystem_point_cases h u w hw hfix p hθ with ⟨q, hq, z, hz, -, e⟩ | ⟨e, hout⟩
    · exact ⟨strand w q z, mem_iUnion₂.2 ⟨q, hcomp hq, mem_image_of_mem _ hz⟩,
        (hx.trans e).symm⟩
    exfalso
    have hθy : ((u.length : ℝ) + 3 + -y 2) / (u.length + 6) ∈ Ico (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hy.2.2.2]) (by positivity),
        (div_lt_one (by positivity)).2 (by linarith [hy.2.2.1])⟩
    obtain ⟨e₁, e₂⟩ := YGraphModel.sweep_eq_of_mem hθy hθ
      (v := (g (y 0), -y 1)) (by simpa [windowMap, YGraphModel.slotMap, toBlock] using hx)
    rw [div_eq_iff (by positivity)] at e₁
    have hm : θ * (u.length + 6 : ℝ) ∈ Icc ((u.length : ℝ) + 1) (u.length + 4) :=
      ⟨by linarith [hy.2.2.2], by linarith [hy.2.2.1]⟩
    rw [e, (track u).after p _ (show (u.length : ℝ) ≤ _ by linarith [hm.1])] at e₂
    have := congrArg Prod.fst e₂
    simp [base] at this
    have : (N : ℝ) ≤ ((track u).perm p : ℕ) := by exact_mod_cast hout hm
    linarith [hg (y 0)]
  · rintro ⟨_, hy, rfl⟩
    obtain ⟨q, rfl, z, hz, rfl⟩ := mem_iUnion₂.1 hy
    obtain ⟨⟨hx₁, hx₂⟩, hy'⟩ := strand_mem_box w q (w.length * (1 - z))
    refine ⟨?_, _, ?_, rfl⟩
    swap
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> simp [strand] <;>
        first | linarith [abs_le.1 hy'] | exact hz
    obtain ⟨p, hp⟩ := (track u).perm.surjective (Fin.castLE h q)
    set θ := ((u.length : ℝ) + 3 - z) / (u.length + 6)
    have hθ : θ ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hz.2]) (by positivity),
      (div_lt_one (by positivity)).2 (by linarith [hz.1])⟩
    have hθK : θ * (u.length + 6 : ℝ) = u.length + 3 - z := div_mul_cancel₀ _ (by positivity)
    refine P.mem_range_curve_iff.2 ⟨p, (hcomp hp).symm, θ, hθ, ?_⟩
    rcases windowSystem_point_cases h u w hw hfix p hθ with ⟨q', hq', z', -, hz', e⟩ | ⟨-, hout⟩
    · obtain rfl : q = q' := Fin.castLE_injective h (hp.symm.trans hq')
      obtain rfl : z' = z := by linarith
      exact e.symm
    · exact absurd (hout (hθK ▸ ⟨by linarith [hz.2], by linarith [hz.1]⟩))
        (not_le.2 (by simp [hp]))

/-- Outside the box the inserted word changes nothing. -/
theorem range_diff_windowMap_subset (w w' : BraidWord N) (hw : toPerm (ofWord w) = 1)
    (hw' : toPerm (ofWord w') = 1)
    (i : Fin (windowSystem u _ (toPerm_ofWord_shiftWord_zero h hw)).toLink.numComponents) :
    range ((windowSystem u _ (toPerm_ofWord_shiftWord_zero h hw)).toLink.curve i) \
        windowMap u g '' SlabTangle.slotBox N ⊆
      range ((windowSystem u _ (toPerm_ofWord_shiftWord_zero h hw')).toLink.curve i) := by
  rintro x ⟨hx, hxb⟩
  obtain ⟨p, hp, θ, hθ, rfl⟩ := StrandSystem.mem_range_curve_iff _ |>.1 hx
  refine StrandSystem.mem_range_curve_iff _ |>.2 ⟨p, hp, θ, hθ, ?_⟩
  rcases windowSystem_point_cases h u w hw hfix p hθ with ⟨q, -, z, hz, -, e⟩ | ⟨e, hout⟩
  · obtain ⟨⟨hx₁, hx₂⟩, hy'⟩ := strand_mem_box w q (w.length * (1 - z))
    refine absurd ⟨_, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, e.symm⟩ hxb <;> simp [strand] <;>
      first | linarith [abs_le.1 hy'] | exact hz
  rcases windowSystem_point_cases h u w' hw' hfix p hθ with ⟨q, hq, z, hz, hz', -⟩ | ⟨e', -⟩
  · exact absurd (hout (hz' ▸ ⟨by linarith [hz.2], by linarith [hz.1]⟩))
      (not_le.2 (by simp [hq]))
  · rw [e, e']

end

/-- A closed word has a window crossed in straight slots by its first strands: inserting a pure
word on them puts its strands in the box and changes nothing outside. -/
theorem exists_slotWindow (h : N ≤ m) (u : BraidWord m) (w : BraidWord N)
    (hw : toPerm (ofWord w) = 1) :
    ∃ (L L' : Link) (f : Fin m → Fin L.numComponents)
      (c : Fin L.numComponents ≃ Fin L'.numComponents) (e : V → V) (U : Set V),
      IsOpen U ∧ SlabTangle.slotBox N ⊆ U ∧
      Clasper.IsPositiveEmbeddingOn (standardOrientation 3) U e ∧
      u.closedLink.IsIsotopicMatching L u.componentAt f ∧
      (∃ v : BraidWord m, ofWord v = ofWord u * inclusion h (ofWord w) ∧
        v.closedLink.IsIsotopicMatching L' v.componentAt (c ∘ f)) ∧
      ∀ i, range (L.curve i) ∩ e '' SlabTangle.slotBox N =
          e '' (⋃ p, ⋃ (_ : f (Fin.castLE h p) = i), SlabTangle.slot p) ∧
        range (L'.curve (c i)) ∩ e '' SlabTangle.slotBox N =
          e '' (⋃ p, ⋃ (_ : f (Fin.castLE h p) = i), strand w p '' Icc (-1) 2) ∧
        range (L.curve i) \ e '' SlabTangle.slotBox N =
          range (L'.curve (c i)) \ e '' SlabTangle.slotBox N := by
  obtain ⟨g, cg, hg, hmem, heq⟩ := YGraphModel.exists_lineSqueeze (((N : ℝ) + 1) / 2)
    (b := (N : ℝ) / 2) (B := ((N : ℝ) + 1) / 2) (by positivity) (by linarith)
  have hfix : ∀ t : ℝ, 1 ≤ t → t ≤ N → g t = t := fun t h1 h2 =>
    heq t (abs_le.2 ⟨by linarith, by linarith⟩)
  have hlt : ∀ t, g t < (N : ℝ) + 1 := fun t => by linarith [(hmem t).2]
  have h0 : toPerm (ofWord ([] : BraidWord N)) = 1 := by simp [ofWord]
  set hv := toPerm_ofWord_shiftWord_zero h hw
  set hn := toPerm_ofWord_shiftWord_zero h h0
  refine ⟨(windowSystem u _ hn).toLink, (windowSystem u _ hv).toLink,
    (windowSystem u _ hn).componentOf, Equiv.refl _, windowMap u g,
    {x | x 2 ∈ Ioo (-2 : ℝ) 3}, isOpen_Ioo.preimage (by fun_prop),
    fun x hx => ⟨by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩,
    isPositiveEmbeddingOn_windowMap u cg hg, ?_,
    ⟨u ++ shiftWord 0 (show 0 + N ≤ m by omega) w, ?_, ?_⟩, fun i => ⟨?_, ?_, ?_⟩⟩
  · have key : ∀ z : BraidWord m, z = u → z.closedLink.IsIsotopicMatching
        (windowSystem u _ hn).toLink z.componentAt (windowSystem u _ hn).componentOf →
        u.closedLink.IsIsotopicMatching (windowSystem u _ hn).toLink u.componentAt
          (windowSystem u _ hn).componentOf := by
      rintro _ rfl
      exact id
    exact key _ (List.append_nil u) (isIsotopicMatching_closedLink_windowSystem u _ hn)
  rotate_left
  · exact isIsotopicMatching_closedLink_windowSystem u _ hv
  · exact range_inter_windowMap h u hfix hlt [] h0 i
  · exact range_inter_windowMap h u hfix hlt w hw i
  · exact Subset.antisymm
      (fun x hx => ⟨range_diff_windowMap_subset h u hfix [] w h0 hw i hx, hx.2⟩)
      fun x hx => ⟨range_diff_windowMap_subset h u hfix w [] hw h0 i hx, hx.2⟩
  · rw [ofWord_append]
    exact congrArg (_ * ·)
      (ofWord_map_inclusion h w (fun i => ⟨0 + i, by omega⟩) fun i => Nat.zero_add _)

end BraidWord

end Canon

end
