import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Arches
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Star

/-!
# The stars of a picture

A block is moved to its place and pushed along its five sides. So its star, the box with the five
fingers, ends just short of the middle of the arch of each of its pairs, the stars of different
blocks are apart, and the tubes of the strands outside the middles of the arches are exactly those
of the models of the blocks, cut at the tops of the cones.

## Main definitions

* `Canon.CraneYetter.IsBlockRow`: blocks along a row of sides;
* `Canon.CraneYetter.IsBlockPush`: a block moved and pushed.

## Main results

* `Canon.CraneYetter.IsBlockRow.exists_push`, `Canon.CraneYetter.IsBlockRow.disjoint_push`;
* `Canon.CraneYetter.IsBlockRow.push_ribbonTube`, `exists_ribbonTube_of_tube`: the cut tubes.
-/

open Set Real Metric Function Topology

noncomputable section

namespace Canon.CraneYetter

open ChainMail Link Link.IsOpenTubeFamily

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {σ : Type} [DecidableEq σ] {L L' : List (σ × Bool)} {dir : Fin 4 → Bool} {ν : Type*}
  {place : ν → ℕ} {B : ν → BlockArcs} {side : ν → Fin 5 → σ × Bool}

/-- Blocks at their places along a row, each with five fingers to sides of five different pairs,
their arcs run with the strands. -/
structure IsBlockRow (L L' : List (σ × Bool)) (dir : Fin 4 → Bool) {ν : Type*} (place : ν → ℕ)
    (B : ν → BlockArcs) (side : ν → Fin 5 → σ × Bool) : Prop where
  paired : IsPairedRow L L'
  injective_place : Injective place
  idxOf_side : ∀ ξ k, L.idxOf (side ξ k) = 5 * place ξ + k
  exists_side : ∀ x, ∃ ξ k, side ξ k = x
  side_fst_ne : ∀ ξ k l, k ≠ l → (side ξ k).1 ≠ (side ξ l).1
  sideForward_endAt : ∀ ξ a e,
    sideForward dir (side ξ ((B ξ).endAt a e).1) ((B ξ).endAt a e).2 = e

/-- A block moved to its place and pushed along its sides. -/
structure IsBlockPush (L L' : List (σ × Bool)) (n : ℕ) (sd : Fin 5 → σ × Bool) (G : E ≃ₜ E) :
    Prop where
  apply_low : ∀ x, x 1 ≤ 23 → G x = blockShift n + x
  apply_finger : ∀ (k : Fin 5) (u s v : ℝ), |u| < 1 / 8 → |v| < 1 / 8 → s ≤ 25 →
    G !₂[16 * (k : ℕ) + u, s, v] = sideCurve L L' (sd k) (pushShift L' (sd k) !₂[u, s, v])
  apply_fingerPoint : ∀ k z w, ‖z‖ ≤ 1 → w ∈ Icc (-3) (1 / 10) →
    G (fingerPoint k (z, w)) =
      if (sd k).2 then archCoord L' (L'.idxOf ((sd k).1, true)) ((starRingEnd ℂ) z, w)
      else archCoord L' (L'.idxOf ((sd k).1, true)) (-z, -w)

/-- A push takes a height to between itself and as far below the target as it is below `24`. -/
theorem pushShift_mem (x : σ × Bool) {p : E} (hv : |p 2| ≤ 1 / 8) :
    p 1 ≤ pushShift L' x p 1 ∧ pushShift L' x p 1 ≤ pushTarget L' x (p 2) + (p 1 - 24) := by
  have hT := (pushTarget_mem (L' := L') x hv).1
  have hw := pushWeight_mem (p 0) (p 2)
  have h0 : 0 ≤ pushHat (pushTarget L' x (p 2)) (p 1) := le_max_left _ _
  have h1 : pushHat (pushTarget L' x (p 2)) (p 1) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  simp only [pushShift, Matrix.cons_val_one, Matrix.cons_val_zero]
  refine ⟨le_add_of_nonneg_right (mul_nonneg hw.1 (mul_nonneg (by linarith) h0)), ?_⟩
  have := mul_le_mul hw.2
    (mul_le_of_le_one_right (show 0 ≤ pushTarget L' x (p 2) - 24 by linarith) h1)
    (mul_nonneg (by linarith) h0) zero_le_one
  linarith

/-- The targets of the two sides of a pair are reflected. -/
theorem pushTarget_add {x y : σ × Bool} (hne : L'.idxOf x ≠ L'.idxOf y)
    (hhalf : L'.idxOf x / 2 = L'.idxOf y / 2) (v : ℝ) :
    pushTarget L' x v + pushTarget L' y v = 2 * archHeight L' := by
  unfold pushTarget
  split_ifs with a b b
  · omega
  · ring
  · ring
  · omega

/-- Near its strands a point of a star is in the box or on a finger. -/
theorem starOuter_cases {x : E} (hx : x ∈ starOuter) :
    (x 0 ∈ Icc (-7) 71 ∧ x 1 ≤ 23) ∨ ∃ (k : Fin 5) (u s v : ℝ), |u| ≤ 9 / 100 ∧ |v| ≤ 9 / 100 ∧
      23 < s ∧ s ≤ 959 / 40 ∧ x = !₂[16 * (k : ℕ) + u, s, v] := by
  rcases hx with ⟨a, b, -⟩ | ⟨k, a, c, -, b⟩
  · exact .inl ⟨a, by linarith [b.2]⟩
  rcases le_or_gt (x 1) 23 with h | h
  · obtain ⟨a0, a1⟩ := abs_le.1 a
    have : ((k : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show (k : ℕ) ≤ 4 by omega)
    exact .inl ⟨⟨by linarith [(Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ _)], by linarith⟩, h⟩
  · refine .inr ⟨k, x 0 - 16 * (k : ℕ), x 1, x 2, a, c, h, b, ?_⟩
    ext i
    fin_cases i <;> simp

theorem lt_sideCurve_apply_one (x : σ × Bool) {p : E} (hp : p ∈ sideDomain L') (hs : 23 < p 1) :
    23 < sideCurve L L' x p 1 := by
  rcases le_or_gt (p 1) (stepStart L'.length) with h | h
  · rwa [sideCurve_of_le x h, rowLeg_apply_one]
  · linarith [stepStart_lt_sideCurve (L := L) x hp h, twentyFive_le_stepStart L'.length]

namespace IsBlockRow

variable (R : IsBlockRow L L' dir place B side)
include R

theorem injective_side {ξ η : ν} {k l : Fin 5} (h : side ξ k = side η l) : ξ = η ∧ k = l := by
  have := R.idxOf_side ξ k
  rw [h, R.idxOf_side η l] at this
  have hk := k.2
  have hl := l.2
  exact ⟨R.injective_place (by omega), Fin.ext (by omega)⟩

/-- **A block can be moved and pushed.** -/
theorem exists_push (ξ : ν) : ∃ G : E ≃ₜ E, IsBlockPush L L' (place ξ) (side ξ) G := by
  have h := R.paired
  have hinj : Injective (side ξ) := fun k l e => (R.injective_side e).2
  obtain ⟨ψ, h₁, h₂⟩ := CraneYetter.exists_push h.perm h.nodup (Finset.univ.image (side ξ))
    (fun x _ => h.mem x) (by
      intro x hx y hy hxy
      simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at hx hy
      obtain ⟨k, rfl⟩ := hx
      obtain ⟨l, rfl⟩ := hy
      intro e
      have hne := R.side_fst_ne ξ k l fun e' => hxy (congrArg _ e')
      have key : ∀ z : σ × Bool, L'.idxOf z / 2 = L'.idxOf (z.1, true) / 2 := by
        rintro ⟨c, _ | _⟩
        · show L'.idxOf (c, false) / 2 = L'.idxOf (c, true) / 2
          have := h.even c
          have := h.next c
          omega
        · rfl
      rw [key (side ξ k), key (side ξ l)] at e
      have := h.even (side ξ k).1
      have := h.even (side ξ l).1
      have e' := (List.idxOf_inj (h.mem_cap ((side ξ k).1, true))).1
        (show L'.idxOf ((side ξ k).1, true) = L'.idxOf ((side ξ l).1, true) by omega)
      exact hne (Prod.mk.inj e').1)
  refine ⟨(Homeomorph.addLeft (blockShift (place ξ))).trans ψ, fun x hx => ?_,
    fun k u s v hu hv hs => ?_, fun k z w hz hw => ?_⟩
  · exact push_of_le h₁ h₂ (by simp [blockShift]; exact hx)
  · have hp : (!₂[u, s, v] : E) ∈ sideDomain L' := by
      refine ⟨by simpa using hu, ?_, by simpa using hv⟩
      have := twentyFive_le_stepStart L'.length
      simp [archHeight]
      linarith
    have e : blockShift (place ξ) + !₂[16 * ((k : ℕ) : ℝ) + u, s, v] =
        sideCurve L L' (side ξ k) !₂[u, s, v] := by
      rw [sideCurve_of_le _ (by simpa using hs.trans (twentyFive_le_stepStart _)),
        rowLeg_of_le _ (by simpa using hs)]
      ext i
      fin_cases i <;> simp [blockShift, R.idxOf_side]
      ring
    show ψ (blockShift (place ξ) + _) = _
    rw [e, h₁ _ (by simp) _ hp]
  · change ψ (_ + _) = _
    refine (push_fingerPoint (L := L) (L' := L') h₁ (x := side ξ k) (by simp) (R.idxOf_side ξ k)
      hz hw).trans ?_
    rcases side ξ k with ⟨c, _ | _⟩
    · rw [if_neg (h.odd c), h.next c, Nat.add_sub_cancel]
      simp
    · rw [if_pos (h.even c)]
      simp

/-- **The stars of two blocks are apart.** -/
theorem disjoint_push {ξ η : ν} (hne : ξ ≠ η) {G G' : E ≃ₜ E}
    (hG : IsBlockPush L L' (place ξ) (side ξ) G) (hG' : IsBlockPush L L' (place η) (side η) G') :
    Disjoint (G '' starOuter) (G' '' starOuter) := by
  have h := R.paired
  have high : ∀ (x : σ × Bool) (u s v : ℝ), |u| ≤ 9 / 100 → |v| ≤ 9 / 100 → 23 < s → s ≤ 959 / 40 →
      pushShift L' x !₂[u, s, v] ∈ sideDomain L' ∧
        23 < pushShift L' x !₂[u, s, v] 1 ∧ pushShift L' x !₂[u, s, v] 1 < pushTarget L' x v := by
    intro x u s v hu hv hs hs'
    obtain ⟨a, b⟩ := pushShift_mem (L' := L') x (p := !₂[u, s, v]) (by simp; linarith)
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val] at a b
    have hT := (pushTarget_mem (L' := L') x (show |v| ≤ 1 / 8 by linarith)).2
    refine ⟨⟨by simp [pushShift]; linarith, ?_, by simp [pushShift]; linarith⟩, by linarith,
      by linarith⟩
    simp only [archHeight]
    linarith
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  rcases starOuter_cases hx with ⟨⟨a, a'⟩, hlow⟩ | ⟨k, u, s, v, hu, hv, hs, hs', rfl⟩ <;>
    rcases starOuter_cases hy with ⟨⟨b, b'⟩, hlow'⟩ | ⟨l, u', t, v', hu', hv', ht, ht', rfl⟩
  · rw [hG.apply_low x hlow, hG'.apply_low y hlow'] at e
    have e0 := congrArg (fun q : E => q 0) e
    simp [blockShift] at e0
    rcases lt_or_gt_of_ne (R.injective_place.ne hne) with g | g
    · have : (place ξ : ℝ) + 1 ≤ place η := by exact_mod_cast g
      linarith
    · have : (place η : ℝ) + 1 ≤ place ξ := by exact_mod_cast g
      linarith
  · rw [hG.apply_low x hlow,
      hG'.apply_finger l u' t v' (by linarith) (by linarith) (by linarith)] at e
    obtain ⟨hd, hq, -⟩ := high (side η l) u' t v' hu' hv' ht ht'
    have := lt_sideCurve_apply_one (L := L) (side η l) hd hq
    rw [e] at this
    simp [blockShift] at this
    linarith
  · rw [hG'.apply_low y hlow',
      hG.apply_finger k u s v (by linarith) (by linarith) (by linarith)] at e
    obtain ⟨hd, hq, -⟩ := high (side ξ k) u s v hu hv hs hs'
    have := lt_sideCurve_apply_one (L := L) (side ξ k) hd hq
    rw [← e] at this
    simp [blockShift] at this
    linarith
  · rw [hG.apply_finger k u s v (by linarith) (by linarith) (by linarith),
      hG'.apply_finger l u' t v' (by linarith) (by linarith) (by linarith)] at e
    obtain ⟨hd, -, hq⟩ := high (side ξ k) u s v hu hv hs hs'
    obtain ⟨hd', -, hq'⟩ := high (side η l) u' t v' hu' hv' ht ht'
    obtain ⟨hxy, -⟩ | ⟨hxy, hhalf, -, -, -, e1, e2⟩ :=
      sideCurve_meet h.perm h.nodup (h.mem _) (h.mem _) hd hd' e.symm
    · exact hne (R.injective_side hxy).1
    · simp [pushShift] at e2
      subst e2
      have := pushTarget_add (L' := L') (fun e' => hxy ((List.idxOf_inj (h.mem_cap _)).1 e'))
        hhalf v'
      rw [e1] at hq'
      linarith

end IsBlockRow

/-- Before its first end an arc has the tube of a descending strand, after its last one that of a
rising strand. -/
theorem BlockArcs.ribbonTube_eq (A : BlockArcs) (a : Fin 10) (s : ℝ) (e : ℂ) :
    (s ≤ 0 → ribbonTube (A.arc a) (s, e) =
      !₂[16 * ((A.endAt a false).1 : ℕ) + (strandPlace (A.endAt a false).2).1 +
        (strandShift false e).1, 45 / 2 - s,
        (strandPlace (A.endAt a false).2).2 + (strandShift false e).2]) ∧
    (1 ≤ s → ribbonTube (A.arc a) (s, e) =
      !₂[16 * ((A.endAt a true).1 : ℕ) + (strandPlace (A.endAt a true).2).1 +
        (strandShift true e).1, 45 / 2 + (s - 1),
        (strandPlace (A.endAt a true).2).2 + (strandShift true e).2]) := by
  have key : ∀ (I : Set ℝ), UniqueDiffWithinAt ℝ I s → s ∈ I → ∀ (c : E) (d : ℝ),
      (∀ r ∈ I, A.arc a r = c + r • !₂[0, d, 0]) → deriv (A.arc a) s = !₂[0, d, 0] := by
    intro I hu hs c d hI
    have h1 : HasDerivWithinAt (A.arc a) (!₂[0, d, 0] : E) I s := by
      refine HasDerivWithinAt.congr ?_ hI (hI s hs)
      simpa using ((hasDerivWithinAt_id s I).smul_const (!₂[0, d, 0] : E)).const_add c
    exact ((A.contDiff_arc a).differentiable (by simp) s).hasDerivAt.hasDerivWithinAt.derivWithin
      hu |>.symm.trans (h1.derivWithin hu)
  constructor <;> intro hs
  · have hd := key (Iic 0) (uniqueDiffOn_Iic 0 s hs) hs
      !₂[16 * ((A.endAt a false).1 : ℕ) + (strandPlace (A.endAt a false).2).1, 45 / 2,
        (strandPlace (A.endAt a false).2).2] (-1) fun r hr => by
        rw [A.arc_before a r hr]
        ext i
        fin_cases i <;> simp
        ring
    simp only [ribbonTube, hd, A.arc_before a s hs]
    ext i
    fin_cases i <;> simp [shadowNormal, strandShift]
  · have hd := key (Ici 1) (uniqueDiffOn_Ici 1 s hs) hs
      !₂[16 * ((A.endAt a true).1 : ℕ) + (strandPlace (A.endAt a true).2).1, 43 / 2,
        (strandPlace (A.endAt a true).2).2] 1 fun r hr => by
        rw [A.arc_after a r hr]
        ext i
        fin_cases i <;> simp
        ring
    simp only [ribbonTube, hd, A.arc_after a s hs]
    ext i
    fin_cases i <;> simp [shadowNormal, strandShift]

namespace IsBlockRow

variable {K : Link} {tube : Fin K.numComponents → ℝ × ℂ → E} {ring : σ → Fin K.numComponents}
  {comp : (σ × Bool) × Fin 4 → Fin K.numComponents}
  (R : IsBlockRow L L' dir place B side)
  (T : IsPicturedTubes L L' dir place B side K tube ring comp)
include R

omit R in
/-- A point of a vertical tube in a finger, pushed. -/
theorem push_strand {ξ : ν} {G : E ≃ₜ E} (hG : IsBlockPush L L' (place ξ) (side ξ) G) (k : Fin 5)
    (m : Fin 4) {y : ℝ} (hy : y ∈ Ioc (45 / 2) (24 - 1 / 16)) {e : ℂ} (he : ‖e‖ ≤ 1) :
    ∃ s ∈ strandSpan L',
      s ≤ pushTarget L' (side ξ k)
          ((strandPlace m).2 + (strandShift (sideForward dir (side ξ k) m) e).2) - 1 / 16 ∧
      G !₂[16 * (k : ℕ) + (strandPlace m).1 + (strandShift (sideForward dir (side ξ k) m) e).1, y,
          (strandPlace m).2 + (strandShift (sideForward dir (side ξ k) m) e).2] =
        strandPoint L L' dir (side ξ k) m s e := by
  obtain ⟨a1, a2⟩ := abs_strandShift_le (sideForward dir (side ξ k) m) he
  obtain ⟨p1, p2⟩ := abs_strandPlace_le m
  set u := (strandPlace m).1 + (strandShift (sideForward dir (side ξ k) m) e).1 with hu'
  set v := (strandPlace m).2 + (strandShift (sideForward dir (side ξ k) m) e).2 with hv'
  have hu : |u| ≤ 1 / 30 := (abs_add_le _ _).trans (by linarith)
  have hv : |v| ≤ 1 / 30 := (abs_add_le _ _).trans (by linarith)
  obtain ⟨h0, h1⟩ := pushShift_mem (L' := L') (side ξ k) (p := !₂[u, y, v]) (by simp; linarith)
  simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val] at h0 h1
  refine ⟨pushShift L' (side ξ k) !₂[u, y, v] 1, ⟨by linarith [hy.1], ?_⟩, by linarith [hy.2], ?_⟩
  · have hT := (pushTarget_mem (L' := L') (side ξ k) (show |v| ≤ 1 / 8 by linarith)).2
    simp only [archHeight]
    linarith [hy.2]
  · rw [add_assoc, ← hu', hG.apply_finger k u y v (by linarith) (by linarith) (by linarith [hy.2]),
      strandPoint, ← hu', ← hv']
    congr 1

include T

/-- A strand short of the middle of its arch is off the middles of all arches. -/
theorem strandPoint_ne_middle {x : σ × Bool} {m : Fin 4} {s : ℝ} (hs : s ∈ strandSpan L') {e : ℂ}
    (he : ‖e‖ ≤ 1)
    (hle : s ≤ pushTarget L' x ((strandPlace m).2 + (strandShift (sideForward dir x m) e).2) -
      1 / 16) :
    toSphereThree (strandPoint L L' dir x m s e) ∉ (T.archSystem R.paired).middle := by
  rintro hmem
  obtain ⟨c, y, ⟨hy, hu⟩, eq⟩ := mem_iUnion.1 hmem
  obtain ⟨-, -, -, hcol⟩ := strandPoint_eq_archCoord R.paired hs he
    ⟨hy, hu.le.trans one_le_two⟩ (toSphereThree_injective eq.symm)
  rw [hcol, columnLength] at hle
  obtain ⟨h0, h1⟩ := abs_lt.1 hu
  split_ifs at hle <;> linarith

/-- The component of an arc is that of the strand at either of its ends. -/
theorem comp_endAt (ξ : ν) (a : Fin 10) :
    comp (side ξ ((B ξ).endAt a true).1, ((B ξ).endAt a true).2) =
      comp (side ξ ((B ξ).endAt a false).1, ((B ξ).endAt a false).2) := by
  set x := side ξ ((B ξ).endAt a true).1
  obtain ⟨b, hb⟩ := T.block_tube ξ a (3 / 2) ⟨by norm_num, by norm_num⟩ 0 (by simp)
  have hS := twentyFive_le_stepStart L'.length
  obtain ⟨b', hb'⟩ := T.side_tube x ((B ξ).endAt a true).2 23
    ⟨by norm_num, by simp only [archHeight]; linarith⟩ 0 (by simp)
  have e : strandPoint L L' dir x ((B ξ).endAt a true).2 23 0 =
      blockShift (place ξ) + ribbonTube ((B ξ).arc a) (3 / 2, 0) := by
    rw [((B ξ).ribbonTube_eq a (3 / 2) 0).2 (by norm_num), strandPoint,
      sideCurve_of_le _ (by simp; linarith), rowLeg_of_le _ (by norm_num)]
    ext i
    fin_cases i <;> simp [x, blockShift, strandShift, R.idxOf_side] <;> ring
  exact (sphereTube_eq T.isOpenTubeFamily (congrArg toSphereThree (hb'.trans (e.trans hb.symm)))).1

/-- **The model tubes are tubes, outside the middles.** -/
theorem push_ribbonTube {ξ : ν} {G : E ≃ₜ E} (hG : IsBlockPush L L' (place ξ) (side ξ) G)
    (a : Fin 10) {s : ℝ} {e : ℂ} (he : ‖e‖ ≤ 1)
    (hy : ribbonTube ((B ξ).arc a) (s, e) 1 ≤ 24 - 1 / 16) :
    (∃ b : Circle, sphereTube tube (comp (side ξ ((B ξ).endAt a false).1, ((B ξ).endAt a false).2))
        (b, e) = toSphereThree (G (ribbonTube ((B ξ).arc a) (s, e)))) ∧
      toSphereThree (G (ribbonTube ((B ξ).arc a) (s, e))) ∉ (T.archSystem R.paired).middle ∧
      ribbonTube ((B ξ).arc a) (s, e) ∈ starInner := by
  have vertical : ∀ (ε : Bool) (y : ℝ), y ∈ Ioc (45 / 2) (24 - 1 / 16) →
      ribbonTube ((B ξ).arc a) (s, e) = !₂[16 * (((B ξ).endAt a ε).1 : ℕ) +
        (strandPlace ((B ξ).endAt a ε).2).1 + (strandShift ε e).1, y,
        (strandPlace ((B ξ).endAt a ε).2).2 + (strandShift ε e).2] →
      comp (side ξ ((B ξ).endAt a ε).1, ((B ξ).endAt a ε).2) =
        comp (side ξ ((B ξ).endAt a false).1, ((B ξ).endAt a false).2) →
      (∃ b : Circle,
        sphereTube tube (comp (side ξ ((B ξ).endAt a false).1, ((B ξ).endAt a false).2)) (b, e) =
          toSphereThree (G (ribbonTube ((B ξ).arc a) (s, e)))) ∧
        toSphereThree (G (ribbonTube ((B ξ).arc a) (s, e))) ∉ (T.archSystem R.paired).middle ∧
        ribbonTube ((B ξ).arc a) (s, e) ∈ starInner := fun ε y hy' heq hcomp => by
    obtain ⟨s', hs', hle, hpt⟩ := push_strand hG ((B ξ).endAt a ε).1 ((B ξ).endAt a ε).2 hy' he
    rw [R.sideForward_endAt ξ a ε] at hpt hle
    rw [← heq] at hpt
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨b, hb⟩ := T.side_tube _ _ s' hs' e he
      exact ⟨b, hcomp ▸ congrArg toSphereThree (hb.trans hpt.symm)⟩
    · rw [hpt]
      exact R.strandPoint_ne_middle T hs' he (by rw [R.sideForward_endAt ξ a ε]; exact hle)
    · obtain ⟨a1, a2⟩ := abs_strandShift_le ε he
      obtain ⟨p1, p2⟩ := abs_strandPlace_le ((B ξ).endAt a ε).2
      rw [heq]
      refine .inr ⟨((B ξ).endAt a ε).1, ?_, ?_, ⟨?_, ?_⟩⟩
      · simp [add_assoc]
        exact (abs_add_le _ _).trans (by linarith)
      · simp
        exact (abs_add_le _ _).trans (by linarith)
      · simpa using (by linarith [hy'.1] : (21 : ℝ) ≤ y)
      · simpa using (by linarith [hy'.2] : y ≤ 2397 / 100)
  rcases lt_or_ge s 0 with h | h
  · have heq := ((B ξ).ribbonTube_eq a s e).1 h.le
    rw [heq] at hy
    simp at hy
    exact vertical false (45 / 2 - s) ⟨by linarith, by linarith⟩ heq rfl
  rcases lt_or_ge 1 s with h' | h'
  · have heq := ((B ξ).ribbonTube_eq a s e).2 h'.le
    rw [heq] at hy
    simp at hy
    exact vertical true (45 / 2 + (s - 1)) ⟨by linarith, by linarith⟩ heq (R.comp_endAt T ξ a)
  obtain ⟨⟨a0, a0'⟩, ⟨a1, a1'⟩, a2, a2'⟩ := (B ξ).arc_mem a s ⟨h, h'⟩
  have r := fun i => abs_le.1 (abs_ribbonTube_sub_le ((B ξ).arc a) s he i)
  have hlow : ribbonTube ((B ξ).arc a) (s, e) 1 ≤ 23 := by linarith [(r 1).2]
  refine ⟨?_, ?_, .inl ⟨⟨by linarith [(r 0).1], by linarith [(r 0).2]⟩,
    ⟨by linarith [(r 1).1], by linarith [(r 1).2]⟩,
    abs_le.2 ⟨by linarith [(r 2).1], by linarith [(r 2).2]⟩⟩⟩
  · obtain ⟨b, hb⟩ := T.block_tube ξ a s ⟨by linarith, by linarith⟩ e he
    exact ⟨b, congrArg toSphereThree (hb.trans (hG.apply_low _ hlow).symm)⟩
  · rintro hmem
    obtain ⟨c, y, ⟨hy', hu⟩, eq⟩ := mem_iUnion.1 hmem
    have e1 := congrArg (fun q : E => q 1) (toSphereThree_injective eq)
    rw [hG.apply_low _ hlow] at e1
    have := abs_le.1 ((Complex.abs_im_le_norm y.1).trans hy')
    have := abs_lt.1 hu
    simp [IsPicturedTubes.archSystem, archCoord, blockShift, joinHeight] at e1
    linarith [twentyFive_le_stepStart L'.length]

/-- **The tubes outside the middles are model tubes.** -/
theorem exists_ribbonTube_of_tube {G : ν → E ≃ₜ E}
    (hG : ∀ ξ, IsBlockPush L L' (place ξ) (side ξ) (G ξ)) {j : Fin K.numComponents}
    (hj : j ∉ range ring) {b : Circle} {e : ℂ} (he : ‖e‖ ≤ 1)
    (hmid : sphereTube tube j (b, e) ∉ (T.archSystem R.paired).middle) :
    ∃ ξ a s, ribbonTube ((B ξ).arc a) (s, e) 1 ≤ 24 - 1 / 16 ∧
      toSphereThree (G ξ (ribbonTube ((B ξ).arc a) (s, e))) = sphereTube tube j (b, e) ∧
      comp (side ξ ((B ξ).endAt a false).1, ((B ξ).endAt a false).2) = j := by
  have h := R.paired
  have hS := twentyFive_le_stepStart L'.length
  have own : ∀ x m r, r ∈ strandSpan L' → comp (x, m) = j →
      strandPoint L L' dir x m r e = onSolidTorus (tube j) (b, e) →
      r ≤ pushTarget L' x ((strandPlace m).2 + (strandShift (sideForward dir x m) e).2) - 1 / 16 →
      ∃ ξ a s, ribbonTube ((B ξ).arc a) (s, e) 1 ≤ 24 - 1 / 16 ∧
        toSphereThree (G ξ (ribbonTube ((B ξ).arc a) (s, e))) = sphereTube tube j (b, e) ∧
        comp (side ξ ((B ξ).endAt a false).1, ((B ξ).endAt a false).2) = j := by
    intro x m r hr hc hp hle
    obtain ⟨ξ, k, rfl⟩ := R.exists_side x
    obtain ⟨⟨a, ε⟩, ha⟩ := (B ξ).bijective_endAt.2 (k, m)
    simp only at ha
    have hk : ((B ξ).endAt a ε).1 = k ∧ ((B ξ).endAt a ε).2 = m := by simp [ha]
    have hsf : sideForward dir (side ξ k) m = ε := by
      rw [← hk.1, ← hk.2]
      exact R.sideForward_endAt ξ a ε
    rw [hsf] at hle
    obtain ⟨a1, a2⟩ := abs_strandShift_le ε he
    obtain ⟨p1, p2⟩ := abs_strandPlace_le m
    set u := (strandPlace m).1 + (strandShift ε e).1 with hu'
    set v := (strandPlace m).2 + (strandShift ε e).2 with hv'
    have hu : |u| ≤ 1 / 30 := (abs_add_le _ _).trans (by linarith)
    have hv : |v| ≤ 1 / 30 := (abs_add_le _ _).trans (by linarith)
    obtain ⟨f, hf⟩ := exists_pushHomeomorph (L' := L') (side ξ k)
    set q := f.symm ⟨!₂[u, r, v], by simp; linarith, by simpa using hr.2, by simp; linarith⟩ with hq
    have hfq : pushShift L' (side ξ k) q = !₂[u, r, v] := by rw [← hf, hq, f.apply_symm_apply]
    have q0 : (q : E) 0 = u := by simpa [pushShift] using congrArg (fun z : E => z 0) hfq
    have q2 : (q : E) 2 = v := by simpa [pushShift] using congrArg (fun z : E => z 2) hfq
    have q1 : (q : E) 1 + pushWeight u v * ((pushTarget L' (side ξ k) v - 24) *
        pushHat (pushTarget L' (side ξ k) v) ((q : E) 1)) = r := by
      simpa [pushShift, q0, q2] using congrArg (fun z : E => z 1) hfq
    have hmono := strictMono_push (pushWeight_eq_zero_or (L' := L') (side ξ k) u v)
      (pushWeight_mem u v).1 (pushWeight_mem u v).2
    have hhi : (q : E) 1 ≤ 24 - 1 / 16 := by
      refine hmono.le_iff_le.1 (le_of_eq_of_le q1 (hle.trans (le_of_eq ?_)))
      have := congrArg (fun z : E => z 1) (pushShift_of_mem (L' := L') (side ξ k)
        (p := !₂[u, 24 - 1 / 16, v]) (by simp; linarith) (by simp; linarith)
        ⟨by norm_num, by norm_num⟩)
      simp [pushShift] at this
      linarith
    have hlo : 45 / 2 < (q : E) 1 := by
      by_contra hlo
      rw [not_lt] at hlo
      have h2 := hr.1
      rw [← q1, pushWeight, pushHat] at h2
      have hz : pushHat (pushTarget L' (side ξ k) v) ((q : E) 1) = 0 :=
        pushHat_eq_zero (pushTarget_mem _ (by linarith)).1 (.inl (by linarith))
      rw [hz] at q1
      linarith [hr.1]
    have hG' : G ξ !₂[16 * ((k : ℕ) : ℝ) + u, (q : E) 1, v] =
        strandPoint L L' dir (side ξ k) m r e := by
      rw [(hG ξ).apply_finger k u _ v (by linarith) (by linarith) (by linarith), strandPoint, hsf,
        ← hu', ← hv', ← hfq]
      congr 2
      ext i
      fin_cases i
      exacts [q0.symm, rfl, q2.symm]
    have final : ∀ t, ribbonTube ((B ξ).arc a) (t, e) = !₂[16 * ((k : ℕ) : ℝ) + u, (q : E) 1, v] →
        comp (side ξ ((B ξ).endAt a false).1, ((B ξ).endAt a false).2) = j →
        ∃ ξ a s, ribbonTube ((B ξ).arc a) (s, e) 1 ≤ 24 - 1 / 16 ∧
          toSphereThree (G ξ (ribbonTube ((B ξ).arc a) (s, e))) = sphereTube tube j (b, e) ∧
          comp (side ξ ((B ξ).endAt a false).1, ((B ξ).endAt a false).2) = j :=
      fun t ht hcomp => ⟨ξ, a, t, by rw [ht]; simpa using hhi,
        by rw [ht, hG', hp]; rfl, hcomp⟩
    cases ε
    · refine final (45 / 2 - (q : E) 1) ?_ (by rw [hk.1, hk.2, hc])
      rw [((B ξ).ribbonTube_eq a _ e).1 (by linarith), hk.1, hk.2, hu', hv']
      ext i
      fin_cases i <;> simp
      ring
    · refine final ((q : E) 1 - 43 / 2) ?_ (by rw [← R.comp_endAt T ξ a, hk.1, hk.2, hc])
      rw [((B ξ).ribbonTube_eq a _ e).2 (by linarith), hk.1, hk.2, hu', hv']
      ext i
      fin_cases i <;> simp <;> ring
  have strand : ∀ x m r, r ∈ strandSpan L' → comp (x, m) = j →
      strandPoint L L' dir x m r e = onSolidTorus (tube j) (b, e) →
      ∃ ξ a s, ribbonTube ((B ξ).arc a) (s, e) 1 ≤ 24 - 1 / 16 ∧
        toSphereThree (G ξ (ribbonTube ((B ξ).arc a) (s, e))) = sphereTube tube j (b, e) ∧
        comp (side ξ ((B ξ).endAt a false).1, ((B ξ).endAt a false).2) = j := by
    intro x m r hr hc hp
    obtain ⟨a1, a2⟩ := abs_strandShift_le (sideForward dir x m) he
    obtain ⟨p1, p2⟩ := abs_strandPlace_le m
    set u := (strandPlace m).1 + (strandShift (sideForward dir x m) e).1 with hu'
    set v := (strandPlace m).2 + (strandShift (sideForward dir x m) e).2 with hv'
    have hu : |u| ≤ 1 / 30 := (abs_add_le _ _).trans (by linarith)
    have hv : |v| ≤ 1 / 30 := (abs_add_le _ _).trans (by linarith)
    rcases le_or_gt r (pushTarget L' x v - 1 / 16) with g | g
    · exact own x m r hr hc hp g
    rcases le_or_gt (pushTarget L' x v + 1 / 16) r with g' | g'
    · obtain ⟨c, bb⟩ := x
      have hT : stepStart L'.length + 1 / 2 ≤ pushTarget L' (c, bb) v := by
        obtain ⟨v0, v1⟩ := abs_le.1 hv
        unfold pushTarget
        simp only [joinHeight, archHeight]
        split_ifs <;> linarith
      have hr1 : stepStart L'.length < r := by linarith
      have hne : L'.idxOf (c, bb) ≠ L'.idxOf (c, !bb) := by
        have := h.next c
        cases bb <;> simp <;> omega
      have hhalf : L'.idxOf (c, bb) / 2 = L'.idxOf (c, !bb) / 2 := by
        have := h.next c
        have := h.even c
        cases bb <;> simp <;> omega
      have hsum := pushTarget_add (L' := L') hne hhalf v
      have hrev : strandPoint L L' dir (c, !bb) m.rev (2 * archHeight L' - r) e =
          strandPoint L L' dir (c, bb) m r e := by
        cases bb
        · have := h.strandPoint_rev (dir := dir) c m.rev (s := 2 * archHeight L' - r)
            (by linarith [hr.2]) (by linarith) e
          rw [Fin.rev_rev, sub_sub_cancel] at this
          exact this.symm
        · exact h.strandPoint_rev c m hr1 hr.2 e
      have hr' : 2 * archHeight L' - r ∈ strandSpan L' :=
        ⟨by linarith [hr.2], by linarith⟩
      obtain ⟨b', hb'⟩ := T.side_tube (c, !bb) m.rev _ hr' e he
      have hj' : comp ((c, !bb), m.rev) = j :=
        (sphereTube_eq T.isOpenTubeFamily (congrArg toSphereThree (hb'.trans (hrev.trans hp)))).1
      refine own (c, !bb) m.rev _ hr' hj' (hrev.trans hp) ?_
      have hv2 : (strandShift (sideForward dir (c, !bb) m.rev) e).2 =
          (strandShift (sideForward dir (c, bb) m) e).2 := rfl
      rw [(strandPlace_rev m).2, hv2, ← hv']
      linarith
    · exfalso
      obtain ⟨c, bb⟩ := x
      set w : ℝ := 16 * ((if L'.idxOf (c, bb) % 2 = 0 then 1 else -1) *
        (r - pushTarget L' (c, bb) v)) with hw
      set z : ℂ := ⟨40 / 3 * ((if bb then 1 else -1) * u), -(40 / 3 * v)⟩ with hz
      have hw1 : |w| < 1 := by
        rw [hw, abs_mul, abs_mul]
        have : |(if L'.idxOf (c, bb) % 2 = 0 then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
        rw [this, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
        linarith [abs_lt.2 (⟨by linarith, by linarith⟩ :
          -(1 / 16) < r - pushTarget L' (c, bb) v ∧ r - pushTarget L' (c, bb) v < 1 / 16)]
      have hzn : ‖z‖ ≤ 2 := by
        refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
        simp only [hz, abs_mul, abs_neg]
        have : |(if bb then (1 : ℝ) else -1)| = 1 := by cases bb <;> simp
        rw [this, abs_of_pos (by norm_num : (0 : ℝ) < 40 / 3)]
        linarith
      obtain ⟨-, hpt⟩ := strandPoint_columnLength (dir := dir) (x := (c, bb)) (m := m) h he
        (y := (z, w)) (hw1.le.trans one_le_two) (by simp [hz, hu']; ring_nf)
        (by simp [hz, hv']; ring)
      have hcl : columnLength L' (c, bb) v w = r := by
        simp only [columnLength, hw]
        split_ifs <;> ring
      rw [← hv', hcl, hp] at hpt
      exact hmid (mem_iUnion.2 ⟨c, (z, w), ⟨hzn, hw1⟩, congrArg toSphereThree hpt.symm⟩)
  rcases T.cover j hj b e he with ⟨x, m, hc, r, hr, hp⟩ | ⟨ξ, a, hc, s, hs, hp⟩
  · exact strand x m r hr hc hp.symm
  by_cases hlow : ribbonTube ((B ξ).arc a) (s, e) 1 ≤ 23
  · exact ⟨ξ, a, s, by linarith,
      congrArg toSphereThree (((hG ξ).apply_low _ hlow).trans hp.symm), hc⟩
  rw [not_le] at hlow
  have hblock : ∀ ε : Bool, ∀ y : ℝ, y ∈ Ioo 23 24 →
      ribbonTube ((B ξ).arc a) (s, e) = !₂[16 * (((B ξ).endAt a ε).1 : ℕ) +
        (strandPlace ((B ξ).endAt a ε).2).1 + (strandShift ε e).1, y,
        (strandPlace ((B ξ).endAt a ε).2).2 + (strandShift ε e).2] →
      comp (side ξ ((B ξ).endAt a ε).1, ((B ξ).endAt a ε).2) = j →
      ∃ ξ a s, ribbonTube ((B ξ).arc a) (s, e) 1 ≤ 24 - 1 / 16 ∧
        toSphereThree (G ξ (ribbonTube ((B ξ).arc a) (s, e))) = sphereTube tube j (b, e) ∧
        comp (side ξ ((B ξ).endAt a false).1, ((B ξ).endAt a false).2) = j := by
    intro ε y hy heq hcomp
    refine strand _ _ y ⟨by linarith [hy.1], by simp only [archHeight]; linarith [hy.2]⟩ hcomp ?_
    rw [hp, heq, strandPoint, R.sideForward_endAt ξ a ε,
      sideCurve_of_le _ (by simp; linarith [hy.2]), rowLeg_of_le _ (by simp; linarith [hy.2])]
    ext i
    fin_cases i <;> simp [blockShift, R.idxOf_side]
    ring
  rcases lt_or_ge s 0 with g | g
  · have heq := ((B ξ).ribbonTube_eq a s e).1 g.le
    rw [heq] at hlow
    simp at hlow
    exact hblock false _ ⟨hlow, by linarith [hs.1]⟩ heq hc
  rcases lt_or_ge 1 s with g' | g'
  · have heq := ((B ξ).ribbonTube_eq a s e).2 g'.le
    rw [heq] at hlow
    simp at hlow
    exact hblock true _ ⟨hlow, by linarith [hs.2]⟩ heq (R.comp_endAt T ξ a ▸ hc)
  · linarith [((B ξ).arc_mem a s ⟨g, g'⟩).2.1.2,
      (abs_le.1 (abs_ribbonTube_sub_le ((B ξ).arc a) s he 1)).2]

end IsBlockRow

end Canon.CraneYetter

end
