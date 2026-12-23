import Canon.Lemmas.Manifold.QuadrantArc
import Canon.Lemmas.Manifold.NormalBundleFraming

/-!
# The vertical strand of the square and the trivializations of its normal bundle

The vertical strand `t ↦ (c, t)`, `0 ≤ t ≤ 1`, is a map of the arc `Manifold.QuadrantArc` into
the plane.  Its normal vectors are the horizontal vectors, so a trivialization of its normal
bundle is given by a continuous function without zeros on the arc, and two trivializations are
homotopic exactly when their functions have the same sign.

## Main definitions

* `Manifold.QuadrantArc.strand c`: the vertical strand.
* `Manifold.QuadrantArc.strandFraming c s hs`: the trivialization `(w, 0) ↦ s * w`.

## Main statements

* `Manifold.QuadrantArc.homotopic_strandFraming`,
  `Manifold.QuadrantArc.not_homotopic_strandFraming`: when two of these trivializations are
  homotopic.
* `Manifold.QuadrantArc.homotopic_strandFraming_one_or_neg_one`: every trivialization is
  homotopic to one of `strandFraming c 1` and `strandFraming c (-1)`.
-/

open Bundle Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.QuadrantArc

/-- The vertical strand `t ↦ (c, t)`, `0 ≤ t ≤ 1`, of the plane: it crosses the unit square from
its bottom edge to its top edge when `0 ≤ c ≤ 1`. -/
def strand (c : ℝ) : QuadrantArc → EuclideanSpace ℝ (Fin (1 + 1)) :=
  segment !₂[c, 0] !₂[0, 1]

theorem strand_apply_zero (c : ℝ) (p : QuadrantArc) : strand c p 0 = c := by
  simp [strand, segment_apply]

theorem strand_apply_one (c : ℝ) (p : QuadrantArc) : strand c p 1 = (toIcc p : ℝ) := by
  simp [strand, segment_apply]

theorem direction_ne_zero : (!₂[0, 1] : EuclideanSpace ℝ (Fin (1 + 1))) ≠ 0 := fun h => by
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (1 + 1)) => v 1) h
  simp at h1

theorem continuous_strand (c : ℝ) : Continuous (strand c) :=
  (contMDiff_segment _ _).continuous

/-- The two ends of the vertical strand lie on the bottom and top edges of the square: the
corner condition of a tangle. -/
theorem strand_corner (c : ℝ) {φ : OpenPartialHomeomorph QuadrantArc (EuclideanQuadrant 1)}
    (hφ : φ ∈ atlas (EuclideanQuadrant 1) QuadrantArc) {p : QuadrantArc} (hp : p ∈ φ.source)
    (i : Fin (1 + 1))
    (hi : 1 + 1 ≤ i.val + (Finset.univ.filter fun l : Fin 1 => (φ p).1 l = 0).card) :
    strand c p i = 0 ∨ strand c p i = 1 := by
  refine (corner_iff (strand c)).2 (fun q hq j hj => ?_) φ hφ p hp i hi
  obtain rfl : j = 1 := Fin.ext hj
  rw [strand_apply_one]
  exact hq

/-- The normal vectors of the vertical strand are the horizontal vectors. -/
theorem mem_normalSpace_strand_iff (c : ℝ) (p : QuadrantArc)
    (v : EuclideanSpace ℝ (Fin (1 + 1))) :
    v ∈ (normalSpace (modelWithCornersEuclideanQuadrant 1)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1))) (strand c) p :
        Submodule ℝ (EuclideanSpace ℝ (Fin (1 + 1)))) ↔ v 1 = 0 := by
  rw [strand, normalSpace_segment]
  change v ∈ ((ℝ ∙ (!₂[0, 1] : EuclideanSpace ℝ (Fin (1 + 1))))ᗮ :
    Submodule ℝ (EuclideanSpace ℝ (Fin (1 + 1)))) ↔ v 1 = 0
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [inner, Fin.sum_univ_two]

/-- The first coordinate of the plane, with values in the line. -/
def coordMap : EuclideanSpace ℝ (Fin (1 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.proj (0 : Fin (1 + 1))).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

/-- The horizontal axis of the plane, parametrised by the line. -/
def coordInv : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin (1 + 1)) :=
  (EuclideanSpace.proj (0 : Fin 1)).smulRight (!₂[1, 0] : EuclideanSpace ℝ (Fin (1 + 1)))

theorem coordMap_apply (v : EuclideanSpace ℝ (Fin (1 + 1))) : coordMap v 0 = v 0 := by
  simp [coordMap]

theorem coordInv_apply_zero (u : EuclideanSpace ℝ (Fin 1)) : coordInv u 0 = u 0 := by
  simp [coordInv]

theorem coordInv_apply_one (u : EuclideanSpace ℝ (Fin 1)) : coordInv u 1 = 0 := by
  simp [coordInv]

theorem coordMap_coordInv (u : EuclideanSpace ℝ (Fin 1)) : coordMap (coordInv u) = u := by
  ext i
  rw [Subsingleton.elim i 0, coordMap_apply, coordInv_apply_zero]

theorem coordInv_coordMap {v : EuclideanSpace ℝ (Fin (1 + 1))} (hv : v 1 = 0) :
    coordInv (coordMap v) = v := by
  ext i
  fin_cases i
  · exact (coordInv_apply_zero _).trans (coordMap_apply v)
  · exact (coordInv_apply_one _).trans hv.symm

/-- The trivialization of the normal bundle of the vertical strand that sends the normal vector
`(w, 0)` at the point `p` to `r p * w`, for a continuous function `r` without zeros. -/
def strandFramingOfFun (c : ℝ) (r : QuadrantArc → ℝ) (hr : Continuous r) (h0 : ∀ p, r p ≠ 0) :
    Bundle.Framing ℝ (EuclideanSpace ℝ (Fin 1))
      (NormalBundle (modelWithCornersEuclideanQuadrant 1)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1))) (strand c)) :=
  NormalBundle.framingOfFamily (continuous_strand c) (fun p => r p • coordMap)
    (fun p => (r p)⁻¹ • coordInv)
    ((hr.comp continuous_fst).smul (coordMap.continuous.comp continuous_snd))
    (((hr.comp continuous_fst).inv₀ fun q => h0 q.1).smul
      (coordInv.continuous.comp continuous_snd))
    (fun p u => (mem_normalSpace_strand_iff c p _).2 (by
      simp [coordInv_apply_one]))
    (fun p u => by
      simp [coordMap_coordInv, smul_smul, h0 p])
    (fun p v hv => by
      have hv1 := coordInv_coordMap ((mem_normalSpace_strand_iff c p v).1 hv)
      change (r p)⁻¹ • coordInv (r p • coordMap v) = v
      rw [map_smul, hv1]
      exact inv_smul_smul₀ (h0 p) _)

/-- The trivialization of the normal bundle of the vertical strand that sends the normal vector
`(w, 0)` to `s * w`, for a number `s ≠ 0`. -/
def strandFraming (c s : ℝ) (hs : s ≠ 0) :
    Bundle.Framing ℝ (EuclideanSpace ℝ (Fin 1))
      (NormalBundle (modelWithCornersEuclideanQuadrant 1)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1))) (strand c)) :=
  strandFramingOfFun c (fun _ => s) continuous_const fun _ => hs

theorem strandFramingOfFun_apply (c : ℝ) (r : QuadrantArc → ℝ) (hr : Continuous r)
    (h0 : ∀ p, r p ≠ 0)
    (p : TotalSpace (EuclideanSpace ℝ (Fin 1)) (NormalBundle (modelWithCornersEuclideanQuadrant 1)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1))) (strand c))) :
    (strandFramingOfFun c r hr h0).toTrivialization p =
      (p.proj, r p.proj • coordMap (NormalBundle.toProd (strand c) p).2) :=
  rfl

theorem strandFraming_apply (c s : ℝ) (hs : s ≠ 0)
    (p : TotalSpace (EuclideanSpace ℝ (Fin 1)) (NormalBundle (modelWithCornersEuclideanQuadrant 1)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1))) (strand c))) :
    (strandFraming c s hs).toTrivialization p =
      (p.proj, s • coordMap (NormalBundle.toProd (strand c) p).2) :=
  rfl

/-- A convex combination of two real numbers of the same sign is not zero. -/
theorem lineMap_ne_zero_of_mul_pos {a b : ℝ} (h : 0 < a * b) (t : unitInterval) :
    (1 - (t : ℝ)) * a + t * b ≠ 0 := by
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
  have h2 : (0 : ℝ) ≤ t := t.2.1
  rcases mul_pos_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hm : 0 < min a b := lt_min ha hb
    have := mul_le_mul_of_nonneg_left (min_le_left a b) h1
    have := mul_le_mul_of_nonneg_left (min_le_right a b) h2
    nlinarith
  · have hm : max a b < 0 := max_lt ha hb
    have := mul_le_mul_of_nonneg_left (le_max_left a b) h1
    have := mul_le_mul_of_nonneg_left (le_max_right a b) h2
    nlinarith

/-- Two of the trivializations `strandFramingOfFun c r` whose functions `r` have the same sign
at every point are homotopic, through the trivializations of the convex combinations. -/
theorem homotopic_strandFramingOfFun (c : ℝ) {r r' : QuadrantArc → ℝ} (hr : Continuous r)
    (hr' : Continuous r') (h0 : ∀ p, r p ≠ 0) (h0' : ∀ p, r' p ≠ 0) (h : ∀ p, 0 < r p * r' p) :
    Bundle.Framing.Homotopic ℝ (EuclideanSpace ℝ (Fin 1))
      (NormalBundle (modelWithCornersEuclideanQuadrant 1)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1))) (strand c))
      (strandFramingOfFun c r hr h0) (strandFramingOfFun c r' hr' h0') := by
  have hρ0 : ∀ (t : unitInterval) (p : QuadrantArc), (1 - (t : ℝ)) * r p + t * r' p ≠ 0 :=
    fun t p => lineMap_ne_zero_of_mul_pos (h p) t
  have hρc : ∀ t : unitInterval, Continuous fun p => (1 - (t : ℝ)) * r p + t * r' p :=
    fun t => (continuous_const.mul hr).add (continuous_const.mul hr')
  refine ⟨fun t => if t = 0 then strandFramingOfFun c r hr h0 else
    if t = 1 then strandFramingOfFun c r' hr' h0' else
      strandFramingOfFun c (fun p => (1 - (t : ℝ)) * r p + t * r' p) (hρc t) (hρ0 t),
    if_pos rfl, ?_, ?_⟩
  · change (if (1 : unitInterval) = 0 then strandFramingOfFun c r hr h0 else
      if (1 : unitInterval) = 1 then strandFramingOfFun c r' hr' h0' else _) = _
    rw [if_neg (by norm_num : (1 : unitInterval) ≠ 0), if_pos rfl]
  · have e : (fun q : unitInterval × TotalSpace (EuclideanSpace ℝ (Fin 1))
        (NormalBundle (modelWithCornersEuclideanQuadrant 1)
          𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1))) (strand c)) =>
        (if q.1 = 0 then strandFramingOfFun c r hr h0 else
          if q.1 = 1 then strandFramingOfFun c r' hr' h0' else
            strandFramingOfFun c (fun p => (1 - (q.1 : ℝ)) * r p + q.1 * r' p) (hρc q.1)
              (hρ0 q.1)).toTrivialization q.2) =
        fun q => (q.2.proj, ((1 - (q.1 : ℝ)) * r q.2.proj + q.1 * r' q.2.proj) •
          coordMap (NormalBundle.toProd (strand c) q.2).2) := by
      funext q
      split_ifs with h1 h2
      · rw [strandFramingOfFun_apply, h1]
        simp
      · rw [strandFramingOfFun_apply, h2]
        simp
      · rfl
    rw [e]
    have hT : Continuous fun q : unitInterval × TotalSpace (EuclideanSpace ℝ (Fin 1))
        (NormalBundle (modelWithCornersEuclideanQuadrant 1)
          𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1))) (strand c)) =>
        NormalBundle.toProd (strand c) q.2 :=
      (NormalBundle.isEmbedding_toProd (continuous_strand c)).continuous.comp continuous_snd
    have hp : Continuous fun q : unitInterval × TotalSpace (EuclideanSpace ℝ (Fin 1))
        (NormalBundle (modelWithCornersEuclideanQuadrant 1)
          𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1))) (strand c)) => q.2.proj :=
      continuous_fst.comp hT
    have ht : Continuous fun q : unitInterval × TotalSpace (EuclideanSpace ℝ (Fin 1))
        (NormalBundle (modelWithCornersEuclideanQuadrant 1)
          𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1))) (strand c)) => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact hp.prodMk ((((continuous_const.sub ht).mul (hr.comp hp)).add
      (ht.mul (hr'.comp hp))).smul (coordMap.continuous.comp (continuous_snd.comp hT)))

/-- Two of the trivializations `strandFraming c s` with factors of the same sign are
homotopic. -/
theorem homotopic_strandFraming (c : ℝ) {s s' : ℝ} (hs : s ≠ 0) (hs' : s' ≠ 0)
    (h : 0 < s * s') :
    Bundle.Framing.Homotopic ℝ (EuclideanSpace ℝ (Fin 1))
      (NormalBundle (modelWithCornersEuclideanQuadrant 1)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1))) (strand c))
      (strandFraming c s hs) (strandFraming c s' hs') :=
  homotopic_strandFramingOfFun c continuous_const continuous_const _ _ fun _ => h

/-- The horizontal unit vector, as a normal vector of the vertical strand at `p`. -/
def strandNormal (c : ℝ) (p : QuadrantArc) :
    NormalBundle (modelWithCornersEuclideanQuadrant 1)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1))) (strand c) p :=
  (⟨!₂[1, 0], (mem_normalSpace_strand_iff c p _).2 (by simp)⟩ :
    normalSpace (modelWithCornersEuclideanQuadrant 1)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1))) (strand c) p)

/-- The trivialization `strandFraming c s` sends the horizontal unit normal vector to `s`. -/
theorem strandFraming_strandNormal (c s : ℝ) (hs : s ≠ 0) (p : QuadrantArc) :
    ((strandFraming c s hs).toTrivialization ⟨p, strandNormal c p⟩).2 0 = s := by
  rw [strandFraming_apply]
  change (s • coordMap (!₂[1, 0] : EuclideanSpace ℝ (Fin (1 + 1)))) 0 = s
  simp [coordMap]

/-- Two of the trivializations `strandFraming c s` with factors of opposite signs are not
homotopic. -/
theorem not_homotopic_strandFraming (c : ℝ) {s s' : ℝ} (hs : s ≠ 0) (hs' : s' ≠ 0)
    (h : s * s' < 0) :
    ¬ Bundle.Framing.Homotopic ℝ (EuclideanSpace ℝ (Fin 1))
      (NormalBundle (modelWithCornersEuclideanQuadrant 1)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1))) (strand c))
      (strandFraming c s hs) (strandFraming c s' hs') := by
  intro hom
  obtain ⟨p, -, -, -⟩ := exists_ne
  have key := Bundle.Framing.snd_pos_iff_of_homotopic hom p (strandNormal c p)
  rw [strandFraming_strandNormal, strandFraming_strandNormal] at key
  rcases lt_or_gt_of_ne hs with h1 | h1
  · have h2 : s' < 0 := lt_of_le_of_ne (not_lt.1 fun h3 => lt_irrefl _ (h1.trans (key.2 h3))) hs'
    nlinarith
  · nlinarith [key.1 h1]

/-- The horizontal unit normal vector is a continuous section of the normal bundle of the
vertical strand. -/
theorem continuous_strandNormal (c : ℝ) :
    Continuous fun p : QuadrantArc => (⟨p, strandNormal c p⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin 1)) (NormalBundle (modelWithCornersEuclideanQuadrant 1)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1))) (strand c))) :=
  (NormalBundle.isEmbedding_toProd (continuous_strand c)).isInducing.continuous_iff.2
    (continuous_id.prodMk continuous_const)

/-- Every trivialization of the normal bundle of the vertical strand is, as a map, one of the
trivializations `strandFramingOfFun c r`: the function `r` is its value on the horizontal unit
normal vector. -/
theorem exists_toTrivialization_eq_strandFramingOfFun (c : ℝ)
    (ψ : Bundle.Framing ℝ (EuclideanSpace ℝ (Fin 1))
      (NormalBundle (modelWithCornersEuclideanQuadrant 1)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1))) (strand c))) :
    ∃ (r : QuadrantArc → ℝ) (hr : Continuous r) (h0 : ∀ p, r p ≠ 0),
      ∀ p, ψ.toTrivialization p = (strandFramingOfFun c r hr h0).toTrivialization p := by
  have hr : Continuous fun p : QuadrantArc =>
      (ψ.toTrivialization ⟨p, strandNormal c p⟩).2 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp
      (continuous_snd.comp (ψ.continuous_toTrivialization.comp (continuous_strandNormal c)))
  have h0 : ∀ p : QuadrantArc, (ψ.toTrivialization ⟨p, strandNormal c p⟩).2 0 ≠ 0 := by
    intro p h
    have hz : (ψ.toTrivialization ⟨p, strandNormal c p⟩).2 = 0 := by
      ext i
      rw [Subsingleton.elim i 0, h]
      rfl
    have hn := (ψ.snd_toTrivialization_eq_zero_iff p (strandNormal c p)).1 hz
    have h1 : (!₂[1, 0] : EuclideanSpace ℝ (Fin (1 + 1))) 0 = 0 :=
      congrArg (fun w : NormalBundle (modelWithCornersEuclideanQuadrant 1)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1))) (strand c) p =>
          (NormalBundle.toProd (F' := EuclideanSpace ℝ (Fin 1)) (strand c) ⟨p, w⟩).2 0) hn
    simp at h1
  refine ⟨_, hr, h0, ?_⟩
  rintro ⟨x, v⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ,
      a = (NormalBundle.toProd (F' := EuclideanSpace ℝ (Fin 1)) (strand c) ⟨x, v⟩).2 0 := ⟨_, rfl⟩
  have hv1 : (NormalBundle.toProd (F' := EuclideanSpace ℝ (Fin 1)) (strand c) ⟨x, v⟩).2 1 = 0 :=
    (mem_normalSpace_strand_iff c x _).1 (NormalBundle.snd_toProd_mem (strand c) ⟨x, v⟩)
  have hv : v = a • strandNormal c x := by
    refine Subtype.ext ?_
    change (NormalBundle.toProd (F' := EuclideanSpace ℝ (Fin 1)) (strand c) ⟨x, v⟩).2 =
      a • (!₂[1, 0] : EuclideanSpace ℝ (Fin (1 + 1)))
    ext i
    fin_cases i
    · simp [ha]
    · simpa using hv1
  subst hv
  refine Prod.ext (ψ.fst_toTrivialization _) ?_
  refine ((ψ.isLinearMap_snd_toTrivialization x).map_smul a (strandNormal c x)).trans ?_
  ext i
  rw [Subsingleton.elim i 0]
  change a * (ψ.toTrivialization ⟨x, strandNormal c x⟩).2 0 =
    (ψ.toTrivialization ⟨x, strandNormal c x⟩).2 0 *
      coordMap (a • (!₂[1, 0] : EuclideanSpace ℝ (Fin (1 + 1)))) 0
  rw [map_smul, PiLp.smul_apply, coordMap_apply]
  simp [mul_comm]

/-- A continuous real function without zeros on the arc has a constant sign. -/
theorem forall_pos_or_forall_neg {r : QuadrantArc → ℝ} (hr : Continuous r) (h0 : ∀ p, r p ≠ 0) :
    (∀ p, 0 < r p) ∨ ∀ p, r p < 0 := by
  by_cases h : ∃ p, 0 < r p
  · obtain ⟨p, hp⟩ := h
    refine Or.inl fun q => ?_
    by_contra hq
    obtain ⟨z, hz⟩ := intermediate_value_univ q p hr
      (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hq, hp.le⟩)
    exact h0 z hz
  · exact Or.inr fun p => lt_of_le_of_ne (not_lt.1 fun hp => h ⟨p, hp⟩) (h0 p)

/-- Every trivialization of the normal bundle of the vertical strand is homotopic to
`strandFraming c 1` or to `strandFraming c (-1)`. -/
theorem homotopic_strandFraming_one_or_neg_one (c : ℝ)
    (ψ : Bundle.Framing ℝ (EuclideanSpace ℝ (Fin 1))
      (NormalBundle (modelWithCornersEuclideanQuadrant 1)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1))) (strand c))) :
    Bundle.Framing.Homotopic ℝ (EuclideanSpace ℝ (Fin 1))
        (NormalBundle (modelWithCornersEuclideanQuadrant 1)
          𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1))) (strand c))
        ψ (strandFraming c 1 one_ne_zero) ∨
      Bundle.Framing.Homotopic ℝ (EuclideanSpace ℝ (Fin 1))
        (NormalBundle (modelWithCornersEuclideanQuadrant 1)
          𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1))) (strand c))
        ψ (strandFraming c (-1) (neg_ne_zero.2 one_ne_zero)) := by
  obtain ⟨r, hr, h0, h⟩ := exists_toTrivialization_eq_strandFramingOfFun c ψ
  have h1 := Bundle.Framing.homotopic_of_toTrivialization_eq h
  rcases forall_pos_or_forall_neg hr h0 with hs | hs
  · exact Or.inl ((Bundle.Framing.Homotopic _ _ _).trans h1
      (homotopic_strandFramingOfFun c hr continuous_const h0 _ fun p => by
        rw [mul_one]
        exact hs p))
  · exact Or.inr ((Bundle.Framing.Homotopic _ _ _).trans h1
      (homotopic_strandFramingOfFun c hr continuous_const h0 _ fun p => by
        rw [mul_neg, mul_one]
        exact neg_pos.2 (hs p)))

end Manifold.QuadrantArc
