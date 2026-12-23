import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabSegment
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabStackTurns
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabTopBraid

/-!
# Strands over the level

Strands given by their first two coordinates as functions of the level, framed by the line of
sight, are straight slab bands. Strands whose ends are pushed to two sides as they pass are
homotopic as soon as pairs of different sides that are level in both systems have the same order
in both. The exchange of a permutation is such a system, and two exchanges one above the other are
homotopic to that of the product.

## Main definitions

* `Canon.strandCurve`, `Canon.IsStrands`, `Canon.IsPushedStrands`
* `Canon.IsExchange`: the permutations exchanged by pushing to two sides.
* `Canon.braidStrandX`, `Canon.braidStrandY`: the strands of an exchange.

## Main results

* `Canon.IsStrands.isStraightBand`, `Canon.IsPushedStrands.slabHomotopic`
* `Canon.IsExchange.slabHomotopic_stack`
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ}

/-- The curves of strands with given first two coordinates over the level. -/
def strandCurve (x y : Fin m → ℝ → ℝ) : Fin m ⊕ Fin 0 → ℝ → E :=
  Sum.elim (fun i t => !₂[x i t, y i t, t]) Fin.elim0

/-- The ends of strands that lead from each bottom point to its image on top. -/
def permEnds (π : Equiv.Perm (Fin m)) : Fin m × Fin 2 ≃ Fin m ⊕ Fin m :=
  (Tangle.vertical m).endpoint.trans ((Equiv.refl _).sumCongr π)

@[simp] lemma permEnds_zero (π : Equiv.Perm (Fin m)) (i : Fin m) :
    permEnds π (i, 0) = .inl i := rfl

@[simp] lemma permEnds_one (π : Equiv.Perm (Fin m)) (i : Fin m) :
    permEnds π (i, 1) = .inr (π i) := rfl

@[simp] lemma permEnds_symm_inl (π : Equiv.Perm (Fin m)) (i : Fin m) :
    (permEnds π).symm (.inl i) = (i, 0) := (permEnds π).symm_apply_eq.2 rfl

@[simp] lemma permEnds_symm_inr (π : Equiv.Perm (Fin m)) (i : Fin m) :
    (permEnds π).symm (.inr i) = (π.symm i, 1) :=
  (permEnds π).symm_apply_eq.2 (by simp)

/-- Disjoint strands from the standard bottom points to their images on top, constant near the
faces. -/
structure IsStrands (π : Equiv.Perm (Fin m)) (x y : Fin m → ℝ → ℝ) : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ (x i) ∧ ContDiff ℝ ∞ (y i)
  ends : ∃ η > (0 : ℝ), ∀ i t, (t < η → x i t = (i : ℕ) + 1 ∧ y i t = 0) ∧
    (1 - η < t → x i t = (π i : ℕ) + 1 ∧ y i t = 0)
  apart : ∀ i j, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1, x i t ≠ x j t ∨ y i t ≠ y j t

/-- Strands on two sides: those of one side keep their order and those flagged `true` never get
to greater second coordinates than the others. -/
structure IsPushedStrands (π : Equiv.Perm (Fin m)) (σ : Fin m → Bool) (x y : Fin m → ℝ → ℝ) :
    Prop extends IsStrands π x y where
  order : ∀ i j, i < j → σ i = σ j → ∀ t ∈ Icc (0 : ℝ) 1, x i t < x j t
  side : ∀ i j, σ i = true → σ j = false → ∀ t ∈ Icc (0 : ℝ) 1, y i t ≤ y j t

variable {π π' : Equiv.Perm (Fin m)} {σ : Fin m → Bool} {x y x' y' : Fin m → ℝ → ℝ}

namespace IsStrands

lemma hasDerivAt (h : IsStrands π x y) (i : Fin m) (t : ℝ) :
    HasDerivAt (strandCurve x y (.inl i)) !₂[deriv (x i) t, deriv (y i) t, 1] t := by
  have e : ∀ a b c : ℝ, (!₂[a, b, c] : E) = a • EuclideanSpace.single (0 : Fin 3) 1 +
      b • EuclideanSpace.single (1 : Fin 3) 1 + c • EuclideanSpace.single (2 : Fin 3) 1 :=
    fun a b c => by ext j; fin_cases j <;> simp
  show HasDerivAt (fun t => (!₂[x i t, y i t, t] : E)) _ t
  simp only [e]
  exact ((((h.contDiff i).1.differentiable (by simp) t).hasDerivAt.smul_const _).add
    (((h.contDiff i).2.differentiable (by simp) t).hasDerivAt.smul_const _)).add
      ((hasDerivAt_id t).smul_const _)

lemma contDiff_strandCurve (h : IsStrands π x y) (c : Fin m ⊕ Fin 0) :
    ContDiff ℝ ∞ (strandCurve x y c) := by
  rcases c with i | i
  · refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    · exact (h.contDiff i).1
    · exact (h.contDiff i).2
    · exact (contDiff_id : ContDiff ℝ ∞ fun t : ℝ => t)
  · exact i.elim0

/-- Strands framed by the line of sight are a straight band. -/
theorem isStraightBand (h : IsStrands π x y) :
    IsStraightBand (permEnds π) (strandCurve x y) (fun _ _ => sightVector) := by
  obtain ⟨η, hη, he⟩ := h.ends
  have h0 : ∀ i, x i 0 = (i : ℕ) + 1 := fun i => ((he i 0).1 hη).1
  have h1 : ∀ i, x i 1 = (π i : ℕ) + 1 := fun i => ((he i 1).2 (by linarith)).1
  have hd : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (strandCurve x y (.inl i)) (Icc 0 1) t =
      !₂[deriv (x i) t, deriv (y i) t, 1] := fun i t ht =>
    (h.hasDerivAt i t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)
  have hband : IsSlabBand (permEnds π) (strandCurve x y) (fun _ _ => sightVector) :=
  { smooth := fun c => (h.contDiff_strandCurve c).contDiffOn
    smooth_field := fun _ => contDiffOn_const
    periodic := fun i => i.elim0
    periodic_field := fun i => i.elim0
    independent := fun c t ht => by
      rcases c with i | i
      · simp only [slabTimes, Sum.elim_inl] at ht ⊢
        rw [hd i t ht]
        refine LinearIndependent.pair_iff.2 fun a b he => ?_
        have e2 := congrArg (fun z : E => z 2) he
        have e1 := congrArg (fun z : E => z 1) he
        simp [sightVector] at e1 e2
        subst e2
        exact ⟨rfl, by simpa using e1⟩
      · exact i.elim0
    eq_imp := fun c d s hs t ht he => by
      rcases c with i | i
      · rcases d with j | j
        · obtain rfl : s = t := by simpa [strandCurve] using congrArg (fun z : E => z 2) he
          by_cases hij : i = j
          · exact ⟨congrArg _ hij, .inl rfl⟩
          · rcases h.apart i j hij s hs with hn | hn
            · exact absurd (by simpa [strandCurve] using congrArg (fun z : E => z 0) he) hn
            · exact absurd (by simpa [strandCurve] using congrArg (fun z : E => z 1) he) hn
        · exact j.elim0
      · exact i.elim0
    arc_mem_slab := fun i t ht => by simpa [strandCurve] using ht
    circle_mem_slab := fun i => i.elim0
    end_height := fun i b => by
      fin_cases b <;> simp [strandCurve, tangleBoundaryPoint]
    bottom_strictMono := fun j k hjk => by simpa [strandCurve, h0] using hjk
    top_strictMono := fun j k hjk => by simpa [strandCurve, h1] using hjk
    transverse := fun i b => by
      rw [hd i _ (by fin_cases b <;> simp)]
      fin_cases b <;> simp [faceSign, endDir]
    end_field := fun i b => by simp [sightVector] }
  refine ⟨hband, h.contDiff_strandCurve, fun _ => contDiff_const, η, hη, fun i b t ht => ?_⟩
  have ht' := abs_lt.1 ht
  refine ⟨?_, rfl⟩
  fin_cases b
  · obtain ⟨ex, ey⟩ := (he i t).1 (by simp at ht'; linarith)
    ext j
    fin_cases j <;> simp [strandCurve, endLine, tangleBoundaryPoint, slabEndParam, endDir,
      faceSign, ex, ey]
  · obtain ⟨ex, ey⟩ := (he i t).2 (by simp at ht'; linarith)
    ext j
    fin_cases j <;> simp [strandCurve, endLine, tangleBoundaryPoint, slabEndParam, endDir,
      faceSign, ex, ey]
    ring

end IsStrands

namespace IsPushedStrands

/-- Strands on two sides that cross transversally have a generic projection. -/
theorem isGeneric (h : IsPushedStrands π σ x y)
    (hcross : ∀ i j, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1, x i t = x j t →
      deriv (x i) t ≠ deriv (x j) t) :
    h.isStraightBand.tangle.IsGeneric := by
  set T := h.isStraightBand.tangle
  have hs : ∀ i, T.shadow (.inl i) = fun t => (x i t, t) := fun i => funext fun t => by
    show ((!₂[x i t, y i t, t] : E) 0, (!₂[x i t, y i t, t] : E) 2) = _
    simp
  have hder : ∀ i t, deriv (T.shadow (.inl i)) t = (deriv (x i) t, 1) := fun i t => by
    rw [hs]
    exact (((h.contDiff i).1.differentiable (by simp) t).hasDerivAt.prodMk (hasDerivAt_id t)).deriv
  have hsame : ∀ i j, i ≠ j → σ i = σ j → ∀ t ∈ Icc (0 : ℝ) 1, x i t ≠ x j t :=
    fun i j hij hσ t ht => by
      rcases lt_or_gt_of_ne hij with hlt | hlt
      exacts [(h.order i j hlt hσ t ht).ne, (h.order j i hlt hσ.symm t ht).ne']
  refine ⟨fun c t _ => ?_, ?_, ?_⟩
  · rcases c with i | i
    · rw [hder]; simp
    · exact i.elim0
  · rintro ⟨i | i, t⟩ ⟨j | j, u⟩ ⟨k | k, v⟩ ht hu hv h₁ h₂ <;> try exact Fin.elim0 (by assumption)
    simp only [Tangle.Meets, hs, Prod.mk.injEq] at h₁ h₂
    obtain ⟨h₁, rfl⟩ := h₁
    obtain ⟨h₂, rfl⟩ := h₂
    by_contra hne
    simp only [Prod.mk.injEq, and_true, Sum.inl.injEq, not_or] at hne
    cases hi : σ i <;> cases hj : σ j <;> cases hk : σ k
    all_goals first
      | exact hsame i j hne.1 (hi.trans hj.symm) t ht h₁
      | exact hsame i k hne.2.1 (hi.trans hk.symm) t ht h₂
      | exact hsame j k hne.2.2 (hj.trans hk.symm) t ht (h₁.symm.trans h₂)
  · rintro ⟨i | i, t⟩ ⟨j | j, u⟩ ht hu hne h₁ <;> try exact Fin.elim0 (by assumption)
    simp only [Tangle.Meets, hs, Prod.mk.injEq] at h₁
    obtain ⟨h₁, rfl⟩ := h₁
    simp only [hder, mul_one, one_mul]
    exact sub_ne_zero.2 (hcross i j (fun e => hne (by rw [e])) t ht h₁)

/-- Strands on two sides are homotopic when pairs of different sides that are level in both
systems have the same order in both. -/
theorem slabHomotopic (h : IsPushedStrands π σ x y) (h' : IsPushedStrands π σ x' y')
    (hlevel : ∀ i j, σ i = true → σ j = false → ∀ t ∈ Icc (0 : ℝ) 1, y i t = y j t →
      y' i t = y' j t → 0 < (x i t - x j t) * (x' i t - x' j t)) :
    SlabHomotopic (permEnds π) (strandCurve x y, fun _ _ => sightVector)
      (strandCurve x' y', fun _ _ => sightVector) := by
  refine .of_segment h.isStraightBand.toIsSlabBand h'.isStraightBand.toIsSlabBand
    (fun r hr c d s hs t ht he => ?_) fun c t ht r hr => ?_
  · rcases c with i | i
    swap
    · exact i.elim0
    rcases d with j | j
    swap
    · exact j.elim0
    have e0 := congrArg (fun z : E => z 0) he
    have e1 := congrArg (fun z : E => z 1) he
    have e2 := congrArg (fun z : E => z 2) he
    simp [strandCurve] at e0 e1 e2
    obtain rfl : s = t := by linarith
    refine ⟨congrArg _ (by_contra fun hij => ?_), .inl rfl⟩
    have hr0 := hr.1
    have hr1 := sub_pos.2 hr.2
    have horder : ∀ i j, i < j → σ i = σ j →
        (1 - r) * x i s + r * x' i s < (1 - r) * x j s + r * x' j s := fun i j hlt hσ =>
      add_lt_add (mul_lt_mul_of_pos_left (h.order i j hlt hσ s hs) hr1)
        (mul_lt_mul_of_pos_left (h'.order i j hlt hσ s hs) hr0)
    have hmix : ∀ i j, σ i = true → σ j = false →
        (1 - r) * x i s + r * x' i s = (1 - r) * x j s + r * x' j s →
        (1 - r) * y i s + r * y' i s = (1 - r) * y j s + r * y' j s → False := by
      intro i j hi hj e0 e1
      have a := h.side i j hi hj s hs
      have b := h'.side i j hi hj s hs
      have hy : y i s = y j s := le_antisymm a (by nlinarith)
      have hy' : y' i s = y' j s := le_antisymm b (by nlinarith)
      have h₀ := hlevel i j hi hj s hs hy hy'
      have h₁ : ((1 - r) * (x i s - x j s) + r * (x' i s - x' j s)) * (x' i s - x' j s) = 0 :=
        mul_eq_zero_of_left (by linarith) _
      nlinarith [mul_pos hr1 h₀, mul_nonneg hr0.le (mul_self_nonneg (x' i s - x' j s))]
    cases hi : σ i <;> cases hj : σ j
    · rcases lt_or_gt_of_ne hij with hlt | hlt
      exacts [(horder i j hlt (by rw [hi, hj])).ne e0, (horder j i hlt (by rw [hi, hj])).ne' e0]
    · exact hmix j i hj hi e0.symm e1.symm
    · exact hmix i j hi hj e0 e1
    · rcases lt_or_gt_of_ne hij with hlt | hlt
      exacts [(horder i j hlt (by rw [hi, hj])).ne e0, (horder j i hlt (by rw [hi, hj])).ne' e0]
  · rcases c with i | i
    swap
    · exact i.elim0
    simp only [slabTimes, Sum.elim_inl] at ht ⊢
    rw [(h.hasDerivAt i t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht),
      (h'.hasDerivAt i t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
    refine LinearIndependent.pair_iff.2 fun a b he => ?_
    have e2 := congrArg (fun z : E => z 2) he
    have e1 := congrArg (fun z : E => z 1) he
    simp [sightVector] at e1 e2
    obtain rfl : a = 0 := by linarith
    simp at e1
    exact ⟨rfl, by linarith⟩

end IsPushedStrands

/-! ### Strands one above the other -/

/-- Strands run through at double speed, then others. -/
def stackStrand (π : Equiv.Perm (Fin m)) (f g : Fin m → ℝ → ℝ) (i : Fin m) (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then f i (2 * t) else g (π i) (2 * t - 1)

/-- Strands on two sides one above the other. -/
theorem IsPushedStrands.stack (h : IsPushedStrands π σ x y)
    (h' : IsPushedStrands π' (σ ∘ π.symm) x' y') :
    IsPushedStrands (π.trans π') σ (stackStrand π x x') (stackStrand π y y') := by
  obtain ⟨η, hη, he⟩ := h.ends
  obtain ⟨η', hη', he'⟩ := h'.ends
  have hpm : 0 < min (min η η') 1 := lt_min (lt_min hη hη') one_pos
  have hm₁ : min (min η η') 1 ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hm₂ : min (min η η') 1 ≤ η' := (min_le_left _ _).trans (min_le_right _ _)
  have hm₃ : min (min η η') 1 ≤ 1 := min_le_right _ _
  set μ := min (min η η') 1
  have hsm : ∀ {f g : Fin m → ℝ → ℝ}, (∀ i, ContDiff ℝ ∞ (f i)) → (∀ i, ContDiff ℝ ∞ (g i)) →
      ∀ (c : Fin m → ℝ), (∀ i t, 1 - μ < t → f i t = c i) →
        (∀ i t, t < μ → g (π i) t = c i) → ∀ i, ContDiff ℝ ∞ (stackStrand π f g i) := by
    intro f g hf hg c hfc hgc i
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    rcases lt_trichotomy t (1 / 2) with ht | ht | ht
    · exact ((hf i).comp (contDiff_const.mul contDiff_id)).contDiffAt.congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds ht) fun s hs => if_pos (le_of_lt hs))
    · refine (contDiffAt_const (c := c i)).congr_of_eventuallyEq (eventually_of_mem
        (Ioo_mem_nhds (show 1 / 2 - μ / 2 < t by linarith) (show t < 1 / 2 + μ / 2 by linarith))
        fun s hs => ?_)
      rw [stackStrand]
      split_ifs
      exacts [hfc i _ (by linarith [hs.1]), hgc i _ (by linarith [hs.2])]
    · exact ((hg (π i)).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt
        |>.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds ht) fun s hs =>
          if_neg (not_le.2 hs))
  have htime : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → (t ≤ 1 / 2 → 2 * t ∈ Icc (0 : ℝ) 1) ∧
      (¬ t ≤ 1 / 2 → 2 * t - 1 ∈ Icc (0 : ℝ) 1) := fun {t} ht =>
    ⟨fun h => ⟨by linarith [ht.1], by linarith⟩,
      fun h => ⟨by linarith [not_le.1 h], by linarith [ht.2]⟩⟩
  refine ⟨⟨fun i => ⟨hsm (fun i => (h.contDiff i).1) (fun i => (h'.contDiff i).1)
      (fun i => (π i : ℕ) + 1) (fun i t ht => ((he i t).2 (by linarith)).1)
      (fun i t ht => ((he' (π i) t).1 (by linarith)).1) i,
    hsm (fun i => (h.contDiff i).2) (fun i => (h'.contDiff i).2)
      (fun _ => 0) (fun i t ht => ((he i t).2 (by linarith)).2)
      (fun i t ht => ((he' (π i) t).1 (by linarith)).2) i⟩,
    ⟨μ / 2, half_pos hpm, fun i t => ⟨fun ht => ?_, fun ht => ?_⟩⟩, fun i j hij t ht => ?_⟩,
    fun i j hij hσ t ht => ?_, fun i j hi hj t ht => ?_⟩
  · simp only [stackStrand, if_pos (show t ≤ 1 / 2 by linarith)]
    exact (he i _).1 (by linarith)
  · simp only [stackStrand, if_neg (show ¬ t ≤ 1 / 2 by linarith)]
    exact (he' (π i) _).2 (by linarith)
  all_goals
    simp only [stackStrand]
    split_ifs with hle
  · exact h.apart i j hij _ ((htime ht).1 hle)
  · exact h'.apart _ _ (π.injective.ne hij) _ ((htime ht).2 hle)
  · exact h.order i j hij hσ _ ((htime ht).1 hle)
  · refine h'.order (π i) (π j) ?_ (by simpa using hσ) _ ((htime ht).2 hle)
    have := h.order i j hij hσ 1 (right_mem_Icc.2 zero_le_one)
    rw [((he i 1).2 (by linarith)).1, ((he j 1).2 (by linarith)).1] at this
    simpa using this
  · exact h.side i j hi hj _ ((htime ht).1 hle)
  · exact h'.side _ _ (by simpa using hi) (by simpa using hj) _ ((htime ht).2 hle)

/-- Strands one above the other consist of the framed points of the two in the halves. -/
theorem slabFramedPoints_stackStrand (h : IsStrands π x y) (h' : IsStrands π' x' y') :
    slabFramedPoints (strandCurve (stackStrand π x x') (stackStrand π y y'))
        (fun _ _ => sightVector) =
      slabHalfPoint 0 '' slabFramedPoints (strandCurve x y) (fun _ _ => sightVector) ∪
        slabHalfPoint 1 '' slabFramedPoints (strandCurve x' y') (fun _ _ => sightVector) := by
  obtain ⟨η, hη, he⟩ := h.ends
  obtain ⟨η', hη', he'⟩ := h'.ends
  have hlow : ∀ i t, t ≤ 1 / 2 →
      (strandCurve (stackStrand π x x') (stackStrand π y y') (.inl i) t, sightVector) =
        slabHalfPoint 0 (strandCurve x y (.inl i) (2 * t), sightVector) := fun i t ht => by
    have e₁ : stackStrand π x x' i t = x i (2 * t) := if_pos ht
    have e₂ : stackStrand π y y' i t = y i (2 * t) := if_pos ht
    refine Prod.ext ?_ ?_ <;> ext j <;> fin_cases j <;>
      simp [slabHalfPoint, slabHalf, strandCurve, sightVector, e₁, e₂]
  have hhigh : ∀ i t, 1 / 2 ≤ t →
      (strandCurve (stackStrand π x x') (stackStrand π y y') (.inl i) t, sightVector) =
        slabHalfPoint 1 (strandCurve x' y' (.inl (π i)) (2 * t - 1), sightVector) :=
      fun i t ht => by
    have key : stackStrand π x x' i t = x' (π i) (2 * t - 1) ∧
        stackStrand π y y' i t = y' (π i) (2 * t - 1) := by
      rcases eq_or_lt_of_le ht with rfl | ht
      · obtain ⟨ex, ey⟩ := (he i 1).2 (by linarith)
        obtain ⟨ex', ey'⟩ := (he' (π i) 0).1 hη'
        norm_num [stackStrand, ex, ey, ex', ey']
      · exact ⟨if_neg (not_le.2 ht), if_neg (not_le.2 ht)⟩
    refine Prod.ext ?_ ?_ <;> ext j <;> fin_cases j <;>
      simp [slabHalfPoint, slabHalf, strandCurve, sightVector, key.1, key.2]
  ext q
  simp only [slabFramedPoints, mem_iUnion, mem_image, mem_union]
  constructor
  · rintro ⟨i | i, t, ht, rfl⟩
    · simp only [slabTimes, Sum.elim_inl] at ht
      rcases le_total t (1 / 2) with hle | hle
      · exact .inl ⟨_, ⟨.inl i, 2 * t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩, (hlow i t hle).symm⟩
      · exact .inr ⟨_, ⟨.inl (π i), 2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩,
          (hhigh i t hle).symm⟩
    · exact i.elim0
  · rintro (⟨_, ⟨i | i, t, ht, rfl⟩, rfl⟩ | ⟨_, ⟨i | i, t, ht, rfl⟩, rfl⟩)
    · refine ⟨.inl i, t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [hlow i _ (by linarith [ht.2])]
      congr 3
      ring
    · exact i.elim0
    · refine ⟨.inl (π.symm i), (t + 1) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [hhigh _ _ (by linarith [ht.1]), Equiv.apply_symm_apply]
      congr 3
      ring
    · exact i.elim0

/-! ### The strands of an exchange -/

/-- Points that change their order are on different sides, the lower flagged `false`. -/
def IsExchange (π : Equiv.Perm (Fin m)) (σ : Fin m → Bool) : Prop :=
  ∀ i j, i < j → π j < π i → σ i = false ∧ σ j = true

/-- The first coordinates of the strands of an exchange. -/
def braidStrandX (π : Equiv.Perm (Fin m)) (i : Fin m) (t : ℝ) : ℝ :=
  ((i : ℕ) : ℝ) + 1 + braidProfile 1 t * (((π i : ℕ) : ℝ) - ((i : ℕ) : ℝ))

/-- The second coordinates of the strands of an exchange, pushed by `K` to the two sides. -/
def braidStrandY (K : ℝ) (σ : Fin m → Bool) (i : Fin m) (t : ℝ) : ℝ :=
  braidBump 1 t * if σ i then -K else K

/-- Where the exchange is not in progress nothing is pushed. -/
lemma braidBump_one_eq_zero_iff {t : ℝ} : braidBump 1 t = 0 ↔ t ≤ 1 / 8 ∨ 7 / 8 ≤ t := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact (mul_pos (Real.smoothTransition.pos_of_pos (show 0 < 8 * ((t - (1 - 1)) / 1) - 1 by
        linarith [hc.1]))
      (Real.smoothTransition.pos_of_pos (show 0 < 7 - 8 * ((t - (1 - 1)) / 1) by
        linarith [hc.2]))).ne' h
  · rintro (h | h)
    exacts [(braid_eq_zero one_pos (by linarith)).2, (braid_top one_pos (by linarith)).2]

lemma braidStrandX_eq_start {t : ℝ} (ht : t ≤ 1 / 8) (i : Fin m) :
    braidStrandX π i t = (i : ℕ) + 1 := by
  simp [braidStrandX, (braid_eq_zero (z := t) one_pos (by linarith)).1]

lemma braidStrandX_eq_top {t : ℝ} (ht : 7 / 8 ≤ t) (i : Fin m) :
    braidStrandX π i t = (π i : ℕ) + 1 := by
  simp [braidStrandX, (braid_top (z := t) one_pos (by linarith)).1]
  ring

namespace IsExchange

lemma lt_of_flag_eq (h : IsExchange π σ) {i j : Fin m} (hij : i < j) (hσ : σ i = σ j) :
    π i < π j := by
  refine lt_of_le_of_ne (le_of_not_gt fun hlt => ?_) (π.injective.ne hij.ne)
  obtain ⟨hi, hj⟩ := h i j hij hlt
  simp [hi, hj] at hσ

lemma refl (σ : Fin m → Bool) : IsExchange (Equiv.refl (Fin m)) σ :=
  fun _ _ hij hlt => absurd hlt hij.not_gt

/-- The strands of an exchange are pushed to two sides. -/
theorem isPushedStrands (h : IsExchange π σ) {K : ℝ} (hK : 0 < K) :
    IsPushedStrands π σ (braidStrandX π) (braidStrandY K σ) := by
  have horder : ∀ i j, i < j → σ i = σ j → ∀ t, braidStrandX π i t < braidStrandX π j t := by
    intro i j hij hσ t
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
    have h2 : ((π i : ℕ) : ℝ) + 1 ≤ (π j : ℕ) := by exact_mod_cast h.lt_of_flag_eq hij hσ
    have hτ := braidProfile_mem 1 t
    simp only [braidStrandX]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hτ.2),
      mul_le_mul_of_nonneg_left h2 hτ.1]
  refine ⟨⟨fun i => ⟨contDiff_const.add ((contDiff_braidProfile 1).mul contDiff_const),
      (contDiff_braidBump 1).mul contDiff_const⟩, ⟨1 / 8, by norm_num, fun i t =>
      ⟨fun ht => ⟨braidStrandX_eq_start ht.le i,
        by simp [braidStrandY, braidBump_one_eq_zero_iff.2 (.inl ht.le)]⟩,
      fun ht => ⟨braidStrandX_eq_top (by linarith) i,
        by simp [braidStrandY, braidBump_one_eq_zero_iff.2 (.inr (show 7 / 8 ≤ t by linarith))]⟩⟩⟩,
      fun i j hij t _ => ?_⟩, fun i j hij hσ t _ => horder i j hij hσ t, fun i j hi hj t _ => ?_⟩
  · by_cases hσ : σ i = σ j
    · rcases lt_or_gt_of_ne hij with hlt | hlt
      exacts [.inl (horder i j hlt hσ t).ne, .inl (horder j i hlt hσ.symm t).ne']
    · by_cases hb : braidBump 1 t = 0
      · refine .inl fun he => hij ?_
        rcases braidBump_one_eq_zero_iff.1 hb with ht | ht
        · rw [braidStrandX_eq_start ht, braidStrandX_eq_start ht] at he
          exact Fin.ext (by exact_mod_cast add_right_cancel he)
        · rw [braidStrandX_eq_top ht, braidStrandX_eq_top ht] at he
          exact π.injective (Fin.ext (by exact_mod_cast add_right_cancel he))
      · refine .inr fun he => ?_
        have := mul_left_cancel₀ hb he
        cases hi : σ i <;> cases hj : σ j <;> simp [hi, hj] at hσ this <;> linarith
  · simp only [braidStrandY, hi, hj, if_true, Bool.false_eq_true, if_false]
    nlinarith [braidBump_nonneg 1 t]

/-- The strands of an exchange cross transversally. -/
theorem deriv_ne {i j : Fin m} (hij : i ≠ j) {t : ℝ}
    (he : braidStrandX π i t = braidStrandX π j t) :
    deriv (braidStrandX π i) t ≠ deriv (braidStrandX π j) t := by
  intro hd
  have hne : ∀ {k l : Fin m}, k ≠ l → ((k : ℕ) : ℝ) ≠ (l : ℕ) := fun hkl e =>
    hkl (Fin.ext (by exact_mod_cast e))
  have hτ : 1 / 4 < t ∧ t < 1 / 2 := by
    constructor <;> by_contra ht <;> push Not at ht
    · have : braidProfile 1 t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [braidStrandX, this] at he
      exact hij (Fin.ext he)
    · have : braidProfile 1 t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      simp [braidStrandX, this] at he
      exact hne (π.injective.ne hij) (by linarith)
  have hD : ∀ k : Fin m, deriv (braidStrandX π k) t =
      deriv (braidProfile 1) t * (((π k : ℕ) : ℝ) - ((k : ℕ) : ℝ)) := fun k =>
    ((((contDiff_braidProfile 1).differentiable (by simp) t).hasDerivAt.mul_const _).const_add
      _).deriv
  have hpos : 0 < deriv (braidProfile 1) t := by
    have h1 : HasDerivAt (braidProfile 1)
        (deriv Real.smoothTransition (4 * t - 1) * 4) t := by
      have := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        (4 * t - 1)).hasDerivAt.comp t (((hasDerivAt_id t).const_mul 4).sub_const 1)
      rw [show braidProfile 1 = fun z => Real.smoothTransition (4 * z - 1) from
        funext fun z => by simp [braidProfile]]
      simpa [Function.comp_def] using this
    rw [h1.deriv]
    exact mul_pos (deriv_smoothTransition_pos (by linarith) (by linarith)) (by norm_num)
  rw [hD, hD] at hd
  have hd' := mul_left_cancel₀ hpos.ne' hd
  simp only [braidStrandX, hd'] at he
  exact hne hij (by linarith)

/-- The projection of the strands of an exchange is generic. -/
theorem isGeneric (h : IsExchange π σ) {K : ℝ} (hK : 0 < K) :
    (h.isPushedStrands hK).isStraightBand.tangle.IsGeneric := by
  exact (h.isPushedStrands hK).isGeneric fun i j hij t _ he => deriv_ne hij he

/-- Two exchanges one above the other are homotopic to that of the product. -/
theorem slabHomotopic_stack (h : IsExchange π σ) (h' : IsExchange π' (σ ∘ π.symm))
    (hc : IsExchange (π.trans π') σ) {K : ℝ} (hK : 0 < K) :
    SlabHomotopic (permEnds (π.trans π'))
      (strandCurve (braidStrandX (π.trans π')) (braidStrandY K σ), fun _ _ => sightVector)
      (strandCurve (stackStrand π (braidStrandX π) (braidStrandX π'))
        (stackStrand π (braidStrandY K σ) (braidStrandY K (σ ∘ π.symm))),
        fun _ _ => sightVector) := by
  refine (hc.isPushedStrands hK).slabHomotopic
    ((h.isPushedStrands hK).stack (h'.isPushedStrands hK)) fun i j hi hj t ht hy hy' => ?_
  have hij : i ≠ j := fun e => by simp [e, hj] at hi
  have hb : braidBump 1 t = 0 := by
    simp only [braidStrandY, hi, hj, if_true, Bool.false_eq_true, if_false] at hy
    exact (mul_eq_zero.1 (show braidBump 1 t * (2 * K) = 0 by linarith)).resolve_right
      (by positivity)
  have hpos : ∀ {k l : Fin m}, k ≠ l → (0 : ℝ) <
      (((k : ℕ) : ℝ) + 1 - (((l : ℕ) : ℝ) + 1)) * (((k : ℕ) : ℝ) + 1 - (((l : ℕ) : ℝ) + 1)) :=
    fun {k l} hkl => mul_self_pos.2 fun e => hkl (Fin.ext (by exact_mod_cast (by linarith :
      ((k : ℕ) : ℝ) = (l : ℕ))))
  have hY : ∀ {s : ℝ} {τ : Fin m → Bool} {k l : Fin m}, τ k = true → τ l = false →
      braidStrandY K τ k s = braidStrandY K τ l s → braidBump 1 s = 0 := fun {s τ k l} hk hl e => by
    simp only [braidStrandY, hk, hl, if_true, Bool.false_eq_true, if_false] at e
    exact (mul_eq_zero.1 (show braidBump 1 s * (2 * K) = 0 by linarith)).resolve_right
      (by positivity)
  simp only [stackStrand] at hy' ⊢
  rcases braidBump_one_eq_zero_iff.1 hb with hs | hs
  · simp only [if_pos (show t ≤ 1 / 2 by linarith)] at hy' ⊢
    have h2 : 2 * t ≤ 1 / 8 :=
      (braidBump_one_eq_zero_iff.1 (hY hi hj hy')).resolve_right (by linarith)
    rw [braidStrandX_eq_start hs, braidStrandX_eq_start hs, braidStrandX_eq_start h2,
      braidStrandX_eq_start h2]
    exact hpos hij
  · simp only [if_neg (show ¬ t ≤ 1 / 2 by linarith)] at hy' ⊢
    have h2 : 7 / 8 ≤ 2 * t - 1 :=
      (braidBump_one_eq_zero_iff.1 (hY (τ := σ ∘ π.symm) (by simpa using hi) (by simpa using hj)
        hy')).resolve_left (by linarith)
    rw [braidStrandX_eq_top hs, braidStrandX_eq_top hs, braidStrandX_eq_top h2,
      braidStrandX_eq_top h2]
    exact hpos (π'.injective.ne (π.injective.ne hij))

end IsExchange

end Canon
