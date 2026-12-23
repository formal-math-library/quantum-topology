/-
The crossing lemma: a strand in crossing position slides over the handle of the dent.
-/
import Canon.Lemmas.Skein.Relative.CocoreSlide.StrandChart
import Canon.Lemmas.Skein.Relative.CocoreSlide.Implant
import Canon.Lemmas.Skein.Relative.CocoreSweep
import Canon.Lemmas.Skein.SlideShear
import Canon.Lemmas.Skein.Relative.IsoDiff
import Canon.Lemmas.Skein.Relative.DentNhd

/-!
# The crossing lemma

Let `D` be a smooth embedding of the plane in a surface `F`, and let `K` be a relative framed
link of the dented thickened surface in crossing position with respect to the centre lines of a
parametrisation (`Skein.Dent.IsCrossingPosition`): over a square about the point `c` it is a
straight strip of width `ρ` in the direction `e`, its centre line in the middle.  The cocores over
the two points `c ± (3ρ/4) turn e` beside the strip miss `K`.  This file proves that `K`, pushed
off the one cocore and off the other into the complement `Skein.Dent.outer D` of the open
cylinder, gives two relative framed links the second of which is a slide of the first over the
handle.

In the chart `Skein.Dent.strandChart` around the strand the link is the straight strip
`Skein.slideStrip 0` and the pillar over the disc of radius `ρ` about `c` is the standard
cylinder.  A compactly supported isotopy of `ℝ³` sweeps the straight strip to the strip
`Skein.slideStrip 1` beside the cylinder; implanted in the chart it moves `K` through the cocore
on the one side and not through the cocore on the other side.  The same in the opposite frame
gives the strip `Skein.slideStrip (-1)`.  The radial push which carries the thin pillar onto the
handle carries the vertical line over `c` onto the cocore over `D 0` and both moved links into
the complement of the open cylinder; in the pushed chart the sweep from the one strip to the
other crosses this cocore once and transversely (`Skein.isArcSlide_of_sweep`).

## Main results

* `Skein.exists_isCompactIsotopy_slideStrip_zero`: the sweep.
* `Skein.Dent.exists_relBandIsotopic_slideStrip_one`: one sideways move of the strand.
* `Skein.Dent.exists_isArcSlide_of_isCrossingPosition`: the crossing lemma.
-/

open Set Function

open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Skein

open BallStandard

/-! ### The sweep -/

/-- The maps of a compactly supported isotopy of `ℝ³` supported in the cube of half-width `5 / 2`
preserve the standard ball. -/
theorem Fibred.IsCompactIsotopy.mem_standardBall {D : ℝ → E3 → E3}
    (hD : Fibred.IsCompactIsotopy D (centredCube (5 / 2))) (s : ℝ) {p : E3}
    (hp : p ∈ standardBall) : D s p ∈ standardBall := by
  have hcube : centredCube (5 / 2) ⊆ standardBall := fun p hp i => (hp i).trans (by norm_num)
  by_cases hpc : p ∈ centredCube (5 / 2)
  · refine hcube ?_
    by_contra hq
    have he : D s p = p := (hD.2.2.1 s).1 (hD.2.2.2.2.2 s _ hq)
    exact hq (he.symm ▸ hpc)
  · rwa [hD.2.2.2.2.2 s p hpc]

/-- The coefficient of the small shear is nonnegative. -/
theorem slideCoeff_nonneg (s : ℝ) (p : E3) : 0 ≤ slideCoeff s p :=
  mul_nonneg (div_nonneg (Real.smoothTransition.nonneg s) (by norm_num))
    (mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
      (Real.smoothTransition.nonneg _))

/-- **Sweeping a strip to one side of the axis.**  There is a compactly supported isotopy of
`ℝ³`, supported in the cube of half-width `5 / 2`, whose map at the time `1` carries the part in
the standard ball of the straight strip onto that of the slide strip on the side `y > 0` of the
third coordinate axis and the first coordinate axis onto the middle line of this strip, and which
never decreases the second coordinate. -/
theorem exists_isCompactIsotopy_slideStrip_zero :
    ∃ D : ℝ → E3 → E3, Fibred.IsCompactIsotopy D (centredCube (5 / 2)) ∧
      D 1 '' (slideStrip 0 ∩ standardBall) = slideStrip 1 ∩ standardBall ∧
      D 1 '' ({p | p 2 = 0 ∧ p 1 = 0} ∩ standardBall) =
        {p | p 2 = 0 ∧ p 1 = plateau (p 0)} ∩ standardBall ∧
      ∀ s p, p 1 ≤ D s p 1 := by
  refine ⟨_, isCompactIsotopy_slideCoeff.iterate 60, ?_, ?_, fun s p => ?_⟩
  · have hn : ∀ n : ℕ, n ≤ 60 →
        (fun x : E3 => x + slideCoeff 1 x • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))^[n] ''
          (slideStrip 0 ∩ standardBall) = slideStrip (n / 60) ∩ standardBall := by
      intro n
      induction n with
      | zero =>
        intro _
        simp
      | succ n ih =>
        intro hn
        have hn' : (n : ℝ) ≤ 59 := by exact_mod_cast Nat.le_of_succ_le_succ hn
        rw [Function.iterate_succ', image_comp, ih (Nat.le_of_succ_le hn),
          image_slideStrip_inter_standardBall
            (by linarith [div_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (by norm_num : (0:ℝ) ≤ 60)])
            (by linarith)]
        congr 2
        push_cast
        ring
    have h := hn 60 le_rfl
    have e : ((60 : ℕ) : ℝ) / 60 = 1 := by norm_num
    rw [e] at h
    exact h
  · have hg : ∀ p : E3, p 2 = 0 → p 1 = 0 →
        (fun x : E3 => x + slideCoeff 1 x • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))^[60] p =
          p + plateau (p 0) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
      intro p h2 h1
      rw [iterate_slideCoeff_graph 1 (ε := 0) (by norm_num) (by norm_num) h2 (by rw [h1, zero_mul]),
        Real.smoothTransition.one]
      norm_num
    ext q
    simp only [mem_inter_iff, mem_ofPred_eq, mem_image, mem_standardBall_iff]
    constructor
    · rintro ⟨p, ⟨⟨h2, h1⟩, hB⟩, rfl⟩
      rw [hg p h2 h1]
      have hpl : |plateau (p 0)| ≤ 1 := by
        rw [plateau, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      simp [h2, h1, hB.1, hpl.trans (by norm_num : (1 : ℝ) ≤ 3)]
    · rintro ⟨⟨h2, h1⟩, hB⟩
      refine ⟨q - plateau (q 0) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ),
        by simp [h2, h1, hB.1], ?_⟩
      rw [hg _ (by simp [h2]) (by simp [h1])]
      simp
  · have hn : ∀ (n : ℕ) (q : E3), q 1 ≤
        (fun x : E3 => x + slideCoeff s x • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))^[n] q 1 := by
      intro n
      induction n with
      | zero => intro q; simp
      | succ n ih =>
        intro q
        rw [Function.iterate_succ_apply]
        refine le_trans ?_ (ih _)
        have : (q + slideCoeff s q • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 =
            q 1 + slideCoeff s q := by simp
        rw [this]
        linarith [slideCoeff_nonneg s q]
    exact hn 60 p

/-! ### The strips and the cylinder -/

/-- The slide strips on the two sides of the third coordinate axis miss the standard
cylinder. -/
theorem disjoint_slideStrip_standardCylinder {ε : ℝ} (hε : |ε| = 1) :
    Disjoint (slideStrip ε) standardCylinder := by
  rw [disjoint_left]
  rintro p ⟨-, hp1⟩ hpc
  have hpc' : p 0 * p 0 + p 1 * p 1 ≤ 1 / 4 := hpc
  have hpl : plateau (p 0) = 1 :=
    Real.smoothTransition.one_of_one_le (by nlinarith [mul_self_nonneg (p 1)])
  rw [hpl, mul_one] at hp1
  have h1 := abs_le.1 hp1
  have hp0 := mul_self_nonneg (p 0)
  rcases (abs_eq (zero_le_one' ℝ)).1 hε with h | h <;> rw [h] at h1
  · nlinarith [mul_nonneg (by linarith [h1.1] : (0 : ℝ) ≤ p 1 - 3 / 4)
      (by linarith [h1.1] : (0 : ℝ) ≤ p 1 + 3 / 4)]
  · nlinarith [mul_nonneg (by linarith [h1.2] : (0 : ℝ) ≤ -p 1 - 3 / 4)
      (by linarith [h1.2] : (0 : ℝ) ≤ -p 1 + 3 / 4)]

namespace Dent

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H' F] {D : EuclideanSpace ℝ (Fin 2) → F} {c e : EuclideanSpace ℝ (Fin 2)}
  {ρ : ℝ} {τ : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- The chart around a strand is a local diffeomorphism. -/
theorem isLocalDiffeomorph_strandChart [IsManifold J ∞ F] (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) (he : ‖e‖ = 1)
    (hρ : ρ ≠ 0) (hτ : ContDiff ℝ ∞ τ) (hτ1 : ∀ v, τ v ∈ Ioo (3 / 4 : ℝ) 1) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod (𝓡∂ 1)) ∞
      (strandChart D c e ρ τ) := by
  have : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos (by omega)
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  intro p
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun y => (contMDiff_strandChart hD c e ρ hτ hτ1).contMDiffAt)
    (bijective_mfderiv_strandChart hJ hD he hρ hτ hτ1 p)

/-- **One sideways move.**  A parametrised relative framed link of the dented thickened surface
which, in the chart around a strand, is the straight flat strip with its centre line in the
middle, and which misses the cocore over the point `c - (3ρ/4) turn e` beside the strip, is joined
in the complement of this cocore to one which in the chart is the strip passing the pillar on the
other side, with its centre line in the middle, and which agrees with it outside the chart. -/
theorem exists_relBandIsotopic_slideStrip_one [T2Space F] [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (hρ : 0 < ρ) (he : ‖e‖ = 1) (hcρ : ‖c‖ + 9 * ρ < 1)
    (hτ : ContDiff ℝ ∞ τ) (hτ1 : ∀ v, τ v ∈ Ioo (3 / 4 : ℝ) 1) {k n m : ℕ}
    {ξ : Fin k → ℝ → F × unitInterval} {b : Fin n → ℝ × ℝ → F × unitInterval}
    {a : Fin m → ℝ × ℝ → F × unitInterval}
    (hK : IsRelLinkParam (J.prod (𝓡∂ 1)) (dented D) ξ b a)
    (hKd : Disjoint (bandSet b ∪ arcSet a) (cocore D (c - (3 * ρ / 4) • turn e)))
    (hKχ : (bandSet b ∪ arcSet a) ∩ strandChart D c e ρ τ '' standardBall =
      strandChart D c e ρ τ '' (slideStrip 0 ∩ standardBall))
    (hCχ : relCoreSet b a ∩ strandChart D c e ρ τ '' standardBall =
      strandChart D c e ρ τ '' ({p | p 2 = 0 ∧ p 1 = 0} ∩ standardBall)) :
    ∃ (b' : Fin n → ℝ × ℝ → F × unitInterval) (a' : Fin m → ℝ × ℝ → F × unitInterval),
      IsRelLinkParam (J.prod (𝓡∂ 1)) (dented D) ξ b' a' ∧
      Directed.RelBandIsotopic (J.prod (𝓡∂ 1)) (dented D \ cocore D (c - (3 * ρ / 4) • turn e)) ξ
        (bandSet b ∪ arcSet a) (bandSet b' ∪ arcSet a') ∧
      (bandSet b' ∪ arcSet a') ∩ strandChart D c e ρ τ '' standardBall =
        strandChart D c e ρ τ '' (slideStrip 1 ∩ standardBall) ∧
      (bandSet b' ∪ arcSet a') \ strandChart D c e ρ τ '' standardBall =
        (bandSet b ∪ arcSet a) \ strandChart D c e ρ τ '' standardBall ∧
      relCoreSet b' a' ∩ strandChart D c e ρ τ '' standardBall =
        strandChart D c e ρ τ '' ({p | p 2 = 0 ∧ p 1 = plateau (p 0)} ∩ standardBall) := by
  have hDo := isOpenEmbedding_of_isSmoothEmbedding_plane hJ hD
  have hinj : Injective D := hD.isEmbedding.injective
  have hcl := CocorePush.isClosed_cocore D (c - (3 * ρ / 4) • turn e)
  obtain ⟨S, hS, hS1, hSc, hSmono⟩ := exists_isCompactIsotopy_slideStrip_zero
  have hKN : IsRelLinkParam (J.prod (𝓡∂ 1))
      (dented D \ cocore D (c - (3 * ρ / 4) • turn e)) ξ b a :=
    (isRelLinkParam_diff_iff hcl).2 ⟨hK, hKd⟩
  have hmove : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ slideStrip 0 ∩ standardBall,
      strandChart D c e ρ τ (S s p) ∈
        interior (dented D \ cocore D (c - (3 * ρ / 4) • turn e)) := by
    intro s hs p hp
    rw [interior_sdiff_of_isClosed hcl]
    refine ⟨strandChart_mem_interior_dented hDo he hρ hcρ (hS.mem_standardBall s hp.2),
      fun hmem => ?_⟩
    rw [strandChart_mem_cocore_iff hinj] at hmem
    have h1 := inner_strandPlane_sub_turn (c := c) (ρ := ρ) he (S s p)
    have hee : ⟪turn e, turn e⟫ = 1 := by
      rw [inner_turn_turn, real_inner_self_eq_norm_sq, he, one_pow]
    rw [hmem, sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, hee] at h1
    have h2 := hSmono s p
    have h3 : |p 1 - 0 * plateau (p 0)| ≤ 1 / 4 := hp.1.2
    rw [zero_mul, sub_zero] at h3
    have h4 := (abs_le.1 h3).1
    nlinarith
  obtain ⟨b', a', hp', hiso, hin, hout, hc'⟩ := hKN.exists_relBandIsotopic_implant
    (injective_strandChart hinj he hρ.ne')
    (isLocalDiffeomorph_strandChart hJ hD he hρ.ne' hτ hτ1) hS hKχ hCχ hmove
  exact ⟨b', a', ((isRelLinkParam_diff_iff hcl).1 hp').1, hiso, by rw [hin, hS1], hout,
    by rw [hc', hSc]⟩

/-! ### The opposite frame -/

omit [TopologicalSpace F] in
/-- In the frame `-e` the chart is the chart in the frame `e` after the half turn about the
third coordinate axis. -/
theorem strandChart_neg (D : EuclideanSpace ℝ (Fin 2) → F) (c e : EuclideanSpace ℝ (Fin 2))
    (ρ : ℝ) (τ : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    strandChart D c (-e) ρ τ p = strandChart D c e ρ τ !₂[-p 0, -p 1, p 2] := by
  unfold strandChart
  rw [strandPlane_neg]
  rfl

omit [TopologicalSpace F] in
/-- The image of a set under the chart in the frame `-e` is the image of the turned set under
the chart in the frame `e`. -/
theorem image_strandChart_neg {T T' : Set (EuclideanSpace ℝ (Fin 3))}
    (h : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ T ↔ !₂[-p 0, -p 1, p 2] ∈ T') :
    strandChart D c (-e) ρ τ '' T = strandChart D c e ρ τ '' T' := by
  have hh : ∀ p : EuclideanSpace ℝ (Fin 3),
      (!₂[-(!₂[-p 0, -p 1, p 2] : EuclideanSpace ℝ (Fin 3)) 0,
        -(!₂[-p 0, -p 1, p 2] : EuclideanSpace ℝ (Fin 3)) 1,
        (!₂[-p 0, -p 1, p 2] : EuclideanSpace ℝ (Fin 3)) 2] : EuclideanSpace ℝ (Fin 3)) = p := by
    intro p
    ext k
    fin_cases k <;> simp
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, (h p).1 hp, (strandChart_neg D c e ρ τ p).symm⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨!₂[-p 0, -p 1, p 2], (h _).2 ?_, ?_⟩
    · rwa [hh]
    · rw [strandChart_neg, hh]

omit [TopologicalSpace F] in
/-- The charts in the frames `e` and `-e` have the same image of the standard ball. -/
theorem image_strandChart_neg_standardBall :
    strandChart D c (-e) ρ τ '' standardBall = strandChart D c e ρ τ '' standardBall := by
  refine image_strandChart_neg fun p => ?_
  simp only [mem_standardBall_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, abs_neg]

omit [TopologicalSpace F] in
/-- The slide strip of parameter `ε` in the chart in the frame `-e` is the slide strip of
parameter `-ε` in the chart in the frame `e`. -/
theorem image_strandChart_neg_slideStrip (ε : ℝ) :
    strandChart D c (-e) ρ τ '' (slideStrip ε ∩ standardBall) =
      strandChart D c e ρ τ '' (slideStrip (-ε) ∩ standardBall) := by
  refine image_strandChart_neg fun p => ?_
  have hpl : plateau (-p 0) = plateau (p 0) := by simp [plateau]
  simp only [mem_inter_iff, mem_standardBall_iff, slideStrip, mem_ofPred_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, abs_neg, hpl]
  rw [show -p 1 - -ε * plateau (p 0) = -(p 1 - ε * plateau (p 0)) by ring, abs_neg]

omit [TopologicalSpace F] in
/-- The middle line of the slide strip of parameter `ε` in the chart in the frame `-e` is that of
the slide strip of parameter `-ε` in the chart in the frame `e`. -/
theorem image_strandChart_neg_graph (ε : ℝ) :
    strandChart D c (-e) ρ τ '' ({p | p 2 = 0 ∧ p 1 = ε * plateau (p 0)} ∩ standardBall) =
      strandChart D c e ρ τ '' ({p | p 2 = 0 ∧ p 1 = -ε * plateau (p 0)} ∩ standardBall) := by
  refine image_strandChart_neg fun p => ?_
  have hpl : plateau (-p 0) = plateau (p 0) := by simp [plateau]
  simp only [mem_inter_iff, mem_standardBall_iff, mem_ofPred_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, abs_neg, hpl,
    neg_mul, neg_inj]

/-! ### The crossing lemma -/

omit [TopologicalSpace F] in
/-- A set which in the chart around a strand is a slide strip beside the pillar, and outside the
chart agrees with a set in crossing position, misses the pillar. -/
theorem disjoint_pillar_of_inter_image_strandChart (hD : Injective D) (he : ‖e‖ = 1)
    (hρ : 0 < ρ) (hτ1 : ∀ v, τ v ∈ Ioo (3 / 4 : ℝ) 1) {K K' : Set (F × unitInterval)}
    (hK : ∀ (x y : ℝ) (t : unitInterval), |x| ≤ 6 * ρ → |y| ≤ 6 * ρ →
      ((D (c + x • e + y • turn e), t) ∈ K ↔
        |y| ≤ ρ / 2 ∧ (t : ℝ) = τ (c + x • e + y • turn e)))
    {ε : ℝ} (hε : |ε| = 1)
    (hin : K' ∩ strandChart D c e ρ τ '' standardBall =
      strandChart D c e ρ τ '' (slideStrip ε ∩ standardBall))
    (hout : K' \ strandChart D c e ρ τ '' standardBall =
      K \ strandChart D c e ρ τ '' standardBall) :
    Disjoint K' (pillar D c ρ) := by
  rw [disjoint_left]
  intro x hx hxp
  by_cases hxB : x ∈ strandChart D c e ρ τ '' standardBall
  · have h1 : x ∈ strandChart D c e ρ τ '' (slideStrip ε ∩ standardBall) := hin ▸ ⟨hx, hxB⟩
    obtain ⟨p, hp, rfl⟩ := h1
    exact disjoint_left.1 (disjoint_slideStrip_standardCylinder hε) hp.1
      ((strandChart_mem_pillar_iff hD he hρ p).1 hxp)
  · have h1 : x ∈ K \ strandChart D c e ρ τ '' standardBall := hout ▸ ⟨hx, hxB⟩
    exact hxB (mem_image_strandChart_of_mem_pillar he hρ hτ1 hK h1.1 hxp)

/-- **The crossing lemma.**  A parametrised relative framed link of the dented thickened surface
in crossing position is isotopic, in the complements of the cocores over the two points beside its
strip, to two relative framed links of the complement of the open cylinder, the second of which
is obtained from the first by a slide over the handle. -/
theorem exists_isArcSlide_of_isCrossingPosition [T2Space F] [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (o : Manifold.Orientation (J.prod (𝓡∂ 1)) (F × unitInterval))
    {c e : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} (hρ : 0 < ρ) (he : ‖e‖ = 1)
    (hcρ : ‖c‖ + 9 * ρ < 1) {k n m : ℕ} {ξ : Fin k → ℝ → F × unitInterval}
    (hξ : IsFramedPoints (J.prod (𝓡∂ 1)) (outer D) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) < 5 / 8)
    {b : Fin n → ℝ × ℝ → F × unitInterval} {a : Fin m → ℝ × ℝ → F × unitInterval}
    (hK : IsRelLinkParam (J.prod (𝓡∂ 1)) (dented D) ξ b a)
    (hpos : IsCrossingPosition D c e ρ (bandSet b ∪ arcSet a) (relCoreSet b a)) :
    ∃ A B : Set (F × unitInterval),
      Directed.IsArcSlide o (outer D)
        ((D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)})
        ((D '' Metric.sphere 0 1) ×ˢ {t : unitInterval | (t : ℝ) = 7 / 8}) ξ A B ∧
      Relation.EqvGen (Directed.RelBandIsotopic (J.prod (𝓡∂ 1))
        (dented D \ cocore D (c + (3 * ρ / 4) • turn e)) ξ) (bandSet b ∪ arcSet a) A ∧
      Relation.EqvGen (Directed.RelBandIsotopic (J.prod (𝓡∂ 1))
        (dented D \ cocore D (c - (3 * ρ / 4) • turn e)) ξ) (bandSet b ∪ arcSet a) B := by
  obtain ⟨τ, hτ, hτ1, hKτ'⟩ := hpos
  have hKτ := fun x y t hx hy => (hKτ' x y t hx hy).1
  have hCτ := fun x y t hx hy => (hKτ' x y t hx hy).2
  set K : Set (F × unitInterval) := bandSet b ∪ arcSet a with hKdef
  have hinj : Injective D := hD.isEmbedding.injective
  have hne : ‖-e‖ = 1 := by rw [norm_neg, he]
  have hturn : turn (-e) = -turn e := by
    have := turn_smul (-1) e
    rwa [neg_one_smul, neg_one_smul] at this
  have hc' : ‖c‖ + ρ < 1 := by linarith
  have hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ((ξ i t).2 : ℝ) ≤ 5 / 8 := fun i t ht => by
    linarith [(hc i t ht).2]
  -- the strand in the chart
  have hKχ := inter_image_strandChart hρ hτ1 hKτ
  have hCχ := inter_image_strandChart_centre hρ hτ1 hCτ
  -- the strand misses the cocores over the two points beside it
  have hmiss : ∀ y : ℝ, |y| = 3 * ρ / 4 → Disjoint K (cocore D (c + y • turn e)) := by
    intro y hy
    rw [disjoint_left]
    rintro ⟨x, t⟩ hx ⟨hx1, -⟩
    have hx1' : x = D (c + y • turn e) := hx1
    have h := (hKτ 0 y t (by rw [abs_zero]; positivity) (by rw [hy]; linarith)).1
      (by rwa [zero_smul, add_zero, ← hx1'])
    rw [hy] at h
    linarith [h.1]
  have hmissP : Disjoint K (cocore D (c - (3 * ρ / 4) • turn e)) := by
    have h := hmiss (-(3 * ρ / 4)) (by rw [abs_neg, abs_of_pos (by positivity)])
    rwa [neg_smul, ← sub_eq_add_neg] at h
  have hmissM : Disjoint K (cocore D (c + (3 * ρ / 4) • turn e)) :=
    hmiss (3 * ρ / 4) (abs_of_pos (by positivity))
  -- the two points beside the strand lie in the thin disc
  have hq : ∀ y : ℝ, |y| = 3 * ρ / 4 → c + y • turn e ∈ Metric.closedBall c ρ := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      hy, norm_turn, he, mul_one]
    linarith
  have hqP : c - (3 * ρ / 4) • turn e ∈ Metric.closedBall c ρ := by
    have h := hq (-(3 * ρ / 4)) (by rw [abs_neg, abs_of_pos (by positivity)])
    rwa [neg_smul, ← sub_eq_add_neg] at h
  have hqM : c + (3 * ρ / 4) • turn e ∈ Metric.closedBall c ρ :=
    hq (3 * ρ / 4) (abs_of_pos (by positivity))
  -- the strand moved to the side of `turn e`
  obtain ⟨bp, ap, hpP, hisoP, hinP, houtP, -⟩ :=
    exists_relBandIsotopic_slideStrip_one hJ hD hρ he hcρ hτ hτ1 hK hmissP hKχ hCχ
  -- the strand moved to the opposite side
  have hKχ' : K ∩ strandChart D c (-e) ρ τ '' standardBall =
      strandChart D c (-e) ρ τ '' (slideStrip 0 ∩ standardBall) := by
    rw [image_strandChart_neg_standardBall, image_strandChart_neg_slideStrip, neg_zero]
    exact hKχ
  have hCχ' : relCoreSet b a ∩ strandChart D c (-e) ρ τ '' standardBall =
      strandChart D c (-e) ρ τ '' ({p | p 2 = 0 ∧ p 1 = 0} ∩ standardBall) := by
    have h := image_strandChart_neg_graph (D := D) (c := c) (e := e) (ρ := ρ) (τ := τ) 0
    simp only [zero_mul, neg_zero] at h
    rw [image_strandChart_neg_standardBall, h]
    exact hCχ
  have hmissM' : Disjoint K (cocore D (c - (3 * ρ / 4) • turn (-e))) := by
    rwa [hturn, smul_neg, sub_neg_eq_add]
  obtain ⟨bm, am, hpM, hisoM, hinM, houtM, hcoreM⟩ :=
    exists_relBandIsotopic_slideStrip_one hJ hD hρ hne hcρ hτ hτ1 hK hmissM' hKχ' hCχ'
  rw [hturn, smul_neg, sub_neg_eq_add] at hisoM
  rw [image_strandChart_neg_standardBall, image_strandChart_neg_slideStrip] at hinM
  rw [image_strandChart_neg_standardBall] at houtM
  have hcoreM' : relCoreSet bm am ∩ strandChart D c e ρ τ '' standardBall =
      strandChart D c e ρ τ '' ({p | p 2 = 0 ∧ p 1 = -plateau (p 0)} ∩ standardBall) := by
    have h := image_strandChart_neg_graph (D := D) (c := c) (e := e) (ρ := ρ) (τ := τ) 1
    simp only [one_mul, neg_mul] at h
    rw [← h, ← image_strandChart_neg_standardBall]
    exact hcoreM
  set Kp : Set (F × unitInterval) := bandSet bp ∪ arcSet ap with hKpdef
  set Km : Set (F × unitInterval) := bandSet bm ∪ arcSet am with hKmdef
  -- the two moved links miss the thin pillar
  have hKp : Directed.IsRelLink (J.prod (𝓡∂ 1)) (dented D) ξ Kp := ⟨n, m, bp, ap, hpP, hKpdef⟩
  have hKm : Directed.IsRelLink (J.prod (𝓡∂ 1)) (dented D) ξ Km := ⟨n, m, bm, am, hpM, hKmdef⟩
  have hdP : Disjoint Kp (pillar D c ρ) :=
    disjoint_pillar_of_inter_image_strandChart hinj he hρ hτ1 hKτ (abs_one) hinP houtP
  have hdM : Disjoint Km (pillar D c ρ) :=
    disjoint_pillar_of_inter_image_strandChart hinj he hρ hτ1 hKτ
      (by rw [abs_neg, abs_one]) hinM houtM
  -- the push of the thin pillar onto the handle
  obtain ⟨hw, hσ, hcw, hrr⟩ := pillar_push_param hρ hc'
  have hσ' : 1 - ρ ∈ Ico (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2⟩
  set P := CocorePush.pushMap D ((1 - ρ)⁻¹ • c) (1 - ρ)
  have hP : Injective P :=
    LeftInverse.injective (CocorePush.pullMap_pushMap hinj _ hσ')
  set ψ : EuclideanSpace ℝ (Fin 3) → F × unitInterval := P ∘ strandChart D c e ρ τ
  have hψ : Injective ψ := hP.comp (injective_strandChart hinj he hρ.ne')
  have hψball : ∀ x ∈ ψ '' standardBall, 3 / 4 < ((x.2 : unitInterval) : ℝ) := by
    rintro _ ⟨p, -, rfl⟩
    exact (strandLevel_mem_Ioo _).1
  have hψsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod (𝓡∂ 1)) ∞ ψ :=
    (CocorePush.contMDiff_pushMap hJ hD hw.le hσ').comp (contMDiff_strandChart hD c e ρ hτ hτ1)
  have : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos (by omega)
  have hψloc : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod (𝓡∂ 1)) ∞ ψ := by
    have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
    intro p
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun y => hψsm.contMDiffAt) ?_
    refine Fibred.bijective_mfderiv_of_leftInverse
      (g := strandChartInv D c e ρ τ ∘ CocorePush.pullMap D ((1 - ρ)⁻¹ • c) (1 - ρ))
      (by rw [Module.finrank_prod, hJ]; simp) (hψsm.mdifferentiableAt (by simp)) ?_ fun q => ?_
    · refine MDifferentiableAt.comp _ ?_
        ((CocorePush.contMDiff_pullMap hJ hD hw.le _).mdifferentiableAt (by simp))
      change MDifferentiableAt _ _ (strandChartInv D c e ρ τ)
        (CocorePush.pullMap D _ _ (CocorePush.pushMap D _ _ (strandChart D c e ρ τ p)))
      rw [CocorePush.pullMap_pushMap hinj _ hσ']
      exact (contMDiffAt_strandChartInv hJ hD c e ρ hτ hτ1 p).mdifferentiableAt (by simp)
    · simp only [ψ, P, comp_apply, CocorePush.pullMap_pushMap hinj _ hσ',
        strandChartInv_strandChart hinj he hρ.ne']
  have hpush : ∀ (p : EuclideanSpace ℝ (Fin 3)), ψ p =
      (D (CocorePush.pushPlane ((1 - ρ)⁻¹ • c) (1 - ρ) (strandPlane c e ρ p)),
        (strandChart D c e ρ τ p).2) := by
    intro p
    have ht : 3 / 4 ≤ ((strandChart D c e ρ τ p).2 : ℝ) := (strandLevel_mem_Ioo _).1.le
    change CocorePush.pushMap D _ _ (D (strandPlane c e ρ p), (strandChart D c e ρ τ p).2) = _
    rw [CocorePush.pushMap_apply hinj, CocorePush.heightCut_of_ge ht, mul_one]
  -- the pushed parametrisation
  have hcirc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ regionBoundary (J.prod (𝓡∂ 1)) (dented D) :=
    fun i t ht => circle_prod_subset_regionBoundary_dent hD.contMDiff.continuous hinj
      (hc i t ht).1 (by linarith [(hc i t ht).2])
  have hpA : IsRelLinkParam (J.prod (𝓡∂ 1)) (dented D) ξ
      (fun i q => P (bm i q)) (fun j q => P (am j q)) := by
    refine hpM.regionPush (CocorePush.isRegionPush_pushMap hJ hD hw hσ' hξh isOpen_univ
      (subset_univ _) fun x hx => ?_) hcirc
    by_cases hxp : x ∈ pillar D ((1 - ρ) • (1 - ρ)⁻¹ • c) (1 - (1 - ρ))
    · exact Or.inr (CocorePush.pushMap_mem_pillar_of_mem_pillar hinj hw.le hσ' hxp)
    · exact Or.inl (CocorePush.pushMap_mem_outer_of_notMem_pillar hinj hw hσ' hx.1 hxp)
  have hsets : bandSet (fun i q => P (bm i q)) ∪ arcSet (fun j q => P (am j q)) = P '' Km :=
    (image_bandSet_union_arcSet P bm am).symm
  have himg : ∀ S : Set (EuclideanSpace ℝ (Fin 3)),
      ψ '' S = P '' (strandChart D c e ρ τ '' S) := fun S => image_comp _ _ _
  -- the sweep stays in the collar of the handle
  have hψU : ψ '' centredCube (5 / 2) ⊆ collar D := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨?_, lt_trans (by norm_num) (hψball _ ⟨p, fun i => (hp i).trans (by norm_num), rfl⟩)⟩
    rw [hpush]
    refine ⟨_, mem_ball_zero_iff.2 ?_, rfl⟩
    have hv : ‖strandPlane c e ρ p‖ < 1 := mem_ball_zero_iff.1
      (strandPlane_mem_ball he hρ hcρ fun i => (hp i).trans (by norm_num))
    have hbd : ‖CocorePush.pushPlane ((1 - ρ)⁻¹ • c) (1 - ρ) (strandPlane c e ρ p) -
        (1 - ρ)⁻¹ • c‖ < 3 := by
      by_contra hne
      rw [not_lt] at hne
      have h2 := CocorePush.pullPlane_pushPlane ((1 - ρ)⁻¹ • c) hσ' (strandPlane c e ρ p)
      rw [CocorePush.pullPlane_of_le_norm_sub _ hne] at h2
      rw [h2] at hne
      linarith [norm_sub_le (strandPlane c e ρ p) ((1 - ρ)⁻¹ • c)]
    linarith [norm_le_norm_add_norm_sub' (CocorePush.pushPlane ((1 - ρ)⁻¹ • c) (1 - ρ)
      (strandPlane c e ρ p)) ((1 - ρ)⁻¹ • c)]
  have harc : Directed.IsArcSlide o (outer D)
      ((D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)})
      ((D '' Metric.sphere 0 1) ×ˢ {t : unitInterval | (t : ℝ) = 7 / 8}) ξ
      (P '' Km) (P '' Kp) := by
    refine isArcSlide_of_sweep (η := DiscHandle.discHandleMap D) o ⟨isTwoHandle_dent hJ hD, rfl⟩
      (isHandleParam_discHandleMap hD) (isHandleNhd_collar hJ hD) (fun i t ht hmem => ?_) hψU
      (isRelLink_image_pushMap_of_disjoint_pillar hJ hD hρ hc' hξ hξh hKm hdM)
      (isRelLink_image_pushMap_of_disjoint_pillar hJ hD hρ hc' hξ hξh hKp hdP)
      hψ hψloc ?_ ?_ ?_ hpA hsets.symm ?_ ?_ ?_ ?_
    · have h1 := snd_of_mem_closure_collar hmem
      linarith [(hc i t ht).2]
    · intro x hx
      refine interior_maximal (fun y hy => ?_)
        (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)) (hψball x hx)
      exact mem_dent_iff.2 (Or.inr (le_of_lt hy))
    · rintro p hp ⟨z, hz, hzp⟩
      rw [hpush] at hzp
      have h1 : DiscHandle.planeProj z =
          CocorePush.pushPlane ((1 - ρ)⁻¹ • c) (1 - ρ) (strandPlane c e ρ p) :=
        hinj (congrArg Prod.fst hzp)
      have h2 : DiscHandle.planeProj z = 0 := by
        ext j
        fin_cases j
        exacts [hz.1, hz.2.1]
      rw [h2] at h1
      have h3 := CocorePush.pushPlane_eq_smul_sub hw.le hσ' (v := strandPlane c e ρ p)
        (Or.inr (by rw [← h1]; simp))
      rw [← h1, hcw, hrr, eq_comm, smul_eq_zero, sub_eq_zero] at h3
      have h4 := norm_strandPlane_sub (c := c) (ρ := ρ) he p
      rw [h3.resolve_left (inv_ne_zero hρ.ne'), sub_self, norm_zero, zero_pow two_ne_zero] at h4
      have h5 : p 0 * p 0 + p 1 * p 1 = 0 :=
        (mul_eq_zero.1 h4.symm).resolve_left (by positivity)
      exact ⟨by nlinarith [mul_self_nonneg (p 0), mul_self_nonneg (p 1)],
        by nlinarith [mul_self_nonneg (p 0), mul_self_nonneg (p 1)]⟩
    · set t : unitInterval := (strandChart D c e ρ τ 0).2
      have ht : (t : ℝ) ∈ Ioo (3 / 4 : ℝ) 1 := strandLevel_mem_Ioo _
      have hz : |8 * (t : ℝ) - 7| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine ⟨(8 * (t : ℝ) - 7) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ),
        ⟨by simp, by simp, by simpa using hz⟩, ?_⟩
      have hsp : strandPlane c e ρ (0 : EuclideanSpace ℝ (Fin 3)) = c := by simp [strandPlane]
      rw [hpush, hsp, CocorePush.pushPlane_eq_smul_sub hw.le hσ'
        (Or.inl (by rw [hcw, sub_self, norm_zero]; linarith)), hcw, sub_self, smul_zero]
      refine Prod.ext (congrArg D ?_) (Subtype.ext ?_)
      · ext j
        fin_cases j <;> simp [DiscHandle.planeProj_apply_zero, DiscHandle.planeProj_apply_one]
      · rw [DiscHandle.discHandleMap_snd (by simpa using hz)]
        simp
        ring
    · rw [relCoreSet_comp, himg, himg, ← image_inter hP, hcoreM']
    · rw [himg, himg, ← image_inter hP, hinM]
    · rw [himg, himg, ← image_inter hP, hinP]
    · rw [himg, ← image_sdiff hP, ← image_sdiff hP, houtM, houtP]
  refine ⟨_, _, harc, ?_, ?_⟩
  · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hisoM) (Relation.EqvGen.rel _ _
      (relBandIsotopic_image_pushMap_of_disjoint_pillar hJ hD hρ hc' hξ hc hKm hdM hqM))
  · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hisoP) (Relation.EqvGen.rel _ _
      (relBandIsotopic_image_pushMap_of_disjoint_pillar hJ hD hρ hc' hξ hc hKp hdP hqP))

end Dent

end Skein
