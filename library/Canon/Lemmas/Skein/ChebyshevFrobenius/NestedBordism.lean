/-
The region between two nested loops around a puncture, as a bordism from the circle to the circle.
-/
import Canon.Lemmas.Bordism.BicollarRegion
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Skein.ChebyshevFrobenius.Curve
import Canon.Lemmas.Skein.ChebyshevFrobenius.NestedRegion
import Canon.Lemmas.Skein.Pushoff
import Canon.Lemmas.Surface.TorusOrientation

/-!
# The region between two nested loops around a puncture is a bordism

Two smooth loops around one puncture of a surface, the disc of the second inside the open disc of
the first, bound a compact region of the surface.  A band around each loop, read as a map of
`ℝ × Circle` turned towards the region, is a bicollar of the loop, and
`BordismB.exists_of_bicollars` makes the region a bordism from the circle to the circle whose
collars are these bands.

## Main definitions

* `Skein.KCF.circleTurn`: the angle of a point of the circle, in turns.
* `Skein.KCF.bandTube`: a band of a surface as a map of `ℝ × Circle`, with a direction along the
  circle and a direction across the band.

## Main results

* `Skein.KCF.isLocalDiffeomorphAt_bandTube`: the tube of a band is a local diffeomorphism.
* `Skein.KCF.exists_preservesAt_bandTube`: for one of the two directions along the circle it
  preserves orientation.
* `Skein.KCF.exists_forall_mem_iff_of_frontier`: a band around a frontier curve of a closed set
  enters the set on exactly one side.
* `Skein.KCF.exists_bordism_of_nested`: the region between two nested loops is a bordism.
-/

open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section

namespace Skein.KCF

/-- The angle of a point of the circle in turns: `arg w / (2π)`, a number of `(-1/2, 1/2]`. -/
def circleTurn (w : Circle) : ℝ :=
  Complex.arg (w : ℂ) / (2 * Real.pi)

/-- A point of the circle is the exponential of its angle. -/
theorem exp_two_pi_mul_circleTurn (w : Circle) :
    Circle.exp (2 * Real.pi * circleTurn w) = w := by
  unfold circleTurn
  rw [mul_div_cancel₀ _ (by positivity)]
  exact Circle.exp_arg w

/-- The angle of `exp (2π i x)` is `x` up to an integer. -/
theorem exists_circleTurn_exp (x : ℝ) :
    ∃ k : ℤ, circleTurn (Circle.exp (2 * Real.pi * x)) = x + k := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
    (exp_two_pi_mul_circleTurn (Circle.exp (2 * Real.pi * x)))
  refine ⟨m, ?_⟩
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h : 2 * Real.pi * circleTurn (Circle.exp (2 * Real.pi * x)) = 2 * Real.pi * (x + m) := by
    rw [hm]; ring
  exact mul_left_cancel₀ hpi h

section Tube

variable {F : Type*}

/-- A band `b : ℝ × ℝ → F` as a map of `ℝ × Circle`: the point of height `t` over the point `w`
of the circle is `b (e θ, ε t)`, where `θ` is the angle of `w` in turns.  The signs `e` and `ε`
are the direction along the circle and the direction across the band. -/
def bandTube (b : ℝ × ℝ → F) (e ε : ℝ) (p : ℝ × Circle) : F :=
  b (e * circleTurn p.2, ε * p.1)

/-- The tube of a band of period `1`, read along `x ↦ exp (2π i e x)`, is the band. -/
theorem bandTube_exp {b : ℝ × ℝ → F} (hper : ∀ s t, b (s + 1, t) = b (s, t)) {e : ℝ}
    (he : e = 1 ∨ e = -1) (ε t x : ℝ) :
    bandTube b e ε (t, Circle.exp (2 * Real.pi * e * x)) = b (x, ε * t) := by
  obtain ⟨k, hk⟩ := exists_circleTurn_exp (e * x)
  unfold bandTube
  rw [show 2 * Real.pi * e * x = 2 * Real.pi * (e * x) by ring]
  simp only [hk]
  have hint : ∀ m : ℤ, b (x + m, ε * t) = b (x, ε * t) := fun m => by
    simpa using (show Function.Periodic (fun s => b (s, ε * t)) 1 from
      fun s => hper s (ε * t)).int_mul m x
  rcases he with rfl | rfl
  · rw [one_mul, one_mul]
    exact hint k
  · rw [show (-1 : ℝ) * (-1 * x + k) = x + ((-k : ℤ) : ℝ) by push_cast; ring]
    exact hint (-k)

/-- The levels of the tube of a band are the levels of the band. -/
theorem range_bandTube {b : ℝ × ℝ → F} (hper : ∀ s t, b (s + 1, t) = b (s, t)) {e : ℝ}
    (he : e = 1 ∨ e = -1) (ε t : ℝ) :
    (range fun w : Circle => bandTube b e ε (t, w)) = range fun s : ℝ => b (s, ε * t) := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨e * circleTurn w, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨Circle.exp (2 * Real.pi * e * s), bandTube_exp hper he ε t s⟩

/-- Turning the direction along the circle is the inversion of the circle. -/
theorem bandTube_neg_one {b : ℝ × ℝ → F} (hper : ∀ s t, b (s + 1, t) = b (s, t)) (ε : ℝ)
    (p : ℝ × Circle) : bandTube b (-1) ε p = bandTube b 1 ε (p.1, p.2⁻¹) := by
  have h := bandTube_exp hper (Or.inl rfl) ε p.1 (-circleTurn p.2)
  rw [mul_one, mul_neg, Circle.exp_neg, exp_two_pi_mul_circleTurn] at h
  rw [h]
  unfold bandTube
  rw [neg_one_mul]

/-- The linear automorphism `(t, x) ↦ (x, ε t)` of the plane, for a sign `ε`. -/
def swapScale {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ε • ContinuousLinearMap.fst ℝ ℝ ℝ))
    ((ε • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))
    (fun q => by
      have h : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
      ext
      · simp [← mul_assoc, h]
      · simp)
    (fun q => by
      have h : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
      ext
      · simp
      · simp [← mul_assoc, h])

/-- The automorphism `swapScale` is `(t, x) ↦ (x, ε t)`. -/
theorem swapScale_apply {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (q : ℝ × ℝ) :
    swapScale hε q = (q.2, ε * q.1) :=
  rfl

variable [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- **The tube of a band of a surface is a local diffeomorphism** at every point of the closed
strip of the band. -/
theorem isLocalDiffeomorphAt_bandTube {n : ℕ} {b : Fin n → ℝ × ℝ → F}
    (hb : IsBandFamily (𝓡∂ 2) b) (i : Fin n) {e ε : ℝ} (he : e = 1 ∨ e = -1)
    (hε : ε = 1 ∨ ε = -1) (p : ℝ × Circle) (hp : |p.1| ≤ 1) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ (bandTube (b i) e ε) p := by
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have he0 : 2 * Real.pi * e ≠ 0 := by
    have : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
    positivity
  have hεp : |ε * p.1| ≤ 1 := by
    rcases hε with rfl | rfl
    · rwa [one_mul]
    · rwa [neg_one_mul, abs_neg]
  -- a point of the line over the point of the circle
  set x : ℝ := e * circleTurn p.2 with hx
  have hexp : Circle.exp (2 * Real.pi * e * x) = p.2 := by
    rw [hx, show 2 * Real.pi * e * (e * circleTurn p.2) =
      (e * e) * (2 * Real.pi * circleTurn p.2) by ring, hee, one_mul, exp_two_pi_mul_circleTurn]
  -- the covering of `ℝ × Circle` by the plane
  have hE : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
      (Prod.map (id : ℝ → ℝ) fun y : ℝ => Circle.exp (2 * Real.pi * e * y)) (p.1, x) :=
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1)
      (Manifold.isLocalDiffeomorph_circleExp_mul he0 x)
  -- the band is a local diffeomorphism
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (b i) (x, ε * p.1)) :=
    ⟨hb.2.2.1 i x _ hεp, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := ((show ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (b i) (x, ε * p.1)) : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
      (by simp)).1 (hb.2.2.1 i x _ hεp)⟩
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (b i) (swapScale hε (p.1, x)) :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun y => (hb.1 i).contMDiffAt) hbij
  have hcomp : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (b i ∘ swapScale hε) (p.1, x) :=
    IsLocalDiffeomorphAt.comp (𝓡∂ 2) F
      ((swapScale hε).toDiffeomorph.isLocalDiffeomorph (p.1, x)) hloc
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hcomp
  have hfun : bandTube (b i) e ε ∘
      (Prod.map (id : ℝ → ℝ) fun y : ℝ => Circle.exp (2 * Real.pi * e * y)) =
      b i ∘ swapScale hε := by
    funext q
    exact bandTube_exp (hb.2.1 i) he ε q.1 q.2
  have key := Manifold.isLocalDiffeomorphAt_of_comp_right hE
    (ψ := bandTube (b i) e ε) (by rw [hfun]; exact hcomp)
  have hpt : Prod.map (id : ℝ → ℝ) (fun y : ℝ => Circle.exp (2 * Real.pi * e * y)) (p.1, x) = p :=
    Prod.ext rfl hexp
  rwa [hpt] at key

/-- **The tube of a band preserves orientation for one direction along the circle.**  Given an
orientation of the surface, for one of the two directions along the circle the tube of a band
carries the product orientation of `ℝ × Circle` to it at every point of the closed strip. -/
theorem exists_preservesAt_bandTube {n : ℕ} {b : Fin n → ℝ × ℝ → F}
    (hb : IsBandFamily (𝓡∂ 2) b) (i : Fin n) (o' : Manifold.Orientation (𝓡∂ 2) F) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ p : ℝ × Circle, |p.1| ≤ 1 →
      (Manifold.lineOrientation.prod Surface.circleOrientation).PreservesAt o'
        (bandTube (b i) e ε) p := by
  have hU : IsPreconnected {p : ℝ × Circle | |p.1| ≤ 1} := by
    have h : {p : ℝ × Circle | |p.1| ≤ 1} = Icc (-1 : ℝ) 1 ×ˢ (univ : Set Circle) := by
      ext p
      simp [abs_le]
    rw [h]
    exact isPreconnected_Icc.prod isPreconnected_univ
  have hloc : ∀ p ∈ {p : ℝ × Circle | |p.1| ≤ 1},
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ (bandTube (b i) 1 ε) p :=
    fun p hp => isLocalDiffeomorphAt_bandTube hb i (Or.inl rfl) hε p hp
  have h0 : ((0 : ℝ), (1 : Circle)) ∈ {p : ℝ × Circle | |p.1| ≤ 1} := by simp
  rcases Manifold.Orientation.preservesAt_or_neg
    (Manifold.lineOrientation.prod Surface.circleOrientation) o'
    ((hloc _ h0).mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
  · exact ⟨1, Or.inl rfl, fun p hp =>
      h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hU hloc h0 hp⟩
  · refine ⟨-1, Or.inr rfl, fun p hp => ?_⟩
    have hp' : (p.1, p.2⁻¹) ∈ {p : ℝ × Circle | |p.1| ≤ 1} := hp
    have h1 : (Manifold.lineOrientation.prod Surface.circleOrientation).PreservesAt (-o')
        (bandTube (b i) 1 ε) (p.1, p.2⁻¹) :=
      h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hU hloc h0 hp'
    have hinv : MDifferentiableAt (𝓡 1) (𝓡 1) (fun z : Circle => z⁻¹) p.2 :=
      (contMDiff_inv (𝓡 1) 1).mdifferentiableAt one_ne_zero
    have h2 : (Manifold.lineOrientation.prod Surface.circleOrientation).PreservesAt
        (-(Manifold.lineOrientation.prod Surface.circleOrientation))
        (Prod.map (id : ℝ → ℝ) fun z : Circle => z⁻¹) p := by
      rw [← Manifold.Orientation.prod_neg]
      exact Manifold.Orientation.PreservesAt.prodMap
        (Manifold.Orientation.preservesAt_id _ p.1) (Surface.reverses_circleOrientation_inv p.2)
        mdifferentiableAt_id hinv
    have h3 := Manifold.Orientation.PreservesAt.comp (g := bandTube (b i) 1 ε)
      (f := Prod.map (id : ℝ → ℝ) fun z : Circle => z⁻¹)
      (Manifold.Orientation.preservesAt_neg_left_iff.2 h1) h2
      ((hloc _ hp').mdifferentiableAt (by simp)) (mdifferentiableAt_id.prodMap hinv)
    have hfun : bandTube (b i) (-1) ε =
        bandTube (b i) 1 ε ∘ Prod.map (id : ℝ → ℝ) fun z : Circle => z⁻¹ :=
      funext fun q => bandTube_neg_one (hb.2.1 i) ε q
    rw [hfun]
    exact h3

/-- A preconnected set which misses the frontier of a closed set `P` and meets its interior lies
in `P`; one which misses the frontier and meets the complement lies in the complement. -/
theorem subset_of_disjoint_frontier {X : Type*} [TopologicalSpace X] {P A : Set X}
    (hP : IsClosed P) (hA : IsPreconnected A) (hfr : Disjoint A (frontier P)) :
    ((A ∩ interior P).Nonempty → A ⊆ P) ∧ ((A ∩ Pᶜ).Nonempty → A ⊆ Pᶜ) := by
  have hcover : A ⊆ interior P ∪ Pᶜ := fun x hx => by
    by_cases hxP : x ∈ P
    · refine Or.inl (by_contra fun hxi => Set.disjoint_left.1 hfr hx ?_)
      rw [hP.frontier_eq]
      exact ⟨hxP, hxi⟩
    · exact Or.inr hxP
  have hdisj : Disjoint (interior P) Pᶜ :=
    Set.disjoint_left.2 fun x hx hx' => hx' (interior_subset hx)
  rcases hA.subset_or_subset isOpen_interior hP.isOpen_compl hdisj hcover with h | h
  · exact ⟨fun _ => h.trans interior_subset,
      fun ⟨x, hx, hx'⟩ => absurd (interior_subset (h hx)) hx'⟩
  · exact ⟨fun ⟨x, hx, hx'⟩ => absurd (interior_subset hx') (h hx), fun _ => h⟩

/-- **A band around a frontier curve enters the set on one side.**  Let `P` be a closed subset
of a surface whose frontier lies on the centre lines of a family of bands, and let every point of
the centre line of the `i`-th band be a limit of interior points of `P` and a limit of points off
`P`.  Then, for one of the two directions `ε` across the band, the point `b i (s, ε t)` of the
band lies in `P` exactly when `0 ≤ t`. -/
theorem exists_forall_mem_iff_of_frontier {n : ℕ} {b : Fin n → ℝ × ℝ → F}
    (hb : IsBandFamily (𝓡∂ 2) b) (i : Fin n) {P : Set F} (hP : IsClosed P)
    (hfr : frontier P ⊆ ⋃ j, range fun s : ℝ => b j (s, 0))
    (hin : (range fun s : ℝ => b i (s, 0)) ⊆ closure (interior P))
    (hout : (range fun s : ℝ => b i (s, 0)) ⊆ closure Pᶜ) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ s t, |t| ≤ 1 → (b i (s, ε * t) ∈ P ↔ 0 ≤ t) := by
  have hcont : Continuous (b i) := (hb.1 i).continuous
  have hzero : ∀ s, b i (s, 0) ∈ P := fun s =>
    hP.closure_subset_iff.2 interior_subset (hin (mem_range_self s))
  -- the two open sides of the band
  have hside : ∀ J : Set ℝ, IsPreconnected J → (∀ t ∈ J, |t| ≤ 1 ∧ t ≠ 0) →
      IsPreconnected (b i '' ((univ : Set ℝ) ×ˢ J)) ∧
        Disjoint (b i '' ((univ : Set ℝ) ×ˢ J)) (frontier P) := by
    intro J hJ hJ1
    refine ⟨(isPreconnected_univ.prod hJ).image _ hcont.continuousOn, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ hx
    obtain ⟨j, s', hs'⟩ := mem_iUnion.1 (hfr hx)
    exact (hJ1 t ht).2 (hb.2.2.2.1 j i s' 0 s t (by simp) (hJ1 t ht).1 hs').2.1.symm
  obtain ⟨hpos, hposfr⟩ := hside (Ioc 0 1) isPreconnected_Ioc fun t ht =>
    ⟨abs_le.2 ⟨by linarith [ht.1], ht.2⟩, ht.1.ne'⟩
  obtain ⟨hneg, hnegfr⟩ := hside (Ico (-1) 0) isPreconnected_Ico fun t ht =>
    ⟨abs_le.2 ⟨ht.1, by linarith [ht.2]⟩, ht.2.ne⟩
  have hmem : ∀ s t, |t| ≤ 1 → t ≠ 0 →
      (0 < t ∧ b i (s, t) ∈ b i '' ((univ : Set ℝ) ×ˢ Ioc 0 1)) ∨
        (t < 0 ∧ b i (s, t) ∈ b i '' ((univ : Set ℝ) ×ˢ Ico (-1) 0)) := by
    intro s t ht ht0
    rcases lt_or_gt_of_ne ht0 with h | h
    · exact Or.inr ⟨h, (s, t), ⟨mem_univ _, (abs_le.1 ht).1, h⟩, rfl⟩
    · exact Or.inl ⟨h, (s, t), ⟨mem_univ _, h, (abs_le.1 ht).2⟩, rfl⟩
  -- the band is open at a point of its centre line
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (b i) (0, 0)) :=
    ⟨hb.2.2.1 i 0 0 (by simp), (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := ((show ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (b i) (0, 0)) : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
      (by simp)).1 (hb.2.2.1 i 0 0 (by simp))⟩
  obtain ⟨Φ, h0Φ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞)
    (f := b i) (by simp) (BoundarylessManifold.isInteriorPoint (x := ((0 : ℝ), (0 : ℝ))))
    (Filter.Eventually.of_forall fun y => (hb.1 i).contMDiffAt) hbij
  have hN : b i '' {q : ℝ × ℝ | |q.2| < 1} ∈ 𝓝 (b i (0, 0)) := by
    have hopen : IsOpen {q : ℝ × ℝ | |q.2| < 1} :=
      isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    have h := Φ.toOpenPartialHomeomorph.image_mem_nhds h0Φ
      (Filter.inter_mem (hopen.mem_nhds (show |((0 : ℝ), (0 : ℝ)).2| < 1 by simp))
        (Φ.open_source.mem_nhds h0Φ))
    rw [hΦ h0Φ]
    refine Filter.mem_of_superset h ?_
    rintro _ ⟨y, ⟨hy, hys⟩, rfl⟩
    exact ⟨y, hy, hΦ hys⟩
  -- an interior point of `P` and a point off `P` in the band, off the centre line
  obtain ⟨_, ⟨⟨s₁, t₁⟩, ht₁, rfl⟩, hy₁⟩ :=
    mem_closure_iff_nhds.1 (hin (mem_range_self 0)) _ hN
  obtain ⟨_, ⟨⟨s₂, t₂⟩, ht₂, rfl⟩, hy₂⟩ :=
    mem_closure_iff_nhds.1 (hout (mem_range_self 0)) _ hN
  have ht₁0 : t₁ ≠ 0 := by
    rintro rfl
    have h := hout (mem_range_self s₁)
    rw [closure_compl] at h
    exact h hy₁
  have ht₂0 : t₂ ≠ 0 := by
    rintro rfl
    exact hy₂ (hzero s₂)
  have hP1 := subset_of_disjoint_frontier hP hpos hposfr
  have hP2 := subset_of_disjoint_frontier hP hneg hnegfr
  rcases hmem s₁ t₁ ht₁.le ht₁0 with ⟨h1, hm1⟩ | ⟨h1, hm1⟩
  · -- the side `t > 0` is in `P`
    have hA : b i '' ((univ : Set ℝ) ×ˢ Ioc 0 1) ⊆ P := hP1.1 ⟨_, hm1, hy₁⟩
    have hB : b i '' ((univ : Set ℝ) ×ˢ Ico (-1) 0) ⊆ Pᶜ := by
      rcases hmem s₂ t₂ ht₂.le ht₂0 with ⟨-, hm2⟩ | ⟨-, hm2⟩
      · exact absurd (hA hm2) hy₂
      · exact hP2.2 ⟨_, hm2, hy₂⟩
    refine ⟨1, Or.inl rfl, fun s t ht => ?_⟩
    rw [one_mul]
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact ⟨fun hx => absurd hx (hB ⟨(s, t), ⟨mem_univ _, (abs_le.1 ht).1, h⟩, rfl⟩),
        fun h' => absurd h (not_lt.2 h')⟩
    · exact ⟨fun _ => le_rfl, fun _ => hzero s⟩
    · exact ⟨fun _ => h.le, fun _ => hA ⟨(s, t), ⟨mem_univ _, h, (abs_le.1 ht).2⟩, rfl⟩⟩
  · -- the side `t < 0` is in `P`
    have hA : b i '' ((univ : Set ℝ) ×ˢ Ico (-1) 0) ⊆ P := hP2.1 ⟨_, hm1, hy₁⟩
    have hB : b i '' ((univ : Set ℝ) ×ˢ Ioc 0 1) ⊆ Pᶜ := by
      rcases hmem s₂ t₂ ht₂.le ht₂0 with ⟨-, hm2⟩ | ⟨-, hm2⟩
      · exact hP1.2 ⟨_, hm2, hy₂⟩
      · exact absurd (hA hm2) hy₂
    refine ⟨-1, Or.inr rfl, fun s t ht => ?_⟩
    rw [neg_one_mul]
    rcases lt_trichotomy t 0 with h | rfl | h
    · refine ⟨fun hx => absurd hx (hB ⟨(s, -t), ⟨mem_univ _, by linarith, ?_⟩, rfl⟩),
        fun h' => absurd h (not_lt.2 h')⟩
      linarith [(abs_le.1 ht).1]
    · rw [neg_zero]
      exact ⟨fun _ => le_rfl, fun _ => hzero s⟩
    · refine ⟨fun _ => h.le, fun _ => hA ⟨(s, -t), ⟨mem_univ _, ?_, by linarith⟩, rfl⟩⟩
      linarith [(abs_le.1 ht).2]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Two points of tubes of bands of a family with the same image lie in the same band, at the
same height, and over the same point of the circle if the directions along the circle agree. -/
theorem eq_of_bandTube_eq {n : ℕ} {b : Fin n → ℝ × ℝ → F} (hb : IsBandFamily (𝓡∂ 2) b)
    {i j : Fin n} {e ε e' ε' : ℝ} (he : e = 1 ∨ e = -1) {p q : ℝ × Circle} (hp : |ε * p.1| ≤ 1)
    (hq : |ε' * q.1| ≤ 1) (h : bandTube (b i) e ε p = bandTube (b j) e' ε' q) :
    i = j ∧ ε * p.1 = ε' * q.1 ∧ (e = e' → p.2 = q.2) := by
  obtain ⟨hij, ht, k, hk⟩ := hb.2.2.2.1 i j _ _ _ _ hp hq h
  refine ⟨hij, ht, fun hee => ?_⟩
  subst hee
  rw [← exp_two_pi_mul_circleTurn p.2, ← exp_two_pi_mul_circleTurn q.2]
  rcases he with rfl | rfl
  · rw [one_mul, one_mul] at hk
    exact (Circle.exp_eq_exp.2 ⟨k, by rw [hk]; ring⟩).symm
  · rw [neg_one_mul, neg_one_mul] at hk
    refine (Circle.exp_eq_exp.2 ⟨-k, ?_⟩).symm
    have hk' : circleTurn q.2 = circleTurn p.2 - k := by linarith
    rw [hk']
    push_cast
    ring

end Tube

section HalfSpace

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

/-- **The region between two nested loops around a puncture is a bordism.**  The closed region
between two nested smooth small loops around a puncture is an annulus: the image of a bordism
`X` from the circle to the circle under a smooth injective map `j`, a local diffeomorphism at the
interior points, with `X` homeomorphic to `Circle × [0, 1]`; and each level near the ends of the
collars of `X` cobounds a smooth annulus with the loop at that end (incoming: the outer loop `γ`;
outgoing: the inner loop `γ'`). -/
theorem exists_bordism_of_nested (o : Manifold.Orientation (𝓡∂ 2) F) {Sbar : Type*}
    [TopologicalSpace Sbar] {g s : ℕ} (ι : F → Sbar) (hS : Surface.IsPuncturedSurface ι g s)
    {v : Sbar} (_hv : v ∉ range ι) (γ γ' : C(Circle, F)) (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t : ℝ => γ (Circle.exp t))
    (himm : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hinj' : Function.Injective γ')
    (hsm' : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t : ℝ => γ' (Circle.exp t))
    (himm' : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ' (Circle.exp t)) t ≠ 0)
    {f f' : ↥(closedBall (0 : ℂ) 1) → Sbar} (hf : Topology.IsEmbedding f)
    (hfC : f '' {z | ‖(z : ℂ)‖ = 1} = ι '' range γ) (hfV : range f ∩ (range ι)ᶜ = {v})
    (hf' : Topology.IsEmbedding f') (hfC' : f' '' {z | ‖(z : ℂ)‖ = 1} = ι '' range γ')
    (hfV' : range f' ∩ (range ι)ᶜ = {v}) (hnest : range f' ⊆ f '' {z | ‖(z : ℂ)‖ < 1}) :
    ∃ (X : BordismB BordismB.circle BordismB.circle) (j : X.carrier → F),
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j ∧ Function.Injective j ∧
      (∀ w ∈ (𝓡∂ 2).interior X.carrier, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ j w) ∧
      Nonempty (X.carrier ≃ₜ Circle × unitInterval) ∧
      ∃ ε : ℝ, 0 < ε ∧
        (∀ t : ℝ, 0 < t → t < ε → Surface.CoboundSmoothAnnulus (range γ)
          (range fun w : Circle => j (X.inCollar (Manifold.halfLineMk t, w)))) ∧
        ∀ t : ℝ, 0 < t → t < ε → Surface.CoboundSmoothAnnulus (range γ')
          (range fun w : Circle => j (X.outCollar (Manifold.halfLineMk t, w))) := by
  have hι : Topology.IsOpenEmbedding ι := hS.2.1
  -- every point of the surface is an interior point
  have hint : ∀ x : F, (𝓡∂ 2).IsInteriorPoint x := fun x =>
    (Surface.isPlanarAt_iff_isInteriorPoint (𝓡∂ 2) finrank_euclideanSpace_fin).1
      (Surface.IsPlanarAt.comap hι (hS.1.isPlanarAt (ι x)))
  -- the two loops are disjoint smooth simple closed curves: the centre lines of two bands
  obtain ⟨c₀, hc₀, hper₀, himm₀, hinj₀, hr₀⟩ := exists_periodic_of_circle γ hinj hsm himm
  obtain ⟨c₁, hc₁, hper₁, himm₁, hinj₁, hr₁⟩ := exists_periodic_of_circle γ' hinj' hsm' himm'
  have hcurve : ∀ i : Fin 2, Surface.IsSmoothSimpleClosedCurve (![range γ, range γ'] i) := by
    intro i
    fin_cases i
    · exact ⟨c₀, hc₀, hper₀, fun t => Manifold.clm_real_injective_of_ne_zero
        (E := EuclideanSpace ℝ (Fin 2)) (himm₀ t), hinj₀, fun t => hint _, hr₀⟩
    · exact ⟨c₁, hc₁, hper₁, fun t => Manifold.clm_real_injective_of_ne_zero
        (E := EuclideanSpace ℝ (Fin 2)) (himm₁ t), hinj₁, fun t => hint _, hr₁⟩
  have hdisj : Disjoint (range γ) (range γ') := disjoint_of_nested hf hfC hfC' hnest
  have hpair : Pairwise (Function.onFun Disjoint ![range γ, range γ']) := by
    intro i k hik
    fin_cases i <;> fin_cases k
    · exact absurd rfl hik
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hik
  obtain ⟨b, hb, hb0⟩ := exists_isBandFamily_bandLevel_eq o hcurve hpair
  have hb₀ : (range fun s : ℝ => b 0 (s, 0)) = range γ := hb0 0
  have hb₁ : (range fun s : ℝ => b 1 (s, 0)) = range γ' := hb0 1
  -- the region between the loops
  have hPc : IsCompact (nestedRegion ι f f') := isCompact_nestedRegion hS hf hfV hf' hfC' hfV'
  have hfrP : frontier (nestedRegion ι f f') ⊆ range γ ∪ range γ' :=
    frontier_nestedRegion_subset hS hf hfC hf' hfC'
  have hin : range γ ∪ range γ' ⊆ closure (interior (nestedRegion ι f f')) :=
    union_subset_closure_interior_nestedRegion hS hf hfC hf' hfC' hnest
  have hout : range γ ∪ range γ' ⊆ closure (nestedRegion ι f f')ᶜ :=
    union_subset_closure_compl_nestedRegion hS hf hfC hf' hfC'
  have hfr' : frontier (nestedRegion ι f f') ⊆ ⋃ k, range fun s : ℝ => b k (s, 0) := by
    intro x hx
    rcases hfrP hx with h | h
    · exact mem_iUnion.2 ⟨0, hb₀ ▸ h⟩
    · exact mem_iUnion.2 ⟨1, hb₁ ▸ h⟩
  -- each band enters the region on one side, and is turned to have the right orientation
  obtain ⟨ε₀, hε₀, hside₀⟩ := exists_forall_mem_iff_of_frontier hb 0 hPc.isClosed hfr'
    (hb₀ ▸ subset_union_left.trans hin) (hb₀ ▸ subset_union_left.trans hout)
  obtain ⟨ε₁, hε₁, hside₁⟩ := exists_forall_mem_iff_of_frontier hb 1 hPc.isClosed hfr'
    (hb₁ ▸ subset_union_right.trans hin) (hb₁ ▸ subset_union_right.trans hout)
  obtain ⟨e₀, he₀, ho₀⟩ := exists_preservesAt_bandTube hb 0 o hε₀
  obtain ⟨e₁, he₁, ho₁⟩ := exists_preservesAt_bandTube hb 1 (-o) hε₁
  have habs : ∀ {ε : ℝ}, ε = 1 ∨ ε = -1 → ∀ {t : ℝ}, |t| ≤ 1 → |ε * t| ≤ 1 := by
    rintro ε (rfl | rfl) t ht
    · rwa [one_mul]
    · rwa [neg_one_mul, abs_neg]
  have hne : ∀ {ε : ℝ}, ε = 1 ∨ ε = -1 → ε ≠ 0 := by
    rintro ε (rfl | rfl) <;> norm_num
  -- the region is a bordism with these collars
  obtain ⟨X, j, h1, h2, h3, h4, -, ε, hε, h6, h7⟩ := BordismB.exists_of_bicollars o
    BordismB.circle BordismB.circle (bandTube (b 0) e₀ ε₀) (bandTube (b 1) e₁ ε₁)
    (nestedRegion ι f f') one_pos hPc (fun x _ => hint x)
    (fun p hp => isLocalDiffeomorphAt_bandTube hb 0 he₀ hε₀ p hp.le)
    (fun p hp => isLocalDiffeomorphAt_bandTube hb 1 he₁ hε₁ p hp.le)
    (fun p hp q hq hpq => by
      obtain ⟨-, ht, hw⟩ := eq_of_bandTube_eq hb he₀ (habs hε₀ (le_of_lt hp))
        (habs hε₀ (le_of_lt hq)) hpq
      exact Prod.ext (mul_left_cancel₀ (hne hε₀) ht) (hw rfl))
    (fun p hp q hq hpq => by
      obtain ⟨-, ht, hw⟩ := eq_of_bandTube_eq hb he₁ (habs hε₁ (le_of_lt hp))
        (habs hε₁ (le_of_lt hq)) hpq
      exact Prod.ext (mul_left_cancel₀ (hne hε₁) ht) (hw rfl))
    (Set.disjoint_left.2 fun x hx hx' => by
      obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨q, hq, hpq⟩ := hx'
      have h01 := (eq_of_bandTube_eq hb he₁ (habs hε₁ (le_of_lt hq))
        (habs hε₀ (le_of_lt hp)) hpq).1
      exact absurd h01 (by decide))
    (fun p hp => Manifold.Orientation.PreservesAt.halfCollar
      (ho₀ (Manifold.halfLineCoord p.1, p.2)
        (by rw [abs_of_nonneg (Manifold.halfLineCoord_nonneg p.1)]; exact le_of_lt hp))
      ((isLocalDiffeomorphAt_bandTube hb 0 he₀ hε₀ (Manifold.halfLineCoord p.1, p.2)
        (by rw [abs_of_nonneg (Manifold.halfLineCoord_nonneg p.1)]; exact le_of_lt hp)
        ).mdifferentiableAt (by simp)))
    (fun p hp => Manifold.Orientation.PreservesAt.halfCollar
      (ho₁ (Manifold.halfLineCoord p.1, p.2)
        (by rw [abs_of_nonneg (Manifold.halfLineCoord_nonneg p.1)]; exact le_of_lt hp))
      ((isLocalDiffeomorphAt_bandTube hb 1 he₁ hε₁ (Manifold.halfLineCoord p.1, p.2)
        (by rw [abs_of_nonneg (Manifold.halfLineCoord_nonneg p.1)]; exact le_of_lt hp)
        ).mdifferentiableAt (by simp)))
    (fun p hp => hside₀ _ p.1 (le_of_lt hp)) (fun p hp => hside₁ _ p.1 (le_of_lt hp))
    (fun x hx => by
      rcases hfrP hx with h | h
      · rw [← hb₀] at h
        obtain ⟨s', rfl⟩ := h
        have hs' := bandTube_exp (hb.2.1 0) he₀ ε₀ 0 s'
        rw [mul_zero] at hs'
        exact Or.inl ⟨(0, Circle.exp (2 * Real.pi * e₀ * s')), rfl, hs'⟩
      · rw [← hb₁] at h
        obtain ⟨s', rfl⟩ := h
        have hs' := bandTube_exp (hb.2.1 1) he₁ ε₁ 0 s'
        rw [mul_zero] at hs'
        exact Or.inr ⟨(0, Circle.exp (2 * Real.pi * e₁ * s')), rfl, hs'⟩)
  refine ⟨X, j, h1, h2, fun w hw => (h4 w hw).1, ?_, min ε 1, lt_min hε one_pos,
    fun t ht0 ht => ?_, fun t ht0 ht => ?_⟩
  · -- the region is an annulus
    obtain ⟨Ψ⟩ := nonempty_homeomorph_nestedRegion hS hf hfV hf' hfC' hfV' hnest
    have hmem : ∀ w, j w ∈ nestedRegion ι f f' := fun w => h3 ▸ mem_range_self w
    have hbij : Function.Bijective
        (fun w => (⟨j w, hmem w⟩ : nestedRegion ι f f')) :=
      ⟨fun a b hab => h2 (congrArg Subtype.val hab), fun ⟨x, hx⟩ => by
        obtain ⟨w, rfl⟩ := h3 ▸ hx
        exact ⟨w, rfl⟩⟩
    exact ⟨((Equiv.ofBijective _ hbij).toHomeomorphOfContinuousClosed
      (h1.continuous.subtype_mk hmem) (h1.continuous.subtype_mk hmem).isClosedMap).trans Ψ⟩
  · -- the levels of the incoming collar are levels of the band of the outer loop
    have hcoord : Manifold.halfLineCoord (Manifold.halfLineMk t) = t :=
      Manifold.halfLineCoord_mk_of_nonneg ht0.le
    have hlev : (range fun w : Circle => j (X.inCollar (Manifold.halfLineMk t, w))) =
        range fun s : ℝ => b 0 (s, ε₀ * t) := by
      rw [← range_bandTube (hb.2.1 0) he₀ ε₀ t]
      refine congrArg range (funext fun w => ?_)
      have h := h6 (Manifold.halfLineMk t, w) (show Manifold.halfLineCoord _ < ε by
        rw [hcoord]; exact lt_of_lt_of_le ht (min_le_left _ _))
      rw [h]
      exact congrArg (fun u => bandTube (b 0) e₀ ε₀ (u, w)) hcoord
    rw [hlev, ← hb₀]
    exact coboundSmoothAnnulus_bandLevel hb 0 (by simp)
      (habs hε₀ (by rw [abs_of_pos ht0]; exact (lt_of_lt_of_le ht (min_le_right _ _)).le))
      (mul_ne_zero (hne hε₀) ht0.ne').symm
  · -- the levels of the outgoing collar are levels of the band of the inner loop
    have hcoord : Manifold.halfLineCoord (Manifold.halfLineMk t) = t :=
      Manifold.halfLineCoord_mk_of_nonneg ht0.le
    have hlev : (range fun w : Circle => j (X.outCollar (Manifold.halfLineMk t, w))) =
        range fun s : ℝ => b 1 (s, ε₁ * t) := by
      rw [← range_bandTube (hb.2.1 1) he₁ ε₁ t]
      refine congrArg range (funext fun w => ?_)
      have h := h7 (Manifold.halfLineMk t, w) (show Manifold.halfLineCoord _ < ε by
        rw [hcoord]; exact lt_of_lt_of_le ht (min_le_left _ _))
      rw [h]
      exact congrArg (fun u => bandTube (b 1) e₁ ε₁ (u, w)) hcoord
    rw [hlev, ← hb₁]
    exact coboundSmoothAnnulus_bandLevel hb 1 (by simp)
      (habs hε₁ (by rw [abs_of_pos ht0]; exact (lt_of_lt_of_le ht (min_le_right _ _)).le))
      (mul_ne_zero (hne hε₁) ht0.ne').symm

end HalfSpace

end Skein.KCF
