/-
Trivial components of a union of disjoint simple closed curves in the skein algebra of a surface.
-/
import Canon.Lemmas.PlaneIsotopy.ChartShrink
import Canon.Lemmas.Skein.ChartCircle
import Canon.Lemmas.Skein.CurveClassIsotopy
import Canon.Lemmas.Skein.CurveClassProduct
import Canon.Lemmas.Skein.SquareCompress

/-!
# Trivial components of a system of disjoint curves

In the skein algebra of an oriented surface a simple closed curve that bounds a smooth disc has
the class `-(A² + A⁻²)`, and in the class of a finite disjoint union of smooth simple closed
curves every such curve may be removed at the cost of this factor.

The first statement is reduced to the circle of a coordinate square
(`Skein.curveClass_range_chartCircle`): the coordinates of the disc are shrunk by an isotopy of
the surface and composed with a compression of the plane.  The second follows from the product
formula for disjoint curves (`Skein.curveClass_iUnion_range`).

## Main results

* `Skein.curveClass_eq_of_boundsSmoothDisk`: the class of a curve that bounds a smooth disc.
* `Skein.curveClass_iUnion_eq_prod`: the class of a disjoint union of smooth simple closed curves
  is the ordered product of the classes of the curves.
* `Skein.curveClass_iUnion_eq_pow_smul`: the class of a disjoint union of smooth simple closed
  curves is a power of `-A² - A⁻²` times the class of the union of those that bound no disc.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

/-- The compression of the plane into the open square of half-side `4`, scaled by `1 / 6`, has
its values in the closed unit disc. -/
theorem smul_squareCompress_mem_closedBall (x : EuclideanSpace ℝ (Fin 2)) :
    (1 / 6 : ℝ) • squareCompress 1 x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have h0 : |squareCompress 1 x 0| < 3 + 1 := by
    rw [squareCompress_apply]
    exact abs_compressLine_lt one_pos _
  have h1 : |squareCompress 1 x 1| < 3 + 1 := by
    rw [squareCompress_apply]
    exact abs_compressLine_lt one_pos _
  have hsq : ‖squareCompress 1 x‖ ^ 2 = squareCompress 1 x 0 ^ 2 + squareCompress 1 x 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp [Fin.sum_univ_two]
  have hn : ‖squareCompress 1 x‖ ≤ 6 := by
    have h0' := abs_lt.1 h0
    have h1' := abs_lt.1 h1
    nlinarith [norm_nonneg (squareCompress 1 x)]
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  linarith

/-- **A curve that bounds a smooth disc.**  In the skein algebra of an oriented surface the class
of a smooth simple closed curve that bounds a smooth disc is `-(A² + A⁻²)` times the unit. -/
theorem curveClass_eq_of_boundsSmoothDisk (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*)
    [CommRing R] (A : Rˣ) {C : Set S} (hCs : IsSmoothSimpleClosedCurve C)
    (hC : BoundsSmoothDisk C) :
    curveClass o R A C =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        (1 : SkeinModule (thickenedOrientation o) R A)) := by
  obtain ⟨e, he, he', hball, rfl⟩ := hC
  -- the coordinate square
  set κ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x => (1 / 6 : ℝ) • squareCompress 1 x with hκ
  have hκt : ∀ x, κ x ∈ e.target := fun x => hball (smul_squareCompress_mem_closedBall x)
  have hκsm : ContDiff ℝ ∞ κ := (contDiff_squareCompress 1).const_smul (1 / 6 : ℝ)
  have hκcube : ∀ x : EuclideanSpace ℝ (Fin 2), (∀ k, |x k| ≤ 3) → κ x = (1 / 6 : ℝ) • x := by
    intro x hx
    have : squareCompress 1 x = x := by
      ext k
      rw [squareCompress_apply]
      exact compressLine_of_abs_le one_pos (hx k)
    rw [hκ]
    simp only [this]
  set ψ : EuclideanSpace ℝ (Fin 2) → S := fun x => e.symm (κ x) with hψdef
  have hψ : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ ψ := he'.comp_contMDiff hκsm.contMDiff hκt
  have hbij : ∀ x, Function.Bijective (mfderiv (𝓡 2) (𝓡∂ 2) ψ x) := by
    intro x
    have hloc : IsLocalDiffeomorphAt (𝓡 2) (𝓡∂ 2) ∞ e.symm (κ x) :=
      ⟨⟨e.symm.toPartialEquiv, e.symm.open_source, e.symm.open_target, he', by simpa using he⟩,
        by simpa using hκt x, fun _ _ => rfl⟩
    have h1 : Function.Bijective (mfderiv (𝓡 2) (𝓡∂ 2) e.symm (κ x)) :=
      (hloc.mfderivToContinuousLinearEquiv (by simp)).bijective
    have hd : DifferentiableAt ℝ κ x := hκsm.differentiable (by simp) x
    have hdc : DifferentiableAt ℝ (squareCompress 1) x :=
      (contDiff_squareCompress 1).differentiable (by simp) x
    have hfd : fderiv ℝ κ x = (1 / 6 : ℝ) • fderiv ℝ (squareCompress 1) x := by
      rw [hκ]
      exact fderiv_const_smul hdc (1 / 6 : ℝ)
    have h2inj : Function.Injective (fderiv ℝ κ x) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      rw [hfd] at hv
      ext k
      have hk : (1 / 6 : ℝ) * fderiv ℝ (squareCompress 1) x v k = 0 := by
        simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w k) hv
      rw [fderiv_squareCompress_apply] at hk
      have hpos := deriv_compressLine_pos one_pos (x k)
      have h3 : deriv (compressLine 1) (x k) * v k = 0 :=
        (mul_eq_zero.1 hk).resolve_left (by norm_num)
      simpa using (mul_eq_zero.1 h3).resolve_left hpos.ne'
    have h2 : Function.Bijective (fderiv ℝ κ x) :=
      ⟨h2inj, (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ κ x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))).1 h2inj⟩
    have hm1 : MDifferentiableAt (𝓡 2) (𝓡∂ 2) e.symm (κ x) :=
      (he'.contMDiffAt (e.open_target.mem_nhds (hκt x))).mdifferentiableAt (by simp)
    have hm2 : MDifferentiableAt (𝓡 2) (𝓡 2) κ x := hd.mdifferentiableAt
    have hcomp : mfderiv (𝓡 2) (𝓡∂ 2) ψ x =
        (mfderiv (𝓡 2) (𝓡∂ 2) e.symm (κ x)).comp (mfderiv (𝓡 2) (𝓡 2) κ x) :=
      mfderiv_comp x hm1 hm2
    rw [hcomp, mfderiv_eq_fderiv]
    exact h1.comp h2
  have hinj : InjOn ψ {x : EuclideanSpace ℝ (Fin 2) | ∀ k, |x k| ≤ 3} := by
    intro x hx y hy hxy
    have h1 : κ x = κ y := e.symm.injOn (by simpa using hκt x) (by simpa using hκt y) hxy
    rw [hκcube x hx, hκcube y hy] at h1
    exact smul_right_injective _ (by norm_num : (1 / 6 : ℝ) ≠ 0) h1
  -- its circle is the circle of radius `1 / 4` of the coordinates of the disc
  have hrange : range (chartCircle ψ hψ.continuous) =
      e.symm '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) := by
    rw [range_chartCircle]
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : ‖x‖ = 3 / 2 := by simpa using hx
      have hcube : ∀ k, |x k| ≤ 3 := fun k => by
        have h1 : |x k| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x k
        rw [hx'] at h1
        linarith
      refine ⟨(1 / 6 : ℝ) • x, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, hx']
        norm_num
      · show e.symm ((1 / 6 : ℝ) • x) = e.symm (κ x)
        rw [hκcube x hcube]
    · rintro ⟨y, hy, rfl⟩
      have hy' : ‖y‖ = 1 / 4 := by simpa using hy
      have hn : ‖(6 : ℝ) • y‖ = 3 / 2 := by
        rw [norm_smul, hy']
        norm_num
      have hcube : ∀ k, |((6 : ℝ) • y) k| ≤ 3 := fun k => by
        have h1 : |((6 : ℝ) • y) k| ≤ ‖(6 : ℝ) • y‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((6 : ℝ) • y) k
        rw [hn] at h1
        linarith
      refine ⟨(6 : ℝ) • y, by simpa using hn, ?_⟩
      show e.symm (κ ((6 : ℝ) • y)) = e.symm y
      rw [hκcube _ hcube, smul_smul]
      norm_num
  -- the isotopy that shrinks the disc
  obtain ⟨Φ, hΦ1, hΦ0, hΦ⟩ := Fibred.exists_isotopy_shrink he he' hball
    (ρ := 1 / 4) (by norm_num) (by norm_num)
  have hiso : SmoothIsotopic (⋃ _ : Fin 1, e.symm '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (e.symm '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) := by
    refine ⟨Φ, hΦ1, hΦ0, ?_⟩
    rw [iUnion_const]
    ext p
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨(1 / 4 : ℝ) • v, ?_, (hΦ v (Metric.sphere_subset_closedBall hv)).symm⟩
      have hv' : ‖v‖ = 1 := by simpa using hv
      rw [mem_sphere_zero_iff_norm, norm_smul, hv']
      norm_num
    · rintro ⟨w, hw, rfl⟩
      have hw' : ‖w‖ = 1 / 4 := by simpa using hw
      have h4 : (4 : ℝ) • w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, hw']
        norm_num
      refine ⟨e.symm ((4 : ℝ) • w), ⟨_, h4, rfl⟩, ?_⟩
      show (Φ (1, e.symm ((4 : ℝ) • w))).2 = e.symm w
      rw [hΦ _ (Metric.sphere_subset_closedBall h4), smul_smul]
      norm_num
  have hcl := curveClass_eq_of_smoothIsotopic o R A (c := fun _ : Fin 1 => _) (fun _ => hCs)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) hiso
  rw [iUnion_const] at hcl
  rw [hcl, ← hrange]
  exact curveClass_range_chartCircle o R A hψ hbij hinj

/-- **The product formula for disjoint curves.**  The class of a finite disjoint union of smooth
simple closed curves of a surface is the product of the classes of the curves, in the order of
their numbering. -/
theorem curveClass_iUnion_eq_prod (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R]
    (A : Rˣ) {n : ℕ} {c : Fin n → Set S} (hc : ∀ i, IsSmoothSimpleClosedCurve (c i))
    (hd : Pairwise (Function.onFun Disjoint c)) :
    curveClass o R A (⋃ i, c i) = (List.ofFn fun i => curveClass o R A (c i)).prod := by
  choose γ hγ hγp hγd hγinj hγint hγr using hc
  have h := curveClass_iUnion_range o R A (γ := γ) hγ hγp
    (fun i t h0 => by
      have h1 : (1 : ℝ) = 0 := hγd i t (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) (by rw [h0]; rfl)
      exact one_ne_zero h1)
    (fun i j t t' h => by
      have hij : i = j := by
        by_contra hne
        exact Set.disjoint_left.1 (hd hne) (hγr i ▸ mem_range_self t) (hγr j ▸ ⟨t', h.symm⟩)
      subst hij
      exact ⟨rfl, hγinj i t t' h⟩)
    hγint
  simpa only [hγr] using h

/-- The class of a disjoint union of smooth simple closed curves is the class of the first curve
times the class of the union of the others. -/
theorem curveClass_iUnion_succ (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R]
    (A : Rˣ) {n : ℕ} {c : Fin (n + 1) → Set S} (hc : ∀ i, IsSmoothSimpleClosedCurve (c i))
    (hd : Pairwise (Function.onFun Disjoint c)) :
    curveClass o R A (⋃ i, c i) =
      curveClass o R A (c 0) * curveClass o R A (⋃ i : Fin n, c i.succ) := by
  rw [curveClass_iUnion_eq_prod o R A hc hd, List.ofFn_succ, List.prod_cons,
    curveClass_iUnion_eq_prod o R A (fun i => hc i.succ)
      (fun i j hij => hd (fun h => hij (Fin.succ_injective _ h)))]

/-- **Removing a trivial component.**  If one curve of a finite disjoint union of smooth simple
closed curves bounds a smooth disc, the class of the union is `-(A² + A⁻²)` times the class of
the union of the other curves. -/
theorem curveClass_iUnion_eq_smul_succAbove (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*)
    [CommRing R] (A : Rˣ) {n : ℕ} {c : Fin (n + 1) → Set S}
    (hc : ∀ i, IsSmoothSimpleClosedCurve (c i)) (hd : Pairwise (Function.onFun Disjoint c))
    {i₀ : Fin (n + 1)} (h₀ : BoundsSmoothDisk (c i₀)) :
    curveClass o R A (⋃ i, c i) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) •
        curveClass o R A (⋃ j : Fin n, c (i₀.succAbove j)) := by
  -- the same curves with the trivial one first
  set f : Fin (n + 1) → Fin (n + 1) := Fin.cons (α := fun _ => Fin (n + 1)) i₀ i₀.succAbove
    with hf
  have hf0 : f 0 = i₀ := Fin.cons_zero (α := fun _ => Fin (n + 1)) i₀ i₀.succAbove
  have hfs : ∀ j : Fin n, f j.succ = i₀.succAbove j := fun j =>
    Fin.cons_succ (α := fun _ => Fin (n + 1)) i₀ i₀.succAbove j
  have hU : (⋃ i, c i) = ⋃ i : Fin (n + 1), c (f i) := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      rcases Fin.eq_self_or_eq_succAbove i₀ i with rfl | ⟨j, rfl⟩
      · exact ⟨0, by rwa [hf0]⟩
      · exact ⟨j.succ, by rwa [hfs]⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩
  have hinj : Function.Injective f := by
    rw [hf]
    refine Fin.cons_injective_iff.2 ⟨?_, Fin.succAbove_right_injective⟩
    rintro ⟨j, hj⟩
    exact Fin.succAbove_ne i₀ j hj
  rw [hU, curveClass_iUnion_succ o R A (fun i => hc (f i)) (fun i j hij => hd (hinj.ne hij)),
    hf0]
  simp only [hfs]
  rw [curveClass_eq_of_boundsSmoothDisk o R A (hc i₀) h₀, neg_mul, smul_mul_assoc, one_mul, ← neg_smul]
  congr 1
  ring

/-- **Trivial components.**  The class of a finite disjoint union of smooth simple closed curves
is a power of `-A² - A⁻²` times the class of the union of those that bound no disc: the exponent
is the number of the curves that bound a smooth disc. -/
theorem curveClass_iUnion_eq_pow_smul (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*)
    [CommRing R] (A : Rˣ) {n : ℕ} {c : Fin n → Set S}
    (hc : ∀ i, IsSmoothSimpleClosedCurve (c i)) (hd : Pairwise (Function.onFun Disjoint c)) :
    curveClass o R A (⋃ i, c i) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ {i | BoundsSmoothDisk (c i)}.ncard •
        curveClass o R A (⋃ i ∈ {i | ¬ BoundsSmoothDisk (c i)}, c i) := by
  induction n with
  | zero =>
    have h0 : {i : Fin 0 | BoundsSmoothDisk (c i)} = ∅ := Set.eq_empty_of_isEmpty _
    rw [h0, Set.ncard_empty, pow_zero, one_smul]
    simp
  | succ n ih =>
    by_cases h : ∃ i₀, BoundsSmoothDisk (c i₀)
    · obtain ⟨i₀, h₀⟩ := h
      rw [curveClass_iUnion_eq_smul_succAbove o R A hc hd h₀,
        ih (fun j => hc _) (fun i j hij => hd (Fin.succAbove_right_injective.ne hij)), smul_smul,
        ← pow_succ']
      have hcard : {i | BoundsSmoothDisk (c i)}.ncard =
          {j : Fin n | BoundsSmoothDisk (c (i₀.succAbove j))}.ncard + 1 := by
        have himg : {i | BoundsSmoothDisk (c i)} =
            insert i₀ (i₀.succAbove '' {j : Fin n | BoundsSmoothDisk (c (i₀.succAbove j))}) := by
          ext i
          simp only [mem_ofPred_eq, mem_insert_iff, mem_image]
          constructor
          · intro hi
            rcases Fin.eq_self_or_eq_succAbove i₀ i with rfl | ⟨j, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨j, hi, rfl⟩
          · rintro (rfl | ⟨j, hj, rfl⟩)
            · exact h₀
            · exact hj
        rw [himg, Set.ncard_insert_of_notMem (by
          rintro ⟨j, -, hj⟩
          exact Fin.succAbove_ne i₀ j hj) (Set.toFinite _),
          Set.ncard_image_of_injective _ Fin.succAbove_right_injective]
      have hun : (⋃ i ∈ {i | ¬ BoundsSmoothDisk (c i)}, c i) =
          ⋃ j ∈ {j : Fin n | ¬ BoundsSmoothDisk (c (i₀.succAbove j))}, c (i₀.succAbove j) := by
        ext x
        simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
        constructor
        · rintro ⟨i, hi, hx⟩
          rcases Fin.eq_self_or_eq_succAbove i₀ i with rfl | ⟨j, rfl⟩
          · exact (hi h₀).elim
          · exact ⟨j, hi, hx⟩
        · rintro ⟨j, hj, hx⟩
          exact ⟨_, hj, hx⟩
      rw [hcard, hun]
    · have h0 : {i | BoundsSmoothDisk (c i)} = ∅ :=
        Set.eq_empty_of_forall_notMem fun i hi => h ⟨i, hi⟩
      have h1 : {i | ¬ BoundsSmoothDisk (c i)} = univ :=
        Set.eq_univ_of_forall fun i hi => h ⟨i, hi⟩
      rw [h0, Set.ncard_empty, pow_zero, one_smul, h1]
      simp

end Skein
