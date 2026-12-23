/-
A disc whose boundary moves through the third axis.
-/
import Canon.Lemmas.Manifold.IntersectionStability
import Canon.Lemmas.SkeinCount.Adapted.Sign
import Canon.Lemmas.SkeinCount.Cylinder.DiscCurve
import Canon.Lemmas.SkeinCount.DiscBoundary
import Canon.Lemmas.SkeinCount.Linking.HalfPlane

/-!
# A disc that moves through the third axis

The disc with boundary the unit circle about `(p, 0, 0)`, for `0 ≤ p`, meets the two half-spaces of
the chain of `SkeinsOnBranes.Flat.crossed` once, with sign `-1`.  It meets the four-space in the
chain once with sign `1` if `p < 1`, and not at all if `1 < p`.

## Main results

* `SkeinsOnBranes.Disc.moved`: the disc.
* `SkeinsOnBranes.Disc.finsum_moved`: the number of its points on the chain.
-/

open Module Set
open SkeinCount.Flat (Part)
open Canon.Models.CayleyDisc
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.Disc

/-- The vector `(p, 0, 0)`. -/
def move (p : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 p

/-- The disc with boundary the unit circle about `(p, 0, 0)`. -/
def movedMap (p : ℝ) (z : Surface) : Fin 3 → ℂ :=
  discMap z + Flat.real (move p)

/-- The disc as a curve. -/
def moved (p : ℝ) : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) where
  carrier := Surface
  orientation := orientation
  orientation_eq _ := rfl
  toFun := movedMap p
  contMDiff_toFun := contMDiff_discMap.add contMDiff_const
  nodes := ∅
  isNodeSet := isNodeSet_empty _

theorem mfderiv_movedMap (p : ℝ) (z : Surface) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (movedMap p) z =
      mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) discMap z :=
  (((hasFDerivAt_id (discMap z)).add_const (Flat.real (move p))).hasMFDerivAt.comp z
    (contMDiff_discMap.mdifferentiable (by norm_num) z).hasMFDerivAt).mfderiv

variable {p : ℝ}

/-- The meeting point with the two half-spaces. -/
def halfPoint (p : ℝ) : EuclideanHalfSpace 4 :=
  ⟨EuclideanSpace.single 0 1 + EuclideanSpace.single 1 p, by simp⟩

/-- The disc meets the two half-spaces once. -/
theorem eq_halfPoint {z : Surface} {w : Flat.Chain} (hz : z ∈ (𝓡∂ 2).interior Surface)
    (h : movedMap p z = Flat.chainMap w) : z = middle ∧ w = Sum.inl (halfPoint p) := by
  have key (e : ℝ) (v : EuclideanHalfSpace 4) (h : movedMap p z = Flat.halfLinear e v.val) :
      discMap z = Flat.halfLinear e (v.val - EuclideanSpace.single 1 p) := by
    refine (eq_sub_of_add_eq h).trans ?_
    rw [map_sub]
    congr 1
    rw [Flat.halfLinear_apply]
    funext k
    fin_cases k <;> simp [move, Flat.real_apply]
  have hv (v : EuclideanHalfSpace 4) :
      0 ≤ (v.val - EuclideanSpace.single 1 p : EuclideanSpace ℝ (Fin 4)) 0 := by
    simpa using v.2
  rcases w with v | v
  · obtain ⟨h1, h2⟩ := eq_middle (w := Sum.inl ⟨_, hv v⟩) hz (key 1 v h)
    refine ⟨h1, congrArg Sum.inl (Subtype.ext ?_)⟩
    exact sub_eq_iff_eq_add.1 (congrArg Subtype.val (Sum.inl_injective h2))
  · exact absurd (eq_middle (w := Sum.inr ⟨_, hv v⟩) hz (key (-1) v h)).2 Sum.inr_ne_inl

theorem movedMap_middle (p : ℝ) : movedMap p middle = Flat.chainMap (Sum.inl (halfPoint p)) := by
  show discMap middle + Flat.real (move p) = Flat.halfLinear 1 (halfPoint p).val
  rw [discMap_middle, halfPoint, map_add]
  congr 1
  rw [Flat.halfLinear_apply]
  funext k
  fin_cases k <;> simp [move, Flat.real_apply]

/-- The point of the four-space which the disc meets. -/
def fourPoint (p : ℝ) : Part :=
  ⟨⟨WithLp.toLp 2 ![Real.exp (-((1 - p ^ 2) / 2 * p)), 0, 0, (1 - p ^ 2) ^ 2],
    (Real.exp_pos _).le⟩, Real.exp_pos _⟩

/-- The disc meets the four-space over `-p` only. -/
theorem eq_fourPoint {z : Surface} {v : Part} (hz : z ∈ (𝓡∂ 2).interior Surface)
    (h : movedMap p z = Flat.crossing v) : val z = (-p : ℝ) ∧ v = fourPoint p := by
  have hlt := norm_lt_one hz
  obtain ⟨h0r, h0i⟩ := Complex.ext_iff.1 (congrFun h 0)
  obtain ⟨h1r, h1i⟩ := Complex.ext_iff.1 (congrFun h 1)
  obtain ⟨h2r, h2i⟩ := Complex.ext_iff.1 (congrFun h 2)
  simp [movedMap, discMap, discFormula, Flat.crossing, Flat.crossingFun, move,
    Flat.real_apply] at h0r h0i h1r h1i h2r h2i
  have hx : (val z).re = -p := by linarith
  have hy : (val z).im = 0 := by nlinarith
  refine ⟨Complex.ext (by simpa using hx) (by simpa using hy), ?_⟩
  have hv : v.1.val 0 = Real.exp (-((1 - p ^ 2) / 2 * p)) := by
    rw [← Real.exp_log (show 0 < v.1.val 0 from v.2), ← h1i, hx, hy]
    ring_nf
  refine Subtype.ext (Subtype.ext (PiLp.ext fun k => ?_))
  fin_cases k
  · exact hv
  · simpa [fourPoint, hy] using h1r.symm
  · exact h2r.symm
  · simpa [fourPoint, hx, hy] using h2i.symm

theorem movedMap_eq_crossing {z : Surface} (hz : val z = (-p : ℝ)) :
    movedMap p z = Flat.crossing (fourPoint p) := by
  funext k
  fin_cases k <;> apply Complex.ext <;>
    simp [movedMap, discMap, discFormula, Flat.crossing, Flat.crossingFun, move, Flat.real_apply,
      fourPoint, hz]
  ring

theorem sumDeriv_half (s p : ℝ) (w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)) :
    Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (movedMap p) (Flat.crossed.chainMap s) middle
      (Sum.inl (Sum.inl (halfPoint p))) w = crossing w := by
  refine congrArg₂ (fun a b : Fin 3 → ℂ => a + b)
    (DFunLike.congr_fun (mfderiv_movedMap p middle) w.1) ?_
  refine ((DFunLike.congr_fun (Manifold.mfderiv_comp_inl (I := 𝓡∂ 4) (I₂ := 𝓘(ℝ, Fin 3 → ℂ))
    (Sum.elim Flat.chainMap Flat.crossing) _) w.2).symm.trans ?_)
  exact (Flat.mfderiv_chainMap_inl (halfPoint p) w.2).trans
    (Flat.mfderiv_chainMap_inl chainPoint w.2).symm

/-- The point on the half-space has sign `-1`. -/
theorem sign_half (s p : ℝ) : Manifold.intersectionSign orientation Flat.crossed.chainOrientation
    Flat.ambient (movedMap p) (Flat.crossed.chainMap s) middle (Sum.inl (Sum.inl (halfPoint p))) =
      -1 := by
  have h1 := (Manifold.intersectionSign_eq_of_frames (oA := orientation)
    (oB := Flat.crossed.chainOrientation) (oN := Flat.ambient) (g := Flat.crossed.chainMap s)
    (b := Sum.inl (Sum.inl (halfPoint p)))
    (movedMap_middle p) crossing_bijective (LinearEquiv.refl ℝ _)
    (LinearEquiv.refl ℝ _) (LinearEquiv.refl ℝ _) (sumDeriv_half s p)).2
  have h2 := (Manifold.intersectionSign_eq_of_frames (oA := orientation)
    (oB := Flat.chainOrientation) (oN := Flat.ambient)
    discMap_middle crossing_bijective (LinearEquiv.refl ℝ _)
    (LinearEquiv.refl ℝ _) (LinearEquiv.refl ℝ _) fun _ => rfl).2
  exact h1.trans (h2.symm.trans sign_crossing)

/-- The point on the four-space has sign `1`. -/
theorem sign_four (s : ℝ) {z : Surface} (hz : val z = (-p : ℝ)) (hp : p ∈ Ico 0 1) :
    Manifold.intersectionSign orientation Flat.crossed.chainOrientation
      Flat.ambient (movedMap p) (Flat.crossed.chainMap s) z (Sum.inr (fourPoint p)) = 1 := by
  let bA : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (Equiv.swap 0 1)
  let bB : Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hB : (bB.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      (Manifold.Orientation.euclidean 4).toFun 0 := by
    rw [Basis.orientation_reindex]
    rfl
  refine (Manifold.intersectionSign_eq_sign_det (oA := orientation)
    (oB := Flat.crossed.chainOrientation) (oN := Flat.ambient) (g := Flat.crossed.chainMap s)
    (b := Sum.inr (fourPoint p)) finrank_euclideanSpace_fin finrank_euclideanSpace_fin
    (by rw [Flat.finrank_complex_three]) bA bB ?_ hB Flat.frame (LinearEquiv.refl ℝ (Fin 3 → ℂ)) ?_
    (movedMap_eq_crossing hz)).trans ?_
  · exact congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => by
      simp [bA, boundaryFrame, Basis.reindex_apply])
  · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
    rw [Orientation.map_refl]
    rfl
  · have hi : index z = true := by
      have h1 : val z ≠ 1 := fun h => by
        have := congrArg Complex.re (hz.symm.trans h)
        simp at this
        linarith [hp.1]
      simp [index, h1]
    have hs : scale true (-p : ℝ) = ⟨0, -((1 + p) ^ 2 / 2)⟩ := by
      apply Complex.ext <;> simp [scale, centre, pow_two]
      ring
    have e1 (v : EuclideanSpace ℝ (Fin 2)) : (show Fin 3 → ℂ from
        mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (movedMap p) z v) =
          ![⟨(1 + p) ^ 2 / 2 * ((3 - 3 * p ^ 2) / 2) * v 0,
              (1 + p) ^ 2 / 2 * ((1 - p ^ 2) / 2) * v 1⟩,
            ⟨-((1 + p) ^ 2 / 2 * ((3 - p ^ 2) / 2) * v 1),
              (1 + p) ^ 2 / 2 * ((1 - 3 * p ^ 2) / 2) * v 0⟩,
            ⟨0, 4 * p * (1 - p ^ 2) * ((1 + p) ^ 2 / 2) * v 0⟩] := by
      refine (DFunLike.congr_fun (mfderiv_movedMap p z) v).trans ((mfderiv_discMap z v).trans ?_)
      rw [fderiv_discFormula_apply, hi, hz, hs]
      funext k
      fin_cases k <;> apply Complex.ext <;>
        simp [dot, planeEquiv_apply, planeCoord_apply] <;> ring
    have e2 := Flat.mfderiv_crossed s (fourPoint p)
    set κ := (1 + p) ^ 2 / 2 with hκ
    set c := ((fourPoint p).1.val 0)⁻¹ with hc
    have hc0 : 0 < c := inv_pos.2 (fourPoint p).2
    have hκ0 : 0 < κ := by
      have := hp.1
      positivity
    rw [Basis.det_apply, ← Matrix.det_submatrix_equiv_self (finSumFinEquiv (m := 2) (n := 4)).symm]
    rw [show Matrix.submatrix _ _ _ = (!![0, κ * ((3 - 3 * p ^ 2) / 2), c, 0, 0, 0;
        κ * ((1 - p ^ 2) / 2), 0, 0, 1, 0, 0; -(κ * ((3 - p ^ 2) / 2)), 0, 0, 1, 0, 0;
        0, κ * ((1 - 3 * p ^ 2) / 2), c, 0, 0, 0; 0, 0, 0, 0, 1, 0;
        0, 4 * p * (1 - p ^ 2) * κ, 0, 0, 0, 1] : Matrix (Fin 6) (Fin 6) ℝ) from ?_]
    · rw [show Matrix.det _ = c * κ ^ 2 * (2 - p ^ 2) by
        simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
        ring]
      rw [sign_pos (mul_pos (mul_pos hc0 (pow_pos hκ0 2)) (by nlinarith [hp.1, hp.2]))]
      rfl
    · have hC : ∀ j : Fin 6, Sum.elim (fun i => LinearEquiv.refl ℝ (Fin 3 → ℂ)
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (movedMap p) z (bA i)))
            (fun j => LinearEquiv.refl ℝ (Fin 3 → ℂ) (mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ)
              (Flat.crossed.chainMap s) (Sum.inr (fourPoint p)) (bB j)))
                ((finSumFinEquiv (m := 2) (n := 4)).symm j) =
          (![![⟨0, κ * ((1 - p ^ 2) / 2)⟩, ⟨-(κ * ((3 - p ^ 2) / 2)), 0⟩, ⟨0, 0⟩],
            ![⟨κ * ((3 - 3 * p ^ 2) / 2), 0⟩, ⟨0, κ * ((1 - 3 * p ^ 2) / 2)⟩,
              ⟨0, 4 * p * (1 - p ^ 2) * κ⟩],
            ![⟨c, 0⟩, ⟨0, c⟩, ⟨0, 0⟩], ![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩],
            ![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩]] : Fin 6 → Fin 3 → ℂ) j := by
        intro j
        fin_cases j
        · exact (e1 (bA 0)).trans (by simp [bA])
        · exact (e1 (bA 1)).trans (by simp [bA])
        · exact (e2 (bB 0)).trans (by simp [bB])
        · exact (e2 (bB 1)).trans (by simp [bB])
        · exact (e2 (bB 2)).trans (by simp [bB])
        · exact (e2 (bB 3)).trans (by simp [bB])
      refine Matrix.ext fun i j => ?_
      rw [Matrix.submatrix_apply, Basis.toMatrix_apply, hC, Basis.repr_reindex_apply, frame_repr]
      fin_cases i <;> fin_cases j <;> simp

theorem movedMap_boundary (p : ℝ) {z : Surface} (hz : z ∈ (𝓡∂ 2).boundary Surface) :
    movedMap p z = Flat.real (WithLp.toLp 2 ![(val z).re + p, (val z).im, 0]) := by
  rw [movedMap, discMap_boundary hz, ← map_add]
  refine congrArg Flat.real (PiLp.ext fun k => ?_)
  fin_cases k <;> simp [move]

/-- The unit circle about `(p, 0, 0)` misses the third axis. -/
theorem eq_one_of_crossing (hp : 0 ≤ p) {v : Part} {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1)
    (h : Flat.crossing v = Flat.real (WithLp.toLp 2 ![a + p, b, 0])) : p = 1 := by
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v : Fin 3 → ℝ))
    (Flat.eq_crossingPoint h).2
  simp only [Flat.filmLinear_apply] at h1
  have ha : a + p = 0 := (congrFun h1 0).trans (by simp)
  have hb : b = 0 := congrFun h1 1
  have h2 : (p - 1) * (p + 1) = 0 := by
    rw [hb, eq_neg_of_add_eq_zero_left ha] at hab
    linear_combination hab
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (by positivity))

/-- The disc leaves the chain at its boundary. -/
theorem leavesChain_moved (s : ℝ) (hp : 0 ≤ p) (h1 : p ≠ 1) :
    (moved p).LeavesChain Flat.crossed s := by
  have hd (z : Surface) (k : Fin 2) : (moved p).partialDeriv z k = curve.partialDeriv z k :=
    DFunLike.congr_fun (mfderiv_movedMap p z) _
  refine NodalMap.leavesChain_of_isHolomorphicOn (J := Flat.complexStructure)
    (fun z hz => ⟨_, (movedMap_boundary p hz).symm⟩) (fun z hz => ?_) (fun z hz m _ => ?_)
    Flat.isTamed (fun m => ⟨1, fun w => (Flat.symplectic_dual m w).trans (one_mul _).symm⟩)
    fun z hz => (hd z 0).trans
      ((isHolomorphicAlongBoundary z hz).trans (congrArg Flat.mulI (hd z 1).symm))
  · rintro (w | v) hw
    · by_contra hw'
      exact Flat.chainMap_notMem w (fun ⟨b, hb⟩ => hw' ⟨b, congrArg Sum.inl hb⟩)
        ⟨_, (movedMap_boundary p hz).symm.trans hw⟩
    · exact absurd (eq_one_of_crossing hp (sq_add_sq hz)
        (hw.symm.trans (movedMap_boundary p hz))) h1
  · obtain ⟨x, hx⟩ := isTransverse.1 hz
    exact (congrArg₂ (fun a b : Fin 3 → ℂ => LinearIndependent ℝ ![a, b]) (hd z 1).symm
      ((Flat.mfderiv_real x Flat.field).trans (Flat.mfderiv_real m Flat.field).symm)).mp
        ((isTransverse.2.1 z ⟨hz, notMem_empty _⟩).2 x hx)

open Classical in
/-- The number of interior points of the disc on the chain, for any weights `n`. -/
theorem finsum_moved (s : ℝ) {T : Type*} (κ : T) (n : Flat.crossed.Chain → ℤ) (hp : 0 ≤ p)
    (h1 : p ≠ 1) : (∑ᶠ q : Surface × Flat.crossed.Chain, if q.1 ∈ (𝓡∂ 2).interior Surface then
      Finsupp.single κ (n q.2 * Manifold.intersectionSign orientation
        Flat.crossed.chainOrientation Flat.ambient (movedMap p) (Flat.crossed.chainMap s) q.1 q.2)
        else 0) = Finsupp.single κ (-n (Sum.inl (Sum.inl (halfPoint p)))) +
          if p ≤ 1 then Finsupp.single κ (n (Sum.inr (fourPoint p))) else 0 := by
  let f (q : Surface × (Flat.Chain ⊕ Part)) : T →₀ ℤ :=
    if q.1 ∈ (𝓡∂ 2).interior Surface then Finsupp.single κ (n q.2 *
      Manifold.intersectionSign orientation Flat.crossed.chainOrientation Flat.ambient (movedMap p)
        (Flat.crossed.chainMap s) q.1 q.2) else 0
  change ∑ᶠ q, f q = _
  let a : Surface × (Flat.Chain ⊕ Part) := (middle, Sum.inl (Sum.inl (halfPoint p)))
  have ha : f a = Finsupp.single κ (-n (Sum.inl (Sum.inl (halfPoint p)))) :=
    (if_pos middle_mem_interior).trans (congrArg (Finsupp.single κ)
      ((congrArg (n _ * ·) (sign_half s p)).trans (mul_neg_one _)))
  have hlt {z : Surface} (hz : z ∈ (𝓡∂ 2).interior Surface) (h : val z = (-p : ℝ)) : p < 1 := by
    have := norm_lt_one hz
    rw [h] at this
    simp at this
    exact (abs_lt.1 this).2
  have hoff (q : Surface × (Flat.Chain ⊕ Part)) (hq : f q ≠ 0) :
      q = a ∨ p < 1 ∧ val q.1 = (-p : ℝ) ∧ q.2 = Sum.inr (fourPoint p) := by
    have hi : q.1 ∈ (𝓡∂ 2).interior Surface := by_contra fun h => hq (if_neg h)
    have h : movedMap p q.1 = Flat.crossed.chainMap s q.2 := by_contra fun h => hq <|
      (if_pos hi).trans ((congrArg (Finsupp.single κ) ((congrArg (_ * ·)
        (Manifold.intersectionSign_of_ne (B := Flat.crossed.Chain) h)).trans (mul_zero _))).trans
          (Finsupp.single_zero κ))
    obtain ⟨z, w | v⟩ := q
    · obtain ⟨h2, h3⟩ := eq_halfPoint hi h
      exact .inl (Prod.ext h2 (congrArg Sum.inl h3))
    · obtain ⟨h2, h3⟩ := eq_fourPoint hi h
      exact .inr ⟨hlt hi h2, h2, congrArg Sum.inr h3⟩
  split_ifs with h2
  · have hp1 : p < 1 := lt_of_le_of_ne h2 h1
    let z : Surface := ⟨(-p : ℝ), by simpa [abs_of_nonneg hp] using h2⟩
    have hz : z ∈ (𝓡∂ 2).interior Surface :=
      ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint z).resolve_right fun h => by
        have h3 : ‖((-p : ℝ) : ℂ)‖ = 1 := (mem_boundary_iff z).1 h
        simp [abs_of_nonneg hp, h1] at h3
    let b : Surface × (Flat.Chain ⊕ Part) := (z, Sum.inr (fourPoint p))
    have hb : f b = Finsupp.single κ (n (Sum.inr (fourPoint p))) := (if_pos hz).trans
      (congrArg (Finsupp.single κ)
        ((congrArg (n _ * ·) (sign_four s rfl ⟨hp, hp1⟩)).trans (mul_one _)))
    rw [finsum_eq_sum_of_support_subset (s := {a, b}) _ fun q hq => ?_, Finset.sum_pair ?_, ha, hb]
    · exact fun h => Sum.inl_ne_inr (congrArg Prod.snd h)
    · refine (Finset.mem_coe.2 (Finset.mem_insert.2 ?_))
      exact (hoff q hq).imp id fun h =>
        Finset.mem_singleton.2 (Prod.ext (val_injective h.2.1) h.2.2)
  · rw [add_zero]
    exact (finsum_eq_single _ a fun q hq => by_contra fun h =>
      (hoff q h).elim hq fun h => h2 h.1.le).trans ha

end SkeinsOnBranes.Disc
