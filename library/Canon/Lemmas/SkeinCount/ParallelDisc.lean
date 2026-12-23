/-
Discs on two parallel copies of ℝ³.
-/
import Canon.Lemmas.Manifold.IntersectionStability
import Canon.Lemmas.SkeinCount.Cylinder.DiscCurve
import Canon.Lemmas.SkeinCount.ParallelBrane

/-!
# Discs on a brane with two components

The disc `(z, i(1 - |z|²))` on one of two parallel copies of `ℝ³` is transverse and has linking
number `-1` with this copy and `0` with the other.
-/

noncomputable section

open Set Module Topology
open scoped Manifold ContDiff
open Canon.Models.CayleyDisc

namespace SkeinsOnBranes.Disc

/-- The vector from the first copy of `ℝ³` to the first or to the second. -/
def shift (b : Bool) : Fin 3 → ℂ :=
  bif b then 0 else Flat.offset

/-- The disc on one of the copies. -/
def parallelCurve (b : Bool) : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) where
  carrier := Surface
  orientation := orientation
  orientation_eq _ := rfl
  toFun p := discMap p + shift b
  contMDiff_toFun := contMDiff_discMap.add contMDiff_const
  nodes := ∅
  isNodeSet := isNodeSet_empty _

theorem mfderiv_parallelCurve (b : Bool) (p : Surface) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun q => discMap q + shift b) p =
      mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) discMap p :=
  (((hasFDerivAt_id (discMap p)).add_const (shift b)).hasMFDerivAt.comp p
    (contMDiff_discMap.mdifferentiable (by norm_num) p).hasMFDerivAt).mfderiv

/-- The meeting point of the disc with the chain. -/
def parallelPoint (b : Bool) : Flat.Chain ⊕ Flat.Chain :=
  Sum.inl (bif b then Sum.inl chainPoint else Sum.inr chainPoint)

theorem abs_im_discMap_lt {p : Surface} (hp : p ∈ (𝓡∂ 2).interior Surface) :
    |(discMap p 0).im| < 1 := by
  have h := norm_lt_one hp
  show |-((1 - ((val p).re ^ 2 + (val p).im ^ 2)) / 2 * (val p).im)| < 1
  rw [abs_neg, abs_lt]
  constructor <;> nlinarith [sq_nonneg (val p).re, sq_nonneg (val p).im, sq_nonneg ((val p).im - 1),
    sq_nonneg ((val p).im + 1)]

/-- The disc meets the chain of its own copy of `ℝ³` only, and this once. -/
theorem eq_parallelPoint {b : Bool} {p : Surface} {w : Flat.Chain ⊕ Flat.Chain}
    (hp : p ∈ (𝓡∂ 2).interior Surface)
    (h : discMap p + shift b = Sum.elim (Flat.twoHalf 1) (Flat.twoHalf (-1)) w) :
    p = middle ∧ w = parallelPoint b := by
  have key (e : ℝ) (k : Bool) (v : EuclideanHalfSpace 4)
      (h : discMap p + shift b = Flat.halfLinear e v.val + shift k) :
      k = b ∧ discMap p = Flat.halfLinear e v.val := by
    have h1 := abs_lt.1 (abs_im_discMap_lt hp)
    have h0 := congrArg Complex.im (congrFun h 0)
    rw [Flat.halfLinear_apply] at h0
    cases b <;> cases k <;> simp [shift, Flat.offset] at h0 h
    · exact ⟨rfl, h⟩
    · linarith
    · linarith
    · exact ⟨rfl, h⟩
  rcases w with (v | v) | (v | v)
  · obtain ⟨rfl, h'⟩ := key 1 true v (h.trans (add_zero _).symm)
    obtain ⟨rfl, hv⟩ := eq_middle (w := Sum.inl v) hp h'
    exact ⟨rfl, congrArg Sum.inl hv⟩
  · obtain ⟨rfl, h'⟩ := key 1 false v h
    obtain ⟨rfl, hv⟩ := eq_middle (w := Sum.inl v) hp h'
    exact ⟨rfl, congrArg (fun v => Sum.inl (Sum.inr v)) (Sum.inl_injective hv)⟩
  · exact absurd (eq_middle (w := Sum.inr v) hp
      (key (-1) true v (h.trans (add_zero _).symm)).2).2 Sum.inr_ne_inl
  · exact absurd (eq_middle (w := Sum.inr v) hp (key (-1) false v h).2).2 Sum.inr_ne_inl

theorem parallel_middle (b : Bool) : discMap middle + shift b =
    Sum.elim (Flat.twoHalf 1) (Flat.twoHalf (-1)) (parallelPoint b) := by
  cases b
  · exact congrArg (· + Flat.offset) discMap_middle
  · exact (add_zero _).trans discMap_middle

/-- The crossing is that of the disc on one copy. -/
theorem sumDeriv_parallel (b : Bool) (w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)) :
    Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (fun q => discMap q + shift b)
      (Sum.elim (Flat.twoHalf 1) (Flat.twoHalf (-1))) middle (parallelPoint b) w = crossing w := by
  refine congrArg₂ (fun a b : Fin 3 → ℂ => a + b)
    (DFunLike.congr_fun (mfderiv_parallelCurve b middle) w.1) ?_
  refine ((DFunLike.congr_fun (Manifold.mfderiv_comp_inl (I := 𝓡∂ 4) (I₂ := 𝓘(ℝ, Fin 3 → ℂ))
    (Sum.elim (Flat.twoHalf 1) (Flat.twoHalf (-1))) _) w.2).symm.trans
      (Flat.mfderiv_twoHalf 1 _ w.2)).trans (Flat.mfderiv_chainMap_inl chainPoint w.2).symm

theorem sign_parallel (b : Bool) : Manifold.intersectionSign orientation
    (Flat.chainOrientation.sum Flat.chainOrientation) Flat.ambient (fun q => discMap q + shift b)
      (Sum.elim (Flat.twoHalf 1) (Flat.twoHalf (-1))) middle (parallelPoint b) = -1 := by
  have h1 := (Manifold.intersectionSign_eq_of_frames (oA := orientation)
    (oB := Flat.chainOrientation.sum Flat.chainOrientation) (oN := Flat.ambient)
    (parallel_middle b) crossing_bijective (LinearEquiv.refl ℝ _)
    (LinearEquiv.refl ℝ _) (LinearEquiv.refl ℝ _) (sumDeriv_parallel b)).2
  have h2 := (Manifold.intersectionSign_eq_of_frames (oA := orientation)
    (oB := Flat.chainOrientation) (oN := Flat.ambient)
    discMap_middle crossing_bijective (LinearEquiv.refl ℝ _)
    (LinearEquiv.refl ℝ _) (LinearEquiv.refl ℝ _) fun _ => rfl).2
  refine h1.trans (Eq.trans ?_ (h2.symm.trans sign_crossing))
  cases b <;> rfl

theorem isTransverse_parallel (b : Bool) :
    (parallelCurve b).IsTransverse Flat.parallel.toBraneFamily 0 := by
  have hd (p : Surface) (k : Fin 2) : (parallelCurve b).partialDeriv p k = curve.partialDeriv p k :=
    DFunLike.congr_fun (mfderiv_parallelCurve b p) _
  have ht := isTransverse
  refine NodalMap.isTransverseOff_of_radial ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨x, hx⟩ := ht.1 hp
    cases b
    · exact ⟨Sum.inr x, congrArg (· + Flat.offset) hx⟩
    · exact ⟨Sum.inl x, hx.trans (add_zero _).symm⟩
  · obtain ⟨⟨hpos, -⟩, hind⟩ := ht.2.1 p hp
    obtain ⟨x, hx⟩ := ht.1 hp.1
    have h : (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (Flat.brane.map 0) x
        (Flat.brane.vectorField 0 x)) = Flat.real Flat.field :=
      DFunLike.congr_fun (mfderiv_eq_fderiv.trans Flat.real.fderiv) Flat.field
    refine ⟨hpos.trans_eq (congrArg₂ (fun a b : Fin 3 → ℂ => Flat.form ![a, b]) (hd p 1).symm
      (hd p 0).symm), fun m _ => ?_⟩
    exact (congrArg₂ (fun a b : Fin 3 → ℂ => LinearIndependent ℝ ![a, b]) (hd p 1).symm
      (h.trans (Flat.mfderiv_twoReal m Flat.field).symm)).mp (hind x hx)
  · refine ⟨fun ⟨m, hm⟩ => ?_, fun w hw => ?_⟩
    · have h0 := congrArg Complex.im (congrFun hm 2)
      have h1 : (Flat.twoReal m 2).im = 0 := by
        rcases m with x | x <;> simp [Flat.twoReal, Flat.offset, Flat.real_apply]
      have h2 : ((discMap p + shift b) 2).im = (1 - ((val p).re ^ 2 + (val p).im ^ 2)) ^ 2 := by
        cases b <;> simp [shift, Flat.offset, discMap, discFormula]
      exact (pow_pos (sub_pos.2 (norm_lt_one hp.1)) 2).ne' (h2.symm.trans (h0.symm.trans h1))
    · obtain ⟨rfl, rfl⟩ := eq_parallelPoint hp.1 hw
      exact fun z => (crossing_bijective.2 z).imp fun w hw => (sumDeriv_parallel b w).trans hw

/-- The disc leaves the chain at its boundary. -/
theorem leavesChain_parallel (b : Bool) :
    (parallelCurve b).LeavesChain Flat.parallel.toBraneFamily 0 := by
  have hd (p : Surface) (k : Fin 2) : (parallelCurve b).partialDeriv p k = curve.partialDeriv p k :=
    DFunLike.congr_fun (mfderiv_parallelCurve b p) _
  refine (isTransverse_parallel b).leavesChain_of_dual Flat.isTamed (fun m w => ?_) fun p hp =>
    (hd p 0).trans ((isHolomorphicAlongBoundary p hp).trans (congrArg Flat.mulI (hd p 1).symm))
  exact (congrArg₂ (fun a b : Fin 3 → ℂ => Flat.form ![a, Flat.mulI b])
    (Flat.mfderiv_twoReal m w) (Flat.mfderiv_twoReal m Flat.field)).trans
      ((Flat.form_dual w).trans (Flat.exists_twoMetric.choose_spec m Flat.field w).symm)

theorem linkingNumber_parallel (b : Bool) : (parallelCurve b).linkingNumber Flat.parallel 0 =
    Finsupp.single (Flat.copy b) (-1) := by
  classical
  rw [(leavesChain_parallel b).linkingNumber_eq]
  unfold NodalMap.chainCount
  rw [finsum_eq_single (α := (parallelCurve b).carrier × Flat.parallel.Chain) _
    ((middle, parallelPoint b) : Surface × (Flat.Chain ⊕ Flat.Chain))]
  · refine (if_pos (show (middle : (parallelCurve b).carrier) ∈
      (𝓡∂ 2).interior (parallelCurve b).carrier from middle_mem_interior)).trans ?_
    refine congrArg₂ Finsupp.single (by cases b <;> rfl) ?_
    show (1 : ℤ) * _ = _
    rw [one_mul]
    exact sign_parallel b
  · rintro ⟨p, w⟩ hne
    split_ifs with hp
    · rw [Manifold.intersectionSign_of_ne, mul_zero, Finsupp.single_zero]
      exact fun h => hne (Prod.ext (eq_parallelPoint hp h).1 (eq_parallelPoint hp h).2)
    · rfl

end SkeinsOnBranes.Disc
