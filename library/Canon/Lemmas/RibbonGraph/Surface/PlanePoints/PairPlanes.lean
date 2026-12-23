/-
The two planes beside each other in a plane, moved to the two halves of the unit square.
-/
import Canon.Lemmas.RibbonGraph.Surface.IsotopicEmbeddings
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.FamilyPoints
import Canon.Lemmas.RibbonGraph.Surface.EmbeddingIsotopy
import Canon.Lemmas.RibbonGraph.Surface.IsotopyMotion

/-!
# Two planes beside each other

In the coordinate in which the plane is a round disc, two discs of half the radius lie beside each
other along the second coordinate. Read on the plane these are two embedded planes. While the
identification of the plane with the disc is relaxed to the identity, they move to the two
affine maps of the square onto its halves, and the images of the open square stay in the two
half planes.

## Main definitions

* `RibbonGraphB.centreExpand`: the inverse of the shrinking towards the centre.
* `RibbonGraphB.pairMap`: the moving maps.
* `RibbonGraphB.pairHalf`: the two half planes.
* `RibbonGraphB.pairPlane`: the two planes.

## Main statements

* `RibbonGraphB.isEmbeddingIsotopy_pairMap`: the motion is an isotopy of the open square inside
  each half plane.
* `RibbonGraphB.pairMap_line`: the line of first coordinate `1 / 2` is kept, with its direction
  across and its order.
-/

open Set Filter Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

noncomputable section

namespace RibbonGraphB

open SkeinCat

/-! ### The inverse of shrinking -/

/-- The inverse of `RibbonGraphB.centreShrink`, on the disc where it is defined. -/
def centreExpand (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 / 2 + (√(1 - c ^ 2 * centreSq p))⁻¹ * (p.1 - 1 / 2),
    1 / 2 + (√(1 - c ^ 2 * centreSq p))⁻¹ * (p.2 - 1 / 2))

theorem contDiffAt_centreExpand {q : ℝ × ℝ × ℝ} (h : q.1 ^ 2 * centreSq q.2 < 1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => centreExpand q.1 q.2) q := by
  have h0 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => 1 - q.1 ^ 2 * centreSq q.2) q := by
    unfold centreSq
    fun_prop
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => (√(1 - q.1 ^ 2 * centreSq q.2))⁻¹) q :=
    (h0.sqrt (sub_pos.2 h).ne').inv (Real.sqrt_pos.2 (sub_pos.2 h)).ne'
  unfold centreExpand
  fun_prop

theorem centreSq_centreExpand {c : ℝ} {p : ℝ × ℝ} (h : c ^ 2 * centreSq p < 1) :
    centreSq (centreExpand c p) = centreSq p / (1 - c ^ 2 * centreSq p) := by
  conv_rhs => rw [← Real.sq_sqrt (sub_pos.2 h).le]
  have := (Real.sqrt_pos.2 (sub_pos.2 h)).ne'
  simp only [centreSq, centreExpand, add_sub_cancel_left]
  field_simp

/-- Shrinking undoes expanding. -/
theorem centreShrink_centreExpand {c : ℝ} {p : ℝ × ℝ} (h : c ^ 2 * centreSq p < 1) :
    centreShrink c (centreExpand c p) = p := by
  have h1 := sub_pos.2 h
  have hs := Real.sqrt_pos.2 h1
  have e : √(1 + c ^ 2 * centreSq (centreExpand c p)) = (√(1 - c ^ 2 * centreSq p))⁻¹ := by
    rw [centreSq_centreExpand h, ← Real.sqrt_inv]
    congr 1
    field_simp
    ring
  have k : ∀ a : ℝ,
      1 / 2 + √(1 - c ^ 2 * centreSq p) * ((√(1 - c ^ 2 * centreSq p))⁻¹ * (a - 1 / 2)) = a :=
    fun a => by rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, add_sub_cancel]
  unfold centreShrink
  rw [e, inv_inv]
  exact Prod.ext (by simp only [centreExpand, add_sub_cancel_left]; exact k p.1)
    (by simp only [centreExpand, add_sub_cancel_left]; exact k p.2)

/-- A radial map keeps the line through the centre across to the row. -/
theorem fderiv_radial_line {g : ℝ → ℝ} {p : ℝ × ℝ} (hp : p.1 = 1 / 2)
    (hg : DifferentiableAt ℝ g (centreSq p)) :
    fderiv ℝ (fun q : ℝ × ℝ => (1 / 2 + g (centreSq q) * (q.1 - 1 / 2),
      1 / 2 + g (centreSq q) * (q.2 - 1 / 2))) p (1, 0) = (g (centreSq p), 0) := by
  have hn : HasFDerivAt centreSq ((2 * (p.1 - 1 / 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * (p.2 - 1 / 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (((hasFDerivAt_fst.sub_const _).pow 2).add ((hasFDerivAt_snd.sub_const _).pow 2)).congr_fderiv
      (by simp)
  have ha := hg.hasDerivAt.comp_hasFDerivAt p hn
  have h : HasFDerivAt (fun q : ℝ × ℝ => (1 / 2 + g (centreSq q) * (q.1 - 1 / 2),
      1 / 2 + g (centreSq q) * (q.2 - 1 / 2))) _ p :=
    ((ha.mul (hasFDerivAt_fst.sub_const (1 / 2 : ℝ))).const_add (1 / 2 : ℝ)).prodMk
      ((ha.mul (hasFDerivAt_snd.sub_const (1 / 2 : ℝ))).const_add (1 / 2 : ℝ))
  rw [h.fderiv]
  simp [hp]

theorem fderiv_centreShrink_line (c : ℝ) {p : ℝ × ℝ} (hp : p.1 = 1 / 2) :
    fderiv ℝ (centreShrink c) p (1, 0) = ((√(1 + c ^ 2 * centreSq p))⁻¹, 0) :=
  fderiv_radial_line (g := fun s => (√(1 + c ^ 2 * s))⁻¹) hp
    ((((differentiableAt_id.const_mul _).const_add _).sqrt
      (one_pos.trans_le (one_le_shrinkFactor c p)).ne').inv
      (Real.sqrt_pos.2 (one_pos.trans_le (one_le_shrinkFactor c p))).ne')

theorem fderiv_centreExpand_line {c : ℝ} {p : ℝ × ℝ} (hp : p.1 = 1 / 2)
    (h : c ^ 2 * centreSq p < 1) :
    fderiv ℝ (centreExpand c) p (1, 0) = ((√(1 - c ^ 2 * centreSq p))⁻¹, 0) :=
  fderiv_radial_line (g := fun s => (√(1 - c ^ 2 * s))⁻¹) hp
    ((((differentiableAt_id.const_mul _).const_sub _).sqrt (sub_pos.2 h).ne').inv
      (Real.sqrt_pos.2 (sub_pos.2 h)).ne')

theorem det_fderiv_centreExpand_pos {c : ℝ} {p : ℝ × ℝ} (h : c ^ 2 * centreSq p < 1) :
    0 < (fderiv ℝ (centreExpand c) p).det := by
  obtain ⟨L, hL, hpos, -⟩ := hasFDerivAt_centreShrink c (centreExpand c p)
  have hd : DifferentiableAt ℝ (centreExpand c) p :=
    ((contDiffAt_centreExpand (q := (c, p)) h).comp p
      (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by simp)
  have ho : IsOpen {q : ℝ × ℝ | c ^ 2 * centreSq q < 1} :=
    isOpen_lt (by unfold centreSq; fun_prop) continuous_const
  have hid : HasFDerivAt (id : ℝ × ℝ → ℝ × ℝ) (L.comp (fderiv ℝ (centreExpand c) p)) p :=
    (hL.comp p hd.hasFDerivAt).congr_of_eventuallyEq
      (eventually_of_mem (ho.mem_nhds h) fun q hq => (centreShrink_centreExpand hq).symm)
  have e : L.det * (fderiv ℝ (centreExpand c) p).det = 1 := by
    refine (LinearMap.det_comp _ _).symm.trans
      ((congrArg ContinuousLinearMap.det (hid.unique (hasFDerivAt_id p))).trans ?_)
    simp [ContinuousLinearMap.det]
  exact (pos_iff_pos_of_mul_pos (one_pos.trans_eq e.symm)).1 hpos

/-! ### The moving maps -/

/-- The side of each of the two planes along the second coordinate. -/
def pairSign : Fin 2 → ℝ :=
  ![-1, 1]

/-- The affine map of the first disc of a pair, or of the second, moved to the map of the square
onto its half. -/
def pairShift (i : Fin 2) (τ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (1 / 2 + (1 + τ) / 2 * (q.1 - 1 / 2),
    1 / 2 + pairSign i * (1 / 2 - τ / 4) + (q.2 - 1 / 2) / 2)

/-- The moving maps: at the time `0` the two planes, at the time `1` the maps of the square onto
its halves. -/
def pairMap (i : Fin 2) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  centreExpand (1 - traced.time t)
    (pairShift i (traced.time t) (centreShrink (1 - traced.time t) p))

theorem pairSign_mul_self (i : Fin 2) : pairSign i * pairSign i = 1 := by
  fin_cases i <;> simp [pairSign]

/-- The moved discs stay inside the disc. -/
theorem sq_mul_centreSq_pairShift_lt {τ c : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hc : c = 1 - τ)
    (i : Fin 2) {q : ℝ × ℝ} (h : c ^ 2 * centreSq q < 1) :
    c ^ 2 * centreSq (pairShift i τ q) < 1 := by
  obtain ⟨h0, h1⟩ := hτ
  have hs := pairSign_mul_self i
  have hq : (c * (q.1 - 1 / 2)) ^ 2 + (c * (q.2 - 1 / 2)) ^ 2 < 1 := by
    simpa only [centreSq, mul_add, ← mul_pow] using h
  have hm : c * (1 / 2 - τ / 4) ≤ c / 2 := by
    rw [hc]
    nlinarith
  have e : c ^ 2 * centreSq (pairShift i τ q) = ((1 + τ) / 2) ^ 2 * (c * (q.1 - 1 / 2)) ^ 2 +
      ((c * (1 / 2 - τ / 4)) ^ 2 +
        c * (1 / 2 - τ / 4) * (pairSign i * (c * (q.2 - 1 / 2))) +
          (c * (q.2 - 1 / 2)) ^ 2 / 4) := by
    simp only [centreSq, pairShift, add_sub_cancel_left]
    linear_combination (c * (1 / 2 - τ / 4)) ^ 2 * hs
  have hy : pairSign i * (c * (q.2 - 1 / 2)) < 1 := by
    nlinarith [sq_nonneg (pairSign i * (c * (q.2 - 1 / 2)) - 1),
      sq_nonneg (c * (q.1 - 1 / 2))]
  have hm0 : 0 ≤ c * (1 / 2 - τ / 4) := mul_nonneg (by linarith) (by linarith)
  rw [e]
  have hp : 1 / 4 ≤ ((1 + τ) / 2) ^ 2 := by nlinarith
  have k1 : ((1 + τ) / 2) ^ 2 * (c * (q.1 - 1 / 2)) ^ 2 + (c * (q.2 - 1 / 2)) ^ 2 / 4 <
      ((1 + τ) / 2) ^ 2 := by
    nlinarith [sq_nonneg (c * (q.2 - 1 / 2))]
  have k2 : c * (1 / 2 - τ / 4) * (pairSign i * (c * (q.2 - 1 / 2))) ≤ c * (1 / 2 - τ / 4) :=
    mul_le_of_le_one_right hm0 hy.le
  nlinarith

theorem sq_mul_centreSq_centreShrink_lt (c : ℝ) (p : ℝ × ℝ) :
    c ^ 2 * centreSq (centreShrink c p) < 1 := by
  rw [centreSq_centreShrink, ← mul_div_assoc,
    div_lt_one (one_pos.trans_le (one_le_shrinkFactor c p))]
  exact lt_one_add _

theorem sq_mul_centreSq_pairMap_lt (i : Fin 2) (t : ℝ) (p : ℝ × ℝ) :
    (1 - traced.time t) ^ 2 *
      centreSq (pairShift i (traced.time t) (centreShrink (1 - traced.time t) p)) < 1 :=
  sq_mul_centreSq_pairShift_lt (traced.time_mem_Icc t) rfl i (sq_mul_centreSq_centreShrink_lt _ p)

theorem contDiff_pairMap (i : Fin 2) :
    ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => pairMap i z.1 z.2 := by
  have hτ : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => traced.time z.1 :=
    traced.contDiff_time.comp contDiff_fst
  have hq : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => centreShrink (1 - traced.time z.1) z.2 :=
    contDiff_uncurry_centreShrink.comp ((contDiff_const.sub hτ).prodMk contDiff_snd)
  have hs : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) =>
      pairShift i (traced.time z.1) (centreShrink (1 - traced.time z.1) z.2) :=
    (contDiff_const.add (((contDiff_const.add hτ).div_const 2).mul
      (hq.fst.sub contDiff_const))).prodMk
      ((contDiff_const.add (contDiff_const.mul (contDiff_const.sub (hτ.div_const 4)))).add
        ((hq.snd.sub contDiff_const).div_const 2))
  exact contDiff_iff_contDiffAt.2 fun z =>
    (contDiffAt_centreExpand (sq_mul_centreSq_pairMap_lt i z.1 z.2)).comp z
      (f := fun z : ℝ × (ℝ × ℝ) => (1 - traced.time z.1,
        pairShift i (traced.time z.1) (centreShrink (1 - traced.time z.1) z.2)))
      ((contDiff_const.sub hτ).prodMk hs).contDiffAt

theorem hasFDerivAt_pairShift (i : Fin 2) (τ : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (pairShift i τ) ((((1 + τ) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
  refine HasFDerivAt.prodMk (((hasFDerivAt_fst.sub_const _).const_mul _).const_add _) ?_
  refine (((hasFDerivAt_snd.sub_const (1 / 2 : ℝ)).const_mul (1 / 2 : ℝ)).const_add
    (1 / 2 + pairSign i * (1 / 2 - τ / 4))).congr_of_eventuallyEq
    (Eventually.of_forall fun x => ?_)
  simp only [one_div]
  ring

theorem fderiv_pairMap (i : Fin 2) (t : ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (pairMap i t) p =
      (fderiv ℝ (centreExpand (1 - traced.time t))
        (pairShift i (traced.time t) (centreShrink (1 - traced.time t) p))).comp
      (((((1 + traced.time t) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
          (fderiv ℝ (centreShrink (1 - traced.time t)) p)) := by
  have hd : DifferentiableAt ℝ (centreExpand (1 - traced.time t))
      (pairShift i (traced.time t) (centreShrink (1 - traced.time t) p)) :=
    ((contDiffAt_centreExpand (q := (1 - traced.time t,
      pairShift i (traced.time t) (centreShrink (1 - traced.time t) p)))
      (sq_mul_centreSq_pairMap_lt i t p)).comp _
      (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by simp)
  obtain ⟨L, hL, -⟩ := hasFDerivAt_centreShrink (1 - traced.time t) p
  exact (hd.hasFDerivAt.comp p ((hasFDerivAt_pairShift i _ _).comp p
    hL.differentiableAt.hasFDerivAt)).fderiv

theorem det_fderiv_pairMap_pos (i : Fin 2) (t : ℝ) (p : ℝ × ℝ) :
    0 < (fderiv ℝ (pairMap i t) p).det := by
  obtain ⟨L, hL, hpos, -⟩ := hasFDerivAt_centreShrink (1 - traced.time t) p
  have hτ := (traced.time_mem_Icc t).1
  rw [fderiv_pairMap, hL.fderiv]
  refine (mul_pos (det_fderiv_centreExpand_pos (sq_mul_centreSq_pairMap_lt i t p))
    (mul_pos ?_ hpos)).trans_eq
    ((LinearMap.det_comp _ _).trans (congrArg (_ * ·) (LinearMap.det_comp _ _))).symm
  refine lt_of_lt_of_eq (show (0 : ℝ) < (1 + traced.time t) / 2 * (1 / 2) by positivity) ?_
  refine ((det_plane _).trans ?_).symm
  simp

theorem injective_pairMap (i : Fin 2) (t : ℝ) : Function.Injective (pairMap i t) := by
  intro p q h
  have h' := congrArg (centreShrink (1 - traced.time t)) h
  rw [pairMap, pairMap, centreShrink_centreExpand (sq_mul_centreSq_pairMap_lt i t p),
    centreShrink_centreExpand (sq_mul_centreSq_pairMap_lt i t q)] at h'
  simp only [pairShift, Prod.mk.injEq, add_right_inj, mul_eq_mul_left_iff, sub_left_inj] at h'
  have h2 := (traced.time_mem_Icc t).1
  exact injective_centreShrink _
    (Prod.ext (h'.1.resolve_right (by positivity)) (by linarith [h'.2]))

/-- The two half planes. -/
def pairHalf (i : Fin 2) : Opens (ℝ × ℝ) :=
  ⟨{p | 0 < pairSign i * (p.2 - 1 / 2)}, isOpen_lt continuous_const (by fun_prop)⟩

theorem pairwise_disjoint_pairHalf :
    Pairwise fun i j => Disjoint (pairHalf i : Set (ℝ × ℝ)) (pairHalf j) := fun i j hij =>
  disjoint_left.2 fun p (hi : 0 < pairSign i * (p.2 - 1 / 2))
    (hj : 0 < pairSign j * (p.2 - 1 / 2)) => by
    fin_cases i <;> fin_cases j <;> first
      | exact hij rfl
      | (simp [pairSign] at hi hj; linarith)

/-- A point goes to the half plane of its piece when its shrunk height is small enough. -/
theorem pairMap_mem_half (i : Fin 2) (t : ℝ) {p : ℝ × ℝ}
    (h : -(pairSign i * ((centreShrink (1 - traced.time t) p).2 - 1 / 2)) <
      1 - traced.time t / 2) :
    pairMap i t p ∈ pairHalf i := by
  show 0 < pairSign i * ((pairMap i t p).2 - 1 / 2)
  have hs := pairSign_mul_self i
  simp only [pairMap, centreExpand, add_sub_cancel_left, mul_left_comm (pairSign i)]
  refine mul_pos (inv_pos.2 (Real.sqrt_pos.2 (sub_pos.2 (sq_mul_centreSq_pairMap_lt i t p)))) ?_
  simp only [pairShift]
  linear_combination (h / 2) - (1 / 2 - traced.time t / 4) * hs

theorem mapsTo_pairMap_openSquare (i : Fin 2) (t : ℝ) :
    MapsTo (pairMap i t) (openSquareOpens : Set (ℝ × ℝ)) (pairHalf i) := fun p hp => by
  obtain ⟨-, h0, h1⟩ : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := hp
  refine pairMap_mem_half i t ?_
  have hr := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2
    (one_le_shrinkFactor (1 - traced.time t) p))
  have hr0 : (0 : ℝ) ≤ (√(1 + (1 - traced.time t) ^ 2 * centreSq p))⁻¹ := by positivity
  have hτ := (traced.time_mem_Icc t).2
  simp only [centreShrink, add_sub_cancel_left]
  fin_cases i <;> simp [pairSign] <;> nlinarith

/-- **The motion is an isotopy inside each half plane.** -/
theorem isEmbeddingIsotopy_pairMap (i : Fin 2) :
    IsEmbeddingIsotopy (pairMap i) openSquareOpens (pairHalf i) where
  contMDiff := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_pairMap i).contMDiff
  mapsTo t _ := mapsTo_pairMap_openSquare i t
  injOn t _ := (injective_pairMap i t).injOn
  det_pos t _ p _ := by
    rw [mfderiv_eq_fderiv]
    exact det_fderiv_pairMap_pos i t p

theorem contMDiff_pairMap (i : Fin 2) (t : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (pairMap i t) :=
  ((contDiff_pairMap i).comp ((contDiff_const (c := t)).prodMk contDiff_id)).contMDiff

theorem det_mfderiv_pairMap_pos (i : Fin 2) (t : ℝ) (p : ℝ × ℝ) :
    0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (pairMap i t) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det := by
  rw [mfderiv_eq_fderiv]
  exact det_fderiv_pairMap_pos i t p

/-- The maps at the time `1`: the square onto its halves. -/
theorem pairMap_one (i : Fin 2) :
    pairMap i 1 = (![Block.lHalf, Block.rHalf] i).app := by
  funext p
  fin_cases i <;> simp [pairMap, pairShift, pairSign, traced.time_one, centreExpand,
    Block.lHalf, Block.rHalf, Block.app_rect] <;> ring_nf

/-- The two planes. -/
def pairPlane (i : Fin 2) : PlaneEmbedding (ℝ × ℝ) where
  toFun := pairMap i 0
  contMDiff := contMDiff_pairMap i 0
  injective := injective_pairMap i 0
  det_pos := det_mfderiv_pairMap_pos i 0

theorem range_pairPlane_le (i : Fin 2) : (pairPlane i).range ≤ pairHalf i := by
  rintro _ ⟨p, rfl⟩
  refine pairMap_mem_half i 0 ?_
  rw [traced.time_zero]
  have h := sq_mul_centreSq_centreShrink_lt (1 - 0) p
  have hs := pairSign_mul_self i
  simp only [sub_zero, one_pow, one_mul, centreSq] at h
  nlinarith [sq_nonneg ((centreShrink (1 - 0) p).1 - 1 / 2),
    sq_nonneg (pairSign i * ((centreShrink (1 - 0) p).2 - 1 / 2) + 1)]

theorem pairwiseDisjoint_pairPlane : PlaneEmbedding.PairwiseDisjoint pairPlane :=
  fun i j hij => (pairwise_disjoint_pairHalf hij).mono (range_pairPlane_le i) (range_pairPlane_le j)

/-- The line of first coordinate `1 / 2` is kept, with its direction across. -/
theorem pairMap_line (i : Fin 2) (t : ℝ) {p : ℝ × ℝ} (hp : p.1 = 1 / 2) :
    (pairMap i t p).1 = 1 / 2 ∧
      ∃ c > 0, fderiv ℝ (pairMap i t) p (1, 0) = (c, 0) := by
  have h1 : (centreShrink (1 - traced.time t) p).1 = 1 / 2 := by simp [centreShrink, hp]
  have h2 : (pairShift i (traced.time t) (centreShrink (1 - traced.time t) p)).1 = 1 / 2 := by
    simp [pairShift, h1]
  have hτ := (traced.time_mem_Icc t).1
  refine ⟨by simp [pairMap, centreExpand, h2],
    (√(1 + (1 - traced.time t) ^ 2 * centreSq p))⁻¹ * ((1 + traced.time t) / 2) *
      (√(1 - (1 - traced.time t) ^ 2 *
        centreSq (pairShift i (traced.time t) (centreShrink (1 - traced.time t) p))))⁻¹, ?_, ?_⟩
  · have := Real.sqrt_pos.2 (sub_pos.2 (sq_mul_centreSq_pairMap_lt i t p))
    have := Real.sqrt_pos.2 (one_pos.trans_le (one_le_shrinkFactor (1 - traced.time t) p))
    positivity
  · rw [fderiv_pairMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      fderiv_centreShrink_line _ hp]
    have e : ∀ a : ℝ, ((((1 + traced.time t) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (a, 0) =
          (a * ((1 + traced.time t) / 2)) • ((1, 0) : ℝ × ℝ) := fun a => by
      simp [mul_comm]
    rw [e, map_smul, fderiv_centreExpand_line h2 (sq_mul_centreSq_pairMap_lt i t p)]
    simp

/-- On the line the order is kept. -/
theorem strictMono_pairMap_line (i : Fin 2) (t : ℝ) :
    StrictMono fun y : ℝ => (pairMap i t (1 / 2, y)).2 := by
  have hd : ∀ y : ℝ, DifferentiableAt ℝ (pairMap i t) (1 / 2, y) := fun y =>
    ((contDiff_pairMap i).comp ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable
      (by simp) _
  refine strictMono_of_hasDerivAt_pos
    (f' := fun y => (fderiv ℝ (pairMap i t) (1 / 2, y) (0, 1)).2) (fun y => ?_) fun y => ?_
  · exact hasFDerivAt_snd.comp_hasDerivAt y ((hd y).hasFDerivAt.comp_hasDerivAt y
      (((hasDerivAt_const y (1 / 2 : ℝ))).prodMk (hasDerivAt_id y)))
  · obtain ⟨-, c, hc, h⟩ := pairMap_line i t (p := (1 / 2, y)) rfl
    have hpos := det_fderiv_pairMap_pos i t (1 / 2, y)
    rw [det_plane, h, mul_zero, sub_zero] at hpos
    exact (pos_iff_pos_of_mul_pos hpos).1 hc

end RibbonGraphB

end
