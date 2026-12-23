/-
A surface moved by a bend has the same outer classes.
-/
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Motions
import Canon.Lemmas.Manifold.HalfSpaceModelMap

/-!
# The moved surface in the window

The move of a bend is the shear after the skew.  The skew fixes the surface and keeps vertical
components there, so next to the boundary the moved surface is the graph of the bend, with the
upward side positive, and the two motions of the bend carry the surface and the moved one to each
other.  So the two have the same outer classes.

## Main definitions

* `Sutured.GoodSurface.Window.Bend.move`: the shear after the skew.

## Main results

* `Sutured.GoodSurface.Window.Bend.isOuter_moved_iff`: the outer classes do not change.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Filter

noncomputable section

namespace Sutured.GoodSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ}

namespace Window

variable (W : Window S)

/-- The differential of a map which is given in the coordinates of a window. -/
theorem mfderiv_write {Φ : M → M} {P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hP : ContDiff ℝ ∞ P) (hpos : ∀ x : EuclideanHalfSpace 3, 0 ≤ P x.1 0)
    (hΦ : ∀ x, Φ (W.chart x) = W.chart ((𝓡∂ 3).symm (P x.1)))
    {x : EuclideanHalfSpace 3} (hd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) Φ (W.chart x))
    (a : EuclideanSpace ℝ (Fin 3)) :
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) Φ (W.chart x) (W.write (W.chart x) a) : EuclideanSpace ℝ (Fin 3)) =
      W.write (W.chart ((𝓡∂ 3).symm (P x.1))) (fderiv ℝ P x.1 a) := by
  set g : EuclideanHalfSpace 3 → EuclideanHalfSpace 3 := (𝓡∂ 3).symm ∘ P ∘ Subtype.val with hg
  have hgs : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ g :=
    Manifold.HalfSpace.contMDiff_symm_comp (hP.contMDiff.comp (𝓡∂ 3).contMDiff) hpos
  have h := Manifold.HalfSpace.hasMFDerivWithinAt_symm_comp (s := univ)
    ((((hP.differentiable (by simp)) x.1).hasFDerivAt.hasMFDerivAt).comp x
      ((𝓡∂ 3).hasMFDerivAt (x := x))).hasMFDerivWithinAt (hpos x) fun y _ => hpos y
  have hgd : mfderiv (𝓡∂ 3) (𝓡∂ 3) g x = _ := (h.hasMFDerivAt Filter.univ_mem).mfderiv
  have hc : Φ ∘ W.chart = W.chart ∘ g := funext hΦ
  have h1 := mfderiv_comp x hd (W.contMDiff.mdifferentiable (by simp) x)
  rw [hc, mfderiv_comp x (W.contMDiff.mdifferentiable (by simp) (g x))
    ((hgs x).mdifferentiableAt (by simp)), hgd] at h1
  show (mfderiv (𝓡∂ 3) (𝓡∂ 3) Φ (W.chart x)
    (W.frame (W.coords (W.chart x)) a : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3)) =
      W.frame (W.coords (W.chart (g x))) (fderiv ℝ P x.1 a)
  rw [W.coords_chart, W.coords_chart]
  exact (DFunLike.congr_fun h1 a).symm

/-- In a window the positive side of the surface is the upper one. -/
theorem exists_positive_write_iff {p : S.Surface} {x : EuclideanHalfSpace 3}
    (hx : W.chart x = S.tube (p, 0)) (a : EuclideanSpace ℝ (Fin 3)) :
    (∃ b : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (p, (0 : ℝ)),
      (show EuclideanSpace ℝ (Fin 2) × ℝ from b) ∈ positiveSide ∧
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (p, 0) b : EuclideanSpace ℝ (Fin 3)) =
          W.write (W.chart x) a) ↔ 0 < a 2 := by
  have ht := S.isDecomposingTube
  have hmem : S.tube (p, 0) ∈ range W.chart := ⟨x, hx⟩
  have hev : ∀ᶠ q in 𝓝 (p, (0 : ℝ)),
      (W.coords (S.tube q)).1 2 = x.1 2 + W.width * q.2 := by
    have h1 : ∀ᶠ q in 𝓝 (p, (0 : ℝ)), S.tube (q.1, 0) ∈ range W.chart :=
      (ht.1.continuous.comp (continuous_fst.prodMk continuous_const)).continuousAt.eventually_mem
        (W.isOpenEmbedding.isOpen_range.mem_nhds hmem)
    have h2 : ∀ᶠ q in 𝓝 (p, (0 : ℝ)), |q.2| < W.margin :=
      (continuous_snd.abs.tendsto (p, (0 : ℝ))).eventually
        (gt_mem_nhds (by simpa using one_pos.trans W.one_lt_margin))
    have hc : ContinuousAt (fun q : S.Surface × ℝ => (W.coords (S.tube (q.1, 0))).1 2) (p, 0) :=
      ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
        continuous_subtype_val).continuousAt.comp
        (((W.continuousOn_coords _ hmem).continuousAt
          (W.isOpenEmbedding.isOpen_range.mem_nhds hmem)).comp_of_eq
            (ht.1.continuous.comp (continuous_fst.prodMk continuous_const)).continuousAt rfl)
    have h3 : ∀ᶠ q in 𝓝 (p, (0 : ℝ)),
        |(W.coords (S.tube (q.1, 0))).1 2 - x.1 2| < 2 * W.width := by
      refine ((hc.sub continuousAt_const).abs).eventually (gt_mem_nhds ?_)
      simpa [← hx, W.coords_chart] using W.width_pos
    filter_upwards [h1, h2, h3] with q hq hq' hqv
    rw [W.tube_eq q.1 (W.coords (S.tube (q.1, 0))) q.2 hq' (W.chart_coords hq), W.coords_chart]
    have hlev : ∀ z, W.chart z ∈ S.carrier → z.1 2 ∈ W.levels := fun z => (W.mem_carrier_iff z).1
    have he : (W.coords (S.tube (q.1, 0))).1 2 = x.1 2 := Bend.eq_of_abs_sub_le
      (v := x.1 2) (hlev _ ⟨(q.1, 0), rfl, (W.chart_coords hq).symm⟩)
      (hlev _ ⟨(p, 0), rfl, hx.symm⟩) (by rw [abs_sub_comm]; exact hqv.le)
      (by simpa using W.width_pos.le)
    simp [raise, he]
  have hdt : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (p, (0 : ℝ)) :=
    (ht.1 _).mdifferentiableAt (by simp)
  have hco : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) W.coords (S.tube (p, 0)) :=
    ((W.contMDiffOn_coords _ hmem).contMDiffAt
      (W.isOpenEmbedding.isOpen_range.mem_nhds hmem)).mdifferentiableAt (by simp)
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hd := (L.hasMFDerivAt (x := (W.coords (S.tube (p, 0))).1)).comp (p, (0 : ℝ))
    (((𝓡∂ 3).hasMFDerivAt (x := W.coords (S.tube (p, 0)))).comp (p, (0 : ℝ))
      (hco.hasMFDerivAt.comp (p, (0 : ℝ)) hdt.hasMFDerivAt))
  let A : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ :=
    W.width • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
  have hlin : HasMFDerivAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (fun q : S.Surface × ℝ => x.1 2 + W.width * q.2) (p, (0 : ℝ)) A := by
    have h0 : HasFDerivAt (fun t : ℝ => x.1 2 + W.width * t)
        (W.width • ContinuousLinearMap.id ℝ ℝ) (0 : ℝ) :=
      ((hasFDerivAt_id (0 : ℝ)).const_mul W.width).const_add _
    exact h0.hasMFDerivAt.comp (p, (0 : ℝ))
      (hasMFDerivAt_snd (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) (p, (0 : ℝ)))
  have hu := hasMFDerivAt_unique (hd.congr_of_eventuallyEq (hev.mono fun q hq => hq.symm)) hlin
  have key : ∀ b : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (p, (0 : ℝ)),
      (W.read (W.chart x) ((mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (p, 0) b :
        EuclideanSpace ℝ (Fin 3)))) 2 = W.width * (show EuclideanSpace ℝ (Fin 2) × ℝ from b).2 :=
    fun b => by
      refine Eq.trans ?_ (DFunLike.congr_fun hu b)
      set w : EuclideanSpace ℝ (Fin 3) :=
        mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (p, 0) b with hw
      have hcomp := mfderiv_comp (S.tube (p, 0))
        (W.contMDiff.mdifferentiable (by simp) _) hco
      have he : W.chart ∘ W.coords =ᶠ[𝓝 (S.tube (p, 0))] id := by
        filter_upwards [W.isOpenEmbedding.isOpen_range.mem_nhds hmem] with z hz using
          W.chart_coords hz
      rw [he.mfderiv_eq, mfderiv_id] at hcomp
      refine congrArg (fun c : EuclideanSpace ℝ (Fin 3) => c 2) ?_
      refine ((W.frame _).symm_apply_eq).2 ?_
      rw [W.coords_chart, ← W.coords_chart x, hx]
      exact DFunLike.congr_fun hcomp w
  constructor
  · rintro ⟨b, hb, he⟩
    have h := key b
    rw [he, read_write] at h
    exact h ▸ mul_pos W.width_pos hb
  · intro ha
    obtain ⟨b, hb⟩ := (ht.2.2.1 (p, 0)).2 (W.write (S.tube (p, 0)) a)
    have hb' : (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (p, 0) b : EuclideanSpace ℝ (Fin 3))
        = W.write (W.chart x) a := by
      rw [hx]
      exact hb
    have h := key b
    rw [hb', read_write] at h
    exact ⟨b, (mul_pos_iff_of_pos_left W.width_pos).1 (h ▸ ha), hb'⟩

end Window

namespace Window.Bend

variable {W : Window S} (B : W.Bend)

/-- The move of the surface: the shear after the skew. -/
def move : M → M :=
  B.shear ∘ B.skewing

/-- The vector `a` sheared at the point `x`. -/
def shearVector (x : EuclideanHalfSpace 3) (a : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[a 0, a 1, B.amountDepth 1 x * cutoff (x.1 2 / reach) * a 0 +
    B.amountPosition 1 x * cutoff (x.1 2 / reach) * a 1 + slope (B.amount 1 x) (x.1 2) * a 2]

theorem shearMap_eq (x : EuclideanHalfSpace 3) : B.shearMap x = B.pull.src 1 x := by
  simp [shearMap, pull, after, lift, amount, newHeight]

theorem push_src_shearMap (x : EuclideanHalfSpace 3) : B.push.src 1 (B.shearMap x) = x := by
  have h : B.newHeight (x.1 0) (x.1 1) (x.1 2) = lift (B.amount 1 x) (x.1 2) := by
    simp [newHeight, lift, amount]
  simp [push, before, shearMap, amount, h, max_eq_left x.2]
  have := drop_lift (B.abs_amount_le 1 x) (x.1 2)
  simp only [amount, stage_one, one_mul] at this
  rw [this, point_coords]

theorem shearMap_push_src (y : EuclideanHalfSpace 3) : B.shearMap (B.push.src 1 y) = y := by
  have := lift_drop (B.abs_amount_le 1 y) (y.1 2)
  simp only [amount, stage_one, one_mul, lift] at this
  simp [push, before, shearMap, newHeight, amount, max_eq_left y.2, this, point_coords]

/-- The differential of the shear. -/
theorem mfderiv_shear_write (x : EuclideanHalfSpace 3) (a : EuclideanSpace ℝ (Fin 3)) :
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) B.shear (W.chart x) (W.write (W.chart x) a) :
      EuclideanSpace ℝ (Fin 3)) = W.write (W.chart (B.shearMap x)) (B.shearVector x a) := by
  set k : EuclideanSpace ℝ (Fin 3) → ℝ := fun y =>
    cutoff (3 * y 0) * B.height (y 1) * cutoff (y 2 / reach) with hk
  let pr : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun j => EuclideanSpace.proj j
  have hks : ContDiff ℝ ∞ k :=
    ((contDiff_cutoff.comp (contDiff_const.mul (pr 0).contDiff)).mul
      (B.contDiff_height.comp (pr 1).contDiff)).mul
        (contDiff_cutoff.comp ((pr 2).contDiff.div_const _))
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1 with he
  have hP : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => y + k y • e :=
    contDiff_id.add (hks.smul contDiff_const)
  have hpos : ∀ z : EuclideanHalfSpace 3, 0 ≤ (z.1 + k z.1 • e) 0 := fun z => by
    simpa [he] using z.2
  have hmap : ∀ z : EuclideanHalfSpace 3, (𝓡∂ 3).symm (z.1 + k z.1 • e) = B.shearMap z := fun z =>
    Subtype.ext (by
      rw [Manifold.HalfSpace.val_symm (hpos z), shearMap, val_point]
      ext i
      fin_cases i <;> simp [hk, he, newHeight, max_eq_left z.2])
  obtain ⟨Φ, hΦ⟩ := B.exists_diffeomorph_shear
  have hd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) B.shear (W.chart x) :=
    hΦ ▸ Φ.mdifferentiable (by simp) _
  rw [W.mfderiv_write hP hpos (fun z => (B.shear_chart z).trans (congrArg W.chart (hmap z).symm))
    hd, hmap]
  congr 1
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => cutoff (3 * y 0))
      (deriv cutoff (3 * x.1 0) • ((3 : ℝ) • pr 0)) x.1 :=
    ((contDiff_cutoff.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt x.1
      (((pr 0).hasFDerivAt).const_mul (3 : ℝ))
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => B.height (y 1))
      (deriv B.height (x.1 1) • pr 1) x.1 :=
    ((B.contDiff_height.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt x.1
      (pr 1).hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => cutoff (y 2 / reach))
      (deriv cutoff (x.1 2 / reach) • ((1 / reach) • pr 2)) x.1 :=
    ((contDiff_cutoff.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt x.1
      (((pr 2).hasFDerivAt (x := x.1)).const_mul (1 / reach) |>.congr_of_eventuallyEq
        (Eventually.of_forall fun y => (one_div_mul_eq_div _ _).symm))
  have hk' : HasFDerivAt k _ x.1 := (h0.mul h1).mul h2
  have hP' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y + k y • e) _ x.1 :=
    (hasFDerivAt_id x.1).add (hk'.smul_const e)
  rw [hP'.fderiv]
  ext i
  fin_cases i <;>
    simp [shearVector, he, pr, slope, amount, amountDepth, amountPosition]
  ring

/-- The two carried vectors are the sheared one and its preimage. -/
theorem push_carry (x : EuclideanHalfSpace 3) (a : EuclideanSpace ℝ (Fin 3)) :
    B.push.carry 1 (B.shearMap x) a = B.shearVector x a := by
  have h := B.push_src_shearMap x
  have hb : B.before 1 (B.shearMap x) = x.1 2 := by
    simpa [push] using congrArg (fun z : EuclideanHalfSpace 3 => z.1 2) h
  have ha : B.amount 1 (B.shearMap x) = B.amount 1 x ∧
      B.amountDepth 1 (B.shearMap x) = B.amountDepth 1 x ∧
      B.amountPosition 1 (B.shearMap x) = B.amountPosition 1 x := by
    simp [amount, amountDepth, amountPosition, shearMap, max_eq_left x.2]
  simp [Motion.carry, shearVector, push, hb, ha]

theorem pull_carry_shearVector (x : EuclideanHalfSpace 3) (a : EuclideanSpace ℝ (Fin 3)) :
    B.pull.carry 1 x (B.shearVector x a) = a := by
  have hs := (slope_pos (B.abs_amount_le 1 x) (x.1 2)).ne'
  ext i
  fin_cases i <;> simp [Motion.carry, shearVector, pull]
  field_simp
  ring

theorem offset_of_mem {v : ℝ} (hv : v ∈ W.levels) : offset W v = 0 := by
  rw [offset_eq_sub hv (by simpa using W.width_pos.le), sub_self]

/-- The skew fixes the surface in the window. -/
theorem skewMap_of_mem {x : EuclideanHalfSpace 3} (hx : x.1 2 ∈ W.levels) : B.skewMap x = x := by
  simp [skewMap, offset_of_mem hx, point_coords]

theorem move_chart_of_mem {x : EuclideanHalfSpace 3} (hx : x.1 2 ∈ W.levels) :
    B.move (W.chart x) = W.chart (B.shearMap x) := by
  rw [move, comp_apply, B.skewing_chart, B.skewMap_of_mem hx, B.shear_chart]

theorem exists_diffeomorph_move : ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ M, ⇑Φ = B.move := by
  obtain ⟨Φ, hΦ⟩ := B.exists_diffeomorph_shear
  obtain ⟨Ψ, hΨ⟩ := B.exists_diffeomorph_skewing
  exact ⟨Ψ.trans Φ, by rw [Diffeomorph.coe_trans, hΦ, hΨ]; rfl⟩

/-- Outside the box the skew and the shear rest. -/
theorem maps_of_not_mem_box {x : EuclideanHalfSpace 3} (hx : x ∉ box radius) :
    B.shearMap x = x ∧ B.skewMap x = x := by
  have hr := rest_of_not_mem_box hx
  refine ⟨by rw [shearMap_eq]; exact (B.pull.rest 1 x hr).1, ?_⟩
  have h : cutoff (3 * x.1 0) * B.skew (x.1 1) * offset W (x.1 2) = 0 := by
    rcases hr with h | h | h
    · rw [cutoff_eq_zero (le_trans (by linarith) (le_abs_self _)), zero_mul, zero_mul]
    · rw [B.skew_eq_zero _ h, mul_zero, zero_mul]
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun c hc =>
        mul_eq_zero_of_right _ (cutoff_eq_zero ?_))
      rw [abs_div, abs_of_pos W.width_pos, le_div_iff₀ W.width_pos]
      have h3 := W.abs_level_le c hc
      have h0 := W.separated_strata c hc 0 (by simp)
      rw [sub_zero] at h0
      have := W.width_pos
      have := W.one_lt_margin
      unfold radius at h
      nlinarith [ten_le_reach, abs_sub_abs_le_abs_sub (x.1 2) c]
  simp [skewMap, h, point_coords]

/-- Off the image of the box the move is the identity. -/
theorem move_of_not_mem {q : M} (hq : q ∉ W.chart '' box radius) : B.move q = q := by
  rw [move, comp_apply]
  by_cases hr : q ∈ range W.chart
  · obtain ⟨x, rfl⟩ := hr
    obtain ⟨h1, h2⟩ := B.maps_of_not_mem_box fun h => hq ⟨x, h, rfl⟩
    rw [B.skewing_chart, h2, B.shear_chart, h1]
  · rw [B.skewing_of_notMem hr, B.shear_of_notMem hr]

variable (h : IsDecomposingTube γ (B.move ∘ S.tube))

/-- A moved point in the window comes from the window. -/
theorem exists_source {p : S.Surface} {y : EuclideanHalfSpace 3}
    (hy : W.chart y = B.move (S.tube (p, 0))) :
    ∃ x, W.chart x = S.tube (p, 0) ∧ x.1 2 ∈ W.levels ∧ B.shearMap x = y := by
  obtain ⟨x, hx⟩ : S.tube (p, 0) ∈ range W.chart := by
    by_contra hn
    rw [B.move_of_not_mem fun h' => hn (image_subset_range _ _ h')] at hy
    exact hn ⟨y, hy⟩
  have hl : x.1 2 ∈ W.levels := (W.mem_carrier_iff x).1 ⟨(p, 0), rfl, hx.symm⟩
  refine ⟨x, hx, hl, W.isOpenEmbedding.injective ?_⟩
  rw [← B.move_chart_of_mem hl, hx, hy]

/-- The positive side of the moved surface. -/
theorem exists_positive_moved_iff {p : S.Surface} {x : EuclideanHalfSpace 3}
    (hx : W.chart x = S.tube (p, 0)) (a : EuclideanSpace ℝ (Fin 3)) :
    (∃ b : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (p, (0 : ℝ)),
      (show EuclideanSpace ℝ (Fin 2) × ℝ from b) ∈ positiveSide ∧
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (B.move ∘ S.tube) (p, 0) b :
          EuclideanSpace ℝ (Fin 3)) =
          W.write (W.chart (B.shearMap x)) (B.shearVector x a)) ↔ 0 < a 2 := by
  have hl : x.1 2 ∈ W.levels := (W.mem_carrier_iff x).1 ⟨(p, 0), rfl, hx.symm⟩
  obtain ⟨Ψ, hΨ⟩ := B.exists_diffeomorph_skewing
  obtain ⟨Φ, hΦ⟩ := B.exists_diffeomorph_shear
  set k : EuclideanSpace ℝ (Fin 3) → ℝ := fun y =>
    -(cutoff (3 * y 0) * B.skew (y 1) * offset W (y 2)) with hk
  let pr : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun j => EuclideanSpace.proj j
  have hks : ContDiff ℝ ∞ k :=
    (((contDiff_cutoff.comp (contDiff_const.mul (pr 0).contDiff)).mul
      (B.contDiff_skew.comp (pr 1).contDiff)).mul
        (ContDiff.sum fun c _ => ((pr 2).contDiff.sub contDiff_const).mul
          (contDiff_cutoff.comp (((pr 2).contDiff.sub contDiff_const).div_const _)))).neg
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1 with he
  have hP : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => y + k y • e :=
    contDiff_id.add (hks.smul contDiff_const)
  have hpos : ∀ z : EuclideanHalfSpace 3, 0 ≤ (z.1 + k z.1 • e) 0 := fun z => by
    simpa [he] using z.2
  have hmap : ∀ z : EuclideanHalfSpace 3, (𝓡∂ 3).symm (z.1 + k z.1 • e) = B.skewMap z := fun z =>
    Subtype.ext (by
      rw [Manifold.HalfSpace.val_symm (hpos z), skewMap, val_point]
      ext i
      fin_cases i <;> simp [hk, he, max_eq_left z.2, sub_eq_add_neg])
  have hd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) B.skewing (W.chart x) :=
    hΨ ▸ Ψ.mdifferentiable (by simp) _
  -- the skew keeps the vertical component
  let K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun c =>
    c + fderiv ℝ k x.1 c • e
  have hskew : ∀ c, (mfderiv (𝓡∂ 3) (𝓡∂ 3) B.skewing (W.chart x) (W.write (W.chart x) c) :
      EuclideanSpace ℝ (Fin 3)) = W.write (W.chart x) (K c) := fun c => by
    rw [W.mfderiv_write hP hpos (fun z => (B.skewing_chart z).trans
      (congrArg W.chart (hmap z).symm)) hd, hmap, B.skewMap_of_mem hl]
    congr 1
    have hP' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y + k y • e) _ x.1 :=
      (hasFDerivAt_id x.1).add ((hks.differentiable (by simp) x.1).hasFDerivAt.smul_const e)
    rw [hP'.fderiv]
    simp [K]
  have hK2 : ∀ c, K c 2 = c 2 := fun c => by simp [K, he]
  have hcomp : ∀ b : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (p, (0 : ℝ)),
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (B.move ∘ S.tube) (p, 0) b :
        EuclideanSpace ℝ (Fin 3)) = W.write (W.chart (B.shearMap x)) (B.shearVector x
          (K (W.read (W.chart x) ((mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (p, 0) b :
            EuclideanSpace ℝ (Fin 3)))))) := fun b => by
    set c : EuclideanSpace ℝ (Fin 3) := W.read (W.chart x)
      ((mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (p, 0) b : EuclideanSpace ℝ (Fin 3))) with hc
    have hsk : B.skewing (S.tube (p, 0)) = W.chart x := by
      rw [← hx, B.skewing_chart, B.skewMap_of_mem hl]
    have hsh : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) B.shear (W.chart x) :=
      hΦ ▸ Φ.mdifferentiable (by simp) _
    have h1 := mfderiv_comp_apply_of_eq (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 3) (I'' := 𝓡∂ 3)
      (p, (0 : ℝ)) (g := B.shear) (f := B.skewing ∘ S.tube) hsh
      ((hΨ ▸ Ψ.mdifferentiable (by simp) _ : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) B.skewing _).comp _
        ((S.isDecomposingTube.1 _).mdifferentiableAt (by simp))) hsk b
    refine h1.trans ?_
    have h2 := mfderiv_comp_apply_of_eq (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 3) (I'' := 𝓡∂ 3)
      (p, (0 : ℝ)) (g := B.skewing) (f := S.tube) hd
      ((S.isDecomposingTube.1 _).mdifferentiableAt (by simp)) hx.symm b
    rw [← B.mfderiv_shear_write x, ← hskew c]
    refine congrArg (fun w : EuclideanSpace ℝ (Fin 3) =>
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) B.shear (W.chart x) w : EuclideanSpace ℝ (Fin 3))) (h2.trans ?_)
    exact congrArg (fun w : EuclideanSpace ℝ (Fin 3) =>
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) B.skewing (W.chart x) w : EuclideanSpace ℝ (Fin 3)))
      (W.write_read (W.chart x) _).symm
  have hinj : Injective (B.shearVector x) :=
    LeftInverse.injective (g := B.pull.carry 1 x) (B.pull_carry_shearVector x)
  constructor
  · rintro ⟨b, hb, hbe⟩
    rw [hcomp b] at hbe
    have h2 := hinj ((W.frame _).injective hbe)
    rw [← h2, hK2]
    refine (W.exists_positive_write_iff hx _).1 ⟨b, hb, ?_⟩
    exact (W.write_read (W.chart x) _).symm
  · intro ha
    have hbij : Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) B.skewing (W.chart x)) := hΨ ▸
      ((Ψ.isLocalDiffeomorph (W.chart x)).mfderivToContinuousLinearEquiv (by simp)).bijective
    obtain ⟨w, hw⟩ := hbij.2 (W.write (W.chart x) a)
    have hc : K (W.read (W.chart x) w) = a := by
      refine (W.frame (W.coords (W.chart x))).injective ?_
      refine (hskew _).symm.trans (Eq.trans ?_ hw)
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) =>
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) B.skewing (W.chart x) v : EuclideanSpace ℝ (Fin 3)))
        (W.write_read _ w)
    set c := W.read (W.chart x) w
    obtain ⟨b, hb, hbe⟩ := (W.exists_positive_write_iff hx c).2 (by rw [← hK2, hc]; exact ha)
    refine ⟨b, hb, (hcomp b).trans ?_⟩
    rw [hbe, read_write, hc]

omit h in
/-- The surface itself is flat next to the boundary. -/
theorem graph_zero : W.Graph S fun _ => 0 where
  contDiff := contDiff_const
  eq_zero _ _ := rfl
  deriv_ne_zero c hc u hu := by
    rw [add_zero] at hu
    have := mul_pos (mul_pos (four_pos (α := ℝ)) W.width_pos) (one_pos.trans W.one_lt_margin)
    rcases eq_or_eq_neg_of_abs_eq hu with rfl | rfl
    · exact absurd (W.separated_strata 1 hc 1 (by simp)) (by simpa using this.le)
    · exact absurd (W.separated_strata (-1) hc (-1) (by simp)) (by simpa using this.le)
  carrier_iff x _ := by simpa using W.mem_carrier_iff x
  positive_iff p x _ hx a := by simpa using W.exists_positive_write_iff hx a

/-- The moved surface is the graph of the bend next to the boundary. -/
theorem graph_height : W.Graph (moved S B.move h) B.height where
  contDiff := B.contDiff_height
  eq_zero := B.height_eq_zero
  deriv_ne_zero c hc u hu := B.deriv_ne_zero c hc u 0 (by simpa using W.width_pos.le) (by
    rw [add_zero]
    rcases eq_or_eq_neg_of_abs_eq hu with h' | h' <;> simp [h'])
  carrier_iff y hy := by
    have hlev : ∀ c ∈ W.levels, |c| ≤ reach := fun c hc =>
      (W.abs_level_le c hc).trans (by linarith [ten_le_reach])
    have hsh : ∀ x, B.shearMap x = y → x.1 2 ∈ W.levels → y.1 2 - B.height (y.1 1) = x.1 2 := by
      rintro x rfl hx
      have h0 : |3 * x.1 0| ≤ 1 := by simpa [shearMap, max_eq_left x.2] using hy
      simp [shearMap, B.newHeight_eq_add h0 (hlev _ hx)]
    constructor
    · intro hc
      obtain ⟨⟨p, t⟩, (ht : t = 0), he⟩ := hc
      subst ht
      obtain ⟨x, -, hx, hxy⟩ := B.exists_source (p := p) he.symm
      exact (hsh x hxy hx).symm ▸ hx
    · intro hc
      rw [carrier_moved]
      refine ⟨W.chart (point (y.1 0) (y.1 1) (y.1 2 - B.height (y.1 1))),
        (W.mem_carrier_iff _).2 (by simpa using hc), ?_⟩
      rw [B.move_chart_of_mem (by simpa using hc), shearMap]
      simp [max_eq_left y.2, B.newHeight_eq_add hy (hlev _ hc), point_coords]
  positive_iff p y hy hp a := by
    obtain ⟨x, hx, hl, hxy⟩ := B.exists_source (p := p) hp
    subst hxy
    have h0 : |3 * x.1 0| ≤ 1 := by simpa [shearMap, max_eq_left x.2] using hy
    have hv : |x.1 2| ≤ reach := (W.abs_level_le _ hl).trans (by linarith [ten_le_reach])
    have hval : ∀ c, B.shearVector x c = !₂[c 0, c 1, deriv B.height (x.1 1) * c 1 + c 2] :=
      fun c => by
        ext i
        fin_cases i <;>
          simp [shearVector, amountDepth, amountPosition, deriv_cutoff_of_abs_le h0,
            cutoff_eq_one h0, cutoff_eq_one (abs_div_reach_le hv), slope_of_abs_le _ hv]
    have hu : (B.shearMap x).1 1 = x.1 1 := by simp [shearMap]
    have ha : B.shearVector x !₂[a 0, a 1, a 2 - deriv B.height (x.1 1) * a 1] = a := by
      rw [hval]
      ext i
      fin_cases i <;> simp
    have := B.exists_positive_moved_iff hx !₂[a 0, a 1, a 2 - deriv B.height (x.1 1) * a 1]
    rw [ha] at this
    refine this.trans ?_
    simp [hu]

theorem abs_add_height_lt : ∀ c ∈ W.levels, ∀ u, |c + B.height u| < radius - 1 := fun c hc u =>
  lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add (W.abs_level_le c hc) (B.abs_height_le u)))
    (by unfold radius; linarith [ten_le_reach])

/-- Off the box the differential of the moved tube is that of the tube. -/
theorem mfderiv_move_tube {p : S.Surface} (hp : S.tube (p, 0) ∉ W.chart '' box radius) :
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (B.move ∘ S.tube) (p, 0) =
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (p, 0) := by
  refine EventuallyEq.mfderiv_eq ?_
  filter_upwards [(((isCompact_box radius).image
    W.isOpenEmbedding.continuous).isClosed.isOpen_compl.preimage
      S.isDecomposingTube.1.continuous).mem_nhds hp] with q hq
  exact B.move_of_not_mem hq

theorem tube_eq_of_moved_not_mem {p : S.Surface}
    (hp : B.move (S.tube (p, 0)) ∉ W.chart '' box radius) :
    S.tube (p, 0) ∉ W.chart '' box radius ∧ B.move (S.tube (p, 0)) = S.tube (p, 0) := by
  have hn : S.tube (p, 0) ∉ W.chart '' box radius := by
    rintro ⟨x, hxb, hx⟩
    have hl : x.1 2 ∈ W.levels := (W.mem_carrier_iff x).1 ⟨(p, 0), rfl, hx.symm⟩
    refine hp ⟨B.shearMap x, ?_, by rw [← hx, B.move_chart_of_mem hl]⟩
    by_contra hb
    have := (B.push.rest 1 _ (rest_of_not_mem_box hb)).1
    rw [B.push_src_shearMap] at this
    exact hb (this ▸ hxb)
  exact ⟨hn, B.move_of_not_mem hn⟩

/-- The bend carries the surface to the moved one. -/
theorem carries_push : W.Carries B.push S (moved S B.move h) id where
  continuous := continuous_id
  inside p y hy := by
    obtain ⟨x, hx, -, rfl⟩ := B.exists_source hy
    rw [B.push_src_shearMap]
    exact hx.symm
  inside_positive p y hy a := by
    obtain ⟨x, hx, -, rfl⟩ := B.exists_source hy
    rw [B.push_src_shearMap, B.push_carry]
    exact fun hP => (B.exists_positive_moved_iff hx a).2 ((W.exists_positive_write_iff hx a).1 hP)
  outside p hp := (B.tube_eq_of_moved_not_mem hp).2.symm
  outside_positive p hp a hP := by
    show ∃ b : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (p, (0 : ℝ)), _ ∧
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (B.move ∘ S.tube) (p, 0) b :
        EuclideanSpace ℝ (Fin 3)) = a
    rw [B.mfderiv_move_tube (B.tube_eq_of_moved_not_mem hp).1]
    exact hP
  boundary p hp := hp

/-- The bend carries the moved surface back. -/
theorem carries_pull : W.Carries B.pull (moved S B.move h) S id where
  continuous := continuous_id
  inside p y hy := by
    have hl : y.1 2 ∈ W.levels := (W.mem_carrier_iff y).1 ⟨(p, 0), rfl, hy.symm⟩
    show B.move (S.tube (p, 0)) = _
    rw [← hy, B.move_chart_of_mem hl, shearMap_eq]
  inside_positive p y hy a := by
    rw [← shearMap_eq]
    intro hP
    obtain ⟨c, hc⟩ : ∃ c, B.shearVector y c = a := by
      refine ⟨B.pull.carry 1 y a, ?_⟩
      have hs := (slope_pos (B.abs_amount_le 1 y) (y.1 2)).ne'
      ext i
      fin_cases i <;> simp [Motion.carry, shearVector, pull]
      field_simp
      ring
    subst hc
    rw [B.pull_carry_shearVector]
    exact (W.exists_positive_write_iff hy c).2 ((B.exists_positive_moved_iff hy c).1 hP)
  outside p hp := B.move_of_not_mem hp
  outside_positive p hp a hP := by
    rw [← B.mfderiv_move_tube hp]
    exact hP
  boundary p hp := hp

/-- **A bend keeps the outer classes.** -/
theorem isOuter_moved_iff (hT : γ.tori = ∅) {θ : ℝ → ℝ → ℝ} (hθ : W.IsAngle θ) {s : γ.Spinc} :
    (moved S B.move h).IsOuter s ↔ S.IsOuter s :=
  ⟨fun hs => (B.carries_pull h).isOuter W hT hθ (B.graph_height h) graph_zero
      (fun c hc u => lt_of_le_of_lt (by simpa using W.abs_level_le c hc)
        (by unfold radius; linarith [ten_le_reach])) hs,
    fun hs => (B.carries_push h).isOuter W hT hθ graph_zero (B.graph_height h)
      B.abs_add_height_lt hs⟩

end Window.Bend

end Sutured.GoodSurface
